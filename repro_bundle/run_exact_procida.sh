#!/usr/bin/env bash
# Full replay on Linux with locally built SAT solvers. Run from a fresh WORK.
set -euo pipefail
export LC_ALL=C
unset PYTHONOPTIMIZE
if (( $# != 1 )); then echo 'Usage: bash run_exact_procida.sh WORK' >&2; exit 2; fi
bundle=$(cd -- "$(dirname -- "$0")" && pwd -P)
cd -- "$1"
work=$(pwd -P)
export OMP_NUM_THREADS
: "${OMP_NUM_THREADS:=4}"
[[ $OMP_NUM_THREADS =~ ^[1-9][0-9]*$ ]] || exit 2
cadical=cadical-rel-2.1.2/build/libcadical.a
[[ -r $cadical && -r cadical-rel-2.1.2/src/cadical.hpp && -x kissat-rel-4.0.2/build/kissat ]] ||
    { echo 'Build CaDiCaL and Kissat in WORK first. See README.md.' >&2; exit 2; }

# Only use a fresh directory, so no stale files can stand in for generated data.
mkdir replay
cd replay
ln -s -- "$work/cadical-rel-2.1.2" .
ln -s -- "$work/kissat-rel-4.0.2" .
mkdir replay-logs exact_rerun
log=replay-logs
(
    cd -- "$bundle"
    sha256sum -c SHA256SUMS.txt
    python3 -I -B -O src/check_polytope_catalog_alignment.py
    python3 -I -B -O data/verify_nr01_certificates.py
) | tee "$log/input-checks.log"

for name in enum_spheres_fast d4v9_certify test_s16_control dump_gale_322 enum_cycles_cadical enum_cycles_v2; do
    cp "$bundle/src/$name.cpp" .
done
cp "$bundle/src/audit_n30.py" .
for name in run_portable.sh audit_d4_and_s16.py gen_exact_signs.py exact_sign_tables.hpp verify_cycles_exact.cpp certify_dropped_exact.cpp cegar_short_arc_exact.cpp; do
    cp "$bundle/src/$name" exact_rerun/
done
cp "$bundle/exact_rerun_log.txt" exact_rerun/
cp "$bundle/data/spheres_d5_v9.txt" "$log/original-spheres.txt"
cp "$bundle/data/gale_322_chirotopes.txt" "$log/original-gale.txt"
cxx=(g++ -O3 -std=c++17 -fopenmp)
for name in enum_spheres_fast d4v9_certify test_s16_control; do
    "${cxx[@]}" "$name.cpp" -o "$name"
done
for name in dump_gale_322 enum_cycles_cadical enum_cycles_v2; do
    "${cxx[@]}" "$name.cpp" "$cadical" -o "$name"
done
./enum_spheres_fast | tee "$log/spheres.log"
cmp "$log/original-spheres.txt" spheres_d5_v9.txt
python3 -I -B -O "$bundle/src/check_3manifolds.py" spheres_d4_v9.txt | tee "$log/links.log"
./dump_gale_322 | tee "$log/gale.log"
# The solver may find a different chirotope for the same selected sphere.
for f in "$log/original-gale.txt" gale_322_chirotopes.txt; do
    awk '{print $1, $2}' "$f" | sort -n > "$log/$(basename "$f").ids"
done
cmp "$log/original-gale.txt.ids" "$log/gale_322_chirotopes.txt.ids"
python3 -B audit_n30.py | tee "$log/kissat.log"
grep -Fq '139/139 30-facet 4-spheres CERTIFIED UNSAT' "$log/kissat.log"
./enum_cycles_cadical 30 cycles_d5_L30.txt | tee "$log/L30.log"
grep -Eq '^\[DONE D=5 L=30\].*0/139 capped=0 .*uniq_cycles=0 ' "$log/L30.log"
for L in 29 28 27; do
    case "$L" in
      29) count=395; eligible=126 ;;
      28) count=6844; eligible=213 ;;
      27) count=61214; eligible=213 ;;
    esac
    ./enum_cycles_v2 "$L" "cycles_poly_L$L.txt" poly | tee "$log/L$L.log"
    grep -Eq "^\[DONE_V2 mode=poly D=5 L=$L\].*/$eligible capped=0 .*uniq_cycles=$count " "$log/L$L.log"
    [[ $(wc -l < "cycles_poly_L$L.txt") -eq $count ]]
    cmp "$bundle/data/cycles_poly_L$L.txt" "cycles_poly_L$L.txt"
done
(
    cd exact_rerun
    python3 -B gen_exact_signs.py rebuilt.hpp
    cmp exact_sign_tables.hpp rebuilt.hpp
    bash run_portable.sh
) 2>&1 | tee "$log/exact.log"
python3 -B - "$log/exact.log" <<'PY'
from pathlib import Path
import re, sys
expected = Path("exact_rerun/exact_rerun_log.txt").read_text().splitlines()
observed = Path(sys.argv[1]).read_text().splitlines()

def outcomes(lines):
    checks = []
    for line in lines:
        if line.startswith("[CERT D=4"):
            checks.append((line.split(" (")[0], line.split("patterns=")[1].split(" max_ell")[0]))
        elif line.startswith("[EXACT_CYCLES"):
            checks.append(line)
        elif line.startswith("[EXACT_DROP"):
            checks.append((line.split(" time=")[0], line.split(" | ")[1].split(" (")[0], line.rsplit(" | ")[1]))
        elif line.startswith("[DONE EXACT_CEGAR"):
            checks.append((line.split(" time=")[0], line.split(" | ")[1], line.rsplit(" | ")[1]))
        elif line.startswith("[POS CONTROL S_16"):
            checks.append(line)
        elif line.startswith("[D=4 V=9 SPHERE AUDIT PASS]"):
            checks.append(line.split(" in ")[0])
    return checks

reference = outcomes(expected)
if len(reference) != 26 or outcomes(observed) != reference:
    raise SystemExit("Key counts, bounds, cap flags or control outcomes differ. Inspect the logs.")
print("Replay agrees with the archived modular, cycle, dropped-vertex, CEGAR and control outcomes.")
PY
