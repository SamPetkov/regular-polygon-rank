#!/usr/bin/env python3
"""Check repository hashes and compare the solver inputs with the NR-01 witnesses."""
import ast
import hashlib
from pathlib import Path
import runpy
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
ANC = ROOT / "paper" / "anc"
SOLVER = ROOT / "solver"
EXACT = SOLVER / "exact_rerun"


def check(ok, error):
    if not ok:
        raise ValueError(error)


def verify_files():
    expected = {
        file.relative_to(ROOT).as_posix()
        for folder in (SOLVER, ANC)
        for file in folder.rglob("*")
        if file.is_file() and "__pycache__" not in file.parts
    }
    expected.update(["check_inputs.py", "replay.sh"])
    checked = set()
    for line in (ROOT / "SHA256SUMS").read_text(encoding="ascii").splitlines():
        sha, name = line.split("  ", 1)
        check(name in expected and name not in checked, f"Unexpected or duplicate entry {name}")
        check(hashlib.sha256((ROOT / name).read_bytes()).hexdigest() == sha, f"SHA-256 mismatch for {name}")
        checked.add(name)
    check(checked == expected, f"Files missing from the manifest: {sorted(expected - checked)}")
    print(f"Verified the SHA-256 digests of all {len(checked)} code, data and reference files.")


def main():
    verify_files()
    funcs = runpy.run_path(str(ANC / "verify_nr01_certificates.py"), run_name="nr01_aux")
    catalog = funcs["verify_322_polytopes"](str(ANC))
    signs, _, _ = funcs["build_and_verify_exact_sign_tables"]()
    funcs["verify_exact_cycles_29"](str(ANC), catalog, signs)
    cycles = (ANC / "exact_cycles_29.log").read_bytes()
    spheres = [list(map(int, row.split())) for row in (SOLVER / "spheres_d5_v9.txt").read_bytes().splitlines()]
    selected = [list(map(int, row.split()[:2])) for row in (SOLVER / "gale_322_chirotopes.txt").read_bytes().splitlines()]
    check(len(spheres) == 337 and len(selected) == 322 and {i for i, _ in selected} == set(catalog),
          "Mismatch in the Gale selection")
    for i, m in selected:
        row = spheres[i]
        check(m == row[0] == len(row)-1 == len(catalog[i]) and frozenset(row[1:]) == catalog[i],
              f"Facet mismatch for polytope {i}")
    print("All 322 selected identifiers, facet counts and facet sets agree.")
    columns = {tuple(map(int, row.split()[10:])) for row in cycles.splitlines() if row.strip()}
    stored = {tuple(map(int, row.split())) for row in (SOLVER / "cycles_poly_L29.txt").read_bytes().splitlines() if row.strip()}
    check(columns == stored and len(columns) == 395, "Length-29 cycle set mismatch")
    print("All 395 length-29 canonical cycles agree.")
    header_bytes = (EXACT / "exact_sign_tables.hpp").read_bytes()
    with tempfile.TemporaryDirectory() as tmp:
        subprocess.run(
            [sys.executable, "-I", "-B", str(EXACT / "gen_exact_signs.py"), "rebuilt.hpp"],
            cwd=tmp, check=True, stdout=subprocess.DEVNULL,
        )
        check((Path(tmp) / "rebuilt.hpp").read_bytes() == header_bytes,
              "Sign generator output differs from the C++ header")
    print(f"Regenerated all {len(header_bytes):,} bytes of the C++ header.")
    header = header_bytes.decode("utf-8")
    initializer = header.split(" = {\n", 1)[1].rstrip().rstrip(";")
    cpp = ast.literal_eval("[" + initializer.replace("{", "[").replace("}", "]"))
    count = 0
    for n in range(24, 30):
        for i in range(n):
            for j in range(n):
                for k in range(n):
                    check(cpp[n][i][j][k] == signs[n][i][j][k], f"Sign mismatch at {(n,i,j,k)}")
                    count += 1
    print(f"All {count:,} archived determinant signs agree with the arithmetic verifier.")


if __name__ == "__main__":
    main()
