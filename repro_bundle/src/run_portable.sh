#!/bin/bash
set -euo pipefail
cd -- "$(dirname -- "$0")"

echo "=== 0. SYSTEM & COMPILER ==="
g++ --version | sed -n '1p'
sha256sum exact_sign_tables.hpp

echo "=== 1. COMPILE ZERO-FLOAT EXACT CERTIFIERS (-Wall -Wextra -O3) ==="
g++ -Wall -Wextra -O3 -std=c++17 verify_cycles_exact.cpp -o verify_cycles_exact
g++ -Wall -Wextra -O3 -fopenmp -std=c++17 certify_dropped_exact.cpp -o certify_dropped_exact
g++ -Wall -Wextra -O3 -fopenmp -std=c++17 cegar_short_arc_exact.cpp ../cadical-rel-2.1.2/build/libcadical.a -o cegar_short_arc_exact

echo "=== 2. AUDIT D=4 V=9 SPHERES (1,296 LINKS + UNIQUENESS) & S_16 CONTROL ROOT ==="
python3 audit_d4_and_s16.py
../test_s16_control

echo "=== 3. RE-VERIFY D=4 M=9 THEOREM A (33,170/33,170 EXACT MODULAR CHECKS) ==="
(cd .. && ./d4v9_certify)

echo "=== 4. ZERO-FLOAT EXACT VERIFICATION OF ENUMERATED CYCLES: (29,29), (29,28), (28,28), (27,27) ==="
./verify_cycles_exact 29 29 ../cycles_poly_L29.txt
./verify_cycles_exact 29 28 ../cycles_poly_L29.txt
./verify_cycles_exact 28 28 ../cycles_poly_L28.txt
./verify_cycles_exact 27 27 ../cycles_poly_L27.txt

echo "=== 5. ZERO-FLOAT EXACT VERIFICATION OF ALL 8 DROPPED PAIRS (59,323,845 VSETS) ==="
./certify_dropped_exact 29 27 ../cycles_poly_L29.txt surv_exact_29_27.txt
./certify_dropped_exact 28 27 ../cycles_poly_L28.txt surv_exact_28_27.txt
./certify_dropped_exact 29 26 ../cycles_poly_L29.txt surv_exact_29_26.txt
./certify_dropped_exact 28 26 ../cycles_poly_L28.txt surv_exact_28_26.txt
./certify_dropped_exact 27 26 ../cycles_poly_L27.txt surv_exact_27_26.txt
./certify_dropped_exact 29 25 ../cycles_poly_L29.txt surv_exact_29_25.txt
./certify_dropped_exact 28 25 ../cycles_poly_L28.txt surv_exact_28_25.txt
./certify_dropped_exact 27 25 ../cycles_poly_L27.txt surv_exact_27_25.txt

echo "=== 6. ZERO-FLOAT POSITIVE CONTROL: VGG S_24 ON SPHERE 146 (MUST RETURN SURVIVED=1) ==="
./cegar_short_arc_exact 24 24 surv_exact_ctrl_s24.txt 50 146
cat surv_exact_ctrl_s24.txt

echo "=== 7. ZERO-FLOAT CEGAR CROSS-CHECKS: (28,28) AND (29,28) ==="
./cegar_short_arc_exact 28 28 surv_exact_28_28.txt 50 -1
./cegar_short_arc_exact 29 28 surv_exact_29_28.txt 50 -1

echo "=== 8. ZERO-FLOAT EXACT CEGAR FOR (26,26), (26,25), (25,25) (263 POLYTOPES EACH) ==="
./cegar_short_arc_exact 26 26 surv_exact_26_26.txt 500 -1
./cegar_short_arc_exact 26 25 surv_exact_26_25.txt 500 -1
./cegar_short_arc_exact 25 25 surv_exact_25_25.txt 500 -1

echo "=== 9. CHECK SURVIVOR FILES ==="
wc -c surv_exact_*.txt
echo "=== ALL ZERO-FLOAT EXACT RERUNS COMPLETED SUCCESSFULLY ==="
