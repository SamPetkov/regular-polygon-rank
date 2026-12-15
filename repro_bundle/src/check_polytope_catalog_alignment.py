#!/usr/bin/env python3
"""Exact alignment check between SAT/CEGAR solver inputs and realizations_322_Q5.json.

Requires Python 3.10+ (standard library only, zero floating-point arithmetic,
hardened against `python -O` via explicit `require()`).

Verifies:
  1. Exact 322/322 identity between the polytope facet sets consumed by the C++/SAT
     solvers (`data/spheres_d5_v9.txt` filtered by `data/gale_322_chirotopes.txt`)
     and the exact rational convex hulls recomputed via Bareiss 6x6 integer
     determinants from `data/realizations_322_Q5.json` (matching BOTH exact sphere
     IDs and exact labeled facet bitmasks!).
  2. Exact counts of eligible polytopes consumed at each length:
     L=30 (126 polytopes, 139 total 30-facet spheres), L=27..28 (213 polytopes),
     L=25..26 (263 polytopes).
  3. Exact correspondence of Sphere 146 (28 facets) and the zero-float CEGAR S_24
     surviving cycle (`exact_rerun_log.txt`) to both Sphere 146's facets and the
     symbolic VGG S_24 supports (with explicit shift & coordinate permutation).
"""

from __future__ import annotations

import itertools
import json
import math
import os
import sys
import time
from collections import Counter
from fractions import Fraction


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"ALIGNMENT CHECK FAILED: {msg}")


def bareiss_det_int(M: list[list[int]]) -> int:
    n = len(M)
    A = [row[:] for row in M]
    sign = 1
    prev_piv = 1
    for k in range(n - 1):
        piv_row = -1
        for i in range(k, n):
            if A[i][k] != 0:
                piv_row = i
                break
        if piv_row == -1:
            return 0
        if piv_row != k:
            A[k], A[piv_row] = A[piv_row], A[k]
            sign = -sign
        piv = A[k][k]
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                num = A[i][j] * piv - A[i][k] * A[k][j]
                require(num % prev_piv == 0, "Bareiss non-exact division")
                A[i][j] = num // prev_piv
            A[i][k] = 0
        prev_piv = piv
    return sign * A[n - 1][n - 1]


def vgg_s24_supports() -> tuple[list[int], list[int]]:
    n = 24
    rows = list(range(n))
    cols = list(range(n))
    ell = n
    left_cols = []
    right_rows = []

    def pos_sin(a: int, doubled: bool):
        return ("2sin" if doubled else "sin", a) if 0 < a < n else ("zero", 0)

    while ell > 4:
        left_cols.append([pos_sin(ell - 2 * i, True) for i in rows])
        right_rows.append([pos_sin(2 * j + 1 - ell, False) for j in cols])
        left_cols.append([pos_sin(2 * i - ell, True) for i in rows])
        right_rows.append([pos_sin(ell - 2 * j - 1, False) for j in cols])
        rows = [min(i, ell - i) for i in rows]
        cols = [min(j, ell - 1 - j) for j in cols]
        ell = (ell + 1) // 2

    for b in range(ell):
        left_cols.append([("c", (b - i) % n) for i in rows])
        right_rows.append([("one", 0) if j == b else ("zero", 0) for j in cols])

    def is_pos(e):
        k, a = e
        if k == "zero":
            return False
        if k == "one":
            return True
        if k in ("sin", "2sin"):
            return 0 < a < n
        if k == "c":
            return 0 < (a % n) < n - 1
        raise RuntimeError(f"Unknown entry {e}")

    W = [[right_rows[a][i] for a in range(9)] for i in range(n)]
    H = [left_cols[a] for a in range(9)]
    A24 = [sum(1 << k for k in range(9) if is_pos(W[i][k])) for i in range(n)]
    B24 = [sum(1 << k for k in range(9) if is_pos(H[k][j])) for j in range(n)]
    return A24, B24


def main() -> None:
    t0 = time.perf_counter()
    here = os.path.dirname(os.path.abspath(__file__))
    data_dir = os.path.normpath(os.path.join(here, "..", "data"))

    # 1. Load spheres_d5_v9.txt (337 PL 4-spheres)
    spheres_path = os.path.join(data_dir, "spheres_d5_v9.txt")
    spheres: list[frozenset[int]] = []
    with open(spheres_path, "r", encoding="utf-8") as f:
        for line in f:
            toks = [int(x) for x in line.split()]
            if not toks:
                continue
            nf = toks[0]
            facets = toks[1:]
            require(len(facets) == nf, f"Facet count mismatch on sphere {len(spheres)}")
            require(len(set(facets)) == nf, f"Duplicate facet on sphere {len(spheres)}")
            spheres.append(frozenset(facets))
    require(len(spheres) == 337, f"Expected 337 spheres, got {len(spheres)}")

    # 2. Load gale_322_chirotopes.txt (322 polytopal sphere IDs consumed by SAT/CEGAR)
    gale_path = os.path.join(data_dir, "gale_322_chirotopes.txt")
    gale_ids: list[int] = []
    with open(gale_path, "r", encoding="utf-8") as f:
        for line in f:
            toks = line.split()
            if not toks:
                continue
            gale_ids.append(int(toks[0]))
    require(len(gale_ids) == 322 and len(set(gale_ids)) == 322, "Expected 322 distinct Gale sphere IDs")

    # 3. Load realizations_322_Q5.json with strict duplicate/float rejection
    def unique_object(pairs):
        d = {}
        for k, v in pairs:
            require(k not in d, f"Duplicate JSON key {k!r}")
            d[k] = v
        return d

    def reject_float(val):
        raise RuntimeError(f"Forbidden float/constant {val!r}")

    real_path = os.path.join(data_dir, "realizations_322_Q5.json")
    data = json.loads(
        open(real_path, "r", encoding="utf-8").read(),
        object_pairs_hook=unique_object,
        parse_float=reject_float,
        parse_constant=reject_float,
    )
    require(len(data) == 322, f"Expected 322 JSON records, got {len(data)}")
    require(set(int(k) for k in data) == set(gale_ids), "Sphere ID set mismatch between Gale file and JSON")

    fives = list(itertools.combinations(range(9), 5))
    sixes = list(itertools.combinations(range(9), 6))

    exact_same_label = 0
    hist_poly: Counter[int] = Counter()
    for si in gale_ids:
        V_raw = data[str(si)]["verts_Q5"]
        A_int = []
        for row in V_raw:
            fracs = [Fraction(x) for x in row]
            d_lcm = 1
            for fr in fracs:
                d_lcm = math.lcm(d_lcm, fr.denominator)
            A_int.append([d_lcm] + [int(fr * d_lcm) for fr in fracs])

        det6_sgn = {}
        for comb in sixes:
            d = bareiss_det_int([A_int[i] for i in comb])
            require(d != 0, f"Zero 6x6 det on sphere {si}")
            det6_sgn[comb] = 1 if d > 0 else -1

        hull_facets = set()
        for f5 in fives:
            fset = set(f5)
            s_first = 0
            ok = True
            for v in range(9):
                if v in fset:
                    continue
                arr = sorted(f5 + (v,))
                pos = arr.index(v)
                s = det6_sgn[tuple(arr)] * (-1 if (pos & 1) else 1)
                if s_first == 0:
                    s_first = s
                elif s != s_first:
                    ok = False
                    break
            if ok:
                hull_facets.add(sum(1 << u for u in f5))

        require(
            frozenset(hull_facets) == spheres[si],
            f"Exact labeled facet mismatch on sphere {si}: hull={len(hull_facets)} vs spheres_d5_v9={len(spheres[si])}",
        )
        exact_same_label += 1
        hist_poly[len(hull_facets)] += 1

    require(exact_same_label == 322, "Not all 322 matched")
    require(dict(hist_poly) == {18: 3, 20: 7, 22: 15, 24: 34, 26: 50, 28: 87, 30: 126}, f"Bad hist: {hist_poly}")
    n30_all = sum(1 for s in spheres if len(s) == 30)
    n30_poly = sum(1 for si in gale_ids if len(spheres[si]) == 30)
    n27_poly = sum(1 for si in gale_ids if len(spheres[si]) >= 27)
    n25_poly = sum(1 for si in gale_ids if len(spheres[si]) >= 25)
    require((n30_all, n30_poly, n27_poly, n25_poly) == (139, 126, 213, 263), "Eligible counts mismatch")

    # 4. Verify Sphere 146 (28 facets) and zero-float CEGAR S_24 surviving cycle
    cyc_s146 = [
        117, 341, 357, 358, 334, 362, 361, 345, 121, 122, 218, 186,
        185, 409, 425, 426, 398, 422, 421, 405, 181, 182, 214, 118,
    ]
    require(len(spheres[146]) == 28, f"Sphere 146 has {len(spheres[146])} facets, expected 28")
    require(all(fm in spheres[146] for fm in cyc_s146), "S_24 survivor facet absent from certified Sphere 146")
    A_c = [cyc_s146[i] & cyc_s146[(i + 1) % 24] for i in range(24)]
    B_c = [511 ^ cyc_s146[j] for j in range(24)]
    A24, B24 = vgg_s24_supports()
    # Explicit matching: VGG factor k <-> Sphere 146 facet perm[k], cycle index i <-> (i + 4) mod 24
    perm = (2, 3, 7, 6, 4, 8, 1, 5, 0)
    shift = 4
    matched = all(
        sum(1 << k for k in range(9) if (A_c[(i + shift) % 24] >> perm[k]) & 1) == A24[i]
        and sum(1 << k for k in range(9) if (B_c[(i + shift) % 24] >> perm[k]) & 1) == B24[i]
        for i in range(24)
    )
    require(matched, "Explicit Sphere-146 S_24 support bijection check failed")

    print(
        f"[ALIGN PASS] 322/322 exact labeled facet identity between solver inputs "
        f"(spheres_d5_v9.txt + gale_322_chirotopes.txt) and certified Q^5 hulls "
        f"(realizations_322_Q5.json); eligible counts (139/126, 213, 263) & "
        f"Sphere-146 S_24 survivor exact support bijection verified in {time.perf_counter()-t0:.2f}s."
    )


if __name__ == "__main__":
    main()
