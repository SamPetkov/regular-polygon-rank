#!/usr/bin/env python3
"""Standalone ZERO-FLOAT exact certificate verifier for NR-01 (25 <= n <= 32).

SCOPE AND EVIDENTIARY BOUNDARY (stated explicitly):
  Requires Python 3.10 or later (tested with Python 3.14; uses math.lcm and
  int.bit_count()). This pure Python standard-library script independently
  verifies the finite exact algebraic, rational, and combinatorial witnesses
  bundled alongside the manuscript using ZERO floating-point operations in any
  mathematical decision:
    1. Exact algebraic rank-10 upper bounds rank_+(S_n) <= 10 for n in 25..32
       via 6,540 exact polynomial identities (2W)(2H) = 4 S_n in Z[x]/(x^{2n}+1)
       plus exact integer-angle nonnegativity (and 576 identities for S_24).
    2. Complete pigeonhole certification of all 322 combinatorial types of
       simplicial 5-polytopes on 9 vertices from anc/realizations_322_Q5.json:
       strict duplicate-free and float-rejecting JSON parsing (unique_object,
       parse_float/parse_constant rejection, list type checks), duplicate-ID
       checks, 27,048 exact Bareiss 6x6 integer determinants (all strictly
       nonzero), explicit 9-vertex hull check (vertex_mask == 511, zero
       interior vertices), closed 4-pseudomanifold ridge incidence (== 2),
       exact positive-diagonal Gale transform verification [1|V]^T diag(w) G = 0
       over Q_{>0}^9, Gale 3x3 facet agreement, exact facet histogram
       {18:3, 20:7, 22:15, 24:34, 26:50, 28:87, 30:126}, and exact S_9
       canonicalization (0 isomorphic pairs).
    3. Zero-float exact cyclotomic reduction mod Phi_{2n}(z) + 200-bit Sturm-
       isolated Chebyshev integer interval arithmetic for n in 24..29. The
       resulting lookup table decides strict positivity Delta_n > 0 identically
       for every congruence-compatible tuple; on the admissible domain with
       both diagonal slack entries positive (1 <= t1, t2 <= n-2) and distinct
       row/column indices, it additionally records the complete three-valued
       sign in {-1, 0, +1}, while entries outside that domain (where strict
       positivity is impossible) are zero-initialized. Also certifies exact
       palindromic symmetry and exact nonzero slack-determinant gap floors.
    4. McMullen Dual UBT capacities + corrected exact VGG S_24 support positive
       control (exact zero-entry handling via entry_is_positive, exact support
       equality on all 576 cells, all 1,504 singleton-pair comparisons via exact
       integer sign & interval arithmetic: 0 violations, 0 zero determinants,
       max determinant in (-0.0133841188, -0.0133841187)).
    5. Authenticated exact verification of all 395 canonical polytopal 29-cycles
       in anc/exact_cycles_29.txt (pinned external SHA-256): validates 5-bit
       distinct facets, 4-bit consecutive ridges, explicit S_9 embedding into
       certified 30-facet polytopes from Pillar 2, exact dihedral+S_9 uniqueness
       (395/395 distinct), and zero-float refutation at n=29 (sup=0, det=395)
       and L=29 -> n=28 (sup=0, det=22,910 drop-and-edge choices), enforcing
       the exact separated witness distribution.

  NOTE: Reproduction of the exhaustive lower-bound searches (4D sphere/shadow
  cover and 33,170 modular checks for Theorem A, 139 SAT refutations at L=30
  for Theorem B, completeness of L=27..29 cycle enumerations, the 8 dropped-
  vertex pairs, the 3 CEGAR searches for (26,26), (26,25), (25,25), and the
  perturbed Sphere-146 S_24 SAT survivor check) additionally requires compiling
  and running the separate C++/SAT solver programs in the external
  reproducibility bundle.

Hardened against `python -O`: all checks use explicit `require(cond, msg)`
raising RuntimeError rather than `assert`.
"""

from __future__ import annotations

import hashlib
import itertools
import json
import math
import os
import sys
import time
from collections import Counter
from fractions import Fraction

EXPECTED_REALIZATIONS_SHA256 = "eedf7f6f6c94d71dd2a35ec04720e51d5c11412df23c7a58a7e58007f7636b9d"
EXPECTED_CYCLES_29_SHA256 = "5f1fa00ac642450eb3382c1f3dfb5a6312e26c4ada9af88c72122d0f44b525c4"


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f"VERIFICATION FAILED: {msg}")


# ---------------------------------------------------------------------------
# Pillar 1: Exact algebraic upper bounds in Z[x]/(x^{2n} + 1)
# ---------------------------------------------------------------------------

def upper_bound_formula(n: int) -> int:
    k = (n - 1).bit_length()
    return 2 * k - (1 if n <= 3 * (1 << (k - 2)) else 0)


def vgg_exact_expressions(n: int):
    """Zero-aware Vandaele-Gillis-Glineur folding construction (integer angles)."""
    rows = list(range(n))
    cols = list(range(n))
    ell = n
    left_cols = []
    right_rows = []

    def pos_sin(a: int, doubled: bool):
        require(-n <= a <= n, f"Fold angle out of [-n, n]: {a} for n={n}")
        if 0 < a < n:
            return ("2sin" if doubled else "sin", a)
        return ("zero", 0)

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

    r = len(left_cols)
    require(r == upper_bound_formula(n), f"Unexpected rank {r} for n={n}")
    W = [[right_rows[a][i] for a in range(r)] for i in range(n)]
    H = [left_cols[a] for a in range(r)]
    return W, H


def entry_is_positive(entry: tuple[str, int], n: int) -> bool:
    """Exact strict-positivity predicate for symbolic VGG entries (handles c_0 = c_{n-1} = 0)."""
    kind, a = entry
    if kind == "zero":
        return False
    if kind == "one":
        return True
    if kind in ("sin", "2sin"):
        require(0 < a < n, f"Invalid sine angle {a} for n={n}")
        return True
    if kind == "c":
        t = a % n
        return 0 < t < n - 1
    raise RuntimeError(f"Unknown entry kind: {kind}")


def poly_add_mod(p: list[int], q: list[int], mod_deg: int) -> list[int]:
    return [p[i] + q[i] for i in range(mod_deg)]


def poly_mul_mod(p: list[int], q: list[int], mod_deg: int) -> list[int]:
    res = [0] * mod_deg
    for i, a in enumerate(p):
        if a == 0:
            continue
        for j, b in enumerate(q):
            if b == 0:
                continue
            k = i + j
            if k < mod_deg:
                res[k] += a * b
            else:
                res[k - mod_deg] -= a * b
    return res


def monomial_mod(k: int, coeff: int, mod_deg: int) -> list[int]:
    k %= 2 * mod_deg
    p = [0] * mod_deg
    if k < mod_deg:
        p[k] = coeff
    else:
        p[k - mod_deg] = -coeff
    return p


def two_sin_poly(a: int, n: int) -> list[int]:
    mod_deg = 2 * n
    return poly_add_mod(
        monomial_mod(2 * a - n, 1, mod_deg),
        monomial_mod(-2 * a - n, -1, mod_deg),
        mod_deg,
    )


def two_entry_poly(entry: tuple[str, int], n: int) -> list[int]:
    kind, a = entry
    mod_deg = 2 * n
    if kind == "zero":
        return [0] * mod_deg
    if kind == "one":
        return monomial_mod(0, 2, mod_deg)
    if kind == "sin":
        require(0 < a < n, f"Non-positive sin angle {a} for n={n}")
        return two_sin_poly(a, n)
    if kind == "2sin":
        require(0 < a < n, f"Non-positive 2sin angle {a} for n={n}")
        return [2 * v for v in two_sin_poly(a, n)]
    if kind == "c":
        t = a % n
        if t == 0 or t == n - 1:
            return [0] * mod_deg
        require(0 < t < n - 1, f"Invalid c angle {t} for n={n}")
        return poly_mul_mod(two_sin_poly(t, n), two_sin_poly(t + 1, n), mod_deg)
    raise RuntimeError(f"Unknown entry kind: {kind}")


def verify_upper_bounds() -> None:
    t0 = time.perf_counter()
    total_25_32 = 0
    for n in [24, 25, 26, 27, 28, 29, 30, 31, 32]:
        W_expr, H_expr = vgg_exact_expressions(n)
        r = len(W_expr[0])
        expected_r = 9 if n == 24 else 10
        require(r == expected_r, f"Expected r={expected_r} for n={n}, got {r}")
        require(len(W_expr) == n and len(H_expr) == r and len(H_expr[0]) == n, "Shape mismatch")
        mod_deg = 2 * n
        Wp = [[two_entry_poly(e, n) for e in row] for row in W_expr]
        Hp = [[two_entry_poly(e, n) for e in row] for row in H_expr]
        c_poly = []
        for t in range(n):
            if t == 0 or t == n - 1:
                c_poly.append([0] * mod_deg)
            else:
                p = poly_mul_mod(two_sin_poly(t, n), two_sin_poly(t + 1, n), mod_deg)
                c_poly.append([2 * v for v in p])
        ok = 0
        for i in range(n):
            for j in range(n):
                acc = [0] * mod_deg
                for k in range(r):
                    if any(Wp[i][k]) and any(Hp[k][j]):
                        acc = poly_add_mod(acc, poly_mul_mod(Wp[i][k], Hp[k][j], mod_deg), mod_deg)
                require(acc == c_poly[(i - j) % n], f"Identity mismatch at n={n}, ({i},{j})")
                ok += 1
        if n >= 25:
            total_25_32 += ok
    require(total_25_32 == 6540, f"Expected 6540 identities for n=25..32, got {total_25_32}")
    print(f"[PASS 1/5] Exact Z[x]/(x^{{2n}}+1) upper bounds: 6,540/6,540 (n=25..32, r=10) + 576/576 (S_24, r=9) in {time.perf_counter()-t0:.2f}s")


# ---------------------------------------------------------------------------
# Pillar 2: Complete certification of all 322 simplicial 5-polytopes on 9 verts
# ---------------------------------------------------------------------------

def exact_det3(a: list[int], b: list[int], c: list[int]) -> int:
    return (
        a[0] * (b[1] * c[2] - b[2] * c[1])
        - a[1] * (b[0] * c[2] - b[2] * c[0])
        + a[2] * (b[0] * c[1] - b[1] * c[0])
    )


def bareiss_det_int(mat: list[list[int]]) -> int:
    n = len(mat)
    a = [row[:] for row in mat]
    sign = 1
    prev_piv = 1
    for k in range(n - 1):
        piv = k
        while piv < n and a[piv][k] == 0:
            piv += 1
        if piv == n:
            return 0
        if piv != k:
            a[k], a[piv] = a[piv], a[k]
            sign = -sign
        pk = a[k][k]
        for i in range(k + 1, n):
            aik = a[i][k]
            for j in range(k + 1, n):
                num = pk * a[i][j] - aik * a[k][j]
                require(num % prev_piv == 0, "Bareiss divisibility invariant violated")
                a[i][j] = num // prev_piv
        prev_piv = pk
    return sign * a[n - 1][n - 1]


def verify_positive_gale_transform(A_frac: list[list[Fraction]], G: list[list[int]], si: int) -> None:
    """Certify literally over Q that there exists w in Q_{>0}^9 with [1 | V]^T diag(w) G = 0."""
    # RREF of A_frac^T (6 x 9) -> exact 9 x 3 nullspace basis B
    M = [[A_frac[i][j] for i in range(9)] for j in range(6)]
    pivs: list[int] = []
    r = 0
    for c in range(9):
        piv = None
        for rr in range(r, 6):
            if M[rr][c] != 0:
                piv = rr
                break
        if piv is None:
            continue
        M[r], M[piv] = M[piv], M[r]
        inv = Fraction(1, M[r][c])
        M[r] = [x * inv for x in M[r]]
        for rr in range(6):
            if rr != r and M[rr][c] != 0:
                fac = M[rr][c]
                M[rr] = [M[rr][cc] - fac * M[r][cc] for cc in range(9)]
        pivs.append(c)
        r += 1
    require(len(pivs) == 6, f"Matrix [1|V] does not have rank 6 on {si}")
    free = [c for c in range(9) if c not in pivs]
    basis = []
    for fc in free:
        vec = [Fraction(0)] * 9
        vec[fc] = Fraction(1)
        for ri, pc in enumerate(pivs):
            vec[pc] = -M[ri][fc]
        basis.append(vec)
    B = [[basis[k][i] for k in range(3)] for i in range(9)]

    # Solve (B[i] @ T) x G[i] = 0 for 3x3 linear alignment T
    eqs: list[list[Fraction]] = []
    for i in range(9):
        bi = B[i]
        gi = G[i]
        for c1, c2, g1, g2 in ((1, 2, gi[2], -gi[1]), (2, 0, gi[0], -gi[2]), (0, 1, gi[1], -gi[0])):
            row = [Fraction(0)] * 9
            for a in range(3):
                row[a * 3 + c1] += bi[a] * g1
                row[a * 3 + c2] += bi[a] * g2
            if any(row):
                eqs.append(row)
    epivs: list[int] = []
    er = 0
    for c in range(9):
        piv = None
        for rr in range(er, len(eqs)):
            if eqs[rr][c] != 0:
                piv = rr
                break
        if piv is None:
            continue
        eqs[er], eqs[piv] = eqs[piv], eqs[er]
        inv = Fraction(1, eqs[er][c])
        eqs[er] = [x * inv for x in eqs[er]]
        for rr in range(len(eqs)):
            if rr != er and eqs[rr][c] != 0:
                fac = eqs[rr][c]
                eqs[rr] = [eqs[rr][cc] - fac * eqs[er][cc] for cc in range(9)]
        epivs.append(c)
        er += 1
    require(len(epivs) == 8, f"Gale alignment system rank {len(epivs)} != 8 on {si}")
    fc = [c for c in range(9) if c not in epivs][0]
    tvec = [Fraction(0)] * 9
    tvec[fc] = Fraction(1)
    for ri, pc in enumerate(epivs):
        tvec[pc] = -eqs[ri][fc]
    T = [[tvec[a * 3 + b] for b in range(3)] for a in range(3)]

    ws: list[Fraction] = []
    for i in range(9):
        hi = [sum(B[i][a] * T[a][b] for a in range(3)) for b in range(3)]
        nz_k = [k for k in range(3) if G[i][k] != 0]
        require(len(nz_k) > 0, f"Zero Gale vector at row {i} on {si}")
        wi = hi[nz_k[0]] / G[i][nz_k[0]]
        require(all(hi[k] == wi * G[i][k] for k in range(3)), f"Gale proportionality failed on {si}")
        ws.append(wi)
    if ws[0] < 0:
        ws = [-w for w in ws]
    require(all(w > 0 for w in ws), f"Non-positive Gale rescaling weights on {si}")
    for j in range(6):
        for col in range(3):
            total = sum(A_frac[i][j] * ws[i] * G[i][col] for i in range(9))
            require(total == 0, f"Nullspace identity [1|V]^T diag(w) G != 0 on {si}")


def canonical_sphere_9(facets: list[int]) -> tuple[int, ...]:
    deg = [0] * 9
    pair_cnt = [[0] * 9 for _ in range(9)]
    for f in facets:
        bits = [v for v in range(9) if (f >> v) & 1]
        for a in range(len(bits)):
            u = bits[a]
            deg[u] += 1
            for b in range(a + 1, len(bits)):
                w = bits[b]
                pair_cnt[u][w] += 1
                pair_cnt[w][u] += 1
    inv = [(deg[i], tuple(sorted(pair_cnt[i][j] for j in range(9) if j != i))) for i in range(9)]
    order = sorted(range(9), key=lambda i: inv[i])
    buckets = []
    i = 0
    while i < 9:
        j = i + 1
        while j < 9 and inv[order[j]] == inv[order[i]]:
            j += 1
        buckets.append((i, j))
        i = j

    best = None
    perm = [0] * 9

    def dfs(bi: int) -> None:
        nonlocal best
        if bi == len(buckets):
            cur = []
            for f in facets:
                nf = 0
                for v in range(9):
                    if (f >> v) & 1:
                        nf |= 1 << perm[v]
                cur.append(nf)
            cur.sort()
            tcur = tuple(cur)
            if best is None or tcur < best:
                best = tcur
            return
        l, r = buckets[bi]
        for p in itertools.permutations(range(l, r)):
            for k in range(r - l):
                perm[order[l + k]] = p[k]
            dfs(bi + 1)

    dfs(0)
    require(best is not None, "Canonicalization failed")
    return best


def verify_322_polytopes(anc_dir: str) -> dict[int, frozenset[int]]:
    t0 = time.perf_counter()
    path = os.path.join(anc_dir, "realizations_322_Q5.json")
    require(os.path.isfile(path), f"Missing {path}")
    raw = open(path, "rb").read()
    sha = hashlib.sha256(raw).hexdigest()
    require(sha == EXPECTED_REALIZATIONS_SHA256, f"realizations_322_Q5.json SHA-256 mismatch: {sha}")

    def unique_object(pairs):
        result = {}
        for k, v in pairs:
            require(k not in result, f"Duplicate JSON key {k!r}")
            result[k] = v
        return result

    def reject_float(value):
        raise RuntimeError(f"VERIFICATION FAILED: Forbidden JSON float/constant {value!r}")

    data = json.loads(
        raw.decode("utf-8"),
        object_pairs_hook=unique_object,
        parse_float=reject_float,
        parse_constant=reject_float,
    )
    require(isinstance(data, dict) and len(data) == 322, f"Expected 322 polytopes, got {len(data)}")

    triples = list(itertools.combinations(range(9), 3))
    quads = list(itertools.combinations(range(9), 4))
    fives = list(itertools.combinations(range(9), 5))
    sixes = list(itertools.combinations(range(9), 6))

    facet_hist: Counter[int] = Counter()
    canon_seen: set[tuple[int, ...]] = set()
    poly_map: dict[int, frozenset[int]] = {}

    for key, rec in data.items():
        require(isinstance(key, str) and key.isdigit(), f"Invalid sphere key {key!r}")
        si = int(key)
        require(si not in poly_map, f"Duplicate numerical sphere ID {si}")
        require(isinstance(rec, dict), f"Polytope record {si} is not an object")
        G = rec["gale_Z3"]
        V_raw = rec["verts_Q5"]
        require(
            isinstance(G, list)
            and len(G) == 9
            and all(isinstance(row, list) and len(row) == 3 and all(type(x) is int for x in row) for row in G),
            f"Non-integer or non-list Gale entry on {si}",
        )
        require(
            isinstance(V_raw, list)
            and len(V_raw) == 9
            and all(isinstance(row, list) and len(row) == 5 and all(type(x) in (str, int) for x in row) for row in V_raw),
            f"Invalid Q^5 coordinate type on {si}",
        )

        A_frac: list[list[Fraction]] = []
        A_int: list[list[int]] = []
        for row in V_raw:
            fracs = [Fraction(x) for x in row]
            A_frac.append([Fraction(1)] + fracs)
            d_lcm = 1
            for fr in fracs:
                d_lcm = math.lcm(d_lcm, fr.denominator)
            require(d_lcm > 0, "Non-positive LCM")
            A_int.append([d_lcm] + [int(fr * d_lcm) for fr in fracs])

        det6_sgn: dict[tuple[int, ...], int] = {}
        for comb in sixes:
            d = bareiss_det_int([A_int[i] for i in comb])
            require(d != 0, f"Degenerate 6-tuple {comb} on polytope {si}")
            det6_sgn[comb] = 1 if d > 0 else -1

        poly_facets: list[int] = []
        for f5 in fives:
            fset = set(f5)
            s_first = 0
            all_same = True
            for v in range(9):
                if v in fset:
                    continue
                arr = sorted(f5 + (v,))
                pos = arr.index(v)
                s = det6_sgn[tuple(arr)] * (-1 if (pos & 1) else 1)
                if s_first == 0:
                    s_first = s
                elif s != s_first:
                    all_same = False
                    break
            if all_same:
                poly_facets.append(sum(1 << u for u in f5))

        # Explicit 9-vertex hull check (B-20: zero interior vertices!)
        vertex_mask = 0
        for fm in poly_facets:
            require(0 <= fm < 512 and fm.bit_count() == 5, f"Bad facet mask {fm} on {si}")
            vertex_mask |= fm
        require(vertex_mask == 511, f"Configuration {si} has fewer than 9 convex-hull vertices (mask={vertex_mask})")

        # Closed simplicial 4-pseudomanifold ridge incidence == 2
        ridges: Counter[int] = Counter()
        for fm in poly_facets:
            for v in range(9):
                if (fm >> v) & 1:
                    ridges[fm ^ (1 << v)] += 1
        require(set(ridges.values()) == {2}, f"Not closed 4-pseudomanifold on {si}")

        # Exact positive-diagonal Gale transform identity [1|V]^T diag(w) G = 0 (B-21)
        verify_positive_gale_transform(A_frac, G, si)

        # Cross-check Gale 3x3 positive-spanning facet set
        g_dets = {}
        for t3 in triples:
            d3 = exact_det3(G[t3[0]], G[t3[1]], G[t3[2]])
            require(d3 != 0, f"Zero Gale 3x3 det on {si}")
            g_dets[t3] = 1 if d3 > 0 else -1
        gale_facets = []
        for a, b, c, d in quads:
            s0 = g_dets[(b, c, d)]
            s1 = -g_dets[(a, c, d)]
            s2 = g_dets[(a, b, d)]
            s3 = -g_dets[(a, b, c)]
            if s0 == s1 == s2 == s3:
                gale_facets.append(((1 << a) | (1 << b) | (1 << c) | (1 << d)) ^ 511)
        require(frozenset(poly_facets) == frozenset(gale_facets), f"Gale vs Q^5 facet mismatch on {si}")

        ck = canonical_sphere_9(poly_facets)
        require(ck not in canon_seen, f"Duplicate isomorphic polytope at {si}")
        canon_seen.add(ck)
        facet_hist[len(poly_facets)] += 1
        poly_map[si] = frozenset(poly_facets)

    expected_hist = {18: 3, 20: 7, 22: 15, 24: 34, 26: 50, 28: 87, 30: 126}
    require(len(poly_map) == 322, f"Expected 322 unique IDs, got {len(poly_map)}")
    require(dict(sorted(facet_hist.items())) == expected_hist, f"Unexpected facet hist: {dict(facet_hist)}")
    require(146 in poly_map and len(poly_map[146]) == 28, "Sphere 146 positive-control polytope missing")
    print(f"[PASS 2/5] Exact Q^5 polytope catalog: 322/322 simplicial, 9/9 extreme vertices, exact Gale nullspace, 0 isomorphic pairs in {time.perf_counter()-t0:.2f}s")
    return poly_map


# ---------------------------------------------------------------------------
# Pillar 3: ZERO-FLOAT Cyclotomic + Sturm-Isolated Chebyshev Exact Sign Tables
# ---------------------------------------------------------------------------

def _poly_trim(p: list[int]) -> list[int]:
    while p and p[-1] == 0:
        p.pop()
    return p


def _poly_mul(a: list[int], b: list[int]) -> list[int]:
    if not a or not b:
        return []
    r = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                if y:
                    r[i + j] += x * y
    return _poly_trim(r)


def _poly_sub(a: list[int], b: list[int]) -> list[int]:
    m = max(len(a), len(b))
    return _poly_trim([(a[i] if i < len(a) else 0) - (b[i] if i < len(b) else 0) for i in range(m)])


def _poly_divmod_monic(a: list[int], b: list[int]) -> tuple[list[int], list[int]]:
    require(len(b) > 0 and b[-1] == 1, "Divisor must be monic")
    r = a[:]
    db = len(b) - 1
    q = [0] * max(0, len(a) - db)
    while len(r) - 1 >= db:
        lead = r[-1]
        shift = len(r) - 1 - db
        q[shift] = lead
        for i in range(db + 1):
            r[shift + i] -= lead * b[i]
        _poly_trim(r)
    return _poly_trim(q), r


def cyclotomic_poly(m: int) -> list[int]:
    phis: dict[int, list[int]] = {}
    divs = [d for d in range(1, m + 1) if m % d == 0]
    for d in divs:
        p = [-1] + [0] * (d - 1) + [1]
        for k in divs:
            if k < d and d % k == 0:
                p, rem = _poly_divmod_monic(p, phis[k])
                require(rem == [], f"Cyclotomic division remainder nonzero for ({d},{k})")
        phis[d] = p
    prod = [1]
    for d in divs:
        prod = _poly_mul(prod, phis[d])
    require(prod == [-1] + [0] * (m - 1) + [1], f"Cyclotomic product identity failed for m={m}")
    return phis[m]


def two_cn_poly(t: int, n: int, phi: list[int]) -> list[int]:
    t %= n
    if t == 0 or t == n - 1:
        return []
    p = [0] * n
    for exp, sgn in ((1, 1), (-1, 1), (2 * t + 1, -1), (-(2 * t + 1), -1)):
        e = exp % (2 * n)
        if e < n:
            p[e] += sgn
        else:
            p[e - n] -= sgn
    _, rem = _poly_divmod_monic(_poly_trim(p), phi)
    return rem


def cheb_Q(k: int) -> list[int]:
    """Exact integer polynomial Q_k(x) = U_k(x/2), whose roots are 2*cos(j*pi/(k+1)), j=1..k."""
    q_prev = [1]
    if k == 0:
        return q_prev
    q_cur = [0, 1]
    for _ in range(1, k):
        q_next = [0] + q_cur[:]
        for i, v in enumerate(q_prev):
            q_next[i] -= v
        q_prev, q_cur = q_cur, _poly_trim(q_next)
    return q_cur


def eval_poly_dyadic(poly: list[int], num: int, shift: int) -> int:
    deg = len(poly) - 1
    acc = 0
    num_pow = 1
    for i, coeff in enumerate(poly):
        if coeff:
            acc += coeff * num_pow * (1 << ((deg - i) * shift))
        num_pow *= num
    return acc


def sturm_root_count(poly: list[int], a_frac: Fraction, b_frac: Fraction) -> int:
    def rem_frac(a: list[Fraction], b: list[Fraction]) -> list[Fraction]:
        r = a[:]
        while r and r[-1] == 0:
            r.pop()
        db = len(b) - 1
        lb = b[-1]
        while len(r) - 1 >= db:
            fac = r[-1] / lb
            sh = len(r) - 1 - db
            for i in range(db + 1):
                r[sh + i] -= fac * b[i]
            while r and r[-1] == 0:
                r.pop()
        return r

    seq = [[Fraction(x) for x in poly], [Fraction(i * poly[i]) for i in range(1, len(poly))]]
    while len(seq[-1]) > 1:
        rem = rem_frac(seq[-2], seq[-1])
        if not rem:
            break
        seq.append([-x for x in rem])

    def var_at(x: Fraction) -> int:
        vals = []
        for p in seq:
            v = Fraction(0)
            for c in reversed(p):
                v = v * x + c
            if v != 0:
                vals.append(1 if v > 0 else -1)
        return sum(1 for i in range(len(vals) - 1) if vals[i] != vals[i + 1])

    return var_at(a_frac) - var_at(b_frac)


def isolate_2cos_pi_over_n(n: int, bits: int = 200) -> tuple[int, int, int]:
    Q = cheb_Q(n - 1)
    m0 = Fraction(2 * n * n - 20, n * n)
    b0 = Fraction(2, 1)
    require(sturm_root_count(Q, m0, b0) == 1, f"Sturm root count != 1 on [m0, 2] for n={n}")
    sh = 16
    lo = (m0.numerator << sh) // m0.denominator
    hi = 2 << sh
    require(
        sturm_root_count(Q, Fraction(lo, 1 << sh), Fraction(hi, 1 << sh)) == 1,
        f"Dyadic Sturm isolation failed for n={n}",
    )
    require(eval_poly_dyadic(Q, lo, sh) < 0 < eval_poly_dyadic(Q, hi, sh), f"Endpoint sign fail for n={n}")
    while hi - lo > 1:
        mid = (lo + hi) >> 1
        s = eval_poly_dyadic(Q, mid, sh)
        require(s != 0, f"Unexpected dyadic root for n={n}")
        if s < 0:
            lo = mid
        else:
            hi = mid
    while sh < bits:
        lo <<= 1
        hi <<= 1
        sh += 1
        mid = (lo + hi) >> 1
        s = eval_poly_dyadic(Q, mid, sh)
        require(s != 0, f"Unexpected dyadic root for n={n}")
        if s < 0:
            lo = mid
        else:
            hi = mid
    require(hi - lo == 1, "Final dyadic enclosure width != 1 ulp")
    return lo, hi, sh


def iv_sub(a: tuple[int, int], b: tuple[int, int]) -> tuple[int, int]:
    return (a[0] - b[1], a[1] - b[0])


def iv_mul_scaled(a: tuple[int, int], b: tuple[int, int], sh: int) -> tuple[int, int]:
    prods = (a[0] * b[0], a[0] * b[1], a[1] * b[0], a[1] * b[1])
    mask = (1 << sh) - 1
    return (min(prods) >> sh, (max(prods) + mask) >> sh)


def build_and_verify_exact_sign_tables():
    t0 = time.perf_counter()
    sh = 200
    expected_unord_zeros = {24: 28, 25: 0, 26: 22, 27: 0, 28: 24, 29: 0}
    expected_ord_zeros = {24: 56, 25: 0, 26: 42, 27: 0, 28: 48, 29: 0}
    expected_tuples = {
        24: (1, 1, 0, 2),
        25: (1, 1, 0, 2),
        26: (1, 1, 0, 2),
        27: (1, 1, 0, 2),
        28: (2, 4, 8, 26),
        29: (2, 4, 8, 27),
    }
    expected_floors = {
        24: Fraction(45650736643, 10**13),
        25: Fraction(38860531025, 10**13),
        26: Fraction(33284397193, 10**13),
        27: Fraction(28671459461, 10**13),
        28: Fraction(18884427123, 10**13),
        29: Fraction(7875488317, 10**13),
    }

    exact_signs: dict[int, list[list[list[int]]]] = {}
    cn_intervals: dict[int, list[tuple[int, int]]] = {}
    global_floor = Fraction(10**9, 1)

    for n in range(24, 30):
        phi = cyclotomic_poly(2 * n)
        c_poly = [two_cn_poly(t, n, phi) for t in range(n)]
        # Exact algebraic palindromic symmetry c_n(t) == c_n(n-1-t) mod Phi_{2n}(z)
        for t in range(n):
            require(c_poly[t] == c_poly[(n - 1 - t) % n], f"Exact palindromic symmetry failed at n={n}, t={t}")

        x_lo, x_hi, got_sh = isolate_2cos_pi_over_n(n, bits=sh)
        require(got_sh == sh, "Shift mismatch")
        C: list[tuple[int, int]] = [(2 << sh, 2 << sh), (x_lo, x_hi)]
        for k in range(1, n):
            C.append(iv_sub(iv_mul_scaled(C[1], C[k], sh), C[k - 1]))
        require(C[n][0] <= -(2 << sh) <= C[n][1], f"Chebyshev C_n fails to enclose -2 at n={n}")

        cn_iv: list[tuple[int, int]] = [(0, 0)] * n
        for t in range(1, n - 1):
            idx = 2 * t + 1
            if idx > n:
                idx = 2 * n - idx
            diff = iv_sub(C[1], C[idx])
            cn_iv[t] = (diff[0] >> 1, (diff[1] + 1) >> 1)
            require(cn_iv[t][0] > 0, f"Non-positive c_n({t}) enclosure at n={n}")
        cn_intervals[n] = cn_iv

        # Table contract: decides strict positivity (== 1 iff Delta_n > 0) for every congruence-
        # compatible tuple; on the admissible positive-diagonal domain (1 <= t1, t2 <= n-2,
        # distinct row/column indices), additionally records the complete three-valued sign in
        # {-1, 0, +1}; entries outside that domain (where Delta_n > 0 is impossible) remain 0.
        sgn_tbl = [[[0] * n for _ in range(n)] for _ in range(n)]
        z_unord = 0
        z_ord = 0
        min_lo = None
        min_hi = None
        min_tup = None

        for t1 in range(1, n - 1):
            for t2 in range(1, n - 1):
                s = (t1 + t2) % n
                for t3 in range(n):
                    if t3 == t1 or t3 == t2:
                        continue
                    t4 = (s - t3) % n
                    if t4 == t1 or t4 == t2:
                        continue
                    p12 = _poly_mul(c_poly[t1], c_poly[t2])
                    p34 = _poly_mul(c_poly[t3], c_poly[t4])
                    _, rem = _poly_divmod_monic(_poly_sub(p12, p34), phi)
                    iv = iv_sub(iv_mul_scaled(cn_iv[t1], cn_iv[t2], sh), iv_mul_scaled(cn_iv[t3], cn_iv[t4], sh))
                    if not rem:
                        sgn_tbl[t1][t2][t3] = 0
                        z_ord += 1
                        if t1 <= t2:
                            z_unord += 1
                        require(iv[0] <= 0 <= iv[1], f"Exact zero outside interval at n={n}, {(t1,t2,t3,t4)}")
                    else:
                        require(iv[0] > 0 or iv[1] < 0, f"Nonzero determinant interval straddles 0 at n={n}, {(t1,t2,t3,t4)}")
                        if iv[0] > 0:
                            sgn_tbl[t1][t2][t3] = 1
                            if t1 <= t2:
                                if min_lo is None or iv[1] < min_lo:
                                    min_lo, min_hi, min_tup = iv[0], iv[1], (t1, t2, t3, t4)
                                elif iv[0] <= min_hi:
                                    mt = min_tup
                                    d1 = _poly_sub(
                                        _poly_sub(p12, p34),
                                        _poly_sub(_poly_mul(c_poly[mt[0]], c_poly[mt[1]]), _poly_mul(c_poly[mt[2]], c_poly[mt[3]])),
                                    )
                                    _, rtie = _poly_divmod_monic(d1, phi)
                                    require(not rtie, f"Unresolved tie at n={n}: {(t1,t2,t3,t4)} vs {mt}")
                        else:
                            sgn_tbl[t1][t2][t3] = -1

        require(z_unord == expected_unord_zeros[n], f"n={n}: unordered zeros {z_unord} != {expected_unord_zeros[n]}")
        require(z_ord == expected_ord_zeros[n], f"n={n}: ordered zeros {z_ord} != {expected_ord_zeros[n]}")
        require(min_tup == expected_tuples[n], f"n={n}: min tuple {min_tup} != {expected_tuples[n]}")
        require(min_lo is not None and Fraction(min_lo, 1 << sh) > expected_floors[n], f"n={n}: gap floor failed")
        if Fraction(min_lo, 1 << sh) < global_floor:
            global_floor = Fraction(min_lo, 1 << sh)
        if n == 27:
            # Certify Delta_27(2,4,8,25) > 3.4165e-3 and < 3.4166e-3 (B-15)
            iv27 = iv_sub(iv_mul_scaled(cn_iv[2], cn_iv[4], sh), iv_mul_scaled(cn_iv[8], cn_iv[25], sh))
            require(Fraction(34165, 10**7) < Fraction(iv27[0], 1 << sh) < Fraction(iv27[1], 1 << sh) < Fraction(34166, 10**7),
                    "Delta_27(2,4,8,25) enclosure mismatch")
        exact_signs[n] = sgn_tbl

    require(global_floor > Fraction(7875488, 10**10), "Global gap floor < 7.875488e-4")
    print(f"[PASS 3/5] Zero-float cyclotomic + 200-bit Sturm/Chebyshev positivity/admissible-sign tables (n=24..29): global floor > 7.875488e-4 in {time.perf_counter()-t0:.2f}s")
    return exact_signs, cn_intervals, sh


# ---------------------------------------------------------------------------
# Pillar 4: McMullen Dual UBT capacities + Corrected Exact VGG S_24 Control
# ---------------------------------------------------------------------------

def dual_ubt_F(m: int, d: int) -> int:
    a = d // 2
    if d % 2 == 1:
        return 2 * math.comb(m - a - 1, a)
    return math.comb(m - a, a) + math.comb(m - a - 1, a - 1)


def verify_ubt_and_s24_control(exact_signs, cn_intervals, sh: int) -> None:
    t0 = time.perf_counter()
    require(dual_ubt_F(9, 2) == 9, "F(9,2)")
    require(dual_ubt_F(9, 3) == 14, "F(9,3)")
    require(dual_ubt_F(8, 4) == 20, "F(8,4)")
    require(dual_ubt_F(9, 4) == 27, "F(9,4)")
    require(dual_ubt_F(8, 5) == 20, "F(8,5)")
    require(dual_ubt_F(9, 5) == 30, "F(9,5)")
    require(dual_ubt_F(10, 4) == 35, "F(10,4)")
    require(dual_ubt_F(10, 5) == 42, "F(10,5)")

    # Corrected exact VGG S_24 support positive control (B-18)
    n = 24
    W_expr, H_expr = vgg_exact_expressions(n)
    require(len(W_expr[0]) == 9, "VGG S_24 inner dim != 9")
    A24 = [sum((1 << k) for k in range(9) if entry_is_positive(W_expr[i][k], n)) for i in range(n)]
    B24 = [sum((1 << k) for k in range(9) if entry_is_positive(H_expr[k][j], n)) for j in range(n)]

    # Exact support equality on all 576 cells (0 misclassified canonical zeros!)
    for i in range(n):
        for j in range(n):
            covered = (A24[i] & B24[j]) != 0
            positive = j not in (i, (i + 1) % n)
            require(covered == positive, f"VGG S_24 support mismatch at ({i},{j})")

    sgn24 = exact_signs[24]
    cn24 = cn_intervals[24]
    comparisons = 0
    zero_dets = 0
    pos_viols = 0
    max_lo = None
    max_hi = None
    for k in range(9):
        bit = 1 << k
        sings = [(i, j) for i in range(n) for j in range(n) if (A24[i] & B24[j]) == bit]
        for a in range(len(sings)):
            i1, j1 = sings[a]
            for b in range(a + 1, len(sings)):
                i2, j2 = sings[b]
                if i1 == i2 or j1 == j2:
                    continue
                comparisons += 1
                t1 = (i1 - j1) % n
                t2 = (i2 - j2) % n
                t3 = (i1 - j2) % n
                t4 = (i2 - j1) % n
                require(1 <= t1 <= n - 2 and 1 <= t2 <= n - 2, "Singleton outside positive-diagonal domain")
                s = sgn24[t1][t2][t3]
                if s == 1:
                    pos_viols += 1
                elif s == 0:
                    zero_dets += 1
                iv = iv_sub(iv_mul_scaled(cn24[t1], cn24[t2], sh), iv_mul_scaled(cn24[t3], cn24[t4], sh))
                if max_hi is None or iv[0] > max_hi:
                    max_lo, max_hi = iv[0], iv[1]
                elif iv[1] > max_hi:
                    max_hi = iv[1]
                    if iv[0] > max_lo:
                        max_lo = iv[0]

    require(comparisons == 1504, f"Expected 1,504 singleton-pair comparisons on S_24, got {comparisons}")
    require(zero_dets == 0, f"Expected 0 zero determinants on corrected S_24 support, got {zero_dets}")
    require(pos_viols == 0, f"Expected 0 violations on VGG S_24 control, got {pos_viols}")
    require(
        Fraction(-133841188, 10**10) < Fraction(max_lo, 1 << sh) <= Fraction(max_hi, 1 << sh) < Fraction(-133841187, 10**10),
        "Unexpected VGG S_24 max determinant enclosure",
    )
    print(f"[PASS 4/5] Dual UBT + corrected exact VGG S_24 control: 576/576 support exact, 1,504 pairs, 0 zero dets, 0 violations (max in (-0.0133841188, -0.0133841187)) in {time.perf_counter()-t0:.2f}s")


# ---------------------------------------------------------------------------
# Pillar 5: Authenticated Exact Verification of 395 Polytopal 29-Cycles
# ---------------------------------------------------------------------------

def canonical_cycle_29(T: list[int]) -> tuple[int, ...]:
    n = 29
    mask = (1 << n) - 1
    cols = [0] * 9
    rev = [0] * 9
    for j, f in enumerate(T):
        for v in range(9):
            if (f >> v) & 1:
                cols[v] |= 1 << j
                rev[v] |= 1 << (n - 1 - j)
    best = None
    for src in (cols, rev):
        for sh in range(n):
            cur = sorted(src[v] if sh == 0 else ((src[v] >> sh) | ((src[v] << (n - sh)) & mask)) for v in range(9))
            tcur = tuple(cur)
            if best is None or tcur < best:
                best = tcur
    require(best is not None, "Cycle canonicalization failed")
    return best


def check_exact_dom_code(A: list[int], B: list[int], n: int, sgn_tbl) -> int:
    """Returns 1 for support violation, 2 for exact positive determinant witness, 0 if no violation."""
    for i in range(n):
        inext = 0 if i + 1 == n else i + 1
        ai = A[i]
        for j in range(n):
            if j != i and j != inext and (ai & B[j]) == 0:
                return 1
    for k in range(9):
        bit = 1 << k
        sings = []
        for i in range(n):
            ai = A[i]
            if not (ai & bit):
                continue
            for j in range(n):
                if (ai & B[j]) == bit:
                    sings.append((i, j))
        sc = len(sings)
        for a in range(sc):
            i1, j1 = sings[a]
            for b in range(a + 1, sc):
                i2, j2 = sings[b]
                if i1 == i2 or j1 == j2:
                    continue
                t1 = i1 - j1
                if t1 < 0:
                    t1 += n
                t2 = i2 - j2
                if t2 < 0:
                    t2 += n
                t3 = i1 - j2
                if t3 < 0:
                    t3 += n
                if sgn_tbl[t1][t2][t3] == 1:
                    return 2
    return 0


def verify_exact_cycles_29(anc_dir: str, poly_map: dict[int, frozenset[int]], exact_signs) -> None:
    t0 = time.perf_counter()
    cpath = os.path.join(anc_dir, "exact_cycles_29.txt")
    require(os.path.isfile(cpath), f"Missing {cpath}")
    raw = open(cpath, "rb").read()
    sha = hashlib.sha256(raw).hexdigest()
    require(sha == EXPECTED_CYCLES_29_SHA256, f"exact_cycles_29.txt SHA-256 mismatch: {sha}")

    lines = [l.strip() for l in raw.decode("utf-8").splitlines() if l.strip()]
    require(len(lines) == 395, f"Expected 395 polytopal 29-cycles, got {len(lines)}")

    col_limit = 1 << 29
    canon_seen: set[tuple[int, ...]] = set()
    sgn29 = exact_signs[29]
    sgn28 = exact_signs[28]

    k29_sup = 0
    k29_det = 0
    k28_sup = 0
    k28_det = 0
    total_28_pats = 0

    for line_idx, line in enumerate(lines):
        toks = line.split()
        require(len(toks) == 19, f"Malformed record at line {line_idx}: expected 19 ints")
        si = int(toks[0])
        perm = [int(x) for x in toks[1:10]]
        cols = [int(x) for x in toks[10:19]]

        require(si in poly_map and len(poly_map[si]) == 30, f"Source polytope {si} not a certified 30-facet polytope")
        require(sorted(perm) == list(range(9)), f"Invalid S_9 permutation on line {line_idx}")
        require(all(0 <= x < col_limit for x in cols), f"Column mask out of [0, 2^29) on line {line_idx}")

        T = [sum((1 << v) for v in range(9) if (cols[v] >> j) & 1) for j in range(29)]
        require(all(fm.bit_count() == 5 for fm in T), f"Non-5-bit facet on line {line_idx}")
        require(len(set(T)) == 29, f"Duplicate facet inside 29-cycle on line {line_idx}")

        # Verify explicit S_9 embedding into certified polytope poly_map[si] (B-22)
        target_facets = poly_map[si]
        for fm in T:
            mapped = sum(1 << perm[v] for v in range(9) if (fm >> v) & 1)
            require(mapped in target_facets, f"Cycle facet {fm} -> {mapped} absent from certified polytope {si}")

        E = [T[i] & T[(i + 1) % 29] for i in range(29)]
        require(all(e.bit_count() == 4 for e in E), f"Non-4-bit ridge on line {line_idx}")
        B = [(~T[j]) & 511 for j in range(29)]

        ck = canonical_cycle_29(T)
        require(ck not in canon_seen, f"Duplicate canonical 29-cycle at line {line_idx}")
        canon_seen.add(ck)

        # Zero-float refutation at n = 29
        rc29 = check_exact_dom_code(E, B, 29, sgn29)
        require(rc29 in (1, 2), f"Cycle {line_idx} survived at n=29!")
        if rc29 == 1:
            k29_sup += 1
        else:
            k29_det += 1

        # Zero-float refutation of all 29*2 = 58 drop-and-edge choices at n = 28
        for drop in range(29):
            Bk = [B[(drop + 1 + r) % 29] for r in range(28)]
            A_base = [E[(drop + 1 + r) % 29] for r in range(27)]
            for e_choice in (E[(drop - 1) % 29], E[drop]):
                Ak = A_base + [e_choice]
                rc28 = check_exact_dom_code(Ak, Bk, 28, sgn28)
                require(rc28 in (1, 2), f"Cycle {line_idx} drop {drop} survived at n=28!")
                if rc28 == 1:
                    k28_sup += 1
                else:
                    k28_det += 1
                total_28_pats += 1

    require(len(canon_seen) == 395, "Expected 395 unique canonical cycles")
    require(total_28_pats == 22910, f"Expected 22,910 (29->28) patterns, got {total_28_pats}")
    require((k29_sup, k29_det) == (0, 395), f"Unexpected n=29 witness distribution: {(k29_sup, k29_det)}")
    require((k28_sup, k28_det) == (0, 22910), f"Unexpected n=28 witness distribution: {(k28_sup, k28_det)}")
    print(
        f"[PASS 5/5] Authenticated 395 polytopal 29-cycles (100% embedded in certified Q^5 polytopes, 0 dupes): "
        f"n=29 refuted (sup={k29_sup}, det={k29_det}) & 29->28 refuted 22,910/22,910 (sup={k28_sup}, det={k28_det}) "
        f"in {time.perf_counter()-t0:.2f}s"
    )


def main() -> None:
    t_all = time.perf_counter()
    anc_dir = os.path.dirname(os.path.abspath(__file__))
    print("=== NR-01 (25 <= n <= 32) Standalone ZERO-FLOAT Exact Certificate Verifier ===")
    verify_upper_bounds()
    poly_map = verify_322_polytopes(anc_dir)
    exact_signs, cn_intervals, sh = build_and_verify_exact_sign_tables()
    verify_ubt_and_s24_control(exact_signs, cn_intervals, sh)
    verify_exact_cycles_29(anc_dir, poly_map, exact_signs)
    print(f"ALL 5 ZERO-FLOAT VERIFICATION PILLARS PASSED in {time.perf_counter()-t_all:.2f}s (optimize_flag={sys.flags.optimize}).")


if __name__ == "__main__":
    main()
