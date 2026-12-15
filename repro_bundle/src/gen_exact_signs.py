#!/usr/bin/env python3
"""Zero-float exact integer sign-table generator for Delta_n(t1, t2, t3, t4) (24 <= n <= 29).

Requires Python 3.10+ (standard library only; integer/rational arithmetic):
  1. Exact cyclotomic polynomial Phi_{2n}(z) in Z[z] to decide exact zeros over Z[z]/(Phi_{2n}(z)).
  2. Exact Sturm root isolation + 200-bit dyadic bisection of the largest root 2*cos(pi/n)
     of the Chebyshev integer polynomial Q_{n-1}(x) = U_{n-1}(x/2), followed by outward-rounded
     integer interval recurrence C_0=2, C_1=x, C_{k+1}=x*C_k - C_{k-1}.

Table contract:
  EXACT_SIGN[n][t1][t2][t3] == 1 iff Delta_n(t1, t2, t3, (t1+t2-t3)%n) > 0 strictly over R
  for every congruence-compatible tuple. On the admissible domain with both diagonal slack
  entries positive (1 <= t1, t2 <= n-2) and distinct row/column indices, the table additionally
  records the complete three-valued sign in {-1, 0, +1}; entries outside that domain (where
  strict positivity is impossible) are zero-initialized.
Outputs exact_sign_tables.hpp.
"""
import hashlib
import os
import sys
import time
from fractions import Fraction


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(msg)


def poly_trim(p):
    while p and p[-1] == 0:
        p.pop()
    return p


def poly_mul(a, b):
    if not a or not b:
        return []
    r = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                if y:
                    r[i + j] += x * y
    return poly_trim(r)


def poly_sub(a, b):
    m = max(len(a), len(b))
    return poly_trim([(a[i] if i < len(a) else 0) - (b[i] if i < len(b) else 0) for i in range(m)])


def poly_divmod_monic(a, b):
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
        poly_trim(r)
    return poly_trim(q), r


def cyclotomic_poly(m):
    phis = {}
    divs = [d for d in range(1, m + 1) if m % d == 0]
    for d in divs:
        p = [-1] + [0] * (d - 1) + [1]
        for k in divs:
            if k < d and d % k == 0:
                p, rem = poly_divmod_monic(p, phis[k])
                require(rem == [], "Nonzero remainder")
        phis[d] = p
    prod = [1]
    for d in divs:
        prod = poly_mul(prod, phis[d])
    require(prod == [-1] + [0] * (m - 1) + [1], "Product identity failed")
    return phis[m]


def two_cn_poly(t, n, phi):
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
    _, rem = poly_divmod_monic(poly_trim(p), phi)
    return rem


def cheb_Q(k):
    q_prev = [1]
    if k == 0:
        return q_prev
    q_cur = [0, 1]
    for _ in range(1, k):
        q_next = [0] + q_cur[:]
        for i, v in enumerate(q_prev):
            q_next[i] -= v
        q_prev, q_cur = q_cur, poly_trim(q_next)
    return q_cur


def eval_poly_dyadic(poly, num, shift):
    deg = len(poly) - 1
    acc = 0
    num_pow = 1
    for i, coeff in enumerate(poly):
        if coeff:
            acc += coeff * num_pow * (1 << ((deg - i) * shift))
        num_pow *= num
    return acc


def sturm_root_count(poly, a_frac, b_frac):
    def rem_frac(a, b):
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

    def var_at(x):
        vals = []
        for p in seq:
            v = Fraction(0)
            for c in reversed(p):
                v = v * x + c
            if v != 0:
                vals.append(1 if v > 0 else -1)
        return sum(1 for i in range(len(vals) - 1) if vals[i] != vals[i + 1])

    return var_at(a_frac) - var_at(b_frac)


def isolate_2cos_pi_over_n(n, bits=200):
    Q = cheb_Q(n - 1)
    m0 = Fraction(2 * n * n - 20, n * n)
    b0 = Fraction(2, 1)
    require(sturm_root_count(Q, m0, b0) == 1, f"Sturm failed for n={n}")
    sh = 16
    lo = (m0.numerator << sh) // m0.denominator
    hi = 2 << sh
    require(
        sturm_root_count(Q, Fraction(lo, 1 << sh), Fraction(hi, 1 << sh)) == 1,
        f"Dyadic Sturm isolation failed for n={n}",
    )
    require(eval_poly_dyadic(Q, lo, sh) < 0 < eval_poly_dyadic(Q, hi, sh), "Endpoint sign failed")
    while hi - lo > 1:
        mid = (lo + hi) >> 1
        s = eval_poly_dyadic(Q, mid, sh)
        require(s != 0, "Unexpected root")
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
        require(s != 0, "Unexpected root")
        if s < 0:
            lo = mid
        else:
            hi = mid
    require(hi - lo == 1, "Width != 1")
    return lo, hi, sh


def iv_sub(a, b):
    return (a[0] - b[1], a[1] - b[0])


def iv_mul_scaled(a, b, sh):
    prods = (a[0] * b[0], a[0] * b[1], a[1] * b[0], a[1] * b[1])
    mask = (1 << sh) - 1
    return (min(prods) >> sh, (max(prods) + mask) >> sh)


def main():
    t0 = time.perf_counter()
    out_path = sys.argv[1] if len(sys.argv) > 1 else "exact_sign_tables.hpp"
    tables = {}
    for n in range(24, 30):
        phi = cyclotomic_poly(2 * n)
        c_poly = [two_cn_poly(t, n, phi) for t in range(n)]
        x_lo, x_hi, sh = isolate_2cos_pi_over_n(n, bits=200)
        C = [(2 << sh, 2 << sh), (x_lo, x_hi)]
        for k in range(1, n):
            C.append(iv_sub(iv_mul_scaled(C[1], C[k], sh), C[k - 1]))
        require(C[n][0] <= -(2 << sh) <= C[n][1], "C_n check failed")
        cn_iv = [(0, 0)] * n
        for t in range(1, n - 1):
            idx = 2 * t + 1
            if idx > n:
                idx = 2 * n - idx
            diff = iv_sub(C[1], C[idx])
            cn_iv[t] = (diff[0] >> 1, (diff[1] + 1) >> 1)
            require(cn_iv[t][0] > 0, "Non-positive c_n")
        sgn_tbl = [[[0] * n for _ in range(n)] for _ in range(n)]
        for t1 in range(1, n - 1):
            for t2 in range(1, n - 1):
                s = (t1 + t2) % n
                for t3 in range(n):
                    if t3 == t1 or t3 == t2:
                        continue
                    t4 = (s - t3) % n
                    if t4 == t1 or t4 == t2:
                        continue
                    p12 = poly_mul(c_poly[t1], c_poly[t2])
                    p34 = poly_mul(c_poly[t3], c_poly[t4])
                    _, rem = poly_divmod_monic(poly_sub(p12, p34), phi)
                    iv = iv_sub(iv_mul_scaled(cn_iv[t1], cn_iv[t2], sh), iv_mul_scaled(cn_iv[t3], cn_iv[t4], sh))
                    if not rem:
                        sgn_tbl[t1][t2][t3] = 0
                        require(iv[0] <= 0 <= iv[1], "Exact zero outside interval")
                    else:
                        require(iv[0] > 0 or iv[1] < 0, "Straddling interval")
                        sgn_tbl[t1][t2][t3] = 1 if iv[0] > 0 else -1
        tables[n] = sgn_tbl

    hdr_lines = [
        "#pragma once",
        "#include <cstdint>",
        "// ZERO-FLOAT exact integer sign tables for Delta_n(t1, t2, t3, t4) = c_n(t1)*c_n(t2) - c_n(t3)*c_n(t4).",
        "// Certified by exact cyclotomic reduction mod Phi_{2n}(z) (zeros) and 200-bit Sturm+Chebyshev integer intervals (nonzero signs).",
        "// EXACT_SIGN[n][t1][t2][t3] == 1 iff Delta_n(t1, t2, t3, (t1+t2-t3)%n) > 0 strictly over R (24 <= n <= 29).",
        "static const int8_t EXACT_SIGN[30][30][30][30] = {",
    ]
    for n in range(30):
        if n not in tables:
            hdr_lines.append("  {{{0}}},")
        else:
            hdr_lines.append("  {")
            tbl = tables[n]
            for t1 in range(n):
                row_s = ["{" + ",".join(str(tbl[t1][t2][t3]) for t3 in range(n)) + "}" for t2 in range(n)]
                hdr_lines.append("    {" + ",".join(row_s) + "},")
            hdr_lines.append("  },")
    hdr_lines.append("};")
    hdr_txt = "\n".join(hdr_lines) + "\n"
    with open(out_path, "wb") as f:
        f.write(hdr_txt.encode("utf-8"))
    print(f"Wrote {out_path} ({len(hdr_txt)} B, sha256={hashlib.sha256(hdr_txt.encode()).hexdigest()}) in {time.perf_counter()-t0:.2f}s")


if __name__ == "__main__":
    main()
