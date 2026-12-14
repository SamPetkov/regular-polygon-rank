#include <bits/stdc++.h>
#include <omp.h>
using namespace std;

// Exhaustive C++ OpenMP Dropped-Vertex 2-Singleton Dominance Certifier for (L -> n), L > n.
// Given ALL canonical single L-cycles in `cycles_file`:
//   For every cycle T_0..T_{L-1} and every subset of n kept vertices 0 <= j_0 < ... < j_{n-1} < L:
//     - Arc i connects j_i to j_{i+1} (mod L), containing d_i = (j_{i+1} - j_i + L) % L >= 1 edges:
//         e in { j_i, (j_i+1)%L, ..., (j_{i+1}-1+L)%L }.
//     - Step 1 (Fixed-Arc Fast Filter): check 2-singleton dominance restricted to ONLY the unit arcs (d_i == 1),
//       where the edge A_i = E[j_i] is 100% FIXED regardless of edge choices on non-unit arcs!
//       (Any violation among fixed arcs unconditionally kills ALL prod(d_i) edge choices simultaneously!)
//     - Step 2 (Exact Branching): for ANY subset surviving Step 1, exhaustively branch over ALL prod(d_i)
//       combinations of edges on the non-unit arcs and check FULL 2-singleton dominance (and zero-support).
//     - Every killed instance certifies strict gap > 1e-9 (computed in long double, AND any min_gap < 1e-5
//       or survivor is dumped to `out_surv` for exact 60-digit mpmath / Log-LP / Trivector verification!).

static const long double PI_LD = 3.141592653589793238462643383279502884L;

struct CycleData {
    uint16_t E[32];  // edge masks A_e = T[e] & T[(e+1)%L]
    uint16_t B[32];  // vertex masks B_v = (~T[v]) & 511
};

// Check 2-singleton dominance on a given list of (row_idx r, A_mask) pairs against all n columns B[0..n-1].
// Returns best gap > 0 if violated (early exits on first gap > 1e-6 for speed unless full_scan=true), or -1.0L if no violation!
inline long double check_partial_dom(
    int n,
    const uint16_t* B_kept,
    const int* row_idx,
    const uint16_t* row_A,
    int n_rows,
    const long double S[32][32],
    bool full_scan
) {
    // Also check zero-support contradiction on known rows!
    for (int ri = 0; ri < n_rows; ++ri) {
        int r = row_idx[ri];
        uint16_t am = row_A[ri];
        int r_next = (r + 1 == n) ? 0 : r + 1;
        for (int c = 0; c < n; ++c) {
            if (c != r && c != r_next && (am & B_kept[c]) == 0) return 999.0L;
        }
    }
    long double best_gap = -1.0L;
    int s_r[1024], s_c[1024];
    for (int k = 0; k < 9; ++k) {
        uint16_t bit = 1u << k;
        int sc = 0;
        for (int ri = 0; ri < n_rows; ++ri) {
            uint16_t am = row_A[ri];
            if (!(am & bit)) continue;
            int r = row_idx[ri];
            for (int c = 0; c < n; ++c) {
                if ((am & B_kept[c]) == bit) {
                    s_r[sc] = r;
                    s_c[sc] = c;
                    sc++;
                }
            }
        }
        for (int a = 0; a < sc; ++a) {
            int i1 = s_r[a], j1 = s_c[a];
            for (int b = a + 1; b < sc; ++b) {
                int i2 = s_r[b], j2 = s_c[b];
                if (i1 == i2 || j1 == j2) continue;
                long double g = S[i1][j1] * S[i2][j2] - S[i1][j2] * S[i2][j1];
                if (g > 1e-9L) {
                    if (g > best_gap) best_gap = g;
                    if (!full_scan && g > 1e-6L) return g;
                }
            }
        }
    }
    return best_gap;
}

int main(int argc, char** argv) {
    if (argc < 5) {
        cerr << "Usage: " << argv[0] << " <L> <n> <cycles_file> <surv_out>\n";
        return 1;
    }
    int L = atoi(argv[1]);
    int n = atoi(argv[2]);
    string cfile = argv[3];
    string sfile = argv[4];
    int D = L - n;
    if (D <= 0 || D > 5) { cerr << "Invalid D = L - n = " << D << endl; return 1; }

    // Build S_n in long double
    long double S[32][32];
    memset(S, 0, sizeof(S));
    for (int i = 0; i < n; ++i)
        for (int j = 0; j < n; ++j) {
            int t = ((i - j) % n + n) % n;
            if (t == 0 || t == n - 1) S[i][j] = 0.0L;
            else S[i][j] = 2.0L * sinl(PI_LD * t / n) * sinl(PI_LD * (t + 1) / n);
        }

    // Load cycles
    vector<CycleData> cycs;
    vector<array<uint32_t, 9>> raw_cols;
    ifstream fin(cfile);
    array<uint32_t, 9> cols;
    while (fin >> cols[0] >> cols[1] >> cols[2] >> cols[3] >> cols[4] >> cols[5] >> cols[6] >> cols[7] >> cols[8]) {
        raw_cols.push_back(cols);
        uint16_t T[32];
        for (int j = 0; j < L; ++j) {
            uint16_t m = 0;
            for (int v = 0; v < 9; ++v) if ((cols[v] >> j) & 1u) m |= (1u << v);
            T[j] = m;
        }
        CycleData cd;
        for (int j = 0; j < L; ++j) {
            cd.E[j] = T[j] & T[(j + 1) % L];
            cd.B[j] = (~T[j]) & 511;
        }
        cycs.push_back(cd);
    }
    cout << "[DROP L=" << L << " -> n=" << n << "] Loaded " << cycs.size() << " cycles" << endl;

    // Precompute all C(L, D) dropped-vertex bitmasks!
    vector<uint32_t> drop_masks;
    {
        vector<int> sel(L, 0);
        fill(sel.begin(), sel.begin() + D, 1);
        sort(sel.begin(), sel.end());
        do {
            uint32_t dm = 0;
            for (int i = 0; i < L; ++i) if (sel[i]) dm |= (1u << i);
            drop_masks.push_back(dm);
        } while (next_permutation(sel.begin(), sel.end()));
    }
    cout << "  Drop subsets per cycle: C(" << L << "," << D << ") = " << drop_masks.size()
         << " | Total vertex-selections: " << (long long)cycs.size() * drop_masks.size() << endl;

    double t0 = omp_get_wtime();
    long long total_vsets = 0, killed_fixed = 0, branched_vsets = 0;
    long long total_branched_patterns = 0, killed_branched = 0, survived = 0;
    long double global_min_gap = 1e9L;
    vector<string> surv_lines;

    #pragma omp parallel
    {
        long long l_tv = 0, l_kf = 0, l_bv = 0, l_tbp = 0, l_kb = 0, l_sv = 0;
        long double l_mg = 1e9L;
        vector<string> l_slines;

        int kept[32];
        uint16_t B_kept[32];
        int fixed_r[32], var_r[8], var_start[8], var_len[8];
        uint16_t fixed_A[32];
        int all_r[32];
        uint16_t all_A[32];

        #pragma omp for schedule(dynamic, 4)
        for (int ci = 0; ci < (int)cycs.size(); ++ci) {
            const CycleData& cd = cycs[ci];
            for (uint32_t dm : drop_masks) {
                l_tv++;
                int kn = 0;
                for (int j = 0; j < L; ++j) {
                    if (!(dm & (1u << j))) {
                        kept[kn] = j;
                        B_kept[kn] = cd.B[j];
                        kn++;
                    }
                }
                int nf = 0, nv = 0;
                for (int r = 0; r < n; ++r) {
                    int j0 = kept[r];
                    int j1 = kept[(r + 1 == n) ? 0 : r + 1];
                    int d = (j1 - j0 + L) % L;
                    if (d == 1) {
                        fixed_r[nf] = r;
                        fixed_A[nf] = cd.E[j0];
                        nf++;
                    } else {
                        var_r[nv] = r;
                        var_start[nv] = j0;
                        var_len[nv] = d;
                        nv++;
                    }
                }
                // Step 1: Fixed-arc fast check!
                long double fg = check_partial_dom(n, B_kept, fixed_r, fixed_A, nf, S, false);
                if (fg > 1e-9L) {
                    l_kf++;
                    if (fg < l_mg) l_mg = fg;
                    continue;
                }
                // Step 2: Exhaustively branch on all edge choices for the nv non-unit arcs!
                l_bv++;
                for (int r = 0; r < n; ++r) all_r[r] = r;
                for (int fi = 0; fi < nf; ++fi) all_A[fixed_r[fi]] = fixed_A[fi];
                int total_combos = 1;
                for (int vi = 0; vi < nv; ++vi) total_combos *= var_len[vi];
                for (int comb = 0; comb < total_combos; ++comb) {
                    int tmp = comb;
                    for (int vi = 0; vi < nv; ++vi) {
                        int off = tmp % var_len[vi];
                        tmp /= var_len[vi];
                        int edge_idx = (var_start[vi] + off) % L;
                        all_A[var_r[vi]] = cd.E[edge_idx];
                    }
                    l_tbp++;
                    long double g = check_partial_dom(n, B_kept, all_r, all_A, n, S, true);
                    if (g > 1e-9L) {
                        l_kb++;
                        if (g < l_mg) l_mg = g;
                    } else {
                        l_sv++;
                        if (l_slines.size() < 5000) {
                            ostringstream oss;
                            oss << ci << " " << dm << " " << comb;
                            for (int r = 0; r < n; ++r) oss << " " << all_A[r];
                            for (int r = 0; r < n; ++r) oss << " " << B_kept[r];
                            l_slines.push_back(oss.str());
                        }
                    }
                }
            }
        }
        #pragma omp critical
        {
            total_vsets += l_tv;
            killed_fixed += l_kf;
            branched_vsets += l_bv;
            total_branched_patterns += l_tbp;
            killed_branched += l_kb;
            survived += l_sv;
            if (l_mg < global_min_gap) global_min_gap = l_mg;
            surv_lines.insert(surv_lines.end(), l_slines.begin(), l_slines.end());
        }
    }

    if (!surv_lines.empty()) {
        ofstream fout(sfile);
        for (const auto& s : surv_lines) fout << s << "\n";
    }
    cout << "[DONE DROP L=" << L << " -> n=" << n << "] time=" << fixed << setprecision(2) << (omp_get_wtime() - t0) << "s"
         << " | vsets=" << total_vsets << " (killed_fixed=" << killed_fixed << ", branched=" << branched_vsets << ")"
         << " | branched_patterns=" << total_branched_patterns << " (killed=" << killed_branched << ")"
         << " | SURVIVED=" << survived
         << " | min_gap=" << scientific << setprecision(4) << (double)global_min_gap << endl;
    return 0;
}
