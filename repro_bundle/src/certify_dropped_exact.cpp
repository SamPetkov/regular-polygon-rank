#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iomanip>
#include <iostream>
#include <sstream>
#include <string>
#include <vector>
#include <omp.h>
#include "exact_sign_tables.hpp"

using namespace std;

// 100% ZERO-FLOAT Exhaustive C++ OpenMP Dropped-Vertex 2-Singleton Dominance Certifier for (L -> n), L > n.
// Uses ONLY exact integer sign lookup EXACT_SIGN[n][t1][t2][t3] certified via cyclotomic + Sturm/Chebyshev intervals.
// Explicitly separates support rejections (SUPPORT_VIOL) from positive determinant witnesses (DET_VIOL).

enum ViolKind : int { NO_VIOL = 0, SUPPORT_VIOL = 1, DET_VIOL = 2 };

struct CycleData {
    uint16_t E[32];  // edge masks A_e = T[e] & T[(e+1)%L]
    uint16_t B[32];  // vertex masks B_v = (~T[v]) & 511
};

static inline int popc16(uint16_t x) { return __builtin_popcount((unsigned)x); }

static inline ViolKind check_partial_dom_exact(
    int n,
    const uint16_t* B_kept,
    const int* row_idx,
    const uint16_t* row_A,
    int n_rows
) {
    for (int ri = 0; ri < n_rows; ++ri) {
        int r = row_idx[ri];
        uint16_t am = row_A[ri];
        int r_next = (r + 1 == n) ? 0 : r + 1;
        for (int c = 0; c < n; ++c) {
            if (c != r && c != r_next && (am & B_kept[c]) == 0) return SUPPORT_VIOL;
        }
    }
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
                int t1 = i1 - j1; if (t1 < 0) t1 += n;
                int t2 = i2 - j2; if (t2 < 0) t2 += n;
                int t3 = i1 - j2; if (t3 < 0) t3 += n;
                if (EXACT_SIGN[n][t1][t2][t3] == 1) return DET_VIOL;
            }
        }
    }
    return NO_VIOL;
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
    if (L > 29 || n < 24 || D <= 0 || D > 5) {
        cerr << "Invalid parameters L=" << L << " n=" << n << endl;
        return 1;
    }

    vector<CycleData> cycs;
    ifstream fin(cfile);
    if (!fin) { cerr << "Cannot open " << cfile << "\n"; return 1; }
    array<uint32_t, 9> cols;
    uint32_t col_limit = 1u << L;
    while (fin >> cols[0] >> cols[1] >> cols[2] >> cols[3] >> cols[4] >> cols[5] >> cols[6] >> cols[7] >> cols[8]) {
        for (int v = 0; v < 9; ++v) {
            if (cols[v] >= col_limit) { cerr << "FATAL col mask out of range\n"; return 2; }
        }
        uint16_t T[32];
        for (int j = 0; j < L; ++j) {
            uint16_t m = 0;
            for (int v = 0; v < 9; ++v) if ((cols[v] >> j) & 1u) m |= (1u << v);
            if (popc16(m) != 5) { cerr << "FATAL facet popcount != 5\n"; return 2; }
            T[j] = m;
        }
        for (int a = 0; a < L; ++a)
            for (int b = a + 1; b < L; ++b)
                if (T[a] == T[b]) { cerr << "FATAL duplicate facet in cycle\n"; return 2; }
        CycleData cd;
        for (int j = 0; j < L; ++j) {
            cd.E[j] = T[j] & T[(j + 1) % L];
            if (popc16(cd.E[j]) != 4) { cerr << "FATAL ridge popcount != 4\n"; return 2; }
            cd.B[j] = (~T[j]) & 511u;
        }
        cycs.push_back(cd);
    }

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

    double t0 = omp_get_wtime();
    long long total_vsets = 0, killed_fixed_sup = 0, killed_fixed_det = 0, branched_vsets = 0;
    long long total_branched_patterns = 0, killed_branched_sup = 0, killed_branched_det = 0, survived = 0;
    vector<string> surv_lines;

    #pragma omp parallel
    {
        long long l_tv = 0, l_kfs = 0, l_kfd = 0, l_bv = 0, l_tbp = 0, l_kbs = 0, l_kbd = 0, l_sv = 0;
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
                ViolKind fvk = check_partial_dom_exact(n, B_kept, fixed_r, fixed_A, nf);
                if (fvk != NO_VIOL) {
                    if (fvk == SUPPORT_VIOL) l_kfs++; else l_kfd++;
                    continue;
                }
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
                    ViolKind vk = check_partial_dom_exact(n, B_kept, all_r, all_A, n);
                    if (vk == SUPPORT_VIOL) l_kbs++;
                    else if (vk == DET_VIOL) l_kbd++;
                    else {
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
            killed_fixed_sup += l_kfs;
            killed_fixed_det += l_kfd;
            branched_vsets += l_bv;
            total_branched_patterns += l_tbp;
            killed_branched_sup += l_kbs;
            killed_branched_det += l_kbd;
            survived += l_sv;
            surv_lines.insert(surv_lines.end(), l_slines.begin(), l_slines.end());
        }
    }

    if (!surv_lines.empty()) {
        ofstream fout(sfile);
        for (const auto& s : surv_lines) fout << s << "\n";
    }
    cout << "[EXACT_DROP L=" << L << " -> n=" << n << "] time=" << fixed << setprecision(2) << (omp_get_wtime() - t0) << "s"
         << " | cycles=" << cycs.size() << " vsets=" << total_vsets
         << " (fixed_sup=" << killed_fixed_sup << ", fixed_det=" << killed_fixed_det
         << ", branched=" << branched_vsets << ")"
         << " | br_pats=" << total_branched_patterns << " (sup=" << killed_branched_sup << ", det=" << killed_branched_det << ")"
         << " | SURVIVED=" << survived << endl;
    return (survived == 0) ? 0 : 3;
}
