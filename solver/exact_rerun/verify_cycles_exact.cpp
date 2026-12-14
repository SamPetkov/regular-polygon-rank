#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <string>
#include <vector>
#include "exact_sign_tables.hpp"

using namespace std;

// 100% ZERO-FLOAT exact integer-sign verifier for enumerated canonical polytopal cycles:
// Validates cycle structure strictly (5-bit facets, distinct facets, 4-bit consecutive ridges)
// and certifies every cycle (and every 29->28 drop-and-edge choice) using ONLY EXACT_SIGN.

enum ViolKind : int { NO_VIOL = 0, SUPPORT_VIOL = 1, DET_VIOL = 2 };

static inline int popc16(uint16_t x) { return __builtin_popcount((unsigned)x); }

static inline ViolKind check_exact_dom(int n, const uint16_t* A, const uint16_t* B) {
    for (int i = 0; i < n; ++i) {
        int inext = (i + 1 == n) ? 0 : (i + 1);
        uint16_t ai = A[i];
        for (int j = 0; j < n; ++j) {
            if (j != i && j != inext && (ai & B[j]) == 0) return SUPPORT_VIOL;
        }
    }
    int sr[1024], sc[1024];
    for (int k = 0; k < 9; ++k) {
        uint16_t bit = 1u << k;
        int cnt = 0;
        for (int i = 0; i < n; ++i) {
            uint16_t ai = A[i];
            if (!(ai & bit)) continue;
            for (int j = 0; j < n; ++j) {
                if ((ai & B[j]) == bit) {
                    sr[cnt] = i;
                    sc[cnt] = j;
                    cnt++;
                }
            }
        }
        for (int a = 0; a < cnt; ++a) {
            int i1 = sr[a], j1 = sc[a];
            for (int b = a + 1; b < cnt; ++b) {
                int i2 = sr[b], j2 = sc[b];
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
    if (argc < 4) {
        cerr << "Usage: " << argv[0] << " <L> <n> <cycles_file>\n";
        return 1;
    }
    int L = atoi(argv[1]);
    int n = atoi(argv[2]);
    string cfile = argv[3];
    if (L < 24 || L > 29 || n < 24 || n > L || (L - n > 1)) {
        cerr << "Supported: 24 <= n <= L <= 29 with L-n in {0,1}\n";
        return 1;
    }

    ifstream fin(cfile);
    if (!fin) { cerr << "Cannot open " << cfile << "\n"; return 1; }

    long long total = 0, killed_sup = 0, killed_det = 0, survived = 0;
    long long pats_total = 0, pats_sup = 0, pats_det = 0, pats_surv = 0;
    array<uint32_t, 9> cols;
    uint32_t col_limit = 1u << L;

    while (fin >> cols[0] >> cols[1] >> cols[2] >> cols[3] >> cols[4] >> cols[5] >> cols[6] >> cols[7] >> cols[8]) {
        for (int v = 0; v < 9; ++v) {
            if (cols[v] >= col_limit) { cerr << "FATAL col mask out of range\n"; return 2; }
        }
        uint16_t T[32], E[32], B[32];
        for (int j = 0; j < L; ++j) {
            uint16_t m = 0;
            for (int v = 0; v < 9; ++v) if ((cols[v] >> j) & 1u) m |= (1u << v);
            if (popc16(m) != 5) { cerr << "FATAL facet popcount != 5\n"; return 2; }
            T[j] = m;
        }
        for (int a = 0; a < L; ++a)
            for (int b = a + 1; b < L; ++b)
                if (T[a] == T[b]) { cerr << "FATAL duplicate facet in cycle\n"; return 2; }
        for (int j = 0; j < L; ++j) {
            E[j] = T[j] & T[(j + 1) % L];
            if (popc16(E[j]) != 4) { cerr << "FATAL ridge popcount != 4\n"; return 2; }
            B[j] = (~T[j]) & 511u;
        }
        total++;
        if (L == n) {
            ViolKind vk = check_exact_dom(n, E, B);
            if (vk == SUPPORT_VIOL) killed_sup++;
            else if (vk == DET_VIOL) killed_det++;
            else survived++;
        } else {
            // L == n + 1: exhaustively check all 2L drop-and-edge choices
            bool any_surv = false;
            uint16_t Ak[32], Bk[32];
            for (int drop = 0; drop < L; ++drop) {
                for (int r = 0; r < n; ++r) Bk[r] = B[(drop + 1 + r) % L];
                for (int r = 0; r < n - 1; ++r) Ak[r] = E[(drop + 1 + r) % L];
                for (int ec = 0; ec < 2; ++ec) {
                    Ak[n - 1] = (ec == 0) ? E[(drop + L - 1) % L] : E[drop];
                    pats_total++;
                    ViolKind vk = check_exact_dom(n, Ak, Bk);
                    if (vk == SUPPORT_VIOL) pats_sup++;
                    else if (vk == DET_VIOL) pats_det++;
                    else { pats_surv++; any_surv = true; }
                }
            }
            if (any_surv) survived++;
            else killed_det++;
        }
    }

    if (L == n) {
        cout << "[EXACT_CYCLES L=" << L << " -> n=" << n << "] total=" << total
             << " killed_sup=" << killed_sup << " killed_det=" << killed_det
             << " SURVIVED=" << survived << "\n";
        return (survived == 0) ? 0 : 3;
    } else {
        cout << "[EXACT_CYCLES L=" << L << " -> n=" << n << "] cycles=" << total
             << " patterns=" << pats_total << " killed_sup=" << pats_sup
             << " killed_det=" << pats_det << " SURVIVED_PATTERNS=" << pats_surv
             << " SURVIVED_CYCLES=" << survived << "\n";
        return (pats_surv == 0 && survived == 0) ? 0 : 3;
    }
}
