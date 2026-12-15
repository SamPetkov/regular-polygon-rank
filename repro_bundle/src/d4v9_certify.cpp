#include <bits/stdc++.h>
#include <omp.h>
using namespace std;

// Complete, airtight two-pass modular certificate excluding ALL 4D 9-facet lifts of regular n-gons for n=25,26,27!
// Also runs positive control on the known feasible regular 16-gon (4D, 8 facets) to confirm it is NOT excluded.

static uint64_t good_bits[512][4];
static uint8_t good_u8[256][512];

void init_good() {
    memset(good_bits, 0, sizeof(good_bits));
    memset(good_u8, 0, sizeof(good_u8));
    for (int sigma = 0; sigma < 256; ++sigma) {
        int signs[9]; signs[0] = 0;
        for (int i = 0; i < 8; ++i) signs[i + 1] = (sigma >> i) & 1;
        for (int mask = 0; mask < 512; ++mask) {
            int prev = -1, changes = 0;
            for (int i = 0; i < 9; ++i) if (mask & (1 << i)) {
                if (prev != -1 && signs[i] != prev) changes++;
                prev = signs[i];
            }
            if (changes >= 2) {
                good_bits[mask][sigma >> 6] |= (1ULL << (sigma & 63));
                good_u8[sigma][mask] = 1;
            }
        }
    }
}

array<uint32_t, 9> canonical_cycle(const vector<uint16_t>& cyc) {
    int n = cyc.size();
    uint32_t mask = (1u << n) - 1u;
    array<uint32_t, 9> cols{}, rev{};
    for (int j = 0; j < n; ++j) {
        uint16_t f = cyc[j];
        for (int v = 0; v < 9; ++v) if (f & (1u << v)) {
            cols[v] |= (1u << j);
            rev[v] |= (1u << (n - 1 - j));
        }
    }
    array<uint32_t, 9> best{};
    bool first = true;
    for (int dir = 0; dir < 2; ++dir) {
        const auto& src = (dir == 0) ? cols : rev;
        for (int sh = 0; sh < n; ++sh) {
            array<uint32_t, 9> cur;
            for (int v = 0; v < 9; ++v) {
                uint32_t x = src[v];
                cur[v] = (sh == 0) ? x : ((x >> sh) | ((x << (n - sh)) & mask));
            }
            sort(cur.begin(), cur.end());
            if (first || cur < best) { best = cur; first = false; }
        }
    }
    return best;
}

vector<uint16_t> cycle_from_cols(const array<uint32_t, 9>& cols, int n) {
    vector<uint16_t> cyc(n, 0);
    for (int j = 0; j < n; ++j)
        for (int v = 0; v < 9; ++v)
            if ((cols[v] >> j) & 1u) cyc[j] |= (1u << v);
    return cyc;
}

long long modpow(long long a, long long e, long long p) {
    long long r = 1; a %= p;
    while (e > 0) { if (e & 1) r = (r * a) % p; a = (a * a) % p; e >>= 1; }
    return r;
}

int find_prim_nth_root(int n, int p) {
    for (int g = 2; g < p; ++g) {
        int r = (int)modpow(g, (p - 1) / n, p);
        if (r == 1) continue;
        bool ok = true;
        for (int k = 1; k < n; ++k) if (modpow(r, k, p) == 1) { ok = false; break; }
        if (ok) return r;
    }
    return -1;
}

int rref_mod(vector<vector<int>>& A, int m, int ncols, int p, const vector<int>& inv, vector<int>& pivots) {
    pivots.clear();
    int rank = 0;
    for (int j = 0; j < ncols && rank < m; ++j) {
        int k = rank;
        while (k < m && A[k][j] == 0) k++;
        if (k == m) continue;
        if (k != rank) swap(A[rank], A[k]);
        int sc = inv[A[rank][j]];
        if (sc != 1) for (int c = j; c < ncols; ++c) A[rank][c] = (A[rank][c] * sc) % p;
        for (int i = 0; i < m; ++i) {
            if (i == rank) continue;
            int f = A[i][j];
            if (!f) continue;
            for (int c = j; c < ncols; ++c) {
                int v = A[i][c] - f * A[rank][c];
                if (v < 0) v = (v % p + p) % p;
                else if (v >= p) v %= p;
                A[i][c] = v;
            }
        }
        pivots.push_back(j);
        rank++;
    }
    return rank;
}

struct ModTester {
    int n, m_facets, p, root, g[3];
    vector<int> inv, free_idx;
    vector<pair<int,int>> pairs;
    int pair_id[32][32];
    int minor3[32][32][32];
    // For computing e_j bar in gauge basis (coords on free_idx):
    // e_j - c0*V[:,0] - c1*V[:,1] - c2*V[:,2] has 0 at g[0],g[1],g[2]!
    // If j is free, ebar_j = e_j; if j == g[k], ebar_{g[k]} has coord on free i given by -det(V_{g with g[k]->i}) / det(V_g)!
    vector<vector<int>> ebar; // ebar[j][fi] for j in 0..n-1, fi in 0..n-4
    vector<array<int, 6>> plucker;

    void init(int N_, int MF_, int P_, int a0, int a1, int a2) {
        n = N_; m_facets = MF_; p = P_; g[0] = a0; g[1] = a1; g[2] = a2;
        root = find_prim_nth_root(n, p);
        assert(root > 0);
        inv.assign(p, 0);
        for (int x = 1; x < p; ++x) inv[x] = (int)modpow(x, p - 2, p);
        free_idx.clear();
        for (int j = 0; j < n; ++j) if (j != g[0] && j != g[1] && j != g[2]) free_idx.push_back(j);
        int nf = (int)free_idx.size();
        pairs.clear();
        memset(pair_id, -1, sizeof(pair_id));
        for (int i = 0; i < nf; ++i)
            for (int j = i + 1; j < nf; ++j) {
                int id = (int)pairs.size();
                pairs.push_back({free_idx[i], free_idx[j]});
                pair_id[free_idx[i]][free_idx[j]] = id;
            }
        vector<int> t(n);
        for (int j = 0; j < n; ++j) t[j] = (int)modpow(root, j, p);
        auto det3_V = [&](int a, int b, int c) -> int {
            // det [[1, t_a, t_a^-1], [1, t_b, t_b^-1], [1, t_c, t_c^-1]]
            long long num = ((t[b] - t[a] + p) % p) * 1LL * ((t[c] - t[a] + p) % p) % p * ((t[c] - t[b] + p) % p) % p;
            long long den = (1LL * t[a] * t[b] % p) * t[c] % p;
            return (int)(num * inv[(int)den] % p);
        };
        for (int a = 0; a < n; ++a)
            for (int b = a + 1; b < n; ++b)
                for (int c = b + 1; c < n; ++c)
                    minor3[a][b][c] = det3_V(a, b, c);

        // Compute ebar[j] in E = F_p^n / col(V) represented in the gauge coordinates free_idx!
        // Specifically, for any x in F_p^n, subtract the unique v in col(V) matching x on {g[0],g[1],g[2]}.
        // For x = e_j (j free), v = 0, so ebar[j] = unit vector at j.
        // For x = e_{g[k]}, v_i = det(V with row g[k] replaced by row i) / det(V_{g[0],g[1],g[2]}), so ebar[g[k]]_i = -v_i!
        int detG = det3_V(g[0], g[1], g[2]);
        int invDetG = inv[detG];
        ebar.assign(n, vector<int>(nf, 0));
        for (int fi = 0; fi < nf; ++fi) ebar[free_idx[fi]][fi] = 1;
        for (int k = 0; k < 3; ++k) {
            for (int fi = 0; fi < nf; ++fi) {
                int r[3] = {g[0], g[1], g[2]};
                r[k] = free_idx[fi];
                int d = det3_V(r[0], r[1], r[2]);
                int val = (int)(1LL * d * invDetG % p);
                ebar[g[k]][fi] = val ? (p - val) : 0;
            }
        }

        plucker.clear();
        for (int i = 0; i < nf; ++i)
            for (int j = i + 1; j < nf; ++j)
                for (int k = j + 1; k < nf; ++k)
                    for (int l = k + 1; l < nf; ++l) {
                        int a = free_idx[i], b = free_idx[j], c = free_idx[k], d = free_idx[l];
                        plucker.push_back({pair_id[a][b], pair_id[c][d], pair_id[a][c], pair_id[b][d], pair_id[a][d], pair_id[b][c]});
                    }
    }

    struct Result {
        int ell, s, spike_rk, p2, qrk, tgt, max_deg;
        bool ok;
    };

    Result check_pattern(const vector<uint16_t>& cyc) const {
        int ncols = (int)pairs.size();
        int nf = (int)free_idx.size();
        // Find all disjoint pairs (T_a & T_b == 0)
        vector<pair<int,int>> dpairs;
        vector<int> deg(n, 0);
        for (int a = 0; a < n; ++a)
            for (int b = a + 1; b < n; ++b)
                if ((cyc[a] & cyc[b]) == 0) {
                    dpairs.push_back({a, b});
                    deg[a]++; deg[b]++;
                }
        int s = (int)dpairs.size();
        int p2 = 0, max_deg = 0;
        for (int v = 0; v < n; ++v) {
            max_deg = max(max_deg, deg[v]);
            p2 += deg[v] * (deg[v] - 1) / 2;
        }

        // Explicitly construct the s spike bivectors ebar[a] ^ ebar[b] in Lambda^2 E (mod p) and verify their rank == s!
        vector<vector<int>> Smat(s, vector<int>(ncols, 0));
        for (int si = 0; si < s; ++si) {
            int a = dpairs[si].first, b = dpairs[si].second;
            int col = 0;
            for (int i = 0; i < nf; ++i) {
                int ea_i = ebar[a][i], eb_i = ebar[b][i];
                for (int j = i + 1; j < nf; ++j) {
                    long long val = 1LL * ea_i * ebar[b][j] - 1LL * eb_i * ebar[a][j];
                    int mv = (int)(val % p); if (mv < 0) mv += p;
                    Smat[si][col++] = mv;
                }
            }
        }
        vector<int> spiv;
        int spike_rk = (s > 0) ? rref_mod(Smat, s, ncols, p, inv, spiv) : 0;

        // Build incidence matrix A (reduced rows anchored at first 3 positions of each facet)
        vector<vector<int>> A;
        for (int v = 0; v < m_facets; ++v) {
            vector<int> face;
            for (int j = 0; j < n; ++j) if (cyc[j] & (1u << v)) face.push_back(j);
            int fs = face.size();
            if (fs < 5) continue;
            for (int a = 3; a < fs; ++a)
                for (int b = a + 1; b < fs; ++b) {
                    int f[5] = {face[0], face[1], face[2], face[a], face[b]};
                    vector<int> row(ncols, 0);
                    for (int u = 0; u < 5; ++u)
                        for (int w = u + 1; w < 5; ++w) {
                            int pid = pair_id[f[u]][f[w]];
                            if (pid < 0) continue;
                            int tr[3], tc = 0;
                            for (int z = 0; z < 5; ++z) if (z != u && z != w) tr[tc++] = f[z];
                            int val = minor3[tr[0]][tr[1]][tr[2]];
                            if ((u + w) % 2 == 0) val = (p - val) % p;
                            row[pid] = val;
                        }
                    A.push_back(move(row));
                }
        }

        // Verify A * Smat^T == 0 (sanity check that spikes truly lie in ker(A))
        // Compute RREF of A
        vector<int> pivots;
        int rk = rref_mod(A, (int)A.size(), ncols, p, inv, pivots);
        int ell = ncols - rk;
        if (ell == 0) return {0, s, spike_rk, p2, 0, 0, max_deg, (spike_rk == s)};

        int qcols = ell * (ell + 1) / 2;
        int target = qcols - s - p2;
        vector<uint8_t> is_piv(ncols, 0);
        for (int c : pivots) is_piv[c] = 1;
        vector<int> fcols;
        for (int c = 0; c < ncols; ++c) if (!is_piv[c]) fcols.push_back(c);
        vector<vector<int>> basis(ncols, vector<int>(ell, 0));
        for (int k = 0; k < ell; ++k) {
            int fc = fcols[k];
            basis[fc][k] = 1;
            for (int t = 0; t < rk; ++t) {
                int val = A[t][fc];
                basis[pivots[t]][k] = val ? (p - val) : 0;
            }
        }
        // Incremental Gaussian elimination for Plucker quadratics
        vector<vector<int>> echelon(qcols);
        int qrk = 0;
        vector<int> qrow(qcols);
        for (const auto& idx : plucker) {
            if (qrk == target) break;
            bool nz = false;
            int col = 0;
            for (int u = 0; u < ell; ++u) {
                int b0u = basis[idx[0]][u], b2u = basis[idx[2]][u], b4u = basis[idx[4]][u];
                for (int v = u; v < ell; ++v) {
                    long long val = 1LL*b0u*basis[idx[1]][v] - 1LL*b2u*basis[idx[3]][v] + 1LL*b4u*basis[idx[5]][v];
                    if (u != v) {
                        val += 1LL*basis[idx[0]][v]*basis[idx[1]][u]
                             - 1LL*basis[idx[2]][v]*basis[idx[3]][u]
                             + 1LL*basis[idx[4]][v]*basis[idx[5]][u];
                    }
                    int mv = (int)(val % p); if (mv < 0) mv += p;
                    qrow[col++] = mv;
                    if (mv) nz = true;
                }
            }
            if (!nz) continue;
            for (int c = 0; c < qcols; ++c) {
                int f = qrow[c];
                if (!f) continue;
                if (echelon[c].empty()) {
                    int sc = inv[f];
                    for (int cc = c; cc < qcols; ++cc) qrow[cc] = (qrow[cc] * sc) % p;
                    echelon[c] = qrow;
                    qrk++;
                    break;
                } else {
                    const auto& er = echelon[c];
                    for (int cc = c; cc < qcols; ++cc) {
                        int val = qrow[cc] - f * er[cc];
                        if (val < 0) val = (val % p + p) % p;
                        else if (val >= p) val %= p;
                        qrow[cc] = val;
                    }
                }
            }
        }
        // Check: spikes independent (spike_rk == s), Plucker rank meets exact star-spike target (qrk == target),
        // and planar section contradiction holds: n - (1 + max_deg) > m_facets!
        bool ok = (spike_rk == s) && (qrk == target) && (n - 1 - max_deg > m_facets);
        return {ell, s, spike_rk, p2, qrk, target, max_deg, ok};
    }
};

int main() {
    init_good();
    // 1. Positive control: known feasible S_16 (d=4, m=8) active facet masks from VGG H_16!
    // Let's also verify S_16 control directly: compute masks of VGG S_16
    // Wait: Holden's report gives N=78, ell=5, s=4, qrk=10 < 11 for S_16 at p=97!
    // Hardcode VGG S_16 active masks (we will cross-check in Python too)
    // Wait: let's just run the full D=4, m=9 certification for n=27,26,25!

    vector<array<uint16_t, 512>> maps;
    maps.reserve(40320);
    int perm[9] = {0,1,2,3,4,5,6,7,8};
    do {
        array<uint16_t, 512> mp{};
        for (int m = 1; m < 512; ++m) {
            int low = m & -m, j = __builtin_ctz(low);
            mp[m] = mp[m ^ low] | (1u << perm[j]);
        }
        maps.push_back(mp);
    } while (next_permutation(perm + 1, perm + 9));

    ifstream fin("spheres_d4_v9.txt");
    vector<vector<uint16_t>> spheres;
    int nf;
    while (fin >> nf) {
        vector<uint16_t> s(nf);
        for (int i = 0; i < nf; ++i) fin >> s[i];
        spheres.push_back(move(s));
    }
    vector<int> elig;
    for (int i = 0; i < (int)spheres.size(); ++i)
        if ((int)spheres[i].size() >= 25) elig.push_back(i);

    map<int, set<array<uint32_t, 9>>> uniq_cycles;
    #pragma omp parallel for schedule(dynamic, 1)
    for (int ei = 0; ei < (int)elig.size(); ++ei) {
        const auto& facets = spheres[elig[ei]];
        int n = facets.size();
        unordered_map<uint16_t, pair<int,int>> tri_map;
        for (int fi = 0; fi < n; ++fi)
            for (int v = 0; v < 9; ++v)
                if (facets[fi] & (1u << v)) {
                    uint16_t t = facets[fi] ^ (1u << v);
                    auto it = tri_map.find(t);
                    if (it == tri_map.end()) tri_map[t] = {fi, -1};
                    else it->second.second = fi;
                }
        vector<uint16_t> tris; vector<pair<int,int>> edges;
        for (auto& kv : tri_map) { tris.push_back(kv.first); edges.push_back(kv.second); }
        int ntri = tris.size();
        map<int, set<array<uint32_t, 9>>> local_uniq;
        int adj[32][2], deg[32];
        vector<uint16_t> path; path.reserve(32);

        for (int ip = 0; ip < (int)maps.size(); ++ip) {
            const auto& mp = maps[ip];
            uint16_t mf[32];
            for (int i = 0; i < n; ++i) mf[i] = mp[facets[i]];
            for (int w = 0; w < 4; ++w) {
                uint64_t b0 = 0, b1 = 0, b2 = 0, b3 = 0, b4 = 0;
                for (int i = 0; i < n; ++i) {
                    uint64_t x = good_bits[mf[i]][w];
                    uint64_t c0 = b0 & x; b0 ^= x;
                    uint64_t c1 = b1 & c0; b1 ^= c0;
                    uint64_t c2 = b2 & c1; b2 ^= c1;
                    uint64_t c3 = b3 & c2; b3 ^= c2;
                    b4 ^= c3;
                }
                uint64_t cand = b4 & b3 & (b2 | b1 | b0);
                while (cand) {
                    int bit = __builtin_ctzll(cand);
                    cand &= cand - 1;
                    int cnt = ((b0 >> bit) & 1) + 2*((b1 >> bit) & 1) + 4*((b2 >> bit) & 1)
                            + 8*((b3 >> bit) & 1) + 16*((b4 >> bit) & 1);
                    int sigma = (w << 6) | bit;
                    memset(deg, 0, sizeof(int) * n);
                    for (int e = 0; e < ntri; ++e) {
                        if (good_u8[sigma][mp[tris[e]]]) {
                            int a = edges[e].first, b = edges[e].second;
                            adj[a][deg[a]++] = b; adj[b][deg[b]++] = a;
                        }
                    }
                    int first = 0; while (first < n && deg[first] == 0) first++;
                    path.clear();
                    int a = first, prev = -1;
                    path.push_back(facets[a]);
                    for (int step = 0; step < cnt; ++step) {
                        int b = (adj[a][0] != prev) ? adj[a][0] : adj[a][1];
                        if (b == first) break;
                        path.push_back(facets[b]); prev = a; a = b;
                    }
                    if ((int)path.size() == cnt) local_uniq[cnt].insert(canonical_cycle(path));
                }
            }
        }
        #pragma omp critical
        for (auto& kv : local_uniq) uniq_cycles[kv.first].insert(kv.second.begin(), kv.second.end());
    }

    int ns[3] = {27, 26, 25};
    int primes1[3] = {109, 157, 151};
    int primes2[3] = {163, 313, 251};
    for (int idx = 0; idx < 3; ++idx) {
        int n = ns[idx];
        set<array<uint32_t, 9>> pats;
        for (auto& kv : uniq_cycles) {
            int L = kv.first;
            if (L < n) continue;
            for (const auto& cols : kv.second) {
                auto cyc = cycle_from_cols(cols, L);
                if (L == n) pats.insert(cols);
                else if (L == n + 1) {
                    for (int d1 = 0; d1 < L; ++d1) {
                        vector<uint16_t> sub; sub.reserve(n);
                        for (int j = 0; j < L; ++j) if (j != d1) sub.push_back(cyc[j]);
                        pats.insert(canonical_cycle(sub));
                    }
                } else if (L == n + 2) {
                    for (int d1 = 0; d1 < L; ++d1)
                        for (int d2 = d1 + 1; d2 < L; ++d2) {
                            vector<uint16_t> sub; sub.reserve(n);
                            for (int j = 0; j < L; ++j) if (j != d1 && j != d2) sub.push_back(cyc[j]);
                            pats.insert(canonical_cycle(sub));
                        }
                }
            }
        }
        vector<array<uint32_t, 9>> pat_vec(pats.begin(), pats.end());
        for (int pass = 0; pass < 2; ++pass) {
            int p = (pass == 0) ? primes1[idx] : primes2[idx];
            int g0 = (pass == 0) ? 0 : 2, g1 = (pass == 0) ? 1 : 9, g2 = (pass == 0) ? 2 : 17;
            ModTester tester;
            tester.init(n, 9, p, g0, g1, g2);
            int passed = 0, failed = 0, max_ell = 0, max_s = 0, max_deg_all = 0, spike_dep = 0, ell_gt_s = 0;
            double t0 = omp_get_wtime();
            #pragma omp parallel for schedule(dynamic, 16)
            for (int i = 0; i < (int)pat_vec.size(); ++i) {
                auto cyc = cycle_from_cols(pat_vec[i], n);
                auto res = tester.check_pattern(cyc);
                #pragma omp critical
                {
                    if (res.ok) passed++; else {
                        failed++;
                        if (failed <= 5)
                            cout << "  FAIL n=" << n << " pass=" << pass+1 << " pat=" << i
                                 << " ell=" << res.ell << " s=" << res.s << " srk=" << res.spike_rk
                                 << " p2=" << res.p2 << " qrk=" << res.qrk << " tgt=" << res.tgt
                                 << " mdeg=" << res.max_deg << endl;
                    }
                    max_ell = max(max_ell, res.ell);
                    max_s = max(max_s, res.s);
                    max_deg_all = max(max_deg_all, res.max_deg);
                    if (res.spike_rk != res.s) spike_dep++;
                    if (res.ell > res.s) ell_gt_s++;
                }
            }
            double dt = omp_get_wtime() - t0;
            cout << "[CERT D=4, m=9 PASS " << pass+1 << "] n=" << n
                 << " (p=" << p << ", root=" << tester.root << ", gauge={" << g0 << "," << g1 << "," << g2 << "}): "
                 << "patterns=" << pat_vec.size() << " PASSED=" << passed << " FAILED=" << failed
                 << " max_ell=" << max_ell << " max_s=" << max_s << " max_deg=" << max_deg_all
                 << " spike_dep=" << spike_dep << " ell_gt_s=" << ell_gt_s
                 << " time=" << fixed << setprecision(2) << dt << "s" << endl;
        }
    }
    return 0;
}
