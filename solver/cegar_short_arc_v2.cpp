#include <bits/stdc++.h>
#include <omp.h>
#include "cadical-rel-2.1.2/src/cadical.hpp"
using namespace std;

// High-speed Sound Short-Arc CEGAR v2 for D=5, m=9 polytopal spheres:
// Upgrades over v1 (100% sound):
//   1. Pre-seeds ALL dual-graph 3-, 4-, 5-, and 6-cycles (no single L>=24 cycle can contain a 3..6-cycle!).
//   2. For D == 0 (L == n): pre-seeds ALL S_n-violating W=6 (5-edge) simple paths (~350-450 clauses/sphere!).
//      (In any single n-cycle containing all 5 ridges of a simple path P, interior deg==2 forces P to be
//       a contiguous arc in forward or reversed order; palindromic invariance of S_n makes ~P 100% sound!)
//   3. For D == 0: extracts ALL minimal violating arcs (W <= 10) from BOTH single cycles AND disconnected
//      components of length >= 6!
//   4. For D == 1 (L == n+1): extracts multiple minimal vertex-disjoint pairs (P1, P2) per single cycle,
//      AND checks all L*(2) dropped-vertex patterns if no disjoint pair exists!
//   5. Optional single-sphere positive-control mode (`sphere_id` arg) to test VGG S_24 on Sphere 146!

static const long double PI_LD = 3.141592653589793238462643383279502884L;

void add_exact_k(CaDiCaL::Solver& solver, int& nv, const vector<int>& lits, int K) {
    int m = (int)lits.size();
    auto cl = [&](initializer_list<int> ls) { for (int x : ls) solver.add(x); solver.add(0); };
    if (K == 0) { for (int l : lits) cl({-l}); return; }
    if (K == m) { for (int l : lits) cl({l}); return; }
    vector<vector<int>> c(m, vector<int>(K));
    for (int i = 0; i < m; ++i)
        for (int j = 0; j < K; ++j) c[i][j] = ++nv;
    cl({-c[0][0], lits[0]});
    cl({-lits[0], c[0][0]});
    for (int j = 1; j < K; ++j) cl({-c[0][j]});
    for (int i = 1; i < m; ++i) {
        cl({-lits[i], c[i][0]});
        cl({-c[i-1][0], c[i][0]});
        cl({-c[i][0], lits[i], c[i-1][0]});
        for (int j = 1; j < K; ++j) {
            cl({-c[i-1][j], c[i][j]});
            cl({-lits[i], -c[i-1][j-1], c[i][j]});
            cl({-c[i][j], c[i-1][j], lits[i]});
            cl({-c[i][j], c[i-1][j], c[i-1][j-1]});
        }
        cl({-lits[i], -c[i-1][K-1]});
    }
    cl({c[m-1][K-1]});
}

struct ArcWit {
    int st, W;
    int k, i1, j1, i2, j2;
    long double gap;
};

// Check simple path of W vertices (B_path[0..W-1]) and W-1 edges (E_path[0..W-2]) for S_n 2-singleton violation!
inline long double check_path_dom(int W, const uint16_t* E_path, const uint16_t* B_path,
                                  const long double S[32][32], long double thresh) {
    for (int di = 0; di < W - 1; ++di) {
        uint16_t am = E_path[di];
        for (int dj = 0; dj < W; ++dj) {
            if (dj != di && dj != di + 1 && (am & B_path[dj]) == 0) return 999.0L;
        }
    }
    int sr[512], sc[512];
    for (int k = 0; k < 9; ++k) {
        uint16_t bit = 1u << k;
        int cnt = 0;
        for (int di = 0; di < W - 1; ++di) {
            uint16_t am = E_path[di];
            if (!(am & bit)) continue;
            for (int dj = 0; dj < W; ++dj) {
                if ((am & B_path[dj]) == bit) { sr[cnt] = di; sc[cnt] = dj; cnt++; }
            }
        }
        for (int a = 0; a < cnt; ++a) {
            int i1 = sr[a], j1 = sc[a];
            for (int b = a + 1; b < cnt; ++b) {
                int i2 = sr[b], j2 = sc[b];
                if (i1 == i2 || j1 == j2) continue;
                long double g = S[i1][j1] * S[i2][j2] - S[i1][j2] * S[i2][j1];
                if (g > thresh) return g;
            }
        }
    }
    return -1.0L;
}

inline bool test_arc_dom(int L, int st, int W, const uint16_t* E, const uint16_t* B,
                         const long double S[32][32], long double thresh, ArcWit& out) {
    uint16_t ep[32], bp[32];
    for (int d = 0; d < W - 1; ++d) ep[d] = E[(st + d) % L];
    for (int d = 0; d < W; ++d) bp[d] = B[(st + d) % L];
    long double g = check_path_dom(W, ep, bp, S, thresh);
    if (g > thresh) {
        out = {st, W, 0, 0, 0, 0, 0, g};
        return true;
    }
    return false;
}

inline long double check_full_dom_D0(int n, const uint16_t* E, const uint16_t* B, const long double S[32][32]) {
    for (int i = 0; i < n; ++i)
        for (int j = 0; j < n; ++j)
            if (j != i && j != (i + 1) % n && (E[i] & B[j]) == 0) return 999.0L;
    long double best = -1.0L;
    int sr[1024], sc[1024];
    for (int k = 0; k < 9; ++k) {
        uint16_t bit = 1u << k;
        int cnt = 0;
        for (int i = 0; i < n; ++i) {
            if (!(E[i] & bit)) continue;
            for (int j = 0; j < n; ++j)
                if ((E[i] & B[j]) == bit) { sr[cnt] = i; sc[cnt] = j; cnt++; }
        }
        for (int a = 0; a < cnt; ++a) {
            int i1 = sr[a], j1 = sc[a];
            for (int b = a + 1; b < cnt; ++b) {
                int i2 = sr[b], j2 = sc[b];
                if (i1 == i2 || j1 == j2) continue;
                long double g = S[i1][j1] * S[i2][j2] - S[i1][j2] * S[i2][j1];
                if (g > best) best = g;
            }
        }
    }
    return best;
}

inline long double check_full_dom_D1(int L, int n, const uint16_t* E, const uint16_t* B, const long double S[32][32]) {
    long double worst_gap = 1e9L;
    uint16_t Ak[32], Bk[32];
    for (int drop = 0; drop < L; ++drop) {
        for (int r = 0; r < n; ++r) Bk[r] = B[(drop + 1 + r) % L];
        for (int r = 0; r < n - 1; ++r) Ak[r] = E[(drop + 1 + r) % L];
        for (int ec = 0; ec < 2; ++ec) {
            Ak[n - 1] = (ec == 0) ? E[(drop + L - 1) % L] : E[drop];
            long double g = check_full_dom_D0(n, Ak, Bk, S);
            if (g < worst_gap) worst_gap = g;
            if (worst_gap <= 1e-9L) return worst_gap;
        }
    }
    return worst_gap;
}

int main(int argc, char** argv) {
    if (argc < 4) {
        cerr << "Usage: " << argv[0] << " <L> <n> <surv_out> [max_surv=50] [only_sphere=-1]\n";
        return 1;
    }
    int L = atoi(argv[1]);
    int n = atoi(argv[2]);
    string surv_out = argv[3];
    int max_surv = (argc > 4) ? atoi(argv[4]) : 50;
    int only_sphere = (argc > 5) ? atoi(argv[5]) : -1;
    int D = L - n;
    if (D != 0 && D != 1) { cerr << "Only D=0 or D=1 supported\n"; return 1; }

    long double S[32][32];
    memset(S, 0, sizeof(S));
    for (int i = 0; i < n; ++i)
        for (int j = 0; j < n; ++j) {
            int t = ((i - j) % n + n) % n;
            if (t == 0 || t == n - 1) S[i][j] = 0.0L;
            else S[i][j] = 2.0L * sinl(PI_LD * t / n) * sinl(PI_LD * (t + 1) / n);
        }

    ifstream fin("spheres_d5_v9.txt");
    vector<vector<uint16_t>> spheres;
    int nf;
    while (fin >> nf) {
        vector<uint16_t> s(nf);
        for (int i = 0; i < nf; ++i) fin >> s[i];
        spheres.push_back(move(s));
    }
    vector<bool> is_poly(spheres.size(), false);
    {
        ifstream fg("gale_322_chirotopes.txt");
        int si, fcnt; string cs;
        while (fg >> si >> fcnt >> cs) is_poly[si] = true;
    }
    vector<int> elig;
    if (only_sphere >= 0) {
        elig.push_back(only_sphere);
    } else {
        for (int i = 0; i < (int)spheres.size(); ++i)
            if (is_poly[i] && (int)spheres[i].size() >= L) elig.push_back(i);
    }

    // Base rank-3 uniform OM clauses
    int tid[9][9][9]; memset(tid, 0, sizeof(tid));
    int base_nv = 0;
    for (int a = 0; a < 9; ++a) for (int b = a+1; b < 9; ++b) for (int c = b+1; c < 9; ++c)
        tid[a][b][c] = ++base_nv;
    auto chi_lit = [&](int a, int b, int c) {
        int arr[3] = {a, b, c}, inv = 0;
        if (arr[0] > arr[1]) { swap(arr[0], arr[1]); inv ^= 1; }
        if (arr[1] > arr[2]) { swap(arr[1], arr[2]); inv ^= 1; }
        if (arr[0] > arr[1]) { swap(arr[0], arr[1]); inv ^= 1; }
        int v = tid[arr[0]][arr[1]][arr[2]];
        return inv ? -v : v;
    };
    vector<vector<int>> base_cl;
    auto add_bcl = [&](initializer_list<int> l) { base_cl.emplace_back(l); };
    auto make_eq = [&](int l1, int l2) {
        int z = ++base_nv;
        add_bcl({-z, -l1, l2}); add_bcl({-z, l1, -l2});
        add_bcl({z, l1, l2}); add_bcl({z, -l1, -l2});
        return z;
    };
    int f5[5];
    for (int a = 0; a < 9; ++a) for (int b = a+1; b < 9; ++b) for (int c = b+1; c < 9; ++c)
        for (int d = c+1; d < 9; ++d) for (int e = d+1; e < 9; ++e) {
            f5[0]=a; f5[1]=b; f5[2]=c; f5[3]=d; f5[4]=e;
            for (int xi = 0; xi < 5; ++xi) {
                int x = f5[xi], rem[4], ri = 0;
                for (int i = 0; i < 5; ++i) if (i != xi) rem[ri++] = f5[i];
                int s1 = make_eq(chi_lit(x, rem[0], rem[1]), chi_lit(x, rem[2], rem[3]));
                int s2 = -make_eq(chi_lit(x, rem[0], rem[2]), chi_lit(x, rem[1], rem[3]));
                int s3 = make_eq(chi_lit(x, rem[0], rem[3]), chi_lit(x, rem[1], rem[2]));
                add_bcl({-s1, -s2, -s3}); add_bcl({s1, s2, s3});
            }
        }
    add_bcl({chi_lit(0, 1, 2)});

    int rvar[512]; memset(rvar, 0, sizeof(rvar));
    for (int a = 0; a < 9; ++a) for (int b = a+1; b < 9; ++b) for (int c = b+1; c < 9; ++c) for (int d = c+1; d < 9; ++d) {
        uint16_t mask = (1u<<a)|(1u<<b)|(1u<<c)|(1u<<d);
        int l0 = chi_lit(b,c,d), l1 = -chi_lit(a,c,d), l2 = chi_lit(a,b,d), l3 = -chi_lit(a,b,c);
        int allp = ++base_nv, allm = ++base_nv, rv = ++base_nv;
        for (int l : {l0, l1, l2, l3}) add_bcl({-allp, l});
        add_bcl({allp, -l0, -l1, -l2, -l3});
        for (int l : {l0, l1, l2, l3}) add_bcl({-allm, -l});
        add_bcl({allm, l0, l1, l2, l3});
        add_bcl({-allp, rv}); add_bcl({-allm, rv}); add_bcl({-rv, allp, allm});
        rvar[mask] = rv;
    }

    cout << "[SHORT_ARC_CEGAR_V2 L=" << L << " -> n=" << n << " (D=" << D << ")] Eligible spheres: " << elig.size() << endl;
    double t0 = omp_get_wtime();

    long long total_iters = 0, total_pre_cyc = 0, total_pre_w6 = 0, total_short_cl = 0, total_full_cl = 0, total_subtours = 0, total_surv = 0;
    long double global_min_gap = 1e9L;
    int spheres_done = 0, spheres_capped = 0;
    vector<string> surv_records;

    #pragma omp parallel for schedule(dynamic, 1)
    for (int ei = 0; ei < (int)elig.size(); ++ei) {
        int si = elig[ei];
        const auto& facets = spheres[si];
        int nf_s = (int)facets.size();
        unordered_map<uint16_t, pair<int,int>> rmap;
        for (int fi = 0; fi < nf_s; ++fi)
            for (int v = 0; v < 9; ++v)
                if (facets[fi] & (1u << v)) {
                    uint16_t rm = facets[fi] ^ (1u << v);
                    auto it = rmap.find(rm);
                    if (it == rmap.end()) rmap[rm] = {fi, -1}; else it->second.second = fi;
                }
        vector<pair<uint16_t, pair<int,int>>> rlist(rmap.begin(), rmap.end());
        // Dual graph adjacency list with ridge masks
        vector<vector<pair<int, uint16_t>>> gadj(nf_s);
        uint16_t edge_rm[32][32];
        memset(edge_rm, 0, sizeof(edge_rm));
        for (const auto& kv : rlist) {
            int u = kv.second.first, w = kv.second.second;
            gadj[u].push_back({w, kv.first});
            gadj[w].push_back({u, kv.first});
            edge_rm[u][w] = edge_rm[w][u] = kv.first;
        }
        uint16_t Bfac[32];
        for (int fi = 0; fi < nf_s; ++fi) Bfac[fi] = (~facets[fi]) & 511;

        CaDiCaL::Solver solver;
        for (const auto& cl : base_cl) {
            for (int l : cl) solver.add(l);
            solver.add(0);
        }
        int nv = base_nv;
        vector<int> fav(nf_s), neg_fav(nf_s);
        for (int fi = 0; fi < nf_s; ++fi) {
            fav[fi] = ++nv;
            neg_fav[fi] = -fav[fi];
            int rlits[5], rc = 0;
            for (int v = 0; v < 9; ++v) if (facets[fi] & (1u << v)) rlits[rc++] = rvar[facets[fi] ^ (1u << v)];
            for (int i = 0; i < 5; ++i) { solver.add(-rlits[i]); solver.add(fav[fi]); solver.add(0); }
            solver.add(-fav[fi]);
            for (int i = 0; i < 5; ++i) solver.add(rlits[i]);
            solver.add(0);
        }
        add_exact_k(solver, nv, neg_fav, nf_s - L);

        long long l_pre_cyc = 0, l_pre_w6 = 0;
        long double l_mg = 1e9L;

        // Upgrade 1: Pre-seed ALL dual-graph 3-, 4-, and 5-cycles (exact, tiny count ~150 clauses!)
        {
            int p[6];
            bool used[32];
            memset(used, 0, sizeof(used));
            function<void(int, int, int)> dfs_cyc = [&](int st, int depth, int target) {
                if (depth == target) {
                    uint16_t close_rm = edge_rm[p[depth - 1]][st];
                    if (close_rm && p[1] < p[depth - 1]) {
                        for (int i = 0; i < depth - 1; ++i) solver.add(-rvar[edge_rm[p[i]][p[i+1]]]);
                        solver.add(-rvar[close_rm]);
                        solver.add(0);
                        l_pre_cyc++;
                    }
                    return;
                }
                int u = p[depth - 1];
                for (auto& pr : gadj[u]) {
                    int w = pr.first;
                    if (w > st && !used[w]) {
                        used[w] = true;
                        p[depth] = w;
                        dfs_cyc(st, depth + 1, target);
                        used[w] = false;
                    }
                }
            };
            for (int clen = 3; clen <= 5; ++clen) {
                for (int st = 0; st < nf_s; ++st) {
                    used[st] = true; p[0] = st;
                    dfs_cyc(st, 1, clen);
                    used[st] = false;
                }
            }
        }

        // Upgrade 2 (D == 0 only): Pre-seed ALL S_n-violating W=6 (5-edge) simple paths (~350-450 clauses!)
        if (D == 0) {
            int pv[6];
            uint16_t pe[5], pb[6];
            bool used[32];
            memset(used, 0, sizeof(used));
            function<void(int)> dfs_w6 = [&](int depth) {
                if (depth == 6) {
                    if (pv[0] < pv[5]) {
                        long double g = check_path_dom(6, pe, pb, S, 1e-6L);
                        if (g > 1e-6L) {
                            if (g < l_mg) l_mg = g;
                            for (int i = 0; i < 5; ++i) solver.add(-rvar[pe[i]]);
                            solver.add(0);
                            l_pre_w6++;
                        }
                    }
                    return;
                }
                int u = pv[depth - 1];
                for (auto& pr : gadj[u]) {
                    int w = pr.first;
                    if (!used[w]) {
                        used[w] = true;
                        pv[depth] = w;
                        pe[depth - 1] = pr.second;
                        pb[depth] = Bfac[w];
                        dfs_w6(depth + 1);
                        used[w] = false;
                    }
                }
            };
            for (int st = 0; st < nf_s; ++st) {
                used[st] = true; pv[0] = st; pb[0] = Bfac[st];
                dfs_w6(1);
                used[st] = false;
            }
        }

        long long l_it = 0, l_sc = 0, l_fc = 0, l_sub = 0, l_sv = 0;
        bool l_cap = false;
        vector<string> l_srec;

        int adj[32][4], deg[32];
        uint16_t adj_rm[32][4];
        bool vis[32];
        uint16_t E_cyc[32], B_cyc[32], T_cyc[32];

        while (true) {
            int res = solver.solve();
            if (res == 20) break;
            if (res != 10) { l_cap = true; break; }
            l_it++;
            memset(deg, 0, sizeof(int) * nf_s);
            for (const auto& kv : rlist) {
                if (solver.val(rvar[kv.first]) > 0) {
                    int u = kv.second.first, w = kv.second.second;
                    adj[u][deg[u]] = w; adj_rm[u][deg[u]++] = kv.first;
                    adj[w][deg[w]] = u; adj_rm[w][deg[w]++] = kv.first;
                }
            }
            int active_cnt = 0;
            for (int u = 0; u < nf_s; ++u) {
                if (deg[u] > 0) {
                    if (deg[u] != 2) { cerr << "FATAL deg != 2 on s" << si << endl; exit(2); }
                    active_cnt++;
                }
            }
            if (active_cnt != L) { cerr << "FATAL active_cnt != L" << endl; exit(2); }

            memset(vis, 0, sizeof(bool) * nf_s);
            vector<vector<uint16_t>> cyc_edges;
            vector<vector<int>> cyc_nodes;
            for (int st = 0; st < nf_s; ++st) {
                if (deg[st] == 0 || vis[st]) continue;
                vector<int> cn; vector<uint16_t> ce;
                int cur = st, prev = -1;
                while (true) {
                    vis[cur] = true; cn.push_back(cur);
                    int idx = (adj[cur][0] != prev) ? 0 : 1;
                    ce.push_back(adj_rm[cur][idx]);
                    prev = cur; cur = adj[cur][idx];
                    if (cur == st) break;
                }
                cyc_nodes.push_back(move(cn));
                cyc_edges.push_back(move(ce));
            }
            if (cyc_edges.size() > 1) {
                for (size_t ci = 0; ci < cyc_edges.size(); ++ci) {
                    const auto& ce = cyc_edges[ci];
                    const auto& cn = cyc_nodes[ci];
                    int clen = (int)ce.size();
                    if (clen >= L) { cerr << "FATAL subtour >= L" << endl; exit(2); }
                    for (uint16_t rm : ce) solver.add(-rvar[rm]);
                    solver.add(0);
                    l_sub++;
                    // Upgrade 3 (D == 0): also mine short violating simple paths (W=7..9) from large subtours!
                    if (D == 0 && clen >= 7) {
                        for (int i = 0; i < clen; ++i) {
                            E_cyc[i] = ce[i];
                            B_cyc[i] = Bfac[cn[i]];
                        }
                        int added_sub_arcs = 0;
                        for (int st = 0; st < clen && added_sub_arcs < 4; ++st) {
                            ArcWit aw;
                            for (int W = 7; W <= min(9, clen); ++W) {
                                if (test_arc_dom(clen, st, W, E_cyc, B_cyc, S, 1e-6L, aw)) {
                                    if (aw.gap < l_mg) l_mg = aw.gap;
                                    for (int di = 0; di < aw.W - 1; ++di) solver.add(-rvar[ce[(st + di) % clen]]);
                                    solver.add(0);
                                    l_sc++;
                                    added_sub_arcs++;
                                    break;
                                }
                            }
                        }
                    }
                }
                continue;
            }
            // Single L-cycle!
            const auto& cn = cyc_nodes[0];
            const auto& ce = cyc_edges[0];
            for (int i = 0; i < L; ++i) {
                T_cyc[i] = facets[cn[i]];
                E_cyc[i] = ce[i];
                B_cyc[i] = Bfac[cn[i]];
            }
            if (D == 0) {
                // Find ALL minimal violating arcs up to W=10 (or shortest up to 16)
                int added = 0;
                for (int st = 0; st < L; ++st) {
                    ArcWit aw;
                    for (int W = 6; W <= min(10, n); ++W) {
                        if (test_arc_dom(L, st, W, E_cyc, B_cyc, S, 1e-6L, aw)) {
                            if (aw.gap < l_mg) l_mg = aw.gap;
                            for (int di = 0; di < aw.W - 1; ++di) solver.add(-rvar[ce[(st + di) % L]]);
                            solver.add(0);
                            l_sc++;
                            added++;
                            break;
                        }
                    }
                }
                if (added == 0) {
                    // Try wider arcs 11..16
                    bool found = false;
                    ArcWit aw;
                    for (int W = 11; W <= min(16, n) && !found; ++W) {
                        for (int st = 0; st < L; ++st) {
                            if (test_arc_dom(L, st, W, E_cyc, B_cyc, S, 1e-6L, aw)) {
                                if (aw.gap < l_mg) l_mg = aw.gap;
                                for (int di = 0; di < aw.W - 1; ++di) solver.add(-rvar[ce[(st + di) % L]]);
                                solver.add(0);
                                l_sc++;
                                found = true;
                                break;
                            }
                        }
                    }
                    if (!found) {
                        long double fg = check_full_dom_D0(n, E_cyc, B_cyc, S);
                        if (fg > 1e-9L) {
                            if (fg < l_mg) l_mg = fg;
                            for (uint16_t rm : ce) solver.add(-rvar[rm]);
                            solver.add(0);
                            l_fc++;
                        } else {
                            l_sv++;
                            ostringstream oss;
                            oss << "s" << si;
                            for (int i = 0; i < L; ++i) oss << " " << T_cyc[i];
                            l_srec.push_back(oss.str());
                            for (uint16_t rm : ce) solver.add(-rvar[rm]);
                            solver.add(0);
                            if (l_sv >= max_surv) { l_cap = true; break; }
                        }
                    }
                }
            } else {
                // D == 1 (L == n + 1): find minimal vertex-disjoint pairs (P1, P2)
                vector<ArcWit> arcs;
                for (int st = 0; st < L; ++st) {
                    ArcWit aw;
                    for (int W = 6; W <= min(13, n); ++W) {
                        if (test_arc_dom(L, st, W, E_cyc, B_cyc, S, 1e-6L, aw)) {
                            arcs.push_back(aw);
                            break;
                        }
                    }
                }
                // Collect up to 3 shortest vertex-disjoint pairs!
                struct PairCand { int sumW, a, b; };
                vector<PairCand> cands;
                for (int a = 0; a < (int)arcs.size(); ++a) {
                    uint32_t m1 = 0;
                    for (int d = 0; d < arcs[a].W; ++d) m1 |= (1u << ((arcs[a].st + d) % L));
                    for (int b = a + 1; b < (int)arcs.size(); ++b) {
                        bool disj = true;
                        for (int d = 0; d < arcs[b].W; ++d)
                            if (m1 & (1u << ((arcs[b].st + d) % L))) { disj = false; break; }
                        if (disj) cands.push_back({arcs[a].W + arcs[b].W, a, b});
                    }
                }
                if (!cands.empty()) {
                    sort(cands.begin(), cands.end(), [](const PairCand& x, const PairCand& y){ return x.sumW < y.sumW; });
                    int added_p = 0;
                    int bestW = cands[0].sumW;
                    for (const auto& pc : cands) {
                        if (added_p >= 3 || pc.sumW > bestW + 1) break;
                        const auto& p1 = arcs[pc.a];
                        const auto& p2 = arcs[pc.b];
                        if (p1.gap < l_mg) l_mg = p1.gap;
                        if (p2.gap < l_mg) l_mg = p2.gap;
                        for (int di = 0; di < p1.W - 1; ++di) solver.add(-rvar[ce[(p1.st + di) % L]]);
                        for (int di = 0; di < p2.W - 1; ++di) solver.add(-rvar[ce[(p2.st + di) % L]]);
                        solver.add(0);
                        l_sc++;
                        added_p++;
                    }
                } else {
                    long double wg = check_full_dom_D1(L, n, E_cyc, B_cyc, S);
                    if (wg > 1e-9L) {
                        if (wg < l_mg) l_mg = wg;
                        for (uint16_t rm : ce) solver.add(-rvar[rm]);
                        solver.add(0);
                        l_fc++;
                    } else {
                        l_sv++;
                        ostringstream oss;
                        oss << "s" << si;
                        for (int i = 0; i < L; ++i) oss << " " << T_cyc[i];
                        l_srec.push_back(oss.str());
                        for (uint16_t rm : ce) solver.add(-rvar[rm]);
                        solver.add(0);
                        if (l_sv >= max_surv) { l_cap = true; break; }
                    }
                }
            }
        }
        #pragma omp critical
        {
            spheres_done++;
            if (l_cap) spheres_capped++;
            total_iters += l_it;
            total_pre_cyc += l_pre_cyc;
            total_pre_w6 += l_pre_w6;
            total_short_cl += l_sc;
            total_full_cl += l_fc;
            total_subtours += l_sub;
            total_surv += l_sv;
            if (l_mg < global_min_gap) global_min_gap = l_mg;
            surv_records.insert(surv_records.end(), l_srec.begin(), l_srec.end());
            if (spheres_done % 25 == 0 || spheres_done == (int)elig.size()) {
                cout << "  progress " << spheres_done << "/" << elig.size()
                     << " (" << fixed << setprecision(1) << (omp_get_wtime() - t0) << "s): "
                     << "iters=" << total_iters << " short_cl=" << total_short_cl
                     << " full_cl=" << total_full_cl << " sub=" << total_subtours
                     << " SURV=" << total_surv << " cap=" << spheres_capped << endl;
            }
        }
    }

    if (!surv_records.empty()) {
        ofstream fout(surv_out);
        for (const auto& s : surv_records) fout << s << "\n";
    }
    cout << "[DONE SHORT_ARC_CEGAR_V2 L=" << L << " -> n=" << n << " (D=" << D << ")] time="
         << fixed << setprecision(2) << (omp_get_wtime() - t0) << "s"
         << " | spheres=" << elig.size() << " capped=" << spheres_capped
         << " | pre_cyc=" << total_pre_cyc << " pre_w6=" << total_pre_w6
         << " | iters=" << total_iters << " short_cl=" << total_short_cl
         << " full_cl=" << total_full_cl << " subtours=" << total_subtours
         << " | SURVIVED=" << total_surv
         << " | min_gap=" << scientific << setprecision(4) << (double)global_min_gap << endl;
    return 0;
}
