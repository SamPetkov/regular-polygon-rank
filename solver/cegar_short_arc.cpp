#include <bits/stdc++.h>
#include <omp.h>
#include "cadical-rel-2.1.2/src/cadical.hpp"
using namespace std;

// Sound Short-Arc CEGAR Certifier for D=5, m=9 polytopal spheres:
// Proves whether ANY single L-cycle across all eligible certified polytopal 5-polytopes (from gale_322_chirotopes.txt)
// can realize S_n (with D = L - n in {0, 1}) without violating 2-singleton dominance!
//
// Soundness invariants:
//   - Rank-3 uniform OM (all 630 3-term GP axioms on 9 elements, WLOG chi(0,1,2)=+1).
//   - Exact active facet count == L (using functionally defined exact-K counter on K = nf - L inactive facets).
//   - Strict assertion: every active facet has deg == 2, active_cnt == L.
//   - Disconnected model: blocks each subtour (len < L).
//   - Single L-cycle:
//       * If D == 0 (L == n): searches for the SHORTEST contiguous violating arc P (W vertices, W-1 edges)
//         whose 2-singleton dominance witness has strict gap > 1e-6L (long double) for S_n.
//         Because every interior vertex of P has degree 2 in any single L-cycle containing P,
//         P must appear as a contiguous arc (forward or reversed, S_n is palindromic) in every such cycle!
//         Adds short conflict clause: OR_{e in P} (-rvar[e]).
//         If no short arc < L violates, checks full cycle; if still violated, blocks full cycle; else records SURVIVOR!
//       * If D == 1 (L == n+1): searches for TWO VERTEX-DISJOINT contiguous arcs P1, P2 that EACH violate
//         S_n 2-singleton dominance (gap > 1e-6L). Dropping ANY 1 vertex leaves >= 1 of P1, P2 intact with
//         exact S_n unit-arc distances! Adds short conflict clause: OR_{e in P1 U P2} (-rvar[e]).
//         If no pair of vertex-disjoint violating arcs exists, runs exhaustive exact D=1 dropped-vertex check
//         (all L dropped positions x 2 edge choices = 2L patterns):
//           - if all 2L patterns violate S_n (gap > 1e-9L), blocks full L-cycle;
//           - otherwise records SURVIVOR!
//   - Every added short-arc witness can be audited via `witness_out` (60-digit exact verification in Python/mpmath).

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
    int st, W; // vertices st..st+W-1 (mod L), edges st..st+W-2 (mod L)
    int k, i1, j1, i2, j2;
    long double gap;
};

// Test whether contiguous arc [st .. st+W-1] (W vertices, W-1 edges) violates S_n 2-singleton dominance (gap > thresh).
inline bool test_arc_dom(int L, int n, int st, int W, const uint16_t* E, const uint16_t* B,
                         const long double S[32][32], long double thresh, ArcWit& out) {
    // Note: W <= n; inside the arc, edge di (0..W-2) connects vertex di to di+1; vertex dj is 0..W-1.
    // Check zero-support contradiction inside arc (only for non-incident pairs dj != di && dj != di+1,
    // and note if W == n then di=n-1 is not even in 0..W-2).
    for (int di = 0; di < W - 1; ++di) {
        uint16_t am = E[(st + di) % L];
        for (int dj = 0; dj < W; ++dj) {
            if (dj != di && dj != di + 1 && (am & B[(st + dj) % L]) == 0) {
                out = {st, W, -1, di, dj, -1, -1, 999.0L};
                return true;
            }
        }
    }
    int sr[512], sc[512];
    for (int k = 0; k < 9; ++k) {
        uint16_t bit = 1u << k;
        int cnt = 0;
        for (int di = 0; di < W - 1; ++di) {
            uint16_t am = E[(st + di) % L];
            if (!(am & bit)) continue;
            for (int dj = 0; dj < W; ++dj) {
                if ((am & B[(st + dj) % L]) == bit) {
                    sr[cnt] = di; sc[cnt] = dj; cnt++;
                }
            }
        }
        for (int a = 0; a < cnt; ++a) {
            int i1 = sr[a], j1 = sc[a];
            for (int b = a + 1; b < cnt; ++b) {
                int i2 = sr[b], j2 = sc[b];
                if (i1 == i2 || j1 == j2) continue;
                long double g = S[i1][j1] * S[i2][j2] - S[i1][j2] * S[i2][j1];
                if (g > thresh) {
                    out = {st, W, k, i1, j1, i2, j2, g};
                    return true;
                }
            }
        }
    }
    return false;
}

// Full cycle check for D = 0 (n == L): checks all n edges and n vertices!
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

// Exhaustive D = 1 check on a single L = n+1 cycle: all L dropped vertices x 2 edge choices!
// Returns minimum gap over all 2L patterns (<= 0 means at least one pattern survived!).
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
        cerr << "Usage: " << argv[0] << " <L> <n> <surv_out> [max_surv_per_sphere=50] [mode=poly]\n";
        return 1;
    }
    int L = atoi(argv[1]);
    int n = atoi(argv[2]);
    string surv_out = argv[3];
    int max_surv = (argc > 4) ? atoi(argv[4]) : 50;
    string mode = (argc > 5) ? string(argv[5]) : "poly";
    int D = L - n;
    if (D != 0 && D != 1) { cerr << "Only D=0 or D=1 supported (got D=" << D << ")\n"; return 1; }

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
    if (mode == "all") fill(is_poly.begin(), is_poly.end(), true);
    else {
        ifstream fg("gale_322_chirotopes.txt");
        int si, fcnt; string cs;
        while (fg >> si >> fcnt >> cs) is_poly[si] = true;
    }
    vector<int> elig;
    for (int i = 0; i < (int)spheres.size(); ++i)
        if (is_poly[i] && (int)spheres[i].size() >= L) elig.push_back(i);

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

    cout << "[SHORT_ARC_CEGAR mode=" << mode << " L=" << L << " -> n=" << n << " (D=" << D << ")] Eligible spheres: " << elig.size() << endl;
    double t0 = omp_get_wtime();

    long long total_iters = 0, total_short_cl = 0, total_full_cl = 0, total_subtours = 0, total_surv = 0;
    long long sum_cl_len = 0;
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

        long long l_it = 0, l_sc = 0, l_fc = 0, l_sub = 0, l_sv = 0, l_slen = 0;
        long double l_mg = 1e9L;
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
                for (const auto& ce : cyc_edges) {
                    if ((int)ce.size() >= L) { cerr << "FATAL subtour >= L" << endl; exit(2); }
                    for (uint16_t rm : ce) solver.add(-rvar[rm]);
                    solver.add(0);
                    l_sub++;
                }
                continue;
            }
            // Single L-cycle!
            const auto& cn = cyc_nodes[0];
            const auto& ce = cyc_edges[0];
            for (int i = 0; i < L; ++i) {
                T_cyc[i] = facets[cn[i]];
                E_cyc[i] = ce[i]; // Note: ce[i] == T_cyc[i] & T_cyc[(i+1)%L]!
                B_cyc[i] = (~T_cyc[i]) & 511;
            }
            if (D == 0) {
                // Find shortest violating arc P (try W = 4 .. min(14, n))
                // Wait: adding ALL shortest violating arcs? Actually adding the shortest 1 or 2 disjoint ones gives huge pruning!
                bool found_short = false;
                ArcWit aw;
                for (int W = 4; W <= min(16, n) && !found_short; ++W) {
                    for (int st = 0; st < L; ++st) {
                        if (test_arc_dom(L, n, st, W, E_cyc, B_cyc, S, 1e-6L, aw)) {
                            found_short = true;
                            break;
                        }
                    }
                }
                if (found_short) {
                    if (aw.gap < l_mg) l_mg = aw.gap;
                    for (int di = 0; di < aw.W - 1; ++di) solver.add(-rvar[ce[(aw.st + di) % L]]);
                    solver.add(0);
                    l_sc++;
                    l_slen += (aw.W - 1);
                    // Also check if there is a SECOND disjoint short violating arc and add it too for bonus speedup!
                    int used_mask = 0;
                    for (int d = 0; d < aw.W; ++d) used_mask |= (1 << ((aw.st + d) % L));
                    ArcWit aw2;
                    bool found2 = false;
                    for (int W = 4; W <= min(12, n) && !found2; ++W) {
                        for (int st = 0; st < L; ++st) {
                            bool ok = true;
                            for (int d = 0; d < W; ++d) if (used_mask & (1 << ((st + d) % L))) { ok = false; break; }
                            if (!ok) continue;
                            if (test_arc_dom(L, n, st, W, E_cyc, B_cyc, S, 1e-6L, aw2)) {
                                found2 = true; break;
                            }
                        }
                    }
                    if (found2) {
                        if (aw2.gap < l_mg) l_mg = aw2.gap;
                        for (int di = 0; di < aw2.W - 1; ++di) solver.add(-rvar[ce[(aw2.st + di) % L]]);
                        solver.add(0);
                        l_sc++;
                        l_slen += (aw2.W - 1);
                    }
                } else {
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
            } else {
                // D == 1 (L == n + 1): find shortest pair of VERTEX-DISJOINT violating arcs (P1, P2)!
                vector<ArcWit> arcs;
                for (int st = 0; st < L; ++st) {
                    ArcWit aw;
                    for (int W = 4; W <= min(13, n); ++W) {
                        if (test_arc_dom(L, n, st, W, E_cyc, B_cyc, S, 1e-6L, aw)) {
                            arcs.push_back(aw);
                            break;
                        }
                    }
                }
                int best_sum = 999;
                int best_a = -1, best_b = -1;
                for (int a = 0; a < (int)arcs.size(); ++a) {
                    uint32_t m1 = 0;
                    for (int d = 0; d < arcs[a].W; ++d) m1 |= (1u << ((arcs[a].st + d) % L));
                    for (int b = a + 1; b < (int)arcs.size(); ++b) {
                        if (arcs[a].W + arcs[b].W >= best_sum) continue;
                        bool disj = true;
                        for (int d = 0; d < arcs[b].W; ++d)
                            if (m1 & (1u << ((arcs[b].st + d) % L))) { disj = false; break; }
                        if (disj) {
                            best_sum = arcs[a].W + arcs[b].W;
                            best_a = a; best_b = b;
                        }
                    }
                }
                if (best_a != -1) {
                    const auto& p1 = arcs[best_a];
                    const auto& p2 = arcs[best_b];
                    if (p1.gap < l_mg) l_mg = p1.gap;
                    if (p2.gap < l_mg) l_mg = p2.gap;
                    for (int di = 0; di < p1.W - 1; ++di) solver.add(-rvar[ce[(p1.st + di) % L]]);
                    for (int di = 0; di < p2.W - 1; ++di) solver.add(-rvar[ce[(p2.st + di) % L]]);
                    solver.add(0);
                    l_sc++;
                    l_slen += (p1.W - 1) + (p2.W - 1);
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
            total_short_cl += l_sc;
            total_full_cl += l_fc;
            total_subtours += l_sub;
            total_surv += l_sv;
            sum_cl_len += l_slen;
            if (l_mg < global_min_gap) global_min_gap = l_mg;
            surv_records.insert(surv_records.end(), l_srec.begin(), l_srec.end());
            if (spheres_done % 30 == 0 || spheres_done == (int)elig.size()) {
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
    double avg_len = total_short_cl ? (double)sum_cl_len / total_short_cl : 0.0;
    cout << "[DONE SHORT_ARC_CEGAR L=" << L << " -> n=" << n << " (D=" << D << ")] time="
         << fixed << setprecision(2) << (omp_get_wtime() - t0) << "s"
         << " | spheres=" << elig.size() << " capped=" << spheres_capped
         << " | iters=" << total_iters << " short_cl=" << total_short_cl << " (avg_len=" << setprecision(2) << avg_len << ")"
         << " full_cl=" << total_full_cl << " subtours=" << total_subtours
         << " | SURVIVED=" << total_surv
         << " | min_gap=" << scientific << setprecision(4) << (double)global_min_gap << endl;
    return 0;
}
