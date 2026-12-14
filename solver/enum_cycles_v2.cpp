#include <bits/stdc++.h>
#include <omp.h>
#include "cadical-rel-2.1.2/src/cadical.hpp"
using namespace std;

// Optimized exhaustive incremental CaDiCaL enumerator for ALL single shadow cycles of EXACT length target_L
// across the certified 322 polytopal simplicial 5-polytopes on 9 vertices (or all 337 spheres if mode=="all").
// Improvements over v1:
//   - Uses exact-K sequential counter on INACTIVE facets (K = nf - target_L <= 5) instead of nf * target_L!
//   - Restricts to certified 322 polytopal spheres (optional "all" mode for cross-check).
//   - Safe sings[1024] buffer and records exact minimum dominance gap.

struct CanonKey {
    array<uint32_t, 9> cols;
    bool operator<(const CanonKey& o) const { return cols < o.cols; }
    bool operator==(const CanonKey& o) const { return cols == o.cols; }
};

CanonKey canonical_cycle(const vector<uint16_t>& cyc) {
    int n = (int)cyc.size();
    uint32_t mask = (1u << n) - 1u;
    array<uint32_t, 9> cols{}, rev{};
    for (int j = 0; j < n; ++j) {
        uint16_t f = cyc[j];
        for (int v = 0; v < 9; ++v) if (f & (1u << v)) {
            cols[v] |= (1u << j);
            rev[v] |= (1u << (n - 1 - j));
        }
    }
    CanonKey best{};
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
            if (first || cur < best.cols) { best.cols = cur; first = false; }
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

// Exact-K constraint: sum(lits) == K using a functionally-defined m x K counter (m * K vars).
void add_exact_k(CaDiCaL::Solver& solver, int& nv, const vector<int>& lits, int K) {
    int m = (int)lits.size();
    auto cl = [&](initializer_list<int> ls) { for (int x : ls) solver.add(x); solver.add(0); };
    if (K == 0) {
        for (int l : lits) cl({-l});
        return;
    }
    if (K == m) {
        for (int l : lits) cl({l});
        return;
    }
    // c[i][j] <-> sum(lits[0..i]) >= j+1, for 0 <= i < m, 0 <= j < K
    vector<vector<int>> c(m, vector<int>(K));
    for (int i = 0; i < m; ++i)
        for (int j = 0; j < K; ++j) c[i][j] = ++nv;
    // Base i = 0
    cl({-c[0][0], lits[0]});
    cl({-lits[0], c[0][0]});
    for (int j = 1; j < K; ++j) cl({-c[0][j]});
    // Step i = 1..m-1
    for (int i = 1; i < m; ++i) {
        // j = 0: c[i][0] <-> lits[i] v c[i-1][0]
        cl({-lits[i], c[i][0]});
        cl({-c[i-1][0], c[i][0]});
        cl({-c[i][0], lits[i], c[i-1][0]});
        // j = 1..K-1: c[i][j] <-> c[i-1][j] v (lits[i] & c[i-1][j-1])
        for (int j = 1; j < K; ++j) {
            cl({-c[i-1][j], c[i][j]});
            cl({-lits[i], -c[i-1][j-1], c[i][j]});
            cl({-c[i][j], c[i-1][j], lits[i]});
            cl({-c[i][j], c[i-1][j], c[i-1][j-1]});
        }
        // At most K: cannot have both lits[i] and c[i-1][K-1]
        cl({-lits[i], -c[i-1][K-1]});
    }
    // At least K: c[m-1][K-1] must be true
    cl({c[m-1][K-1]});
}

static const double PI = 3.1415926535897932384626433832795;

pair<int, double> check_dom_viols(const vector<uint16_t>& T, const vector<vector<double>>& S) {
    int n = (int)T.size();
    uint16_t A[32], B[32];
    for (int i = 0; i < n; ++i) {
        A[i] = T[i] & T[(i + 1) % n];
        B[i] = (~T[i]) & 511;
    }
    for (int i = 0; i < n; ++i)
        for (int j = 0; j < n; ++j)
            if (j != i && j != (i + 1) % n && (A[i] & B[j]) == 0) return {1000000, 999.0};
    int viols = 0;
    double best_gap = -1.0;
    pair<int,int> sings[1024];
    for (int k = 0; k < 9; ++k) {
        uint16_t bit = 1u << k;
        int sc = 0;
        for (int i = 0; i < n; ++i) {
            if (!(A[i] & bit)) continue;
            for (int j = 0; j < n; ++j)
                if ((A[i] & B[j]) == bit) sings[sc++] = {i, j};
        }
        for (int a = 0; a < sc; ++a) {
            int i1 = sings[a].first, j1 = sings[a].second;
            for (int b = a + 1; b < sc; ++b) {
                int i2 = sings[b].first, j2 = sings[b].second;
                if (i1 == i2 || j1 == j2) continue;
                double g = S[i1][j1] * S[i2][j2] - S[i1][j2] * S[i2][j1];
                if (g > 1e-11) {
                    viols++;
                    if (g > best_gap) best_gap = g;
                }
            }
        }
    }
    return {viols, best_gap};
}

int main(int argc, char** argv) {
    int target_L = atoi(argv[1]);
    string out_file = argv[2];
    string mode = (argc > 3) ? string(argv[3]) : "poly";
    int max_cycles_per_sphere = (argc > 4) ? atoi(argv[4]) : 5000000;

    ifstream fin("spheres_d5_v9.txt");
    vector<vector<uint16_t>> spheres;
    int nf;
    while (fin >> nf) {
        vector<uint16_t> s(nf);
        for (int i = 0; i < nf; ++i) fin >> s[i];
        spheres.push_back(move(s));
    }
    vector<bool> is_poly(spheres.size(), false);
    if (mode == "all") {
        fill(is_poly.begin(), is_poly.end(), true);
    } else {
        ifstream fg("gale_322_chirotopes.txt");
        int si, fcnt; string cs;
        while (fg >> si >> fcnt >> cs) is_poly[si] = true;
    }
    vector<int> elig;
    for (int i = 0; i < (int)spheres.size(); ++i)
        if (is_poly[i] && (int)spheres[i].size() >= target_L) elig.push_back(i);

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

    cout << "[ENUM_V2 mode=" << mode << " D=5 L=" << target_L << "] Eligible spheres: " << elig.size() << endl;

    double t0 = omp_get_wtime();
    set<CanonKey> global_uniq;
    long long total_raw_single = 0, total_subtours = 0;
    int spheres_done = 0, spheres_hit_cap = 0, spheres_with_cyc = 0;

    #pragma omp parallel for schedule(dynamic, 1)
    for (int ei = 0; ei < (int)elig.size(); ++ei) {
        int si = elig[ei];
        const auto& facets = spheres[si];
        int n = (int)facets.size();
        unordered_map<uint16_t, pair<int,int>> rmap;
        for (int fi = 0; fi < n; ++fi)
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
        vector<int> fav(n), neg_fav(n);
        for (int fi = 0; fi < n; ++fi) {
            fav[fi] = ++nv;
            neg_fav[fi] = -fav[fi];
            int rlits[5], rc = 0;
            for (int v = 0; v < 9; ++v) if (facets[fi] & (1u << v)) rlits[rc++] = rvar[facets[fi] ^ (1u << v)];
            for (int i = 0; i < 5; ++i) { solver.add(-rlits[i]); solver.add(fav[fi]); solver.add(0); }
            solver.add(-fav[fi]);
            for (int i = 0; i < 5; ++i) solver.add(rlits[i]);
            solver.add(0);
        }
        add_exact_k(solver, nv, neg_fav, n - target_L);

        set<CanonKey> local_uniq;
        long long loc_raw = 0, loc_sub = 0;
        bool hit_cap = false;
        int adj[32][4], deg[32];
        uint16_t adj_rm[32][4];
        bool vis[32];

        while (true) {
            int res = solver.solve();
            if (res == 20) break;
            if (res != 10) { hit_cap = true; break; }
            memset(deg, 0, sizeof(int) * n);
            for (const auto& kv : rlist) {
                if (solver.val(rvar[kv.first]) > 0) {
                    int u = kv.second.first, w = kv.second.second;
                    adj[u][deg[u]] = w; adj_rm[u][deg[u]++] = kv.first;
                    adj[w][deg[w]] = u; adj_rm[w][deg[w]++] = kv.first;
                }
            }
            int active_cnt = 0;
            for (int u = 0; u < n; ++u) {
                if (deg[u] > 0) {
                    if (deg[u] != 2) { cerr << "FATAL deg != 2 on s" << si << endl; exit(2); }
                    active_cnt++;
                }
            }
            if (active_cnt != target_L) { cerr << "FATAL active_cnt != target_L" << endl; exit(2); }

            memset(vis, 0, sizeof(bool) * n);
            vector<vector<uint16_t>> cyc_edges;
            vector<vector<int>> cyc_nodes;
            for (int st = 0; st < n; ++st) {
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
            if (cyc_edges.size() == 1) {
                loc_raw++;
                vector<uint16_t> masks(target_L);
                for (int i = 0; i < target_L; ++i) masks[i] = facets[cyc_nodes[0][i]];
                local_uniq.insert(canonical_cycle(masks));
                for (uint16_t rm : cyc_edges[0]) solver.add(-rvar[rm]);
                solver.add(0);
                if (loc_raw >= max_cycles_per_sphere) { hit_cap = true; break; }
            } else {
                for (const auto& ce : cyc_edges) {
                    if ((int)ce.size() >= target_L) { cerr << "FATAL subtour >= target_L" << endl; exit(2); }
                    for (uint16_t rm : ce) solver.add(-rvar[rm]);
                    solver.add(0);
                    loc_sub++;
                }
            }
        }
        #pragma omp critical
        {
            spheres_done++;
            if (hit_cap) spheres_hit_cap++;
            if (!local_uniq.empty()) spheres_with_cyc++;
            total_raw_single += loc_raw;
            total_subtours += loc_sub;
            global_uniq.insert(local_uniq.begin(), local_uniq.end());
            if (spheres_done % 25 == 0 || spheres_done == (int)elig.size()) {
                cout << "  progress " << spheres_done << "/" << elig.size()
                     << " (" << fixed << setprecision(1) << (omp_get_wtime() - t0) << "s): "
                     << "uniq=" << global_uniq.size() << " raw=" << total_raw_single
                     << " subtours=" << total_subtours << " capped=" << spheres_hit_cap << endl;
            }
        }
    }

    vector<vector<double>> S(target_L, vector<double>(target_L, 0.0));
    for (int i = 0; i < target_L; ++i)
        for (int j = 0; j < target_L; ++j) {
            int t = ((i - j) % target_L + target_L) % target_L;
            double s1 = (t == 0 || t == target_L) ? 0.0 : sin(PI * t / target_L);
            double s2 = ((t + 1) % target_L == 0) ? 0.0 : sin(PI * (t + 1) / target_L);
            S[i][j] = 2.0 * s1 * s2;
        }
    vector<CanonKey> uvec(global_uniq.begin(), global_uniq.end());
    int dom_killed = 0, dom_surv = 0, min_v = 1e9;
    double min_gap = 1e9;
    vector<CanonKey> surv_vec;
    #pragma omp parallel
    {
        vector<CanonKey> lsurv;
        int lk = 0, ls = 0, lmv = 1e9;
        double lmg = 1e9;
        #pragma omp for schedule(static)
        for (int i = 0; i < (int)uvec.size(); ++i) {
            auto cyc = cycle_from_cols(uvec[i].cols, target_L);
            auto res = check_dom_viols(cyc, S);
            if (res.first > 0) {
                lk++;
                if (res.first < lmv) lmv = res.first;
                if (res.second < lmg) lmg = res.second;
            } else {
                ls++;
                lsurv.push_back(uvec[i]);
            }
        }
        #pragma omp critical
        {
            dom_killed += lk; dom_surv += ls;
            if (lmv < min_v) min_v = lmv;
            if (lmg < min_gap) min_gap = lmg;
            surv_vec.insert(surv_vec.end(), lsurv.begin(), lsurv.end());
        }
    }

    ofstream fout(out_file);
    for (const auto& ck : uvec) {
        for (int k = 0; k < 9; ++k) fout << ck.cols[k] << (k == 8 ? "\n" : " ");
    }
    if (!surv_vec.empty()) {
        ofstream fs(out_file + ".surv");
        for (const auto& ck : surv_vec) {
            for (int k = 0; k < 9; ++k) fs << ck.cols[k] << (k == 8 ? "\n" : " ");
        }
    }

    cout << "[DONE_V2 mode=" << mode << " D=5 L=" << target_L << "] time=" << fixed << setprecision(2) << (omp_get_wtime() - t0) << "s"
         << " | spheres_with_cyc=" << spheres_with_cyc << "/" << elig.size()
         << " capped=" << spheres_hit_cap
         << " | uniq_cycles=" << uvec.size() << " (raw=" << total_raw_single << ", subtours=" << total_subtours << ")"
         << " | 2sing_dom_L: KILLED=" << dom_killed << " SURVIVED=" << dom_surv
         << " min_viols=" << (dom_killed ? min_v : 0)
         << " min_best_gap=" << scientific << setprecision(4) << (dom_killed ? min_gap : 0.0) << endl;
    return 0;
}
