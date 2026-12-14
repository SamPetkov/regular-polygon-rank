#include <bits/stdc++.h>
#include <omp.h>
#include "cadical-rel-2.1.2/src/cadical.hpp"
using namespace std;

int main() {
    ifstream fin("spheres_d5_v9.txt");
    vector<vector<uint16_t>> spheres;
    int nf;
    while (fin >> nf) {
        vector<uint16_t> s(nf);
        for (int i = 0; i < nf; ++i) fin >> s[i];
        spheres.push_back(move(s));
    }
    int tid[9][9][9]; memset(tid, 0, sizeof(tid));
    int nv = 0;
    vector<array<int,3>> triples;
    for (int a = 0; a < 9; ++a)
        for (int b = a+1; b < 9; ++b)
            for (int c = b+1; c < 9; ++c) {
                tid[a][b][c] = ++nv;
                triples.push_back({a, b, c});
            }
    auto chi_lit = [&](int a, int b, int c) {
        int arr[3] = {a, b, c}, inv = 0;
        if (arr[0] > arr[1]) { swap(arr[0], arr[1]); inv ^= 1; }
        if (arr[1] > arr[2]) { swap(arr[1], arr[2]); inv ^= 1; }
        if (arr[0] > arr[1]) { swap(arr[0], arr[1]); inv ^= 1; }
        int v = tid[arr[0]][arr[1]][arr[2]];
        return inv ? -v : v;
    };
    vector<vector<int>> base_cl;
    auto add_cl = [&](initializer_list<int> l) { base_cl.emplace_back(l); };
    auto make_eq = [&](int l1, int l2) {
        int z = ++nv;
        add_cl({-z, -l1, l2}); add_cl({-z, l1, -l2});
        add_cl({z, l1, l2}); add_cl({z, -l1, -l2});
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
                add_cl({-s1, -s2, -s3}); add_cl({s1, s2, s3});
            }
        }
    add_cl({chi_lit(0, 1, 2)});

    int rvar[512]; memset(rvar, 0, sizeof(rvar));
    vector<uint16_t> all4;
    for (int a = 0; a < 9; ++a) for (int b = a+1; b < 9; ++b) for (int c = b+1; c < 9; ++c) for (int d = c+1; d < 9; ++d) {
        uint16_t mask = (1u<<a)|(1u<<b)|(1u<<c)|(1u<<d);
        all4.push_back(mask);
        int l0 = chi_lit(b,c,d), l1 = -chi_lit(a,c,d), l2 = chi_lit(a,b,d), l3 = -chi_lit(a,b,c);
        int allp = ++nv, allm = ++nv, rv = ++nv;
        for (int l : {l0, l1, l2, l3}) add_cl({-allp, l});
        add_cl({allp, -l0, -l1, -l2, -l3});
        for (int l : {l0, l1, l2, l3}) add_cl({-allm, -l});
        add_cl({allm, l0, l1, l2, l3});
        add_cl({-allp, rv}); add_cl({-allm, rv}); add_cl({-rv, allp, allm});
        rvar[mask] = rv;
    }

    int ns = (int)spheres.size();
    vector<int> is_om(ns, 0);
    vector<string> chi_str(ns);
    #pragma omp parallel for schedule(dynamic, 4)
    for (int si = 0; si < ns; ++si) {
        unordered_set<uint16_t> fset(spheres[si].begin(), spheres[si].end());
        CaDiCaL::Solver solver;
        for (const auto& cl : base_cl) {
            for (int l : cl) solver.add(l);
            solver.add(0);
        }
        // Gale duality: F (5-subset) is a facet of P iff complement F^c (4-subset) positively spans R^3 in the Gale diagram!
        for (uint16_t c4 : all4) {
            uint16_t f5m = (~c4) & 511;
            if (fset.count(f5m)) { solver.add(rvar[c4]); solver.add(0); }
            else { solver.add(-rvar[c4]); solver.add(0); }
        }
        int res = solver.solve();
        if (res == 10) {
            is_om[si] = 1;
            string s;
            for (int t = 1; t <= 84; ++t) s.push_back(solver.val(t) > 0 ? '+' : '-');
            chi_str[si] = s;
        }
    }
    ofstream fout("gale_322_chirotopes.txt");
    int om_cnt = 0;
    map<int,int> om_by_nf, non_by_nf;
    for (int si = 0; si < ns; ++si) {
        int fcnt = (int)spheres[si].size();
        if (is_om[si]) {
            om_cnt++;
            om_by_nf[fcnt]++;
            fout << si << " " << fcnt << " " << chi_str[si] << "\n";
        } else {
            non_by_nf[fcnt]++;
        }
    }
    cout << "OM_COUNT=" << om_cnt << " / " << ns << "\n";
    cout << "OM by nf:"; for (auto& kv : om_by_nf) cout << " " << kv.first << ":" << kv.second; cout << "\n";
    cout << "NON-OM by nf:"; for (auto& kv : non_by_nf) cout << " " << kv.first << ":" << kv.second; cout << "\n";
    return 0;
}
