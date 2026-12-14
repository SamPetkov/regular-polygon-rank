#include <bits/stdc++.h>
using namespace std;

// Fast canonicalization using vertex invariant buckets (degree, sorted neighbor-degree multiset)
struct SphereEnum {
    int D, V;

    vector<uint16_t> canonical(const vector<uint16_t>& facets) {
        int nf = facets.size();
        // Vertex invariant: (degree, sorted multiset of edge-degrees with neighbors)
        array<int, 9> deg{};
        int pair_cnt[9][9] = {};
        for (uint16_t f : facets) {
            int bits[6], bc = 0;
            for (int i = 0; i < V; ++i) if (f & (1u << i)) bits[bc++] = i;
            for (int a = 0; a < bc; ++a) {
                deg[bits[a]]++;
                for (int b = a + 1; b < bc; ++b) {
                    pair_cnt[bits[a]][bits[b]]++;
                    pair_cnt[bits[b]][bits[a]]++;
                }
            }
        }
        array<vector<int>, 9> inv;
        for (int i = 0; i < V; ++i) {
            inv[i].reserve(V + 1);
            inv[i].push_back(deg[i]);
            vector<int> nb;
            for (int j = 0; j < V; ++j) if (j != i) nb.push_back(pair_cnt[i][j]);
            sort(nb.begin(), nb.end());
            for (int x : nb) inv[i].push_back(x);
        }
        // Group vertices by invariant
        vector<int> order(V);
        iota(order.begin(), order.end(), 0);
        sort(order.begin(), order.end(), [&](int a, int b) { return inv[a] < inv[b]; });
        vector<pair<int, int>> buckets;
        for (int i = 0; i < V; ) {
            int j = i + 1;
            while (j < V && inv[order[j]] == inv[order[i]]) j++;
            buckets.push_back({i, j});
            i = j;
        }
        // Enumerate permutations within each bucket
        vector<uint16_t> best;
        vector<uint16_t> cur(nf);
        int perm[9]; // maps old vertex -> new label
        function<void(int)> dfs = [&](int bi) {
            if (bi == (int)buckets.size()) {
                for (int i = 0; i < nf; ++i) {
                    uint16_t f = facets[i], nf_mask = 0;
                    for (int v = 0; v < V; ++v) if (f & (1u << v)) nf_mask |= (1u << perm[v]);
                    cur[i] = nf_mask;
                }
                sort(cur.begin(), cur.end());
                if (best.empty() || cur < best) best = cur;
                return;
            }
            int l = buckets[bi].first, r = buckets[bi].second;
            vector<int> labels(r - l);
            iota(labels.begin(), labels.end(), l);
            do {
                for (int k = 0; k < r - l; ++k) perm[order[l + k]] = labels[k];
                dfs(bi + 1);
            } while (next_permutation(labels.begin(), labels.end()));
        };
        dfs(0);
        return best;
    }

    vector<vector<uint16_t>> neighbors(const vector<uint16_t>& facets) {
        int M = 1 << V;
        vector<uint8_t> has_face(M, 0), is_facet(M, 0);
        for (uint16_t f : facets) {
            is_facet[f] = 1;
            for (int sub = f; sub > 0; sub = (sub - 1) & f) has_face[sub] = 1;
        }
        vector<vector<uint16_t>> res;
        for (int s = 1; s < M; ++s) {
            if (!has_face[s]) continue;
            int k = __builtin_popcount(s);
            if (k < 2 || k > D - 1) continue;
            int need = D + 1 - k;
            int sc = 0;
            uint16_t opp = 0;
            for (uint16_t f : facets) {
                if ((f & s) == s) {
                    sc++;
                    if (sc > need) break;
                    opp |= (f ^ s);
                }
            }
            if (sc != need || __builtin_popcount(opp) != need || has_face[opp]) continue;
            bool ok = true;
            for (int i = 0; i < V; ++i) {
                if (opp & (1u << i)) {
                    if (!is_facet[s | (opp ^ (1u << i))]) { ok = false; break; }
                }
            }
            if (!ok) continue;
            vector<uint16_t> nf;
            nf.reserve(facets.size() - need + k);
            for (uint16_t f : facets) if ((f & s) != s) nf.push_back(f);
            for (int i = 0; i < V; ++i) if (s & (1u << i)) nf.push_back(opp | (s ^ (1u << i)));
            sort(nf.begin(), nf.end());
            res.push_back(move(nf));
        }
        return res;
    }

    void run(int d, int v, const string& out_file) {
        D = d; V = v;
        auto t0 = chrono::steady_clock::now();
        vector<uint16_t> facets;
        int full = (1 << (D + 1)) - 1;
        for (int i = 0; i <= D; ++i) facets.push_back(full ^ (1 << i));
        for (int nv = D + 1; nv < V; ++nv) {
            uint16_t f = *min_element(facets.begin(), facets.end());
            facets.erase(find(facets.begin(), facets.end(), f));
            for (int j = 0; j < nv; ++j) if (f & (1 << j)) facets.push_back((f ^ (1 << j)) | (1 << nv));
        }
        auto root = canonical(facets);
        set<vector<uint16_t>> seen;
        queue<vector<uint16_t>> q;
        seen.insert(root);
        q.push(root);
        while (!q.empty()) {
            auto cur = q.front(); q.pop();
            for (auto& nb : neighbors(cur)) {
                auto cn = canonical(nb);
                if (seen.insert(cn).second) q.push(cn);
            }
        }
        double dt = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
        map<int, int> hist;
        for (auto& s : seen) hist[(int)s.size()]++;
        cout << "D=" << D << " V=" << V << ": total spheres=" << seen.size() << " (" << fixed << setprecision(2) << dt << "s)\n";
        for (auto& kv : hist) cout << "  facets=" << kv.first << ": " << kv.second << "\n";
        ofstream fout(out_file);
        for (auto& s : seen) {
            fout << s.size();
            for (uint16_t f : s) fout << " " << f;
            fout << "\n";
        }
    }
};

int main() {
    SphereEnum se;
    se.run(4, 8, "spheres_d4_v8.txt");
    se.run(4, 9, "spheres_d4_v9.txt");
    se.run(5, 9, "spheres_d5_v9.txt");
    return 0;
}
