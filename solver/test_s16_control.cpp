#include <bits/stdc++.h>
using namespace std;
// Minimal standalone test of ModTester on VGG S_16 (d=4, m=8, p=97)
long long modpow(long long a, long long e, long long p) {
    long long r = 1; a %= p;
    while (e > 0) { if (e & 1) r = (r * a) % p; a = (a * a) % p; e >>= 1; }
    return r;
}
int rref_mod(vector<vector<int>>& A, int m, int ncols, int p, const vector<int>& inv, vector<int>& pivots) {
    pivots.clear(); int rank = 0;
    for (int j = 0; j < ncols && rank < m; ++j) {
        int k = rank; while (k < m && A[k][j] == 0) k++;
        if (k == m) continue;
        if (k != rank) swap(A[rank], A[k]);
        int sc = inv[A[rank][j]];
        if (sc != 1) for (int c = j; c < ncols; ++c) A[rank][c] = (A[rank][c] * sc) % p;
        for (int i = 0; i < m; ++i) {
            if (i == rank) continue;
            int f = A[i][j]; if (!f) continue;
            for (int c = j; c < ncols; ++c) {
                int v = A[i][c] - f * A[rank][c];
                if (v < 0) v = (v % p + p) % p; else if (v >= p) v %= p;
                A[i][c] = v;
            }
        }
        pivots.push_back(j); rank++;
    }
    return rank;
}
int main() {
    int n = 16, mf = 8, p = 97;
    vector<uint16_t> cyc = {27, 58, 106, 202, 142, 198, 102, 54, 23, 53, 101, 197, 141, 201, 105, 57};
    int root = -1;
    for (int g = 2; g < p; ++g) {
        int r = (int)modpow(g, (p - 1) / n, p);
        bool ok = (r != 1);
        for (int k = 1; k < n && ok; ++k) if (modpow(r, k, p) == 1) ok = false;
        if (ok) { root = r; break; }
    }
    vector<int> inv(p, 0); for (int x = 1; x < p; ++x) inv[x] = (int)modpow(x, p - 2, p);
    vector<int> free_idx; for (int j = 3; j < n; ++j) free_idx.push_back(j);
    int nf = free_idx.size();
    int pair_id[32][32]; memset(pair_id, -1, sizeof(pair_id));
    int ncols = 0;
    for (int i = 0; i < nf; ++i) for (int j = i+1; j < nf; ++j) pair_id[free_idx[i]][free_idx[j]] = ncols++;
    vector<int> t(n); for (int j = 0; j < n; ++j) t[j] = (int)modpow(root, j, p);
    int minor3[32][32][32];
    for (int a = 0; a < n; ++a) for (int b = a+1; b < n; ++b) for (int c = b+1; c < n; ++c) {
        long long num = ((t[b]-t[a]+p)%p)*1LL*((t[c]-t[a]+p)%p)%p*((t[c]-t[b]+p)%p)%p;
        long long den = (1LL*t[a]*t[b]%p)*t[c]%p;
        minor3[a][b][c] = (int)(num * inv[(int)den] % p);
    }
    vector<vector<int>> A;
    for (int v = 0; v < mf; ++v) {
        vector<int> face; for (int j = 0; j < n; ++j) if (cyc[j] & (1u << v)) face.push_back(j);
        for (int a = 3; a < (int)face.size(); ++a) for (int b = a+1; b < (int)face.size(); ++b) {
            int f[5] = {face[0], face[1], face[2], face[a], face[b]};
            vector<int> row(ncols, 0);
            for (int u = 0; u < 5; ++u) for (int w = u+1; w < 5; ++w) {
                int pid = pair_id[f[u]][f[w]]; if (pid < 0) continue;
                int tr[3], tc = 0; for (int z = 0; z < 5; ++z) if (z != u && z != w) tr[tc++] = f[z];
                int val = minor3[tr[0]][tr[1]][tr[2]];
                if ((u + w) % 2 == 0) val = (p - val) % p;
                row[pid] = val;
            }
            A.push_back(move(row));
        }
    }
    int s = 0; vector<int> deg(n, 0);
    for (int a = 0; a < n; ++a) for (int b = a+1; b < n; ++b) if ((cyc[a] & cyc[b]) == 0) { s++; deg[a]++; deg[b]++; }
    int p2 = 0; for (int v = 0; v < n; ++v) p2 += deg[v]*(deg[v]-1)/2;
    vector<int> piv; int rk = rref_mod(A, A.size(), ncols, p, inv, piv);
    int ell = ncols - rk;
    vector<uint8_t> isp(ncols, 0); for (int c : piv) isp[c] = 1;
    vector<int> fcols; for (int c = 0; c < ncols; ++c) if (!isp[c]) fcols.push_back(c);
    vector<vector<int>> basis(ncols, vector<int>(ell, 0));
    for (int k = 0; k < ell; ++k) {
        basis[fcols[k]][k] = 1;
        for (int i = 0; i < rk; ++i) basis[piv[i]][k] = A[i][fcols[k]] ? (p - A[i][fcols[k]]) : 0;
    }
    int qcols = ell*(ell+1)/2, tgt = qcols - s - p2;
    vector<vector<int>> Q;
    for (int i = 0; i < nf; ++i) for (int j = i+1; j < nf; ++j) for (int k = j+1; k < nf; ++k) for (int l = k+1; l < nf; ++l) {
        int a = free_idx[i], b = free_idx[j], c = free_idx[k], d = free_idx[l];
        int id[6] = {pair_id[a][b], pair_id[c][d], pair_id[a][c], pair_id[b][d], pair_id[a][d], pair_id[b][c]};
        vector<int> qr(qcols, 0); int col = 0; bool nz = false;
        for (int u = 0; u < ell; ++u) for (int v = u; v < ell; ++v) {
            long long val = 1LL*basis[id[0]][u]*basis[id[1]][v] - 1LL*basis[id[2]][u]*basis[id[3]][v] + 1LL*basis[id[4]][u]*basis[id[5]][v];
            if (u != v) val += 1LL*basis[id[0]][v]*basis[id[1]][u] - 1LL*basis[id[2]][v]*basis[id[3]][u] + 1LL*basis[id[4]][v]*basis[id[5]][u];
            int mv = (int)(val % p); if (mv < 0) mv += p;
            qr[col++] = mv; if (mv) nz = true;
        }
        if (nz) Q.push_back(move(qr));
    }
    vector<int> qpiv; int qrk = rref_mod(Q, Q.size(), qcols, p, inv, qpiv);
    cout << "[POS CONTROL S_16 d=4 m=8 p=97] N=" << ncols << " ell=" << ell << " s=" << s << " p2=" << p2
         << " qrk=" << qrk << " tgt=" << tgt << " excluded=" << (qrk == tgt ? "YES(BAD!)" : "NO(GOOD!)") << endl;
}
