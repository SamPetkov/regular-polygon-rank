#include <bits/stdc++.h>
#include <omp.h>
using namespace std;

static const double PI = 3.1415926535897932384626433832795;

vector<double> make_regular_slack(int n) {
    vector<double> S(n * n, 0.0);
    for (int i = 0; i < n; ++i) {
        for (int j = 0; j < n; ++j) {
            int t = ((i - j) % n + n) % n;
            double s1 = (t == 0 || t == n) ? 0.0 : sin(PI * t / n);
            double s2 = ((t + 1) % n == 0) ? 0.0 : sin(PI * (t + 1) / n);
            S[i * n + j] = 2.0 * s1 * s2;
        }
    }
    return S;
}

// Slack matrix of an inscribed convex n-gon with vertex angles theta[0] < ... < theta[n-1] in [0, 2pi)
vector<double> make_inscribed_slack(const vector<double>& th) {
    int n = (int)th.size();
    vector<double> vx(n), vy(n), ax(n), ay(n), c(n);
    for (int j = 0; j < n; ++j) { vx[j] = cos(th[j]); vy[j] = sin(th[j]); }
    for (int i = 0; i < n; ++i) {
        int i2 = (i + 1) % n;
        double mid = 0.5 * (th[i] + ((i2 == 0) ? (th[0] + 2.0 * PI) : th[i2]));
        double half = 0.5 * (((i2 == 0) ? (th[0] + 2.0 * PI) : th[i2]) - th[i]);
        ax[i] = cos(mid); ay[i] = sin(mid);
        c[i] = cos(half);
    }
    vector<double> S(n * n, 0.0);
    for (int i = 0; i < n; ++i)
        for (int j = 0; j < n; ++j) {
            if (j == i || j == (i + 1) % n) S[i * n + j] = 0.0;
            else S[i * n + j] = max(0.0, c[i] - (ax[i] * vx[j] + ay[i] * vy[j]));
        }
    return S;
}

double frob_norm(const vector<double>& A) {
    double s = 0.0;
    for (double x : A) s += x * x;
    return sqrt(s);
}

pair<double, double> eval_err(int m, int n, int r, const vector<double>& X, double normX,
                              const vector<double>& W, const vector<double>& H) {
    double sse = 0.0, mx = 0.0;
    for (int i = 0; i < m; ++i) {
        for (int j = 0; j < n; ++j) {
            double p = 0.0;
            for (int k = 0; k < r; ++k) p += W[i * r + k] * H[k * n + j];
            double d = fabs(X[i * n + j] - p);
            sse += d * d;
            if (d > mx) mx = d;
        }
    }
    return {sqrt(sse) / normX, mx};
}

// Fast Accelerated HALS (Gillis & Glineur 2012): W is m x r, H is r x n
void ahals(int m, int n, int r, const vector<double>& X,
           vector<double>& W, vector<double>& H, int max_iter, int inner = 3) {
    vector<double> A(m * r), B(r * r), C(r * n), D(r * r);
    const double eps = 1e-18;
    for (int it = 0; it < max_iter; ++it) {
        // A = X H^T (m x r), B = H H^T (r x r)
        fill(A.begin(), A.end(), 0.0);
        for (int i = 0; i < m; ++i) {
            for (int k = 0; k < r; ++k) {
                double s = 0.0;
                const double* xi = &X[i * n];
                const double* hk = &H[k * n];
                for (int j = 0; j < n; ++j) s += xi[j] * hk[j];
                A[i * r + k] = s;
            }
        }
        for (int k1 = 0; k1 < r; ++k1) {
            for (int k2 = k1; k2 < r; ++k2) {
                double s = 0.0;
                const double* h1 = &H[k1 * n];
                const double* h2 = &H[k2 * n];
                for (int j = 0; j < n; ++j) s += h1[j] * h2[j];
                B[k1 * r + k2] = B[k2 * r + k1] = s;
            }
        }
        for (int in = 0; in < inner; ++in) {
            for (int k = 0; k < r; ++k) {
                double bk = B[k * r + k];
                if (bk <= eps) continue;
                double inv_bk = 1.0 / bk;
                for (int i = 0; i < m; ++i) {
                    double wb = 0.0;
                    const double* wi = &W[i * r];
                    const double* bcol = &B[k * r]; // symmetric
                    for (int l = 0; l < r; ++l) wb += wi[l] * bcol[l];
                    double nw = wi[k] + (A[i * r + k] - wb) * inv_bk;
                    W[i * r + k] = (nw > 0.0) ? nw : 0.0;
                }
            }
        }

        // C = W^T X (r x n), D = W^T W (r x r)
        fill(C.begin(), C.end(), 0.0);
        for (int k = 0; k < r; ++k) {
            double* ck = &C[k * n];
            for (int i = 0; i < m; ++i) {
                double wik = W[i * r + k];
                if (wik == 0.0) continue;
                const double* xi = &X[i * n];
                for (int j = 0; j < n; ++j) ck[j] += wik * xi[j];
            }
        }
        for (int k1 = 0; k1 < r; ++k1) {
            for (int k2 = k1; k2 < r; ++k2) {
                double s = 0.0;
                for (int i = 0; i < m; ++i) s += W[i * r + k1] * W[i * r + k2];
                D[k1 * r + k2] = D[k2 * r + k1] = s;
            }
        }
        for (int in = 0; in < inner; ++in) {
            for (int k = 0; k < r; ++k) {
                double dk = D[k * r + k];
                if (dk <= eps) continue;
                double inv_dk = 1.0 / dk;
                double* hk = &H[k * n];
                const double* ck = &C[k * n];
                const double* drow = &D[k * r];
                for (int j = 0; j < n; ++j) {
                    double dh = 0.0;
                    for (int l = 0; l < r; ++l) dh += drow[l] * H[l * n + j];
                    double nh = hk[j] + (ck[j] - dh) * inv_dk;
                    hk[j] = (nh > 0.0) ? nh : 0.0;
                }
            }
        }

        // Rebalance every 32 iterations
        if ((it & 31) == 31) {
            for (int k = 0; k < r; ++k) {
                double nw = 0.0, nh = 0.0;
                for (int i = 0; i < m; ++i) nw += W[i * r + k] * W[i * r + k];
                for (int j = 0; j < n; ++j) nh += H[k * n + j] * H[k * n + j];
                if (nw > 1e-24 && nh > 1e-24) {
                    double sc = pow(nh / nw, 0.25);
                    for (int i = 0; i < m; ++i) W[i * r + k] *= sc;
                    for (int j = 0; j < n; ++j) H[k * n + j] /= sc;
                }
            }
        }
    }
}

// Rank-by-Rank (RBR) heuristic (Vandaele-Gillis-Glineur-Tuyttens 2016)
void rbr_init(int m, int n, int r, const vector<double>& X, double normX,
              vector<double>& W, vector<double>& H, int K, int N_inner, mt19937_64& rng) {
    uniform_real_distribution<double> uni(0.0, 1.0);
    // Start with rank 1
    vector<double> Wcur(m * 1, 1.0), Hcur(1 * n, 1.0);
    for (int i = 0; i < m; ++i) Wcur[i] = 0.5 + uni(rng);
    for (int j = 0; j < n; ++j) Hcur[j] = 0.5 + uni(rng);
    ahals(m, n, 1, X, Wcur, Hcur, N_inner, 3);

    for (int k = 2; k <= r; ++k) {
        double best_e = 1e30;
        vector<double> bestW, bestH;
        // Also compute positive residual for 20% of candidates
        vector<double> Rpos(m * n, 0.0);
        for (int i = 0; i < m; ++i)
            for (int j = 0; j < n; ++j) {
                double p = 0.0;
                for (int l = 0; l < k - 1; ++l) p += Wcur[i * (k - 1) + l] * Hcur[l * n + j];
                Rpos[i * n + j] = max(0.0, X[i * n + j] - p);
            }
        for (int c = 0; c < K; ++c) {
            vector<double> Wc(m * k), Hc(k * n);
            for (int i = 0; i < m; ++i)
                for (int l = 0; l < k - 1; ++l) Wc[i * k + l] = Wcur[i * (k - 1) + l];
            for (int l = 0; l < k - 1; ++l)
                for (int j = 0; j < n; ++j) Hc[l * n + j] = Hcur[l * n + j];

            if (c % 5 == 0) {
                // Seed from random column/row of positive residual
                int j0 = rng() % n, i0 = rng() % m;
                for (int i = 0; i < m; ++i) Wc[i * k + (k - 1)] = Rpos[i * n + j0] + 0.05 * uni(rng);
                for (int j = 0; j < n; ++j) Hc[(k - 1) * n + j] = Rpos[i0 * n + j] + 0.05 * uni(rng);
            } else if (c % 5 == 1) {
                // Sparse rank-1
                for (int i = 0; i < m; ++i) Wc[i * k + (k - 1)] = (uni(rng) < 0.5) ? 0.0 : uni(rng);
                for (int j = 0; j < n; ++j) Hc[(k - 1) * n + j] = (uni(rng) < 0.5) ? 0.0 : uni(rng);
            } else {
                for (int i = 0; i < m; ++i) Wc[i * k + (k - 1)] = uni(rng);
                for (int j = 0; j < n; ++j) Hc[(k - 1) * n + j] = uni(rng);
            }
            ahals(m, n, k, X, Wc, Hc, N_inner, 3);
            double e = eval_err(m, n, k, X, normX, Wc, Hc).first;
            if (e < best_e) { best_e = e; bestW.swap(Wc); bestH.swap(Hc); }
        }
        Wcur.swap(bestW);
        Hcur.swap(bestH);
    }
    W.swap(Wcur);
    H.swap(Hcur);
}

// Simulated Annealing over rank-1 factor reinitializations (VGG 2016 Algorithm SA / Hybrid)
pair<double, double> sa_refine(int m, int n, int r, const vector<double>& X, double normX,
                               vector<double>& W, vector<double>& H,
                               int sa_steps, int N_inner, int N_final, mt19937_64& rng) {
    uniform_real_distribution<double> uni(0.0, 1.0);
    auto [cur_e, cur_mx] = eval_err(m, n, r, X, normX, W, H);
    double best_e = cur_e, best_mx = cur_mx;
    vector<double> bestW = W, bestH = H;

    double T0 = max(cur_e * 0.5, 1e-3);
    double T1 = 1e-6;
    for (int step = 0; step < sa_steps; ++step) {
        if (best_e < 1e-13) break;
        double frac = (double)step / max(1, sa_steps - 1);
        double T = T0 * pow(T1 / T0, frac);

        vector<double> Wc = W, Hc = H;
        // Reinitialize J = 1 or 2 (occasionally 3) random rank-1 factors!
        int J = (step % 5 == 0) ? 2 : ((step % 17 == 0) ? 3 : 1);
        vector<int> idx(r);
        iota(idx.begin(), idx.end(), 0);
        shuffle(idx.begin(), idx.end(), rng);
        for (int t = 0; t < J; ++t) {
            int k = idx[t];
            if ((rng() & 3) == 0) {
                // Sparse reinit
                for (int i = 0; i < m; ++i) Wc[i * r + k] = (uni(rng) < 0.5) ? 0.0 : uni(rng);
                for (int j = 0; j < n; ++j) Hc[k * n + j] = (uni(rng) < 0.5) ? 0.0 : uni(rng);
            } else {
                for (int i = 0; i < m; ++i) Wc[i * r + k] = uni(rng);
                for (int j = 0; j < n; ++j) Hc[k * n + j] = uni(rng);
            }
        }
        ahals(m, n, r, X, Wc, Hc, N_inner, 3);
        auto [ne, nmx] = eval_err(m, n, r, X, normX, Wc, Hc);
        if (ne < cur_e || uni(rng) < exp(-(ne - cur_e) / max(T, 1e-12))) {
            W.swap(Wc); H.swap(Hc);
            cur_e = ne; cur_mx = nmx;
            if (ne < best_e) {
                best_e = ne; best_mx = nmx; bestW = W; bestH = H;
                // If promising, polish immediately!
                if (best_e < 1e-4) {
                    vector<double> Wp = bestW, Hp = bestH;
                    ahals(m, n, r, X, Wp, Hp, 4000, 3);
                    auto [pe, pmx] = eval_err(m, n, r, X, normX, Wp, Hp);
                    if (pe < best_e) { best_e = pe; best_mx = pmx; bestW = Wp; bestH = Hp; }
                }
            }
        }
    }
    // Final deep A-HALS polish
    ahals(m, n, r, X, bestW, bestH, N_final, 3);
    auto [fe, fmx] = eval_err(m, n, r, X, normX, bestW, bestH);
    W.swap(bestW); H.swap(bestH);
    return {fe, fmx};
}

void run_benchmark(int n, int r, int n_runs, int K_rbr, int sa_steps, int N_inner, int N_final,
                   int seed_base, const string& tag, const string& out_prefix) {
    auto S = make_regular_slack(n);
    double normS = frob_norm(S);
    double best_e = 1e30, best_mx = 1e30;
    vector<double> bestW, bestH;
    int hits_1e12 = 0, hits_1e6 = 0;
    vector<double> errs(n_runs);
    double t0 = omp_get_wtime();

    #pragma omp parallel for schedule(dynamic, 1)
    for (int run = 0; run < n_runs; ++run) {
        mt19937_64 rng(seed_base + run * 1000003ULL);
        vector<double> W, H;
        rbr_init(n, n, r, S, normS, W, H, K_rbr, N_inner, rng);
        // Check right after RBR + short polish
        ahals(n, n, r, S, W, H, 1500, 3);
        auto [re, rmx] = eval_err(n, n, r, S, normS, W, H);
        if (re > 1e-12 && sa_steps > 0) {
            auto [se, smx] = sa_refine(n, n, r, S, normS, W, H, sa_steps, N_inner, N_final, rng);
            re = se; rmx = smx;
        } else if (re <= 1e-12) {
            ahals(n, n, r, S, W, H, 3000, 3);
            tie(re, rmx) = eval_err(n, n, r, S, normS, W, H);
        }
        errs[run] = re;
        #pragma omp critical
        {
            if (re < 1e-12) hits_1e12++;
            if (re < 1e-6) hits_1e6++;
            if (re < best_e) { best_e = re; best_mx = rmx; bestW = W; bestH = H; }
        }
    }
    double dt = omp_get_wtime() - t0;
    sort(errs.begin(), errs.end());
    cout << "[" << tag << "] n=" << n << " r=" << r << " runs=" << n_runs
         << " time=" << fixed << setprecision(1) << dt << "s"
         << " | best_rel=" << scientific << setprecision(6) << best_e
         << " best_max=" << best_mx
         << " | top5:";
    for (int i = 0; i < min(5, n_runs); ++i) cout << " " << setprecision(3) << errs[i];
    cout << " | <1e-6:" << hits_1e6 << " <1e-12:" << hits_1e12 << endl;

    if (!out_prefix.empty() && !bestW.empty()) {
        ofstream fw(out_prefix + "_W.txt"), fh(out_prefix + "_H.txt");
        fw << scientific << setprecision(17); fh << scientific << setprecision(17);
        for (int i = 0; i < n; ++i)
            for (int k = 0; k < r; ++k) fw << bestW[i*r+k] << (k+1==r ? "\n" : " ");
        for (int k = 0; k < r; ++k)
            for (int j = 0; j < n; ++j) fh << bestH[k*n+j] << (j+1==n ? "\n" : " ");
    }
}

// Homotopy from S_24 (doubled vertex = degenerate 25-gon) -> regular S_25!
void run_homotopy_24_to_25(const vector<double>& W24, const vector<double>& H24) {
    int n = 25, r = 9;
    // Construct angles for degenerate 25-gon at t=0: vertices 0..23 at 2*pi*j/24, vertex 24 at 2*pi*(23.5)/24 -> wait: at t=0,
    // actually duplicate vertex 23 at 2*pi*23/24, and linearly move to 2*pi*j/25 for j=0..24!
    vector<double> th0(n), th1(n);
    for (int j = 0; j < 24; ++j) th0[j] = 2.0 * PI * j / 24.0;
    th0[24] = 2.0 * PI * 23.0 / 24.0;
    for (int j = 0; j < 25; ++j) th1[j] = 2.0 * PI * j / 25.0;

    // Duplicate last row of W24 and last col of H24
    vector<double> W(25 * r), H(r * 25);
    for (int i = 0; i < 24; ++i)
        for (int k = 0; k < r; ++k) W[i*r+k] = W24[i*r+k];
    for (int k = 0; k < r; ++k) W[24*r+k] = W24[23*r+k];
    for (int k = 0; k < r; ++k) {
        for (int j = 0; j < 24; ++j) H[k*25+j] = H24[k*24+j];
        H[k*25+24] = H24[k*24+23];
    }
    mt19937_64 rng(77777);
    cout << "[HOMOTOPY P24 -> P25, r=9]" << endl;
    for (int step = 0; step <= 25; ++step) {
        double t = (double)step / 25.0;
        vector<double> th(n);
        for (int j = 0; j < n; ++j) th[j] = (1.0 - t) * th0[j] + t * th1[j];
        if (step == 0) th[24] = th[23] + 1e-6;
        auto St = make_inscribed_slack(th);
        double normSt = frob_norm(St);
        ahals(n, n, r, St, W, H, 5000, 3);
        auto [e, mx] = eval_err(n, n, r, St, normSt, W, H);
        if (e > 1e-10) {
            auto [se, smx] = sa_refine(n, n, r, St, normSt, W, H, 80, 120, 4000, rng);
            e = se; mx = smx;
        }
        if (step % 5 == 0 || step <= 3 || step == 25 || e > 1e-6)
            cout << "  t=" << fixed << setprecision(2) << t << " rel=" << scientific << setprecision(4) << e << " max=" << mx << endl;
    }
}

int main(int argc, char** argv) {
    string mode = (argc > 1) ? argv[1] : "all";
    if (mode == "cal" || mode == "all") {
        run_benchmark(16, 8, 20, 15, 40, 80, 5000, 1001, "CAL_S16_r8", "rbr_s16");
        run_benchmark(17, 8, 20, 15, 60, 80, 5000, 2001, "CAL_S17_r8", "rbr_s17");
        run_benchmark(24, 9, 20, 18, 60, 90, 6000, 3001, "CAL_S24_r9", "rbr_s24");
    }
    if (mode == "attack25" || mode == "all") {
        run_benchmark(25, 9, 60, 22, 120, 100, 10000, 5001, "ATTACK_S25_r9", "rbr_s25");
        run_benchmark(26, 9, 30, 20, 80, 100, 8000, 6001, "ATTACK_S26_r9", "rbr_s26");
    }
    if (mode == "homotopy") {
        // Load rbr_s24_W.txt and rbr_s24_H.txt
        vector<double> W24(24 * 9), H24(9 * 24);
        ifstream fw("rbr_s24_W.txt"), fh("rbr_s24_H.txt");
        for (double& x : W24) fw >> x;
        for (double& x : H24) fh >> x;
        run_homotopy_24_to_25(W24, H24);
    }
    return 0;
}
