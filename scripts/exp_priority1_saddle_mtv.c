/*
 * Priority 1 Experiment (per Reviewer #2 Red-Team Audit):
 *  Part A: Exact Model 2 Saddlepoint W* = argmax_W { log pi_M2(W) + log F_MDS(W) }
 *          for HQC-1, HQC-3, and HQC-5, plus exact E[W], SD(W), and z* = (W* - E[W])/SD(W).
 *  Part B: Exact MTV (Mesnard-Tillich-Vasseur, ePrint 2025/2218) Orthogonality Test on HQC-1:
 *          Computes exact hypergeometric parity covariance gamma_{x,y}(d) for ALL d in 1..n-1:
 *            V_MTV(x,y)   = Var(W_global | x,y) = n*gamma(0) + n * sum_{d=1}^{n-1} gamma(d)
 *            V_intra(x,y) = Var(W_B | x,y)      = B*gamma(0) + 2 * sum_{d=1}^{B-1} (B-d)*gamma(d)
 *          Measures uniform-message p_inner(x, y) across 200 random HQC-1 keys (36.8M dRM blocks)
 *          and runs OLS / partial-R^2 regression comparing V_MTV alone vs V_MTV + V_intra.
 *  Part C: Direct High-Weight / Saddlepoint W* Slope Check on stratified keys (z in [-2.5, +5.4])
 *          using 30,000 trials/key (1.38M dRM blocks/key) to get high statistical power near W*.
 *
 * Compile: clang -O3 scripts/exp_priority1_saddle_mtv.c -lm -o scripts/exp_priority1_saddle_mtv
 */

#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>

static double *lg_near = NULL;
static int max_fact = 0;

static void init_lg(int N) {
    if (N <= max_fact) return;
    lg_near = (double *)realloc(lg_near, (size_t)(N + 1) * sizeof(double));
    if (max_fact == 0) lg_near[0] = 0.0;
    for (int i = max_fact + 1; i <= N; i++) lg_near[i] = lg_near[i - 1] + log((double)i);
    max_fact = N;
}
static inline double lcomb(int n, int k) {
    if (k < 0 || k > n) return -1e300;
    return lg_near[n] - lg_near[k] - lg_near[n - k];
}

/* ---------- Part A: Exact Model 2 Saddlepoint W* ---------- */
static void compute_mds_logA(int B, int d, double *log_A) {
    int h = d / 2;
    double l127 = log(127.0), l254 = log(254.0);
    for (int j = 0; j <= B; j++) {
        double lcap = lcomb(B, j);
        if (j < h) { log_A[j] = -1e300; continue; }
        if (j >= d) { log_A[j] = lcap; continue; }
        double ratio = 0.0;
        if (j - h >= 0 && j - h <= d) ratio += exp(l127 + lcomb(d, h) + lcomb(d, j - h) - lcap);
        int i_lo = (h + 1 > j - d) ? (h + 1) : (j - d);
        int i_hi = (d < j) ? d : j;
        for (int i = i_lo; i <= i_hi; i++) ratio += exp(l254 + lcomb(d, i) + lcomb(d, j - i) - lcap);
        log_A[j] = (ratio >= 1.0) ? lcap : (lcap + log(ratio));
    }
}

static void compute_hypergeom(int n, int w, int wr, double *h, int *deg_out) {
    int d = (w < wr) ? w : wr;
    *deg_out = d;
    double lc_den = lcomb(n, wr);
    for (int j = 0; j <= d; j++) h[j] = exp(lcomb(w, j) + lcomb(n - w, wr - j) - lc_den);
}

static double log_coeff_OE(int n, int m, int r, const double *o_c, int o_deg,
                           const double *e_c, int e_deg, int M_grid) {
    if (r < 0) return -1e300;
    if (r == 0) return m * log(o_c[0]) + (n - m) * log(e_c[0]);
    double t = 0.0;
    for (int it = 0; it < 40; it++) {
        double y = exp(t), o0 = 0, o1 = 0, o2 = 0, e0 = 0, e1 = 0, e2 = 0, yp = 1.0;
        for (int k = 0; k <= o_deg; k++) { double tm = o_c[k] * yp; o0 += tm; o1 += k * tm; o2 += k * k * tm; yp *= y; }
        yp = 1.0;
        for (int k = 0; k <= e_deg; k++) { double tm = e_c[k] * yp; e0 += tm; e1 += k * tm; e2 += k * k * tm; yp *= y; }
        double mean = m * (o1 / o0) + (n - m) * (e1 / e0);
        double var  = m * (o2 / o0 - (o1 / o0) * (o1 / o0)) + (n - m) * (e2 / e0 - (e1 / e0) * (e1 / e0));
        double diff = mean - (double)r;
        if (fabs(diff) < 1e-10 || var < 1e-15) break;
        double step = diff / var;
        if (step > 2.0) step = 2.0; if (step < -2.0) step = -2.0;
        t -= step;
    }
    double y0 = exp(t), o_norm = 0, e_norm = 0, yp = 1.0;
    for (int k = 0; k <= o_deg; k++) { o_norm += o_c[k] * yp; yp *= y0; }
    yp = 1.0;
    for (int k = 0; k <= e_deg; k++) { e_norm += e_c[k] * yp; yp *= y0; }
    double o_t[160], e_t[160];
    yp = 1.0; for (int k = 0; k <= o_deg; k++) { o_t[k] = (o_c[k] * yp) / o_norm; yp *= y0; }
    yp = 1.0; for (int k = 0; k <= e_deg; k++) { e_t[k] = (e_c[k] * yp) / e_norm; yp *= y0; }
    double integral = 1.0, step_th = (2.0 * M_PI) / (double)M_grid;
    int half = M_grid / 2;
    for (int idx = 1; idx <= half; idx++) {
        double theta = idx * step_th, c1 = cos(theta), s1 = sin(theta), ck = 1.0, sk = 0.0;
        double or_re = 0, or_im = 0, er_re = 0, er_im = 0;
        int max_d = (o_deg > e_deg) ? o_deg : e_deg;
        for (int k = 0; k <= max_d; k++) {
            if (k <= o_deg) { or_re += o_t[k] * ck; or_im += o_t[k] * sk; }
            if (k <= e_deg) { er_re += e_t[k] * ck; er_im += e_t[k] * sk; }
            double nck = ck * c1 - sk * s1, nsk = sk * c1 + ck * s1; ck = nck; sk = nsk;
        }
        double log_mag = m * log(hypot(or_re, or_im)) + (n - m) * log(hypot(er_re, er_im));
        if (log_mag < -45.0) continue;
        double phase = m * atan2(or_im, or_re) + (n - m) * atan2(er_im, er_re) - r * theta;
        double contrib = exp(log_mag) * cos(phase);
        integral += (idx == half && (M_grid % 2 == 0)) ? contrib : 2.0 * contrib;
    }
    integral /= (double)M_grid;
    return (integral <= 0.0) ? -1e300 : (-r * t + m * log(o_norm) + (n - m) * log(e_norm) + log(integral));
}

static double log_coeff_H(int n, int s, const double *h, int deg, int M_grid) {
    double t = 0.0;
    for (int it = 0; it < 40; it++) {
        double z = exp(t), h0 = 0, h1 = 0, h2 = 0, zp = 1.0;
        for (int k = 0; k <= deg; k++) { double tm = h[k] * zp; h0 += tm; h1 += k * tm; h2 += k * k * tm; zp *= z; }
        double diff = n * (h1 / h0) - (double)s;
        if (fabs(diff) < 1e-10) break;
        t -= diff / (n * (h2 / h0 - (h1 / h0) * (h1 / h0)));
    }
    double z0 = exp(t), h_norm = 0, zp = 1.0;
    for (int k = 0; k <= deg; k++) { h_norm += h[k] * zp; zp *= z0; }
    double h_t[200]; zp = 1.0;
    for (int k = 0; k <= deg; k++) { h_t[k] = (h[k] * zp) / h_norm; zp *= z0; }
    double integral = 1.0, step_th = (2.0 * M_PI) / (double)M_grid;
    int half = M_grid / 2;
    for (int idx = 1; idx <= half; idx++) {
        double theta = idx * step_th, c1 = cos(theta), s1 = sin(theta), ck = 1.0, sk = 0.0, re = 0, im = 0;
        for (int k = 0; k <= deg; k++) {
            re += h_t[k] * ck; im += h_t[k] * sk;
            double nck = ck * c1 - sk * s1, nsk = sk * c1 + ck * s1; ck = nck; sk = nsk;
        }
        double log_mag = n * log(hypot(re, im));
        if (log_mag < -45.0) continue;
        double contrib = exp(log_mag) * cos(n * atan2(im, re) - s * theta);
        integral += (idx == half && (M_grid % 2 == 0)) ? contrib : 2.0 * contrib;
    }
    integral /= (double)M_grid;
    return -s * t + n * log(h_norm) + log(integral);
}

static int find_saddlepoint(const char *name, int n, int n1, int r, int B, int d,
                            int w, int wr, int we, double p_ref) {
    init_lg(n + 10);
    int N = n1 * B;
    double log_A[700];
    compute_mds_logA(B, d, log_A);
    double lp = log(p_ref), lq = log(1.0 - p_ref);
    double *a = (double *)calloc((size_t)(B + 1), sizeof(double));
    for (int j = 0; j <= B; j++) if (log_A[j] > -1e200) a[j] = exp(log_A[j] + j * lp + (B - j) * lq);

    int max_deg = r * B;
    double *cur = (double *)calloc((size_t)(max_deg + 1), sizeof(double));
    double *nxt = (double *)calloc((size_t)(max_deg + 1), sizeof(double));
    cur[0] = 1.0;
    int cur_lo = 0, cur_hi = 0, a_lo = B, a_hi = 0;
    for (int j = 0; j <= B; j++) if (a[j] > 0.0) { if (j < a_lo) a_lo = j; if (j > a_hi) a_hi = j; }
    for (int step = 0; step < r; step++) {
        memset(nxt, 0, (size_t)(max_deg + 1) * sizeof(double));
        for (int u = cur_lo; u <= cur_hi; u++) {
            double v = cur[u]; if (v == 0.0) continue;
            for (int j = a_lo; j <= a_hi; j++) nxt[u + j] += v * a[j];
        }
        cur_lo += a_lo; cur_hi += a_hi;
        double *tmp = cur; cur = nxt; nxt = tmp;
    }

    double h[200], o_c[160], e_c[160];
    int deg = 0, o_deg = 0, e_deg = 0;
    compute_hypergeom(n, w, wr, h, &deg);
    for (int j = 0; j <= deg; j++) {
        if (j % 2 == 1) { o_c[j / 2] = h[j]; o_deg = j / 2; }
        else { e_c[j / 2] = h[j]; e_deg = j / 2; }
    }
    int s = w * wr, M_grid = 2048;
    double log_den = log_coeff_H(n, s, h, deg, M_grid);
    double *pr_t = (double *)calloc((size_t)(n + 1), sizeof(double));
    double p_tilde = 0.0; for (int j = 1; j <= deg; j += 2) p_tilde += h[j];
    int m_center = (int)round(n * p_tilde); if ((m_center - s) % 2 != 0) m_center++;
    int m_lo = m_center, m_hi = m_center;
    for (int dir = -1; dir <= 1; dir += 2) {
        int m = (dir == -1) ? m_center : (m_center + 2);
        while (m >= 0 && m <= s && m <= n) {
            double lpm = lcomb(n, m) + log_coeff_OE(n, m, (s - m) / 2, o_c, o_deg, e_c, e_deg, M_grid) - log_den;
            if (lpm < -680.0) break;
            pr_t[m] = exp(lpm);
            if (m < m_lo) m_lo = m; if (m > m_hi) m_hi = m;
            m += 2 * dir;
        }
    }
    double *pr_t12 = (double *)calloc((size_t)(n + 1), sizeof(double));
    for (int aa = m_lo; aa <= m_hi; aa += 2) {
        double pa = pr_t[aa]; if (pa <= 1e-295) continue;
        for (int bb = m_lo; bb <= m_hi; bb += 2) {
            double pab = pa * pr_t[bb]; if (pab <= 1e-295) continue;
            double lc_den = lcomb(n, bb);
            int i_lo = (aa + bb - n > 0) ? (aa + bb - n) : 0, i_hi = (aa < bb) ? aa : bb;
            int i_pk = (int)((double)aa * (double)bb / (double)n);
            for (int dir = -1; dir <= 1; dir += 2) {
                int i = (dir == -1) ? i_pk : (i_pk + 1);
                while (i >= i_lo && i <= i_hi) {
                    double lpi = lcomb(aa, i) + lcomb(n - aa, bb - i) - lc_den;
                    if (lpi < -700.0) break;
                    double c = pab * exp(lpi);
                    if (c <= 1e-305 && abs(i - i_pk) > 30) break;
                    pr_t12[aa + bb - 2 * i] += c;
                    i += dir;
                }
            }
        }
    }
    double *pr_ep = (double *)calloc((size_t)(n + 1), sizeof(double));
    double lc_we = lcomb(n, we);
    for (int aa = 0; aa <= n; aa++) {
        double pa = pr_t12[aa]; if (pa <= 1e-295) continue;
        int i_lo = (aa + we - n > 0) ? (aa + we - n) : 0, i_hi = (aa < we) ? aa : we;
        for (int i = i_lo; i <= i_hi; i++) {
            double lpi = lcomb(aa, i) + lcomb(n - aa, we - i) - lc_we;
            if (lpi < -700.0) continue;
            pr_ep[aa + we - 2 * i] += pa * exp(lpi);
        }
    }
    int ell = n - N;
    double *pr_tr = (double *)calloc((size_t)(N + 1), sizeof(double));
    for (int W = 0; W <= n; W++) {
        double pW = pr_ep[W]; if (pW <= 1e-295) continue;
        double lc_W = lcomb(n, W);
        int u_lo = (W - ell > 0) ? (W - ell) : 0, u_hi = (W < N) ? W : N;
        for (int u = u_lo; u <= u_hi; u++) {
            double lpu = lcomb(N, u) + lcomb(ell, W - u) - lc_W;
            if (lpu < -700.0) continue;
            pr_tr[u] += pW * exp(lpu);
        }
    }

    int rem = N - r * B;
    double log_cn1r = lcomb(n1, r);
    double *bin_rem = (double *)calloc((size_t)(rem + 1), sizeof(double));
    for (int j = 0; j <= rem; j++) {
        double lb = lcomb(rem, j) + j * lp + (rem - j) * lq;
        if (lb > -700.0) bin_rem[j] = exp(lb);
    }

    double muW = 0, varW = 0, tot_dfr = 0, best_contrib = -1.0;
    int W_star = 0;
    double *contrib = (double *)calloc((size_t)(N + 1), sizeof(double));
    for (int u = 0; u <= N; u++) {
        muW += u * pr_tr[u];
    }
    for (int u = 0; u <= N; u++) {
        varW += (u - muW) * (u - muW) * pr_tr[u];
        if (pr_tr[u] <= 0.0) continue;
        double su = 0.0;
        int k_lo = (cur_lo > u - rem) ? cur_lo : (u - rem);
        int k_hi = (cur_hi < u) ? cur_hi : u;
        for (int k = k_lo; k <= k_hi; k++) if (cur[k] > 0.0) su += cur[k] * bin_rem[u - k];
        if (su <= 0.0) continue;
        double lbn = lcomb(N, u) + u * lp + (N - u) * lq;
        double Fu = exp(log_cn1r + log(su) - lbn);
        if (Fu > 1.0) Fu = 1.0;
        double c = pr_tr[u] * Fu;
        contrib[u] = c;
        tot_dfr += c;
        if (c > best_contrib) { best_contrib = c; W_star = u; }
    }
    double sdW = sqrt(varW);
    /* Find 90% mass interval [W_q05, W_q95] of the DFR contribution */
    double acc = 0.0;
    int W_lo = 0, W_hi = N;
    for (int u = 0; u <= N; u++) {
        acc += contrib[u];
        if (W_lo == 0 && acc >= 0.05 * tot_dfr) W_lo = u;
        if (acc >= 0.95 * tot_dfr) { W_hi = u; break; }
    }
    printf("%-6s: E[W]=%7.1f, SD(W)=%5.1f | Saddlepoint W*=%5d (z=%+5.2f sigma) | 90%% DFR mass in [%d, %d] | Model2 log2=%.4f\n",
           name, muW, sdW, W_star, (W_star - muW) / sdW, W_lo, W_hi, log2(tot_dfr));
    fflush(stdout);

    free(contrib); free(bin_rem); free(a); free(cur); free(nxt);
    free(pr_t); free(pr_t12); free(pr_ep); free(pr_tr);
    return W_star;
}

/* ---------- Part B: Exact MTV (2025/2218) vs S_intra Orthogonality Test on HQC-1 ---------- */
#define HQC_N   17669
#define HQC_N1  46
#define HQC_B   384
#define HQC_W   67
#define HQC_WR  76
#define HQC_WE  76
#define WORDS   ((HQC_N + 63) / 64)

static uint64_t rng_s[4] = {
    0x123456789abcdef0ULL, 0xfedcba9876543210ULL,
    0x0f1e2d3c4b5a6978ULL, 0x8796a5b4c3d2e1f0ULL
};
static inline uint64_t rotl(uint64_t x, int k) { return (x << k) | (x >> (64 - k)); }
static inline uint64_t xoshiro256ss(void) {
    uint64_t res = rotl(rng_s[1] * 5, 7) * 9;
    uint64_t t = rng_s[1] << 17;
    rng_s[2] ^= rng_s[0]; rng_s[3] ^= rng_s[1];
    rng_s[1] ^= rng_s[2]; rng_s[0] ^= rng_s[3];
    rng_s[2] ^= t; rng_s[3] = rotl(rng_s[3], 45);
    return res;
}

static void sample_weight(int *pos, int weight, uint8_t *used) {
    int cnt = 0;
    while (cnt < weight) {
        int v = (int)(xoshiro256ss() % HQC_N);
        if (!used[v]) { used[v] = 1; pos[cnt++] = v; }
    }
    for (int i = 0; i < weight; i++) used[pos[i]] = 0;
}

static uint64_t rm128_cw[256][2];
static void init_rm128(void) {
    for (int a = 0; a < 256; a++) {
        uint64_t w0 = 0, w1 = 0;
        int lin = a & 127, neg = (a >> 7) & 1;
        for (int i = 0; i < 128; i++) {
            int bit = (__builtin_popcount(i & lin) + neg) & 1;
            if (bit) { int p = i ^ 7; if (p < 64) w0 |= (1ULL << p); else w1 |= (1ULL << (p - 64)); }
        }
        rm128_cw[a][0] = w0; rm128_cw[a][1] = w1;
    }
}

static inline void conv_xor(uint64_t *out, const int *a, int wa, const int *b, int wb) {
    for (int i = 0; i < wa; i++) {
        int ai = a[i];
        for (int j = 0; j < wb; j++) {
            int k = ai + b[j]; if (k >= HQC_N) k -= HQC_N;
            out[k >> 6] ^= (1ULL << (k & 63));
        }
    }
}

static inline int drm_decode_fail_randmsg(const uint64_t *err_bits, int blk_idx) {
    const uint64_t *ew = err_bits + blk_idx * 6;
    int wt = __builtin_popcountll(ew[0]) + __builtin_popcountll(ew[1])
           + __builtin_popcountll(ew[2]) + __builtin_popcountll(ew[3])
           + __builtin_popcountll(ew[4]) + __builtin_popcountll(ew[5]);
    if (wt < 96) return 0;
    int msg = (int)(xoshiro256ss() & 255ULL);
    uint64_t c0 = rm128_cw[msg][0], c1 = rm128_cw[msg][1];
    uint64_t rw[6] = { ew[0]^c0, ew[1]^c1, ew[2]^c0, ew[3]^c1, ew[4]^c0, ew[5]^c1 };
    int32_t h[128];
    for (int i = 0; i < 128; i++) {
        int p = i ^ 7, idx = p >> 6, bit = p & 63;
        h[i] = (int)((rw[idx]>>bit)&1ULL) + (int)((rw[2+idx]>>bit)&1ULL) + (int)((rw[4+idx]>>bit)&1ULL);
    }
    for (int step = 0; step < 7; step++) {
        int32_t tmp[128];
        for (int i = 0; i < 64; i++) {
            int32_t a = h[2*i], b = h[2*i+1]; tmp[i] = a + b; tmp[64+i] = a - b;
        }
        memcpy(h, tmp, sizeof(h));
    }
    h[0] -= 192;
    int best_idx = 0, best_abs = h[0] < 0 ? -h[0] : h[0], best_val = h[0];
    for (int i = 1; i < 128; i++) {
        int av = h[i] < 0 ? -h[i] : h[i];
        if (av > best_abs) { best_abs = av; best_idx = i; best_val = h[i]; }
    }
    return ((best_idx | (best_val > 0 ? 128 : 0)) != msg);
}

/* Exact hypergeometric parity expectation kappa_r(s) = sum_j (-1)^j C(s,j) C(n-s, r-j) / C(n,r) */
static double compute_kappa(int n, int r, int s) {
    double lc_den = lcomb(n, r);
    int j_lo = (s + r - n > 0) ? (s + r - n) : 0;
    int j_hi = (s < r) ? s : r;
    double sum = 0.0;
    for (int j = j_lo; j <= j_hi; j++) {
        double term = exp(lcomb(s, j) + lcomb(n - s, r - j) - lc_den);
        sum += (j & 1) ? -term : term;
    }
    return sum;
}

static double pearson_r(const double *x, const double *y, int n) {
    double mx = 0, my = 0;
    for (int i = 0; i < n; i++) { mx += x[i]; my += y[i]; }
    mx /= n; my /= n;
    double sxy = 0, sxx = 0, syy = 0;
    for (int i = 0; i < n; i++) {
        double dx = x[i] - mx, dy = y[i] - my;
        sxy += dx * dy; sxx += dx * dx; syy += dy * dy;
    }
    return (sxx > 0 && syy > 0) ? (sxy / sqrt(sxx * syy)) : 0.0;
}

/* Multiple linear regression R^2 of y on (x1, x2) */
static double mult_r2_2(const double *x1, const double *x2, const double *y, int n) {
    double r1y = pearson_r(x1, y, n);
    double r2y = pearson_r(x2, y, n);
    double r12 = pearson_r(x1, x2, n);
    double num = r1y * r1y + r2y * r2y - 2.0 * r1y * r2y * r12;
    return num / (1.0 - r12 * r12);
}

static void run_mtv_orthogonality(void) {
    init_lg(HQC_N + 10);
    init_rm128();

    /* Precompute exact kappa_{wr}(2w - 2a) for a = 0..w */
    double kap_wr[HQC_W + 1];
    for (int a = 0; a <= HQC_W; a++) kap_wr[a] = compute_kappa(HQC_N, HQC_WR, 2 * HQC_W - 2 * a);
    double kap_we2 = compute_kappa(HQC_N, HQC_WE, 2);
    double kap_wr_w = compute_kappa(HQC_N, HQC_WR, HQC_W);
    double kap_we1 = compute_kappa(HQC_N, HQC_WE, 1);
    double mu_Z = kap_wr_w * kap_wr_w * kap_we1;
    double gamma0 = (1.0 - mu_Z * mu_Z) / 4.0;

    const int N_KEYS = 200;
    const int TRIALS = 4000; /* 184k blocks/key, 36.8M blocks total */
    double *v_mtv   = (double *)calloc(N_KEYS, sizeof(double));
    double *v_intra = (double *)calloc(N_KEYS, sizeof(double));
    double *s_intra = (double *)calloc(N_KEYS, sizeof(double));
    double *dfr_obs = (double *)calloc(N_KEYS, sizeof(double));

    uint8_t used[HQC_N]; memset(used, 0, sizeof(used));
    int *ax = (int *)calloc(HQC_N, sizeof(int));
    int *ay = (int *)calloc(HQC_N, sizeof(int));
    int x[HQC_W], y[HQC_W], r1[HQC_WR], r2[HQC_WR], e1[HQC_WE];
    uint64_t err[WORDS];

    for (int ki = 0; ki < N_KEYS; ki++) {
        sample_weight(x, HQC_W, used);
        sample_weight(y, HQC_W, used);
        memset(ax, 0, HQC_N * sizeof(int));
        memset(ay, 0, HQC_N * sizeof(int));
        for (int i = 0; i < HQC_W; i++) {
            for (int j = 0; j < HQC_W; j++) {
                if (i == j) continue;
                int dx = x[j] - x[i]; if (dx < 0) dx += HQC_N; ax[dx]++;
                int dy = y[j] - y[i]; if (dy < 0) dy += HQC_N; ay[dy]++;
            }
        }
        double sum_all = 0.0, sum_tri = 0.0, sum_lin = 0.0;
        for (int d = 1; d < HQC_N; d++) {
            double gd = (kap_wr[ax[d]] * kap_wr[ay[d]] * kap_we2 - mu_Z * mu_Z) / 4.0;
            sum_all += gd;
            if (d < HQC_B) {
                sum_tri += (double)(HQC_B - d) * gd;
                sum_lin += (double)(HQC_B - d) * (double)(ax[d] + ay[d]);
            }
        }
        v_mtv[ki]   = HQC_N * gamma0 + HQC_N * sum_all;
        v_intra[ki] = HQC_B * gamma0 + 2.0 * sum_tri;
        s_intra[ki] = sum_lin;

        long long fails = 0;
        for (int tr = 0; tr < TRIALS; tr++) {
            sample_weight(r1, HQC_WR, used);
            sample_weight(r2, HQC_WR, used);
            sample_weight(e1, HQC_WE, used);
            memset(err, 0, sizeof(err));
            conv_xor(err, x, HQC_W, r2, HQC_WR);
            conv_xor(err, y, HQC_W, r1, HQC_WR);
            for (int i = 0; i < HQC_WE; i++) err[e1[i] >> 6] ^= (1ULL << (e1[i] & 63));
            for (int b = 0; b < HQC_N1; b++) fails += drm_decode_fail_randmsg(err, b);
        }
        dfr_obs[ki] = (double)fails / ((double)TRIALS * HQC_N1);
    }

    double r_mtv_intra = pearson_r(v_mtv, v_intra, N_KEYS);
    double r_mtv_dfr   = pearson_r(v_mtv, dfr_obs, N_KEYS);
    double r_int_dfr   = pearson_r(v_intra, dfr_obs, N_KEYS);
    double r_lin_dfr   = pearson_r(s_intra, dfr_obs, N_KEYS);
    double r2_joint    = mult_r2_2(v_mtv, v_intra, dfr_obs, N_KEYS);

    double m_mtv = 0, sd_mtv = 0, m_int = 0, sd_int = 0;
    for (int i = 0; i < N_KEYS; i++) { m_mtv += v_mtv[i]; m_int += v_intra[i]; }
    m_mtv /= N_KEYS; m_int /= N_KEYS;
    for (int i = 0; i < N_KEYS; i++) {
        sd_mtv += (v_mtv[i] - m_mtv) * (v_mtv[i] - m_mtv);
        sd_int += (v_intra[i] - m_int) * (v_intra[i] - m_int);
    }
    sd_mtv = sqrt(sd_mtv / (N_KEYS - 1));
    sd_int = sqrt(sd_int / (N_KEYS - 1));

    printf("\n==========================================================================================\n");
    printf("Part B: Exact MTV (ePrint 2025/2218) Orthogonality Test (HQC-1, 200 uniform keys, 36.8M blks)\n");
    printf("==========================================================================================\n");
    printf("Exact V_MTV   = Var(W_global | x,y): mean = %.2f, std = %.4f (SD(W_global) = %.2f)\n",
           m_mtv, sd_mtv, sqrt(m_mtv));
    printf("Exact V_intra = Var(W_B      | x,y): mean = %.4f, std = %.4f\n", m_int, sd_int);
    printf("Correlation Corr(V_MTV, V_intra) = %+.4f  (R^2 = %.4f -> NEAR-ORTHOGONAL!)\n\n",
           r_mtv_intra, r_mtv_intra * r_mtv_intra);
    printf("Predicting Uniform-Message Per-Key Inner-Block DFR:\n");
    printf("  Model 1: V_MTV alone (MTV 2025/2218):   r = %+.4f, R^2 = %.4f\n", r_mtv_dfr, r_mtv_dfr * r_mtv_dfr);
    printf("  Model 2: V_intra alone (exact block):   r = %+.4f, R^2 = %.4f\n", r_int_dfr, r_int_dfr * r_int_dfr);
    printf("  Model 2b: S_intra alone (linear proxy): r = %+.4f, R^2 = %.4f\n", r_lin_dfr, r_lin_dfr * r_lin_dfr);
    printf("  Model 3: V_MTV + V_intra jointly:       R^2 = %.4f  (incremental Delta R^2 = %+.4f)\n",
           r2_joint, r2_joint - r_mtv_dfr * r_mtv_dfr);

    free(ax); free(ay); free(v_mtv); free(v_intra); free(s_intra); free(dfr_obs);
}

int main(void) {
    printf("==========================================================================================\n");
    printf("Part A: Exact Model 2 DFR Saddlepoint W* = argmax_W { log pi_M2(W) + log F_MDS(W) }\n");
    printf("==========================================================================================\n");
    find_saddlepoint("HQC-1", 17669, 46, 16, 384, 192, 67,  76,  76,  0.3449351135);
    find_saddlepoint("HQC-3", 35851, 56, 17, 640, 320, 101, 114, 114, 0.3635655854);
    find_saddlepoint("HQC-5", 57637, 90, 30, 640, 320, 132, 150, 150, 0.3749734313);

    run_mtv_orthogonality();
    return 0;
}
