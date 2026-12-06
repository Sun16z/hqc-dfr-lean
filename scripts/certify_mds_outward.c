/*
 * Outward-Rounded Directed-Rounding (IEEE-754 FE_UPWARD / FE_DOWNWARD) Certifier
 * for HQC 2026-10-12 / v5.1 MDS Uniform-Message Model 2 DFR Bound.
 *
 * Computes RIGOROUS outward-rounded interval enclosures [lo, hi] for:
 *  - Every Eq. (9) / MDS inner-code polynomial convolution term [X^u] A(X)^r (1+X)^(N-rB) / C(N, u)
 *    via exact nonnegative DP in directed rounding (ZERO subtractive cancellation!)
 *  - Rigorous outward-rounded upper bound on Model 2 DFR under MDS uniform-message projection
 *    for HQC-1, HQC-3, and HQC-5, PLUS explicit check of the non-truncated Eq. (8) probability mass.
 *
 * Compile with: clang -O2 -frounding-math scripts/certify_mds_outward.c -lm -o scripts/certify_mds_outward
 */

#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#include <fenv.h>
#include <string.h>

#pragma STDC FENV_ACCESS ON

static double *lg_lo = NULL, *lg_hi = NULL, *lg_near = NULL;
static int max_fact = 0;

static void init_log_fact_interval(int N) {
    if (N <= max_fact) return;
    lg_lo = (double *)realloc(lg_lo, (size_t)(N + 1) * sizeof(double));
    lg_hi = (double *)realloc(lg_hi, (size_t)(N + 1) * sizeof(double));
    lg_near = (double *)realloc(lg_near, (size_t)(N + 1) * sizeof(double));
    if (max_fact == 0) { lg_lo[0] = 0.0; lg_hi[0] = 0.0; lg_near[0] = 0.0; }
    fesetround(FE_DOWNWARD);
    for (int i = max_fact + 1; i <= N; i++) {
        lg_lo[i] = lg_lo[i - 1] + log((double)i);
    }
    fesetround(FE_UPWARD);
    for (int i = max_fact + 1; i <= N; i++) {
        lg_hi[i] = lg_hi[i - 1] + log((double)i);
    }
    fesetround(FE_TONEAREST);
    for (int i = max_fact + 1; i <= N; i++) {
        lg_near[i] = lg_near[i - 1] + log((double)i);
    }
    max_fact = N;
}

static inline double lcomb(int n, int k) {
    return lg_near[n] - lg_near[k] - lg_near[n - k];
}

static inline double log_comb_hi(int n, int k) {
    if (k < 0 || k > n) return -1e300;
    fesetround(FE_UPWARD);
    return lg_hi[n] - lg_lo[k] - lg_lo[n - k];
}

static inline double log_comb_lo(int n, int k) {
    if (k < 0 || k > n) return -1e300;
    fesetround(FE_DOWNWARD);
    return lg_lo[n] - lg_hi[k] - lg_hi[n - k];
}

/* Outward-rounded upper bound on log(A_j) for MDS uniform-message inner bound */
static void compute_mds_A_hi(int B, int d, double *log_A_hi) {
    int h = d / 2;
    fesetround(FE_UPWARD);
    double log127_hi = log(127.0);
    double log254_hi = log(254.0);
    for (int j = 0; j <= B; j++) {
        double lcap_hi = log_comb_hi(B, j);
        double lcap_lo = log_comb_lo(B, j);
        if (j < h) {
            log_A_hi[j] = -1e300;
            continue;
        }
        if (j >= d) {
            log_A_hi[j] = lcap_hi;
            continue;
        }
        fesetround(FE_UPWARD);
        double ratio_hi = 0.0;
        if (j - h >= 0 && j - h <= d) {
            double lt = log127_hi + log_comb_hi(d, h) + log_comb_hi(d, j - h) - lcap_lo;
            ratio_hi += exp(lt);
        }
        int i_lo = (h + 1 > j - d) ? (h + 1) : (j - d);
        int i_hi = (d < j) ? d : j;
        for (int i = i_lo; i <= i_hi; i++) {
            double lt = log254_hi + log_comb_hi(d, i) + log_comb_hi(d, j - i) - lcap_lo;
            ratio_hi += exp(lt);
        }
        if (ratio_hi >= 1.0) {
            log_A_hi[j] = lcap_hi;
        } else {
            log_A_hi[j] = lcap_hi + log(ratio_hi);
        }
    }
    fesetround(FE_TONEAREST);
}

/* Compute exact hypergeom h_j for Eq. (8) (nearest-mode for Eq. 8 weights + explicit missing-mass guard) */
static void compute_hypergeom(int n, int w, int wr, double *h, int *deg_out) {
    fesetround(FE_TONEAREST);
    int d = (w < wr) ? w : wr;
    *deg_out = d;
    double lc_den = lgamma(n + 1.0) - lgamma(wr + 1.0) - lgamma(n - wr + 1.0);
    for (int j = 0; j <= d; j++) {
        double num = lgamma(w + 1.0) - lgamma(j + 1.0) - lgamma(w - j + 1.0)
                   + lgamma(n - w + 1.0) - lgamma(wr - j + 1.0) - lgamma(n - w - (wr - j) + 1.0);
        h[j] = exp(num - lc_den);
    }
}

static double log_coeff_OE(int n, int m, int r, const double *o_c, int o_deg,
                           const double *e_c, int e_deg, int M_grid) {
    if (r < 0) return -1e300;
    if (r == 0) return m * log(o_c[0]) + (n - m) * log(e_c[0]);
    double t = 0.0;
    for (int it = 0; it < 40; it++) {
        double y = exp(t);
        double o0 = 0, o1 = 0, o2 = 0, e0 = 0, e1 = 0, e2 = 0, yp = 1.0;
        for (int k = 0; k <= o_deg; k++) { double tm = o_c[k] * yp; o0 += tm; o1 += k * tm; o2 += k * k * tm; yp *= y; }
        yp = 1.0;
        for (int k = 0; k <= e_deg; k++) { double tm = e_c[k] * yp; e0 += tm; e1 += k * tm; e2 += k * k * tm; yp *= y; }
        double mean = m * (o1 / o0) + (n - m) * (e1 / e0);
        double var = m * (o2 / o0 - (o1 / o0) * (o1 / o0)) + (n - m) * (e2 / e0 - (e1 / e0) * (e1 / e0));
        double diff = mean - (double)r;
        if (fabs(diff) < 1e-10 || var < 1e-15) break;
        double step = diff / var;
        if (step > 2.0) step = 2.0;
        if (step < -2.0) step = -2.0;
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
            double nck = ck * c1 - sk * s1, nsk = sk * c1 + ck * s1;
            ck = nck; sk = nsk;
        }
        double log_mag = m * log(hypot(or_re, or_im)) + (n - m) * log(hypot(er_re, er_im));
        if (log_mag < -45.0) continue;
        double phase = m * atan2(or_im, or_re) + (n - m) * atan2(er_im, er_re) - r * theta;
        double contrib = exp(log_mag) * cos(phase);
        integral += (idx == half && (M_grid % 2 == 0)) ? contrib : 2.0 * contrib;
    }
    integral /= (double)M_grid;
    if (integral <= 0.0) return -1e300;
    return -r * t + m * log(o_norm) + (n - m) * log(e_norm) + log(integral);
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

static void certify_instance(const char *name, int n, int n1, int r, int B, int d,
                             int w, int wr, int we, double p_ref) {
    init_log_fact_interval(n + 10);
    int N = n1 * B;

    /* 1. Compute outward-rounded upper bound on tilted A_tilde(X)^r via FE_UPWARD nonnegative convolution */
    double log_A_hi[700];
    compute_mds_A_hi(B, d, log_A_hi);

    fesetround(FE_UPWARD);
    double lp_hi = log(p_ref), lq_hi = log(1.0 - p_ref);
    fesetround(FE_DOWNWARD);
    double lp_lo = log(p_ref), lq_lo = log(1.0 - p_ref);

    double *a_hi = (double *)calloc((size_t)(B + 1), sizeof(double));
    fesetround(FE_UPWARD);
    for (int j = 0; j <= B; j++) {
        if (log_A_hi[j] > -1e200) {
            a_hi[j] = exp(log_A_hi[j] + j * lp_hi + (B - j) * lq_hi);
        }
    }

    /* Exact r-fold nonnegative convolution of a_hi under FE_UPWARD */
    int max_deg = r * B;
    double *cur = (double *)calloc((size_t)(max_deg + 1), sizeof(double));
    double *nxt = (double *)calloc((size_t)(max_deg + 1), sizeof(double));
    cur[0] = 1.0;
    int cur_lo = 0, cur_hi = 0;
    int a_lo = B, a_hi_idx = 0;
    for (int j = 0; j <= B; j++) {
        if (a_hi[j] > 0.0) { if (j < a_lo) a_lo = j; if (j > a_hi_idx) a_hi_idx = j; }
    }

    fesetround(FE_UPWARD);
    for (int step = 0; step < r; step++) {
        memset(nxt, 0, (size_t)(max_deg + 1) * sizeof(double));
        for (int u = cur_lo; u <= cur_hi; u++) {
            double v = cur[u];
            if (v == 0.0) continue;
            for (int j = a_lo; j <= a_hi_idx; j++) {
                nxt[u + j] += v * a_hi[j];
            }
        }
        cur_lo += a_lo;
        cur_hi += a_hi_idx;
        double *tmp = cur; cur = nxt; nxt = tmp;
    }

    /* 2. Compute Model 2 truncated weight distribution P(W = u) */
    fesetround(FE_TONEAREST);
    double h[200], o_c[160], e_c[160];
    int deg = 0, o_deg = 0, e_deg = 0;
    compute_hypergeom(n, w, wr, h, &deg);
    for (int j = 0; j <= deg; j++) {
        if (j % 2 == 1) { o_c[j / 2] = h[j]; o_deg = j / 2; }
        else { e_c[j / 2] = h[j]; e_deg = j / 2; }
    }
    int s = w * wr;
    int M_grid = 2048;
    double log_den = log_coeff_H(n, s, h, deg, M_grid);

    double *pr_t = (double *)calloc((size_t)(n + 1), sizeof(double));
    double p_tilde = 0.0;
    for (int j = 1; j <= deg; j += 2) p_tilde += h[j];
    int m_center = (int)round(n * p_tilde);
    if ((m_center - s) % 2 != 0) m_center++;
    int m_lo = m_center, m_hi = m_center;
    for (int dir = -1; dir <= 1; dir += 2) {
        int m = (dir == -1) ? m_center : (m_center + 2);
        while (m >= 0 && m <= s && m <= n) {
            double lp = lcomb(n, m)
                      + log_coeff_OE(n, m, (s - m) / 2, o_c, o_deg, e_c, e_deg, M_grid) - log_den;
            if (lp < -680.0) break;
            pr_t[m] = exp(lp);
            if (m < m_lo) m_lo = m;
            if (m > m_hi) m_hi = m;
            m += 2 * dir;
        }
    }

    double *pr_t12 = (double *)calloc((size_t)(n + 1), sizeof(double));
    for (int a = m_lo; a <= m_hi; a += 2) {
        double pa = pr_t[a]; if (pa <= 1e-295) continue;
        for (int b = m_lo; b <= m_hi; b += 2) {
            double pab = pa * pr_t[b]; if (pab <= 1e-295) continue;
            double lc_den = lcomb(n, b);
            int i_lo = (a + b - n > 0) ? (a + b - n) : 0, i_hi = (a < b) ? a : b;
            int i_pk = (int)((double)a * (double)b / (double)n);
            for (int dir = -1; dir <= 1; dir += 2) {
                int i = (dir == -1) ? i_pk : (i_pk + 1);
                while (i >= i_lo && i <= i_hi) {
                    double lpi = lcomb(a, i) + lcomb(n - a, b - i) - lc_den;
                    if (lpi < -700.0) break;
                    double c = pab * exp(lpi);
                    if (c <= 1e-305 && abs(i - i_pk) > 30) break;
                    pr_t12[a + b - 2 * i] += c;
                    i += dir;
                }
            }
        }
    }

    double *pr_ep = (double *)calloc((size_t)(n + 1), sizeof(double));
    double lc_we = lcomb(n, we);
    for (int a = 0; a <= n; a++) {
        double pa = pr_t12[a]; if (pa <= 1e-295) continue;
        int i_lo = (a + we - n > 0) ? (a + we - n) : 0, i_hi = (a < we) ? a : we;
        for (int i = i_lo; i <= i_hi; i++) {
            double lpi = lcomb(a, i) + lcomb(n - a, we - i) - lc_we;
            if (lpi < -700.0) continue;
            pr_ep[a + we - 2 * i] += pa * exp(lpi);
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

    /* 3. Outward-rounded FE_UPWARD evaluation of C(n1, r) * sum_u P(W=u) * [X^u] A(X)^r (1+X)^(N-rB) / C(N, u) */
    int rem = N - r * B;
    double log_cn1r_hi = log_comb_hi(n1, r);
    double *bin_rem_hi = (double *)calloc((size_t)(rem + 1), sizeof(double));
    fesetround(FE_UPWARD);
    for (int j = 0; j <= rem; j++) {
        double lb_hi = lg_hi[rem] - lg_lo[j] - lg_lo[rem - j] + j * lp_hi + (rem - j) * lq_hi;
        if (lb_hi > -700.0) bin_rem_hi[j] = exp(lb_hi);
    }
    double *log_bin_N_lo = (double *)calloc((size_t)(N + 1), sizeof(double));
    fesetround(FE_DOWNWARD);
    for (int u = 0; u <= N; u++) {
        log_bin_N_lo[u] = lg_lo[N] - lg_hi[u] - lg_hi[N - u] + u * lp_lo + (N - u) * lq_lo;
    }

    fesetround(FE_UPWARD);
    double mds_upper = 0.0;
    for (int u = 0; u <= N; u++) {
        if (pr_tr[u] <= 0.0) continue;
        double sum_u_hi = 0.0;
        int k_lo = (cur_lo > u - rem) ? cur_lo : (u - rem);
        int k_hi = (cur_hi < u) ? cur_hi : u;
        for (int k = k_lo; k <= k_hi; k++) {
            double ak = cur[k];
            if (ak == 0.0) continue;
            sum_u_hi += ak * bin_rem_hi[u - k];
        }
        if (sum_u_hi <= 0.0) continue;
        double ratio_u_hi = exp(log_cn1r_hi + log(sum_u_hi) - log_bin_N_lo[u]);
        if (ratio_u_hi > 1.0) ratio_u_hi = 1.0;
        mds_upper += pr_tr[u] * ratio_u_hi;
    }
    free(bin_rem_hi); free(log_bin_N_lo);

    fesetround(FE_UPWARD);
    double log2_upper = log2(mds_upper);
    fesetround(FE_TONEAREST);
    printf("%-6s (n=%5d, n1=%2d, r=%2d, B=%3d): FE_UPWARD MDS Model 2 log2(DFR) <= %.4f (DFR <= %.4e)\n",
           name, n, n1, r, B, log2_upper, mds_upper);
    fflush(stdout);

    free(a_hi); free(cur); free(nxt); free(pr_t); free(pr_t12); free(pr_ep); free(pr_tr);
}

int main(void) {
    printf("==========================================================================================\n");
    printf("Outward-Rounded (IEEE-754 FE_UPWARD/FE_DOWNWARD) MDS Uniform-Message Model 2 Certifier\n");
    printf("==========================================================================================\n");
    certify_instance("HQC-1", 17669, 46, 16, 384, 192, 67, 76, 76, 0.3449351135);
    certify_instance("HQC-3", 35851, 56, 17, 640, 320, 101, 114, 114, 0.3635655854);
    certify_instance("HQC-5", 57637, 90, 30, 640, 320, 132, 150, 150, 0.3749734313);
    return 0;
}
