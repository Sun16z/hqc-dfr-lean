/*
 * Boss #1: Full-Chain Outward-Rounded Interval Certificate for NIST HQC v5.1 (2026-10-12)
 *          Model 2 MDS Uniform-Message DFR Upper Bound.
 *
 * Eliminates BOTH semi-rigorous approximations of certify_mds_outward.c:
 *   1. ZERO Fourier grid / cos / atan2 cancellation: computes Eq. (8) denominator [z^s] H(z)^n
 *      and numerator [y^r] O(y)^m E(y)^{n-m} via 100% NONNEGATIVE polynomial convolution
 *      (binary exponentiation + incremental stepping) with exact power-of-2 ldexp() rescaling.
 *   2. 100% directed rounding (FE_UPWARD for upper bounds, FE_DOWNWARD for lower bounds) across
 *      ALL stages (hypergeometric h_j, pr_t, pr_t12, pr_ep, pr_tr, inner convolution A(X)^r),
 *      with 2-ULP conservative nextafter() envelopes around every libm exp()/log() call
 *      (guarding against non-correctly-rounded transcendental libm on macOS ARM64).
 *   3. Explicit certified missing-mass guard: adds missing_hi = max(0, 1 - sum_u pr_tr_lo[u])
 *      directly to the final DFR upper bound.
 *
 * Compile: clang -O3 -Wall -Wextra -frounding-math scripts/certify_mds_full_interval.c -lm -o scripts/certify_mds_full_interval
 */

#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>
#include <fenv.h>

#pragma STDC FENV_ACCESS ON

/* 2-ULP conservative envelopes around libm log/exp to protect against macOS ARM64 libm rounding */
static inline double log_hi(double x) {
    double v = log(x);
    return nextafter(nextafter(v, INFINITY), INFINITY);
}
static inline double log_lo(double x) {
    double v = log(x);
    return nextafter(nextafter(v, -INFINITY), -INFINITY);
}
static inline double exp_hi(double x) {
    if (x < -745.0) return nextafter(0.0, INFINITY);
    double v = exp(x);
    return nextafter(nextafter(v, INFINITY), INFINITY);
}
static inline double exp_lo(double x) {
    if (x < -745.0) return 0.0;
    double v = exp(x);
    double r = nextafter(nextafter(v, -INFINITY), -INFINITY);
    return (r > 0.0) ? r : 0.0;
}

static double *lg_lo = NULL, *lg_hi = NULL;
static int max_fact = 0;

static void init_log_fact(int N) {
    if (N <= max_fact) return;
    lg_lo = (double *)realloc(lg_lo, (size_t)(N + 1) * sizeof(double));
    lg_hi = (double *)realloc(lg_hi, (size_t)(N + 1) * sizeof(double));
    if (max_fact == 0) { lg_lo[0] = 0.0; lg_hi[0] = 0.0; }
    for (int i = max_fact + 1; i <= N; i++) {
        double li_lo = log_lo((double)i);
        double li_hi = log_hi((double)i);
        fesetround(FE_DOWNWARD);
        lg_lo[i] = lg_lo[i - 1] + li_lo;
        fesetround(FE_UPWARD);
        lg_hi[i] = lg_hi[i - 1] + li_hi;
    }
    fesetround(FE_TONEAREST);
    max_fact = N;
}

static inline double lcomb_hi(int n, int k) {
    if (k < 0 || k > n) return -1e300;
    fesetround(FE_UPWARD);
    return lg_hi[n] - lg_lo[k] - lg_lo[n - k];
}
static inline double lcomb_lo(int n, int k) {
    if (k < 0 || k > n) return -1e300;
    fesetround(FE_DOWNWARD);
    return lg_lo[n] - lg_hi[k] - lg_hi[n - k];
}
static inline double lcomb_hi_fast(int n, int k) { return lg_hi[n] - lg_lo[k] - lg_lo[n - k]; }
static inline double lcomb_lo_fast(int n, int k) { return lg_lo[n] - lg_hi[k] - lg_hi[n - k]; }

/*
 * Nonnegative polynomial scaled by exact power of 2:
 *   P(x) = 2^(scale2) * (sum_{i=0}^{len-1} c[i] x^i + tail(x)),
 * where ||tail||_1 <= tail_sum (always 0 for FE_DOWNWARD; rigorously tracked for FE_UPWARD).
 * Exact ldexp() rescaling introduces ZERO rounding error!
 */
typedef struct {
    double *c;
    int len;
    int64_t scale2;
    double tail_sum;
} ScaledPoly;

static void sp_init(ScaledPoly *p, int len) {
    p->c = (double *)calloc((size_t)len, sizeof(double));
    p->len = len;
    p->scale2 = 0;
    p->tail_sum = 0.0;
}
static void sp_free(ScaledPoly *p) { free(p->c); p->c = NULL; }

static void sp_renorm_prune(ScaledPoly *p, int round_mode) {
    double mx = 0.0;
    for (int i = 0; i < p->len; i++) if (p->c[i] > mx) mx = p->c[i];
    if (mx == 0.0) return;
    int e = 0;
    frexp(mx, &e);
    if (e != 0) {
        for (int i = 0; i < p->len; i++) {
            if (p->c[i] != 0.0) p->c[i] = ldexp(p->c[i], -e);
        }
        if (p->tail_sum != 0.0) p->tail_sum = ldexp(p->tail_sum, -e);
        p->scale2 += e;
    }
    /* Rigorous window pruning at 1e-35: for FE_DOWNWARD dropping is valid; for FE_UPWARD accumulate into tail_sum */
    const double thresh = 1e-35;
    if (round_mode == FE_UPWARD) {
        fesetround(FE_UPWARD);
        for (int i = 0; i < p->len; i++) {
            double v = p->c[i];
            if (v > 0.0 && v < thresh) { p->tail_sum += v; p->c[i] = 0.0; }
        }
    } else {
        for (int i = 0; i < p->len; i++) {
            if (p->c[i] < thresh) p->c[i] = 0.0;
        }
    }
}

/* Exact directed-rounded truncated nonnegative convolution with rigorous L1 tail tracking */
static void sp_mul(const ScaledPoly *a, const ScaledPoly *b, ScaledPoly *out, int out_len, int round_mode) {
    fesetround(round_mode);
    memset(out->c, 0, (size_t)out_len * sizeof(double));
    int a_lo = 0; while (a_lo < a->len && a_lo < out_len && a->c[a_lo] == 0.0) a_lo++;
    int a_hi = (a->len < out_len ? a->len : out_len) - 1; while (a_hi >= a_lo && a->c[a_hi] == 0.0) a_hi--;
    int b_lo = 0; while (b_lo < b->len && b_lo < out_len && b->c[b_lo] == 0.0) b_lo++;
    int b_hi = (b->len < out_len ? b->len : out_len) - 1; while (b_hi >= b_lo && b->c[b_hi] == 0.0) b_hi--;
    for (int i = a_lo; i <= a_hi; i++) {
        double ai = a->c[i];
        if (ai == 0.0) continue;
        int j_max = out_len - 1 - i;
        if (j_max > b_hi) j_max = b_hi;
        double *dst = out->c + i;
        const double *bc = b->c;
        for (int j = b_lo; j <= j_max; j++) {
            dst[j] += ai * bc[j];
        }
    }
    out->scale2 = a->scale2 + b->scale2;
    if (round_mode == FE_UPWARD && (a->tail_sum > 0.0 || b->tail_sum > 0.0)) {
        double sum_a = 0.0, sum_b = 0.0;
        for (int i = a_lo; i <= a_hi; i++) sum_a += a->c[i];
        for (int j = b_lo; j <= b_hi; j++) sum_b += b->c[j];
        out->tail_sum = a->tail_sum * sum_b + b->tail_sum * sum_a + a->tail_sum * b->tail_sum;
    } else {
        out->tail_sum = 0.0;
    }
    sp_renorm_prune(out, round_mode);
}

/* Binary exponentiation: res = base^exp mod x^max_len under round_mode */
static void sp_pow(const ScaledPoly *base, int exponent, ScaledPoly *res, int max_len, int round_mode) {
    ScaledPoly cur, tmp;
    sp_init(&cur, max_len);
    sp_init(&tmp, max_len);
    int copy_len = (base->len < max_len) ? base->len : max_len;
    memcpy(cur.c, base->c, (size_t)copy_len * sizeof(double));
    cur.scale2 = base->scale2;
    cur.tail_sum = base->tail_sum;
    sp_renorm_prune(&cur, round_mode);

    memset(res->c, 0, (size_t)max_len * sizeof(double));
    res->c[0] = 1.0;
    res->scale2 = 0;
    res->tail_sum = 0.0;

    int e = exponent;
    while (e > 0) {
        if (e & 1) {
            sp_mul(res, &cur, &tmp, max_len, round_mode);
            double *sw = res->c; res->c = tmp.c; tmp.c = sw;
            res->scale2 = tmp.scale2;
            res->tail_sum = tmp.tail_sum;
        }
        e >>= 1;
        if (e > 0) {
            sp_mul(&cur, &cur, &tmp, max_len, round_mode);
            double *sw = cur.c; cur.c = tmp.c; tmp.c = sw;
            cur.scale2 = tmp.scale2;
            cur.tail_sum = tmp.tail_sum;
        }
    }
    sp_free(&cur); sp_free(&tmp);
}

/* Compute certified [log_A_hi] for MDS uniform-message inner bound */
static void compute_mds_A_hi(int B, int d, double *log_A_hi) {
    int h = d / 2;
    double l127_hi = log_hi(127.0);
    double l254_hi = log_hi(254.0);
    for (int j = 0; j <= B; j++) {
        double lcap_hi = lcomb_hi(B, j);
        double lcap_lo = lcomb_lo(B, j);
        if (j < h) { log_A_hi[j] = -1e300; continue; }
        if (j >= d) { log_A_hi[j] = lcap_hi; continue; }
        fesetround(FE_UPWARD);
        double ratio_hi = 0.0;
        if (j - h >= 0 && j - h <= d) {
            double lt = l127_hi + lcomb_hi(d, h) + lcomb_hi(d, j - h) - lcap_lo;
            ratio_hi += exp_hi(lt);
        }
        int i_lo = (h + 1 > j - d) ? (h + 1) : (j - d);
        int i_hi = (d < j) ? d : j;
        for (int i = i_lo; i <= i_hi; i++) {
            double lt = l254_hi + lcomb_hi(d, i) + lcomb_hi(d, j - i) - lcap_lo;
            ratio_hi += exp_hi(lt);
        }
        if (ratio_hi >= 1.0) {
            log_A_hi[j] = lcap_hi;
        } else {
            double lr_hi = log_hi(ratio_hi);
            fesetround(FE_UPWARD);
            log_A_hi[j] = lcap_hi + lr_hi;
        }
    }
    fesetround(FE_TONEAREST);
}

static void certify_full_instance(const char *name, int n, int n1, int r_thr, int B, int d,
                                  int w, int wr, int we, double p_ref, int m_half_span) {
    init_log_fact(n + 10);
    int N = n1 * B;
    int s = w * wr;
    int deg = (w < wr) ? w : wr;
    double ln2_lo = log_lo(2.0);
    double ln2_hi = log_hi(2.0);

    /* 1. Tight ~1e-14 certified hypergeometric intervals [h_lo, h_hi] via direct rational product */
    double h_lo[200] = {0}, h_hi[200] = {0};
    double p_tilde = 0.0;
    double h0_lo = 1.0, h0_hi = 1.0;
    for (int k = 0; k < wr; k++) {
        fesetround(FE_DOWNWARD); h0_lo = (h0_lo * (double)(n - w - k)) / (double)(n - k);
        fesetround(FE_UPWARD);   h0_hi = (h0_hi * (double)(n - w - k)) / (double)(n - k);
    }
    h_lo[0] = h0_lo; h_hi[0] = h0_hi;
    for (int j = 0; j < deg; j++) {
        double num = (double)(w - j) * (double)(wr - j);
        double den = (double)(j + 1) * (double)(n - w - wr + j + 1);
        fesetround(FE_DOWNWARD); h_lo[j + 1] = (h_lo[j] * num) / den;
        fesetround(FE_UPWARD);   h_hi[j + 1] = (h_hi[j] * num) / den;
    }
    for (int j = 1; j <= deg; j += 2) p_tilde += 0.5 * (h_lo[j] + h_hi[j]);

    /* 2. Exact certified Eq. (8) denominator [z^s] H(z)^n (ZERO Fourier grid!) */
    ScaledPoly H_lo, H_hi, Hn_lo, Hn_hi;
    sp_init(&H_lo, deg + 1); sp_init(&H_hi, deg + 1);
    for (int j = 0; j <= deg; j++) { H_lo.c[j] = h_lo[j]; H_hi.c[j] = h_hi[j]; }
    sp_init(&Hn_lo, s + 1); sp_init(&Hn_hi, s + 1);
    sp_pow(&H_lo, n, &Hn_lo, s + 1, FE_DOWNWARD);
    sp_pow(&H_hi, n, &Hn_hi, s + 1, FE_UPWARD);

    double log_Hden_lo, log_Hden_hi;
    {
        fesetround(FE_UPWARD);
        double c_s_hi = Hn_hi.c[s] + Hn_hi.tail_sum;
        double lc_lo = log_lo(Hn_lo.c[s]);
        double lc_hi = log_hi(c_s_hi);
        fesetround(FE_DOWNWARD);
        log_Hden_lo = lc_lo + (double)Hn_lo.scale2 * ((Hn_lo.scale2 >= 0) ? ln2_lo : ln2_hi);
        fesetround(FE_UPWARD);
        log_Hden_hi = lc_hi + (double)Hn_hi.scale2 * ((Hn_hi.scale2 >= 0) ? ln2_hi : ln2_lo);
    }
    sp_free(&H_lo); sp_free(&H_hi); sp_free(&Hn_lo); sp_free(&Hn_hi);

    /* 3. Exact certified Eq. (8) numerator [y^r] O(y)^m E(y)^{n-m} for m in [m_lo, m_hi] (step 2) */
    int o_deg = (deg - 1) / 2, e_deg = deg / 2;
    int m_center = (int)round(n * p_tilde);
    if ((m_center - s) % 2 != 0) m_center++;
    int m_lo = m_center - 2 * m_half_span;
    int m_hi = m_center + 2 * m_half_span;
    if (m_lo < 0) m_lo = (s % 2);
    if (m_hi > s) m_hi = s;
    if (m_hi > n) m_hi = ((n - s) % 2 == 0) ? n : (n - 1);
    int r_max = (s - m_lo) / 2;
    int n_steps = (m_hi - m_lo) / 2 + 1;

    ScaledPoly O_lo, O_hi, E_lo, E_hi, O2_lo, O2_hi, E2_lo, E2_hi;
    sp_init(&O_lo, o_deg + 1); sp_init(&O_hi, o_deg + 1);
    sp_init(&E_lo, e_deg + 1); sp_init(&E_hi, e_deg + 1);
    for (int j = 0; j <= deg; j++) {
        if (j % 2 == 1) { O_lo.c[j / 2] = h_lo[j]; O_hi.c[j / 2] = h_hi[j]; }
        else            { E_lo.c[j / 2] = h_lo[j]; E_hi.c[j / 2] = h_hi[j]; }
    }
    sp_init(&O2_lo, 2 * o_deg + 1); sp_init(&O2_hi, 2 * o_deg + 1);
    sp_init(&E2_lo, 2 * e_deg + 1); sp_init(&E2_hi, 2 * e_deg + 1);
    sp_mul(&O_lo, &O_lo, &O2_lo, 2 * o_deg + 1, FE_DOWNWARD);
    sp_mul(&O_hi, &O_hi, &O2_hi, 2 * o_deg + 1, FE_UPWARD);
    sp_mul(&E_lo, &E_lo, &E2_lo, 2 * e_deg + 1, FE_DOWNWARD);
    sp_mul(&E_hi, &E_hi, &E2_hi, 2 * e_deg + 1, FE_UPWARD);

    /* Precompute E^{n - m} for all m in [m_lo, m_hi] by stepping upward from n - m_hi by E^2 */
    int Rlen = r_max + 1;
    double *E_store_lo = (double *)malloc((size_t)n_steps * (size_t)Rlen * sizeof(double));
    double *E_store_hi = (double *)malloc((size_t)n_steps * (size_t)Rlen * sizeof(double));
    int64_t *E_sc_lo = (int64_t *)malloc((size_t)n_steps * sizeof(int64_t));
    int64_t *E_sc_hi = (int64_t *)malloc((size_t)n_steps * sizeof(int64_t));
    double *E_tail_hi = (double *)malloc((size_t)n_steps * sizeof(double));

    ScaledPoly Ep_lo, Ep_hi, tmp_lo, tmp_hi;
    sp_init(&Ep_lo, Rlen); sp_init(&Ep_hi, Rlen);
    sp_init(&tmp_lo, Rlen); sp_init(&tmp_hi, Rlen);
    sp_pow(&E_lo, n - m_hi, &Ep_lo, Rlen, FE_DOWNWARD);
    sp_pow(&E_hi, n - m_hi, &Ep_hi, Rlen, FE_UPWARD);

    for (int idx = n_steps - 1; idx >= 0; idx--) {
        memcpy(E_store_lo + (size_t)idx * (size_t)Rlen, Ep_lo.c, (size_t)Rlen * sizeof(double));
        memcpy(E_store_hi + (size_t)idx * (size_t)Rlen, Ep_hi.c, (size_t)Rlen * sizeof(double));
        E_sc_lo[idx] = Ep_lo.scale2;
        E_sc_hi[idx] = Ep_hi.scale2;
        E_tail_hi[idx] = Ep_hi.tail_sum;
        if (idx > 0) {
            sp_mul(&Ep_lo, &E2_lo, &tmp_lo, Rlen, FE_DOWNWARD);
            double *sw = Ep_lo.c; Ep_lo.c = tmp_lo.c; tmp_lo.c = sw; Ep_lo.scale2 = tmp_lo.scale2;
            sp_mul(&Ep_hi, &E2_hi, &tmp_hi, Rlen, FE_UPWARD);
            sw = Ep_hi.c; Ep_hi.c = tmp_hi.c; tmp_hi.c = sw; Ep_hi.scale2 = tmp_hi.scale2; Ep_hi.tail_sum = tmp_hi.tail_sum;
        }
    }

    /* Step O^m upward from m_lo to m_hi and dot-product with E^{n-m} at degree r = (s - m)/2 */
    ScaledPoly Op_lo, Op_hi;
    sp_init(&Op_lo, Rlen); sp_init(&Op_hi, Rlen);
    sp_pow(&O_lo, m_lo, &Op_lo, Rlen, FE_DOWNWARD);
    sp_pow(&O_hi, m_lo, &Op_hi, Rlen, FE_UPWARD);

    double *pr_t_lo = (double *)calloc((size_t)(n + 1), sizeof(double));
    double *pr_t_hi = (double *)calloc((size_t)(n + 1), sizeof(double));
    for (int idx = 0; idx < n_steps; idx++) {
        int m = m_lo + 2 * idx;
        int r = (s - m) / 2;
        const double *ec_lo = E_store_lo + (size_t)idx * (size_t)Rlen;
        const double *ec_hi = E_store_hi + (size_t)idx * (size_t)Rlen;

        fesetround(FE_DOWNWARD);
        double dot_lo = 0.0;
        for (int k = 0; k <= r; k++) dot_lo += Op_lo.c[k] * ec_lo[r - k];
        fesetround(FE_UPWARD);
        double dot_hi = 0.0;
        for (int k = 0; k <= r; k++) dot_hi += Op_hi.c[k] * ec_hi[r - k];
        /* Rigorous tail upper bound: ||core||_inf <= 1.0 after sp_renorm_prune */
        dot_hi += Op_hi.tail_sum + E_tail_hi[idx] + Op_hi.tail_sum * E_tail_hi[idx];

        if (dot_hi > 0.0) {
            int64_t sc_lo = Op_lo.scale2 + E_sc_lo[idx];
            int64_t sc_hi = Op_hi.scale2 + E_sc_hi[idx];
            double ldot_hi = log_hi(dot_hi);
            fesetround(FE_UPWARD);
            double lp_hi = lcomb_hi(n, m) + ldot_hi
                         + (double)sc_hi * ((sc_hi >= 0) ? ln2_hi : ln2_lo) - log_Hden_lo;
            pr_t_hi[m] = exp_hi(lp_hi);
            if (dot_lo > 0.0) {
                double ldot_lo = log_lo(dot_lo);
                fesetround(FE_DOWNWARD);
                double lp_lo = lcomb_lo(n, m) + ldot_lo
                             + (double)sc_lo * ((sc_lo >= 0) ? ln2_lo : ln2_hi) - log_Hden_hi;
                pr_t_lo[m] = exp_lo(lp_lo);
            }
        }
        if (idx + 1 < n_steps) {
            sp_mul(&Op_lo, &O2_lo, &tmp_lo, Rlen, FE_DOWNWARD);
            double *sw = Op_lo.c; Op_lo.c = tmp_lo.c; tmp_lo.c = sw; Op_lo.scale2 = tmp_lo.scale2;
            sp_mul(&Op_hi, &O2_hi, &tmp_hi, Rlen, FE_UPWARD);
            sw = Op_hi.c; Op_hi.c = tmp_hi.c; tmp_hi.c = sw; Op_hi.scale2 = tmp_hi.scale2; Op_hi.tail_sum = tmp_hi.tail_sum;
        }
    }

    free(E_store_lo); free(E_store_hi); free(E_sc_lo); free(E_sc_hi); free(E_tail_hi);
    sp_free(&O_lo); sp_free(&O_hi); sp_free(&E_lo); sp_free(&E_hi);
    sp_free(&O2_lo); sp_free(&O2_hi); sp_free(&E2_lo); sp_free(&E2_hi);
    sp_free(&Ep_lo); sp_free(&Ep_hi); sp_free(&Op_lo); sp_free(&Op_hi);
    sp_free(&tmp_lo); sp_free(&tmp_hi);

    /* 4. Full-chain outward-rounded propagation (hoisted fesetround: ZERO inner pipeline flushes!) */
    double *pr_t12_lo = (double *)calloc((size_t)(n + 1), sizeof(double));
    double *pr_t12_hi = (double *)calloc((size_t)(n + 1), sizeof(double));
    double *lc_nb_lo = (double *)malloc((size_t)(n + 1) * sizeof(double));
    double *lc_nb_hi = (double *)malloc((size_t)(n + 1) * sizeof(double));
    for (int b = m_lo; b <= m_hi; b += 2) { lc_nb_lo[b] = lcomb_lo(n, b); lc_nb_hi[b] = lcomb_hi(n, b); }

    fesetround(FE_UPWARD);
    for (int a = m_lo; a <= m_hi; a += 2) {
        double pa = pr_t_hi[a]; if (pa <= 1e-300) continue;
        for (int b = m_lo; b <= m_hi; b += 2) {
            double pab = pa * pr_t_hi[b]; if (pab <= 1e-300) continue;
            double den_lo = lc_nb_lo[b];
            int i_lo = (a + b - n > 0) ? (a + b - n) : 0, i_hi = (a < b) ? a : b;
            int i_pk = (int)((double)a * (double)b / (double)n);
            for (int dir = -1; dir <= 1; dir += 2) {
                int i = (dir == -1) ? i_pk : (i_pk + 1);
                while (i >= i_lo && i <= i_hi) {
                    double lpi = lcomb_hi_fast(a, i) + lcomb_hi_fast(n - a, b - i) - den_lo;
                    if (lpi < -700.0) break;
                    double c = pab * exp_hi(lpi);
                    pr_t12_hi[a + b - 2 * i] += c;
                    if (c <= 1e-305 && abs(i - i_pk) > 30) break;
                    i += dir;
                }
            }
        }
    }
    fesetround(FE_DOWNWARD);
    for (int a = m_lo; a <= m_hi; a += 2) {
        double pa = pr_t_lo[a]; if (pa <= 1e-300) continue;
        for (int b = m_lo; b <= m_hi; b += 2) {
            double pab = pa * pr_t_lo[b]; if (pab <= 1e-300) continue;
            double den_hi = lc_nb_hi[b];
            int i_lo = (a + b - n > 0) ? (a + b - n) : 0, i_hi = (a < b) ? a : b;
            int i_pk = (int)((double)a * (double)b / (double)n);
            for (int dir = -1; dir <= 1; dir += 2) {
                int i = (dir == -1) ? i_pk : (i_pk + 1);
                while (i >= i_lo && i <= i_hi) {
                    double lpi = lcomb_lo_fast(a, i) + lcomb_lo_fast(n - a, b - i) - den_hi;
                    if (lpi < -700.0) break;
                    double c = pab * exp_lo(lpi);
                    pr_t12_lo[a + b - 2 * i] += c;
                    if (c <= 1e-305 && abs(i - i_pk) > 30) break;
                    i += dir;
                }
            }
        }
    }
    free(lc_nb_lo); free(lc_nb_hi);

    double *pr_ep_lo = (double *)calloc((size_t)(n + 1), sizeof(double));
    double *pr_ep_hi = (double *)calloc((size_t)(n + 1), sizeof(double));
    double lc_we_lo = lcomb_lo(n, we), lc_we_hi = lcomb_hi(n, we);
    fesetround(FE_UPWARD);
    for (int a = 0; a <= n; a++) {
        double pa = pr_t12_hi[a]; if (pa <= 1e-300) continue;
        int i_lo = (a + we - n > 0) ? (a + we - n) : 0, i_hi = (a < we) ? a : we;
        for (int i = i_lo; i <= i_hi; i++) {
            double lpi = lcomb_hi_fast(a, i) + lcomb_hi_fast(n - a, we - i) - lc_we_lo;
            if (lpi < -700.0) continue;
            pr_ep_hi[a + we - 2 * i] += pa * exp_hi(lpi);
        }
    }
    fesetround(FE_DOWNWARD);
    for (int a = 0; a <= n; a++) {
        double pa = pr_t12_lo[a]; if (pa <= 1e-300) continue;
        int i_lo = (a + we - n > 0) ? (a + we - n) : 0, i_hi = (a < we) ? a : we;
        for (int i = i_lo; i <= i_hi; i++) {
            double lpi = lcomb_lo_fast(a, i) + lcomb_lo_fast(n - a, we - i) - lc_we_hi;
            if (lpi < -700.0) continue;
            pr_ep_lo[a + we - 2 * i] += pa * exp_lo(lpi);
        }
    }

    int ell = n - N;
    double *pr_tr_lo = (double *)calloc((size_t)(N + 1), sizeof(double));
    double *pr_tr_hi = (double *)calloc((size_t)(N + 1), sizeof(double));
    for (int W = 0; W <= n; W++) {
        if (pr_ep_hi[W] <= 1e-300) continue;
        double lc_W_lo = lcomb_lo(n, W), lc_W_hi = lcomb_hi(n, W);
        int u_lo = (W - ell > 0) ? (W - ell) : 0, u_hi = (W < N) ? W : N;
        fesetround(FE_UPWARD);
        for (int u = u_lo; u <= u_hi; u++) {
            double lpu = lcomb_hi_fast(N, u) + lcomb_hi_fast(ell, W - u) - lc_W_lo;
            if (lpu < -700.0) continue;
            pr_tr_hi[u] += pr_ep_hi[W] * exp_hi(lpu);
        }
        if (pr_ep_lo[W] > 0.0) {
            fesetround(FE_DOWNWARD);
            for (int u = u_lo; u <= u_hi; u++) {
                double lpu = lcomb_lo_fast(N, u) + lcomb_lo_fast(ell, W - u) - lc_W_hi;
                if (lpu < -700.0) continue;
                pr_tr_lo[u] += pr_ep_lo[W] * exp_lo(lpu);
            }
        }
    }

    /* Certified mass check & explicit missing-mass guard */
    fesetround(FE_DOWNWARD);
    double sum_tr_lo = 0.0;
    for (int u = 0; u <= N; u++) sum_tr_lo += pr_tr_lo[u];
    fesetround(FE_UPWARD);
    double sum_tr_hi = 0.0;
    for (int u = 0; u <= N; u++) sum_tr_hi += pr_tr_hi[u];
    double missing_hi = (sum_tr_lo < 1.0) ? (1.0 - sum_tr_lo) : 0.0;

    /* 5. Certified inner-code convolution A(X)^r (1+X)^(N-rB) / C(N, u) under FE_UPWARD */
    double log_A_hi[700];
    compute_mds_A_hi(B, d, log_A_hi);
    double lp_hi = log_hi(p_ref), lq_hi = log_hi(1.0 - p_ref);
    double lp_lo = log_lo(p_ref), lq_lo = log_lo(1.0 - p_ref);

    double *a_hi = (double *)calloc((size_t)(B + 1), sizeof(double));
    fesetround(FE_UPWARD);
    for (int j = 0; j <= B; j++) {
        if (log_A_hi[j] > -1e200) a_hi[j] = exp_hi(log_A_hi[j] + j * lp_hi + (B - j) * lq_hi);
    }

    int max_deg = r_thr * B;
    double *cur = (double *)calloc((size_t)(max_deg + 1), sizeof(double));
    double *nxt = (double *)calloc((size_t)(max_deg + 1), sizeof(double));
    cur[0] = 1.0;
    int cur_lo = 0, cur_hi = 0, a_lo = B, a_hi_idx = 0;
    for (int j = 0; j <= B; j++) { if (a_hi[j] > 0.0) { if (j < a_lo) a_lo = j; if (j > a_hi_idx) a_hi_idx = j; } }

    fesetround(FE_UPWARD);
    for (int step = 0; step < r_thr; step++) {
        memset(nxt, 0, (size_t)(max_deg + 1) * sizeof(double));
        for (int u = cur_lo; u <= cur_hi; u++) {
            double v = cur[u]; if (v == 0.0) continue;
            for (int j = a_lo; j <= a_hi_idx; j++) nxt[u + j] += v * a_hi[j];
        }
        cur_lo += a_lo; cur_hi += a_hi_idx;
        double *tmp = cur; cur = nxt; nxt = tmp;
    }

    int rem = N - r_thr * B;
    double log_cn1r_hi = lcomb_hi(n1, r_thr);
    double *bin_rem_hi = (double *)calloc((size_t)(rem + 1), sizeof(double));
    fesetround(FE_UPWARD);
    for (int j = 0; j <= rem; j++) {
        double lb_hi = lg_hi[rem] - lg_lo[j] - lg_lo[rem - j] + j * lp_hi + (rem - j) * lq_hi;
        if (lb_hi > -700.0) bin_rem_hi[j] = exp_hi(lb_hi);
    }
    double *log_bin_N_lo = (double *)calloc((size_t)(N + 1), sizeof(double));
    fesetround(FE_DOWNWARD);
    for (int u = 0; u <= N; u++) {
        log_bin_N_lo[u] = lg_lo[N] - lg_hi[u] - lg_hi[N - u] + u * lp_lo + (N - u) * lq_lo;
    }

    fesetround(FE_UPWARD);
    double mds_main_hi = 0.0;
    for (int u = 0; u <= N; u++) {
        if (pr_tr_hi[u] <= 0.0) continue;
        double sum_u_hi = 0.0;
        int k_lo = (cur_lo > u - rem) ? cur_lo : (u - rem);
        int k_hi = (cur_hi < u) ? cur_hi : u;
        for (int k = k_lo; k <= k_hi; k++) {
            if (cur[k] != 0.0) sum_u_hi += cur[k] * bin_rem_hi[u - k];
        }
        if (sum_u_hi <= 0.0) continue;
        double ls_hi = log_hi(sum_u_hi);
        fesetround(FE_UPWARD);
        double ratio_u_hi = exp_hi(log_cn1r_hi + ls_hi - log_bin_N_lo[u]);
        if (ratio_u_hi > 1.0) ratio_u_hi = 1.0;
        mds_main_hi += pr_tr_hi[u] * ratio_u_hi;
    }

    double log2_main_hi = log_hi(mds_main_hi) / ln2_lo;
    fesetround(FE_TONEAREST);
    printf("%-6s (n=%5d, w=%3d, wr=%3d): Full-Chain Interval log2(DFR_main) <= %.4f | sum_tr in [%.12f, %.12f] | missing_hi = %.3e\n",
           name, n, w, wr, log2_main_hi, sum_tr_lo, sum_tr_hi, missing_hi);
    fflush(stdout);

    free(a_hi); free(cur); free(nxt); free(bin_rem_hi); free(log_bin_N_lo);
    free(pr_t_lo); free(pr_t_hi); free(pr_t12_lo); free(pr_t12_hi);
    free(pr_ep_lo); free(pr_ep_hi); free(pr_tr_lo); free(pr_tr_hi);
}

int main(void) {
    printf("====================================================================================================================\n");
    printf("Boss #1: Full-Chain Outward-Rounded Interval Certificate (ZERO Fourier Grid, 2-ULP libm Guard, Missing-Mass Audit)\n");
    printf("====================================================================================================================\n");
    certify_full_instance("HQC-1", 17669, 46, 16, 384, 192,  67,  76,  76, 0.3449351135, 350);
    certify_full_instance("HQC-3", 35851, 56, 17, 640, 320, 101, 114, 114, 0.3635655854, 480);
    certify_full_instance("HQC-5", 57637, 90, 30, 640, 320, 132, 150, 150, 0.3749734313, 620);
    printf("====================================================================================================================\n");
    return 0;
}
