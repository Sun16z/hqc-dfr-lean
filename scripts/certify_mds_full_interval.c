/*
 * Boss #1 (Red-Team Hardened v2): Full-Chain Outward-Rounded Interval Certificate for
 *          NIST HQC v5.1 (2026-10-12) Model 2 MDS Uniform-Message DFR Upper Bound.
 *
 * Fixes all red-team P0 findings (P0-03, P0-04, P0-05, P0-06, P0-07):
 *   1. ZERO Fourier grid / cos / atan2 cancellation: computes Eq. (8) denominator [z^s] H(z)^n
 *      and numerator [y^r] O(y)^m E(y)^{n-m} via 100% nonnegative polynomial convolution
 *      in the truncated ring R_{>=0}[X]/(X^L) with exact power-of-2 ldexp() rescaling
 *      (with directed rounding active before ldexp() to guard subnormals) and rigorous
 *      truncated-ring L1 tail_sum tracking.
 *   2. Exact Chernoff generating-function bound for omitted m-window tails outside [m_lo, m_hi]:
 *        Pr(M >= b | S = s) <= G(z, t)^n / (z^s t^b D_s)   (z > 0, t > 1)
 *        Pr(M <= a | S = s) <= G(z, t)^n / (z^s t^a D_s)   (z > 0, 0 < t < 1)
 *      where G(z, t) = sum_j h_j z^j t^{j mod 2} and D_s = [z^s] H(z)^n.
 *      Separates true omitted probability mass from interval width.
 *   3. Zero silent truncation across ALL stages:
 *      - Stages 4a/4b/4c (pr_t12, pr_ep, pr_tr): every skipped or hypergeometric-tail term
 *        is rigorously upper-bounded (using exact algebraic unimodality for hypergeometric
 *        early exits) and accumulated into eps_chain_hi.
 *      - Stage 5 (inner-code convolution): replaces the old lb_hi > -700 cutoff with exact
 *        log-space log_bin_rem_hi[j] for ALL j = 0..rem and log-sum-exp with explicit tail
 *        envelope n_small * exp_hi(-40.0), so ZERO positive terms are dropped.
 *   4. True certified total DFR upper bound:
 *        dfr_total_hi = mds_main_hi + eps_chain_hi   (under FE_UPWARD)
 *      with corrected negative-numerator log2 division (log_hi(dfr_total_hi) / ln2_hi),
 *      upward-rounded decimal ceiling (%.4f under FE_UPWARD / ceil) AND exact IEEE-754 hex (%a).
 *
 * Scope note on elementary functions:
 *   This self-contained C program uses IEEE-754 directed rounding (FE_UPWARD/FE_DOWNWARD) for
 *   all arithmetic and conservative 2-ULP nextafter() envelopes around libm log()/exp().
 *   When libmpfr is installed, swapping log_hi/log_lo/exp_hi/exp_lo to MPFR yields a formal
 *   correctly-rounded certificate without algorithmic changes.
 *
 * Compile (pure-C fallback with FE_TONEAREST-guarded 2-ULP libm envelopes):
 *   clang -O3 -Wall -Wextra -frounding-math scripts/certify_mds_full_interval.c -lm -o scripts/certify_mds_full_interval
 * Compile (formal 128-bit correctly-rounded MPFR mode):
 *   clang -O3 -Wall -Wextra -frounding-math -DUSE_MPFR scripts/certify_mds_full_interval.c -lmpfr -lgmp -lm -o scripts/certify_mds_full_interval
 */

#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>
#include <float.h>
#include <fenv.h>
#include <assert.h>

#pragma STDC FENV_ACCESS ON

#ifdef USE_MPFR
#include <mpfr.h>
/* Correctly-rounded 53-bit IEEE-754 MPFR transcendental bounds (zero per-call malloc/free) */
static mpfr_t g_mx, g_mr;
static void mpfr_scratch_init(void) { mpfr_init2(g_mx, 53); mpfr_init2(g_mr, 53); }
static void mpfr_scratch_clear(void) { mpfr_clear(g_mx); mpfr_clear(g_mr); }

static inline double log_hi(double x) {
    mpfr_set_d(g_mx, x, MPFR_RNDN);
    mpfr_log(g_mr, g_mx, MPFR_RNDU);
    return mpfr_get_d(g_mr, MPFR_RNDU);
}
static inline double log_lo(double x) {
    mpfr_set_d(g_mx, x, MPFR_RNDN);
    mpfr_log(g_mr, g_mx, MPFR_RNDD);
    return mpfr_get_d(g_mr, MPFR_RNDD);
}
static inline double exp_hi(double x) {
    if (x < -745.0) return nextafter(0.0, INFINITY);
    mpfr_set_d(g_mx, x, MPFR_RNDN);
    mpfr_exp(g_mr, g_mx, MPFR_RNDU);
    double r = mpfr_get_d(g_mr, MPFR_RNDU);
    return (r > 0.0) ? r : nextafter(0.0, INFINITY);
}
#else
/*
 * Pure-C fallback: temporarily switches to FE_TONEAREST around libm log()/exp() so
 * glibc / libsystem_m polynomials always execute in their designed rounding mode,
 * then applies conservative 2-ULP nextafter() envelopes and restores the caller mode.
 */
static inline double log_hi(double x) {
    int prev = fegetround();
    if (prev != FE_TONEAREST) fesetround(FE_TONEAREST);
    double v = log(x);
    if (prev != FE_TONEAREST) fesetround(prev);
    return nextafter(nextafter(v, INFINITY), INFINITY);
}
static inline double log_lo(double x) {
    int prev = fegetround();
    if (prev != FE_TONEAREST) fesetround(FE_TONEAREST);
    double v = log(x);
    if (prev != FE_TONEAREST) fesetround(prev);
    return nextafter(nextafter(v, -INFINITY), -INFINITY);
}
static inline double exp_hi(double x) {
    if (x < -745.0) return nextafter(0.0, INFINITY);
    int prev = fegetround();
    if (prev != FE_TONEAREST) fesetround(FE_TONEAREST);
    double v = exp(x);
    if (prev != FE_TONEAREST) fesetround(prev);
    return nextafter(nextafter(v, INFINITY), INFINITY);
}
#endif

/* (Stage 4a uses exact integer-ratio hypergeometric recurrence under FE_UPWARD) */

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

/*
 * Nonnegative truncated polynomial in R_{>=0}[X]/(X^len), scaled by exact power of 2:
 *   P(x) = 2^(scale2) * (sum_{i=0}^{len-1} c[i] x^i + tail(x))  mod x^len,
 * where ||tail||_1 <= tail_sum in R_{>=0}[X]/(X^len) (0 for FE_DOWNWARD; tracked for FE_UPWARD).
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
    fesetround(round_mode);
    if (e != 0) {
        for (int i = 0; i < p->len; i++) {
            if (p->c[i] != 0.0) p->c[i] = ldexp(p->c[i], -e);
        }
        if (p->tail_sum != 0.0) p->tail_sum = ldexp(p->tail_sum, -e);
        p->scale2 += e;
    }
    /* Rigorous truncated-ring pruning at 1e-35 */
    const double thresh = 1e-35;
    if (round_mode == FE_UPWARD) {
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

/* Exact directed-rounded nonnegative convolution in R_{>=0}[X]/(X^{out_len}) */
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

/* Binary exponentiation: res = base^exp in R_{>=0}[X]/(X^{max_len}) under round_mode */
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

/*
 * Rigorous Chernoff generating-function tail bound for Eq. (8):
 *   If is_upper == 1: upper bound on Pr(M >= m_thr | S = s) using z > 0, t > 1.
 *   If is_upper == 0: upper bound on Pr(M <= m_thr | S = s) using z > 0, 0 < t < 1.
 * Inequality holds for ANY exact positive doubles z, t satisfying the t-sign condition.
 */
static double chernoff_m_tail_hi(int n, int s, int deg, const double *h_hi,
                                 double log_Hden_lo, int m_thr, int is_upper) {
    /* Step 1: Uncertified 2D Newton search in FE_TONEAREST to find near-optimal (alpha, beta) */
    fesetround(FE_TONEAREST);
    double alpha = 0.0, beta = is_upper ? 0.2 : -0.2;
    for (int iter = 0; iter < 40; iter++) {
        double G = 0.0, E1 = 0.0, E2 = 0.0, E11 = 0.0, E12 = 0.0, E22 = 0.0;
        for (int j = 0; j <= deg; j++) {
            double hj = h_hi[j];
            if (hj <= 0.0) continue;
            int odd = j & 1;
            double w = hj * exp((double)j * alpha + (double)odd * beta);
            G   += w;
            E1  += w * (double)j;
            E2  += w * (double)odd;
            E11 += w * (double)j * (double)j;
            E12 += w * (double)j * (double)odd;
            E22 += w * (double)odd;
        }
        double m1 = E1 / G, m2 = E2 / G;
        double g1 = (double)n * m1 - (double)s;
        double g2 = (double)n * m2 - (double)m_thr;
        if (fabs(g1) < 1e-8 && fabs(g2) < 1e-8) break;
        double h11 = (double)n * (E11 / G - m1 * m1);
        double h12 = (double)n * (E12 / G - m1 * m2);
        double h22 = (double)n * (E22 / G - m2 * m2);
        double det = h11 * h22 - h12 * h12;
        if (det <= 1e-30) break;
        double da = (h22 * g1 - h12 * g2) / det;
        double db = (-h12 * g1 + h11 * g2) / det;
        if (da > 1.0) da = 1.0; if (da < -1.0) da = -1.0;
        if (db > 1.0) db = 1.0; if (db < -1.0) db = -1.0;
        alpha -= da;
        beta  -= db;
    }

    double z = exp(alpha);
    double t = exp(beta);
    if (!(z > 0.0 && isfinite(z))) z = 1.0;
    if (is_upper && !(t > 1.0 && isfinite(t))) t = 1.5;
    if (!is_upper && !(t > 0.0 && t < 1.0)) t = 0.5;
    assert(z > 0.0);
    assert(is_upper ? (t > 1.0) : (t > 0.0 && t < 1.0));

    /* Step 2: 100% rigorous outward-rounded evaluation for exact constants (z, t) */
    fesetround(FE_UPWARD);
    double G_hi = 0.0;
    double zpow_hi = 1.0;
    for (int j = 0; j <= deg; j++) {
        if (h_hi[j] > 0.0) {
            double term = h_hi[j] * zpow_hi;
            if (j & 1) term *= t;
            G_hi += term;
        }
        zpow_hi *= z;
    }
    double lG_hi = log_hi(G_hi);
    double lz_lo = log_lo(z);
    double lt_lo = log_lo(t);

    fesetround(FE_DOWNWARD);
    double s_lz_lo = (double)s * lz_lo;
    double m_lt_lo = (double)m_thr * lt_lo;

    fesetround(FE_UPWARD);
    double log_bound_hi = (double)n * lG_hi - s_lz_lo - m_lt_lo - log_Hden_lo;
    return exp_hi(log_bound_hi);
}

/* Tie-term coefficient of Lemma 5.1.
 * Uniform message (default): each tying codeword costs 1/2, so 254/2 = 127.
 * -DWORST_MSG: for ANY fixed outer codeword byte c, block failure requires some
 * other dRM codeword at distance <= wt(e), so f_c(e) <= |S(e)| + |T(e)| pointwise;
 * the tie coefficient becomes 254. Since A^(c)_j <= A^wc_j for every c and all
 * generating-function coefficients are nonnegative, the resulting Model 2 bound
 * holds for every fixed message m (no MDS uniformity step needed). */
#ifdef WORST_MSG
#define TIE_COEFF 254.0
#else
#define TIE_COEFF 127.0
#endif

/* Compute certified [log_A_hi] for MDS inner bound (uniform or worst-case message) */
static void compute_mds_A_hi(int B, int d, double *log_A_hi) {
    int h = d / 2;
    double l127_hi = log_hi(TIE_COEFF);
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
                                  int w, int wr, int we, double p_ref, int m_half_span,
                                  int target_bits) {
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
    fesetround(FE_TONEAREST);
    for (int j = 1; j <= deg; j += 2) p_tilde += 0.5 * (h_lo[j] + h_hi[j]);

    /* 2. Exact certified Eq. (8) denominator lower bound log_Hden_lo <= ln([z^s] H(z)^n) */
    ScaledPoly H_lo, Hn_lo;
    sp_init(&H_lo, deg + 1);
    for (int j = 0; j <= deg; j++) H_lo.c[j] = h_lo[j];
    sp_init(&Hn_lo, s + 1);
    sp_pow(&H_lo, n, &Hn_lo, s + 1, FE_DOWNWARD);

    double log_Hden_lo;
    {
        assert(Hn_lo.c[s] > 0.0);
        double lc_lo = log_lo(Hn_lo.c[s]);
        fesetround(FE_DOWNWARD);
        log_Hden_lo = lc_lo + (double)Hn_lo.scale2 * ((Hn_lo.scale2 >= 0) ? ln2_lo : ln2_hi);
    }
    sp_free(&H_lo); sp_free(&Hn_lo);

    /* 3. Exact certified Eq. (8) numerator upper bound [y^r] O(y)^m E(y)^{n-m} for m in [m_lo, m_hi] */
    int o_deg = (deg - 1) / 2, e_deg = deg / 2;
    int m_center = (int)round(n * p_tilde);
    if ((m_center - s) % 2 != 0) m_center++;
    int m_lo = m_center - 2 * m_half_span;
    int m_hi = m_center + 2 * m_half_span;
    if (m_lo < (s % 2)) m_lo = (s % 2);
    if (m_hi > s) m_hi = s;
    if (m_hi > n) m_hi = ((n - s) % 2 == 0) ? n : (n - 1);
    int r_max = (s - m_lo) / 2;
    int n_steps = (m_hi - m_lo) / 2 + 1;

    /* 3a. Rigorous Chernoff upper bound on omitted m outside [m_lo, m_hi] */
    double eps_m_lo_hi = (m_lo >= 2) ? chernoff_m_tail_hi(n, s, deg, h_hi, log_Hden_lo, m_lo - 2, 0) : 0.0;
    double eps_m_hi_hi = (m_hi + 2 <= s && m_hi + 2 <= n)
                         ? chernoff_m_tail_hi(n, s, deg, h_hi, log_Hden_lo, m_hi + 2, 1) : 0.0;
    fesetround(FE_UPWARD);
    double eps_m_hi = eps_m_lo_hi + eps_m_hi_hi;

    ScaledPoly O_hi, E_hi, O2_hi, E2_hi;
    sp_init(&O_hi, o_deg + 1); sp_init(&E_hi, e_deg + 1);
    for (int j = 0; j <= deg; j++) {
        if (j % 2 == 1) O_hi.c[j / 2] = h_hi[j];
        else            E_hi.c[j / 2] = h_hi[j];
    }
    sp_init(&O2_hi, 2 * o_deg + 1); sp_init(&E2_hi, 2 * e_deg + 1);
    sp_mul(&O_hi, &O_hi, &O2_hi, 2 * o_deg + 1, FE_UPWARD);
    sp_mul(&E_hi, &E_hi, &E2_hi, 2 * e_deg + 1, FE_UPWARD);

    int Rlen = r_max + 1;
    double *E_store_hi = (double *)malloc((size_t)n_steps * (size_t)Rlen * sizeof(double));
    int64_t *E_sc_hi = (int64_t *)malloc((size_t)n_steps * sizeof(int64_t));
    double *E_tail_hi = (double *)malloc((size_t)n_steps * sizeof(double));

    ScaledPoly Ep_hi, tmp_hi;
    sp_init(&Ep_hi, Rlen); sp_init(&tmp_hi, Rlen);
    sp_pow(&E_hi, n - m_hi, &Ep_hi, Rlen, FE_UPWARD);

    for (int idx = n_steps - 1; idx >= 0; idx--) {
        memcpy(E_store_hi + (size_t)idx * (size_t)Rlen, Ep_hi.c, (size_t)Rlen * sizeof(double));
        E_sc_hi[idx] = Ep_hi.scale2;
        E_tail_hi[idx] = Ep_hi.tail_sum;
        if (idx > 0) {
            sp_mul(&Ep_hi, &E2_hi, &tmp_hi, Rlen, FE_UPWARD);
            double *sw = Ep_hi.c; Ep_hi.c = tmp_hi.c; tmp_hi.c = sw;
            Ep_hi.scale2 = tmp_hi.scale2;
            Ep_hi.tail_sum = tmp_hi.tail_sum;
        }
    }

    ScaledPoly Op_hi;
    sp_init(&Op_hi, Rlen);
    sp_pow(&O_hi, m_lo, &Op_hi, Rlen, FE_UPWARD);

    double *pr_t_hi = (double *)calloc((size_t)(n + 1), sizeof(double));
    for (int idx = 0; idx < n_steps; idx++) {
        int m = m_lo + 2 * idx;
        int r = (s - m) / 2;
        const double *ec_hi = E_store_hi + (size_t)idx * (size_t)Rlen;

        fesetround(FE_UPWARD);
        double dot_hi = 0.0;
        for (int k = 0; k <= r; k++) dot_hi += Op_hi.c[k] * ec_hi[r - k];
        /* Rigorous truncated-ring L1 tail envelope: ||core||_inf <= 1.0 after sp_renorm_prune */
        dot_hi += Op_hi.tail_sum + E_tail_hi[idx] + Op_hi.tail_sum * E_tail_hi[idx];

        if (dot_hi > 0.0) {
            int64_t sc_hi = Op_hi.scale2 + E_sc_hi[idx];
            double ldot_hi = log_hi(dot_hi);
            fesetround(FE_UPWARD);
            double lp_hi = lcomb_hi(n, m) + ldot_hi
                         + (double)sc_hi * ((sc_hi >= 0) ? ln2_hi : ln2_lo) - log_Hden_lo;
            pr_t_hi[m] = exp_hi(lp_hi);
        }
        if (idx + 1 < n_steps) {
            sp_mul(&Op_hi, &O2_hi, &tmp_hi, Rlen, FE_UPWARD);
            double *sw = Op_hi.c; Op_hi.c = tmp_hi.c; tmp_hi.c = sw;
            Op_hi.scale2 = tmp_hi.scale2;
            Op_hi.tail_sum = tmp_hi.tail_sum;
        }
    }

    free(E_store_hi); free(E_sc_hi); free(E_tail_hi);
    sp_free(&O_hi); sp_free(&E_hi); sp_free(&O2_hi); sp_free(&E2_hi);
    sp_free(&Ep_hi); sp_free(&Op_hi); sp_free(&tmp_hi);

    /* 4. Full-chain outward-rounded propagation with ZERO silent drops */
    double *pr_t12_hi = (double *)calloc((size_t)(n + 1), sizeof(double));
    double *lc_nb_lo = (double *)malloc((size_t)(n + 1) * sizeof(double));
    for (int b = m_lo; b <= m_hi; b += 2) lc_nb_lo[b] = lcomb_lo(n, b);

    fesetround(FE_UPWARD);
    double eps_t12_skip = 0.0;
    const double exp_m700_hi = exp_hi(-700.0);

    for (int a = m_lo; a <= m_hi; a += 2) {
        double pa = pr_t_hi[a];
        if (pa <= 1e-300) { eps_t12_skip += 2.0 * pa; continue; }
        for (int b = a; b <= m_hi; b += 2) {
            double mult = (b == a) ? 1.0 : 2.0;
            double pab = mult * (pa * pr_t_hi[b]);
            if (pab <= 1e-300) { eps_t12_skip += pab; continue; }
            double den_lo = lc_nb_lo[b];
            int i_lo = (a + b - n > 0) ? (a + b - n) : 0, i_hi = (a < b) ? a : b;
            int i_pk = (int)(((int64_t)(a + 1) * (int64_t)(b + 1)) / (int64_t)(n + 2));
            if (i_pk < i_lo) i_pk = i_lo;
            if (i_pk > i_hi) i_pk = i_hi;

            /* Single exp_hi() at peak i_pk, then exact integer-ratio recurrence under FE_UPWARD.
             * Since n <= 57637, all products num_i, den_i < 2^32 are exact in IEEE-754 double. */
            double lpk = lcomb_hi_fast(a, i_pk) + lcomb_hi_fast(n - a, b - i_pk) - den_lo;
            double pk_hi = (lpk < -700.0) ? exp_m700_hi : exp_hi(lpk);
            fesetround(FE_UPWARD);
            pr_t12_hi[a + b - 2 * i_pk] += pab * pk_hi;

            /* Right branch: i = i_pk + 1 .. i_hi */
            double p_cur = pk_hi;
            for (int i = i_pk; i < i_hi; i++) {
                int64_t num_i = (int64_t)(a - i) * (int64_t)(b - i);
                int64_t den_i = (int64_t)(i + 1) * (int64_t)(n - a - b + i + 1);
                p_cur = (p_cur * (double)num_i) / (double)den_i;
                if (p_cur <= 1e-300 && num_i <= den_i) {
                    int rem_cnt = i_hi - i;
                    eps_t12_skip += (double)rem_cnt * (pab * p_cur);
                    break;
                }
                pr_t12_hi[a + b - 2 * (i + 1)] += pab * p_cur;
            }

            /* Left branch: i = i_pk - 1 .. i_lo */
            p_cur = pk_hi;
            for (int i = i_pk; i > i_lo; i--) {
                int64_t num_i = (int64_t)i * (int64_t)(n - a - b + i);
                int64_t den_i = (int64_t)(a - i + 1) * (int64_t)(b - i + 1);
                p_cur = (p_cur * (double)num_i) / (double)den_i;
                if (p_cur <= 1e-300 && num_i <= den_i) {
                    int rem_cnt = i - i_lo;
                    eps_t12_skip += (double)rem_cnt * (pab * p_cur);
                    break;
                }
                pr_t12_hi[a + b - 2 * (i - 1)] += pab * p_cur;
            }
        }
    }
    free(lc_nb_lo);

    /* Stage 4b: add e (weight we) */
    double *pr_ep_hi = (double *)calloc((size_t)(n + 1), sizeof(double));
    double lc_we_lo = lcomb_lo(n, we);
    fesetround(FE_UPWARD);
    double eps_ep_skip = 0.0;
    for (int a = 0; a <= n; a++) {
        double pa = pr_t12_hi[a];
        if (pa <= 1e-300) { eps_ep_skip += pa; continue; }
        int i_lo = (a + we - n > 0) ? (a + we - n) : 0, i_hi = (a < we) ? a : we;
        for (int i = i_lo; i <= i_hi; i++) {
            double lpi = lcomb_hi_fast(a, i) + lcomb_hi_fast(n - a, we - i) - lc_we_lo;
            if (lpi < -700.0) { eps_ep_skip += pa * exp_m700_hi; continue; }
            pr_ep_hi[a + we - 2 * i] += pa * exp_hi(lpi);
        }
    }

    /* Stage 4c: truncate n -> N = n1 * B */
    int ell = n - N;
    double *pr_tr_hi = (double *)calloc((size_t)(N + 1), sizeof(double));
    fesetround(FE_UPWARD);
    double eps_tr_skip = 0.0;
    for (int W = 0; W <= n; W++) {
        double pw = pr_ep_hi[W];
        if (pw <= 1e-300) { eps_tr_skip += pw; continue; }
        double lc_W_lo = lcomb_lo(n, W);
        fesetround(FE_UPWARD);
        int u_lo = (W - ell > 0) ? (W - ell) : 0, u_hi = (W < N) ? W : N;
        for (int u = u_lo; u <= u_hi; u++) {
            double lpu = lcomb_hi_fast(N, u) + lcomb_hi_fast(ell, W - u) - lc_W_lo;
            if (lpu < -700.0) { eps_tr_skip += pw * exp_m700_hi; continue; }
            pr_tr_hi[u] += pw * exp_hi(lpu);
        }
    }

    /* Total certified omitted probability mass across the entire outer error-weight chain */
    fesetround(FE_UPWARD);
    double eps_chain_hi = 2.0 * eps_m_hi + eps_t12_skip + eps_ep_skip + eps_tr_skip;
    double sum_tr_hi = 0.0;
    for (int u = 0; u <= N; u++) sum_tr_hi += pr_tr_hi[u];
    assert(sum_tr_hi + eps_chain_hi >= 1.0);

    /* 5. Certified inner-code convolution A(X)^r (1+X)^(N-rB) / C(N, u) with ZERO silent truncation */
    double log_A_hi[700];
    compute_mds_A_hi(B, d, log_A_hi);
    double lp_hi = log_hi(p_ref), lq_hi = log_hi(1.0 - p_ref);
    double lp_lo = log_lo(p_ref), lq_lo = log_lo(1.0 - p_ref);

    double *a_hi = (double *)calloc((size_t)(B + 1), sizeof(double));
    fesetround(FE_UPWARD);
    for (int j = 0; j <= B; j++) {
        if (log_A_hi[j] > -1e200) a_hi[j] = exp_hi(log_A_hi[j] + (double)j * lp_hi + (double)(B - j) * lq_hi);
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

    /* Precompute log_cur_hi[k] (under FE_UPWARD, positive*positive >= DBL_TRUE_MIN, never 0) */
    double *log_cur_hi = (double *)malloc((size_t)(max_deg + 1) * sizeof(double));
    for (int k = 0; k <= max_deg; k++) log_cur_hi[k] = (cur[k] > 0.0) ? log_hi(cur[k]) : -1e300;

    /* Precompute log_bin_rem_hi[j] for ALL j = 0..rem (ZERO lb_hi > -700 cutoff!) */
    int rem = N - r_thr * B;
    double log_cn1r_hi = lcomb_hi(n1, r_thr);
    double *log_bin_rem_hi = (double *)malloc((size_t)(rem + 1) * sizeof(double));
    fesetround(FE_UPWARD);
    for (int j = 0; j <= rem; j++) {
        log_bin_rem_hi[j] = lg_hi[rem] - lg_lo[j] - lg_lo[rem - j]
                          + (double)j * lp_hi + (double)(rem - j) * lq_hi;
    }
    double *log_bin_N_lo = (double *)malloc((size_t)(N + 1) * sizeof(double));
    fesetround(FE_DOWNWARD);
    for (int u = 0; u <= N; u++) {
        log_bin_N_lo[u] = lg_lo[N] - lg_hi[u] - lg_hi[N - u]
                        + (double)u * lp_lo + (double)(N - u) * lq_lo;
    }

    /* Rigorous log-sum-exp inner-code bound for every u with pr_tr_hi[u] > 0 */
    const double exp_m40_hi = exp_hi(-40.0);
    fesetround(FE_UPWARD);
    double mds_main_hi = 0.0;
    for (int u = 0; u <= N; u++) {
        double pu = pr_tr_hi[u];
        if (pu <= 0.0) continue;
        int k_lo = (cur_lo > u - rem) ? cur_lo : (u - rem);
        int k_hi = (cur_hi < u) ? cur_hi : u;
        if (k_lo > k_hi) continue;

        double max_lt = -1e300;
        for (int k = k_lo; k <= k_hi; k++) {
            if (cur[k] == 0.0) continue;
            double lt = log_cur_hi[k] + log_bin_rem_hi[u - k];
            if (lt > max_lt) max_lt = lt;
        }
        if (max_lt <= -1e200) continue;

        double base_hi = log_cn1r_hi + max_lt - log_bin_N_lo[u];
        double ratio_u_hi;
        if (base_hi >= 0.0) {
            ratio_u_hi = 1.0;
        } else {
            double s_hi = 0.0;
            int n_small = 0;
            for (int k = k_lo; k <= k_hi; k++) {
                if (cur[k] == 0.0) continue;
                double diff = (log_cur_hi[k] + log_bin_rem_hi[u - k]) - max_lt;
                if (diff >= -40.0) s_hi += exp_hi(diff);
                else n_small++;
            }
            if (n_small > 0) s_hi += (double)n_small * exp_m40_hi;
            double ls_hi = log_hi(s_hi);
            fesetround(FE_UPWARD);
            double log_ratio_hi = base_hi + ls_hi;
            ratio_u_hi = (log_ratio_hi >= 0.0) ? 1.0 : exp_hi(log_ratio_hi);
            if (ratio_u_hi > 1.0) ratio_u_hi = 1.0;
        }
        mds_main_hi += pu * ratio_u_hi;
    }

    /* 6. Final certified total DFR upper bound: mds_main_hi + eps_chain_hi (FE_UPWARD) */
    fesetround(FE_UPWARD);
    double dfr_total_hi = mds_main_hi + eps_chain_hi;
    assert(isfinite(dfr_total_hi) && dfr_total_hi > 0.0);

    double ldfr_hi = log_hi(dfr_total_hi);
    fesetround(FE_UPWARD);
    /* P0-07 fix: for negative numerator, divide by ln2_hi to obtain a valid UPPER bound! */
    double log2_total_hi = (ldfr_hi < 0.0) ? (ldfr_hi / ln2_hi) : (ldfr_hi / ln2_lo);
    double log2_ceil4 = ceil(log2_total_hi * 10000.0) / 10000.0;
    assert(log2_ceil4 >= log2_total_hi);

    double lmain_hi = log_hi(mds_main_hi);
    fesetround(FE_UPWARD);
    double log2_main_hi = (lmain_hi < 0.0) ? (lmain_hi / ln2_hi) : (lmain_hi / ln2_lo);
    double log2_main_ceil4 = ceil(log2_main_hi * 10000.0) / 10000.0;
    assert(log2_main_ceil4 >= log2_main_hi);

    fesetround(FE_TONEAREST);
    printf("%-6s (n=%5d, w=%3d, wr=%3d, lambda=%d): log2(DFR_total) <= %.4f [hex %a]\n",
           name, n, w, wr, target_bits, log2_ceil4, log2_total_hi);
    printf("       DFR_main_hi=%.6e (log2<=%.4f) | eps_m_chernoff=%.3e | eps_chain_hi=%.3e | sum_tr_hi=%.12f\n",
           mds_main_hi, log2_main_ceil4, eps_m_hi, eps_chain_hi, sum_tr_hi);
    fflush(stdout);

    free(a_hi); free(cur); free(nxt); free(log_cur_hi); free(log_bin_rem_hi); free(log_bin_N_lo);
    free(pr_t_hi); free(pr_t12_hi); free(pr_ep_hi); free(pr_tr_hi);
}

int main(void) {
    /* P2-1 FTZ guard: verify gradual underflow under FE_UPWARD (fails if compiled with -ffast-math / FTZ) */
    fesetround(FE_UPWARD);
    volatile double tiny = DBL_TRUE_MIN;
    volatile double prod = tiny * tiny;
    assert(prod > 0.0);
    fesetround(FE_TONEAREST);
#ifdef USE_MPFR
    mpfr_scratch_init();
#endif

    printf("====================================================================================================================\n");
#ifdef USE_MPFR
    printf("Boss #1 (Red-Team Hardened v2.2, Correctly-Rounded MPFR Mode): Full-Chain Interval Certificate\n");
#else
    printf("Boss #1 (Red-Team Hardened v2.2, FE_TONEAREST-Guarded 2-ULP Fallback): Full-Chain Interval Certificate\n");
#endif
#ifdef WORST_MSG
    printf("MODE: WORST-CASE FIXED MESSAGE (tie coefficient 254; bound holds for every m)\n");
#else
    printf("MODE: UNIFORM MESSAGE (tie coefficient 127)\n");
#endif
    printf("====================================================================================================================\n");
    fflush(stdout);
    /* Note: HQC v5.1 Table 8 lists DFR target < 2^-127 for HQC-1 (security parameter lambda = 128) */
    certify_full_instance("HQC-1", 17669, 46, 16, 384, 192,  67,  76,  76, 0.3449351135,  520, 128);
    certify_full_instance("HQC-3", 35851, 56, 17, 640, 320, 101, 114, 114, 0.3635655854,  880, 192);
    certify_full_instance("HQC-5", 57637, 90, 30, 640, 320, 132, 150, 150, 0.3749734313, 1280, 256);
    printf("====================================================================================================================\n");
#ifdef USE_MPFR
    mpfr_scratch_clear();
#endif
    return 0;
}
