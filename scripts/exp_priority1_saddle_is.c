/*
 * Priority 1B (Round 5 ePrint-Ready Final):
 * Per-W Tilted Metropolis MCMC at W = 6454 (HQC-1) with:
 *  - Unbiased bounded-integer sampling & deterministic per-replicate PRNG seeding
 *  - Fail-fast slot completeness (has_key) & strict zero-duplicate assertion
 *  - Rao-Blackwellized 1-WHT exact uniform-message failure probability q_i(e_i) = 1 - 2^{-|H|}
 *  - Zero-inclusive log-link quasi-likelihood (Newton-IRLS with pivot check) for ALL THREE
 *    joint failure moments Q1, Q2, Q3 (eliminating zero-truncation selection bias!)
 *  - Cross-key Leave-One-Key-Out (LOO) Jackknife SEs alongside within-key MCMC replicate SEs
 *    (avoiding cross-key pseudo-replication in c1/c2/c3 and MGF uncertainty propagation)
 *  - Per-block marginal failure tracking sum_q_blk[46] for exact inhomogeneous independence
 *    baseline sum_{i<j} p_i p_j alongside homogeneous C(46,2) p_bar^2 in W in [6444, 6464]
 *  - 50,000-key empirical MGF using zero-inclusive c1 + 2,000-resample bootstrap 95% CI
 *    propagating cross-key Jackknife c1 uncertainty and empirical key-distribution uncertainty
 *  - Out-of-Sample Validation on 15 completely independent uniform random keys (separate seed!)
 *    with OOS LOO Jackknife SEs and window-aligned predictive R^2 over W in [6444, 6464]
 *
 * Compile: clang -O3 -Wall -Wextra scripts/exp_priority1_saddle_is.c -lm -o scripts/exp_priority1_saddle_is
 */

#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>

#define HQC_N      17669
#define HQC_N1     46
#define HQC_B      384
#define HQC_TRUNC  (HQC_N1 * HQC_B) /* 17664 */
#define HQC_W      67
#define HQC_WR     76
#define HQC_WE     76
#define WORDS      ((HQC_N + 63) / 64)
#define W_STAR     6454
#define W_MIN      6394
#define W_MAX      6514
#define W_SPAN     (W_MAX - W_MIN + 1)

typedef struct { uint64_t s[4]; } Rng;

static inline uint64_t splitmix64(uint64_t *x) {
    uint64_t z = (*x += 0x9e3779b97f4a7c15ULL);
    z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
    z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
    return z ^ (z >> 31);
}
static void rng_seed(Rng *r, uint64_t seed) {
    uint64_t x = seed;
    for (int i = 0; i < 4; i++) r->s[i] = splitmix64(&x);
}
static inline uint64_t rotl(uint64_t x, int k) { return (x << k) | (x >> (64 - k)); }
static inline uint64_t rng_next(Rng *r) {
    uint64_t res = rotl(r->s[1] * 5, 7) * 9;
    uint64_t t = r->s[1] << 17;
    r->s[2] ^= r->s[0]; r->s[3] ^= r->s[1];
    r->s[1] ^= r->s[2]; r->s[0] ^= r->s[3];
    r->s[2] ^= t; r->s[3] = rotl(r->s[3], 45);
    return res;
}
/* Strictly unbiased bounded integer in [0, bound) via rejection sampling */
static inline uint64_t rand_bounded(Rng *r, uint64_t bound) {
    uint64_t threshold = (-bound) % bound;
    for (;;) {
        uint64_t v = rng_next(r);
        if (v >= threshold) return v % bound;
    }
}
static inline double rand_u01(Rng *r) {
    return (double)(rng_next(r) >> 11) * (1.0 / 9007199254740992.0);
}
static double rand_normal(Rng *r) {
    double u1 = rand_u01(r); if (u1 < 1e-15) u1 = 1e-15;
    double u2 = rand_u01(r);
    return sqrt(-2.0 * log(u1)) * cos(2.0 * M_PI * u2);
}

static void sample_weight(Rng *r, int *pos, int weight, uint8_t *used) {
    int cnt = 0;
    while (cnt < weight) {
        int v = (int)rand_bounded(r, HQC_N);
        if (!used[v]) { used[v] = 1; pos[cnt++] = v; }
    }
    for (int i = 0; i < weight; i++) used[pos[i]] = 0;
}

static int cmp_int(const void *a, const void *b) {
    return (*(const int *)a) - (*(const int *)b);
}
static void sort_key(int *x, int *y) {
    qsort(x, HQC_W, sizeof(int), cmp_int);
    qsort(y, HQC_W, sizeof(int), cmp_int);
}
static int keys_equal(const int *x1, const int *y1, const int *x2, const int *y2) {
    return (memcmp(x1, x2, HQC_W * sizeof(int)) == 0) &&
           (memcmp(y1, y2, HQC_W * sizeof(int)) == 0);
}

/* Exact 1-WHT uniform-message failure probability q_i(e_i) in [0, 1] */
static inline double walsh_exact_q(const uint64_t *err_bits, int blk_idx) {
    const uint64_t *ew = err_bits + blk_idx * 6;
    int wt = __builtin_popcountll(ew[0]) + __builtin_popcountll(ew[1])
           + __builtin_popcountll(ew[2]) + __builtin_popcountll(ew[3])
           + __builtin_popcountll(ew[4]) + __builtin_popcountll(ew[5]);
    if (wt < 96) return 0.0;

    int32_t h[128];
    for (int i = 0; i < 128; i++) {
        int p = i ^ 7, idx = p >> 6, bit = p & 63;
        h[i] = (int)((ew[idx]>>bit)&1ULL) + (int)((ew[2+idx]>>bit)&1ULL) + (int)((ew[4+idx]>>bit)&1ULL);
    }
    for (int step = 0; step < 7; step++) {
        int32_t tmp[128];
        for (int i = 0; i < 64; i++) {
            int32_t a = h[2*i], b = h[2*i+1]; tmp[i] = a + b; tmp[64+i] = a - b;
        }
        memcpy(h, tmp, sizeof(h));
    }
    h[0] -= 192;
    if (h[0] > 0) return 1.0;

    int a0 = -h[0];
    int max_other = 0;
    for (int j = 1; j < 128; j++) {
        int av = h[j] < 0 ? -h[j] : h[j];
        if (av > max_other) max_other = av;
    }
    if (max_other > a0) return 1.0;
    if (h[0] == 0) return 255.0 / 256.0; /* Unreachable for odd-repetition dRM (proved in Lean) */
    if (max_other < a0) return 0.0;

    unsigned msb_mask = 0;
    for (int j = 1; j < 128; j++) {
        int av = h[j] < 0 ? -h[j] : h[j];
        if (av == a0) {
            int msb = 31 - __builtin_clz((unsigned)j);
            msb_mask |= (1u << msb);
        }
    }
    int k = __builtin_popcount(msb_mask);
    return (double)(256 - (256 >> k)) / 256.0;
}

static double compute_p_ub(int W) {
    double lg[HQC_TRUNC + 1];
    lg[0] = 0.0;
    for (int i = 1; i <= HQC_TRUNC; i++) lg[i] = lg[i - 1] + log((double)i);
    #define LC(n, k) (lg[(n)] - lg[(k)] - lg[(n) - (k)])
    double lden = LC(HQC_TRUNC, W);
    double l127 = log(127.0), l254 = log(254.0);
    double total = 0.0;
    for (int j = 96; j <= HQC_B; j++) {
        if (j > W || W - j > HQC_TRUNC - HQC_B) continue;
        double lcap = LC(HQC_B, j);
        double log_Aj;
        if (j >= 192) {
            log_Aj = lcap;
        } else {
            double ratio = 0.0;
            if (j - 96 >= 0 && j - 96 <= 192)
                ratio += exp(l127 + LC(192, 96) + LC(192, j - 96) - lcap);
            int i_lo = (97 > j - 192) ? 97 : (j - 192);
            int i_hi = (192 < j) ? 192 : j;
            for (int i = i_lo; i <= i_hi; i++)
                ratio += exp(l254 + LC(192, i) + LC(192, j - i) - lcap);
            log_Aj = (ratio >= 1.0) ? lcap : (lcap + log(ratio));
        }
        total += exp(log_Aj + LC(HQC_TRUNC - HQC_B, W - j) - lden);
    }
    #undef LC
    return total;
}

static double compute_S_intra(const int *x, const int *y) {
    double s = 0.0;
    for (int i = 0; i < HQC_W; i++) {
        for (int j = 0; j < HQC_W; j++) {
            if (i == j) continue;
            int dx = x[j] - x[i]; if (dx < 0) dx += HQC_N;
            if (dx < HQC_B) s += (double)(HQC_B - dx);
            int dy = y[j] - y[i]; if (dy < 0) dy += HQC_N;
            if (dy < HQC_B) s += (double)(HQC_B - dy);
        }
    }
    return s;
}

static inline int flip_bit_delta(uint64_t *err, int k) {
    uint64_t mask = 1ULL << (k & 63);
    uint64_t old = err[k >> 6] & mask;
    err[k >> 6] ^= mask;
    if (k >= HQC_TRUNC) return 0;
    return old ? -1 : 1;
}

static inline int apply_conv_swap(uint64_t *err, const int *key, int old_pos, int new_pos) {
    int delta = 0;
    for (int i = 0; i < HQC_W; i++) {
        int k1 = key[i] + old_pos; if (k1 >= HQC_N) k1 -= HQC_N;
        delta += flip_bit_delta(err, k1);
        int k2 = key[i] + new_pos; if (k2 >= HQC_N) k2 -= HQC_N;
        delta += flip_bit_delta(err, k2);
    }
    return delta;
}

typedef struct {
    int x[HQC_W], y[HQC_W];
    double S, z;
} KeySample;

typedef struct {
    double sum_q1[W_SPAN];
    double sum_q2[W_SPAN];
    double sum_q3[W_SPAN];
    long long cnt[W_SPAN];
    double win_blk_q[HQC_N1]; /* per-block marginal sums in W in [6444, 6464] */
    long long win_cnt;
    double mean_W, sd_W, acc_rate;
} ChainStats;

static void run_tilted_chain(Rng *rng, const int *x, const int *y, double lambda,
                             int burn_steps, int n_samples, int thin_steps,
                             ChainStats *st) {
    memset(st, 0, sizeof(*st));
    uint8_t in_r1[HQC_N] = {0}, in_r2[HQC_N] = {0}, in_e1[HQC_N] = {0};
    int r1[HQC_WR], r2[HQC_WR], e1[HQC_WE];
    uint8_t tmp_used[HQC_N] = {0};
    sample_weight(rng, r1, HQC_WR, tmp_used);
    sample_weight(rng, r2, HQC_WR, tmp_used);
    sample_weight(rng, e1, HQC_WE, tmp_used);
    for (int i = 0; i < HQC_WR; i++) { in_r1[r1[i]] = 1; in_r2[r2[i]] = 1; }
    for (int i = 0; i < HQC_WE; i++) in_e1[e1[i]] = 1;

    uint64_t err[WORDS] = {0};
    for (int i = 0; i < HQC_W; i++) {
        for (int j = 0; j < HQC_WR; j++) {
            int k2 = x[i] + r2[j]; if (k2 >= HQC_N) k2 -= HQC_N;
            err[k2 >> 6] ^= (1ULL << (k2 & 63));
            int k1 = y[i] + r1[j]; if (k1 >= HQC_N) k1 -= HQC_N;
            err[k1 >> 6] ^= (1ULL << (k1 & 63));
        }
    }
    for (int i = 0; i < HQC_WE; i++) err[e1[i] >> 6] ^= (1ULL << (e1[i] & 63));

    int W_cur = 0;
    for (int b = 0; b < HQC_N1 * 6; b++) W_cur += __builtin_popcountll(err[b]);

    long long total_steps = (long long)burn_steps + (long long)n_samples * thin_steps;
    long long accepted = 0;
    double sum_W = 0.0, sum_W2 = 0.0;

    for (long long step = 0; step < total_steps; step++) {
        int which = (int)rand_bounded(rng, 11);
        int delta = 0;
        if (which < 5) {
            int idx = (int)rand_bounded(rng, HQC_WR);
            int old_p = r2[idx], new_p;
            do { new_p = (int)rand_bounded(rng, HQC_N); } while (in_r2[new_p]);
            delta = apply_conv_swap(err, x, old_p, new_p);
            if (delta >= 0 || lambda == 0.0 || rand_u01(rng) < exp(lambda * (double)delta)) {
                in_r2[old_p] = 0; in_r2[new_p] = 1; r2[idx] = new_p;
                W_cur += delta; accepted++;
            } else {
                apply_conv_swap(err, x, new_p, old_p);
            }
        } else if (which < 10) {
            int idx = (int)rand_bounded(rng, HQC_WR);
            int old_p = r1[idx], new_p;
            do { new_p = (int)rand_bounded(rng, HQC_N); } while (in_r1[new_p]);
            delta = apply_conv_swap(err, y, old_p, new_p);
            if (delta >= 0 || lambda == 0.0 || rand_u01(rng) < exp(lambda * (double)delta)) {
                in_r1[old_p] = 0; in_r1[new_p] = 1; r1[idx] = new_p;
                W_cur += delta; accepted++;
            } else {
                apply_conv_swap(err, y, new_p, old_p);
            }
        } else {
            int idx = (int)rand_bounded(rng, HQC_WE);
            int old_p = e1[idx], new_p;
            do { new_p = (int)rand_bounded(rng, HQC_N); } while (in_e1[new_p]);
            delta = flip_bit_delta(err, old_p) + flip_bit_delta(err, new_p);
            if (delta >= 0 || lambda == 0.0 || rand_u01(rng) < exp(lambda * (double)delta)) {
                in_e1[old_p] = 0; in_e1[new_p] = 1; e1[idx] = new_p;
                W_cur += delta; accepted++;
            } else {
                flip_bit_delta(err, new_p); flip_bit_delta(err, old_p);
            }
        }

        if (step >= burn_steps && ((step - burn_steps) % thin_steps == 0)) {
            sum_W += (double)W_cur;
            sum_W2 += (double)W_cur * (double)W_cur;
            if (W_cur >= W_MIN && W_cur <= W_MAX) {
                int wi = W_cur - W_MIN;
                int in_win = (W_cur >= 6444 && W_cur <= 6464);
                double dp[4] = {1.0, 0.0, 0.0, 0.0};
                for (int b = 0; b < HQC_N1; b++) {
                    double qb = walsh_exact_q(err, b);
                    if (qb > 0.0) {
                        if (in_win) st->win_blk_q[b] += qb;
                        dp[3] += qb * dp[2];
                        dp[2] += qb * dp[1];
                        dp[1] += qb * dp[0];
                    }
                }
                st->sum_q1[wi] += dp[1];
                st->sum_q2[wi] += dp[2];
                st->sum_q3[wi] += dp[3];
                st->cnt[wi]++;
                if (in_win) st->win_cnt++;
            }
        }
    }
    st->mean_W = sum_W / n_samples;
    st->sd_W = sqrt(sum_W2 / n_samples - st->mean_W * st->mean_W);
    st->acc_rate = (double)accepted / (double)total_steps;
}

/* Pivot-checked 4x4 linear solver (fails fast on near-singular matrix) */
static int solve4_checked(double A[4][4], double b[4], double x[4]) {
    double M[4][5];
    for (int i = 0; i < 4; i++) {
        for (int j = 0; j < 4; j++) M[i][j] = A[i][j];
        M[i][4] = b[i];
    }
    for (int col = 0; col < 4; col++) {
        int piv = col;
        for (int r = col + 1; r < 4; r++) if (fabs(M[r][col]) > fabs(M[piv][col])) piv = r;
        if (fabs(M[piv][col]) < 1e-14) return 0;
        for (int c = col; c < 5; c++) { double t = M[col][c]; M[col][c] = M[piv][c]; M[piv][c] = t; }
        double div = M[col][col];
        for (int c = col; c < 5; c++) M[col][c] /= div;
        for (int r = 0; r < 4; r++) {
            if (r == col) continue;
            double f = M[r][col];
            for (int c = col; c < 5; c++) M[r][c] -= f * M[col][c];
        }
    }
    for (int i = 0; i < 4; i++) x[i] = M[i][4];
    return 1;
}

/*
 * Zero-inclusive log-link quasi-likelihood (Newton-IRLS):
 * Minimizes L(theta) = sum_{k, w} [ n_{k,w} * exp(X^T theta) - S_{k,w} * X^T theta ]
 * Keeps ALL slices including S_{k,w} == 0 (zero-truncation bias = 0!).
 * mode: 1 -> p_inner = Q1 / 46, 2 -> Q2, 3 -> Q3.
 */
static void fit_quasilik(const ChainStats *stats, const double *zs, int n_keys,
                         int mode, double theta[4]) {
    /* Initialize intercept from overall mean */
    double tot_S = 0.0, tot_n = 0.0;
    for (int k = 0; k < n_keys; k++) {
        for (int wi = 0; wi < W_SPAN; wi++) {
            if (stats[k].cnt[wi] <= 0) continue;
            double n_kw = (mode == 1) ? ((double)stats[k].cnt[wi] * HQC_N1) : (double)stats[k].cnt[wi];
            double S_kw = (mode == 1) ? stats[k].sum_q1[wi] :
                          (mode == 2) ? stats[k].sum_q2[wi] : stats[k].sum_q3[wi];
            tot_S += S_kw; tot_n += n_kw;
        }
    }
    theta[0] = log((tot_S > 1e-15) ? (tot_S / tot_n) : 1e-6);
    theta[1] = 0.005 * mode;
    theta[2] = 0.075 * mode;
    theta[3] = 0.0;

    for (int it = 0; it < 40; it++) {
        double H[4][4] = {{0}}, g[4] = {0};
        for (int k = 0; k < n_keys; k++) {
            double z = zs[k];
            for (int wi = 0; wi < W_SPAN; wi++) {
                if (stats[k].cnt[wi] <= 0) continue;
                double n_kw = (mode == 1) ? ((double)stats[k].cnt[wi] * HQC_N1) : (double)stats[k].cnt[wi];
                double S_kw = (mode == 1) ? stats[k].sum_q1[wi] :
                              (mode == 2) ? stats[k].sum_q2[wi] : stats[k].sum_q3[wi];
                double dW = (double)(W_MIN + wi - W_STAR);
                double phi[4] = {1.0, dW, z, dW * z};
                double eta = theta[0] + theta[1] * dW + theta[2] * z + theta[3] * dW * z;
                if (eta > 20.0) eta = 20.0;
                if (eta < -30.0) eta = -30.0;
                double mu = n_kw * exp(eta);
                double diff = S_kw - mu;
                for (int i = 0; i < 4; i++) {
                    g[i] += diff * phi[i];
                    for (int j = 0; j < 4; j++) H[i][j] += mu * phi[i] * phi[j];
                }
            }
        }
        double step[4];
        if (!solve4_checked(H, g, step)) {
            fprintf(stderr, "ERROR: Singular Hessian in quasi-likelihood fit (mode=%d)\n", mode);
            exit(1);
        }
        double max_step = 0.0;
        for (int i = 0; i < 4; i++) {
            theta[i] += step[i];
            if (fabs(step[i]) > max_step) max_step = fabs(step[i]);
        }
        if (max_step < 1e-10) break;
    }
}

static void mean_se(const double *arr, int n, double *mean_out, double *se_out) {
    double m = 0.0, v = 0.0;
    for (int i = 0; i < n; i++) m += arr[i];
    m /= n;
    for (int i = 0; i < n; i++) v += (arr[i] - m) * (arr[i] - m);
    *mean_out = m;
    *se_out = sqrt(v / (double)(n - 1)) / sqrt((double)n);
}

static double jackknife_se_from_loo(const double *vals, int n) {
    double m = 0.0, ss = 0.0;
    for (int i = 0; i < n; i++) m += vals[i];
    m /= (double)n;
    for (int i = 0; i < n; i++) ss += (vals[i] - m) * (vals[i] - m);
    return sqrt(((double)(n - 1) / (double)n) * ss);
}

/* Leave-One-Key-Out (LOO) Jackknife cross-key SEs for Q1/Q2/Q3 slopes & contrasts */
static void jackknife_slopes(const ChainStats *stats, const double *zs, int n_keys,
                             double *se_a1, double *se_c1, double *se_c2, double *se_c3,
                             double *se_d21, double *se_d31) {
    ChainStats *sub = (ChainStats *)malloc((size_t)(n_keys - 1) * sizeof(ChainStats));
    double *sub_z = (double *)malloc((size_t)(n_keys - 1) * sizeof(double));
    double *a1_v = (double *)malloc((size_t)n_keys * sizeof(double));
    double *c1_v = (double *)malloc((size_t)n_keys * sizeof(double));
    double *c2_v = (double *)malloc((size_t)n_keys * sizeof(double));
    double *c3_v = (double *)malloc((size_t)n_keys * sizeof(double));
    double *d21_v = (double *)malloc((size_t)n_keys * sizeof(double));
    double *d31_v = (double *)malloc((size_t)n_keys * sizeof(double));
    for (int leave = 0; leave < n_keys; leave++) {
        int idx = 0;
        for (int k = 0; k < n_keys; k++) {
            if (k == leave) continue;
            sub[idx] = stats[k];
            sub_z[idx] = zs[k];
            idx++;
        }
        double t1[4], t2[4], t3[4];
        fit_quasilik(sub, sub_z, n_keys - 1, 1, t1);
        fit_quasilik(sub, sub_z, n_keys - 1, 2, t2);
        fit_quasilik(sub, sub_z, n_keys - 1, 3, t3);
        a1_v[leave] = t1[0];
        c1_v[leave] = t1[2];
        c2_v[leave] = t2[2];
        c3_v[leave] = t3[2];
        d21_v[leave] = t2[2] - 2.0 * t1[2];
        d31_v[leave] = t3[2] - 3.0 * t1[2];
    }
    if (se_a1)  *se_a1  = jackknife_se_from_loo(a1_v,  n_keys);
    if (se_c1)  *se_c1  = jackknife_se_from_loo(c1_v,  n_keys);
    if (se_c2)  *se_c2  = jackknife_se_from_loo(c2_v,  n_keys);
    if (se_c3)  *se_c3  = jackknife_se_from_loo(c3_v,  n_keys);
    if (se_d21) *se_d21 = jackknife_se_from_loo(d21_v, n_keys);
    if (se_d31) *se_d31 = jackknife_se_from_loo(d31_v, n_keys);
    free(sub); free(sub_z);
    free(a1_v); free(c1_v); free(c2_v); free(c3_v); free(d21_v); free(d31_v);
}

static int cmp_double(const void *a, const void *b) {
    double da = *(const double *)a, db = *(const double *)b;
    return (da > db) - (da < db);
}

int main(void) {
    Rng key_rng;
    rng_seed(&key_rng, 0x2026120600000001ULL);
    uint8_t used[HQC_N] = {0};

    /* 1. Sample M = 50,000 uniform random HQC-1 keys & select 11 strictly distinct stratified keys */
    const int M_DIST = 50000;
    double *S_all = (double *)malloc((size_t)M_DIST * sizeof(double));
    double targets[11] = {-2.5, -1.5, -0.5, 0.0, 1.0, 2.0, 3.0, 4.0, 4.5, 5.0, 99.0};
    KeySample strat[11];
    double best_dist[11]; for (int k = 0; k < 11; k++) best_dist[k] = 1e30;
    int has_key[11] = {0};
    double max_S = -1.0;

    int x[HQC_W], y[HQC_W];
    double s1 = 0, s2 = 0;
    for (int i = 0; i < 3000; i++) {
        sample_weight(&key_rng, x, HQC_W, used); sample_weight(&key_rng, y, HQC_W, used);
        double S = compute_S_intra(x, y); s1 += S; s2 += S * S;
    }
    double mu0 = s1 / 3000.0, sd0 = sqrt(s2 / 3000.0 - mu0 * mu0);
    s1 = 0; s2 = 0;

    for (int i = 0; i < M_DIST; i++) {
        sample_weight(&key_rng, x, HQC_W, used); sample_weight(&key_rng, y, HQC_W, used);
        sort_key(x, y);
        double S = compute_S_intra(x, y);
        S_all[i] = S;
        s1 += S; s2 += S * S;
        double z0 = (S - mu0) / sd0;
        if (S > max_S) {
            max_S = S;
            memcpy(strat[10].x, x, sizeof(x)); memcpy(strat[10].y, y, sizeof(y));
            strat[10].S = S; has_key[10] = 1;
            continue;
        }
        int best_slot = -1;
        double best_improve = 0.0;
        for (int k = 0; k < 10; k++) {
            double d = fabs(z0 - targets[k]);
            if (d < best_dist[k] && (best_dist[k] - d) > best_improve) {
                best_improve = best_dist[k] - d;
                best_slot = k;
            }
        }
        if (best_slot >= 0) {
            best_dist[best_slot] = fabs(z0 - targets[best_slot]);
            memcpy(strat[best_slot].x, x, sizeof(x)); memcpy(strat[best_slot].y, y, sizeof(y));
            strat[best_slot].S = S; has_key[best_slot] = 1;
        }
    }

    /* Fail-fast completeness & zero-duplicate checks */
    for (int k = 0; k < 11; k++) {
        if (!has_key[k]) { fprintf(stderr, "ERROR: Stratified slot %d unfilled!\n", k); return 1; }
    }
    int dup_count = 0;
    for (int i = 0; i < 11; i++)
        for (int j = i + 1; j < 11; j++)
            if (keys_equal(strat[i].x, strat[i].y, strat[j].x, strat[j].y)) dup_count++;
    if (dup_count != 0) { fprintf(stderr, "ERROR: Found %d duplicate stratified keys!\n", dup_count); return 1; }

    double mu_S = s1 / M_DIST, sd_S = sqrt(s2 / M_DIST - mu_S * mu_S);
    double zs[11];
    for (int k = 0; k < 11; k++) { strat[k].z = (strat[k].S - mu_S) / sd_S; zs[k] = strat[k].z; }

    /* 2. In-sample stratified MCMC: 5 independent seeded chains per key */
    const int N_REP = 5;
    const double LAMBDA = 0.123;
    ChainStats rep_stats[5][11];
    ChainStats agg_stats[11];
    memset(agg_stats, 0, sizeof(agg_stats));

    printf("=============================================================================================================\n");
    printf("Priority 1B (Round 5 Final): Zero-Inclusive Log-Link Quasi-Likelihood (Q1/Q2/Q3) + LOO Jackknife + OOS\n");
    printf("In-sample distinct stratified keys = 11 (dups = 0), Replicates/key = %d, Slices W in [%d, %d]\n",
           N_REP, W_MIN, W_MAX);
    printf("=============================================================================================================\n");
    printf("   z     | p_win([6444,6464]) | Q2/C(46,2)p^2 | Q2/sum_{i<j}p_ip_j | Q3/C(46,3)p^3 | slices | E_tilt[W]\n");
    printf("---------+--------------------+---------------+--------------------+---------------+--------+----------\n");
    fflush(stdout);

    for (int k = 0; k < 11; k++) {
        double mW_acc = 0.0;
        for (int r = 0; r < N_REP; r++) {
            Rng crng;
            rng_seed(&crng, 0xA000000000000000ULL + (uint64_t)k * 1000ULL + (uint64_t)r);
            run_tilted_chain(&crng, strat[k].x, strat[k].y, LAMBDA, 6000, 1200, 300, &rep_stats[r][k]);
            mW_acc += rep_stats[r][k].mean_W;
            agg_stats[k].win_cnt += rep_stats[r][k].win_cnt;
            for (int b = 0; b < HQC_N1; b++) agg_stats[k].win_blk_q[b] += rep_stats[r][k].win_blk_q[b];
            for (int wi = 0; wi < W_SPAN; wi++) {
                agg_stats[k].sum_q1[wi] += rep_stats[r][k].sum_q1[wi];
                agg_stats[k].sum_q2[wi] += rep_stats[r][k].sum_q2[wi];
                agg_stats[k].sum_q3[wi] += rep_stats[r][k].sum_q3[wi];
                agg_stats[k].cnt[wi]    += rep_stats[r][k].cnt[wi];
            }
        }
        /* Window-aggregated [6444, 6464] factorial-moment ratios (clearly distinguished from W=6454!) */
        double s1b = 0, s2b = 0, s3b = 0;
        long long cb = 0;
        for (int w = 6444; w <= 6464; w++) {
            int wi = w - W_MIN;
            s1b += agg_stats[k].sum_q1[wi];
            s2b += agg_stats[k].sum_q2[wi];
            s3b += agg_stats[k].sum_q3[wi];
            cb  += agg_stats[k].cnt[wi];
        }
        double p_win = s1b / ((double)cb * HQC_N1);
        double q2_win = s2b / (double)cb;
        double q3_win = s3b / (double)cb;
        /* Exact inhomogeneous independence baseline sum_{i<j} p_i p_j */
        double indep_inhom = 0.0;
        for (int i = 0; i < HQC_N1; i++) {
            double pi = agg_stats[k].win_blk_q[i] / (double)agg_stats[k].win_cnt;
            for (int j = i + 1; j < HQC_N1; j++) {
                double pj = agg_stats[k].win_blk_q[j] / (double)agg_stats[k].win_cnt;
                indep_inhom += pi * pj;
            }
        }
        long long tot_cnt = 0;
        for (int wi = 0; wi < W_SPAN; wi++) tot_cnt += agg_stats[k].cnt[wi];
        printf(" %+6.2f  |    %.5e     |    %.4f     |       %.4f       |    %.4f     | %6lld |  %7.1f\n",
               zs[k], p_win, q2_win / (1035.0 * p_win * p_win), q2_win / indep_inhom,
               q3_win / (15180.0 * p_win * p_win * p_win), tot_cnt, mW_acc / N_REP);
        fflush(stdout);
    }

    /* 3. Zero-inclusive log-link quasi-likelihood fits for Q1, Q2, Q3 (pooled + 5 replicates) */
    double th1[4], th2[4], th3[4];
    fit_quasilik(agg_stats, zs, 11, 1, th1);
    fit_quasilik(agg_stats, zs, 11, 2, th2);
    fit_quasilik(agg_stats, zs, 11, 3, th3);

    double c1_r[5], c2_r[5], c3_r[5], d21_r[5], d31_r[5], a1_r[5];
    for (int r = 0; r < N_REP; r++) {
        double t1[4], t2[4], t3[4];
        fit_quasilik(rep_stats[r], zs, 11, 1, t1);
        fit_quasilik(rep_stats[r], zs, 11, 2, t2);
        fit_quasilik(rep_stats[r], zs, 11, 3, t3);
        a1_r[r] = t1[0]; c1_r[r] = t1[2]; c2_r[r] = t2[2]; c3_r[r] = t3[2];
        d21_r[r] = t2[2] - 2.0 * t1[2];
        d31_r[r] = t3[2] - 3.0 * t1[2];
    }
    double ma1, sea1, mc1, sec1, mc2, sec2, mc3, sec3, md21, sed21, md31, sed31;
    mean_se(a1_r,  N_REP, &ma1,  &sea1);
    mean_se(c1_r,  N_REP, &mc1,  &sec1);
    mean_se(c2_r,  N_REP, &mc2,  &sec2);
    mean_se(c3_r,  N_REP, &mc3,  &sec3);
    mean_se(d21_r, N_REP, &md21, &sed21);
    mean_se(d31_r, N_REP, &md31, &sed31);

    /* Cross-key Leave-One-Key-Out (LOO) Jackknife SEs across the 11 distinct stratified keys */
    double ja1, jc1, jc2, jc3, jd21, jd31;
    jackknife_slopes(agg_stats, zs, 11, &ja1, &jc1, &jc2, &jc3, &jd21, &jd31);

    /* 4. Empirical MGF using zero-inclusive c1 + 2,000-resample bootstrap 95% CI (using cross-key SE jc1!) */
    double beta = th1[2];
    double mgf1 = 0.0, mgf16 = 0.0, mgf16_sq = 0.0;
    for (int i = 0; i < M_DIST; i++) {
        double zi = (S_all[i] - mu_S) / sd_S;
        double e1 = exp(beta * zi), e16 = exp(16.0 * beta * zi);
        mgf1 += e1; mgf16 += e16; mgf16_sq += e16 * e16;
    }
    mgf1 /= M_DIST; mgf16 /= M_DIST; mgf16_sq /= M_DIST;
    double j_hat = log2(mgf16 / pow(mgf1, 16.0));
    double mgf_ess = (mgf16 * mgf16 * M_DIST) / mgf16_sq;

    Rng boot_rng;
    rng_seed(&boot_rng, 0xB007574A00000001ULL);
    const int N_BOOT = 2000;
    double *j_boot = (double *)malloc((size_t)N_BOOT * sizeof(double));
    for (int b = 0; b < N_BOOT; b++) {
        double beta_b = beta + jc1 * rand_normal(&boot_rng);
        double bm1 = 0.0, bm16 = 0.0;
        for (int i = 0; i < M_DIST; i++) {
            int idx = (int)rand_bounded(&boot_rng, M_DIST);
            double zi = (S_all[idx] - mu_S) / sd_S;
            bm1 += exp(beta_b * zi);
            bm16 += exp(16.0 * beta_b * zi);
        }
        bm1 /= M_DIST; bm16 /= M_DIST;
        j_boot[b] = log2(bm16 / pow(bm1, 16.0));
    }
    qsort(j_boot, N_BOOT, sizeof(double), cmp_double);

    double p_ub_6454 = compute_p_ub(W_STAR);
    double p_hat_6454 = exp(th1[0]);
    double d21_pool = th2[2] - 2.0 * th1[2];
    double d31_pool = th3[2] - 3.0 * th1[2];

    printf("\n=============================================================================================================\n");
    printf("IN-SAMPLE ZERO-INCLUSIVE LOG-LINK QUASI-LIKELIHOOD AT W = 6454 (0%% slices dropped!):\n");
    printf("  Q1 (inner p): pooled c1 = %.5f | SE_key_jack = %.5f (95%% t_10-CI = [%.5f, %.5f]) | SE_mcmc = %.5f (rep mean = %.5f)\n",
           th1[2], jc1, th1[2] - 2.228 * jc1, th1[2] + 2.228 * jc1, sec1, mc1);
    printf("  Q2 (2-block): pooled c2 = %.5f | SE_key_jack = %.5f | SE_mcmc = %.5f (rep mean = %.5f, vs 2*c1 = %.5f)\n",
           th2[2], jc2, sec2, mc2, 2.0 * th1[2]);
    printf("  Q3 (3-block): pooled c3 = %.5f | SE_key_jack = %.5f | SE_mcmc = %.5f (rep mean = %.5f, vs 3*c1 = %.5f)\n",
           th3[2], jc3, sec3, mc3, 3.0 * th1[2]);
    printf("  Paired contrasts (cross-key LOO Jackknife df=10, t=2.228 | within-key MCMC df=4, t=2.776):\n");
    printf("    c2 - 2*c1 = %+.5f (SE_key_jack = %.5f, 95%% CI = [%+.5f, %+.5f] | rep mean %+.5f +/- %.5f)\n",
           d21_pool, jd21, d21_pool - 2.228 * jd21, d21_pool + 2.228 * jd21, md21, sed21);
    printf("    c3 - 3*c1 = %+.5f (SE_key_jack = %.5f, 95%% CI = [%+.5f, %+.5f] | rep mean %+.5f +/- %.5f)\n",
           d31_pool, jd31, d31_pool - 2.228 * jd31, d31_pool + 2.228 * jd31, md31, sed31);
    printf("  Same-baseline inner comparison at W = 6454:\n");
    printf("    MDS union-bound p_UB(6454)       = %.6e (log2 = %.4f)\n", p_ub_6454, log2(p_ub_6454));
    printf("    Zero-inclusive p_hat(z=0, 6454)  = %.6e (log2 = %.4f +/- %.4f key_jack | +/- %.4f mcmc)\n",
           p_hat_6454, log2(p_hat_6454), ja1 / log(2.0), sea1 / log(2.0));
    printf("    Single-block slack at W = 6454   = %.4f bits\n", log2(p_ub_6454) - log2(p_hat_6454));
    printf("  50,000-key empirical MGF (16th-power model, %d-resample bootstrap CI using cross-key SE_jack):\n", N_BOOT);
    printf("    J_hat = %+.4f bits (95%% bootstrap CI = [%+.4f, %+.4f], ESS = %.1f / %d)\n",
           j_hat, j_boot[50], j_boot[1949], mgf_ess, M_DIST);
    free(j_boot);

    /* 5. Out-of-Sample Key Validation: 15 completely independent uniform random keys (new seed!) */
    Rng oos_key_rng;
    rng_seed(&oos_key_rng, 0xC0FFEE2026120699ULL);
    const int N_OOS = 15;
    KeySample oos_keys[15];
    double oos_zs[15];
    ChainStats oos_stats[15];
    for (int k = 0; k < N_OOS; k++) {
        sample_weight(&oos_key_rng, oos_keys[k].x, HQC_W, used);
        sample_weight(&oos_key_rng, oos_keys[k].y, HQC_W, used);
        sort_key(oos_keys[k].x, oos_keys[k].y);
        oos_keys[k].S = compute_S_intra(oos_keys[k].x, oos_keys[k].y);
        oos_keys[k].z = (oos_keys[k].S - mu_S) / sd_S;
        oos_zs[k] = oos_keys[k].z;
        Rng crng;
        rng_seed(&crng, 0xD000000000000000ULL + (uint64_t)k * 1000ULL);
        run_tilted_chain(&crng, oos_keys[k].x, oos_keys[k].y, LAMBDA, 6000, 3000, 300, &oos_stats[k]);
    }

    double oos_th1[4], oos_th2[4], oos_th3[4];
    fit_quasilik(oos_stats, oos_zs, N_OOS, 1, oos_th1);
    fit_quasilik(oos_stats, oos_zs, N_OOS, 2, oos_th2);
    fit_quasilik(oos_stats, oos_zs, N_OOS, 3, oos_th3);
    double oos_jc1, oos_jc2, oos_jc3;
    jackknife_slopes(oos_stats, oos_zs, N_OOS, NULL, &oos_jc1, &oos_jc2, &oos_jc3, NULL, NULL);

    /* Compute window-aligned out-of-sample predictive R^2 on log p_win([6444,6464]) using ONLY in-sample th1 */
    double oos_y[15], oos_pred[15], ymean = 0.0;
    for (int k = 0; k < N_OOS; k++) {
        double s1b = 0.0, pred_sum = 0.0; long long cb = 0;
        for (int w = 6444; w <= 6464; w++) {
            long long c_kw = oos_stats[k].cnt[w - W_MIN];
            s1b += oos_stats[k].sum_q1[w - W_MIN];
            cb  += c_kw;
            double dW = (double)(w - W_STAR);
            double eta = th1[0] + th1[1] * dW + th1[2] * oos_zs[k] + th1[3] * dW * oos_zs[k];
            pred_sum += (double)c_kw * exp(eta);
        }
        oos_y[k] = log(s1b / ((double)cb * HQC_N1));
        oos_pred[k] = log(pred_sum / (double)cb);
        ymean += oos_y[k];
    }
    ymean /= N_OOS;
    double ss_tot = 0.0, ss_res = 0.0;
    for (int k = 0; k < N_OOS; k++) {
        ss_tot += (oos_y[k] - ymean) * (oos_y[k] - ymean);
        ss_res += (oos_y[k] - oos_pred[k]) * (oos_y[k] - oos_pred[k]);
    }
    double oos_r2 = 1.0 - ss_res / ss_tot;
    double diff_z = (oos_th1[2] - th1[2]) / sqrt(oos_jc1 * oos_jc1 + jc1 * jc1);

    printf("\n=============================================================================================================\n");
    printf("OUT-OF-SAMPLE VALIDATION (15 independent uniform random HQC-1 keys, separate PRNG seed):\n");
    double zmin = oos_zs[0], zmax = oos_zs[0];
    for (int k = 1; k < N_OOS; k++) { if (oos_zs[k] < zmin) zmin = oos_zs[k]; if (oos_zs[k] > zmax) zmax = oos_zs[k]; }
    printf("  OOS z min/max (pure random draw, no stratification): [%+.2f, %+.2f]\n", zmin, zmax);
    printf("  OOS zero-inclusive Q1 slope c1 = %.5f +/- %.5f (LOO Jackknife SE; vs in-sample %.5f +/- %.5f, z = %+.2f)\n",
           oos_th1[2], oos_jc1, th1[2], jc1, diff_z);
    printf("  OOS zero-inclusive Q2 slope c2 = %.5f +/- %.5f (in-sample = %.5f, 2*c1_oos = %.5f)\n",
           oos_th2[2], oos_jc2, th2[2], 2.0 * oos_th1[2]);
    printf("  OOS zero-inclusive Q3 slope c3 = %.5f +/- %.5f (in-sample = %.5f, 3*c1_oos = %.5f)\n",
           oos_th3[2], oos_jc3, th3[2], 3.0 * oos_th1[2]);
    printf("  Window-aligned OOS predictive R^2 (using in-sample fit over [6444,6464], zero refitting) = %.4f\n", oos_r2);
    printf("=============================================================================================================\n");

    free(S_all);
    return 0;
}
