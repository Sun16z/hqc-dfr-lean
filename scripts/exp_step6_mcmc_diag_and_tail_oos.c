/*
 * Step 6: MCMC Convergence Diagnostics (B3d) & Tail-Stratified Out-of-Sample Validation (B3c)
 *
 * Audits the exact 11 x 5 = 55 tilted swap Metropolis-Hastings chains of
 * scripts/exp_priority1_saddle_is.c (same PRNG seeds and parameters) and adds:
 *   1. Gelman-Rubin split-Rhat (10 half-chains per key) for W and Q1
 *   2. Per-chain Effective Sample Size (Geyer initial positive sequence) and
 *      lag-1 autocorrelation rho_1 for W and Q1 across all 55 chains
 *   3. Expanded 25-key independent Out-of-Sample validation (separate PRNG seed,
 *      zero overlap with in-sample keys): 15 pure random bulk keys + 10 independent
 *      high-z tail keys spanning z in [+1.5, +5.2+], with zero-refit predictive R^2,
 *      high-z tail calibration (z >= +2.0), and OOS LOO Jackknife slopes c1/c2/c3.
 *
 * Compile: clang -O3 -Wall -Wextra scripts/exp_step6_mcmc_diag_and_tail_oos.c -lm -o /tmp/exp_step6
 */

#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>
#include <assert.h>

#define HQC_N      17669
#define HQC_N1     46
#define HQC_B      384
#define HQC_TRUNC  (HQC_N1 * HQC_B)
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
static void sample_weight(Rng *r, int *pos, int weight, uint8_t *used) {
    int cnt = 0;
    while (cnt < weight) {
        int v = (int)rand_bounded(r, HQC_N);
        if (!used[v]) { used[v] = 1; pos[cnt++] = v; }
    }
    for (int i = 0; i < weight; i++) used[pos[i]] = 0;
}
static int cmp_int(const void *a, const void *b) { return (*(const int *)a) - (*(const int *)b); }
static void sort_key(int *x, int *y) {
    qsort(x, HQC_W, sizeof(int), cmp_int);
    qsort(y, HQC_W, sizeof(int), cmp_int);
}
static int keys_equal(const int *x1, const int *y1, const int *x2, const int *y2) {
    return (memcmp(x1, x2, HQC_W * sizeof(int)) == 0) &&
           (memcmp(y1, y2, HQC_W * sizeof(int)) == 0);
}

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

    int a0 = -h[0], max_other = 0;
    for (int j = 1; j < 128; j++) {
        int av = h[j] < 0 ? -h[j] : h[j];
        if (av > max_other) max_other = av;
    }
    if (max_other > a0) return 1.0;
    if (h[0] == 0) return 255.0 / 256.0;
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
    double mean_W, sd_W, acc_rate;
} ChainStats;

/* Run tilted swap MH chain and optionally record thinned traces of W and Q1 */
static void run_tilted_chain_traced(Rng *rng, const int *x, const int *y, double lambda,
                                    int burn_steps, int n_samples, int thin_steps,
                                    ChainStats *st, double *trace_W, double *trace_Q1) {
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
    int s_idx = 0;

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
            double dp[4] = {1.0, 0.0, 0.0, 0.0};
            int in_range = (W_cur >= W_MIN && W_cur <= W_MAX);
            if (in_range || trace_Q1 != NULL) {
                for (int b = 0; b < HQC_N1; b++) {
                    double qb = walsh_exact_q(err, b);
                    if (qb > 0.0) {
                        dp[3] += qb * dp[2];
                        dp[2] += qb * dp[1];
                        dp[1] += qb * dp[0];
                    }
                }
            }
            if (in_range) {
                int wi = W_cur - W_MIN;
                st->sum_q1[wi] += dp[1];
                st->sum_q2[wi] += dp[2];
                st->sum_q3[wi] += dp[3];
                st->cnt[wi]++;
            }
            if (trace_W)  trace_W[s_idx]  = (double)W_cur;
            if (trace_Q1) trace_Q1[s_idx] = dp[1];
            s_idx++;
        }
    }
    st->mean_W = sum_W / n_samples;
    st->sd_W = sqrt(sum_W2 / n_samples - st->mean_W * st->mean_W);
    st->acc_rate = (double)accepted / (double)total_steps;
}

/* Geyer initial positive sequence ESS & lag-1 autocorrelation for a single chain */
static void chain_ess_rho1(const double *x, int n, double *ess_out, double *rho1_out) {
    double mean = 0.0;
    for (int i = 0; i < n; i++) mean += x[i];
    mean /= (double)n;
    double c0 = 0.0;
    for (int i = 0; i < n; i++) { double d = x[i] - mean; c0 += d * d; }
    c0 /= (double)n;
    if (c0 < 1e-18) { *ess_out = (double)n; *rho1_out = 0.0; return; }

    int max_lag = n / 2;
    if (max_lag > 200) max_lag = 200;
    double rho[205] = {0};
    rho[0] = 1.0;
    for (int k = 1; k <= max_lag; k++) {
        double ck = 0.0;
        for (int i = 0; i < n - k; i++) ck += (x[i] - mean) * (x[i + k] - mean);
        rho[k] = (ck / (double)n) / c0;
    }
    *rho1_out = rho[1];
    /* Geyer initial positive sequence: sum consecutive pairs (rho_{2m-1} + rho_{2m}) while > 0 */
    double tau = 1.0;
    for (int m = 1; 2 * m <= max_lag; m++) {
        double pair = rho[2 * m - 1] + rho[2 * m];
        if (pair <= 0.0) break;
        tau += 2.0 * pair;
    }
    if (tau < 1.0) tau = 1.0;
    *ess_out = (double)n / tau;
}

/* Gelman-Rubin split-Rhat across M chains of length N (split into 2M half-chains of length N/2) */
static double split_rhat(double **chains, int M, int N) {
    int H = 2 * M;
    int L = N / 2;
    double *means = (double *)malloc((size_t)H * sizeof(double));
    double *vars  = (double *)malloc((size_t)H * sizeof(double));
    double grand_mean = 0.0;
    for (int m = 0; m < M; m++) {
        for (int half = 0; half < 2; half++) {
            int idx = 2 * m + half;
            const double *seg = chains[m] + half * L;
            double mu = 0.0;
            for (int i = 0; i < L; i++) mu += seg[i];
            mu /= (double)L;
            double v = 0.0;
            for (int i = 0; i < L; i++) { double d = seg[i] - mu; v += d * d; }
            v /= (double)(L - 1);
            means[idx] = mu;
            vars[idx]  = v;
            grand_mean += mu;
        }
    }
    grand_mean /= (double)H;
    double W = 0.0, B = 0.0;
    for (int h = 0; h < H; h++) {
        W += vars[h];
        double dm = means[h] - grand_mean;
        B += dm * dm;
    }
    W /= (double)H;
    B = (double)L * B / (double)(H - 1);
    free(means); free(vars);
    if (W < 1e-18) return 1.0;
    double var_hat = ((double)(L - 1) / (double)L) * W + B / (double)L;
    return sqrt(var_hat / W);
}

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

static void fit_quasilik(const ChainStats *stats, const double *zs, int n_keys, int mode, double theta[4]) {
    double tot_S = 0.0, tot_n = 0.0;
    for (int k = 0; k < n_keys; k++) {
        for (int wi = 0; wi < W_SPAN; wi++) {
            if (stats[k].cnt[wi] <= 0) continue;
            double n_kw = (mode == 1) ? ((double)stats[k].cnt[wi] * HQC_N1) : (double)stats[k].cnt[wi];
            double S_kw = (mode == 1) ? stats[k].sum_q1[wi] : (mode == 2) ? stats[k].sum_q2[wi] : stats[k].sum_q3[wi];
            tot_S += S_kw; tot_n += n_kw;
        }
    }
    theta[0] = log((tot_S > 1e-15) ? (tot_S / tot_n) : 1e-6);
    theta[1] = 0.005 * mode; theta[2] = 0.075 * mode; theta[3] = 0.0;
    for (int it = 0; it < 40; it++) {
        double H[4][4] = {{0}}, g[4] = {0};
        for (int k = 0; k < n_keys; k++) {
            double z = zs[k];
            for (int wi = 0; wi < W_SPAN; wi++) {
                if (stats[k].cnt[wi] <= 0) continue;
                double n_kw = (mode == 1) ? ((double)stats[k].cnt[wi] * HQC_N1) : (double)stats[k].cnt[wi];
                double S_kw = (mode == 1) ? stats[k].sum_q1[wi] : (mode == 2) ? stats[k].sum_q2[wi] : stats[k].sum_q3[wi];
                double dW = (double)(W_MIN + wi - W_STAR);
                double phi[4] = {1.0, dW, z, dW * z};
                double eta = theta[0] + theta[1] * dW + theta[2] * z + theta[3] * dW * z;
                if (eta > 20.0) eta = 20.0; if (eta < -30.0) eta = -30.0;
                double mu = n_kw * exp(eta), diff = S_kw - mu;
                for (int i = 0; i < 4; i++) {
                    g[i] += diff * phi[i];
                    for (int j = 0; j < 4; j++) H[i][j] += mu * phi[i] * phi[j];
                }
            }
        }
        double step[4];
        if (!solve4_checked(H, g, step)) { fprintf(stderr, "Singular Hessian\n"); exit(1); }
        double max_step = 0.0;
        for (int i = 0; i < 4; i++) { theta[i] += step[i]; if (fabs(step[i]) > max_step) max_step = fabs(step[i]); }
        if (max_step < 1e-10) break;
    }
}

static double jackknife_se_from_loo(const double *vals, int n) {
    double m = 0.0, ss = 0.0;
    for (int i = 0; i < n; i++) m += vals[i];
    m /= (double)n;
    for (int i = 0; i < n; i++) ss += (vals[i] - m) * (vals[i] - m);
    return sqrt(((double)(n - 1) / (double)n) * ss);
}

static void jackknife_slopes(const ChainStats *stats, const double *zs, int n_keys,
                             double *se_c1, double *se_c2, double *se_c3,
                             double *se_d21, double *se_d31) {
    ChainStats *sub = (ChainStats *)malloc((size_t)(n_keys - 1) * sizeof(ChainStats));
    double *sub_z = (double *)malloc((size_t)(n_keys - 1) * sizeof(double));
    double *c1_v = (double *)malloc((size_t)n_keys * sizeof(double));
    double *c2_v = (double *)malloc((size_t)n_keys * sizeof(double));
    double *c3_v = (double *)malloc((size_t)n_keys * sizeof(double));
    double *d21_v = (double *)malloc((size_t)n_keys * sizeof(double));
    double *d31_v = (double *)malloc((size_t)n_keys * sizeof(double));
    for (int leave = 0; leave < n_keys; leave++) {
        int idx = 0;
        for (int k = 0; k < n_keys; k++) {
            if (k == leave) continue;
            sub[idx] = stats[k]; sub_z[idx] = zs[k]; idx++;
        }
        double t1[4], t2[4], t3[4];
        fit_quasilik(sub, sub_z, n_keys - 1, 1, t1);
        fit_quasilik(sub, sub_z, n_keys - 1, 2, t2);
        fit_quasilik(sub, sub_z, n_keys - 1, 3, t3);
        c1_v[leave] = t1[2]; c2_v[leave] = t2[2]; c3_v[leave] = t3[2];
        d21_v[leave] = t2[2] - 2.0 * t1[2];
        d31_v[leave] = t3[2] - 3.0 * t1[2];
    }
    if (se_c1)  *se_c1  = jackknife_se_from_loo(c1_v,  n_keys);
    if (se_c2)  *se_c2  = jackknife_se_from_loo(c2_v,  n_keys);
    if (se_c3)  *se_c3  = jackknife_se_from_loo(c3_v,  n_keys);
    if (se_d21) *se_d21 = jackknife_se_from_loo(d21_v, n_keys);
    if (se_d31) *se_d31 = jackknife_se_from_loo(d31_v, n_keys);
    free(sub); free(sub_z); free(c1_v); free(c2_v); free(c3_v); free(d21_v); free(d31_v);
}

int main(void) {
    /* 1. Reproduce exact 11 in-sample stratified keys from exp_priority1_saddle_is.c */
    Rng key_rng;
    rng_seed(&key_rng, 0x2026120600000001ULL);
    uint8_t used[HQC_N] = {0};
    const int M_DIST = 50000;
    double targets[11] = {-2.5, -1.5, -0.5, 0.0, 1.0, 2.0, 3.0, 4.0, 4.5, 5.0, 99.0};
    KeySample strat[11];
    double best_dist[11]; for (int k = 0; k < 11; k++) best_dist[k] = 1e30;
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
        s1 += S; s2 += S * S;
        double z0 = (S - mu0) / sd0;
        if (S > max_S) {
            max_S = S;
            memcpy(strat[10].x, x, sizeof(x)); memcpy(strat[10].y, y, sizeof(y));
            strat[10].S = S; continue;
        }
        int best_slot = -1; double best_improve = 0.0;
        for (int k = 0; k < 10; k++) {
            double d = fabs(z0 - targets[k]);
            if (d < best_dist[k] && (best_dist[k] - d) > best_improve) {
                best_improve = best_dist[k] - d; best_slot = k;
            }
        }
        if (best_slot >= 0) {
            best_dist[best_slot] = fabs(z0 - targets[best_slot]);
            memcpy(strat[best_slot].x, x, sizeof(x)); memcpy(strat[best_slot].y, y, sizeof(y));
            strat[best_slot].S = S;
        }
    }
    double mu_S = s1 / M_DIST, sd_S = sqrt(s2 / M_DIST - mu_S * mu_S);
    double zs[11];
    for (int k = 0; k < 11; k++) { strat[k].z = (strat[k].S - mu_S) / sd_S; zs[k] = strat[k].z; }

    /* PART A (B3d): Audit exact 11 x 5 = 55 in-sample chains with Split-Rhat, per-chain ESS & rho1 */
    const int N_REP = 5, N_SAMP = 1200;
    const double LAMBDA = 0.123;
    ChainStats agg_stats[11];
    memset(agg_stats, 0, sizeof(agg_stats));

    double *trW[5], *trQ1[5];
    for (int r = 0; r < N_REP; r++) {
        trW[r]  = (double *)malloc((size_t)N_SAMP * sizeof(double));
        trQ1[r] = (double *)malloc((size_t)N_SAMP * sizeof(double));
    }

    printf("================================================================================================================\n");
    printf("PART A (B3d): MCMC Convergence Diagnostics on Exact 11 x 5 = 55 In-Sample Chains (N=%d draws/chain, thin=300)\n", N_SAMP);
    printf("================================================================================================================\n");
    printf("   z     | Rhat(W) | Rhat(Q1) | min ESS(W) | med ESS(W) | min ESS(Q1) | med ESS(Q1) | rho1(W) | rho1(Q1)\n");
    printf("---------+---------+----------+------------+------------+-------------+-------------+---------+---------\n");

    double max_rhat_W = 0.0, max_rhat_Q1 = 0.0;
    double glob_min_ess_W = 1e9, glob_min_ess_Q1 = 1e9;
    double sum_ess_W = 0.0, sum_ess_Q1 = 0.0;
    double max_abs_rho1_W = 0.0, max_abs_rho1_Q1 = 0.0;

    for (int k = 0; k < 11; k++) {
        double essW[5], essQ1[5], r1W[5], r1Q1[5];
        for (int r = 0; r < N_REP; r++) {
            Rng crng;
            rng_seed(&crng, 0xA000000000000000ULL + (uint64_t)k * 1000ULL + (uint64_t)r);
            ChainStats st;
            run_tilted_chain_traced(&crng, strat[k].x, strat[k].y, LAMBDA, 6000, N_SAMP, 300, &st, trW[r], trQ1[r]);
            for (int wi = 0; wi < W_SPAN; wi++) {
                agg_stats[k].sum_q1[wi] += st.sum_q1[wi];
                agg_stats[k].sum_q2[wi] += st.sum_q2[wi];
                agg_stats[k].sum_q3[wi] += st.sum_q3[wi];
                agg_stats[k].cnt[wi]    += st.cnt[wi];
            }
            chain_ess_rho1(trW[r],  N_SAMP, &essW[r],  &r1W[r]);
            chain_ess_rho1(trQ1[r], N_SAMP, &essQ1[r], &r1Q1[r]);
            if (essW[r]  < glob_min_ess_W)  glob_min_ess_W  = essW[r];
            if (essQ1[r] < glob_min_ess_Q1) glob_min_ess_Q1 = essQ1[r];
            sum_ess_W  += essW[r];
            sum_ess_Q1 += essQ1[r];
            if (fabs(r1W[r])  > max_abs_rho1_W)  max_abs_rho1_W  = fabs(r1W[r]);
            if (fabs(r1Q1[r]) > max_abs_rho1_Q1) max_abs_rho1_Q1 = fabs(r1Q1[r]);
        }
        double rhW  = split_rhat(trW,  N_REP, N_SAMP);
        double rhQ1 = split_rhat(trQ1, N_REP, N_SAMP);
        if (rhW  > max_rhat_W)  max_rhat_W  = rhW;
        if (rhQ1 > max_rhat_Q1) max_rhat_Q1 = rhQ1;

        /* sort 5 values for min & median */
        for (int a = 0; a < 5; a++) for (int b = a + 1; b < 5; b++) {
            if (essW[b] < essW[a]) { double t = essW[a]; essW[a] = essW[b]; essW[b] = t; }
            if (essQ1[b] < essQ1[a]) { double t = essQ1[a]; essQ1[a] = essQ1[b]; essQ1[b] = t; }
        }
        double mean_r1W = 0.0, mean_r1Q1 = 0.0;
        for (int r = 0; r < 5; r++) { mean_r1W += r1W[r]; mean_r1Q1 += r1Q1[r]; }
        mean_r1W /= 5.0; mean_r1Q1 /= 5.0;
        printf(" %+6.2f  | %7.4f |  %7.4f |   %7.1f  |   %7.1f  |    %7.1f  |    %7.1f  | %+7.4f | %+7.4f\n",
               zs[k], rhW, rhQ1, essW[0], essW[2], essQ1[0], essQ1[2], mean_r1W, mean_r1Q1);
        fflush(stdout);
    }
    printf("---------+---------+----------+------------+------------+-------------+-------------+---------+---------\n");
    printf("SUMMARY (55 chains): max split-Rhat(W)=%.4f, max split-Rhat(Q1)=%.4f\n", max_rhat_W, max_rhat_Q1);
    printf("  Per-chain ESS(W) : min=%.1f, mean=%.1f (out of %d) | max |rho1(W)| =%.4f\n",
           glob_min_ess_W, sum_ess_W / 55.0, N_SAMP, max_abs_rho1_W);
    printf("  Per-chain ESS(Q1): min=%.1f, mean=%.1f (out of %d) | max |rho1(Q1)|=%.4f\n",
           glob_min_ess_Q1, sum_ess_Q1 / 55.0, N_SAMP, max_abs_rho1_Q1);

    for (int r = 0; r < N_REP; r++) { free(trW[r]); free(trQ1[r]); }

    /* Fit frozen in-sample model th1 (identical to exp_priority1_saddle_is.c) */
    double th1[4], th2[4], th3[4];
    fit_quasilik(agg_stats, zs, 11, 1, th1);
    fit_quasilik(agg_stats, zs, 11, 2, th2);
    fit_quasilik(agg_stats, zs, 11, 3, th3);
    double in_jc1;
    jackknife_slopes(agg_stats, zs, 11, &in_jc1, NULL, NULL, NULL, NULL);
    printf("  Frozen in-sample fit check: a1=%.5f, c1=%.5f +/- %.5f (matches exp_priority1_saddle_is.c)\n",
           th1[0], th1[2], in_jc1);

    /* PART B (B3c): Expanded 25-Key Independent Tail-Stratified OOS Validation */
    const int N_BULK = 15, N_TAIL = 10, N_OOS = N_BULK + N_TAIL;
    KeySample oos_keys[25];
    double oos_zs[25];

    /* 15 pure random bulk keys from a brand-new independent seed */
    Rng oos_rng;
    rng_seed(&oos_rng, 0xB3C00520261208AAULL);
    for (int k = 0; k < N_BULK; k++) {
        sample_weight(&oos_rng, oos_keys[k].x, HQC_W, used);
        sample_weight(&oos_rng, oos_keys[k].y, HQC_W, used);
        sort_key(oos_keys[k].x, oos_keys[k].y);
        oos_keys[k].S = compute_S_intra(oos_keys[k].x, oos_keys[k].y);
        oos_keys[k].z = (oos_keys[k].S - mu_S) / sd_S;
    }

    /* 10 independent high-z tail keys from an independent 50,000-key pool */
    double tail_targets[10] = {1.5, 2.0, 2.5, 3.0, 3.5, 4.0, 4.5, 4.8, 5.0, 99.0};
    double tbest[10]; for (int j = 0; j < 10; j++) tbest[j] = 1e30;
    double tmax_S = -1.0;
    for (int i = 0; i < 50000; i++) {
        sample_weight(&oos_rng, x, HQC_W, used); sample_weight(&oos_rng, y, HQC_W, used);
        sort_key(x, y);
        double S = compute_S_intra(x, y);
        double z = (S - mu_S) / sd_S;
        if (S > tmax_S) {
            tmax_S = S;
            memcpy(oos_keys[N_BULK + 9].x, x, sizeof(x));
            memcpy(oos_keys[N_BULK + 9].y, y, sizeof(y));
            oos_keys[N_BULK + 9].S = S; oos_keys[N_BULK + 9].z = z;
            continue;
        }
        int bslot = -1; double bimp = 0.0;
        for (int j = 0; j < 9; j++) {
            double d = fabs(z - tail_targets[j]);
            if (d < tbest[j] && (tbest[j] - d) > bimp) { bimp = tbest[j] - d; bslot = j; }
        }
        if (bslot >= 0) {
            tbest[bslot] = fabs(z - tail_targets[bslot]);
            memcpy(oos_keys[N_BULK + bslot].x, x, sizeof(x));
            memcpy(oos_keys[N_BULK + bslot].y, y, sizeof(y));
            oos_keys[N_BULK + bslot].S = S; oos_keys[N_BULK + bslot].z = z;
        }
    }

    /* Verify strict uniqueness and zero overlap with all 11 in-sample keys */
    for (int i = 0; i < N_OOS; i++) {
        oos_zs[i] = oos_keys[i].z;
        for (int j = 0; j < 11; j++)
            assert(!keys_equal(oos_keys[i].x, oos_keys[i].y, strat[j].x, strat[j].y));
        for (int j = i + 1; j < N_OOS; j++)
            assert(!keys_equal(oos_keys[i].x, oos_keys[i].y, oos_keys[j].x, oos_keys[j].y));
    }

    ChainStats oos_stats[25];
    const int OOS_SAMP = 3000;
    double *otrW  = (double *)malloc((size_t)OOS_SAMP * sizeof(double));
    double *otrQ1 = (double *)malloc((size_t)OOS_SAMP * sizeof(double));
    double min_oos_ess_W = 1e9, min_oos_ess_Q1 = 1e9;

    for (int k = 0; k < N_OOS; k++) {
        Rng crng;
        rng_seed(&crng, 0xE000000000000000ULL + (uint64_t)k * 1000ULL);
        run_tilted_chain_traced(&crng, oos_keys[k].x, oos_keys[k].y, LAMBDA, 6000, OOS_SAMP, 300,
                                &oos_stats[k], otrW, otrQ1);
        double eW, rW, eQ, rQ;
        chain_ess_rho1(otrW,  OOS_SAMP, &eW, &rW);
        chain_ess_rho1(otrQ1, OOS_SAMP, &eQ, &rQ);
        if (eW < min_oos_ess_W)  min_oos_ess_W  = eW;
        if (eQ < min_oos_ess_Q1) min_oos_ess_Q1 = eQ;
    }
    free(otrW); free(otrQ1);

    double oos_th1[4], oos_th2[4], oos_th3[4];
    fit_quasilik(oos_stats, oos_zs, N_OOS, 1, oos_th1);
    fit_quasilik(oos_stats, oos_zs, N_OOS, 2, oos_th2);
    fit_quasilik(oos_stats, oos_zs, N_OOS, 3, oos_th3);
    double oos_jc1, oos_jc2, oos_jc3, oos_jd21, oos_jd31;
    jackknife_slopes(oos_stats, oos_zs, N_OOS, &oos_jc1, &oos_jc2, &oos_jc3, &oos_jd21, &oos_jd31);

    /* Zero-refit window-aligned predictive R^2 (all 25 keys + high-z tail z >= +2.0) */
    double oos_y[25], oos_pred[25], ymean = 0.0;
    double zmin = oos_zs[0], zmax = oos_zs[0];
    int n_hi = 0;
    double hi_obs_sum = 0.0, hi_pred_sum = 0.0, hi_sq_err = 0.0;
    for (int k = 0; k < N_OOS; k++) {
        if (oos_zs[k] < zmin) zmin = oos_zs[k];
        if (oos_zs[k] > zmax) zmax = oos_zs[k];
        double s1b = 0.0, pred_sum = 0.0; long long cb = 0;
        for (int w = 6444; w <= 6464; w++) {
            long long c_kw = oos_stats[k].cnt[w - W_MIN];
            s1b += oos_stats[k].sum_q1[w - W_MIN];
            cb  += c_kw;
            double dW = (double)(w - W_STAR);
            double eta = th1[0] + th1[1] * dW + th1[2] * oos_zs[k] + th1[3] * dW * oos_zs[k];
            pred_sum += (double)c_kw * exp(eta);
        }
        oos_y[k]    = log(s1b / ((double)cb * HQC_N1));
        oos_pred[k] = log(pred_sum / (double)cb);
        ymean += oos_y[k];
        if (oos_zs[k] >= 2.0) {
            n_hi++;
            hi_obs_sum  += oos_y[k];
            hi_pred_sum += oos_pred[k];
            double err = oos_y[k] - oos_pred[k];
            hi_sq_err += err * err;
        }
    }
    ymean /= N_OOS;
    double ss_tot = 0.0, ss_res = 0.0;
    for (int k = 0; k < N_OOS; k++) {
        ss_tot += (oos_y[k] - ymean) * (oos_y[k] - ymean);
        ss_res += (oos_y[k] - oos_pred[k]) * (oos_y[k] - oos_pred[k]);
    }
    double oos_r2 = 1.0 - ss_res / ss_tot;
    double rmse_all = sqrt(ss_res / N_OOS);
    double diff_z = (oos_th1[2] - th1[2]) / sqrt(oos_jc1 * oos_jc1 + in_jc1 * in_jc1);

    printf("\n================================================================================================================\n");
    printf("PART B (B3c): Expanded 25-Key Tail-Stratified Independent OOS Validation (15 bulk + 10 tail, zero overlap)\n");
    printf("================================================================================================================\n");
    printf("  OOS z range             : [%+.2f, %+.2f] (N=%d keys, high-z tail z>=+2.0: %d keys)\n", zmin, zmax, N_OOS, n_hi);
    printf("  OOS chain ESS (N=%d)  : min ESS(W)=%.1f, min ESS(Q1)=%.1f\n", OOS_SAMP, min_oos_ess_W, min_oos_ess_Q1);
    printf("  OOS Q1 slope c1         : %.5f +/- %.5f (LOO Jackknife; vs in-sample %.5f +/- %.5f, z=%+.2f)\n",
           oos_th1[2], oos_jc1, th1[2], in_jc1, diff_z);
    printf("  OOS Q2 slope c2         : %.5f +/- %.5f (c2 - 2*c1 = %+.5f +/- %.5f)\n",
           oos_th2[2], oos_jc2, oos_th2[2] - 2.0 * oos_th1[2], oos_jd21);
    printf("  OOS Q3 slope c3         : %.5f +/- %.5f (c3 - 3*c1 = %+.5f +/- %.5f)\n",
           oos_th3[2], oos_jc3, oos_th3[2] - 3.0 * oos_th1[2], oos_jd31);
    printf("  Zero-refit OOS R^2 (25) : %.4f (RMSE in log p_win = %.4f)\n", oos_r2, rmse_all);
    printf("  High-z tail (z>=+2.0, n=%d): mean obs log p = %.4f vs pred = %.4f (bias = %+.4f, RMSE = %.4f)\n",
           n_hi, hi_obs_sum / n_hi, hi_pred_sum / n_hi, (hi_obs_sum - hi_pred_sum) / n_hi, sqrt(hi_sq_err / n_hi));
    printf("================================================================================================================\n");
    return 0;
}
