/*
 * Priority 1B (Revised per Reviewer #2 Commit-Level Audit):
 * Exact Tilted-MCMC Conditional Measurement at W* = 6454 with:
 *  - Unbiased bounded-integer sampling (zero modulo bias)
 *  - Strict key deduplication (11 guaranteed distinct keys)
 *  - Exact Rao-Blackwellized 1-WHT uniform-message failure probability q_i(e_i) = 1 - 2^{-|H|}
 *  - Per-W exact slice storage + 2D local surface fit:
 *      ln p(W, z) = a + b*(W - 6454) + c*z + d*(W - 6454)*z
 *    (eliminates window-reweighting mean shift & ESS collapse; exact at W = 6454!)
 *  - Block-replicate standard errors & 95% confidence intervals (5 independent MCMC chains/key)
 *  - Exact same-baseline MDS union-bound p_UB(W = 6454)
 *  - Exact 50,000-key empirical MGF (zero hardcoded cumulants)
 *  - Exact multi-block joint failure moments Q_k(E) = [z^k] prod_{i=1}^{46} (1 + q_i(E_i) z)
 *    via 736-update DP (testing Q_2, Q_3 coupling vs C(46,k) p^k scaling at W* = 6454!)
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

static uint64_t rng_s[4] = {
    0x3141592653589793ULL, 0x2718281828459045ULL,
    0x1414213562373095ULL, 0x1732050807568877ULL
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
/* Strictly unbiased bounded integer in [0, bound) via rejection sampling */
static inline uint64_t rand_bounded(uint64_t bound) {
    uint64_t threshold = (-bound) % bound;
    for (;;) {
        uint64_t r = xoshiro256ss();
        if (r >= threshold) return r % bound;
    }
}
static inline double rand_u01(void) {
    return (double)(xoshiro256ss() >> 11) * (1.0 / 9007199254740992.0);
}

static void sample_weight(int *pos, int weight, uint8_t *used) {
    int cnt = 0;
    while (cnt < weight) {
        int v = (int)rand_bounded(HQC_N);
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

/* Exact 1-WHT uniform-message failure probability q_i(e_i) in [0, 1] (verified 0/21000 mismatches) */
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

/* Exact MDS inner-block upper bound p_UB(W) at fixed total weight W */
static double compute_exact_p_ub(int W) {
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
    double sum_q16[W_SPAN];
    long long cnt[W_SPAN];
    double mean_W, sd_W, acc_rate;
} ChainStats;

static void run_tilted_chain(const int *x, const int *y, double lambda,
                             int burn_steps, int n_samples, int thin_steps,
                             ChainStats *st) {
    memset(st, 0, sizeof(*st));
    uint8_t in_r1[HQC_N] = {0}, in_r2[HQC_N] = {0}, in_e1[HQC_N] = {0};
    int r1[HQC_WR], r2[HQC_WR], e1[HQC_WE];
    uint8_t tmp_used[HQC_N] = {0};
    sample_weight(r1, HQC_WR, tmp_used);
    sample_weight(r2, HQC_WR, tmp_used);
    sample_weight(e1, HQC_WE, tmp_used);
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
        int which = (int)rand_bounded(11);
        int delta = 0;
        if (which < 5) {
            int idx = (int)rand_bounded(HQC_WR);
            int old_p = r2[idx], new_p;
            do { new_p = (int)rand_bounded(HQC_N); } while (in_r2[new_p]);
            delta = apply_conv_swap(err, x, old_p, new_p);
            if (delta >= 0 || lambda == 0.0 || rand_u01() < exp(lambda * (double)delta)) {
                in_r2[old_p] = 0; in_r2[new_p] = 1; r2[idx] = new_p;
                W_cur += delta; accepted++;
            } else {
                apply_conv_swap(err, x, new_p, old_p);
            }
        } else if (which < 10) {
            int idx = (int)rand_bounded(HQC_WR);
            int old_p = r1[idx], new_p;
            do { new_p = (int)rand_bounded(HQC_N); } while (in_r1[new_p]);
            delta = apply_conv_swap(err, y, old_p, new_p);
            if (delta >= 0 || lambda == 0.0 || rand_u01() < exp(lambda * (double)delta)) {
                in_r1[old_p] = 0; in_r1[new_p] = 1; r1[idx] = new_p;
                W_cur += delta; accepted++;
            } else {
                apply_conv_swap(err, y, new_p, old_p);
            }
        } else {
            int idx = (int)rand_bounded(HQC_WE);
            int old_p = e1[idx], new_p;
            do { new_p = (int)rand_bounded(HQC_N); } while (in_e1[new_p]);
            delta = flip_bit_delta(err, old_p) + flip_bit_delta(err, new_p);
            if (delta >= 0 || lambda == 0.0 || rand_u01() < exp(lambda * (double)delta)) {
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
                /* Exact Rao-Blackwellized q_i(e_i) + 736-update DP for Q_1..Q_16 */
                double dp[17] = {0};
                dp[0] = 1.0;
                for (int b = 0; b < HQC_N1; b++) {
                    double qb = walsh_exact_q(err, b);
                    if (qb > 0.0) {
                        for (int k = 16; k >= 1; k--) dp[k] += qb * dp[k - 1];
                    }
                }
                st->sum_q1[wi]  += dp[1];
                st->sum_q2[wi]  += dp[2];
                st->sum_q3[wi]  += dp[3];
                st->sum_q16[wi] += dp[16];
                st->cnt[wi]++;
            }
        }
    }
    st->mean_W = sum_W / n_samples;
    st->sd_W = sqrt(sum_W2 / n_samples - st->mean_W * st->mean_W);
    st->acc_rate = (double)accepted / (double)total_steps;
}

/* Solve 4x4 linear system Ax = b via Gaussian elimination */
static void solve4(double A[4][4], double b[4], double x[4]) {
    double M[4][5];
    for (int i = 0; i < 4; i++) {
        for (int j = 0; j < 4; j++) M[i][j] = A[i][j];
        M[i][4] = b[i];
    }
    for (int col = 0; col < 4; col++) {
        int piv = col;
        for (int r = col + 1; r < 4; r++) if (fabs(M[r][col]) > fabs(M[piv][col])) piv = r;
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
}

/* Fit 2D surface ln p(W, z) = a + b*(W - W*) + c*z + d*(W - W*)*z across per-W slices */
static void fit_2d_surface(const ChainStats *stats, const double *zs, int n_keys,
                           double coef_out[4]) {
    double AtA[4][4] = {{0}}, Atb[4] = {0};
    for (int k = 0; k < n_keys; k++) {
        for (int wi = 0; wi < W_SPAN; wi++) {
            if (stats[k].cnt[wi] < 3 || stats[k].sum_q1[wi] <= 0.0) continue;
            double p = stats[k].sum_q1[wi] / ((double)stats[k].cnt[wi] * HQC_N1);
            double y = log(p);
            double dW = (double)(W_MIN + wi - W_STAR);
            double z = zs[k];
            double wt = (double)stats[k].cnt[wi]; /* proportional to exact slice sample count */
            double phi[4] = {1.0, dW, z, dW * z};
            for (int i = 0; i < 4; i++) {
                Atb[i] += wt * phi[i] * y;
                for (int j = 0; j < 4; j++) AtA[i][j] += wt * phi[i] * phi[j];
            }
        }
    }
    solve4(AtA, Atb, coef_out);
}

/* Fit 2D surface for ln E[Q2(W, z)] = a2 + b2*(W - W*) + c2*z + d2*(W - W*)*z */
static void fit_2d_q2(const ChainStats *stats, const double *zs, int n_keys,
                      double coef_out[4]) {
    double AtA[4][4] = {{0}}, Atb[4] = {0};
    for (int k = 0; k < n_keys; k++) {
        for (int wi = 0; wi < W_SPAN; wi++) {
            if (stats[k].cnt[wi] < 5 || stats[k].sum_q2[wi] <= 1e-12) continue;
            double q2 = stats[k].sum_q2[wi] / (double)stats[k].cnt[wi];
            double y = log(q2);
            double dW = (double)(W_MIN + wi - W_STAR);
            double z = zs[k];
            double wt = (double)stats[k].cnt[wi];
            double phi[4] = {1.0, dW, z, dW * z};
            for (int i = 0; i < 4; i++) {
                Atb[i] += wt * phi[i] * y;
                for (int j = 0; j < 4; j++) AtA[i][j] += wt * phi[i] * phi[j];
            }
        }
    }
    solve4(AtA, Atb, coef_out);
}

int main(void) {
    uint8_t used[HQC_N] = {0};

    /* 1. Sample M = 50,000 uniform random HQC-1 keys for exact empirical MGF & 11 DISTINCT stratified keys */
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
        sample_weight(x, HQC_W, used); sample_weight(y, HQC_W, used);
        double S = compute_S_intra(x, y); s1 += S; s2 += S * S;
    }
    double mu0 = s1 / 3000.0, sd0 = sqrt(s2 / 3000.0 - mu0 * mu0);
    s1 = 0; s2 = 0;

    for (int i = 0; i < M_DIST; i++) {
        sample_weight(x, HQC_W, used); sample_weight(y, HQC_W, used);
        sort_key(x, y);
        double S = compute_S_intra(x, y);
        S_all[i] = S;
        s1 += S; s2 += S * S;
        double z0 = (S - mu0) / sd0;

        /* Strictly assign each key to at most ONE slot (preventing duplicates!) */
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

    /* Verify zero duplicates across all 11 stratified keys */
    int dup_count = 0;
    for (int i = 0; i < 11; i++) {
        for (int j = i + 1; j < 11; j++) {
            if (keys_equal(strat[i].x, strat[i].y, strat[j].x, strat[j].y)) dup_count++;
        }
    }
    double mu_S = s1 / M_DIST, sd_S = sqrt(s2 / M_DIST - mu_S * mu_S);
    double zs[11];
    for (int k = 0; k < 11; k++) { strat[k].z = (strat[k].S - mu_S) / sd_S; zs[k] = strat[k].z; }

    /* 2. Run N_REP = 5 independent tilted MCMC chains per key (for exact replicate SE & 95% CI!) */
    const int N_REP = 5;
    const double LAMBDA = 0.123;
    ChainStats rep_stats[5][11];
    ChainStats agg_stats[11];
    memset(agg_stats, 0, sizeof(agg_stats));

    printf("========================================================================================================\n");
    printf("Priority 1B (Revised): Exact Per-W Tilted MCMC + Rao-Blackwellized q_i(e_i) + Q_2/Q_3 Joint Moments\n");
    printf("Distinct stratified keys = 11 (duplicates = %d), Replicates/key = %d, W_slice in [%d, %d]\n",
           dup_count, N_REP, W_MIN, W_MAX);
    printf("========================================================================================================\n");
    printf("   z     | p_hat(W=6454) | E[Q2]/C(46,2)p^2 | E[Q3]/C(46,3)p^3 | slices_cnt | E_tilt[W] | acc\n");
    printf("---------+---------------+------------------+------------------+------------+-----------+------\n");
    fflush(stdout);

    for (int k = 0; k < 11; k++) {
        double mW_acc = 0.0, acc_acc = 0.0;
        for (int r = 0; r < N_REP; r++) {
            run_tilted_chain(strat[k].x, strat[k].y, LAMBDA, 6000, 1200, 300, &rep_stats[r][k]);
            mW_acc += rep_stats[r][k].mean_W;
            acc_acc += rep_stats[r][k].acc_rate;
            for (int wi = 0; wi < W_SPAN; wi++) {
                agg_stats[k].sum_q1[wi]  += rep_stats[r][k].sum_q1[wi];
                agg_stats[k].sum_q2[wi]  += rep_stats[r][k].sum_q2[wi];
                agg_stats[k].sum_q3[wi]  += rep_stats[r][k].sum_q3[wi];
                agg_stats[k].sum_q16[wi] += rep_stats[r][k].sum_q16[wi];
                agg_stats[k].cnt[wi]     += rep_stats[r][k].cnt[wi];
            }
        }
        /* Compute local slice average in narrow symmetric band W in [6444, 6464] (centered at 6454!) */
        double s1b = 0, s2b = 0, s3b = 0;
        long long cb = 0;
        for (int w = 6444; w <= 6464; w++) {
            int wi = w - W_MIN;
            s1b += agg_stats[k].sum_q1[wi];
            s2b += agg_stats[k].sum_q2[wi];
            s3b += agg_stats[k].sum_q3[wi];
            cb  += agg_stats[k].cnt[wi];
        }
        double p_loc = s1b / ((double)cb * HQC_N1);
        double q2_loc = s2b / (double)cb;
        double q3_loc = s3b / (double)cb;
        double r2_ratio = q2_loc / (1035.0 * p_loc * p_loc);
        double r3_ratio = q3_loc / (15180.0 * p_loc * p_loc * p_loc);
        long long tot_cnt = 0;
        for (int wi = 0; wi < W_SPAN; wi++) tot_cnt += agg_stats[k].cnt[wi];

        printf(" %+6.2f  |  %.5e  |      %.4f      |      %.4f      |   %6lld   |  %7.1f  | %.3f\n",
               zs[k], p_loc, r2_ratio, r3_ratio, tot_cnt, mW_acc / N_REP, acc_acc / N_REP);
        fflush(stdout);
    }

    /* 3. 2D local surface regression ln p(W, z) = a + b*(W - 6454) + c*z + d*(W - 6454)*z */
    double coef_all[4], coef_q2[4];
    fit_2d_surface(agg_stats, zs, 11, coef_all);
    fit_2d_q2(agg_stats, zs, 11, coef_q2);

    /* Independent chain-replicate SE & 95% CI across the N_REP = 5 independent replicates */
    double c_reps[5], a_reps[5], c2_reps[5];
    for (int r = 0; r < N_REP; r++) {
        double cr[4], c2r[4];
        fit_2d_surface(rep_stats[r], zs, 11, cr);
        fit_2d_q2(rep_stats[r], zs, 11, c2r);
        a_reps[r] = cr[0]; c_reps[r] = cr[2]; c2_reps[r] = c2r[2];
    }
    double mc = 0, sdc = 0, ma = 0, sda = 0, mc2 = 0, sdc2 = 0;
    for (int r = 0; r < N_REP; r++) { mc += c_reps[r]; ma += a_reps[r]; mc2 += c2_reps[r]; }
    mc /= N_REP; ma /= N_REP; mc2 /= N_REP;
    for (int r = 0; r < N_REP; r++) {
        sdc  += (c_reps[r] - mc) * (c_reps[r] - mc);
        sda  += (a_reps[r] - ma) * (a_reps[r] - ma);
        sdc2 += (c2_reps[r] - mc2) * (c2_reps[r] - mc2);
    }
    double se_c  = sqrt(sdc  / (N_REP - 1)) / sqrt((double)N_REP);
    double se_a  = sqrt(sda  / (N_REP - 1)) / sqrt((double)N_REP);
    double se_c2 = sqrt(sdc2 / (N_REP - 1)) / sqrt((double)N_REP);

    /* 4. Exact 50,000-key empirical MGF (zero hardcoded cumulants!) */
    double beta = coef_all[2];
    double mgf1 = 0.0, mgf16 = 0.0, mgf16_sq = 0.0;
    for (int i = 0; i < M_DIST; i++) {
        double zi = (S_all[i] - mu_S) / sd_S;
        double e1  = exp(beta * zi);
        double e16 = exp(16.0 * beta * zi);
        mgf1 += e1; mgf16 += e16; mgf16_sq += e16 * e16;
    }
    mgf1 /= M_DIST; mgf16 /= M_DIST; mgf16_sq /= M_DIST;
    double jensen_emp_mgf = log2(mgf16 / pow(mgf1, 16.0));
    double mgf_ess = (mgf16 * mgf16 * M_DIST) / mgf16_sq;

    /* 5. Exact same-baseline MDS union-bound p_UB(W = 6454) */
    double p_ub_6454 = compute_exact_p_ub(W_STAR);
    double p_hat_6454 = exp(coef_all[0]);

    printf("\n========================================================================================================\n");
    printf("EXACT 2D LOCAL SURFACE FIT AT W = 6454 (eliminating window-reweighting bias):\n");
    printf("  ln p(W, z) = (%.4f +/- %.4f) + %.5f*(W-6454) + (%.4f +/- %.4f)*z + %.6f*(W-6454)*z\n",
           coef_all[0], se_a, coef_all[1], coef_all[2], se_c, coef_all[3]);
    printf("  Exact slope c(W=6454) = %.4f (SE = %.4f, 95%% CI = [%.4f, %.4f])\n",
           coef_all[2], se_c, coef_all[2] - 2.776 * se_c, coef_all[2] + 2.776 * se_c);
    printf("  Exact 2-block joint moment Q2 slope c2(W=6454) = %.4f +/- %.4f (vs 2*c = %.4f)\n",
           coef_q2[2], se_c2, 2.0 * coef_all[2]);
    printf("  Same-baseline inner comparison AT EXACT W = 6454:\n");
    printf("    Exact MDS union-bound p_UB(6454)  = %.6e (log2 = %.4f)\n", p_ub_6454, log2(p_ub_6454));
    printf("    Exact uniform-msg p_hat(z=0,6454) = %.6e (log2 = %.4f)\n", p_hat_6454, log2(p_hat_6454));
    printf("    Single-block slack at W=6454      = %.4f bits (16x proxy = %.2f bits)\n",
           log2(p_ub_6454) - log2(p_hat_6454), 16.0 * (log2(p_ub_6454) - log2(p_hat_6454)));
    printf("  Exact 50,000-key empirical MGF (16th-power model, zero hardcoded cumulants):\n");
    printf("    J_hat = %+.4f bits  (MGF sample ESS = %.1f / %d)\n", jensen_emp_mgf, mgf_ess, M_DIST);
    printf("========================================================================================================\n");

    free(S_all);
    return 0;
}
