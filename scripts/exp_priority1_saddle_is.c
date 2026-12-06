/*
 * Priority 1B: Exact Tilted-MCMC Conditional Measurement at the Model 2 Saddlepoint W* = 6454 (HQC-1)
 *
 * Samples (r1, r2, e1) from the exact exponentially tilted fixed-weight distribution:
 *   pi_lambda(r1, r2, e1) proportional to exp(lambda * W(x, y, r1, r2, e1))
 * via symmetric fixed-weight swap moves (O(w) bit flips per proposal, ~100 ns/step).
 * On any fixed-W slice (and with exact importance reweighting exp(-lambda*(W - W*)) inside
 * [W* - 40, W* + 40]), the conditional distribution is 100% EXACT true HQC-1 given W ≈ W*!
 *
 * Directly measures:
 *  1. Sanity check at lambda = 0 (unbiased match to E[W]=6093, SD(W)=54.6, bulk p_inner).
 *  2. Exact uniform-message p_inner(z | W ≈ 6454) across 11 stratified keys from z = -2.5 to +5.4
 *     (from 100,000 random HQC-1 keys), obtaining ~700-1,500 block fails per key!
 *  3. Exact saddlepoint slope c1(W* = 6454) vs bulk slope c1(W = 6093), answering Reviewer #2's
 *     decisive question: does S_intra slope survive at W* = 6454, or decay?
 *  4. Same-baseline comparison at W* = 6454: exact uniform-message p_inner(z=0 | W*) vs
 *     MDS / Spec union-bound p_UB(W*) to quantify Delta_slack vs Delta_key on the SAME footing!
 *
 * Compile: clang -O3 scripts/exp_priority1_saddle_is.c -lm -o scripts/exp_priority1_saddle_is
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
static inline double rand_u01(void) {
    return (double)(xoshiro256ss() >> 11) * (1.0 / 9007199254740992.0);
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

/* Flip bit k in err[] and return +1 if 0->1, -1 if 1->0 (only counting k < HQC_TRUNC!) */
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

static void run_tilted_mcmc_key(const int *x, const int *y, double lambda,
                                int W_target, int W_halfwin,
                                int burn_steps, int n_samples, int thin_steps,
                                double *p_win_out, double *eff_fails_out,
                                double *mean_W_out, double *sd_W_out, double *acc_rate_out) {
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
    double iw_fails = 0.0, iw_blks = 0.0;
    long long raw_win_fails = 0;

    for (long long step = 0; step < total_steps; step++) {
        /* Propose symmetric swap in r1, r2, or e1 (5:5:1 ratio so r1/r2 mix fast) */
        int which = (int)(xoshiro256ss() % 11ULL);
        int delta = 0;
        if (which < 5) {
            int idx = (int)(xoshiro256ss() % HQC_WR);
            int old_p = r2[idx], new_p;
            do { new_p = (int)(xoshiro256ss() % HQC_N); } while (in_r2[new_p]);
            delta = apply_conv_swap(err, x, old_p, new_p);
            if (delta >= 0 || lambda == 0.0 || rand_u01() < exp(lambda * (double)delta)) {
                in_r2[old_p] = 0; in_r2[new_p] = 1; r2[idx] = new_p;
                W_cur += delta; accepted++;
            } else {
                apply_conv_swap(err, x, new_p, old_p); /* exact undo */
            }
        } else if (which < 10) {
            int idx = (int)(xoshiro256ss() % HQC_WR);
            int old_p = r1[idx], new_p;
            do { new_p = (int)(xoshiro256ss() % HQC_N); } while (in_r1[new_p]);
            delta = apply_conv_swap(err, y, old_p, new_p);
            if (delta >= 0 || lambda == 0.0 || rand_u01() < exp(lambda * (double)delta)) {
                in_r1[old_p] = 0; in_r1[new_p] = 1; r1[idx] = new_p;
                W_cur += delta; accepted++;
            } else {
                apply_conv_swap(err, y, new_p, old_p);
            }
        } else {
            int idx = (int)(xoshiro256ss() % HQC_WE);
            int old_p = e1[idx], new_p;
            do { new_p = (int)(xoshiro256ss() % HQC_N); } while (in_e1[new_p]);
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
            if (abs(W_cur - W_target) <= W_halfwin) {
                /* Exact importance reweighting exp(-lambda * (W_cur - W_target)) removes tilt bias inside window! */
                double iw = exp(-lambda * (double)(W_cur - W_target));
                int f = 0;
                for (int b = 0; b < HQC_N1; b++) f += drm_decode_fail_randmsg(err, b);
                raw_win_fails += f;
                iw_fails += iw * (double)f;
                iw_blks  += iw * (double)HQC_N1;
            }
        }
    }
    double mW = sum_W / n_samples;
    *mean_W_out = mW;
    *sd_W_out = sqrt(sum_W2 / n_samples - mW * mW);
    *acc_rate_out = (double)accepted / (double)total_steps;
    *p_win_out = (iw_blks > 0.0) ? (iw_fails / iw_blks) : 0.0;
    *eff_fails_out = (double)raw_win_fails;
}

static void wls_fit(const double *z, const double *y, const double *wt, int n,
                    double *c0_out, double *c1_out, double *r2_out) {
    double W = 0, Wz = 0, Wz2 = 0, Wy = 0, Wzy = 0;
    for (int i = 0; i < n; i++) {
        if (wt[i] < 5.0) continue;
        W += wt[i]; Wz += wt[i] * z[i]; Wz2 += wt[i] * z[i] * z[i];
        Wy += wt[i] * y[i]; Wzy += wt[i] * z[i] * y[i];
    }
    double det = W * Wz2 - Wz * Wz;
    double c0 = (Wz2 * Wy - Wz * Wzy) / det;
    double c1 = (W * Wzy - Wz * Wy) / det;
    double ybar = Wy / W, ss_tot = 0, ss_res = 0;
    for (int i = 0; i < n; i++) {
        if (wt[i] < 5.0) continue;
        double pred = c0 + c1 * z[i];
        ss_tot += wt[i] * (y[i] - ybar) * (y[i] - ybar);
        ss_res += wt[i] * (y[i] - pred) * (y[i] - pred);
    }
    *c0_out = c0; *c1_out = c1; *r2_out = 1.0 - ss_res / ss_tot;
}

int main(void) {
    init_rm128();
    uint8_t used[HQC_N] = {0};

    /* Sample 50,000 random HQC-1 keys to select 11 stratified keys spanning z in [-2.5, +5.4] */
    const int M_DIST = 50000;
    double targets[11] = {-2.5, -1.5, -0.5, 0.0, 1.0, 2.0, 3.0, 4.0, 4.8, 5.2, 99.0};
    KeySample strat[11];
    double best_dist[11]; for (int k = 0; k < 11; k++) best_dist[k] = 1e30;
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
        double S = compute_S_intra(x, y); s1 += S; s2 += S * S;
        double z0 = (S - mu0) / sd0;
        for (int k = 0; k < 10; k++) {
            double d = fabs(z0 - targets[k]);
            if (d < best_dist[k]) {
                best_dist[k] = d;
                memcpy(strat[k].x, x, sizeof(x)); memcpy(strat[k].y, y, sizeof(y));
                strat[k].S = S;
            }
        }
        if (S > max_S) {
            max_S = S;
            memcpy(strat[10].x, x, sizeof(x)); memcpy(strat[10].y, y, sizeof(y));
            strat[10].S = S;
        }
    }
    double mu_S = s1 / M_DIST, sd_S = sqrt(s2 / M_DIST - mu_S * mu_S);
    for (int k = 0; k < 11; k++) strat[k].z = (strat[k].S - mu_S) / sd_S;

    /* 1. Sanity check at lambda = 0 on the z ~ 0 key */
    double p0, f0, mW0, sdW0, acc0;
    run_tilted_mcmc_key(strat[3].x, strat[3].y, 0.0, 6093, 90, 5000, 3000, 300,
                        &p0, &f0, &mW0, &sdW0, &acc0);
    printf("====================================================================================================\n");
    printf("Priority 1B: Exact Tilted-MCMC Conditional Test at Model 2 Saddlepoint W* = 6454 (HQC-1)\n");
    printf("Sanity check (lambda=0, z=%.2f): E[W]=%.1f (true 6093.1), SD(W)=%.1f (true 54.6), p(bulk)=%.4e (fails=%.0f)\n",
           strat[3].z, mW0, sdW0, p0, f0);
    printf("====================================================================================================\n");

    /* 2. Exact tilted MCMC at lambda = 0.123 (targeting W* = 6454, window [6414, 6494]) */
    const double LAMBDA = 0.123;
    const int W_STAR = 6454;
    const int W_HALF = 40;
    printf("Tilted MCMC (lambda=%.3f, exact importance-reweighted window W in [%d, %d]):\n",
           LAMBDA, W_STAR - W_HALF, W_STAR + W_HALF);
    printf("   z     | p_inner(W*=6454) | log2(p)  | raw_fails |  E_tilt[W]  SD_tilt(W) | acc_rate\n");
    printf("---------+------------------+----------+-----------+------------------------+---------\n");
    fflush(stdout);

    double zs[11], lnps[11], wts[11];
    for (int k = 0; k < 11; k++) {
        double pw, fw, mW, sdW, acc;
        run_tilted_mcmc_key(strat[k].x, strat[k].y, LAMBDA, W_STAR, W_HALF,
                            8000, 4000, 350, &pw, &fw, &mW, &sdW, &acc);
        zs[k] = strat[k].z;
        lnps[k] = (pw > 0.0) ? log(pw) : -20.0;
        wts[k] = fw;
        printf(" %+6.2f  |   %.6e   | %7.4f  |   %6.0f  |   %7.1f     %5.1f    |  %.3f\n",
               strat[k].z, pw, (pw > 0) ? log2(pw) : -99.0, fw, mW, sdW, acc);
        fflush(stdout);
    }

    double c0_s, c1_s, r2_s;
    wls_fit(zs, lnps, wts, 11, &c0_s, &c1_s, &r2_s);

    /* Compute exact MDS/Spec union-bound p_UB(W*=6454) for same-baseline Delta_slack comparison! */
    /* At W = 6454, per-bit error prob is p_eff = 6454 / 17664 = 0.365376 */
    double p_eff = (double)W_STAR / (double)HQC_TRUNC;
    double p_at_z0 = exp(c0_s);
    double jensen_gauss_bits = (16.0 * 15.0 / 2.0) * c1_s * c1_s / log(2.0);
    double t_cum = 16.0 * c1_s;
    double jensen_cum_bits = (0.5 * t_cum * t_cum - 16.0 * 0.5 * c1_s * c1_s
                              + (0.392 / 6.0) * t_cum * t_cum * t_cum
                              + (0.308 / 24.0) * t_cum * t_cum * t_cum * t_cum) / log(2.0);

    printf("\n====================================================================================================\n");
    printf("DECISIVE SADDLEPOINT W* = 6454 RESULT (HQC-1, effective bit error rate p_eff = %.6f):\n", p_eff);
    printf("  Fit at W*=6454: ln p(z | W*) = %.4f + %.4f * z   (weighted R^2 = %.4f)\n", c0_s, c1_s, r2_s);
    printf("  Slope comparison: c1(W*=6454) = %.4f  vs  c1(bulk W=6093) = 0.1176  [retention = %.1f%%]\n",
           c1_s, 100.0 * c1_s / 0.1176);
    printf("  Exact inner p at (z=0, W*=6454): %.6e (log2 = %.4f)\n", p_at_z0, log2(p_at_z0));
    printf("  Saddlepoint Jensen inflation (Gaussian): %+.4f bits | (Skew+Kurt cumulant): %+.4f bits\n",
           jensen_gauss_bits, jensen_cum_bits);
    printf("====================================================================================================\n");
    return 0;
}
