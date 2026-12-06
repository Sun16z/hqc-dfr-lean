/*
 * Track 2 Experiment 3: Fixed-Total-Weight Conditioning (Model 2 Check) & Extreme Tail (+6 sigma)
 *
 * For HQC-1 (n=17669, n1=46, r=16, B=384, w=67, wr=we=76):
 *  1. Sample M = 100,000 uniform random keys (x, y) to map the exact right-skewed tail of S_intra
 *     up to 10^-5 (z ~ +6 to +7 sigma).
 *  2. Pick 11 stratified keys from z = -2.5 up to max_z (~ +6 to +7 sigma).
 *  3. On each key, run 8,000 full HQC-1 trials (368,000 dRM blocks/key, uniform random messages)
 *     and record:
 *     - Unconditional p_inner(z)
 *     - Fixed-total-weight conditional p_inner(z | W in [6000, 6180]) (mean W ~ 6093)
 *     - High-weight conditional p_inner(z | W in [6250, 6450])
 *     - Global total-weight mean E[W | x, y] and std SD(W | x, y)
 *     - Empirical multi-block failure counts (k = 0, 1, 2, 3, 4+) vs independent Binom(46, p)
 *  4. Directly test:
 *     (A) Does fixed-W conditioning (Model 2) preserve the slope c1 on S_intra?
 *     (B) Does ln p(z) stay linear or bend upward (convex) at z = +5..+7 sigma?
 *
 * Compile: clang -O3 scripts/exp_track2_condW_tail.c -lm -o scripts/exp_track2_condW_tail
 */

#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>

#define HQC_N   17669
#define HQC_N1  46
#define HQC_B   384
#define HQC_W   67
#define HQC_WR  76
#define HQC_WE  76
#define WORDS   ((HQC_N + 63) / 64)

static uint64_t rng_s[4] = {
    0x9e3779b97f4a7c15ULL, 0xbf58476d1ce4e5b9ULL,
    0x94d049bb133111ebULL, 0x2545f4914f6cdd1dULL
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
            if (bit) {
                int p = i ^ 7;
                if (p < 64) w0 |= (1ULL << p);
                else        w1 |= (1ULL << (p - 64));
            }
        }
        rm128_cw[a][0] = w0;
        rm128_cw[a][1] = w1;
    }
}

static inline void conv_xor(uint64_t *out, const int *a, int wa, const int *b, int wb) {
    for (int i = 0; i < wa; i++) {
        int ai = a[i];
        for (int j = 0; j < wb; j++) {
            int k = ai + b[j];
            if (k >= HQC_N) k -= HQC_N;
            out[k >> 6] ^= (1ULL << (k & 63));
        }
    }
}

static inline int drm_decode_fail_randmsg(const uint64_t *err_bits, int blk_idx, int *wt_out) {
    const uint64_t *ew = err_bits + blk_idx * 6;
    int wt = __builtin_popcountll(ew[0]) + __builtin_popcountll(ew[1])
           + __builtin_popcountll(ew[2]) + __builtin_popcountll(ew[3])
           + __builtin_popcountll(ew[4]) + __builtin_popcountll(ew[5]);
    *wt_out = wt;
    if (wt < 96) return 0;

    int msg = (int)(xoshiro256ss() & 255ULL);
    uint64_t c0 = rm128_cw[msg][0], c1 = rm128_cw[msg][1];
    uint64_t rw[6] = {
        ew[0] ^ c0, ew[1] ^ c1,
        ew[2] ^ c0, ew[3] ^ c1,
        ew[4] ^ c0, ew[5] ^ c1
    };

    int32_t h[128];
    for (int i = 0; i < 128; i++) {
        int p = i ^ 7;
        int idx = p >> 6, bit = p & 63;
        h[i] = (int)((rw[idx] >> bit) & 1ULL)
             + (int)((rw[2 + idx] >> bit) & 1ULL)
             + (int)((rw[4 + idx] >> bit) & 1ULL);
    }
    for (int step = 0; step < 7; step++) {
        int32_t tmp[128];
        for (int i = 0; i < 64; i++) {
            int32_t a = h[2 * i], b = h[2 * i + 1];
            tmp[i] = a + b;
            tmp[64 + i] = a - b;
        }
        memcpy(h, tmp, sizeof(h));
    }
    h[0] -= 192;
    int best_idx = 0;
    int best_abs = h[0] < 0 ? -h[0] : h[0];
    int best_val = h[0];
    for (int i = 1; i < 128; i++) {
        int av = h[i] < 0 ? -h[i] : h[i];
        if (av > best_abs) { best_abs = av; best_idx = i; best_val = h[i]; }
    }
    int decoded = best_idx | (best_val > 0 ? 128 : 0);
    return (decoded != msg);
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

typedef struct {
    int x[HQC_W], y[HQC_W];
    double S;
    double z;
} KeySample;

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
    uint8_t used[HQC_N];
    memset(used, 0, sizeof(used));

    const int M_DIST = 100000;
    const int TRIALS = 8000; /* 8000 * 46 = 368,000 blocks/key */
    double targets[11] = {-2.5, -1.5, -0.5, 0.0, 1.0, 2.0, 3.0, 4.0, 5.0, 6.0, 99.0};
    KeySample strat[11];
    double best_dist[11];
    for (int k = 0; k < 11; k++) best_dist[k] = 1e30;
    double max_S = -1.0;

    /* Quick 3000-key pilot for mu0, sd0 */
    int x[HQC_W], y[HQC_W];
    double s1 = 0, s2 = 0;
    for (int i = 0; i < 3000; i++) {
        sample_weight(x, HQC_W, used);
        sample_weight(y, HQC_W, used);
        double S = compute_S_intra(x, y);
        s1 += S; s2 += S * S;
    }
    double mu0 = s1 / 3000.0;
    double sd0 = sqrt(s2 / 3000.0 - mu0 * mu0);

    /* Full 100,000-key scan */
    s1 = 0; s2 = 0;
    double s3 = 0, s4 = 0;
    double *S_all = (double *)malloc((size_t)M_DIST * sizeof(double));
    for (int i = 0; i < M_DIST; i++) {
        sample_weight(x, HQC_W, used);
        sample_weight(y, HQC_W, used);
        double S = compute_S_intra(x, y);
        S_all[i] = S;
        s1 += S; s2 += S * S;
        double z0 = (S - mu0) / sd0;
        for (int k = 0; k < 10; k++) {
            double d = fabs(z0 - targets[k]);
            if (d < best_dist[k]) {
                best_dist[k] = d;
                memcpy(strat[k].x, x, sizeof(x));
                memcpy(strat[k].y, y, sizeof(y));
                strat[k].S = S;
            }
        }
        if (S > max_S) {
            max_S = S;
            memcpy(strat[10].x, x, sizeof(x));
            memcpy(strat[10].y, y, sizeof(y));
            strat[10].S = S;
        }
    }
    double mu_S = s1 / M_DIST;
    double sd_S = sqrt(s2 / M_DIST - mu_S * mu_S);
    int cnt_gt3 = 0, cnt_gt4 = 0, cnt_gt5 = 0, cnt_gt6 = 0;
    for (int i = 0; i < M_DIST; i++) {
        double dz = (S_all[i] - mu_S) / sd_S;
        s3 += dz * dz * dz;
        s4 += dz * dz * dz * dz;
        if (dz > 3.0) cnt_gt3++;
        if (dz > 4.0) cnt_gt4++;
        if (dz > 5.0) cnt_gt5++;
        if (dz > 6.0) cnt_gt6++;
    }
    for (int k = 0; k < 11; k++) strat[k].z = (strat[k].S - mu_S) / sd_S;

    printf("====================================================================================================\n");
    printf("Track 2 Exp 3: HQC-1 Fixed-Total-Weight Conditioning (Model 2) & Extreme Tail (M = %d keys)\n", M_DIST);
    printf("S_intra: mu=%.1f, sigma=%.1f, skew=%+.3f, excess_kurt=%+.3f, max_z=%+.2f\n",
           mu_S, sd_S, s3 / M_DIST, s4 / M_DIST - 3.0, (max_S - mu_S) / sd_S);
    printf("Tail counts in 100k keys (vs Gaussian): >3s: %d (135), >4s: %d (3.2), >5s: %d (0.03), >6s: %d (1e-4)\n",
           cnt_gt3, cnt_gt4, cnt_gt5, cnt_gt6);
    printf("====================================================================================================\n");
    printf("   z     | p_uncond     | p(W in 6000..6180) | p(W in 6250..6450) | E[W]    SD(W)  | k=0,1,2,3+ fails\n");
    printf("---------+--------------+--------------------+--------------------+----------------+-------------------\n");
    fflush(stdout);

    double z_arr[11], lnp_unc[11], lnp_mid[11], lnp_hi[11];
    double w_unc[11], w_mid[11], w_hi[11];
    int r1[HQC_WR], r2[HQC_WR], e1[HQC_WE];
    uint64_t err[WORDS];

    for (int k = 0; k < 11; k++) {
        long long f_unc = 0, b_unc = 0;
        long long f_mid = 0, b_mid = 0;
        long long f_hi  = 0, b_hi  = 0;
        double sum_W = 0.0, sum_W2 = 0.0;
        long long hist[4] = {0, 0, 0, 0};

        for (int tr = 0; tr < TRIALS; tr++) {
            sample_weight(r1, HQC_WR, used);
            sample_weight(r2, HQC_WR, used);
            sample_weight(e1, HQC_WE, used);
            memset(err, 0, sizeof(err));
            conv_xor(err, strat[k].x, HQC_W, r2, HQC_WR);
            conv_xor(err, strat[k].y, HQC_W, r1, HQC_WR);
            for (int i = 0; i < HQC_WE; i++) err[e1[i] >> 6] ^= (1ULL << (e1[i] & 63));

            int W_tot = 0, f_tr = 0;
            for (int b = 0; b < HQC_N1; b++) {
                int wt = 0;
                f_tr += drm_decode_fail_randmsg(err, b, &wt);
                W_tot += wt;
            }
            sum_W += (double)W_tot;
            sum_W2 += (double)W_tot * (double)W_tot;
            hist[f_tr < 3 ? f_tr : 3]++;

            f_unc += f_tr; b_unc += HQC_N1;
            if (W_tot >= 6000 && W_tot <= 6180) { f_mid += f_tr; b_mid += HQC_N1; }
            if (W_tot >= 6250 && W_tot <= 6450) { f_hi  += f_tr; b_hi  += HQC_N1; }
        }
        double p_u = (double)f_unc / (double)b_unc;
        double p_m = (b_mid > 0) ? (double)f_mid / (double)b_mid : 0.0;
        double p_h = (b_hi  > 0) ? (double)f_hi  / (double)b_hi  : 0.0;
        double mW = sum_W / TRIALS;
        double sdW = sqrt(sum_W2 / TRIALS - mW * mW);

        z_arr[k] = strat[k].z;
        lnp_unc[k] = log(p_u); w_unc[k] = (double)f_unc;
        lnp_mid[k] = (p_m > 0) ? log(p_m) : -20.0; w_mid[k] = (double)f_mid;
        lnp_hi[k]  = (p_h > 0) ? log(p_h) : -20.0; w_hi[k]  = (double)f_hi;

        printf(" %+6.2f  | %.4e   | %.4e (%4lld)  | %.4e (%4lld)  | %6.1f  %5.1f  | %lld,%lld,%lld,%lld\n",
               strat[k].z, p_u, p_m, f_mid, p_h, f_hi, mW, sdW,
               hist[0], hist[1], hist[2], hist[3]);
        fflush(stdout);
    }

    double c0_u, c1_u, r2_u, c0_m, c1_m, r2_m, c0_h, c1_h, r2_h;
    wls_fit(z_arr, lnp_unc, w_unc, 11, &c0_u, &c1_u, &r2_u);
    wls_fit(z_arr, lnp_mid, w_mid, 11, &c0_m, &c1_m, &r2_m);
    wls_fit(z_arr, lnp_hi,  w_hi,  11, &c0_h, &c1_h, &r2_h);

    /* Check linearity vs convexity: compare slope on z <= 3 vs slope on z >= 3 */
    double c0_lo, c1_lo, r2_lo, c0_up, c1_up, r2_up;
    wls_fit(z_arr,     lnp_unc,     w_unc,     7, &c0_lo, &c1_lo, &r2_lo); /* z = -2.5..+3.0 */
    wls_fit(z_arr + 6, lnp_unc + 6, w_unc + 6, 5, &c0_up, &c1_up, &r2_up); /* z = +3.0..max_z */

    printf("\n====================================================================================================\n");
    printf("Slope Comparison (Unconditional vs Fixed-W Model 2 Slices):\n");
    printf("  Unconditional:       ln p(z) = %.4f + %.4f * z   (R^2 = %.4f)\n", c0_u, c1_u, r2_u);
    printf("  Fixed W [6000,6180]: ln p(z) = %.4f + %.4f * z   (R^2 = %.4f)  [retention = %.1f%%]\n",
           c0_m, c1_m, r2_m, 100.0 * c1_m / c1_u);
    printf("  Fixed W [6250,6450]: ln p(z) = %.4f + %.4f * z   (R^2 = %.4f)  [retention = %.1f%%]\n",
           c0_h, c1_h, r2_h, 100.0 * c1_h / c1_u);
    printf("Tail Linearity Check:\n");
    printf("  Bulk slope  (z in [-2.5, +3.0]): c1 = %.4f (R^2 = %.4f)\n", c1_lo, r2_lo);
    printf("  Upper tail  (z in [+3.0, max ]): c1 = %.4f (R^2 = %.4f)\n", c1_up, r2_up);
    printf("====================================================================================================\n");

    free(S_all);
    return 0;
}
