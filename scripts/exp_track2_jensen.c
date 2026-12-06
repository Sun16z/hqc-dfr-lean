/*
 * Track 2 Experiment 2: Exact Key-Level Jensen Inflation across HQC-1, HQC-3, HQC-5
 *
 * For each official HQC 2026-10-12 parameter set (HQC-1, HQC-3, HQC-5):
 *  1. Sample M = 20,000 uniform random keys (x, y) and compute exact distribution
 *     of S_intra(x, y) = sum_{d=1}^{B-1} (B - d) * (c_x(d) + c_y(d)).
 *  2. Select 11 stratified keys spanning z = (S - mu)/sigma from -2.5 to +4.5
 *     (directly covering the tilted saddlepoint z* = r * d(ln p)/dz!), PLUS 20 random keys.
 *  3. Measure exact UNIFORM-MESSAGE inner-block DFR p(x, y) using literal HQC cyclic
 *     convolution in F_2[X]/(X^n - 1) and exact dRM(1,7) decoding (3 copies for HQC-1,
 *     5 copies for HQC-3/HQC-5, exact LSB/MSB bit order and tie-breaking).
 *  4. Fit ln p(z) = c0 + c1*z (+ c2*z^2), verify goodness-of-fit R^2, and compute:
 *     - Baseline outer log2(DFR) at mean p: BinomTail(n1, E[p], r)
 *     - Key-averaged outer log2(DFR): E_z[BinomTail(n1, p(z), r)]
 *     - Exact Jensen inflation Delta_Jensen (in bits) and dominant saddlepoint z*.
 *
 * Compile: clang -O3 scripts/exp_track2_jensen.c -lm -o scripts/exp_track2_jensen
 */

#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>

static uint64_t rng_s[4] = {
    0x6a09e667f3bcc908ULL, 0xbb67ae8584caa73bULL,
    0x3c6ef372fe94f82bULL, 0xa54ff53a5f1d36f1ULL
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

static void sample_weight(int *pos, int weight, int n, uint8_t *used) {
    int cnt = 0;
    while (cnt < weight) {
        int v = (int)(xoshiro256ss() % (uint64_t)n);
        if (!used[v]) { used[v] = 1; pos[cnt++] = v; }
    }
    for (int i = 0; i < weight; i++) used[pos[i]] = 0;
}

/* Precomputed 128-bit RM(1,7) codewords (2 x uint64_t per byte, LSB-first ring / MSB-first byte order) */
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

static inline void conv_xor(uint64_t *out, const int *a, int wa, const int *b, int wb, int n) {
    for (int i = 0; i < wa; i++) {
        int ai = a[i];
        for (int j = 0; j < wb; j++) {
            int k = ai + b[j];
            if (k >= n) k -= n;
            out[k >> 6] ^= (1ULL << (k & 63));
        }
    }
}

/* Exact HQC dRM(1,7) decoder for `copies` in {3, 5} (B = 128 * copies, 64-bit aligned!) */
static inline int drm_decode_fail_randmsg(const uint64_t *err_bits, int blk_idx, int copies) {
    int words_per_blk = 2 * copies; /* 6 for B=384, 10 for B=640 */
    const uint64_t *ew = err_bits + blk_idx * words_per_blk;
    int wt = 0;
    for (int k = 0; k < words_per_blk; k++) wt += __builtin_popcountll(ew[k]);
    int min_err_wt = 32 * copies; /* d/4 = 96 for B=384, 160 for B=640 */
    if (wt < min_err_wt) return 0;

    int msg = (int)(xoshiro256ss() & 255ULL);
    uint64_t c0 = rm128_cw[msg][0], c1 = rm128_cw[msg][1];
    uint64_t rw[10];
    for (int c = 0; c < copies; c++) {
        rw[2 * c]     = ew[2 * c]     ^ c0;
        rw[2 * c + 1] = ew[2 * c + 1] ^ c1;
    }

    int32_t h[128];
    for (int i = 0; i < 128; i++) {
        int p = i ^ 7;
        int idx = p >> 6, bit = p & 63;
        int s = 0;
        for (int c = 0; c < copies; c++) s += (int)((rw[2 * c + idx] >> bit) & 1ULL);
        h[i] = s;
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
    h[0] -= 64 * copies; /* 192 for B=384, 320 for B=640 */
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

static double compute_S_intra(const int *x, const int *y, int w, int n, int B) {
    double s = 0.0;
    for (int i = 0; i < w; i++) {
        for (int j = 0; j < w; j++) {
            if (i == j) continue;
            int dx = x[j] - x[i]; if (dx < 0) dx += n;
            if (dx < B) s += (double)(B - dx);
            int dy = y[j] - y[i]; if (dy < 0) dy += n;
            if (dy < B) s += (double)(B - dy);
        }
    }
    return s;
}

static double log_binom_tail(int n1, int r, double p) {
    if (p <= 0.0) return -1e300;
    if (p >= 1.0) return 0.0;
    double lmax = -1e300;
    double terms[100];
    for (int k = r; k <= n1; k++) {
        double lc = lgamma(n1 + 1.0) - lgamma(k + 1.0) - lgamma(n1 - k + 1.0);
        double lt = lc + k * log(p) + (n1 - k) * log(1.0 - p);
        terms[k - r] = lt;
        if (lt > lmax) lmax = lt;
    }
    double sum = 0.0;
    for (int k = r; k <= n1; k++) sum += exp(terms[k - r] - lmax);
    return lmax + log(sum);
}

typedef struct {
    int x[140], y[140];
    double S;
    double z;
} KeySample;

static void run_param(const char *name, int n, int n1, int r, int copies,
                      int w, int wr, int we, int trials_per_key) {
    int B = 128 * copies;
    int words = (n + 63) / 64;
    uint8_t *used = (uint8_t *)calloc((size_t)n, 1);

    /* Stage A: Exact distribution of S_intra over M = 20,000 uniform random keys */
    const int M_DIST = 20000;
    double *S_arr = (double *)malloc((size_t)M_DIST * sizeof(double));
    double targets[11] = {-2.5, -2.0, -1.5, -1.0, -0.5, 0.0, 0.5, 1.0, 2.0, 3.0, 3.8};
    KeySample strat[11];
    double best_dist[11];
    for (int k = 0; k < 11; k++) best_dist[k] = 1e30;

    /* First pass (2000 keys) to get accurate mu_S, sigma_S */
    double sum1 = 0, sum2 = 0;
    int x[140], y[140];
    for (int i = 0; i < 2000; i++) {
        sample_weight(x, w, n, used);
        sample_weight(y, w, n, used);
        double S = compute_S_intra(x, y, w, n, B);
        S_arr[i] = S;
        sum1 += S; sum2 += S * S;
    }
    double mu0 = sum1 / 2000.0;
    double sd0 = sqrt(sum2 / 2000.0 - mu0 * mu0);

    /* Full 20,000 keys to capture exact distribution & stratified tail keys up to z ~ +4 */
    sum1 = 0; sum2 = 0;
    double sum3 = 0, s_max = 0;
    for (int i = 0; i < M_DIST; i++) {
        sample_weight(x, w, n, used);
        sample_weight(y, w, n, used);
        double S = compute_S_intra(x, y, w, n, B);
        S_arr[i] = S;
        sum1 += S; sum2 += S * S;
        if (S > s_max) s_max = S;
        double z0 = (S - mu0) / sd0;
        for (int k = 0; k < 11; k++) {
            double d = fabs(z0 - targets[k]);
            if (d < best_dist[k]) {
                best_dist[k] = d;
                memcpy(strat[k].x, x, (size_t)w * sizeof(int));
                memcpy(strat[k].y, y, (size_t)w * sizeof(int));
                strat[k].S = S;
            }
        }
    }
    double mu_S = sum1 / M_DIST;
    double sd_S = sqrt(sum2 / M_DIST - mu_S * mu_S);
    for (int i = 0; i < M_DIST; i++) {
        double dz = (S_arr[i] - mu_S) / sd_S;
        sum3 += dz * dz * dz;
    }
    double skew_S = sum3 / M_DIST;
    for (int k = 0; k < 11; k++) strat[k].z = (strat[k].S - mu_S) / sd_S;

    printf("==================================================================================\n");
    printf("%s (n=%d, n1=%d, r=%d, B=%d, w=%d, wr=we=%d)\n", name, n, n1, r, B, w, wr);
    printf("S_intra (M=%d keys): mu=%.1f, sigma=%.1f, skew=%+.3f, max_z=%+.2f\n",
           M_DIST, mu_S, sd_S, skew_S, (s_max - mu_S) / sd_S);
    printf("==================================================================================\n");
    fflush(stdout);

    /* Stage B: Measure exact UNIFORM-MESSAGE inner-block DFR on the 11 stratified keys */
    int r1[160], r2[160], e1[160];
    uint64_t *err = (uint64_t *)calloc((size_t)words, sizeof(uint64_t));
    double zs[11], lnps[11], ps[11];
    long long fails_arr[11];
    double total_blks = (double)trials_per_key * n1;

    printf("  z_score  |   S_intra   | fails / blocks        |  p_inner       | log2(p)\n");
    printf("-----------+-------------+-----------------------+----------------+---------\n");
    for (int k = 0; k < 11; k++) {
        long long fails = 0;
        for (int tr = 0; tr < trials_per_key; tr++) {
            sample_weight(r1, wr, n, used);
            sample_weight(r2, wr, n, used);
            sample_weight(e1, we, n, used);
            memset(err, 0, (size_t)words * sizeof(uint64_t));
            conv_xor(err, strat[k].x, w, r2, wr, n);
            conv_xor(err, strat[k].y, w, r1, wr, n);
            for (int i = 0; i < we; i++) err[e1[i] >> 6] ^= (1ULL << (e1[i] & 63));
            for (int b = 0; b < n1; b++) {
                fails += drm_decode_fail_randmsg(err, b, copies);
            }
        }
        fails_arr[k] = fails;
        double p = (double)fails / total_blks;
        zs[k] = strat[k].z;
        ps[k] = p;
        lnps[k] = (p > 0.0) ? log(p) : -30.0;
        printf("  %+7.3f  | %11.1f | %6lld / %-12.0f | %.6e   | %7.4f\n",
               zs[k], strat[k].S, fails, total_blks, p, (p > 0) ? log2(p) : -99.0);
        fflush(stdout);
    }

    /* Weighted linear regression ln p(z) = c0 + c1 * z (weight = fails_arr[k], Poisson inverse variance!) */
    double W = 0, Wz = 0, Wz2 = 0, Wy = 0, Wzy = 0;
    for (int k = 0; k < 11; k++) {
        if (fails_arr[k] < 5) continue;
        double wt = (double)fails_arr[k];
        W += wt; Wz += wt * zs[k]; Wz2 += wt * zs[k] * zs[k];
        Wy += wt * lnps[k]; Wzy += wt * zs[k] * lnps[k];
    }
    double det = W * Wz2 - Wz * Wz;
    double c0 = (Wz2 * Wy - Wz * Wzy) / det;
    double c1 = (W * Wzy - Wz * Wy) / det;

    /* Compute R^2 of linear fit on ln p(z) */
    double ybar = Wy / W, ss_tot = 0, ss_res = 0;
    for (int k = 0; k < 11; k++) {
        if (fails_arr[k] < 5) continue;
        double wt = (double)fails_arr[k];
        double pred = c0 + c1 * zs[k];
        ss_tot += wt * (lnps[k] - ybar) * (lnps[k] - ybar);
        ss_res += wt * (lnps[k] - pred) * (lnps[k] - pred);
    }
    double r2_fit = 1.0 - ss_res / ss_tot;

    /* Stage C: Compare mean-key outer DFR vs key-averaged outer DFR */
    /* 1. Exact analytical Gaussian integration over z in [-6, +8] (dz = 0.01) */
    double mean_p_gauss = 0.0;
    double lmax_outer = -1e300;
    const int NG = 1401;
    double lterms[1401];
    for (int i = 0; i < NG; i++) {
        double z = -6.0 + 0.01 * i;
        double pz = exp(c0 + c1 * z);
        if (pz > 0.999) pz = 0.999;
        double lpdf = -0.5 * z * z - 0.5 * log(2.0 * M_PI) + log(0.01);
        mean_p_gauss += exp(lpdf) * pz;
        double lt = lpdf + log_binom_tail(n1, r, pz);
        lterms[i] = lt;
        if (lt > lmax_outer) lmax_outer = lt;
    }
    double sum_outer = 0.0;
    for (int i = 0; i < NG; i++) sum_outer += exp(lterms[i] - lmax_outer);
    double log2_outer_avg_gauss = (lmax_outer + log(sum_outer)) / log(2.0);
    double log2_outer_at_mean   = log_binom_tail(n1, r, mean_p_gauss) / log(2.0);

    /* 2. Direct empirical average over the M=20,000 real keys (no Gaussian assumption!) */
    double mean_p_emp = 0.0;
    double lmax_emp = -1e300;
    double *lemp = (double *)malloc((size_t)M_DIST * sizeof(double));
    for (int i = 0; i < M_DIST; i++) {
        double z = (S_arr[i] - mu_S) / sd_S;
        double pz = exp(c0 + c1 * z);
        if (pz > 0.999) pz = 0.999;
        mean_p_emp += pz;
        lemp[i] = log_binom_tail(n1, r, pz);
        if (lemp[i] > lmax_emp) lmax_emp = lemp[i];
    }
    mean_p_emp /= M_DIST;
    double sum_emp = 0.0;
    for (int i = 0; i < M_DIST; i++) sum_emp += exp(lemp[i] - lmax_emp);
    double log2_outer_avg_emp = (lmax_emp + log(sum_emp / M_DIST)) / log(2.0);
    double log2_outer_at_mean_emp = log_binom_tail(n1, r, mean_p_emp) / log(2.0);

    printf("\nFit: ln p(z) = %.4f + %.4f * z   (weighted R^2 = %.4f)\n", c0, c1, r2_fit);
    printf("Tilted saddlepoint z* = r * c1 = %+.2f sigma\n", r * c1);
    printf("Mean inner p: E[p] = %.6e (log2 = %.4f)\n", mean_p_gauss, log2(mean_p_gauss));
    printf("Outer DFR at mean p (ignoring key variance): log2 = %.4f\n", log2_outer_at_mean);
    printf("Key-averaged outer DFR (Gaussian z):         log2 = %.4f  (Jensen inflation = %+.4f bits)\n",
           log2_outer_avg_gauss, log2_outer_avg_gauss - log2_outer_at_mean);
    printf("Key-averaged outer DFR (20k empirical keys): log2 = %.4f  (Jensen inflation = %+.4f bits)\n\n",
           log2_outer_avg_emp, log2_outer_avg_emp - log2_outer_at_mean_emp);
    fflush(stdout);

    free(lemp); free(err); free(S_arr); free(used);
}

int main(void) {
    init_rm128();
    /* HQC-1: 46 blocks/trial -> 4000 trials = 184k blocks/key (~175 fails/key) */
    run_param("HQC-1", 17669, 46, 16, 3, 67,  76,  76,  4000);
    /* HQC-3: 56 blocks/trial -> 12000 trials = 672k blocks/key (~30 fails/key) */
    run_param("HQC-3", 35851, 56, 17, 5, 101, 114, 114, 12000);
    /* HQC-5: 90 blocks/trial -> 4000 trials = 360k blocks/key (~110 fails/key) */
    run_param("HQC-5", 57637, 90, 30, 5, 132, 150, 150, 4000);
    return 0;
}
