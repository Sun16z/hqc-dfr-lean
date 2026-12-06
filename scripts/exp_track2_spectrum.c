/*
 * Track 2 Experiment 1: Exact Spectral / Autocorrelation Predictor of Per-Key HQC-1 DFR
 *
 * Tests the exact analytical hypothesis:
 *   E[(-1)^{e_0 ^ e_delta} | x, y] ≈ (1 - 2*wr/n)^{4w - 2(c_x(delta) + c_y(delta))} * (1 - 2*we/n)^2
 * so the intra-block error-weight variance Var(W_b | x, y) is controlled by:
 *   S_lin(x, y)   = sum_{delta=1}^{383} (384 - delta) * (c_x(delta) + c_y(delta))
 *   S_exp(x, y)   = sum_{delta=1}^{383} (384 - delta) * exp( (4*wr/n) * (c_x(delta) + c_y(delta)) )
 *   S_tri(x, y)   = sum_{delta=1}^{127} (128 - delta) * [ 3*(c(delta)) + 2*(c(128-delta)+c(128+delta)) + (c(256-delta)+c(256+delta)) ]
 *
 * Runs 200 uniform random HQC-1 keys x 5,000 trials (= 230,000 dRM blocks/key, 46M blocks total)
 * and computes Pearson r and R^2 against observed per-key inner-block DFR and Var(W_b | x, y).
 *
 * Compile: clang -O3 scripts/exp_track2_spectrum.c -lm -o scripts/exp_track2_spectrum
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
    0x243f6a8885a308d3ULL, 0x13198a2e03707344ULL,
    0xa4093822299f31d0ULL, 0x082efa98ec4e6c89ULL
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

static void sample_weight(int *pos, int weight) {
    uint8_t used[HQC_N];
    memset(used, 0, sizeof(used));
    int cnt = 0;
    while (cnt < weight) {
        int v = (int)(xoshiro256ss() % HQC_N);
        if (!used[v]) { used[v] = 1; pos[cnt++] = v; }
    }
}

/* Fast cyclic convolution into bitset out[WORDS] */
static void conv_xor(uint64_t *out, const int *a, int wa, const int *b, int wb) {
    for (int i = 0; i < wa; i++) {
        int ai = a[i];
        for (int j = 0; j < wb; j++) {
            int k = ai + b[j];
            if (k >= HQC_N) k -= HQC_N;
            out[k >> 6] ^= (1ULL << (k & 63));
        }
    }
}

/* Exact HQC-1 dRM(1,7) [384, 8, 192] decoder for m = 0 (checks if decoded byte != 0) */
static inline int drm_decode_m0_fail(const uint64_t *err_bits, int blk_idx, int *wt_out) {
    /* Block starts at bit blk_idx * 384 = blk_idx * 6 words (exact 64-bit alignment!) */
    const uint64_t *w = err_bits + blk_idx * 6;
    int wt = __builtin_popcountll(w[0]) + __builtin_popcountll(w[1])
           + __builtin_popcountll(w[2]) + __builtin_popcountll(w[3])
           + __builtin_popcountll(w[4]) + __builtin_popcountll(w[5]);
    *wt_out = wt;
    if (wt < 96) return 0; /* Necessary condition for dRM error: weight >= 96 */

    int32_t h[128];
    for (int i = 0; i < 128; i++) {
        int p = i ^ 7;
        int w0 = p >> 6, b0 = p & 63;
        int s = (int)((w[w0] >> b0) & 1ULL)
              + (int)((w[w0 + 2] >> b0) & 1ULL)
              + (int)((w[w0 + 4] >> b0) & 1ULL);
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
    h[0] -= 192;
    int best_idx = 0;
    int best_abs = h[0] < 0 ? -h[0] : h[0];
    int best_val = h[0];
    for (int i = 1; i < 128; i++) {
        int av = h[i] < 0 ? -h[i] : h[i];
        if (av > best_abs) { best_abs = av; best_idx = i; best_val = h[i]; }
    }
    int decoded = best_idx | (best_val > 0 ? 128 : 0);
    return (decoded != 0);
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

int main(void) {
    const int N_KEYS = 200;
    const int TRIALS_PER_KEY = 4000; /* 4000 * 46 = 184,000 dRM blocks/key, 36.8M blocks total */

    double *dfr_obs   = (double *)calloc(N_KEYS, sizeof(double));
    double *var_wb    = (double *)calloc(N_KEYS, sizeof(double));
    double *f_lin     = (double *)calloc(N_KEYS, sizeof(double));
    double *f_exp     = (double *)calloc(N_KEYS, sizeof(double));
    double *f_lag128  = (double *)calloc(N_KEYS, sizeof(double));
    double *f_lag128_256 = (double *)calloc(N_KEYS, sizeof(double));
    double *f_small64 = (double *)calloc(N_KEYS, sizeof(double));
    double *f_quad    = (double *)calloc(N_KEYS, sizeof(double));
    double *f_unw383  = (double *)calloc(N_KEYS, sizeof(double));
    double *f_sep_xy  = (double *)calloc(N_KEYS, sizeof(double));

    double beta = 4.0 * HQC_WR / (double)HQC_N; /* ~0.017205 */
    double rho0 = pow(1.0 - 2.0 * HQC_WR / (double)HQC_N, 4.0 * HQC_W)
                * pow(1.0 - 2.0 * HQC_WE / (double)HQC_N, 2.0);

    for (int ki = 0; ki < N_KEYS; ki++) {
        int x[HQC_W], y[HQC_W];
        sample_weight(x, HQC_W);
        sample_weight(y, HQC_W);

        /* Compute exact cyclic autocorrelation c_x[d], c_y[d] for d = 1..383 */
        int cx[384] = {0}, cy[384] = {0};
        for (int i = 0; i < HQC_W; i++) {
            for (int j = 0; j < HQC_W; j++) {
                if (i == j) continue;
                int dx = x[j] - x[i]; if (dx < 0) dx += HQC_N;
                if (dx >= 1 && dx <= 383) cx[dx]++;
                int dy = y[j] - y[i]; if (dy < 0) dy += HQC_N;
                if (dy >= 1 && dy <= 383) cy[dy]++;
            }
        }

        double s_lin = 0, s_exp = 0, s_quad = 0, s_unw = 0, s_sm64 = 0, s_sepxy = 0;
        for (int d = 1; d <= 383; d++) {
            int c = cx[d] + cy[d];
            double w_d = (double)(384 - d);
            s_lin += w_d * (double)c;
            s_exp += w_d * (exp(beta * (double)c) - 1.0);
            s_quad += w_d * (double)(c * c);
            s_unw += (double)c;
            if (d <= 64) s_sm64 += (double)c;
            /* Check if cx and cy contribute via separate exp (non-additive) vs additive */
            s_sepxy += w_d * (exp(beta * (double)cx[d]) + exp(beta * (double)cy[d]) - 2.0);
        }
        f_lin[ki] = s_lin;
        f_exp[ki] = s_exp;
        f_quad[ki] = s_quad;
        f_unw383[ki] = s_unw;
        f_small64[ki] = s_sm64;
        f_sep_xy[ki] = s_sepxy;
        f_lag128[ki] = (double)(cx[128] + cy[128]);
        f_lag128_256[ki] = (double)(cx[128] + cy[128] + cx[256] + cy[256]);

        long long fails = 0;
        double sum_w = 0.0, sum_w2 = 0.0;
        int r1[HQC_WR], r2[HQC_WR], e1[HQC_WE];
        uint64_t err[WORDS];

        for (int tr = 0; tr < TRIALS_PER_KEY; tr++) {
            sample_weight(r1, HQC_WR);
            sample_weight(r2, HQC_WR);
            sample_weight(e1, HQC_WE);
            memset(err, 0, sizeof(err));
            conv_xor(err, x, HQC_W, r2, HQC_WR);
            conv_xor(err, y, HQC_W, r1, HQC_WR);
            for (int i = 0; i < HQC_WE; i++) err[e1[i] >> 6] ^= (1ULL << (e1[i] & 63));
            for (int b = 0; b < HQC_N1; b++) {
                int wt = 0;
                fails += drm_decode_m0_fail(err, b, &wt);
                sum_w += (double)wt;
                sum_w2 += (double)wt * (double)wt;
            }
        }
        double total_blks = (double)TRIALS_PER_KEY * HQC_N1;
        dfr_obs[ki] = (double)fails / total_blks;
        double mw = sum_w / total_blks;
        var_wb[ki] = sum_w2 / total_blks - mw * mw;
    }

    double mean_dfr = 0, var_dfr = 0, min_dfr = 1.0, max_dfr = 0.0;
    double mean_v = 0, std_v = 0;
    for (int i = 0; i < N_KEYS; i++) {
        mean_dfr += dfr_obs[i];
        mean_v += var_wb[i];
        if (dfr_obs[i] < min_dfr) min_dfr = dfr_obs[i];
        if (dfr_obs[i] > max_dfr) max_dfr = dfr_obs[i];
    }
    mean_dfr /= N_KEYS; mean_v /= N_KEYS;
    for (int i = 0; i < N_KEYS; i++) {
        var_dfr += (dfr_obs[i] - mean_dfr) * (dfr_obs[i] - mean_dfr);
        std_v += (var_wb[i] - mean_v) * (var_wb[i] - mean_v);
    }
    var_dfr /= (N_KEYS - 1);
    std_v = sqrt(std_v / (N_KEYS - 1));
    double mean_cnt = mean_dfr * TRIALS_PER_KEY * HQC_N1;
    double var_cnt = var_dfr * (double)(TRIALS_PER_KEY * HQC_N1) * (double)(TRIALS_PER_KEY * HQC_N1);

    printf("==========================================================================\n");
    printf("Track 2 Exp 1: Per-Key Spectral / Autocorrelation Regression (HQC-1)\n");
    printf("Keys = %d, Trials/Key = %d (%d blocks/key, %.1fM blocks total)\n",
           N_KEYS, TRIALS_PER_KEY, TRIALS_PER_KEY * HQC_N1,
           (double)N_KEYS * TRIALS_PER_KEY * HQC_N1 / 1e6);
    printf("==========================================================================\n");
    printf("Inner-block DFR: mean = %.6e (log2 = %.4f), min = %.6e, max = %.6e (ratio = %.2fx)\n",
           mean_dfr, log2(mean_dfr), min_dfr, max_dfr, max_dfr / min_dfr);
    printf("Overdispersion Var/Mean (block fail counts) = %.3f (Poisson = 1.000)\n", var_cnt / mean_cnt);
    printf("Block weight variance Var(W_b | x, y): mean = %.4f, std = %.4f\n", mean_v, std_v);
    printf("Theoretical base rho0 = %.6f\n\n", rho0);

    printf("%-28s | r(vs DFR)   R^2(DFR) | r(vs VarWb) R^2(VarWb)\n", "Predictor");
    printf("-----------------------------+----------------------+-----------------------\n");
    struct { const char *name; double *arr; } preds[] = {
        {"Var(W_b | x, y) [empirical]", var_wb},
        {"S_lin = sum(384-d)*c(d)",     f_lin},
        {"S_exp = sum(384-d)*(e^bc-1)", f_exp},
        {"S_quad = sum(384-d)*c(d)^2",  f_quad},
        {"S_unw = sum_{1..383} c(d)",   f_unw383},
        {"S_small64 = sum_{1..64} c(d)",f_small64},
        {"S_sep_xy (separate exp)",     f_sep_xy},
        {"lag 128 only",                f_lag128},
        {"lag 128 + lag 256",           f_lag128_256},
    };
    int np = (int)(sizeof(preds) / sizeof(preds[0]));
    for (int i = 0; i < np; i++) {
        double rd = pearson_r(preds[i].arr, dfr_obs, N_KEYS);
        double rv = pearson_r(preds[i].arr, var_wb, N_KEYS);
        printf("%-28s | %+8.4f   %7.4f   | %+8.4f    %7.4f\n",
               preds[i].name, rd, rd * rd, rv, rv * rv);
    }
    return 0;
}
