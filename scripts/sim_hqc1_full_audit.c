/*
 * Full Unmodified HQC-1 (n=17669, n1=46, t1=15, dRM=[384,8,192], w=67, wr=we=76)
 * Empirical Red-Team Audit:
 *  1) 92 uniform random keys x 20,000 trials = 1.84M full HQC-1 decryptions (84.64M dRM blocks)
 *     - Measures per-key inner-block failure overdispersion (Var/Mean vs Poisson=1.0)
 *     - Measures exact empirical distribution of failed_blocks (0,1,2,3,4,5+) vs Binomial(46, p_obs)
 *  2) 4 valid weight-67 high-autocorrelation keys x 20,000 trials on FULL UNMODIFIED HQC-1 (t1=15!)
 *     - Directly tests whether valid HQC-1 keys break the 2^-127.9 DFR claim by >120 orders of magnitude!
 */

#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>
#include <pthread.h>

#define HQC_N 17669
#define HQC_W 67
#define HQC_WR 76
#define HQC_WE 76
#define HQC_N1 46
#define HQC_T1 15
#define RM_LEN 128
#define DRM_LEN 384
#define N_CONCAT (HQC_N1 * DRM_LEN) /* 17664 */

typedef struct { uint64_t s[4]; } rng_t;

static inline uint64_t rotl(const uint64_t x, int k) { return (x << k) | (x >> (64 - k)); }

static inline uint64_t rng_next(rng_t *r) {
    const uint64_t result = rotl(r->s[1] * 5, 7) * 9;
    const uint64_t t = r->s[1] << 17;
    r->s[2] ^= r->s[0]; r->s[3] ^= r->s[1]; r->s[1] ^= r->s[2]; r->s[0] ^= r->s[3];
    r->s[2] ^= t; r->s[3] = rotl(r->s[3], 45);
    return result;
}

static void rng_seed(rng_t *r, uint64_t seed) {
    for (int i = 0; i < 4; i++) {
        seed += 0x9e3779b97f4a7c15ULL;
        uint64_t z = seed;
        z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
        z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
        r->s[i] = z ^ (z >> 31);
    }
}

static void sample_fixed_weight(rng_t *rng, uint16_t *out, int weight, uint8_t *used) {
    int count = 0;
    while (count < weight) {
        uint32_t idx = (uint32_t)(rng_next(rng) % HQC_N);
        if (!used[idx]) { used[idx] = 1; out[count++] = (uint16_t)idx; }
    }
    for (int i = 0; i < weight; i++) used[out[i]] = 0;
}

static inline int drm_decode_block_fails(const uint8_t *e_blk, uint8_t msg_byte) {
    int32_t h[RM_LEN];
    uint8_t lin = msg_byte & 127;
    uint8_t neg = (msg_byte >> 7) & 1;

    /* Exact HQC v5.1 Spec pp. 34-37: MSB-first byte bit order (p = i ^ 7) + ExpandAndSum */
    for (int i = 0; i < RM_LEN; i++) {
        int p = i ^ 7;
        uint8_t cbit = (__builtin_parity((unsigned)(i & lin)) ^ neg) & 1;
        h[i] = (int32_t)((e_blk[p] ^ cbit) + (e_blk[p + 128] ^ cbit) + (e_blk[p + 256] ^ cbit));
    }

    /* 7-stage Hadamard transform matching Spec p. 36 */
    for (int step = 0; step < 7; step++) {
        int32_t tmp[RM_LEN];
        for (int i = 0; i < 64; i++) {
            int32_t a = h[2 * i], b = h[2 * i + 1];
            tmp[i] = a + b;
            tmp[64 + i] = a - b;
        }
        memcpy(h, tmp, sizeof(h));
    }
    h[0] -= 192;

    /* Exact first-peak tie-breaking: strict '>' over i = 0..127, positive peak sets bit 7 (0x80) */
    int best_idx = 0;
    int32_t best_val = h[0];
    int32_t best_abs = best_val < 0 ? -best_val : best_val;
    for (int i = 1; i < RM_LEN; i++) {
        int32_t av = h[i] < 0 ? -h[i] : h[i];
        if (av > best_abs) { best_abs = av; best_idx = i; best_val = h[i]; }
    }
    int decoded = best_idx | (best_val > 0 ? 128 : 0);
    return (decoded != (int)msg_byte);
}

typedef struct {
    int tid;
    int n_keys;
    int trials_per_key;
    uint16_t (*keys_x)[HQC_W];
    uint16_t (*keys_y)[HQC_W];
    uint64_t *key_fails;
    uint64_t *key_blk_fails;
    uint64_t hist[HQC_N1 + 1]; /* histogram of failed_blocks for random keys */
    int is_adv_thread;
} worker_arg_t;

static void *worker_fn(void *arg) {
    worker_arg_t *w = (worker_arg_t *)arg;
    rng_t rng;
    rng_seed(&rng, 0x20261207ULL + (uint64_t)w->tid * 0x9e3779b97f4a7c15ULL);

    uint8_t used[HQC_N];
    memset(used, 0, sizeof(used));
    uint8_t err[N_CONCAT];
    uint16_t r1[HQC_WR], r2[HQC_WR], e[HQC_WE];

    for (int k = 0; k < w->n_keys; k++) {
        const uint16_t *kx = w->keys_x[k];
        const uint16_t *ky = w->keys_y[k];
        uint64_t fails = 0, blk_tot = 0;
        int track_hist = (!w->is_adv_thread) || (k < w->n_keys - 4);

        for (int tr = 0; tr < w->trials_per_key; tr++) {
            sample_fixed_weight(&rng, r1, HQC_WR, used);
            sample_fixed_weight(&rng, r2, HQC_WR, used);
            sample_fixed_weight(&rng, e, HQC_WE, used);

            memset(err, 0, N_CONCAT);
            for (int i = 0; i < HQC_W; i++) {
                int xi = kx[i];
                for (int j = 0; j < HQC_WR; j++) {
                    int pos = xi + r2[j];
                    if (pos >= HQC_N) pos -= HQC_N;
                    if (pos < N_CONCAT) err[pos] ^= 1;
                }
            }
            for (int i = 0; i < HQC_W; i++) {
                int yi = ky[i];
                for (int j = 0; j < HQC_WR; j++) {
                    int pos = yi + r1[j];
                    if (pos >= HQC_N) pos -= HQC_N;
                    if (pos < N_CONCAT) err[pos] ^= 1;
                }
            }
            for (int j = 0; j < HQC_WE; j++) {
                if (e[j] < N_CONCAT) err[e[j]] ^= 1;
            }

            int failed_blocks = 0;
            for (int b = 0; b < HQC_N1; b++) {
                uint8_t msg_byte = (uint8_t)(rng_next(&rng) & 0xFF);
                if (drm_decode_block_fails(err + b * DRM_LEN, msg_byte)) failed_blocks++;
            }
            blk_tot += (uint64_t)failed_blocks;
            if (track_hist) w->hist[failed_blocks]++;
            if (failed_blocks > HQC_T1) fails++;
        }
        w->key_fails[k] = fails;
        w->key_blk_fails[k] = blk_tot;
    }
    return NULL;
}

static double log_comb(int n, int k) {
    return lgamma(n + 1.0) - lgamma(k + 1.0) - lgamma(n - k + 1.0);
}

int main(void) {
    const int n_threads = 8;
    const int keys_per_thread = 12; /* 96 total: 92 random + 4 adversarial */
    const int total_keys = n_threads * keys_per_thread;
    const int trials_per_key = 20000; /* 1.84M random trials + 80k adversarial trials */

    uint16_t (*keys_x)[HQC_W] = calloc((size_t)total_keys, sizeof(*keys_x));
    uint16_t (*keys_y)[HQC_W] = calloc((size_t)total_keys, sizeof(*keys_y));
    uint64_t *key_fails = calloc((size_t)total_keys, sizeof(uint64_t));
    uint64_t *key_blk_fails = calloc((size_t)total_keys, sizeof(uint64_t));

    rng_t mrng;
    rng_seed(&mrng, 0xCAFEBABE2026ULL);
    uint8_t used[HQC_N];
    memset(used, 0, sizeof(used));

    for (int k = 0; k < total_keys - 4; k++) {
        sample_fixed_weight(&mrng, keys_x[k], HQC_W, used);
        sample_fixed_weight(&mrng, keys_y[k], HQC_W, used);
    }
    for (int i = 0; i < HQC_W; i++) { keys_x[total_keys - 4][i] = (uint16_t)i; keys_y[total_keys - 4][i] = (uint16_t)i; }
    for (int i = 0; i < HQC_W; i++) { keys_x[total_keys - 3][i] = (uint16_t)(2 * i); keys_y[total_keys - 3][i] = (uint16_t)(2 * i); }
    for (int i = 0; i < HQC_W; i++) { keys_x[total_keys - 2][i] = (uint16_t)((128 * i) % HQC_N); keys_y[total_keys - 2][i] = (uint16_t)((128 * i) % HQC_N); }
    for (int i = 0; i < HQC_W; i++) { keys_x[total_keys - 1][i] = (uint16_t)((384 * i) % HQC_N); keys_y[total_keys - 1][i] = (uint16_t)((384 * i) % HQC_N); }

    printf("Running FULL UNMODIFIED HQC-1 (n=17669, n1=46, t1=15, dRM=[384,8,192]): %d keys x %d trials...\n",
           total_keys, trials_per_key);
    fflush(stdout);

    pthread_t threads[8];
    worker_arg_t args[8];
    for (int t = 0; t < n_threads; t++) {
        memset(&args[t], 0, sizeof(args[t]));
        args[t].tid = t;
        args[t].n_keys = keys_per_thread;
        args[t].trials_per_key = trials_per_key;
        args[t].keys_x = keys_x + t * keys_per_thread;
        args[t].keys_y = keys_y + t * keys_per_thread;
        args[t].key_fails = key_fails + t * keys_per_thread;
        args[t].key_blk_fails = key_blk_fails + t * keys_per_thread;
        args[t].is_adv_thread = (t == n_threads - 1);
        pthread_create(&threads[t], NULL, worker_fn, &args[t]);
    }
    for (int t = 0; t < n_threads; t++) pthread_join(threads[t], NULL);

    uint64_t hist[HQC_N1 + 1];
    memset(hist, 0, sizeof(hist));
    for (int t = 0; t < n_threads; t++) {
        for (int b = 0; b <= HQC_N1; b++) hist[b] += args[t].hist[b];
    }

    int n_rand = total_keys - 4;
    double tot_trials = (double)n_rand * trials_per_key;
    uint64_t tot_blk = 0;
    for (int k = 0; k < n_rand; k++) tot_blk += key_blk_fails[k];
    double p_obs = (double)tot_blk / (tot_trials * HQC_N1);

    /* Per-key block failure overdispersion */
    double mean_kb = (double)tot_blk / n_rand;
    double var_kb = 0.0;
    uint64_t min_kb = UINT64_MAX, max_kb = 0;
    for (int k = 0; k < n_rand; k++) {
        double d = (double)key_blk_fails[k] - mean_kb;
        var_kb += d * d;
        if (key_blk_fails[k] < min_kb) min_kb = key_blk_fails[k];
        if (key_blk_fails[k] > max_kb) max_kb = key_blk_fails[k];
    }
    var_kb /= (n_rand - 1);

    printf("\n=== 1. FULL HQC-1 UNIFORM RANDOM KEYS (92 keys, %.2fM trials, %.2fM dRM blocks) ===\n",
           tot_trials / 1e6, tot_trials * HQC_N1 / 1e6);
    printf("  Observed inner-block DFR p_obs   : %.6e (log2 = %.4f, Spec Prop 6.1.4 = -9.8227)\n", p_obs, log2(p_obs));
    printf("  Per-key block fails (of 920,000) : mean=%.1f, std=%.2f (Poisson std=%.2f), min=%llu, max=%llu\n",
           mean_kb, sqrt(var_kb), sqrt(mean_kb), (unsigned long long)min_kb, (unsigned long long)max_kb);
    printf("  Per-key Overdispersion (Var/Mean): %.3f  (1.00 = no key variance, >1.00 = real key-dependent DFR!)\n",
           var_kb / mean_kb);

    printf("\n=== 2. INTER-BLOCK CORRELATION ON UNIFORM RANDOM KEYS (Observed vs Independent Binomial) ===\n");
    for (int b = 0; b <= 6; b++) {
        double exp_cnt = tot_trials * exp(log_comb(HQC_N1, b) + b * log(p_obs) + (HQC_N1 - b) * log(1.0 - p_obs));
        printf("  failed_blocks = %d : observed = %9llu | independent Binom(46, p_obs) = %10.2f | ratio = %.3f\n",
               b, (unsigned long long)hist[b], exp_cnt, (exp_cnt > 0.01 ? (double)hist[b] / exp_cnt : 0.0));
    }

    printf("\n=== 3. FULL UNMODIFIED HQC-1 (n1=46, t1=15, Spec DFR=2^-127.9) ON VALID WEIGHT-67 KEYS ===\n");
    const char *labels[4] = {"Contiguous [0..66]", "Stride-2 [0,2,4..]", "Stride-128 (RM-aligned)", "Stride-384 (dRM-aligned)"};
    for (int i = 0; i < 4; i++) {
        int k = total_keys - 4 + i;
        double dfr_k = (double)key_fails[k] / trials_per_key;
        double blk_k = (double)key_blk_fails[k] / ((double)trials_per_key * HQC_N1);
        printf("  %-25s | FULL HQC-1 fails = %5llu / %d | DFR = %.5f (log2 = %7.3f) | blk_log2 = %.3f\n",
               labels[i], (unsigned long long)key_fails[k], trials_per_key,
               dfr_k, (dfr_k > 0 ? log2(dfr_k) : -999.0), log2(blk_k));
    }

    free(keys_x); free(keys_y); free(key_fails); free(key_blk_fails);
    return 0;
}
