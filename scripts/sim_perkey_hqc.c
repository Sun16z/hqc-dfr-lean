/*
 * Real HQC-1 (shortened n1) Per-Key DFR & Autocorrelation Red-Team Simulator
 *
 * Implements:
 *  - Exact cyclic convolution e' = x*r2 + r1*y + e in F_2[X]/(X^17669 - 1)
 *  - Exact HQC duplicated RM(1,7) [384, 8, 192] Fast Hadamard Transform decoder
 *    with exact deterministic tie-breaking (first peak of |Hadamard|)
 *  - Multi-threaded Monte Carlo across N_KEYS random keys + extreme-autocorrelation keys
 *  - Direct comparison against Model 1 and Model 2 exact DFR predictions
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
#define RM_LEN 128
#define RM_MULT 3
#define DRM_LEN 384

/* Fast xoshiro256** PRNG per thread */
typedef struct { uint64_t s[4]; } rng_t;

static inline uint64_t rotl(const uint64_t x, int k) {
    return (x << k) | (x >> (64 - k));
}

static inline uint64_t rng_next(rng_t *r) {
    const uint64_t result = rotl(r->s[1] * 5, 7) * 9;
    const uint64_t t = r->s[1] << 17;
    r->s[2] ^= r->s[0];
    r->s[3] ^= r->s[1];
    r->s[1] ^= r->s[2];
    r->s[0] ^= r->s[3];
    r->s[2] ^= t;
    r->s[3] = rotl(r->s[3], 45);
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

/* Uniformly sample `weight` distinct indices in [0, HQC_N) via Fisher-Yates on sparse table */
static void sample_fixed_weight(rng_t *rng, uint16_t *out, int weight, uint8_t *used) {
    int count = 0;
    while (count < weight) {
        uint32_t idx = (uint32_t)(rng_next(rng) % HQC_N);
        if (!used[idx]) {
            used[idx] = 1;
            out[count++] = (uint16_t)idx;
        }
    }
    for (int i = 0; i < weight; i++) used[out[i]] = 0;
}

/* Compute cyclic autocorrelation max off-zero overlap of a weight-w vector (measures clustering) */
static int key_autocorr_score(const uint16_t *v, int w) {
    /* Sum of squares of cyclic difference multiplicities (collision energy) */
    static uint8_t diff_cnt[HQC_N];
    memset(diff_cnt, 0, sizeof(diff_cnt));
    for (int i = 0; i < w; i++) {
        for (int j = i + 1; j < w; j++) {
            int d = (int)v[j] - (int)v[i];
            if (d < 0) d += HQC_N;
            diff_cnt[d]++;
            diff_cnt[HQC_N - d]++;
        }
    }
    int energy = 0;
    for (int d = 1; d < HQC_N; d++) {
        int c = diff_cnt[d];
        if (c > 1) energy += c * (c - 1);
    }
    return energy;
}

/*
 * Real HQC duplicated RM(1,7) [384, 8, 192] decoder on a 384-bit error block (transmitting 0 codeword).
 * Wait: to faithfully test Lemma 6.2 deterministic tie-breaking, we can either transmit 0 (with
 * first-peak tie breaking) OR transmit a random RM(1,7) codeword c!
 * Since RM(1,7) is linear, transmitting a random codeword c_m and decoding y = c_m + e_blk:
 *   - Hadamard transform of (-1)^(c_m + e_blk) has peak at index `m` (with sign (-1)^bit7)
 *   - Here we test BOTH:
 *     (a) zero codeword with deterministic first-peak (index 0 wins ties -> slightly optimistic for c=0)
 *     (b) random uniform RM codeword per block (exact HQC behavior!)
 * Actually, for a random codeword m in [0..255]:
 *   - The Hadamard spectrum of y = c_m + e is just a permutation + sign flip of the Hadamard
 *     spectrum of e! Specifically, for the 128 linear functions, XORing with c_m permutes
 *     indices by `idx ^ (m & 127)` and flips all signs if `(m >> 7) & 1`.
 *   - Wait: in HQC's `dRM.Decode.FindPeaks`, the decoder computes `peak_val[j] = |F[j]|` (or
 *     expanded to 256: `F[j]` for bit7=0 and `-F[j]` for bit7=1, choosing the FIRST index `j`
 *     achieving the maximum!).
 *   - Therefore, for a uniformly random `m` in [0..255], if the true codeword `m` is uniquely
 *     the maximum, it succeeds; if `T` codewords tie for maximum, with uniform `m`, it succeeds
 *     with probability `1/T` (and we can literally sample random `m` and run exact FindPeaks!).
 */
static inline int drm_decode_block_fails(const uint8_t *e_blk, uint8_t msg_byte) {
    /*
     * Compute expanded codeword c(msg_byte) + e_blk, sum over RM_MULT=3 copies,
     * and run exact 7-stage Fast Walsh-Hadamard Transform.
     */
    int16_t f[RM_LEN];
    uint8_t lin = msg_byte & 127;
    uint8_t neg = (msg_byte >> 7) & 1;

    for (int i = 0; i < RM_LEN; i++) {
        /* RM(1,7) codeword bit at position i is parity(i & lin) ^ neg */
        uint8_t cbit = (__builtin_parity((unsigned)(i & lin)) ^ neg) & 1;
        int sum_bits = (e_blk[i] ^ cbit) + (e_blk[i + 128] ^ cbit) + (e_blk[i + 256] ^ cbit);
        /* HQC maps 0 -> +1, 1 -> -1, so sum over 3 copies is 3 - 2 * sum_bits */
        f[i] = (int16_t)(3 - 2 * sum_bits);
    }

    /* 7-stage Fast Walsh-Hadamard Transform */
    for (int len = 1; len < RM_LEN; len <<= 1) {
        for (int i = 0; i < RM_LEN; i += (len << 1)) {
            for (int j = 0; j < len; j++) {
                int16_t u = f[i + j];
                int16_t v = f[i + j + len];
                f[i + j] = u + v;
                f[i + j + len] = u - v;
            }
        }
    }

    /* Exact FindPeaks deterministic tie-breaking: find first index in 0..255 with max correlation */
    /* Index idx in 0..127 has corr = f[idx]; index idx+128 has corr = -f[idx] */
    int16_t best_val = -32768;
    int best_idx = 0;
    for (int i = 0; i < RM_LEN; i++) {
        if (f[i] > best_val) { best_val = f[i]; best_idx = i; }
    }
    for (int i = 0; i < RM_LEN; i++) {
        int16_t v = (int16_t)(-f[i]);
        if (v > best_val) { best_val = v; best_idx = i + 128; }
    }
    return (best_idx != (int)msg_byte);
}

typedef struct {
    int tid;
    int n_keys;
    int trials_per_key;
    int n1;
    int t1;
    uint16_t (*keys_x)[HQC_W];
    uint16_t (*keys_y)[HQC_W];
    uint64_t *key_fails;
    uint64_t *key_block_fails;
} worker_arg_t;

static void *worker_fn(void *arg) {
    worker_arg_t *w = (worker_arg_t *)arg;
    rng_t rng;
    rng_seed(&rng, 0x20261206ULL + (uint64_t)w->tid * 0x9e3779b97f4a7c15ULL);

    uint8_t used[HQC_N];
    memset(used, 0, sizeof(used));
    uint8_t err[HQC_N];
    uint16_t r1[HQC_WR], r2[HQC_WR], e[HQC_WE];

    int n_concat = w->n1 * DRM_LEN;

    for (int k = 0; k < w->n_keys; k++) {
        const uint16_t *kx = w->keys_x[k];
        const uint16_t *ky = w->keys_y[k];
        uint64_t fails = 0;
        uint64_t blk_fails_total = 0;

        for (int tr = 0; tr < w->trials_per_key; tr++) {
            sample_fixed_weight(&rng, r1, HQC_WR, used);
            sample_fixed_weight(&rng, r2, HQC_WR, used);
            sample_fixed_weight(&rng, e, HQC_WE, used);

            memset(err, 0, (size_t)n_concat);
            /* Compute e' = x*r2 + r1*y + e mod (X^HQC_N - 1), keeping only indices < n_concat */
            for (int i = 0; i < HQC_W; i++) {
                int xi = kx[i];
                for (int j = 0; j < HQC_WR; j++) {
                    int pos = xi + r2[j];
                    if (pos >= HQC_N) pos -= HQC_N;
                    if (pos < n_concat) err[pos] ^= 1;
                }
            }
            for (int i = 0; i < HQC_W; i++) {
                int yi = ky[i];
                for (int j = 0; j < HQC_WR; j++) {
                    int pos = yi + r1[j];
                    if (pos >= HQC_N) pos -= HQC_N;
                    if (pos < n_concat) err[pos] ^= 1;
                }
            }
            for (int j = 0; j < HQC_WE; j++) {
                if (e[j] < n_concat) err[e[j]] ^= 1;
            }

            int failed_blocks = 0;
            for (int b = 0; b < w->n1; b++) {
                uint8_t msg_byte = (uint8_t)(rng_next(&rng) & 0xFF);
                if (drm_decode_block_fails(err + b * DRM_LEN, msg_byte)) {
                    failed_blocks++;
                }
            }
            blk_fails_total += (uint64_t)failed_blocks;
            if (failed_blocks > w->t1) {
                fails++;
            }
        }
        w->key_fails[k] = fails;
        w->key_block_fails[k] = blk_fails_total;
    }
    return NULL;
}

int main(void) {
    /*
     * Test regime: HQC-1 exact ring (n=17669, w=67, wr=we=76, dRM=[384,8,192]),
     * shortened outer RS [n1=26, k1=16, t1=5] (DFR around ~2^-11 to 2^-13, fast high-precision stats!)
     */
    const int n1 = 26;
    const int t1 = 5;
    const int n_threads = 8;
    const int keys_per_thread = 12; /* 96 total keys: 92 random + 4 adversarial high-autocorr keys */
    const int total_keys = n_threads * keys_per_thread;
    const int trials_per_key = 50000; /* 4.8 million total full HQC trials! */

    uint16_t (*keys_x)[HQC_W] = calloc((size_t)total_keys, sizeof(*keys_x));
    uint16_t (*keys_y)[HQC_W] = calloc((size_t)total_keys, sizeof(*keys_y));
    int *key_energy = calloc((size_t)total_keys, sizeof(int));
    uint64_t *key_fails = calloc((size_t)total_keys, sizeof(uint64_t));
    uint64_t *key_blk_fails = calloc((size_t)total_keys, sizeof(uint64_t));

    rng_t mrng;
    rng_seed(&mrng, 0xCAFEBABE2026ULL);
    uint8_t used[HQC_N];
    memset(used, 0, sizeof(used));

    /* Generate 92 uniform random keys */
    for (int k = 0; k < total_keys - 4; k++) {
        sample_fixed_weight(&mrng, keys_x[k], HQC_W, used);
        sample_fixed_weight(&mrng, keys_y[k], HQC_W, used);
        key_energy[k] = key_autocorr_score(keys_x[k], HQC_W) + key_autocorr_score(keys_y[k], HQC_W);
    }
    /* Generate 4 adversarial high-autocorrelation keys (arithmetic progression / contiguous blocks!) */
    /* Key -4: contiguous block [0..66] for both x and y (maximum possible autocorrelation!) */
    for (int i = 0; i < HQC_W; i++) { keys_x[total_keys - 4][i] = (uint16_t)i; keys_y[total_keys - 4][i] = (uint16_t)i; }
    /* Key -3: stride-2 arithmetic progression [0, 2, 4, ...] */
    for (int i = 0; i < HQC_W; i++) { keys_x[total_keys - 3][i] = (uint16_t)(2 * i); keys_y[total_keys - 3][i] = (uint16_t)(2 * i); }
    /* Key -2: stride-128 (aligned with RM(1,7) block length 128!) */
    for (int i = 0; i < HQC_W; i++) { keys_x[total_keys - 2][i] = (uint16_t)((128 * i) % HQC_N); keys_y[total_keys - 2][i] = (uint16_t)((128 * i) % HQC_N); }
    /* Key -1: stride-384 (aligned with dRM block length 384!) */
    for (int i = 0; i < HQC_W; i++) { keys_x[total_keys - 1][i] = (uint16_t)((384 * i) % HQC_N); keys_y[total_keys - 1][i] = (uint16_t)((384 * i) % HQC_N); }
    for (int k = total_keys - 4; k < total_keys; k++) {
        key_energy[k] = key_autocorr_score(keys_x[k], HQC_W) + key_autocorr_score(keys_y[k], HQC_W);
    }

    printf("Running %d keys x %d trials = %.2fM real HQC trials (n=17669, n1=%d, t1=%d, dRM=[384,8,192])...\n",
           total_keys, trials_per_key, (double)total_keys * trials_per_key / 1e6, n1, t1);
    fflush(stdout);

    pthread_t threads[8];
    worker_arg_t args[8];
    for (int t = 0; t < n_threads; t++) {
        args[t].tid = t;
        args[t].n_keys = keys_per_thread;
        args[t].trials_per_key = trials_per_key;
        args[t].n1 = n1;
        args[t].t1 = t1;
        args[t].keys_x = keys_x + t * keys_per_thread;
        args[t].keys_y = keys_y + t * keys_per_thread;
        args[t].key_fails = key_fails + t * keys_per_thread;
        args[t].key_block_fails = key_blk_fails + t * keys_per_thread;
        pthread_create(&threads[t], NULL, worker_fn, &args[t]);
    }
    for (int t = 0; t < n_threads; t++) pthread_join(threads[t], NULL);

    /* Summarize 92 random keys */
    uint64_t tot_rand_fails = 0, tot_rand_blk = 0;
    uint64_t min_f = UINT64_MAX, max_f = 0;
    int n_rand = total_keys - 4;
    for (int k = 0; k < n_rand; k++) {
        tot_rand_fails += key_fails[k];
        tot_rand_blk += key_blk_fails[k];
        if (key_fails[k] < min_f) min_f = key_fails[k];
        if (key_fails[k] > max_f) max_f = key_fails[k];
    }
    double avg_dfr = (double)tot_rand_fails / ((double)n_rand * trials_per_key);
    double avg_blk_dfr = (double)tot_rand_blk / ((double)n_rand * trials_per_key * n1);
    double mean_f = (double)tot_rand_fails / n_rand;
    double var_f = 0.0;
    for (int k = 0; k < n_rand; k++) {
        double diff = (double)key_fails[k] - mean_f;
        var_f += diff * diff;
    }
    var_f /= (n_rand - 1);

    printf("\n=== RANDOM KEYS SUMMARY (92 uniform keys, %llu total failures) ===\n", (unsigned long long)tot_rand_fails);
    printf("  Observed Avg Inner Block DFR : %.6e (log2 = %.4f)\n", avg_blk_dfr, log2(avg_blk_dfr));
    printf("  Observed Avg Concat DFR      : %.6e (log2 = %.4f)\n", avg_dfr, log2(avg_dfr));
    printf("  Per-key failures (out of %d): mean=%.2f, std=%.2f (Poisson expected std=%.2f), min=%llu, max=%llu\n",
           trials_per_key, mean_f, sqrt(var_f), sqrt(mean_f), (unsigned long long)min_f, (unsigned long long)max_f);
    printf("  Overdispersion ratio (Var / Mean): %.3f (1.00 = pure Poisson, >1 = real key-to-key variance)\n",
           var_f / mean_f);

    printf("\n=== ADVERSARIAL / HIGH-AUTOCORRELATION KEYS ===\n");
    const char *labels[4] = {"Contiguous [0..66]", "Stride-2 [0,2,4..]", "Stride-128 (RM-aligned!)", "Stride-384 (dRM-aligned!)"};
    for (int i = 0; i < 4; i++) {
        int k = total_keys - 4 + i;
        double dfr_k = (double)key_fails[k] / trials_per_key;
        double blk_k = (double)key_blk_fails[k] / ((double)trials_per_key * n1);
        printf("  %-26s | energy=%6d | fails=%6llu / %d | DFR=%.4e (log2=%.3f) | ratio vs avg = %.2fx | blk_log2=%.3f\n",
               labels[i], key_energy[k], (unsigned long long)key_fails[k], trials_per_key,
               dfr_k, (dfr_k > 0 ? log2(dfr_k) : -999.0), dfr_k / avg_dfr, log2(blk_k));
    }

    free(keys_x); free(keys_y); free(key_energy); free(key_fails); free(key_blk_fails);
    return 0;
}
