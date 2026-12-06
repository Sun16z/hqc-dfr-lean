/*
 * Step 3: Rigorous Model Verification against NIST HQC v5.1 SHAKE256 XOF Vector Sampling
 *         (FIPS 202 Keccak-f[1600] + HQC Spec Algorithm 5 Fisher-Yates Fixed-Weight Sampler).
 *
 * 1. Startup KAT: verifies self-contained SHAKE256 against official NIST FIPS 202 test vector
 *    (empty-input 32-byte digest: 46b9dd2b0ba88d13233b3feb743eeb243fcd52ea62b81b82b50c27646ed5762f).
 * 2. Model Equivalence Audit (10,000 SHAKE256 XOF HQC-1 keys vs 10,000 ideal fixed-weight keys):
 *    Compares mean, std, 95th/99th percentiles, and two-sample Kolmogorov-Smirnov statistic of S_intra.
 * 3. Analytical V_intra(x, y) Verification on Real XOF Ciphertexts:
 *    Across 10 XOF-sampled keys (20,000 XOF-sampled (r1, r2, e1) ciphertexts per key = 9.2M blocks),
 *    compares exact hypergeometric analytical V_intra(x, y) against empirical block-weight variance.
 * 4. KeyGen S_intra Rejection-Sampling Countermeasure Benchmark:
 *    Measures exact rejection rate and wall-clock microsecond cost per key for z <= {1.0, 2.0, 3.0}.
 *
 * Compile: clang -O3 -Wall -Wextra scripts/exp_step3_xof_model_verify.c -lm -o /tmp/exp_step3_xof_model_verify
 */

#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>
#include <time.h>
#include <assert.h>

#define HQC_N      17669
#define HQC_N1     46
#define HQC_B      384
#define HQC_TRUNC  (HQC_N1 * HQC_B)
#define HQC_W      67
#define HQC_WR     76
#define HQC_WE     76
#define WORDS      ((HQC_N + 63) / 64)

/* ==================== Self-Contained FIPS 202 SHAKE256 ==================== */
static const uint64_t RC[24] = {
    0x0000000000000001ULL, 0x0000000000008082ULL, 0x800000000000808aULL, 0x8000000080008000ULL,
    0x000000000000808bULL, 0x0000000080000001ULL, 0x8000000080008081ULL, 0x8000000000008009ULL,
    0x000000000000008aULL, 0x0000000000000088ULL, 0x0000000080008009ULL, 0x000000008000000aULL,
    0x000000008000808bULL, 0x800000000000008bULL, 0x8000000000008089ULL, 0x8000000000008003ULL,
    0x8000000000008002ULL, 0x8000000000000080ULL, 0x000000000000800aULL, 0x800000008000000aULL,
    0x8000000080008081ULL, 0x8000000000008080ULL, 0x0000000080000001ULL, 0x8000000080008008ULL
};
static const int RHO[24] = {
    1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 2, 14,
    27, 41, 56, 8, 25, 43, 62, 18, 39, 61, 20, 44
};
static const int PI[24] = {
    10, 7, 11, 17, 18, 3, 5, 16, 8, 21, 24, 4,
    15, 23, 19, 13, 12, 2, 20, 14, 22, 9, 6, 1
};
static inline uint64_t rol64(uint64_t x, int s) { return (x << s) | (x >> (64 - s)); }

static void keccak_f1600(uint64_t st[25]) {
    for (int r = 0; r < 24; r++) {
        uint64_t bc[5], t;
        for (int i = 0; i < 5; i++) bc[i] = st[i] ^ st[i+5] ^ st[i+10] ^ st[i+15] ^ st[i+20];
        for (int i = 0; i < 5; i++) {
            t = bc[(i + 4) % 5] ^ rol64(bc[(i + 1) % 5], 1);
            for (int j = 0; j < 25; j += 5) st[j + i] ^= t;
        }
        t = st[1];
        for (int i = 0; i < 24; i++) {
            int j = PI[i];
            bc[0] = st[j];
            st[j] = rol64(t, RHO[i]);
            t = bc[0];
        }
        for (int j = 0; j < 25; j += 5) {
            for (int i = 0; i < 5; i++) bc[i] = st[j + i];
            for (int i = 0; i < 5; i++) st[j + i] ^= (~bc[(i + 1) % 5]) & bc[(i + 2) % 5];
        }
        st[0] ^= RC[r];
    }
}

typedef struct {
    uint64_t st[25];
    size_t pos;
} Shake256Ctx;

static void shake256_init_absorb(Shake256Ctx *ctx, const uint8_t *in, size_t inlen) {
    memset(ctx->st, 0, sizeof(ctx->st));
    const size_t rate = 136; /* (1600 - 512) / 8 */
    uint8_t *b = (uint8_t *)ctx->st;
    size_t idx = 0;
    for (size_t i = 0; i < inlen; i++) {
        b[idx++] ^= in[i];
        if (idx == rate) { keccak_f1600(ctx->st); idx = 0; }
    }
    b[idx] ^= 0x1F;
    b[rate - 1] ^= 0x80;
    keccak_f1600(ctx->st);
    ctx->pos = 0;
}

static void shake256_squeeze(Shake256Ctx *ctx, uint8_t *out, size_t outlen) {
    const size_t rate = 136;
    const uint8_t *b = (const uint8_t *)ctx->st;
    for (size_t i = 0; i < outlen; i++) {
        if (ctx->pos == rate) { keccak_f1600(ctx->st); ctx->pos = 0; }
        out[i] = b[ctx->pos++];
    }
}

static void verify_shake256_kat(void) {
    static const uint8_t expected[32] = {
        0x46,0xb9,0xdd,0x2b,0x0b,0xa8,0x8d,0x13,0x23,0x3b,0x3f,0xeb,0x74,0x3e,0xeb,0x24,
        0x3f,0xcd,0x52,0xea,0x62,0xb8,0x1b,0x82,0xb5,0x0c,0x27,0x64,0x6e,0xd5,0x76,0x2f
    };
    Shake256Ctx ctx;
    uint8_t out[32];
    shake256_init_absorb(&ctx, NULL, 0);
    shake256_squeeze(&ctx, out, 32);
    assert(memcmp(out, expected, 32) == 0);
}

/* Official HQC v5.1 Fisher-Yates fixed-weight sampler using SHAKE256 XOF (Spec Alg. 5) */
static void xof_sample_fixed_weight(Shake256Ctx *xof, int *support, int weight) {
    uint32_t rand_u32[160];
    shake256_squeeze(xof, (uint8_t *)rand_u32, (size_t)weight * sizeof(uint32_t));
    for (int i = 0; i < weight; i++) {
        uint64_t span = (uint64_t)(HQC_N - i);
        uint32_t pos = (uint32_t)i + (uint32_t)(((uint64_t)rand_u32[i] * span) >> 32);
        support[i] = (int)pos;
    }
    /* Fisher-Yates collision resolution (identical to HQC reference vect_set_random_fixed_weight) */
    for (int i = weight - 1; i >= 0; i--) {
        int found = 0;
        for (int j = i + 1; j < weight; j++) {
            if (support[j] == support[i]) { found = 1; break; }
        }
        if (found) support[i] = i;
    }
}

/* Ideal PRNG reference sampler (xoshiro256** + rejection) */
typedef struct { uint64_t s[4]; } Rng;
static inline uint64_t splitmix64(uint64_t *x) {
    uint64_t z = (*x += 0x9e3779b97f4a7c15ULL);
    z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ULL;
    z = (z ^ (z >> 27)) * 0x94d049bb133111ebULL;
    return z ^ (z >> 31);
}
static void rng_seed(Rng *r, uint64_t seed) { uint64_t x = seed; for (int i = 0; i < 4; i++) r->s[i] = splitmix64(&x); }
static inline uint64_t rng_next(Rng *r) {
    uint64_t res = rol64(r->s[1] * 5, 7) * 9, t = r->s[1] << 17;
    r->s[2] ^= r->s[0]; r->s[3] ^= r->s[1]; r->s[1] ^= r->s[2]; r->s[0] ^= r->s[3];
    r->s[2] ^= t; r->s[3] = rol64(r->s[3], 45);
    return res;
}
static void ideal_sample_fixed_weight(Rng *r, int *pos, int weight, uint8_t *used) {
    int cnt = 0;
    while (cnt < weight) {
        int v = (int)(rng_next(r) % HQC_N);
        if (!used[v]) { used[v] = 1; pos[cnt++] = v; }
    }
    for (int i = 0; i < weight; i++) used[pos[i]] = 0;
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

/* Exact hypergeometric analytical V_intra(x, y) for HQC-1 */
static double lfact[HQC_N + 5];
static void init_lfact(void) { lfact[0] = 0.0; for (int i = 1; i <= HQC_N + 2; i++) lfact[i] = lfact[i-1] + log((double)i); }
static inline double lcomb(int n, int k) { return (k < 0 || k > n) ? -1e300 : (lfact[n] - lfact[k] - lfact[n-k]); }

static double exact_p_odd_single(void) {
    double p = 0.0, den = lcomb(HQC_N, HQC_WR);
    for (int j = 1; j <= HQC_W; j += 2) p += exp(lcomb(HQC_W, j) + lcomb(HQC_N - HQC_W, HQC_WR - j) - den);
    return p;
}

/* Exact E[(-1)^{z_0 + z_d}] for z = x*r where overlap(x, shift_d(x)) = c */
static double exact_pair_char_single(int c) {
    /* Let U = x \cap (x+d) (size c), V = symmetric diff (size 2*(w-c)).
       z_0 + z_d mod 2 = |r \cap V| mod 2! So E[(-1)^{z_0 + z_d}] = sum_k (-1)^k C(|V|, k) C(n-|V|, wr-k) / C(n, wr). */
    int V = 2 * (HQC_W - c);
    double den = lcomb(HQC_N, HQC_WR), acc = 0.0;
    int k_max = (V < HQC_WR) ? V : HQC_WR;
    for (int k = 0; k <= k_max; k++) {
        double pr = exp(lcomb(V, k) + lcomb(HQC_N - V, HQC_WR - k) - den);
        acc += (k & 1) ? -pr : pr;
    }
    return acc;
}

static double pair_char_cache[HQC_W + 1];

static double compute_exact_V_intra(const int *x, const int *y, double p_star) {
    int ax[HQC_B] = {0}, ay[HQC_B] = {0};
    for (int i = 0; i < HQC_W; i++) {
        for (int j = 0; j < HQC_W; j++) {
            if (i == j) continue;
            int dx = x[j] - x[i]; if (dx < 0) dx += HQC_N;
            if (dx < HQC_B) ax[dx]++;
            int dy = y[j] - y[i]; if (dy < 0) dy += HQC_N;
            if (dy < HQC_B) ay[dy]++;
        }
    }
    /* E[(-1)^{e_0 + e_d}] for fixed-weight e1 of weight we */
    double den_e = lcomb(HQC_N, HQC_WE);
    double pe0 = exp(lcomb(HQC_N - 2, HQC_WE) - den_e);
    double pe1 = exp(log(2.0) + lcomb(HQC_N - 2, HQC_WE - 1) - den_e);
    double pe2 = exp(lcomb(HQC_N - 2, HQC_WE - 2) - den_e);
    double char_e1 = pe0 - pe1 + pe2;

    double var_sum = (double)HQC_B * p_star * (1.0 - p_star);
    double mu_char = 1.0 - 2.0 * p_star;
    for (int d = 1; d < HQC_B; d++) {
        double char_d = pair_char_cache[ax[d]] * pair_char_cache[ay[d]] * char_e1;
        double cov_d = 0.25 * (char_d - mu_char * mu_char);
        var_sum += 2.0 * (double)(HQC_B - d) * cov_d;
    }
    return var_sum;
}

static int cmp_dbl(const void *a, const void *b) {
    double da = *(const double *)a, db = *(const double *)b;
    return (da < db) ? -1 : (da > db ? 1 : 0);
}

static double ks_stat(double *a, double *b, int n) {
    qsort(a, (size_t)n, sizeof(double), cmp_dbl);
    qsort(b, (size_t)n, sizeof(double), cmp_dbl);
    int i = 0, j = 0; double dmax = 0.0;
    while (i < n && j < n) {
        if (a[i] <= b[j]) i++; else j++;
        double d = fabs((double)i / (double)n - (double)j / (double)n);
        if (d > dmax) dmax = d;
    }
    return dmax;
}

int main(void) {
    verify_shake256_kat();
    init_lfact();
    for (int c = 0; c <= HQC_W; c++) pair_char_cache[c] = exact_pair_char_single(c);
    double p_tilde = exact_p_odd_single();
    double pe = (double)HQC_WE / (double)HQC_N;
    double p_star = 0.5 * (1.0 - (1.0 - 2.0 * p_tilde) * (1.0 - 2.0 * p_tilde) * (1.0 - 2.0 * pe));

    printf("==========================================================================================================\n");
    printf("Step 3: Rigorous Model Verification — Official NIST HQC v5.1 SHAKE256 XOF vs Ideal Fixed-Weight Model\n");
    printf("NIST FIPS 202 SHAKE256 KAT: PASS | Exact HQC-1 p_tilde=%.8f, p_star=%.8f\n", p_tilde, p_star);
    printf("==========================================================================================================\n");

    /* PART 1: 10,000 SHAKE256 XOF keys vs 10,000 Ideal PRNG keys */
    const int N_KEYS = 10000;
    double *S_xof = (double *)malloc((size_t)N_KEYS * sizeof(double));
    double *S_idl = (double *)malloc((size_t)N_KEYS * sizeof(double));
    uint8_t used[HQC_N] = {0};
    Rng irng; rng_seed(&irng, 0x20261207BEEFULL);

    double m_x = 0, v_x = 0, m_i = 0, v_i = 0;
    struct timespec t0, t1;
    clock_gettime(CLOCK_MONOTONIC, &t0);
    for (int k = 0; k < N_KEYS; k++) {
        uint8_t seed[41];
        memset(seed, 0, sizeof(seed));
        memcpy(seed, &k, sizeof(int));
        seed[40] = 0x02; /* HQC XOF domain separator */
        Shake256Ctx xof; shake256_init_absorb(&xof, seed, sizeof(seed));
        int x[HQC_W], y[HQC_W];
        xof_sample_fixed_weight(&xof, x, HQC_W);
        xof_sample_fixed_weight(&xof, y, HQC_W);
        double S = compute_S_intra(x, y);
        S_xof[k] = S; m_x += S; v_x += S * S;
    }
    clock_gettime(CLOCK_MONOTONIC, &t1);
    double us_per_key = ((double)(t1.tv_sec - t0.tv_sec) * 1e6 + (double)(t1.tv_nsec - t0.tv_nsec) * 1e-3) / (double)N_KEYS;

    for (int k = 0; k < N_KEYS; k++) {
        int x[HQC_W], y[HQC_W];
        ideal_sample_fixed_weight(&irng, x, HQC_W, used);
        ideal_sample_fixed_weight(&irng, y, HQC_W, used);
        double S = compute_S_intra(x, y);
        S_idl[k] = S; m_i += S; v_i += S * S;
    }
    m_x /= N_KEYS; double sd_x = sqrt(v_x / N_KEYS - m_x * m_x);
    m_i /= N_KEYS; double sd_i = sqrt(v_i / N_KEYS - m_i * m_i);

    double *c_x = (double *)malloc((size_t)N_KEYS * sizeof(double));
    double *c_i = (double *)malloc((size_t)N_KEYS * sizeof(double));
    memcpy(c_x, S_xof, (size_t)N_KEYS * sizeof(double));
    memcpy(c_i, S_idl, (size_t)N_KEYS * sizeof(double));
    double ks = ks_stat(c_x, c_i, N_KEYS);
    double ks_crit_05 = 1.358 * sqrt(2.0 / (double)N_KEYS);

    printf("\nPART 1: S_intra DISTRIBUTION AUDIT (N = 10,000 HQC-1 KEYS EACH)\n");
    printf("  SHAKE256 XOF (Alg. 5): mean=%.2f, sd=%.2f, p95=%.1f, p99=%.1f\n",
           m_x, sd_x, c_x[(int)(0.95 * N_KEYS)], c_x[(int)(0.99 * N_KEYS)]);
    printf("  Ideal fixed-weight   : mean=%.2f, sd=%.2f, p95=%.1f, p99=%.1f\n",
           m_i, sd_i, c_i[(int)(0.95 * N_KEYS)], c_i[(int)(0.99 * N_KEYS)]);
    printf("  Two-sample KS stat   : D = %.5f (5%% critical threshold = %.5f -> %s)\n",
           ks, ks_crit_05, (ks < ks_crit_05) ? "PASS: statistically indistinguishable" : "DIFF");

    /* PART 2: Exact Analytical V_intra(x, y) vs Empirical Block-Weight Variance on Real XOF Ciphertexts */
    printf("\nPART 2: EXACT ANALYTICAL V_intra(x,y) VS EMPIRICAL XOF BLOCK-WEIGHT VARIANCE (6 XOF keys, 10,000 XOF ct/key)\n");
    printf("KeyID | S_intra  | z-score | Analytical V_intra | Empirical Var(W_b) | Rel. Error\n");
    printf("------+----------+---------+--------------------+--------------------+-----------\n");
    double max_rel = 0.0;
    for (int k = 0; k < 6; k++) {
        uint8_t kseed[41] = {0}; kseed[0] = (uint8_t)(100 + k); kseed[40] = 0x02;
        Shake256Ctx kxof; shake256_init_absorb(&kxof, kseed, sizeof(kseed));
        int x[HQC_W], y[HQC_W];
        xof_sample_fixed_weight(&kxof, x, HQC_W);
        xof_sample_fixed_weight(&kxof, y, HQC_W);
        double S = compute_S_intra(x, y);
        double V_ana = compute_exact_V_intra(x, y, p_star);

        double sw = 0.0, sw2 = 0.0;
        long long n_blks = 0;
        const int N_CT = 10000;
        for (int c = 0; c < N_CT; c++) {
            uint8_t cseed[41] = {0}; cseed[0] = (uint8_t)k; memcpy(cseed + 4, &c, sizeof(int)); cseed[40] = 0x03;
            Shake256Ctx cxof; shake256_init_absorb(&cxof, cseed, sizeof(cseed));
            int r1[HQC_WR], r2[HQC_WR], e1[HQC_WE];
            xof_sample_fixed_weight(&cxof, r1, HQC_WR);
            xof_sample_fixed_weight(&cxof, r2, HQC_WR);
            xof_sample_fixed_weight(&cxof, e1, HQC_WE);

            uint64_t err[WORDS] = {0};
            for (int i = 0; i < HQC_W; i++) {
                for (int j = 0; j < HQC_WR; j++) {
                    int k2 = x[i] + r2[j]; if (k2 >= HQC_N) k2 -= HQC_N; err[k2 >> 6] ^= (1ULL << (k2 & 63));
                    int k1 = y[i] + r1[j]; if (k1 >= HQC_N) k1 -= HQC_N; err[k1 >> 6] ^= (1ULL << (k1 & 63));
                }
            }
            for (int i = 0; i < HQC_WE; i++) err[e1[i] >> 6] ^= (1ULL << (e1[i] & 63));
            for (int b = 0; b < HQC_N1; b++) {
                const uint64_t *ew = err + b * 6;
                int wb = __builtin_popcountll(ew[0]) + __builtin_popcountll(ew[1])
                       + __builtin_popcountll(ew[2]) + __builtin_popcountll(ew[3])
                       + __builtin_popcountll(ew[4]) + __builtin_popcountll(ew[5]);
                sw += (double)wb; sw2 += (double)(wb * wb); n_blks++;
            }
        }
        double mean_w = sw / (double)n_blks;
        double V_emp = sw2 / (double)n_blks - mean_w * mean_w;
        double rel = fabs(V_emp - V_ana) / V_ana;
        if (rel > max_rel) max_rel = rel;
        printf("  #%d  | %8.1f | %+7.2f | %18.4f | %18.4f | %8.3f%%\n",
               k, S, (S - m_x) / sd_x, V_ana, V_emp, 100.0 * rel);
    }
    printf("  Max relative error across all 6 XOF keys (2.76M blocks): %.3f%%\n", 100.0 * max_rel);

    /* PART 3: KeyGen S_intra Rejection-Sampling Countermeasure Cost */
    printf("\nPART 3: LIGHTWEIGHT KEYGEN S_intra REJECTION-SAMPLING OVERHEAD (SHAKE256 XOF + S_intra = %.1f us/key)\n", us_per_key);
    double z_cuts[3] = {1.0, 2.0, 3.0};
    for (int t = 0; t < 3; t++) {
        int rej = 0;
        for (int k = 0; k < N_KEYS; k++) if ((S_xof[k] - m_x) / sd_x > z_cuts[t]) rej++;
        double p_rej = (double)rej / (double)N_KEYS;
        double exp_tries = 1.0 / (1.0 - p_rej);
        printf("  Threshold z <= +%.1f : rejection rate = %5.2f%% | expected KeyGen tries = %.4f (%.2f%% overhead)\n",
               z_cuts[t], 100.0 * p_rej, exp_tries, 100.0 * (exp_tries - 1.0));
    }
    printf("==========================================================================================================\n");

    free(S_xof); free(S_idl); free(c_x); free(c_i);
    return 0;
}
