/*
 * Step 3 (Red-Team Hardened v3): Spec-Aligned SHAKE256 SampleSupport1/SampleSupport2
 *        Model Verification + Exact V_intra/S_intra Bridge Remainder Audit (HQC-1).
 *
 * Fixes Round-3 & Round-4 Red-Team P0/P1 findings:
 *   - P0-03 Fix: Uses HQC v5.1 Spec (2026-10-12 / 2026-11-09, p. 44) 32-byte XOF seeds
 *     for both KeyGen (SampleSupport1, order y then x) and Encrypt (SampleSupport2,
 *     order r2, e, r1), with portable explicit little-endian byte parsing.
 *     (Scope note: deterministic test seeds are used; full official SHA3-512 seed
 *     derivation and byte-for-byte differential testing against the official C reference
 *     archive remain future work.)
 *   - P0-01/02 Fix: Matches the Lean-verified full quadratic envelope pairProdEtaQuad
 *     (including single-support nonlinear terms when cx >= 2, cy = 0), runs an explicit
 *     (cx=2, cy=0) regression assertion, and restricts the sample-maximum ranking gap to
 *     the 10,000 evaluated keys (new key pairs use their individual eps(K1), eps(K2)).
 *   - P1 Fixes: Exact discrete-ties KS statistic; true per-key max |R(K)| / V_exact(K);
 *     pointwise 95% ciphertext-clustered CIs around E[(W_b - mu_ideal)^2] across 8
 *     stratified keys (3.68M blocks); exploratory redraw multiplier 1/(1 - p_rej).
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

typedef struct { uint64_t st[25]; size_t pos; } Shake256Ctx;

static inline void keccak_xor_byte_le(uint64_t st[25], size_t byte_idx, uint8_t val) {
    st[byte_idx >> 3] ^= ((uint64_t)val) << ((byte_idx & 7u) * 8u);
}

static inline uint8_t keccak_get_byte_le(const uint64_t st[25], size_t byte_idx) {
    return (uint8_t)((st[byte_idx >> 3] >> ((byte_idx & 7u) * 8u)) & 0xFFu);
}

static void shake256_init_absorb(Shake256Ctx *ctx, const uint8_t *in, size_t inlen) {
    memset(ctx->st, 0, sizeof(ctx->st));
    const size_t rate = 136;
    size_t idx = 0;
    for (size_t i = 0; i < inlen; i++) {
        keccak_xor_byte_le(ctx->st, idx++, in[i]);
        if (idx == rate) { keccak_f1600(ctx->st); idx = 0; }
    }
    keccak_xor_byte_le(ctx->st, idx, 0x1Fu);
    keccak_xor_byte_le(ctx->st, rate - 1, 0x80u);
    keccak_f1600(ctx->st);
    ctx->pos = 0;
}

static void shake256_squeeze(Shake256Ctx *ctx, uint8_t *out, size_t outlen) {
    const size_t rate = 136;
    for (size_t i = 0; i < outlen; i++) {
        if (ctx->pos == rate) { keccak_f1600(ctx->st); ctx->pos = 0; }
        out[i] = keccak_get_byte_le(ctx->st, ctx->pos++);
    }
}

static void verify_shake256_kat(void) {
    static const uint8_t expected[32] = {
        0x46,0xb9,0xdd,0x2b,0x0b,0xa8,0x8d,0x13,0x23,0x3b,0x3f,0xeb,0x74,0x3e,0xeb,0x24,
        0x3f,0xcd,0x52,0xea,0x62,0xb8,0x1b,0x82,0xb5,0x0c,0x27,0x64,0x6e,0xd5,0x76,0x2f
    };
    Shake256Ctx ctx; uint8_t out[32];
    shake256_init_absorb(&ctx, NULL, 0);
    shake256_squeeze(&ctx, out, 32);
    assert(memcmp(out, expected, 32) == 0);
}

/* Spec pp. 16-19 SampleSupport1 (SampleFixedWeightVect$, used in PKE KeyGen):
 * 24-bit rejection sampling with uniform threshold floor(2^24 / n) * n and duplicate rejection. */
static void sample_support1_keygen(Shake256Ctx *xof, int *support, int weight) {
    const uint32_t rej_lim = (16777216u / (uint32_t)HQC_N) * (uint32_t)HQC_N; /* 16767881 */
    uint8_t used[HQC_N] = {0};
    int cnt = 0;
    while (cnt < weight) {
        uint8_t b3[3];
        shake256_squeeze(xof, b3, 3);
        uint32_t v = (uint32_t)b3[0] | ((uint32_t)b3[1] << 8) | ((uint32_t)b3[2] << 16);
        if (v >= rej_lim) continue;
        int pos = (int)(v % (uint32_t)HQC_N);
        if (!used[pos]) {
            used[pos] = 1;
            support[cnt++] = pos;
        }
    }
}

/* Spec pp. 16-19 SampleSupport2 (SampleFixedWeightVect, used in PKE Encrypt):
 * Portable little-endian 32-bit Lemire range mapping + reverse collision resolution. */
static void sample_support2_encrypt(Shake256Ctx *xof, int *support, int weight) {
    uint8_t raw[160 * 4];
    shake256_squeeze(xof, raw, (size_t)weight * 4u);
    for (int i = 0; i < weight; i++) {
        uint32_t r32 = (uint32_t)raw[4 * i] | ((uint32_t)raw[4 * i + 1] << 8)
                     | ((uint32_t)raw[4 * i + 2] << 16) | ((uint32_t)raw[4 * i + 3] << 24);
        uint64_t span = (uint64_t)(HQC_N - i);
        support[i] = i + (int)(((uint64_t)r32 * span) >> 32);
    }
    for (int i = weight - 1; i >= 0; i--) {
        int found = 0;
        for (int j = i + 1; j < weight; j++) {
            if (support[j] == support[i]) { found = 1; break; }
        }
        if (found) support[i] = i;
    }
}

/* Ideal PRNG reference sampler (xoshiro256** + unbiased bounded rejection) */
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
static inline uint64_t rand_bounded(Rng *r, uint64_t bound) {
    uint64_t threshold = (-bound) % bound;
    for (;;) { uint64_t v = rng_next(r); if (v >= threshold) return v % bound; }
}
static void ideal_sample_fixed_weight(Rng *r, int *pos, int weight, uint8_t *used) {
    int cnt = 0;
    while (cnt < weight) {
        int v = (int)rand_bounded(r, HQC_N);
        if (!used[v]) { used[v] = 1; pos[cnt++] = v; }
    }
    for (int i = 0; i < weight; i++) used[pos[i]] = 0;
}

/* Exact hypergeometric analytical V_intra(x, y) & Bridge Remainder Decomposition */
static double lfact[HQC_N + 5];
static void init_lfact(void) { lfact[0] = 0.0; for (int i = 1; i <= HQC_N + 2; i++) lfact[i] = lfact[i-1] + log((double)i); }
static inline double lcomb(int n, int k) { return (k < 0 || k > n) ? -1e300 : (lfact[n] - lfact[k] - lfact[n-k]); }

static double exact_p_odd_single(void) {
    double p = 0.0, den = lcomb(HQC_N, HQC_WR);
    for (int j = 1; j <= HQC_W; j += 2) p += exp(lcomb(HQC_W, j) + lcomb(HQC_N - HQC_W, HQC_WR - j) - den);
    return p;
}

static double exact_pair_char_single(int c) {
    int V = 2 * (HQC_W - c);
    double den = lcomb(HQC_N, HQC_WR), acc = 0.0;
    int k_max = (V < HQC_WR) ? V : HQC_WR;
    for (int k = 0; k <= k_max; k++) {
        double pr = exp(lcomb(V, k) + lcomb(HQC_N - V, HQC_WR - k) - den);
        acc += (k & 1) ? -pr : pr;
    }
    return acc;
}

static double chi_tab[HQC_W + 1];
static double chi_e1_exact = 0.0;
static double C_exact = 0.0, two_beta_exact = 0.0, M2_chi = 0.0;

typedef struct {
    double S_intra;
    double V_exact;
    double V_linear;
    double R_exact;
    double eps_bound;
} BridgeMetrics;

static void compute_bridge_metrics(const int *x, const int *y, double p_star, BridgeMetrics *out) {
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
    double S = 0.0, var_sum = (double)HQC_B * p_star * (1.0 - p_star);
    double mu_char = 1.0 - 2.0 * p_star;
    double chi0 = chi_tab[0], d1 = chi_tab[1] - chi_tab[0];
    double eps_acc = 0.0, rem_acc = 0.0;
    for (int d = 1; d < HQC_B; d++) {
        int cx = ax[d], cy = ay[d];
        double w_d = (double)(HQC_B - d);
        S += w_d * (double)(cx + cy);
        double char_d = chi_tab[cx] * chi_tab[cy] * chi_e1_exact;
        double cov_d = 0.25 * (char_d - mu_char * mu_char);
        var_sum += 2.0 * w_d * cov_d;

        double rx = chi_tab[cx] - (chi0 + d1 * (double)cx);
        double ry = chi_tab[cy] - (chi0 + d1 * (double)cy);
        double ppr = d1 * d1 * (double)cx * (double)cy
                   + (chi0 + d1 * (double)cy) * rx
                   + (chi0 + d1 * (double)cx) * ry
                   + rx * ry;
        rem_acc += w_d * ppr;
        /* Certified per-lag envelope eta(cx, cy) using exact |rho(c)| <= M2_chi * c*(c-1) */
        double bx = M2_chi * (double)(cx * (cx > 0 ? cx - 1 : 0));
        double by = M2_chi * (double)(cy * (cy > 0 ? cy - 1 : 0));
        double eta = d1 * d1 * (double)cx * (double)cy
                   + (fabs(chi0) + fabs(d1) * (double)cy) * bx
                   + (fabs(chi0) + fabs(d1) * (double)cx) * by
                   + bx * by;
        eps_acc += w_d * eta;
    }
    out->S_intra = S;
    out->V_exact = var_sum;
    out->V_linear = C_exact + two_beta_exact * S;
    out->R_exact = 0.5 * chi_e1_exact * rem_acc;
    out->eps_bound = 0.5 * fabs(chi_e1_exact) * eps_acc;
    /* Assert exact Lean bridge identity & remainder envelope! */
    assert(fabs(out->V_exact - (out->V_linear + out->R_exact)) < 1e-11);
    assert(fabs(out->R_exact) <= out->eps_bound + 1e-12);
}

static int cmp_dbl(const void *a, const void *b) {
    double da = *(const double *)a, db = *(const double *)b;
    return (da < db) ? -1 : (da > db ? 1 : 0);
}

/* P1 Fix: exact two-sample KS statistic properly consuming ALL discrete ties simultaneously */
static double ks_stat_exact_ties(double *a, double *b, int n) {
    qsort(a, (size_t)n, sizeof(double), cmp_dbl);
    qsort(b, (size_t)n, sizeof(double), cmp_dbl);
    int i = 0, j = 0;
    double dmax = 0.0;
    while (i < n || j < n) {
        double v;
        if (i < n && j < n) v = (a[i] < b[j]) ? a[i] : b[j];
        else if (i < n) v = a[i];
        else v = b[j];
        while (i < n && a[i] == v) i++;
        while (j < n && b[j] == v) j++;
        double d = fabs((double)i / (double)n - (double)j / (double)n);
        if (d > dmax) dmax = d;
    }
    return dmax;
}

int main(void) {
    verify_shake256_kat();
    init_lfact();
    for (int c = 0; c <= HQC_W; c++) chi_tab[c] = exact_pair_char_single(c);
    double p_tilde = exact_p_odd_single();
    double pe = (double)HQC_WE / (double)HQC_N;
    double p_star = 0.5 * (1.0 - (1.0 - 2.0 * p_tilde) * (1.0 - 2.0 * p_tilde) * (1.0 - 2.0 * pe));

    double den_e = lcomb(HQC_N, HQC_WE);
    chi_e1_exact = exp(lcomb(HQC_N - 2, HQC_WE) - den_e)
                 - exp(log(2.0) + lcomb(HQC_N - 2, HQC_WE - 1) - den_e)
                 + exp(lcomb(HQC_N - 2, HQC_WE - 2) - den_e);

    double mu_char = 1.0 - 2.0 * p_star;
    double chi0 = chi_tab[0], d1 = chi_tab[1] - chi_tab[0];
    C_exact = (double)HQC_B * p_star * (1.0 - p_star)
            + (double)HQC_B * (double)(HQC_B - 1) * ((chi0 * chi0 * chi_e1_exact - mu_char * mu_char) / 4.0);
    two_beta_exact = 2.0 * (chi_e1_exact * chi0 * d1 / 4.0);

    M2_chi = 0.0;
    for (int c = 2; c <= HQC_W; c++) {
        double rho = fabs(chi_tab[c] - (chi0 + d1 * (double)c));
        double ratio = rho / (double)(c * (c - 1));
        if (ratio > M2_chi) M2_chi = ratio;
    }

    /* P0-01 regression check: verify single-support nonlinear term (cx=2, cy=0) is nonzero and bounded by eta_quad */
    {
        double rho2 = chi_tab[2] - (chi0 + 2.0 * d1);
        double ppr20 = chi0 * rho2;
        double b2 = M2_chi * 2.0;
        double eta20 = fabs(chi0) * b2;
        assert(fabs(ppr20) > 1e-6);
        assert(fabs(ppr20) <= eta20 + 1e-15);
    }

    printf("================================================================================================================\n");
    printf("Step 3 (Red-Team Hardened v3): Spec-Aligned 32B-Seed SHAKE256 SampleSupport1/2 & Full-Eta Bridge Audit\n");
    printf("NIST FIPS 202 SHAKE256 KAT: PASS | (cx=2,cy=0) regression: PASS | C_exact=%.6f, 2*beta=%.6e, M2_chi=%.6e\n",
           C_exact, two_beta_exact, M2_chi);
    printf("================================================================================================================\n");

    /* PART 1: 10,000 SampleSupport1 (y, x) keys (32-byte seed) vs 10,000 Ideal fixed-weight keys + Full-Eta Bridge Audit */
    const int N_KEYS = 10000;
    double *S_xof = (double *)malloc((size_t)N_KEYS * sizeof(double));
    double *S_idl = (double *)malloc((size_t)N_KEYS * sizeof(double));
    uint8_t used[HQC_N] = {0};
    Rng irng; rng_seed(&irng, 0x20261207BEEFULL);

    /* Keep 8 stratified XOF keys spanning z in [-2.5, +4.0+] for Part 2 */
    double z_targets[8] = {-2.5, -1.5, -0.5, 0.0, 1.0, 2.0, 3.0, 99.0};
    int strat_x[8][HQC_W], strat_y[8][HQC_W];
    double strat_best[8]; for (int s = 0; s < 8; s++) strat_best[s] = 1e30;
    double max_S_seen = -1.0;

    double m_x = 0, v_x = 0, m_i = 0, v_i = 0;
    double max_abs_R = 0.0, max_rel_R = 0.0, max_eps = 0.0, mean_abs_R = 0.0, mean_eps = 0.0;
    struct timespec t0, t1;
    clock_gettime(CLOCK_MONOTONIC, &t0);
    for (int k = 0; k < N_KEYS; k++) {
        uint8_t seed[32] = {0};
        seed[0] = (uint8_t)(k & 0xFF); seed[1] = (uint8_t)((k >> 8) & 0xFF);
        seed[2] = (uint8_t)((k >> 16) & 0xFF); seed[3] = (uint8_t)((k >> 24) & 0xFF);
        Shake256Ctx xof; shake256_init_absorb(&xof, seed, sizeof(seed));
        int x[HQC_W], y[HQC_W];
        /* Official Spec p. 38 order: SampleFixedWeightVect$(y), then SampleFixedWeightVect$(x) */
        sample_support1_keygen(&xof, y, HQC_W);
        sample_support1_keygen(&xof, x, HQC_W);
        BridgeMetrics bm;
        compute_bridge_metrics(x, y, p_star, &bm);
        S_xof[k] = bm.S_intra; m_x += bm.S_intra; v_x += bm.S_intra * bm.S_intra;
        double aR = fabs(bm.R_exact);
        double rR = aR / bm.V_exact;
        if (aR > max_abs_R) max_abs_R = aR;
        if (rR > max_rel_R) max_rel_R = rR;
        if (bm.eps_bound > max_eps) max_eps = bm.eps_bound;
        mean_abs_R += aR; mean_eps += bm.eps_bound;

        double z_est = (bm.S_intra - 36820.0) / 3000.0;
        if (bm.S_intra > max_S_seen) {
            max_S_seen = bm.S_intra;
            memcpy(strat_x[7], x, sizeof(x)); memcpy(strat_y[7], y, sizeof(y));
        }
        for (int s = 0; s < 7; s++) {
            double d = fabs(z_est - z_targets[s]);
            if (d < strat_best[s]) {
                strat_best[s] = d;
                memcpy(strat_x[s], x, sizeof(x)); memcpy(strat_y[s], y, sizeof(y));
            }
        }
    }
    clock_gettime(CLOCK_MONOTONIC, &t1);
    double us_per_key_loop = ((double)(t1.tv_sec - t0.tv_sec) * 1e6 + (double)(t1.tv_nsec - t0.tv_nsec) * 1e-3) / (double)N_KEYS;

    for (int k = 0; k < N_KEYS; k++) {
        int x[HQC_W], y[HQC_W];
        ideal_sample_fixed_weight(&irng, y, HQC_W, used);
        ideal_sample_fixed_weight(&irng, x, HQC_W, used);
        BridgeMetrics bm;
        compute_bridge_metrics(x, y, p_star, &bm);
        S_idl[k] = bm.S_intra; m_i += bm.S_intra; v_i += bm.S_intra * bm.S_intra;
    }
    m_x /= N_KEYS; double sd_x = sqrt(v_x / N_KEYS - m_x * m_x);
    m_i /= N_KEYS; double sd_i = sqrt(v_i / N_KEYS - m_i * m_i);

    double *c_x = (double *)malloc((size_t)N_KEYS * sizeof(double));
    double *c_i = (double *)malloc((size_t)N_KEYS * sizeof(double));
    memcpy(c_x, S_xof, (size_t)N_KEYS * sizeof(double));
    memcpy(c_i, S_idl, (size_t)N_KEYS * sizeof(double));
    double ks = ks_stat_exact_ties(c_x, c_i, N_KEYS);
    double ks_crit_05 = 1.358 * sqrt(2.0 / (double)N_KEYS);

    printf("\nPART 1: SampleSupport1 (32B SEED) KEYGEN AUDIT & FULL-ETA BRIDGE REMAINDER (N = 10,000 HQC-1 KEYS)\n");
    printf("  Spec SampleSupport1 (y,x): mean=%.2f, sd=%.2f, p95=%.1f, p99=%.1f\n",
           m_x, sd_x, c_x[(int)(0.95 * N_KEYS)], c_x[(int)(0.99 * N_KEYS)]);
    printf("  Ideal fixed-weight       : mean=%.2f, sd=%.2f, p95=%.1f, p99=%.1f\n",
           m_i, sd_i, c_i[(int)(0.95 * N_KEYS)], c_i[(int)(0.99 * N_KEYS)]);
    printf("  Exact discrete-ties KS   : D = %.5f (approx. alpha=0.05 threshold = %.5f -> %s)\n",
           ks, ks_crit_05, (ks < ks_crit_05) ? "no significant difference detected" : "DIFF");
    printf("  Exact Bridge |R(K)|      : mean = %.5f, max = %.5f (per-key max |R(K)|/V_exact(K) = %.4f%%)\n",
           mean_abs_R / N_KEYS, max_abs_R, 100.0 * max_rel_R);
    printf("  Full-Eta Envelope eps(K) : mean = %.5f, max = %.5f (among 10,000 evaluated keys: sufficient pairwise gap |dS| > %.1f = %.4f sigma; arbitrary new pairs use eps(K1)+eps(K2))\n",
           mean_eps / N_KEYS, max_eps, (2.0 * max_eps) / two_beta_exact, ((2.0 * max_eps) / two_beta_exact) / sd_x);

    /* PART 2: Stratified High-z Verification of Analytical V_intra with Pointwise Ciphertext-Clustered 95% CIs */
    printf("\nPART 2: STRATIFIED ANALYTICAL V_intra VS SampleSupport2 (32B SEED, r2,e,r1) CIPHERTEXTS (10,000 ct/key, pointwise 95%% ct-clustered CI around E[(Wb-mu_ideal)^2])\n");
    printf("Slot | z-score | V_exact  | C+2b*S   | |R(K)|  | eps(K)  | Empirical MSE +/- 95%% CI (pointwise)   | RelErr\n");
    printf("-----+---------+----------+----------+---------+---------+-----------------------------------------+-------\n");
    double max_rel = 0.0;
    int ci_hits = 0;
    for (int s = 0; s < 8; s++) {
        BridgeMetrics bm;
        compute_bridge_metrics(strat_x[s], strat_y[s], p_star, &bm);
        const int N_CT = 10000;
        double *ct_mean_v = (double *)malloc((size_t)N_CT * sizeof(double));
        double mu_b = (double)HQC_B * p_star;
        double sum_ct = 0.0;

        for (int c = 0; c < N_CT; c++) {
            uint8_t cseed[32] = {0};
            cseed[0] = (uint8_t)(s + 1);
            cseed[4] = (uint8_t)(c & 0xFF); cseed[5] = (uint8_t)((c >> 8) & 0xFF);
            cseed[6] = (uint8_t)((c >> 16) & 0xFF); cseed[7] = (uint8_t)((c >> 24) & 0xFF);
            Shake256Ctx cxof; shake256_init_absorb(&cxof, cseed, sizeof(cseed));
            int r2[HQC_WR], e1[HQC_WE], r1[HQC_WR];
            /* Official Spec p. 39 Encrypt order: r2, e, r1 via SampleSupport2 */
            sample_support2_encrypt(&cxof, r2, HQC_WR);
            sample_support2_encrypt(&cxof, e1, HQC_WE);
            sample_support2_encrypt(&cxof, r1, HQC_WR);

            uint64_t err[WORDS] = {0};
            for (int i = 0; i < HQC_W; i++) {
                for (int j = 0; j < HQC_WR; j++) {
                    int k2 = strat_x[s][i] + r2[j]; if (k2 >= HQC_N) k2 -= HQC_N; err[k2 >> 6] ^= (1ULL << (k2 & 63));
                    int k1 = strat_y[s][i] + r1[j]; if (k1 >= HQC_N) k1 -= HQC_N; err[k1 >> 6] ^= (1ULL << (k1 & 63));
                }
            }
            for (int i = 0; i < HQC_WE; i++) err[e1[i] >> 6] ^= (1ULL << (e1[i] & 63));
            double ct_sq = 0.0;
            for (int b = 0; b < HQC_N1; b++) {
                const uint64_t *ew = err + b * 6;
                int wb = __builtin_popcountll(ew[0]) + __builtin_popcountll(ew[1])
                       + __builtin_popcountll(ew[2]) + __builtin_popcountll(ew[3])
                       + __builtin_popcountll(ew[4]) + __builtin_popcountll(ew[5]);
                double diff = (double)wb - mu_b;
                ct_sq += diff * diff;
            }
            ct_mean_v[c] = ct_sq / (double)HQC_N1;
            sum_ct += ct_mean_v[c];
        }
        double V_emp = sum_ct / (double)N_CT;
        double ss = 0.0;
        for (int c = 0; c < N_CT; c++) { double d = ct_mean_v[c] - V_emp; ss += d * d; }
        double se_ct = sqrt((ss / (double)(N_CT - 1)) / (double)N_CT);
        double ci_hw = 1.96 * se_ct;
        if (fabs(V_emp - bm.V_exact) <= ci_hw) ci_hits++;
        double rel = fabs(V_emp - bm.V_exact) / bm.V_exact;
        if (rel > max_rel) max_rel = rel;
        printf("  #%d | %+7.2f | %8.4f | %8.4f | %7.5f | %7.5f | %8.4f +/- %6.4f                     | %5.2f%%\n",
               s, (bm.S_intra - m_x) / sd_x, bm.V_exact, bm.V_linear, fabs(bm.R_exact), bm.eps_bound,
               V_emp, ci_hw, 100.0 * rel);
        free(ct_mean_v);
    }
    printf("  Pointwise 95%% CI coverage: %d/8 | Max relative error across all 8 stratified keys (3.68M blocks): %.3f%%\n", ci_hits, 100.0 * max_rel);

    /* PART 3: Exploratory Redraw-Factor Hypothesis */
    printf("\nPART 3: EXPLORATORY HYPOTHESIS (REDRAW MULTIPLIER 1/(1-p_rej); audit loop incl. SampleSupport1+bridge=%.1f us/key)\n", us_per_key_loop);
    double z_cuts[3] = {1.0, 2.0, 3.0};
    for (int t = 0; t < 3; t++) {
        int rej = 0;
        for (int k = 0; k < N_KEYS; k++) if ((S_xof[k] - m_x) / sd_x > z_cuts[t]) rej++;
        double p_rej = (double)rej / (double)N_KEYS;
        double exp_tries = 1.0 / (1.0 - p_rej);
        printf("  Threshold z <= +%.1f : rejection rate = %5.2f%% | expected redraw multiplier = %.4fx\n",
               z_cuts[t], 100.0 * p_rej, exp_tries);
    }
    printf("================================================================================================================\n");

    free(S_xof); free(S_idl); free(c_x); free(c_i);
    return 0;
}
