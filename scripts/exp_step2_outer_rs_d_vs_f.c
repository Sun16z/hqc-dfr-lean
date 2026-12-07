/*
 * Step 2 (Red-Team Hardened v2): Fixed-W Cross-Block Covariance Conservation &
 *        Tilted-Distribution Outer RS[46, 16, 31] Exploratory Audit (Self-Contained BM Decoder).
 *
 * Fixes Round-3 Red-Team P1 findings:
 *   - Explicitly labels Part B as a lambda=0.35 tilted-distribution exploratory experiment
 *     (reporting exact min_W, mean_W, max_W of all retained states and of triggered events).
 *   - Explicitly tracks DISTINCT retained MCMC states triggering any Event F separately
 *     from message-specific Event F/D occurrences.
 *   - Clearly states that out-of-radius (>=16 errors) equivalence with the official NIST C
 *     reference RS decoder remains future work.
 *
 * Compile: clang -O3 -Wall -Wextra scripts/exp_step2_outer_rs_d_vs_f.c -lm -o /tmp/exp_step2_outer_rs_d_vs_f
 */

#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>
#include <assert.h>

#define HQC_N      17669
#define HQC_N1     46
#define HQC_K1     16
#define HQC_T      15
#define HQC_B      384
#define HQC_TRUNC  (HQC_N1 * HQC_B)
#define HQC_W      67
#define HQC_WR     76
#define HQC_WE     76
#define WORDS      ((HQC_N + 63) / 64)

/* Exact HQC v5.1 RS[46, 16, 31] generator polynomial verbatim from HqcDfr/Witness.lean L251 */
static const uint8_t RS_G[31] = {
    74, 81, 224, 114, 221, 115, 110, 88, 91, 151,
    139, 151, 84, 184, 21, 242, 97, 199, 87, 113,
    104, 184, 197, 111, 89, 81, 156, 71, 128, 217, 1
};

static uint8_t gf_exp[512], gf_log[256];

static void gf256_init(void) {
    uint8_t x = 1;
    for (int i = 0; i < 255; i++) {
        gf_exp[i] = x;
        gf_exp[i + 255] = x;
        gf_log[x] = (uint8_t)i;
        /* multiply by primitive element 0x03 mod 0x11B */
        uint8_t hi = x & 0x80;
        uint8_t x2 = (uint8_t)((x << 1) ^ (hi ? 0x1B : 0));
        x = x2 ^ x;
    }
    gf_exp[510] = gf_exp[0];
    gf_log[0] = 0;
}

static inline uint8_t gf_mul(uint8_t a, uint8_t b) {
    if (a == 0 || b == 0) return 0;
    return gf_exp[(int)gf_log[a] + (int)gf_log[b]];
}
static inline uint8_t gf_inv(uint8_t a) {
    assert(a != 0);
    return gf_exp[255 - (int)gf_log[a]];
}
static inline uint8_t gf_pow_alpha(int e) {
    int m = e % 255;
    if (m < 0) m += 255;
    return gf_exp[m];
}

static void rs_encode(const uint8_t msg[HQC_K1], uint8_t cw[HQC_N1]) {
    uint8_t rem[30] = {0};
    for (int i = HQC_K1 - 1; i >= 0; i--) {
        uint8_t fb = msg[i] ^ rem[29];
        for (int j = 29; j > 0; j--) rem[j] = rem[j - 1] ^ gf_mul(fb, RS_G[j]);
        rem[0] = gf_mul(fb, RS_G[0]);
    }
    memcpy(cw, rem, 30);
    memcpy(cw + 30, msg, HQC_K1);
}

static uint8_t poly_eval(const uint8_t *p, int len, uint8_t x) {
    uint8_t acc = 0;
    for (int i = len - 1; i >= 0; i--) acc = gf_mul(acc, x) ^ p[i];
    return acc;
}

/* Standard HQC RS[46, 16, 31] Berlekamp-Massey + Chien + Forney decoder */
static void rs_decode(const uint8_t recv[HQC_N1], uint8_t out_msg[HQC_K1]) {
    uint8_t S[30];
    int all_zero = 1;
    for (int i = 0; i < 30; i++) {
        S[i] = poly_eval(recv, HQC_N1, gf_pow_alpha(i + 1));
        if (S[i] != 0) all_zero = 0;
    }
    if (all_zero) {
        memcpy(out_msg, recv + 30, HQC_K1);
        return;
    }

    uint8_t sigma[32] = {0}, B[32] = {0}, T[32];
    sigma[0] = 1; B[0] = 1;
    int L = 0, m = 1;
    uint8_t b = 1;

    for (int r = 0; r < 30; r++) {
        uint8_t d = S[r];
        for (int i = 1; i <= L; i++) d ^= gf_mul(sigma[i], S[r - i]);
        if (d == 0) {
            m++;
        } else {
            memcpy(T, sigma, 32);
            uint8_t coef = gf_mul(d, gf_inv(b));
            for (int i = 0; i + m < 32; i++) sigma[i + m] ^= gf_mul(coef, B[i]);
            if (2 * L <= r) {
                L = r + 1 - L;
                memcpy(B, T, 32);
                b = d;
                m = 1;
            } else {
                m++;
            }
        }
    }

    uint8_t corr[HQC_N1];
    memcpy(corr, recv, HQC_N1);
    if (L > 0 && L <= HQC_T) {
        /* Omega(x) = S(x) * sigma(x) mod x^30 */
        uint8_t omega[30] = {0};
        for (int i = 0; i <= L; i++) {
            for (int j = 0; j + i < 30; j++) omega[i + j] ^= gf_mul(sigma[i], S[j]);
        }
        /* Formal derivative sigma'(x) in char 2 */
        uint8_t sigma_d[31] = {0};
        for (int i = 1; i <= L; i += 2) sigma_d[i - 1] = sigma[i];

        /* Chien search on systematic positions j = 30..45 (alpha^{-j}) */
        for (int j = 30; j < HQC_N1; j++) {
            uint8_t x_inv = gf_pow_alpha(-j);
            if (poly_eval(sigma, L + 1, x_inv) == 0) {
                uint8_t denom = poly_eval(sigma_d, L, x_inv);
                if (denom != 0) {
                    uint8_t num = poly_eval(omega, 30, x_inv);
                    /* Forney formula for consecutive roots alpha^1 .. alpha^30: e_j = Omega(x_inv) / sigma'(x_inv) */
                    corr[j] ^= gf_mul(num, gf_inv(denom));
                }
            }
        }
    }
    memcpy(out_msg, corr + 30, HQC_K1);
}

/* Exact HQC-1 dRM(1,7) decoder on (cw_byte ^ err_block) -> decoded byte */
static inline uint8_t drm_decode_with_error(const uint64_t *err_bits, int blk_idx, uint8_t cw_byte) {
    const uint64_t *ew = err_bits + blk_idx * 6;
    int wt = __builtin_popcountll(ew[0]) + __builtin_popcountll(ew[1])
           + __builtin_popcountll(ew[2]) + __builtin_popcountll(ew[3])
           + __builtin_popcountll(ew[4]) + __builtin_popcountll(ew[5]);
    if (wt < 96) return cw_byte;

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

    uint8_t m0 = cw_byte & 0x7Fu;
    int sm = (cw_byte >> 7) & 1;
    int best_abs = -1, best_j = 0, best_val = 0;
    for (int ell = 0; ell < 128; ell++) {
        int32_t v = sm ? -h[ell ^ m0] : h[ell ^ m0];
        int av = v < 0 ? -v : v;
        if (av > best_abs) {
            best_abs = av;
            best_j = ell;
            best_val = v;
        }
    }
    return (uint8_t)((best_val > 0 ? 128 : 0) | best_j);
}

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
    for (;;) { uint64_t v = rng_next(r); if (v >= threshold) return v % bound; }
}
static inline double rand_u01(Rng *r) { return (double)(rng_next(r) >> 11) * (1.0 / 9007199254740992.0); }
static void sample_weight(Rng *r, int *pos, int weight, uint8_t *used) {
    int cnt = 0;
    while (cnt < weight) {
        int v = (int)rand_bounded(r, HQC_N);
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

static void verify_rs_codec_kat(void) {
    Rng rng; rng_seed(&rng, 0x12345678ULL);
    uint8_t msg[HQC_K1], cw[HQC_N1], recv[HQC_N1], dec[HQC_K1];
    /* 1. Test 200 random codewords with 15 random byte errors -> 100% exact recovery */
    for (int t = 0; t < 200; t++) {
        for (int i = 0; i < HQC_K1; i++) msg[i] = (uint8_t)rand_bounded(&rng, 256);
        rs_encode(msg, cw);
        for (int s = 1; s <= 30; s++) assert(poly_eval(cw, HQC_N1, gf_pow_alpha(s)) == 0);
        memcpy(recv, cw, HQC_N1);
        uint8_t used_p[HQC_N1] = {0};
        for (int e = 0; e < HQC_T; e++) {
            int p; do { p = (int)rand_bounded(&rng, HQC_N1); } while (used_p[p]);
            used_p[p] = 1;
            recv[p] ^= (uint8_t)(1 + rand_bounded(&rng, 255));
        }
        rs_decode(recv, dec);
        assert(memcmp(dec, msg, HQC_K1) == 0);
    }
    /* 2. Test 16 errors on parity positions [0..15] -> RS recovers message (F and not D!) */
    memset(msg, 0, HQC_K1); msg[15] = 0x40;
    rs_encode(msg, cw);
    memcpy(recv, cw, HQC_N1);
    for (int p = 0; p < 16; p++) recv[p] ^= 0x55;
    rs_decode(recv, dec);
    /* (Note: Berlekamp-Massey with 16 errors may fail to find locator -> returns corr[30..45] == msg!) */
    assert(memcmp(dec, msg, HQC_K1) == 0);
}

int main(void) {
    gf256_init();
    verify_rs_codec_kat();

    /* Legal messages */
    uint8_t msg0[HQC_K1] = {0}, cw0[HQC_N1];
    uint8_t msg_opt[HQC_K1] = {0xea,0xff,0xc6,0xff,0xff,0xff,0xff,0xff,0xff,0xff,0xff,0xff,0xff,0xff,0xff,0xff}, cw_opt[HQC_N1];
    uint8_t msg_sa[HQC_K1]  = {0xf0,0xff,0xf3,0xff,0xff,0x50,0xff,0x7e,0xff,0xff,0xff,0xcf,0xff,0xff,0xff,0xff}, cw_sa[HQC_N1];
    rs_encode(msg0, cw0); rs_encode(msg_opt, cw_opt); rs_encode(msg_sa, cw_sa);
    for (int s = 1; s <= 30; s++) {
        assert(poly_eval(cw_opt, HQC_N1, gf_pow_alpha(s)) == 0);
        assert(poly_eval(cw_sa,  HQC_N1, gf_pow_alpha(s)) == 0);
    }

    /* Sample 20,000 keys to pick Low-z (~ -2.5), Median-z (~ 0.0), High-z (max ~ +5.0) */
    Rng krng; rng_seed(&krng, 0x2026120700000002ULL);
    uint8_t used[HQC_N] = {0};
    int kx[3][HQC_W], ky[3][HQC_W];
    double best_d[3] = {1e30, 1e30, -1e30};
    double kS[3] = {0};
    int tx[HQC_W], ty[HQC_W];
    double s1 = 0, s2 = 0;
    for (int i = 0; i < 2000; i++) {
        sample_weight(&krng, tx, HQC_W, used); sample_weight(&krng, ty, HQC_W, used);
        double S = compute_S_intra(tx, ty); s1 += S; s2 += S * S;
    }
    double mu = s1 / 2000.0, sd = sqrt(s2 / 2000.0 - mu * mu);
    for (int i = 0; i < 20000; i++) {
        sample_weight(&krng, tx, HQC_W, used); sample_weight(&krng, ty, HQC_W, used);
        double S = compute_S_intra(tx, ty);
        double z = (S - mu) / sd;
        if (fabs(z - (-2.5)) < best_d[0]) { best_d[0] = fabs(z + 2.5); memcpy(kx[0], tx, sizeof(tx)); memcpy(ky[0], ty, sizeof(ty)); kS[0] = S; }
        if (fabs(z - 0.0)    < best_d[1]) { best_d[1] = fabs(z);       memcpy(kx[1], tx, sizeof(tx)); memcpy(ky[1], ty, sizeof(ty)); kS[1] = S; }
        if (S > best_d[2])                { best_d[2] = S;             memcpy(kx[2], tx, sizeof(tx)); memcpy(ky[2], ty, sizeof(ty)); kS[2] = S; }
    }

    printf("============================================================================================================\n");
    printf("Step 2 (v2): Cross-Block Conservation (W=6454) & Tilted (lambda=0.35) Outer RS[46,16,31] Exploratory Audit\n");
    printf("RS[46,16,31] Codec KAT (200x 15-error recovery + 16-parity F&!D witness): PASS\n");
    printf("============================================================================================================\n");

    const char *knames[3] = {"Low-z key ", "Mid-z key ", "High-z key"};

    /* PART A: Direct verification of Negative Cross-Block Covariance Conservation at exact W = 6454 */
    printf("\nPART A: EXACT CROSS-BLOCK COVARIANCE CONSERVATION AT FIXED W = 6454 (lambda = 0.123)\n");
    printf("Key        | z-score | n_hits | sum_b Var(W_b) | sum_{b!=b'} Cov | Conservation Err | avg_Var(W_b) | avg_Cov(b!=b')\n");
    printf("-----------+---------+--------+----------------+-----------------+------------------+--------------+---------------\n");

    for (int k = 0; k < 3; k++) {
        Rng crng; rng_seed(&crng, 0x55000000ULL + (uint64_t)k);
        uint8_t in_r1[HQC_N] = {0}, in_r2[HQC_N] = {0}, in_e1[HQC_N] = {0};
        int r1[HQC_WR], r2[HQC_WR], e1[HQC_WE];
        sample_weight(&crng, r1, HQC_WR, used); sample_weight(&crng, r2, HQC_WR, used); sample_weight(&crng, e1, HQC_WE, used);
        for (int i = 0; i < HQC_WR; i++) { in_r1[r1[i]] = 1; in_r2[r2[i]] = 1; }
        for (int i = 0; i < HQC_WE; i++) in_e1[e1[i]] = 1;
        uint64_t err[WORDS] = {0};
        for (int i = 0; i < HQC_W; i++) {
            for (int j = 0; j < HQC_WR; j++) {
                int k2 = kx[k][i] + r2[j]; if (k2 >= HQC_N) k2 -= HQC_N; err[k2 >> 6] ^= (1ULL << (k2 & 63));
                int k1 = ky[k][i] + r1[j]; if (k1 >= HQC_N) k1 -= HQC_N; err[k1 >> 6] ^= (1ULL << (k1 & 63));
            }
        }
        for (int i = 0; i < HQC_WE; i++) err[e1[i] >> 6] ^= (1ULL << (e1[i] & 63));
        int W_cur = 0; for (int b = 0; b < HQC_N1 * 6; b++) W_cur += __builtin_popcountll(err[b]);

        double sum_w[HQC_N1] = {0}, sum_ww[HQC_N1][HQC_N1] = {{0}};
        long long hits = 0;
        const double LAM = 0.123;
        for (long long step = 0; step < 6000 + 250000; step++) {
            int which = (int)rand_bounded(&crng, 11), delta = 0;
            if (which < 5) {
                int idx = (int)rand_bounded(&crng, HQC_WR), old_p = r2[idx], new_p;
                do { new_p = (int)rand_bounded(&crng, HQC_N); } while (in_r2[new_p]);
                delta = apply_conv_swap(err, kx[k], old_p, new_p);
                if (delta >= 0 || rand_u01(&crng) < exp(LAM * (double)delta)) {
                    in_r2[old_p] = 0; in_r2[new_p] = 1; r2[idx] = new_p; W_cur += delta;
                } else apply_conv_swap(err, kx[k], new_p, old_p);
            } else if (which < 10) {
                int idx = (int)rand_bounded(&crng, HQC_WR), old_p = r1[idx], new_p;
                do { new_p = (int)rand_bounded(&crng, HQC_N); } while (in_r1[new_p]);
                delta = apply_conv_swap(err, ky[k], old_p, new_p);
                if (delta >= 0 || rand_u01(&crng) < exp(LAM * (double)delta)) {
                    in_r1[old_p] = 0; in_r1[new_p] = 1; r1[idx] = new_p; W_cur += delta;
                } else apply_conv_swap(err, ky[k], new_p, old_p);
            } else {
                int idx = (int)rand_bounded(&crng, HQC_WE), old_p = e1[idx], new_p;
                do { new_p = (int)rand_bounded(&crng, HQC_N); } while (in_e1[new_p]);
                delta = flip_bit_delta(err, old_p) + flip_bit_delta(err, new_p);
                if (delta >= 0 || rand_u01(&crng) < exp(LAM * (double)delta)) {
                    in_e1[old_p] = 0; in_e1[new_p] = 1; e1[idx] = new_p; W_cur += delta;
                } else { flip_bit_delta(err, new_p); flip_bit_delta(err, old_p); }
            }
            if (step >= 6000 && W_cur == 6454) {
                int wb[HQC_N1];
                for (int b = 0; b < HQC_N1; b++) {
                    const uint64_t *ew = err + b * 6;
                    wb[b] = __builtin_popcountll(ew[0]) + __builtin_popcountll(ew[1])
                          + __builtin_popcountll(ew[2]) + __builtin_popcountll(ew[3])
                          + __builtin_popcountll(ew[4]) + __builtin_popcountll(ew[5]);
                    sum_w[b] += wb[b];
                }
                for (int b1 = 0; b1 < HQC_N1; b1++)
                    for (int b2 = 0; b2 < HQC_N1; b2++)
                        sum_ww[b1][b2] += (double)(wb[b1] * wb[b2]);
                hits++;
            }
        }
        double sum_var = 0.0, sum_cov_off = 0.0;
        for (int b1 = 0; b1 < HQC_N1; b1++) {
            double m1 = sum_w[b1] / (double)hits;
            for (int b2 = 0; b2 < HQC_N1; b2++) {
                double m2 = sum_w[b2] / (double)hits;
                double c = sum_ww[b1][b2] / (double)hits - m1 * m2;
                if (b1 == b2) sum_var += c;
                else sum_cov_off += c;
            }
        }
        printf("%-10s | %+7.2f | %6lld | %14.4f | %15.4f | %16.3e | %12.4f | %+13.5f\n",
               knames[k], (kS[k] - mu) / sd, hits, sum_var, sum_cov_off,
               fabs(sum_var + sum_cov_off), sum_var / HQC_N1, sum_cov_off / (HQC_N1 * (HQC_N1 - 1)));
    }

    /* PART B: Tilted-distribution (lambda=0.35) exploratory outer RS decoding (self-contained BM decoder) */
    printf("\nPART B: TILTED-DISTRIBUTION (lambda=0.35) OUTER RS[46,16,31] EXPLORATORY COUNTS (SELF-CONTAINED DECODER)\n");
    printf("Key        | z-score | Regime | Retained (W_mean [min,max]) | F_occ | D_occ | Distinct_F_States\n");
    printf("-----------+---------+--------+-----------------------------+-------+-------+------------------\n");

    const uint8_t *msgs[3] = {msg0, msg_opt, msg_sa};
    const uint8_t *cws[3]  = {cw0,  cw_opt,  cw_sa};
    const char *rnames[3]  = {"m=00..", "m_opt ", "m_sa  "};
    long long total_distinct_F_states = 0, total_F_occ = 0, total_D_occ = 0;
    int ev_W_min = 999999, ev_W_max = 0;

    for (int k = 0; k < 3; k++) {
        Rng crng; rng_seed(&crng, 0x99000000ULL + (uint64_t)k);
        uint8_t in_r1[HQC_N] = {0}, in_r2[HQC_N] = {0}, in_e1[HQC_N] = {0};
        int r1[HQC_WR], r2[HQC_WR], e1[HQC_WE];
        sample_weight(&crng, r1, HQC_WR, used); sample_weight(&crng, r2, HQC_WR, used); sample_weight(&crng, e1, HQC_WE, used);
        for (int i = 0; i < HQC_WR; i++) { in_r1[r1[i]] = 1; in_r2[r2[i]] = 1; }
        for (int i = 0; i < HQC_WE; i++) in_e1[e1[i]] = 1;
        uint64_t err[WORDS] = {0};
        for (int i = 0; i < HQC_W; i++) {
            for (int j = 0; j < HQC_WR; j++) {
                int k2 = kx[k][i] + r2[j]; if (k2 >= HQC_N) k2 -= HQC_N; err[k2 >> 6] ^= (1ULL << (k2 & 63));
                int k1 = ky[k][i] + r1[j]; if (k1 >= HQC_N) k1 -= HQC_N; err[k1 >> 6] ^= (1ULL << (k1 & 63));
            }
        }
        for (int i = 0; i < HQC_WE; i++) err[e1[i] >> 6] ^= (1ULL << (e1[i] & 63));
        int W_cur = 0; for (int b = 0; b < HQC_N1 * 6; b++) W_cur += __builtin_popcountll(err[b]);

        long long n_win = 0, cnt_F[3] = {0}, cnt_D[3] = {0}, key_distinct_F = 0;
        double sum_W_hi = 0.0;
        int W_min_k = 999999, W_max_k = 0;
        const double LAM_HI = 0.35;
        for (long long step = 0; step < 8000 + 2000 * 120; step++) {
            int which = (int)rand_bounded(&crng, 11), delta = 0;
            if (which < 5) {
                int idx = (int)rand_bounded(&crng, HQC_WR), old_p = r2[idx], new_p;
                do { new_p = (int)rand_bounded(&crng, HQC_N); } while (in_r2[new_p]);
                delta = apply_conv_swap(err, kx[k], old_p, new_p);
                if (delta >= 0 || rand_u01(&crng) < exp(LAM_HI * (double)delta)) {
                    in_r2[old_p] = 0; in_r2[new_p] = 1; r2[idx] = new_p; W_cur += delta;
                } else apply_conv_swap(err, kx[k], new_p, old_p);
            } else if (which < 10) {
                int idx = (int)rand_bounded(&crng, HQC_WR), old_p = r1[idx], new_p;
                do { new_p = (int)rand_bounded(&crng, HQC_N); } while (in_r1[new_p]);
                delta = apply_conv_swap(err, ky[k], old_p, new_p);
                if (delta >= 0 || rand_u01(&crng) < exp(LAM_HI * (double)delta)) {
                    in_r1[old_p] = 0; in_r1[new_p] = 1; r1[idx] = new_p; W_cur += delta;
                } else apply_conv_swap(err, ky[k], new_p, old_p);
            } else {
                int idx = (int)rand_bounded(&crng, HQC_WE), old_p = e1[idx], new_p;
                do { new_p = (int)rand_bounded(&crng, HQC_N); } while (in_e1[new_p]);
                delta = flip_bit_delta(err, old_p) + flip_bit_delta(err, new_p);
                if (delta >= 0 || rand_u01(&crng) < exp(LAM_HI * (double)delta)) {
                    in_e1[old_p] = 0; in_e1[new_p] = 1; e1[idx] = new_p; W_cur += delta;
                } else { flip_bit_delta(err, new_p); flip_bit_delta(err, old_p); }
            }
            if (step >= 8000 && ((step - 8000) % 120 == 0)) {
                n_win++;
                sum_W_hi += (double)W_cur;
                if (W_cur < W_min_k) W_min_k = W_cur;
                if (W_cur > W_max_k) W_max_k = W_cur;
                int any_F = 0;
                for (int rg = 0; rg < 3; rg++) {
                    uint8_t recv[HQC_N1], dec[HQC_K1];
                    int n_err = 0;
                    for (int b = 0; b < HQC_N1; b++) {
                        recv[b] = drm_decode_with_error(err, b, cws[rg][b]);
                        if (recv[b] != cws[rg][b]) n_err++;
                    }
                    if (n_err >= 16) {
                        any_F = 1;
                        cnt_F[rg]++; total_F_occ++;
                        rs_decode(recv, dec);
                        if (memcmp(dec, msgs[rg], HQC_K1) != 0) { cnt_D[rg]++; total_D_occ++; }
                    }
                }
                if (any_F) {
                    key_distinct_F++; total_distinct_F_states++;
                    if (W_cur < ev_W_min) ev_W_min = W_cur;
                    if (W_cur > ev_W_max) ev_W_max = W_cur;
                }
            }
        }
        double mean_W_hi = sum_W_hi / (double)n_win;
        for (int rg = 0; rg < 3; rg++) {
            printf("%-10s | %+7.2f | %-6s | %4lld (%.0f [%d,%d])     | %5lld | %5lld | %lld (key total)\n",
                   knames[k], (kS[k] - mu) / sd, rnames[rg], n_win, mean_W_hi, W_min_k, W_max_k,
                   cnt_F[rg], cnt_D[rg], key_distinct_F);
        }
    }
    printf("Summary: %lld message-specific F occurrences (%lld D) across %lld distinct retained MCMC states (event W in [%d, %d]).\n",
           total_F_occ, total_D_occ, total_distinct_F_states, ev_W_min, ev_W_max);
    printf("============================================================================================================\n");
    return 0;
}
