/*
 * Boss #2 (Red-Team Hardened v2): Fixed-Message Tie-Breaking Bias + Local Secret-Key (S_intra)
 *          Dispersion Proxy at W = 6454 (HQC-1)
 *
 * Fixes ALL P0/P1 findings from the bde6a83 red-team audit:
 *   - P0-01: Uses the EXACT verified HQC v5.1 RS[46, 16, 31] generator polynomial rsG copied
 *            verbatim from HqcDfr/Witness.lean L251, enforced by a fail-fast 30-syndrome check
 *            AND exact KAT against Witness.lean's verified rsEncode(msg1) codeword.
 *   - P0-09/10: Reports the UNIFIED cross-key 16th-power proxy ratio
 *               log2(E_K[p_m(K)^16] / E_K[p_u(K)^16]) = 16*(a_m - a_u)/ln(2) + log2(M_m(16)/M_u(16))
 *               separately from z=0 intercept shift and per-regime Jensen inflation J_m.
 *   - P1-01: Runs independent 15-key out-of-sample (OOS) validation across all 4 regimes.
 *   - P1-02: Restores fail-fast slot completeness (has_key) & zero-duplicate key assertions.
 *   - P1-03: Computes paired LOO Jackknife SE for both z=0 shift and unified cross-key ratio.
 *   - P1-05: Enforces strict Newton-IRLS convergence assertion on every fit.
 *
 * Scope note: Quantifies model-dependent 16th-power inner-block dispersion proxies (not certified
 * bounds on the true outer RS failure probability Pr[>=16 of 46]).
 *
 * Compile: clang -O3 -Wall -Wextra scripts/exp_boss2_worst_msg.c -lm -o scripts/exp_boss2_worst_msg
 */

#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>
#include <math.h>

#define HQC_N      17669
#define HQC_N1     46
#define HQC_K1     16
#define HQC_B      384
#define HQC_TRUNC  (HQC_N1 * HQC_B)
#define HQC_W      67
#define HQC_WR     76
#define HQC_WE     76
#define WORDS      ((HQC_N + 63) / 64)
#define W_STAR     6454
#define W_MIN      6394
#define W_MAX      6514
#define W_SPAN     (W_MAX - W_MIN + 1)

/* Exact HQC v5.1 RS[46, 16, 31] generator polynomial verbatim from HqcDfr/Witness.lean L251 */
static const uint8_t RS_G[31] = {
    74, 81, 224, 114, 221, 115, 110, 88, 91, 151,
    139, 151, 84, 184, 21, 242, 97, 199, 87, 113,
    104, 184, 197, 111, 89, 81, 156, 71, 128, 217, 1
};

static inline uint8_t gf256_mul(uint8_t a, uint8_t b) {
    uint8_t res = 0;
    for (int i = 0; i < 8; i++) {
        if (b & 1) res ^= a;
        uint8_t hi = a & 0x80;
        a <<= 1;
        if (hi) a ^= 0x1B;
        b >>= 1;
    }
    return res;
}

static uint8_t gf256_pow(uint8_t a, int e) {
    uint8_t r = 1;
    while (e > 0) {
        if (e & 1) r = gf256_mul(r, a);
        a = gf256_mul(a, a);
        e >>= 1;
    }
    return r;
}

static uint8_t gf256_eval(const uint8_t *poly, int len, uint8_t x) {
    uint8_t acc = 0;
    for (int i = len - 1; i >= 0; i--) acc = gf256_mul(acc, x) ^ poly[i];
    return acc;
}

/* Systematic RS[46, 16, 31] encoder matching HQC v5.1 Spec pp. 24-25 & HqcDfr/Witness.lean */
static void rs_encode(const uint8_t msg[HQC_K1], uint8_t cw[HQC_N1]) {
    uint8_t rem[30] = {0};
    for (int i = HQC_K1 - 1; i >= 0; i--) {
        uint8_t fb = msg[i] ^ rem[29];
        for (int j = 29; j > 0; j--) rem[j] = rem[j - 1] ^ gf256_mul(fb, RS_G[j]);
        rem[0] = gf256_mul(fb, RS_G[0]);
    }
    memcpy(cw, rem, 30);
    memcpy(cw + 30, msg, HQC_K1);
}

/* Fail-fast 30-syndrome verifier: asserts cw(alpha^i) == 0 for all i = 1..30 */
static void assert_valid_rs_codeword(const uint8_t cw[HQC_N1], const char *label) {
    for (int i = 1; i <= 30; i++) {
        uint8_t alpha_i = gf256_pow(0x03, i);
        uint8_t syn = gf256_eval(cw, HQC_N1, alpha_i);
        if (syn != 0) {
            fprintf(stderr, "FATAL: RS codeword '%s' failed syndrome %d (got %u != 0)!\n", label, i, syn);
            exit(1);
        }
    }
}

/* Verify rs_encode against HqcDfr/Witness.lean's machine-checked KAT for msg1 = 00..40 */
static void verify_rs_kat(void) {
    static const uint8_t expected_cw1[HQC_N1] = {
        127, 34, 242, 84, 32, 228, 12, 52, 4, 160, 212, 112, 15, 67, 208, 230,
        108, 1, 62, 114, 128, 149, 55, 159, 211, 117, 85, 41, 246, 72,
        0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 64
    };
    uint8_t msg1[HQC_K1] = {0};
    msg1[15] = 0x40;
    uint8_t cw1[HQC_N1];
    rs_encode(msg1, cw1);
    if (memcmp(cw1, expected_cw1, HQC_N1) != 0) {
        fprintf(stderr, "FATAL: rs_encode(msg1) mismatch against Witness.lean KAT!\n");
        exit(1);
    }
    assert_valid_rs_codeword(cw1, "KAT_msg1");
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
    for (;;) {
        uint64_t v = rng_next(r);
        if (v >= threshold) return v % bound;
    }
}
static inline double rand_u01(Rng *r) {
    return (double)(rng_next(r) >> 11) * (1.0 / 9007199254740992.0);
}
static void sample_weight(Rng *r, int *pos, int weight, uint8_t *used) {
    int cnt = 0;
    while (cnt < weight) {
        int v = (int)rand_bounded(r, HQC_N);
        if (!used[v]) { used[v] = 1; pos[cnt++] = v; }
    }
    for (int i = 0; i < weight; i++) used[pos[i]] = 0;
}
static int cmp_int(const void *a, const void *b) { return (*(const int *)a) - (*(const int *)b); }
static void sort_key(int *x, int *y) {
    qsort(x, HQC_W, sizeof(int), cmp_int);
    qsort(y, HQC_W, sizeof(int), cmp_int);
}
static int keys_equal(const int *x1, const int *y1, const int *x2, const int *y2) {
    return (memcmp(x1, x2, HQC_W * sizeof(int)) == 0) &&
           (memcmp(y1, y2, HQC_W * sizeof(int)) == 0);
}

static double cw_tie_score(const uint8_t cw[HQC_N1]) {
    double s = 0.0;
    for (int b = 0; b < HQC_N1; b++) s += (double)(cw[b] & 0x7F) / 127.0;
    return s;
}

static void find_optimal_adv_codeword(uint8_t best_msg[HQC_K1], uint8_t best_cw[HQC_N1]) {
    Rng rng;
    rng_seed(&rng, 0xBAD0C0DE20261207ULL);
    uint8_t msg[HQC_K1], cw[HQC_N1];
    memset(best_msg, 0x7F, HQC_K1);
    rs_encode(best_msg, best_cw);
    double best_sc = cw_tie_score(best_cw);

    for (int restart = 0; restart < 200; restart++) {
        if (restart == 0) memset(msg, 0x7F, HQC_K1);
        else if (restart == 1) memset(msg, 0xFF, HQC_K1);
        else for (int i = 0; i < HQC_K1; i++) msg[i] = (uint8_t)rand_bounded(&rng, 256);
        rs_encode(msg, cw);
        double cur_sc = cw_tie_score(cw);
        int improved = 1;
        while (improved) {
            improved = 0;
            for (int i = 0; i < HQC_K1; i++) {
                uint8_t orig = msg[i], best_val = orig;
                for (int v = 0; v < 256; v++) {
                    msg[i] = (uint8_t)v;
                    rs_encode(msg, cw);
                    double sc = cw_tie_score(cw);
                    if (sc > cur_sc + 1e-12) { cur_sc = sc; best_val = (uint8_t)v; improved = 1; }
                }
                msg[i] = best_val;
            }
        }
        if (cur_sc > best_sc) {
            best_sc = cur_sc;
            memcpy(best_msg, msg, HQC_K1);
            rs_encode(best_msg, best_cw);
        }
    }
    assert_valid_rs_codeword(best_cw, "m_opt");
}

static inline void walsh_eval_5regimes(const uint64_t *err_bits, int blk_idx,
                                       uint8_t cw_opt_byte, uint8_t cw_sa_byte, double q_out[5]) {
    const uint64_t *ew = err_bits + blk_idx * 6;
    int wt = __builtin_popcountll(ew[0]) + __builtin_popcountll(ew[1])
           + __builtin_popcountll(ew[2]) + __builtin_popcountll(ew[3])
           + __builtin_popcountll(ew[4]) + __builtin_popcountll(ew[5]);
    if (wt < 96) { q_out[0] = q_out[1] = q_out[2] = q_out[3] = q_out[4] = 0.0; return; }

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
    if (h[0] > 0) { q_out[0] = q_out[1] = q_out[2] = q_out[3] = q_out[4] = 1.0; return; }

    int a0 = -h[0], max_other = 0;
    for (int j = 1; j < 128; j++) {
        int av = h[j] < 0 ? -h[j] : h[j];
        if (av > max_other) max_other = av;
    }
    if (max_other > a0) { q_out[0] = q_out[1] = q_out[2] = q_out[3] = q_out[4] = 1.0; return; }
    if (max_other < a0) { q_out[0] = q_out[1] = q_out[2] = q_out[3] = q_out[4] = 0.0; return; }

    unsigned msb_mask = 0;
    for (int j = 1; j < 128; j++) {
        int av = h[j] < 0 ? -h[j] : h[j];
        if (av == a0) {
            int msb = 31 - __builtin_clz((unsigned)j);
            msb_mask |= (1u << msb);
        }
    }
    int k = __builtin_popcount(msb_mask);
    q_out[0] = 0.0;
    q_out[1] = (double)(256 - (256 >> k)) / 256.0;
    q_out[2] = ((cw_opt_byte & 0x7Fu) & msb_mask) ? 1.0 : 0.0;
    q_out[3] = ((cw_sa_byte  & 0x7Fu) & msb_mask) ? 1.0 : 0.0;
    q_out[4] = 1.0;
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

typedef struct { int x[HQC_W], y[HQC_W]; double S, z; } KeySample;
typedef struct { double sum_q[5][W_SPAN]; long long cnt[W_SPAN]; } ChainStats5;

static void run_tilted_chain5(Rng *rng, const int *x, const int *y,
                              const uint8_t cw_opt[HQC_N1], const uint8_t cw_sa[HQC_N1],
                              double lambda, int burn_steps, int n_samples, int thin_steps,
                              ChainStats5 *st) {
    memset(st, 0, sizeof(*st));
    uint8_t in_r1[HQC_N] = {0}, in_r2[HQC_N] = {0}, in_e1[HQC_N] = {0};
    int r1[HQC_WR], r2[HQC_WR], e1[HQC_WE];
    uint8_t tmp_used[HQC_N] = {0};
    sample_weight(rng, r1, HQC_WR, tmp_used);
    sample_weight(rng, r2, HQC_WR, tmp_used);
    sample_weight(rng, e1, HQC_WE, tmp_used);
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
    for (long long step = 0; step < total_steps; step++) {
        int which = (int)rand_bounded(rng, 11), delta = 0;
        if (which < 5) {
            int idx = (int)rand_bounded(rng, HQC_WR), old_p = r2[idx], new_p;
            do { new_p = (int)rand_bounded(rng, HQC_N); } while (in_r2[new_p]);
            delta = apply_conv_swap(err, x, old_p, new_p);
            if (delta >= 0 || lambda == 0.0 || rand_u01(rng) < exp(lambda * (double)delta)) {
                in_r2[old_p] = 0; in_r2[new_p] = 1; r2[idx] = new_p; W_cur += delta;
            } else apply_conv_swap(err, x, new_p, old_p);
        } else if (which < 10) {
            int idx = (int)rand_bounded(rng, HQC_WR), old_p = r1[idx], new_p;
            do { new_p = (int)rand_bounded(rng, HQC_N); } while (in_r1[new_p]);
            delta = apply_conv_swap(err, y, old_p, new_p);
            if (delta >= 0 || lambda == 0.0 || rand_u01(rng) < exp(lambda * (double)delta)) {
                in_r1[old_p] = 0; in_r1[new_p] = 1; r1[idx] = new_p; W_cur += delta;
            } else apply_conv_swap(err, y, new_p, old_p);
        } else {
            int idx = (int)rand_bounded(rng, HQC_WE), old_p = e1[idx], new_p;
            do { new_p = (int)rand_bounded(rng, HQC_N); } while (in_e1[new_p]);
            delta = flip_bit_delta(err, old_p) + flip_bit_delta(err, new_p);
            if (delta >= 0 || lambda == 0.0 || rand_u01(rng) < exp(lambda * (double)delta)) {
                in_e1[old_p] = 0; in_e1[new_p] = 1; e1[idx] = new_p; W_cur += delta;
            } else { flip_bit_delta(err, new_p); flip_bit_delta(err, old_p); }
        }

        if (step >= burn_steps && ((step - burn_steps) % thin_steps == 0)) {
            if (W_cur >= W_MIN && W_cur <= W_MAX) {
                int wi = W_cur - W_MIN;
                double acc[5] = {0, 0, 0, 0, 0};
                for (int b = 0; b < HQC_N1; b++) {
                    double q5[5];
                    walsh_eval_5regimes(err, b, cw_opt[b], cw_sa[b], q5);
                    for (int r = 0; r < 5; r++) acc[r] += q5[r];
                }
                for (int r = 0; r < 5; r++) st->sum_q[r][wi] += acc[r];
                st->cnt[wi]++;
            }
        }
    }
}

static int solve4_checked(double A[4][4], double b[4], double x[4]) {
    double M[4][5];
    for (int i = 0; i < 4; i++) {
        for (int j = 0; j < 4; j++) M[i][j] = A[i][j];
        M[i][4] = b[i];
    }
    for (int col = 0; col < 4; col++) {
        int piv = col;
        for (int r = col + 1; r < 4; r++) if (fabs(M[r][col]) > fabs(M[piv][col])) piv = r;
        if (fabs(M[piv][col]) < 1e-14) return 0;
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
    return 1;
}

static void fit_quasilik5(const ChainStats5 *stats, const double *zs, int n_keys,
                          int regime, double theta[4]) {
    double tot_S = 0.0, tot_n = 0.0;
    for (int k = 0; k < n_keys; k++) {
        for (int wi = 0; wi < W_SPAN; wi++) {
            if (stats[k].cnt[wi] <= 0) continue;
            tot_S += stats[k].sum_q[regime][wi];
            tot_n += (double)stats[k].cnt[wi] * HQC_N1;
        }
    }
    theta[0] = log((tot_S > 1e-15) ? (tot_S / tot_n) : 1e-6);
    theta[1] = 0.005; theta[2] = 0.075; theta[3] = 0.0;
    int converged = 0;
    for (int it = 0; it < 50; it++) {
        double H[4][4] = {{0}}, g[4] = {0};
        for (int k = 0; k < n_keys; k++) {
            double z = zs[k];
            for (int wi = 0; wi < W_SPAN; wi++) {
                if (stats[k].cnt[wi] <= 0) continue;
                double n_kw = (double)stats[k].cnt[wi] * HQC_N1;
                double S_kw = stats[k].sum_q[regime][wi];
                double dW = (double)(W_MIN + wi - W_STAR);
                double phi[4] = {1.0, dW, z, dW * z};
                double eta = theta[0] + theta[1] * dW + theta[2] * z + theta[3] * dW * z;
                if (eta > 20.0) eta = 20.0;
                if (eta < -30.0) eta = -30.0;
                double mu = n_kw * exp(eta);
                double diff = S_kw - mu;
                for (int i = 0; i < 4; i++) {
                    g[i] += diff * phi[i];
                    for (int j = 0; j < 4; j++) H[i][j] += mu * phi[i] * phi[j];
                }
            }
        }
        double step[4];
        if (!solve4_checked(H, g, step)) { fprintf(stderr, "FATAL: Singular Hessian (regime=%d)\n", regime); exit(1); }
        double max_step = 0.0;
        for (int i = 0; i < 4; i++) { theta[i] += step[i]; if (fabs(step[i]) > max_step) max_step = fabs(step[i]); }
        if (max_step < 1e-10) { converged = 1; break; }
    }
    if (!converged) { fprintf(stderr, "FATAL: Newton-IRLS failed to converge (regime=%d)!\n", regime); exit(1); }
}

static void eval_mgf_all(const double *z_all, int M_dist, double c, double *M1_out, double *M16_out) {
    double m1 = 0.0, m16 = 0.0;
    for (int i = 0; i < M_dist; i++) {
        m1 += exp(c * z_all[i]);
        m16 += exp(16.0 * c * z_all[i]);
    }
    *M1_out = m1 / (double)M_dist;
    *M16_out = m16 / (double)M_dist;
}

static double jackknife_se(const double *vals, int n) {
    double m = 0.0, ss = 0.0;
    for (int i = 0; i < n; i++) m += vals[i];
    m /= (double)n;
    for (int i = 0; i < n; i++) ss += (vals[i] - m) * (vals[i] - m);
    return sqrt(((double)(n - 1) / (double)n) * ss);
}

int main(void) {
    /* 0. Fail-fast KAT + 30-syndrome verification of RS[46,16,31] encoder */
    verify_rs_kat();

    /* 1. Constructive LEGAL RS[46,16,31] witnesses maximizing expected 2-way tie loss */
    uint8_t msg_opt[HQC_K1], cw_opt[HQC_N1];
    find_optimal_adv_codeword(msg_opt, cw_opt);
    double sc_opt = cw_tie_score(cw_opt);

    /* Stronger legal RS[46,16,31] witness found by 2-byte neighborhood + simulated annealing */
    static const uint8_t msg_sa[HQC_K1] = {
        0xf0, 0xff, 0xf3, 0xff, 0xff, 0x50, 0xff, 0x7e,
        0xff, 0xff, 0xff, 0xcf, 0xff, 0xff, 0xff, 0xff
    };
    uint8_t cw_sa[HQC_N1];
    rs_encode(msg_sa, cw_sa);
    assert_valid_rs_codeword(cw_sa, "m_sa");
    double sc_sa = cw_tie_score(cw_sa);

    uint8_t msg_7f[HQC_K1], cw_7f[HQC_N1];
    memset(msg_7f, 0x7F, HQC_K1); rs_encode(msg_7f, cw_7f);
    assert_valid_rs_codeword(cw_7f, "all_0x7F");
    double sc_7f = cw_tie_score(cw_7f);

    printf("================================================================================================================\n");
    printf("Boss #2 (Red-Team Hardened v2.1): Legal RS[46,16,31] Fixed-Message + S_intra Dispersion Proxy at W = 6454 (HQC-1)\n");
    printf("RS KAT (Witness.lean msg1) & 30-syndrome checks: PASS (0/30 nonzero syndromes for all witnesses)\n");
    printf("================================================================================================================\n");
    printf("Constructive legal RS[46,16,31] witnesses (expected 2-way tie loss sum_b (c_b & 0x7F)/127):\n");
    printf("  Uniform random codeword expectation : 23.000 / 46 (50.00%% tie loss)\n");
    printf("  All-0x7F legal RS codeword          : %.3f / 46 (%.2f%% tie loss)\n", sc_7f, 100.0 * sc_7f / 46.0);
    printf("  Coord-ascent legal witness m_opt    : %.3f / 46 (%.2f%% tie loss) [", sc_opt, 100.0 * sc_opt / 46.0);
    for (int i = 0; i < HQC_K1; i++) printf("%02x", msg_opt[i]);
    printf("]\n");
    printf("  2-byte/SA legal witness m_sa        : %.3f / 46 (%.2f%% tie loss) [", sc_sa, 100.0 * sc_sa / 46.0);
    for (int i = 0; i < HQC_K1; i++) printf("%02x", msg_sa[i]);
    printf("]\n\n");
    fflush(stdout);

    /* 2. Sample 50,000 uniform random HQC-1 keys & select 11 strictly distinct stratified keys */
    Rng key_rng;
    rng_seed(&key_rng, 0x2026120600000001ULL);
    uint8_t used[HQC_N] = {0};
    const int M_DIST = 50000;
    double *S_all = (double *)malloc((size_t)M_DIST * sizeof(double));
    double *z_all = (double *)malloc((size_t)M_DIST * sizeof(double));
    double targets[11] = {-2.5, -1.5, -0.5, 0.0, 1.0, 2.0, 3.0, 4.0, 4.5, 5.0, 99.0};
    KeySample strat[11];
    double best_dist[11]; for (int k = 0; k < 11; k++) best_dist[k] = 1e30;
    int has_key[11] = {0};
    double max_S = -1.0;

    int x[HQC_W], y[HQC_W];
    double s1 = 0, s2 = 0;
    for (int i = 0; i < 3000; i++) {
        sample_weight(&key_rng, x, HQC_W, used); sample_weight(&key_rng, y, HQC_W, used);
        double S = compute_S_intra(x, y); s1 += S; s2 += S * S;
    }
    double mu0 = s1 / 3000.0, sd0 = sqrt(s2 / 3000.0 - mu0 * mu0);
    s1 = 0; s2 = 0;
    for (int i = 0; i < M_DIST; i++) {
        sample_weight(&key_rng, x, HQC_W, used); sample_weight(&key_rng, y, HQC_W, used);
        sort_key(x, y);
        double S = compute_S_intra(x, y);
        S_all[i] = S; s1 += S; s2 += S * S;
        double z0 = (S - mu0) / sd0;
        if (S > max_S) {
            max_S = S; memcpy(strat[10].x, x, sizeof(x)); memcpy(strat[10].y, y, sizeof(y));
            strat[10].S = S; has_key[10] = 1; continue;
        }
        int best_slot = -1; double best_improve = 0.0;
        for (int k = 0; k < 10; k++) {
            double d = fabs(z0 - targets[k]);
            if (d < best_dist[k] && (best_dist[k] - d) > best_improve) { best_improve = best_dist[k] - d; best_slot = k; }
        }
        if (best_slot >= 0) {
            best_dist[best_slot] = fabs(z0 - targets[best_slot]);
            memcpy(strat[best_slot].x, x, sizeof(x)); memcpy(strat[best_slot].y, y, sizeof(y));
            strat[best_slot].S = S; has_key[best_slot] = 1;
        }
    }
    for (int k = 0; k < 11; k++) {
        if (!has_key[k]) { fprintf(stderr, "FATAL: Unfilled stratified slot %d!\n", k); return 1; }
    }
    for (int i = 0; i < 11; i++)
        for (int j = i + 1; j < 11; j++)
            if (keys_equal(strat[i].x, strat[i].y, strat[j].x, strat[j].y)) {
                fprintf(stderr, "FATAL: Duplicate stratified keys (%d, %d)!\n", i, j); return 1;
            }

    double mu_S = s1 / M_DIST, sd_S = sqrt(s2 / M_DIST - mu_S * mu_S);
    for (int i = 0; i < M_DIST; i++) z_all[i] = (S_all[i] - mu_S) / sd_S;
    double zs[11];
    for (int k = 0; k < 11; k++) { strat[k].z = (strat[k].S - mu_S) / sd_S; zs[k] = strat[k].z; }

    /* 3. Run in-sample tilted MCMC (11 keys, 5 replicates/key) */
    const int N_REP = 5;
    const double LAMBDA = 0.123;
    ChainStats5 agg[11];
    memset(agg, 0, sizeof(agg));
    for (int k = 0; k < 11; k++) {
        for (int r = 0; r < N_REP; r++) {
            Rng crng;
            rng_seed(&crng, 0xA000000000000000ULL + (uint64_t)k * 1000ULL + (uint64_t)r);
            ChainStats5 st;
            run_tilted_chain5(&crng, strat[k].x, strat[k].y, cw_opt, cw_sa, LAMBDA, 6000, 1200, 300, &st);
            for (int wi = 0; wi < W_SPAN; wi++) {
                agg[k].cnt[wi] += st.cnt[wi];
                for (int rg = 0; rg < 5; rg++) agg[k].sum_q[rg][wi] += st.sum_q[rg][wi];
            }
        }
    }

    const char *names[5] = {
        "Best-case (m = 00..00)",
        "Uniform random message",
        "Legal RS witness m_opt",
        "Legal RS witness m_sa",
        "Worst-case tie envelope"
    };
    double th[5][4], M1[5], M16[5], J_hat[5];
    for (int rg = 0; rg < 5; rg++) {
        fit_quasilik5(agg, zs, 11, rg, th[rg]);
        eval_mgf_all(z_all, M_DIST, th[rg][2], &M1[rg], &M16[rg]);
        J_hat[rg] = log2(M16[rg] / pow(M1[rg], 16.0));
    }

    /* Paired LOO Jackknife across the 11 distinct keys for c1, z=0 shift, and unified cross-key ratio */
    double loo_c1[5][11], loo_z0_shift[5][11], loo_unified[5][11];
    ChainStats5 sub[10]; double sub_z[10];
    for (int leave = 0; leave < 11; leave++) {
        int idx = 0;
        for (int k = 0; k < 11; k++) {
            if (k == leave) continue;
            sub[idx] = agg[k]; sub_z[idx] = zs[k]; idx++;
        }
        double t_loo[5][4], m1_l[5], m16_l[5];
        for (int rg = 0; rg < 5; rg++) {
            fit_quasilik5(sub, sub_z, 10, rg, t_loo[rg]);
            eval_mgf_all(z_all, M_DIST, t_loo[rg][2], &m1_l[rg], &m16_l[rg]);
            loo_c1[rg][leave] = t_loo[rg][2];
        }
        for (int rg = 0; rg < 5; rg++) {
            double s16 = 16.0 * (t_loo[rg][0] - t_loo[1][0]) / log(2.0);
            loo_z0_shift[rg][leave] = s16;
            loo_unified[rg][leave] = s16 + log2(m16_l[rg] / m16_l[1]);
        }
    }

    printf("IN-SAMPLE ZERO-INCLUSIVE QUASI-LIKELIHOOD AT W = 6454 (11 distinct keys, 5 reps/key, paired LOO Jackknife SE):\n");
    printf("%-24s | p(z=0,6454)  | c1 +/- SE_key       | z=0 16*dlog2(p) +/- SE | J_m     | Unified E[p_m^16]/E[p_u^16] +/- SE\n", "Message Regime");
    printf("-------------------------+--------------+---------------------+------------------------+---------+-----------------------------------\n");
    for (int rg = 0; rg < 5; rg++) {
        double p0 = exp(th[rg][0]);
        double z0_shift = 16.0 * (th[rg][0] - th[1][0]) / log(2.0);
        double unified = z0_shift + log2(M16[rg] / M16[1]);
        printf("%-24s | %.6e | %.5f +/- %.5f | %+7.4f +/- %.4f bit | %+.4f | %+7.4f +/- %.4f bit\n",
               names[rg], p0, th[rg][2], jackknife_se(loo_c1[rg], 11),
               z0_shift, jackknife_se(loo_z0_shift[rg], 11), J_hat[rg],
               unified, jackknife_se(loo_unified[rg], 11));
    }
    double diff_opt_zero_unified = (16.0 * (th[2][0] - th[0][0]) / log(2.0)) + log2(M16[2] / M16[0]);
    double diff_sa_zero_unified  = (16.0 * (th[3][0] - th[0][0]) / log(2.0)) + log2(M16[3] / M16[0]);
    printf("  Unified cross-key 16th-power proxy gap (m_opt vs m=00..00): %+.4f bits\n", diff_opt_zero_unified);
    printf("  Unified cross-key 16th-power proxy gap (m_sa  vs m=00..00): %+.4f bits\n", diff_sa_zero_unified);

    /* 4. Independent 15-key Out-of-Sample (OOS) validation across all 5 regimes (separate PRNG seed) */
    Rng oos_rng;
    rng_seed(&oos_rng, 0xC0FFEE2026120699ULL);
    const int N_OOS = 15;
    KeySample oos_keys[15]; double oos_zs[15]; ChainStats5 oos_stats[15];
    for (int k = 0; k < N_OOS; k++) {
        sample_weight(&oos_rng, oos_keys[k].x, HQC_W, used);
        sample_weight(&oos_rng, oos_keys[k].y, HQC_W, used);
        sort_key(oos_keys[k].x, oos_keys[k].y);
        oos_keys[k].S = compute_S_intra(oos_keys[k].x, oos_keys[k].y);
        oos_keys[k].z = (oos_keys[k].S - mu_S) / sd_S;
        oos_zs[k] = oos_keys[k].z;
        Rng crng; rng_seed(&crng, 0xD000000000000000ULL + (uint64_t)k * 1000ULL);
        run_tilted_chain5(&crng, oos_keys[k].x, oos_keys[k].y, cw_opt, cw_sa, LAMBDA, 6000, 3000, 300, &oos_stats[k]);
    }
    double oos_th[5][4], oos_M1[5], oos_M16[5];
    for (int rg = 0; rg < 5; rg++) {
        fit_quasilik5(oos_stats, oos_zs, N_OOS, rg, oos_th[rg]);
        eval_mgf_all(z_all, M_DIST, oos_th[rg][2], &oos_M1[rg], &oos_M16[rg]);
    }
    printf("\nOUT-OF-SAMPLE VALIDATION (15 independent uniform random HQC-1 keys, separate PRNG seed):\n");
    for (int rg = 0; rg < 5; rg++) {
        double z0_oos = 16.0 * (oos_th[rg][0] - oos_th[1][0]) / log(2.0);
        double uni_oos = z0_oos + log2(oos_M16[rg] / oos_M16[1]);
        printf("  %-24s | OOS p(z=0)=%.6e | OOS z=0 shift=%+7.4f bit | OOS unified=%+7.4f bit | OOS c1=%.5f\n",
               names[rg], exp(oos_th[rg][0]), z0_oos, uni_oos, oos_th[rg][2]);
    }
    printf("================================================================================================================\n");

    free(S_all); free(z_all);
    return 0;
}
