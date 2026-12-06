/*
 * Boss #2: Worst-Case Message Attack (delta_PKE = E_K[max_m D(K, m)])
 *          + Local Secret-Key Clustering (S_intra) Amplification at W = 6454 (HQC-1)
 *
 * Evaluates FOUR exact inner-block failure regimes simultaneously via 1-WHT per block
 * (using the Lean-4-proved bitwise tie-breaking identity lt_xor_iff_bit_zero):
 *   1. Best-case fixed message m_zero = 00..00 (RS codeword = all 0x00, wins 100% of ties)
 *   2. Uniform random message m ~ U(F_2^128) (exact q_i = 1 - 2^{-|H|})
 *   3. Optimal real adversarial RS[46, 16, 31] codeword c_opt = RS.Encode(m_opt)
 *      maximizing expected 2-way tie loss sum_{b=0}^{45} (c_b mod 128) / 127
 *   4. Theoretical worst-case tie envelope q_worst (loses 100% of all ties)
 *
 * Uses the exact same 11 distinct stratified HQC-1 keys (5 replicates/key) and 15 independent
 * OOS keys as exp_priority1_saddle_is.c, with zero-inclusive Newton-IRLS and LOO Jackknife SEs.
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

/* Exact HQC-1 RS[46, 16, 31] generator polynomial over GF(256) (0x11B, alpha=0x03) */
static const uint8_t RS_G[31] = {
    74, 81, 224, 152, 232, 121, 148, 227, 47, 50,
    181, 134, 179, 240, 223, 52, 210, 88, 219, 108,
    5, 198, 23, 212, 16, 200, 15, 228, 128, 217, 1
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

/* Systematic RS[46, 16, 31] encoder matching HQC v5.1 Spec pp. 23-31 (parity [0..29], msg [30..45]) */
static void rs_encode(const uint8_t msg[HQC_K1], uint8_t cw[HQC_N1]) {
    uint8_t rem[30] = {0};
    for (int i = HQC_K1 - 1; i >= 0; i--) {
        uint8_t fb = msg[i] ^ rem[29];
        for (int j = 29; j > 0; j--) {
            rem[j] = rem[j - 1] ^ gf256_mul(fb, RS_G[j]);
        }
        rem[0] = gf256_mul(fb, RS_G[0]);
    }
    memcpy(cw, rem, 30);
    memcpy(cw + 30, msg, HQC_K1);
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
static double rand_normal(Rng *r) {
    double u1 = rand_u01(r); if (u1 < 1e-15) u1 = 1e-15;
    double u2 = rand_u01(r);
    return sqrt(-2.0 * log(u1)) * cos(2.0 * M_PI * u2);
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
static int cmp_double(const void *a, const void *b) {
    double da = *(const double *)a, db = *(const double *)b;
    return (da > db) - (da < db);
}

/* Search for a real RS[46,16,31] codeword maximizing expected 2-way tie loss sum_b (c_b & 0x7F)/127 */
static double cw_tie_score(const uint8_t cw[HQC_N1]) {
    double s = 0.0;
    for (int b = 0; b < HQC_N1; b++) s += (double)(cw[b] & 0x7F) / 127.0;
    return s;
}

static void find_optimal_adv_codeword(uint8_t best_msg[HQC_K1], uint8_t best_cw[HQC_N1]) {
    Rng rng;
    rng_seed(&rng, 0xBAD0C0DE20261207ULL);
    uint8_t msg[HQC_K1], cw[HQC_N1];
    /* Start from all-0x7F (all 16 systematic bytes lose 100% of ties) */
    memset(best_msg, 0x7F, HQC_K1);
    rs_encode(best_msg, best_cw);
    double best_sc = cw_tie_score(best_cw);

    /* Multi-start coordinate ascent over GF(256)^16 */
    for (int restart = 0; restart < 200; restart++) {
        if (restart == 0) {
            memset(msg, 0x7F, HQC_K1);
        } else if (restart == 1) {
            memset(msg, 0xFF, HQC_K1);
        } else {
            for (int i = 0; i < HQC_K1; i++) msg[i] = (uint8_t)rand_bounded(&rng, 256);
        }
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
                    if (sc > cur_sc + 1e-12) {
                        cur_sc = sc; best_val = (uint8_t)v; improved = 1;
                    }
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
}

/*
 * Single 1-WHT evaluation returning all 4 failure regimes for block blk_idx:
 *   q_out[0] = m_zero (00..00, wins all ties)
 *   q_out[1] = uniform random message (1 - 2^{-|H|})
 *   q_out[2] = real adversarial RS codeword byte cw_adv_byte
 *   q_out[3] = worst-case tie envelope (loses all ties)
 */
static inline void walsh_eval_4regimes(const uint64_t *err_bits, int blk_idx,
                                       uint8_t cw_adv_byte, double q_out[4]) {
    const uint64_t *ew = err_bits + blk_idx * 6;
    int wt = __builtin_popcountll(ew[0]) + __builtin_popcountll(ew[1])
           + __builtin_popcountll(ew[2]) + __builtin_popcountll(ew[3])
           + __builtin_popcountll(ew[4]) + __builtin_popcountll(ew[5]);
    if (wt < 96) {
        q_out[0] = q_out[1] = q_out[2] = q_out[3] = 0.0;
        return;
    }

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
    if (h[0] > 0) {
        q_out[0] = q_out[1] = q_out[2] = q_out[3] = 1.0;
        return;
    }

    int a0 = -h[0];
    int max_other = 0;
    for (int j = 1; j < 128; j++) {
        int av = h[j] < 0 ? -h[j] : h[j];
        if (av > max_other) max_other = av;
    }
    if (max_other > a0) {
        q_out[0] = q_out[1] = q_out[2] = q_out[3] = 1.0;
        return;
    }
    if (max_other < a0) {
        q_out[0] = q_out[1] = q_out[2] = q_out[3] = 0.0;
        return;
    }

    /* Exact tie: h[0] < 0 and max_other == a0 */
    unsigned msb_mask = 0;
    for (int j = 1; j < 128; j++) {
        int av = h[j] < 0 ? -h[j] : h[j];
        if (av == a0) {
            int msb = 31 - __builtin_clz((unsigned)j);
            msb_mask |= (1u << msb);
        }
    }
    int k = __builtin_popcount(msb_mask);
    q_out[0] = 0.0;                                       /* m = 00..00 wins all ties */
    q_out[1] = (double)(256 - (256 >> k)) / 256.0;        /* uniform message */
    q_out[2] = ((cw_adv_byte & 0x7Fu) & msb_mask) ? 1.0 : 0.0; /* exact RS codeword byte */
    q_out[3] = 1.0;                                       /* worst-case tie envelope */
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

typedef struct {
    double sum_q[4][W_SPAN];
    long long cnt[W_SPAN];
} ChainStats4;

static void run_tilted_chain4(Rng *rng, const int *x, const int *y, const uint8_t cw_adv[HQC_N1],
                              double lambda, int burn_steps, int n_samples, int thin_steps,
                              ChainStats4 *st) {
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
        int which = (int)rand_bounded(rng, 11);
        int delta = 0;
        if (which < 5) {
            int idx = (int)rand_bounded(rng, HQC_WR);
            int old_p = r2[idx], new_p;
            do { new_p = (int)rand_bounded(rng, HQC_N); } while (in_r2[new_p]);
            delta = apply_conv_swap(err, x, old_p, new_p);
            if (delta >= 0 || lambda == 0.0 || rand_u01(rng) < exp(lambda * (double)delta)) {
                in_r2[old_p] = 0; in_r2[new_p] = 1; r2[idx] = new_p; W_cur += delta;
            } else {
                apply_conv_swap(err, x, new_p, old_p);
            }
        } else if (which < 10) {
            int idx = (int)rand_bounded(rng, HQC_WR);
            int old_p = r1[idx], new_p;
            do { new_p = (int)rand_bounded(rng, HQC_N); } while (in_r1[new_p]);
            delta = apply_conv_swap(err, y, old_p, new_p);
            if (delta >= 0 || lambda == 0.0 || rand_u01(rng) < exp(lambda * (double)delta)) {
                in_r1[old_p] = 0; in_r1[new_p] = 1; r1[idx] = new_p; W_cur += delta;
            } else {
                apply_conv_swap(err, y, new_p, old_p);
            }
        } else {
            int idx = (int)rand_bounded(rng, HQC_WE);
            int old_p = e1[idx], new_p;
            do { new_p = (int)rand_bounded(rng, HQC_N); } while (in_e1[new_p]);
            delta = flip_bit_delta(err, old_p) + flip_bit_delta(err, new_p);
            if (delta >= 0 || lambda == 0.0 || rand_u01(rng) < exp(lambda * (double)delta)) {
                in_e1[old_p] = 0; in_e1[new_p] = 1; e1[idx] = new_p; W_cur += delta;
            } else {
                flip_bit_delta(err, new_p); flip_bit_delta(err, old_p);
            }
        }

        if (step >= burn_steps && ((step - burn_steps) % thin_steps == 0)) {
            if (W_cur >= W_MIN && W_cur <= W_MAX) {
                int wi = W_cur - W_MIN;
                double acc[4] = {0, 0, 0, 0};
                for (int b = 0; b < HQC_N1; b++) {
                    double q4[4];
                    walsh_eval_4regimes(err, b, cw_adv[b], q4);
                    for (int r = 0; r < 4; r++) acc[r] += q4[r];
                }
                for (int r = 0; r < 4; r++) st->sum_q[r][wi] += acc[r];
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

static void fit_quasilik4(const ChainStats4 *stats, const double *zs, int n_keys,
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
    for (int it = 0; it < 40; it++) {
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
        if (!solve4_checked(H, g, step)) { fprintf(stderr, "Singular Hessian!\n"); exit(1); }
        double max_step = 0.0;
        for (int i = 0; i < 4; i++) { theta[i] += step[i]; if (fabs(step[i]) > max_step) max_step = fabs(step[i]); }
        if (max_step < 1e-10) break;
    }
}

static void jackknife_regime(const ChainStats4 *stats, const double *zs, int n_keys, int regime,
                             double *se_a0, double *se_c1) {
    ChainStats4 *sub = (ChainStats4 *)malloc((size_t)(n_keys - 1) * sizeof(ChainStats4));
    double *sub_z = (double *)malloc((size_t)(n_keys - 1) * sizeof(double));
    double a0s[15], c1s[15];
    for (int leave = 0; leave < n_keys; leave++) {
        int idx = 0;
        for (int k = 0; k < n_keys; k++) {
            if (k == leave) continue;
            sub[idx] = stats[k]; sub_z[idx] = zs[k]; idx++;
        }
        double th[4];
        fit_quasilik4(sub, sub_z, n_keys - 1, regime, th);
        a0s[leave] = th[0]; c1s[leave] = th[2];
    }
    double ma = 0, mc = 0, sa = 0, sc = 0;
    for (int i = 0; i < n_keys; i++) { ma += a0s[i]; mc += c1s[i]; }
    ma /= n_keys; mc /= n_keys;
    for (int i = 0; i < n_keys; i++) { sa += (a0s[i]-ma)*(a0s[i]-ma); sc += (c1s[i]-mc)*(c1s[i]-mc); }
    *se_a0 = sqrt(((double)(n_keys - 1) / (double)n_keys) * sa);
    *se_c1 = sqrt(((double)(n_keys - 1) / (double)n_keys) * sc);
    free(sub); free(sub_z);
}

int main(void) {
    /* 1. Find optimal real adversarial RS[46,16,31] codeword */
    uint8_t msg_opt[HQC_K1], cw_opt[HQC_N1];
    find_optimal_adv_codeword(msg_opt, cw_opt);
    double sc_opt = cw_tie_score(cw_opt);
    uint8_t msg_7f[HQC_K1], cw_7f[HQC_N1];
    memset(msg_7f, 0x7F, HQC_K1); rs_encode(msg_7f, cw_7f);
    double sc_7f = cw_tie_score(cw_7f);

    printf("=======================================================================================================\n");
    printf("Boss #2: Worst-Case Message Attack + Weak-Key S_intra Amplification at W = 6454 (HQC-1)\n");
    printf("=======================================================================================================\n");
    printf("Real RS[46,16,31] adversarial codeword search (expected 2-way tie loss sum_b (c_b & 0x7F)/127):\n");
    printf("  Uniform random codeword expectation : 23.000 / 46 (50.00%% tie loss)\n");
    printf("  All-0x7F message (7F..7F)           : %.3f / 46 (%.2f%% tie loss)\n", sc_7f, 100.0 * sc_7f / 46.0);
    printf("  Optimized RS codeword m_opt         : %.3f / 46 (%.2f%% tie loss)\n", sc_opt, 100.0 * sc_opt / 46.0);
    printf("  m_opt hex: ");
    for (int i = 0; i < HQC_K1; i++) printf("%02x", msg_opt[i]);
    printf("\n\n");
    fflush(stdout);

    /* 2. Exact same 50,000-key pool & 11 distinct stratified keys as exp_priority1_saddle_is.c */
    Rng key_rng;
    rng_seed(&key_rng, 0x2026120600000001ULL);
    uint8_t used[HQC_N] = {0};
    const int M_DIST = 50000;
    double *S_all = (double *)malloc((size_t)M_DIST * sizeof(double));
    double targets[11] = {-2.5, -1.5, -0.5, 0.0, 1.0, 2.0, 3.0, 4.0, 4.5, 5.0, 99.0};
    KeySample strat[11];
    double best_dist[11]; for (int k = 0; k < 11; k++) best_dist[k] = 1e30;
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
            max_S = S; memcpy(strat[10].x, x, sizeof(x)); memcpy(strat[10].y, y, sizeof(y)); strat[10].S = S; continue;
        }
        int best_slot = -1; double best_improve = 0.0;
        for (int k = 0; k < 10; k++) {
            double d = fabs(z0 - targets[k]);
            if (d < best_dist[k] && (best_dist[k] - d) > best_improve) { best_improve = best_dist[k] - d; best_slot = k; }
        }
        if (best_slot >= 0) {
            best_dist[best_slot] = fabs(z0 - targets[best_slot]);
            memcpy(strat[best_slot].x, x, sizeof(x)); memcpy(strat[best_slot].y, y, sizeof(y)); strat[best_slot].S = S;
        }
    }
    double mu_S = s1 / M_DIST, sd_S = sqrt(s2 / M_DIST - mu_S * mu_S);
    double zs[11];
    for (int k = 0; k < 11; k++) { strat[k].z = (strat[k].S - mu_S) / sd_S; zs[k] = strat[k].z; }

    /* 3. Run 5 replicates/key tilted swap MCMC evaluating all 4 regimes simultaneously */
    const int N_REP = 5;
    const double LAMBDA = 0.123;
    ChainStats4 agg[11];
    memset(agg, 0, sizeof(agg));
    for (int k = 0; k < 11; k++) {
        for (int r = 0; r < N_REP; r++) {
            Rng crng;
            rng_seed(&crng, 0xA000000000000000ULL + (uint64_t)k * 1000ULL + (uint64_t)r);
            ChainStats4 st;
            run_tilted_chain4(&crng, strat[k].x, strat[k].y, cw_opt, LAMBDA, 6000, 1200, 300, &st);
            for (int wi = 0; wi < W_SPAN; wi++) {
                agg[k].cnt[wi] += st.cnt[wi];
                for (int rg = 0; rg < 4; rg++) agg[k].sum_q[rg][wi] += st.sum_q[rg][wi];
            }
        }
    }

    const char *names[4] = {
        "Best-case (m = 00..00)",
        "Uniform random message",
        "Real RS codeword m_opt",
        "Worst-case tie envelope"
    };
    double th[4][4], se_a0[4], se_c1[4], j_hat[4], j_lo[4], j_hi[4];

    for (int rg = 0; rg < 4; rg++) {
        fit_quasilik4(agg, zs, 11, rg, th[rg]);
        jackknife_regime(agg, zs, 11, rg, &se_a0[rg], &se_c1[rg]);

        double beta = th[rg][2];
        double mgf1 = 0.0, mgf16 = 0.0;
        for (int i = 0; i < M_DIST; i++) {
            double zi = (S_all[i] - mu_S) / sd_S;
            mgf1 += exp(beta * zi); mgf16 += exp(16.0 * beta * zi);
        }
        mgf1 /= M_DIST; mgf16 /= M_DIST;
        j_hat[rg] = log2(mgf16 / pow(mgf1, 16.0));

        Rng brng; rng_seed(&brng, 0xB007574A00000001ULL + (uint64_t)rg);
        const int NB = 2000;
        double *jb = (double *)malloc((size_t)NB * sizeof(double));
        for (int b = 0; b < NB; b++) {
            double bb = beta + se_c1[rg] * rand_normal(&brng);
            double bm1 = 0, bm16 = 0;
            for (int i = 0; i < M_DIST; i++) {
                int idx = (int)rand_bounded(&brng, M_DIST);
                double zi = (S_all[idx] - mu_S) / sd_S;
                bm1 += exp(bb * zi); bm16 += exp(16.0 * bb * zi);
            }
            bm1 /= M_DIST; bm16 /= M_DIST;
            jb[b] = log2(bm16 / pow(bm1, 16.0));
        }
        qsort(jb, NB, sizeof(double), cmp_double);
        j_lo[rg] = jb[50]; j_hi[rg] = jb[1949];
        free(jb);
    }

    double p_unif = exp(th[1][0]);
    printf("ZERO-INCLUSIVE QUASI-LIKELIHOOD AT W = 6454 (11 stratified keys, 5 reps/key, LOO Jackknife SE):\n");
    printf("%-24s | p(z=0,6454)  | ratio/unif | 16*dlog2(p) | c1 +/- SE_key     | J_hat [95%% CI] | Total shift\n", "Message Regime");
    printf("-------------------------+--------------+------------+-------------+-------------------+----------------+------------\n");
    for (int rg = 0; rg < 4; rg++) {
        double p0 = exp(th[rg][0]);
        double ratio = p0 / p_unif;
        double shift16 = 16.0 * log2(ratio);
        double total_shift = shift16 + j_hat[rg];
        printf("%-24s | %.6e |   %.4f   | %+7.4f bit | %.5f +/- %.5f | %+.4f [%+.2f,%+.2f] | %+7.4f bit\n",
               names[rg], p0, ratio, shift16, th[rg][2], se_c1[rg],
               j_hat[rg], j_lo[rg], j_hi[rg], total_shift);
    }
    printf("=======================================================================================================\n");
    free(S_all);
    return 0;
}
