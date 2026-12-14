# HQC Decryption Failure Rate: Lean 4 Formalization & Model 2 Numerical Audit

**TL;DR:** Machine-checked HQC-1 decryption-failure counterexample and outward-rounded Model 2 DFR auditing for NIST HQC — zero `sorry`, zero `native_decide`, zero custom axioms in the verified core.

Lean `4.37.0-rc1` formalization, partial outward-rounded Model 2 numerical auditing, and key-conditioned rare-event analysis of **NIST HQC (2026-10-12 / v5.1)** Decryption Failure Rate (DFR) modeling.

## Scope & Verified Results

1. **Zero-Stitching End-to-End HQC-1 Three-Way Counterexample (`HqcDfr/Witness.lean`, 17 public declarations)**:
   Machine-checked in the Lean 4 pure kernel (zero `sorry`, zero `native_decide`, zero custom axioms) in the ideal fixed-weight HQC-PKE algebraic model, directly from literal cyclic convolution in $\mathbb{F}_2[X]/(X^{17669}-1)$ through 46-block slicing, exact `dRM(1,7)[384, 8, 192]` decoding (LSB-first ring / MSB-first byte order, first-peak tie-breaking, Spec pp. 19, 34-37), and exact `GF(256)` (irreducible `0x11B`, primitive element `0x03`, order `255`) / `RS[46, 16, 31]` decoding (Spec pp. 23-31). For valid HQC-1 weights `(67, 67, 76, 76, 76)` and total error weight `1668`:
   - `hqc1_e2e_m0_succeeds`: Under `(wx, wy, wr1, wr2, we1)`, message `m0 = 00..00` yields 15 inner dRM errors and RS recovers `m0` intact.
   - `hqc1_e2e_m1_fails`: Under the exact same error vectors, changing only the last byte to `0x40` (`m1 = 00..40`) loses a 96-vs-96 two-way tie at block 45, producing 16 systematic inner errors, 0 systematic locator roots, and RS failure (`≠ m1`).
   - `hqc1_e2e_shifted_m1_succeeds`: Cyclically shifting `(wr1, wr2, we1)` by `-11520 mod 17669` moves all 16 inner errors to parity positions `[0..15]`, and `rsDecode` still recovers `m1` intact.
   - `systematic_errors_exceed_degree_uncorrectable`: Unconditional algebraic theorem over any field `F` proving that any error-locator polynomial $\sigma$ with $\sigma(0) = 1$ and $\deg(\sigma) \le t$ misses at least one root among any $S \subseteq F$ with $|S| > t$.
   - *Scope note*: These theorems establish deterministic ideal fixed-weight witnesses refuting pointwise message-independence, the Spec p. 64 weight equivalence claim, and `F -> D`. Seed reachability under the XOF sampler and probabilistic DFR bounds are outside the scope of these deterministic witnesses.

2. **Selected Spec Section 6.1 Combinatorial Identities & MDS Auxiliary Bounds (`HqcDfr/Core.lean`, `HqcDfr/MdsBound.lean`, 17 public declarations)**:
   - Formalizes selected combinatorial identities and inequalities underlying Propositions 6.1.1-6.1.4 and the Model 1 binomial-tail analysis (`Core.lean`), plus a hardened `overlapCount` with explicit out-of-bounds zero guard (`overlapCount_eq_zero_of_gt_w`).
   - Formalizes auxiliary combinatorial and polynomial Chernoff lemmas used in the MDS uniform-message Model 2 upper bound (`MdsBound.lean`: `indicator_ge_le_choose`, `mdsInnerA_le_choose`, `mdsInnerA_zero_of_lt_half`, `coeff_mul_pow_le_eval`, `coeff_le_eval_div_pow`).

3. **Auxiliary Algebraic, Global-Sum Invariance, Walsh Non-Vanishing, Tie-Breaking Bit Characterization & Finite-Sample Lemmas (`HqcDfr/KeySpectrum.lean`, 12 public declarations)**:
   - `block_variance_triangular_sum`: Exact triangular-kernel block variance decomposition $\sum_{i,j<B} f(|i-j|) = B f(0) + 2\sum_{d=1}^{B-1}(B-d)f(d)$.
   - `cyclic_autocorr_sum_fixed_weight`: Proves $\sum_{d=1}^{n-1} A_x(d) = |x|(|x|-1)$ for any $x \subseteq [0, n)$, establishing algebraically why the first-order linear autocorrelation sum in global syndrome-weight variance is key-invariant across all fixed-weight keys (unlike the truncated local kernel $S_{\mathrm{intra}}$).
   - `sIntra_eq_zero_iff_no_intra_collision`: Exact biconditional characterization of $S_{\mathrm{intra}}(x, y) = 0$.
   - `odd_rep_walsh_nonzero`, `odd_rep_walsh_nonzero_of_h0_zero`: Proves that for any odd repetition count $r$ (`r = 3` in HQC-1, `r = 5` in HQC-3/HQC-5) and any integer coordinate-sum vector $u : \mathrm{Fin}\,128 \to \mathbb{Z}$, the centered Walsh-Hadamard transform $\mathrm{WHT}(2u - r)$ cannot vanish identically (so `h[0] = 0` implies $\exists j \neq 0, h[j] \neq 0$).
   - `lt_xor_iff_bit_zero`: Proves the core bitwise tie-breaking identity $m < (m \oplus j) \iff \mathrm{bit}_k(m) = 0$ for $2^k \le j < 2^{k+1}$ underlying the exact 1-WHT uniform-message failure probability $q_i(e_i) = 1 - 2^{-|H|}$.
   - `symmDiff_card_add_two_inter`, `pairBias_mono_autocorr`, `bernoulli_rat_ineq`, `jensen_pow_avg_le`, `jensen_sq_exact_gap`.
   - *Scope note*: These are auxiliary algebraic and finite-space probability lemmas; formally bridging them to the full HQC fixed-weight convolution probability space (via exact hypergeometric parity covariance $\gamma_{x,y}(d)$) is left for future work.

4. **Partial Outward-Rounded (Semi-Rigorous) MDS Model 2 Upper-Bound Estimator (`scripts/certify_mds_outward.c`)**:
   - The inner-code polynomial convolution stage uses IEEE-754 `FE_UPWARD` / `FE_DOWNWARD` directed rounding with nonnegative DP; the Eq. (8) weight PMF stage (`pr_t`, `pr_t12`, `pr_ep`, `pr_tr`) currently uses `FE_TONEAREST` and a 2048-point Fourier grid (not yet a full-chain MPFR/Arb interval certificate).

   | Parameter Set | $(n, n_1, t{+}1, B)$ | Partial `FE_UPWARD` $\log_2(\mathrm{DFR})$ | Numerically Identified MDS Upper-Bound Maximizer $\widehat{W}^\star$ (90% Mass) |
   | :--- | :--- | :--- | :--- |
   | **HQC-1** | `(17669, 46, 16, 384)` | `-128.3601` | `6454` (`+6.61σ`, `[6374, 6534]`) |
   | **HQC-3** | `(35851, 56, 17, 640)` | `-196.6955` | `13636` (`+7.49σ`, `[13515, 13758]`) |
   | **HQC-5** | `(57637, 90, 30, 640)` | `-257.5680` | `22589` (`+9.45σ`, `[22434, 22744]`) |

5. **Incremental Explanatory Power Beyond MTV (ePrint 2025/2218), Zero-Inclusive Joint Failure Moments $Q_1/Q_2/Q_3$, & Out-of-Sample Validation (`scripts/verify_walsh_q.c`, `scripts/exp_priority1_saddle_mtv.c`, `scripts/exp_priority1_saddle_is.c`)**:
   - **Exact 1-WHT uniform-message failure probability (`verify_walsh_q.c`)**: Differentially verified $q_i(e_i) = 1 - 2^{-|H|}$ against brute-force 256-message enumeration across `21,000` blocks (`15,000` random, `5,000` tie-heavy, `1,000` `wt = 192`) with **0 mismatches**.
   - **Near-zero sample correlation with Mesnard–Tillich–Vasseur (ePrint 2025/2218, PQCrypto 2026) (`exp_priority1_saddle_mtv.c`)**: Across 200 uniform random HQC-1 keys (36.8M dRM blocks, uniform random messages), our hypergeometric $V_{\mathrm{MTV}}(x, y) = \mathrm{Var}(W_{\mathrm{global}} \mid x, y)$ reproduces MTV's reported cross-key std (`10.5845` vs MTV `10.59`) and exhibits near-zero sample correlation with $V_{\mathrm{intra}}$ (`r = +0.0041`, $R^2 = 0.0000$). Predicting uniform-message per-key inner-block DFR: `V_MTV` alone yields $R^2 = 0.0001$, whereas `V_intra` / `S_intra` alone yield $R^2 = 0.7740$ / $0.7738$ (incremental $\Delta R^2 = +0.7740$).
   - **Zero-inclusive log-link quasi-likelihood for $Q_1, Q_2, Q_3$ at $W = 6454$ (`exp_priority1_saddle_is.c`)**: Using unbiased bounded-integer swap MCMC ($\lambda = 0.123$, `acc_rate = 0.544`, 11 strictly distinct stratified keys, 5 independently seeded replicates/key, 0% dropped slices) with Rao-Blackwellized $q_i(e_i)$ over per-$W$ slices in `[6394, 6514]`:
     - **Multiplicative moment scaling** $Q_k(W, z) \approx A_k(W) e^{k c_1(W) z}$ at $W = 6454$ (reporting cross-key LOO Jackknife SE across the 11 distinct keys alongside within-key MCMC replicate SE):
       - $Q_1$: pooled $c_1 = 0.07325$, cross-key LOO Jackknife SE `0.00212` (`95% t_10-CI = [0.06854, 0.07797]`), within-key MCMC SE `0.00185` (rep mean `0.07333`).
       - $Q_2$: pooled $c_2 = 0.14677$, cross-key SE `0.00800`, MCMC SE `0.00871` (vs $2 c_1 = 0.14651$); paired contrast $c_2 - 2 c_1 = +0.00026 \pm 0.00606$ (`95% t_10-CI = [-0.01324, +0.01377]`).
       - $Q_3$: pooled $c_3 = 0.20481$, cross-key SE `0.02289`, MCMC SE `0.03866` (vs $3 c_1 = 0.21976$); paired contrast $c_3 - 3 c_1 = -0.01495 \pm 0.02088$ (`95% t_10-CI = [-0.06147, +0.03157]`).
     - **Window-aggregated factorial-moment ratios (`W ∈ [6444, 6464]`)**: Predominantly sub-binomial second factorial moments (8/11 keys `< 1`, 3/11 `> 1`) both against homogeneous $\binom{46}{2}\bar{p}^2$ (`0.7730` to `1.0426`) and exact per-block inhomogeneous $\sum_{i<j}\hat{p}_i\hat{p}_j$ (`0.7747` to `1.0442`).
     - **Same-baseline inner comparison at $W = 6454$**: MDS union-bound $p_{\mathrm{UB}}(6454) = 1.046778 \times 10^{-2}$ (`log2 = -6.5779`) vs zero-inclusive $\hat{p}(z=0, 6454) = 8.885404 \times 10^{-3}$ (`log2 = -6.8143 ± 0.0131` cross-key Jackknife SE, single-block slack `0.2364 bits`).
     - **50,000-key empirical MGF (16th-power model, 2,000-resample bootstrap CI using cross-key Jackknife SE)**: $\widehat{J} = +1.1255\text{ bits}$ (`95% CI = [+0.9850, +1.2806]`, `ESS = 4643.4 / 50000`).
     - **Out-of-sample key validation (15 completely independent uniform random HQC-1 keys, separate PRNG seed, pure random draw `z ∈ [-2.30, +1.28]`)**: Window-aligned zero-refit predictive $R^2 = 0.6196$, OOS $c_1 = 0.09366 \pm 0.01660$ (LOO Jackknife SE; difference vs in-sample `z = +1.22`, statistically insignificant), OOS $c_2 = 0.18932 \pm 0.02600$ (vs $2 c_{1,\mathrm{oos}} = 0.18732$), OOS $c_3 = 0.20329 \pm 0.07066$.
     - *Scope note*: These results quantify local key-conditioned low-order joint failure moments under uniform messages; full worst-case message $\delta_{\mathrm{PKE}} = \mathbb{E}_K[\max_m D(K, m)]$ and $Q_{16}$ rare-event sampling remain open future work.

## Related Work & Prior Art

- **Mesnard, Tillich, Vasseur (ePrint 2025/2218, updated 2026-04-17, PQCrypto 2026)**: *The Syndrome Weight Distribution in Quasi-Cyclic Codes, Applications to BIKE and HQC* (`https://eprint.iacr.org/2025/2218`). Analyzes key-conditioned global syndrome-weight variance $V_{\mathrm{MTV}}$; our work proves algebraically why the first-order autocorrelation sum in $V_{\mathrm{MTV}}$ is key-invariant and identifies the near-orthogonal local dRM-block invariant $S_{\mathrm{intra}}$ / $V_{\mathrm{intra}}$.
- **Daniel Kirtchakov (`05oz/certify` Part Q, v0.21.1, 2026-12-03, DOI `10.5281/zenodo.24770244`, `https://github.com/05oz/certify`)**: Independent analysis of fixed-message `a/127` two-way tie bias in HQC's dRM decoder and Model 2 `Pr[F]` lower bounds (`2^-126.3862` for HQC-1, `2^-255.5487` for HQC-5). Our `Witness.lean` provides a pure-kernel Lean 4 end-to-end deterministic three-way witness, and our 1-WHT analysis extends to exact uniform-message $q_i(e_i) = 1 - 2^{-|H|}$ and key-conditioned $Q_1/Q_2/Q_3$ moments.
- **Maino (`pq-verify`, 2026-10)**: Independently noted that first-peak tie-breaking breaks codeword translation symmetry in HQC's dRM decoder.

## Verification & Audit

Run the full Lean 4 build, static forbidden-token check, and strict axiom allowlist + completeness check across all 46 unique public declarations:

```bash
./scripts/audit.sh
```

Expected result:
- `PASS: Zero sorry / native_decide / axiom / admit in Lean code.`
- `Build completed successfully (3045 jobs).`
- `PASS: Strict axiom allowlist & completeness verified across all 46 unique declarations.` (`[propext, Classical.choice, Quot.sound]` only)
- `=== ALL AUDITS PASSED ===`

## Module Layout

- `HqcDfr/Core.lean` (12 public declarations): Selected Spec Section 6.1 combinatorial identities and binomial-tail monotonicity.
- `HqcDfr/Witness.lean` (17 public declarations): Algebraic RS locator theorem, exact HQC-1 cyclic convolution, GF(256)/RS/dRM implementation, and zero-stitching ideal fixed-weight three-way counterexample.
- `HqcDfr/MdsBound.lean` (5 public declarations): Auxiliary MDS inner-code combinatorial and polynomial Chernoff lemmas.
- `HqcDfr/KeySpectrum.lean` (12 public declarations): Triangular-kernel variance decomposition, global autocorrelation sum invariance, biconditional zero-collision characterization, odd-repetition Walsh non-vanishing, tie-breaking bit characterization (`lt_xor_iff_bit_zero`), and finite-sample Jensen inequalities.
- `HqcDfr/CheckAxioms.lean`: `#print axioms` audit target for all 46 public declarations.
- `scripts/audit.sh`: Automated static + build + strict Python axiom allowlist & full-set completeness verifier.
- `scripts/certify_mds_outward.c`: Partial outward-rounded (semi-rigorous) MDS Model 2 upper-bound estimator.
- `scripts/verify_walsh_q.c`: 21,000-block differential verifier for the exact 1-WHT uniform-message failure probability $q_i(e_i) = 1 - 2^{-|H|}$.
- `scripts/exp_priority1_saddle_mtv.c`, `scripts/exp_priority1_saddle_is.c`: Model 2 MDS maximizer $\widehat{W}^\star$, MTV (2025/2218) correlation analysis, zero-inclusive $Q_1/Q_2/Q_3$ quasi-likelihood at $W = 6454$, bootstrap empirical MGF, and 15-key out-of-sample validation.
- `scripts/exp_track2_spectrum.c`, `scripts/exp_track2_jensen.c`, `scripts/exp_track2_condW_tail.c`: Bulk intra-block spectrum, Model 1 Jensen dispersion, and fixed-$W$ tail experiments.
- `scripts/audit_model2.c`, `scripts/sim_hqc1_full_audit.c`, `scripts/sim_perkey_hqc.c`: Independent Model 2 audit and unmodified HQC-1 Monte Carlo harnesses.

## How to cite

Chi Hsien Hsieh. *HQC Decryption Failure Rate: Lean 4 Formalization & Model 2 Numerical Audit*. GitHub repository: https://github.com/Sun16z/hqc-dfr-lean

## License

See `LICENSE` in this repository.
