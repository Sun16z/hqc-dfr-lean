# hqc-dfr-lean

Lean `4.37.0-rc1` pure-kernel formalization, partial outward-rounded Model 2 numerical auditing, and empirical red-team analysis of the **NIST HQC (2026-10-12 / v5.1)** Decryption Failure Rate (DFR) analysis.

## Scope & Verified Results

1. **Zero-Stitching End-to-End HQC-1 Three-Way Counterexample (`HqcDfr/Witness.lean`, 17 public declarations)**:
   Machine-checked inside the Lean 4 pure kernel (zero `sorry`, zero `native_decide`, zero custom axioms) directly from literal cyclic convolution in $\mathbb{F}_2[X]/(X^{17669}-1)$ through 46-block slicing, exact `dRM(1,7)[384, 8, 192]` decoding (LSB-first ring / MSB-first byte order, first-peak tie-breaking, Spec pp. 19, 35), and exact `GF(256)` (irreducible `0x11B`, primitive element `0x03`) / `RS[46, 16, 31]` decoding (Spec pp. 23-31). For valid HQC-1 weights `(67, 67, 76, 76, 76)` and total error weight `1668`:
   - `hqc1_e2e_m0_succeeds`: Under `(wx, wy, wr1, wr2, we1)`, message `m0 = 00..00` yields 15 inner dRM errors and RS recovers `m0` intact.
   - `hqc1_e2e_m1_fails`: Under the exact same error vectors, changing only the last byte to `0x40` (`m1 = 00..40`) loses a 96-vs-96 two-way tie at block 45, producing 16 systematic inner errors, 0 systematic locator roots, and RS failure (`≠ m1`).
   - `hqc1_e2e_shifted_m1_succeeds`: Cyclically shifting `(wr1, wr2, we1)` by `-11520 mod 17669` moves all 16 inner errors to parity positions `[0..15]`, and `rsDecode` still recovers `m1` intact.
   - `systematic_errors_exceed_degree_uncorrectable`: Unconditional algebraic theorem over any field `F` proving that any error-locator polynomial $\sigma$ with $\sigma(0) = 1$ and $\deg(\sigma) \le t$ misses at least one root among any $S \subseteq F$ with $|S| > t$.
   - *Scope note*: These theorems establish deterministic legal-input witnesses (refuting pointwise message-independence, the Spec p. 64 weight equivalence claim, and `F -> D`); they do not by themselves prove probabilistic DFR exceedance.

2. **Spec Section 6.1 Combinatorial Core & MDS Uniform-Message Bounds (`HqcDfr/Core.lean`, `HqcDfr/MdsBound.lean`, 17 public declarations)**:
   - Formalizes Propositions 6.1.1-6.1.4, Theorem 6.1 binomial tail monotonicity, and a hardened `overlapCount` with explicit out-of-bounds zero guard (`overlapCount_eq_zero_of_gt_w`).
   - Formalizes the MDS uniform-message inner-code combinatorial bound (`indicator_ge_le_choose`, `mdsInnerA_le_choose`, `mdsInnerA_zero_of_lt_half`) and nonnegative polynomial Chernoff inequality (`coeff_mul_pow_le_eval`, `coeff_le_eval_div_pow`).

3. **Auxiliary Algebraic & Finite-Sample Lemmas for Key-Level Variance (`HqcDfr/KeySpectrum.lean`, 7 public declarations)**:
   - Formalizes the triangular-kernel block variance decomposition (`block_variance_triangular_sum`), symmetric-difference parity weight (`symmDiff_card_add_two_inter`), pair-bias monotonicity in cyclic autocorrelation (`pairBias_mono_autocorr`), zero-collision characterization (`sIntra_eq_zero_of_no_intra_collision`), and abstract finite-sample Jensen inequalities (`bernoulli_rat_ineq`, `jensen_pow_avg_le`, `jensen_sq_exact_gap`).
   - *Scope note*: These are auxiliary algebraic and finite-space probability lemmas; connecting them formally to the full HQC fixed-weight convolution probability space (via hypergeometric parity covariance) is left for future work.

4. **Partial Outward-Rounded (Semi-Rigorous) MDS Model 2 Upper-Bound Estimator (`scripts/certify_mds_outward.c`)**:
   - The inner-code polynomial convolution stage uses IEEE-754 `FE_UPWARD` / `FE_DOWNWARD` directed rounding with nonnegative DP; the Eq. (8) weight PMF stage (`pr_t`, `pr_t12`, `pr_ep`, `pr_tr`) currently uses `FE_TONEAREST` and a 2048-point Fourier grid (not yet a full-chain rigorous interval certificate).

   | Parameter Set | $(n, n_1, r, B)$ | Partial `FE_UPWARD` $\log_2(\mathrm{DFR})$ | Estimated Upper Bound |
   | :--- | :--- | :--- | :--- |
   | **HQC-1** | `(17669, 46, 16, 384)` | `-128.3601` | `2.2896e-39` |
   | **HQC-3** | `(35851, 56, 17, 640)` | `-196.6955` | `6.1481e-60` |
   | **HQC-5** | `(57637, 90, 30, 640)` | `-257.5680` | `2.9128e-78` |

5. **Empirical Intra-Block Spectrum & Per-Key Dispersion Experiments (`scripts/exp_track2_*.c`, `scripts/sim_hqc1_full_audit.c`)**:
   - Define the local intra-block key invariant $S_{\mathrm{intra}}(x, y) = \sum_{d=1}^{B-1} (B - d)(c_x(d) + c_y(d))$.
   - Across 200 uniform random HQC-1 keys (36.8M dRM blocks, `exp_track2_spectrum.c`), $S_{\mathrm{intra}}$ correlates with per-key block-weight variance $\mathrm{Var}(W_b \mid x, y)$ at $r = 0.9920$ ($R^2 = 0.9841$) and with observed per-key inner-block DFR at $r = 0.7973$ ($R^2 = 0.6357$ against a `69.8%` Poisson noise ceiling).
   - Across 100,000 uniform random HQC-1 keys (`exp_track2_condW_tail.c`), $S_{\mathrm{intra}}$ exhibits a right-skewed tail (`skew = +0.392`, `excess_kurt = +0.308`; 7 keys above `+5σ` vs `0.03` Gaussian expectation). Under uniform random messages, $\ln p(z)$ fits linearly across `z ∈ [-2.54, +5.44]` (`c1 = 0.1176`, `R^2 = 0.9849`), retaining `104.6%` of slope in the bulk fixed-weight slice `W ∈ [6000, 6180]` (`c1 = 0.1230`, `R^2 = 0.9763`), while the sparse high-weight slice `W ∈ [6250, 6450]` (1-6 fails per key) shows `36.9%` retention and requires rare-event sampling at the Model 2 saddlepoint $W^\star$.
   - Under an independent-block (Model 1) binomial tail calculation (`exp_track2_jensen.c`), key-level dispersion yields `+3.25` to `+3.39 bits` (Gaussian/cumulant) on HQC-1, `+2.16` to `+2.92 bits` on HQC-3, and `+3.21` to `+3.88 bits` on HQC-5.
   - *Scope & open-question note*: These Model 1 dispersion deltas **do not** prove that real key-averaged HQC-1 or HQC-5 DFR exceeds `2^-128` or `2^-256` (since Spec Prop 6.1.4 carries union-bound slack of similar magnitude, e.g., ~`3.5 bits` on HQC-1, and Model 2 fixed-weight conditioning at the true saddlepoint $W^\star$ plus orthogonal comparison against Mesnard-Tillich-Vasseur ePrint 2025/2218 global syndrome variance remain to be completed).
   - *Research discussion (KeyGen filtering)*: Filtering high-$S_{\mathrm{intra}}$ keys during `KeyGen` is a potential mitigation candidate, but requires proving tail DFR concentration, constant-time side-channel resistance, and IND-CCA reduction compatibility before practical consideration.

## Verification & Audit

Run the full Lean 4 build, static forbidden-token check, and strict axiom allowlist check across all 41 public declarations:

```bash
./scripts/audit.sh
```

Expected result:
- `PASS: Zero sorry / native_decide / axiom / admit in Lean code.`
- `Build completed successfully (3045 jobs).`
- `PASS: Strict axiom allowlist verified across 41 declarations.` (`[propext, Classical.choice, Quot.sound]` only)
- `=== ALL AUDITS PASSED ===`

## Module Layout

- `HqcDfr/Core.lean` (12 public declarations): Spec Section 6.1 combinatorial probabilities and monotonicity.
- `HqcDfr/Witness.lean` (17 public declarations): Algebraic RS locator theorem, exact HQC-1 cyclic convolution, GF(256)/RS/dRM implementation, and zero-stitching end-to-end three-way counterexample.
- `HqcDfr/MdsBound.lean` (5 public declarations): MDS uniform-message inner-code combinatorial bound and polynomial Chernoff inequality.
- `HqcDfr/KeySpectrum.lean` (7 public declarations): Auxiliary triangular-kernel variance decomposition, symmetric-difference parity weight, pair-bias monotonicity, $S_{\mathrm{intra}}$ zero-collision lemma, and finite-sample Jensen inequalities.
- `HqcDfr/CheckAxioms.lean`: `#print axioms` audit target for all 41 public declarations.
- `scripts/audit.sh`: Automated static + build + strict Python axiom allowlist verifier.
- `scripts/certify_mds_outward.c`: Partial outward-rounded (semi-rigorous) MDS Model 2 upper-bound estimator.
- `scripts/exp_track2_spectrum.c`, `scripts/exp_track2_jensen.c`, `scripts/exp_track2_condW_tail.c`: Empirical intra-block spectrum, Model 1 Jensen dispersion, and fixed-$W$ tail experiments.
- `scripts/audit_model2.c`, `scripts/sim_hqc1_full_audit.c`, `scripts/sim_perkey_hqc.c`: Independent Model 2 audit and unmodified HQC-1 Monte Carlo harnesses.
