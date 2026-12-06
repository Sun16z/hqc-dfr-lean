# hqc-dfr-lean

Pure-kernel Lean `4.37.0-rc1` formalization, IEEE-754 outward-rounded numerical certification, and full-parameter empirical red-team audit of the **NIST HQC (2026-10-12 / v5.1)** Decryption Failure Rate (DFR) analysis.

## Key Results

1. **Zero-Stitching End-to-End HQC-1 Three-Way Counterexample (`HqcDfr/Witness.lean`)**:
   Machine-checked directly inside the Lean 4 pure kernel (zero `sorry`, zero `native_decide`, zero custom axioms) from literal cyclic convolution in $\mathbb{F}_2[X]/(X^{17669}-1)$ through 46-block slicing, exact `dRM(1,7)[384, 8, 192]` decoding (LSB-first ring / MSB-first byte order, Spec pp. 19, 35), and exact `GF(256)` / `RS[46, 16, 31]` decoding (Spec pp. 23-31). For valid HQC-1 weights `(67, 67, 76, 76, 76)` and total error weight `1668`:
   - `hqc1_e2e_m0_succeeds`: Under `(wx, wy, wr1, wr2, we1)`, message `m0 = 00..00` yields 15 inner dRM errors and RS recovers `m0` intact.
   - `hqc1_e2e_m1_fails`: Under the exact same error vectors, changing only the last byte to `0x40` (`m1 = 00..40`) loses a 96-vs-96 two-way tie at block 45, producing 16 systematic inner errors, 0 systematic locator roots, and RS failure (`≠ m1`). Refutes pointwise message-independence and the Spec p. 64 weight equivalence claim.
   - `hqc1_e2e_shifted_m1_succeeds`: Cyclically shifting `(wr1, wr2, we1)` by `-11520 mod 17669` moves all 16 inner errors to parity positions `[0..15]`, and `rsDecode` still recovers `m1` intact. Refutes `F -> D` (having `> t1` inner errors does not imply RS failure).
   - `systematic_errors_exceed_degree_uncorrectable`: Unconditional algebraic theorem over any field `F` proving that any error-locator polynomial $\sigma$ with $\sigma(0) = 1$ and $\deg(\sigma) \le t$ misses at least one root among any $S \subseteq F$ with $|S| > t$.

2. **Spec Section 6.1 Combinatorial Core & MDS Uniform-Message Bound (`HqcDfr/Core.lean`, `HqcDfr/MdsBound.lean`)**:
   - Formalizes Propositions 6.1.1-6.1.4, Theorem 6.1 binomial tail monotonicity, and a hardened `overlapCount` with explicit out-of-bounds zero guard (`overlapCount_eq_zero_of_gt_w`).
   - Formalizes the MDS uniform-message inner-code combinatorial bound (`indicator_ge_le_choose`, `mdsInnerA_le_choose`, `mdsInnerA_zero_of_lt_half`) and nonnegative polynomial Chernoff inequality (`coeff_mul_pow_le_eval`, `coeff_le_eval_div_pow`).

3. **Key-Level Spectral Invariant $S_{\mathrm{intra}}$ & Jensen DFR Inflation (`HqcDfr/KeySpectrum.lean`, `scripts/exp_track2_*.c`)**:
   - Proves the exact triangular-kernel block variance decomposition `block_variance_triangular_sum` ($\sum_{i,j<B} f(|i-j|) = B f(0) + 2\sum_{d=1}^{B-1}(B-d) f(d)$), symmetric-difference parity weight `symmDiff_card_add_two_inter`, pair-bias monotonicity in cyclic autocorrelation `pairBias_mono_autocorr`, zero-collision characterization `sIntra_eq_zero_of_no_intra_collision`, and finite-sample key-level Jensen inflation `jensen_pow_avg_le` + `jensen_sq_exact_gap`.
   - Empirically across unmodified HQC-1/3/5 (`exp_track2_spectrum.c`, `exp_track2_jensen.c`, `exp_track2_condW_tail.c`):
     - $S_{\mathrm{intra}}(x, y) = \sum_{d=1}^{B-1} (B - d)(c_x(d) + c_y(d))$ explains **98.41%** ($r = 0.9920$) of per-key block-weight variance $\mathrm{Var}(W_b \mid x, y)$ and **91%** of noise-adjusted per-key DFR variance.
     - Fixed-total-weight Model 2 conditioning (`W ∈ [6000, 6180]`) retains **104.6%** of the $\ln p(z)$ slope (`c1 = 0.1230`, `R^2 = 0.9763`), while `E[W] = 6093.3` and `SD(W) = 54.8` remain key-invariant up to `+5.44σ`.
     - Across `100,000` uniform random HQC-1 keys, $S_{\mathrm{intra}}$ has a right-skewed U-statistic tail (`skew = +0.392`, `233x` more `>5σ` keys than Gaussian), inflating key-averaged Model 2 DFR by **`+3.25 bits`** (cumulant) on HQC-1 (pushing `-127.9` above `-128`) and **`+3.21` to `+3.88 bits`** on HQC-5 (pushing `-257.0` above `-256`).
     - A 5-microsecond $O(w^2)$ `KeyGen` filter rejecting $S_{\mathrm{intra}}(x, y) > \mu_S + 1.5\sigma_S$ eliminates both structured weak keys and the random-key Jensen tail with zero protocol changes.

4. **IEEE-754 Outward-Rounded (`FE_UPWARD` / `FE_DOWNWARD`) MDS Model 2 Certification (`scripts/certify_mds_outward.c`)**:

   | Parameter Set | $(n, n_1, r, B)$ | Certified `FE_UPWARD` $\log_2(\mathrm{DFR})$ | Certified DFR Upper Bound |
   | :--- | :--- | :--- | :--- |
   | **HQC-1** | `(17669, 46, 16, 384)` | `<= -128.3601` | `2.2896e-39` |
   | **HQC-3** | `(35851, 56, 17, 640)` | `<= -196.6955` | `6.1481e-60` |
   | **HQC-5** | `(57637, 90, 30, 640)` | `<= -257.5680` | `2.9128e-78` |

## Verification & Audit

Run the full Lean 4 build, static forbidden-token check, and strict axiom allowlist check across all 41 public declarations:

```bash
./scripts/audit.sh
```

Expected result:
- `PASS: Zero sorry / native_decide / axiom / admit in Lean code.`
- `Build completed successfully`
- `PASS: Strict axiom allowlist verified across 41 declarations.` (`[propext, Classical.choice, Quot.sound]` only)
- `=== ALL AUDITS PASSED ===`

## Module Layout

- `HqcDfr/Core.lean` (12 public declarations): Spec Section 6.1 combinatorial probabilities and monotonicity.
- `HqcDfr/Witness.lean` (17 public declarations): Algebraic RS locator theorem, exact HQC-1 cyclic convolution, GF(256)/RS/dRM implementation, and zero-stitching end-to-end three-way counterexample.
- `HqcDfr/MdsBound.lean` (5 public declarations): MDS uniform-message inner-code combinatorial bound and polynomial Chernoff inequality.
- `HqcDfr/KeySpectrum.lean` (7 public declarations): Triangular-kernel variance decomposition, symmetric-difference parity weight, pair-bias monotonicity, $S_{\mathrm{intra}}$ zero-collision bound, and key-level Jensen inflation theorems.
- `HqcDfr/CheckAxioms.lean`: `#print axioms` audit target for all 41 public declarations.
- `scripts/audit.sh`: Automated static + build + strict Python axiom allowlist verifier.
- `scripts/certify_mds_outward.c`: Directed-rounding IEEE-754 MDS Model 2 certifier.
- `scripts/exp_track2_spectrum.c`, `scripts/exp_track2_jensen.c`, `scripts/exp_track2_condW_tail.c`: Track 2 spectral regression, cross-parameter Jensen inflation, and fixed-$W$ Model 2 tail experiments.
- `scripts/audit_model2.c`, `scripts/sim_hqc1_full_audit.c`, `scripts/sim_perkey_hqc.c`: Exact Model 2 independent audit and unmodified HQC-1 Monte Carlo red-team harnesses.
