# hqc-dfr-lean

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

3. **Auxiliary Algebraic & Finite-Sample Lemmas for Key-Level Variance (`HqcDfr/KeySpectrum.lean`, 7 public declarations)**:
   - Formalizes the triangular-kernel block variance decomposition (`block_variance_triangular_sum`), symmetric-difference parity weight (`symmDiff_card_add_two_inter`), power-model pair-bias monotonicity (`pairBias_mono_autocorr`), a sufficient zero-collision condition (`sIntra_eq_zero_of_no_intra_collision`), and abstract finite-sample Jensen inequalities (`bernoulli_rat_ineq`, `jensen_pow_avg_le`, `jensen_sq_exact_gap`).
   - *Scope note*: These are auxiliary algebraic and finite-space probability lemmas; formally bridging them to the full HQC fixed-weight convolution probability space (via exact hypergeometric parity covariance $\gamma_{x,y}(d)$) is left for future work.

4. **Partial Outward-Rounded (Semi-Rigorous) MDS Model 2 Upper-Bound Estimator (`scripts/certify_mds_outward.c`)**:
   - The inner-code polynomial convolution stage uses IEEE-754 `FE_UPWARD` / `FE_DOWNWARD` directed rounding with nonnegative DP; the Eq. (8) weight PMF stage (`pr_t`, `pr_t12`, `pr_ep`, `pr_tr`) currently uses `FE_TONEAREST` and a 2048-point Fourier grid (not yet a full-chain MPFR/Arb interval certificate).

   | Parameter Set | $(n, n_1, r, B)$ | Partial `FE_UPWARD` $\log_2(\mathrm{DFR})$ | Numerically Identified MDS Upper-Bound Maximizer $\widehat{W}^\star$ (90% Mass) |
   | :--- | :--- | :--- | :--- |
   | **HQC-1** | `(17669, 46, 16, 384)` | `-128.3601` | `6454` (`+6.61σ`, `[6374, 6534]`) |
   | **HQC-3** | `(35851, 56, 17, 640)` | `-196.6955` | `13636` (`+7.49σ`, `[13515, 13758]`) |
   | **HQC-5** | `(57637, 90, 30, 640)` | `-257.5680` | `22589` (`+9.45σ`, `[22434, 22744]`) |

5. **Incremental Explanatory Power Beyond MTV (ePrint 2025/2218), Exact Walsh Tie-Index Formula, & Per-$W$ Tilted-MCMC at $W = 6454$ (`scripts/verify_walsh_q.c`, `scripts/exp_priority1_saddle_mtv.c`, `scripts/exp_priority1_saddle_is.c`)**:
   - **Exact 1-WHT uniform-message failure probability (`verify_walsh_q.c`)**: Differentially verified $q_i(e_i) = 1 - 2^{-|H|}$ (with exact handling of `h[0] == 0`) against brute-force 256-message enumeration across `21,000` blocks (including `5,242` exact tie cases and `1,000` `wt = 192` edge cases) with **0 mismatches**.
   - **Near-zero correlation with Mesnard–Tillich–Vasseur (ePrint 2025/2218, PQCrypto 2026) (`exp_priority1_saddle_mtv.c`)**: Across 200 uniform random HQC-1 keys (36.8M dRM blocks, uniform random messages), our exact hypergeometric $V_{\mathrm{MTV}}(x, y) = \mathrm{Var}(W_{\mathrm{global}} \mid x, y)$ reproduces MTV's reported cross-key std (`10.5845` vs MTV `10.59`) and exhibits near-zero sample correlation with $V_{\mathrm{intra}}$ (`r = +0.0041`, $R^2 = 0.0000$). Predicting uniform-message per-key inner-block DFR: `V_MTV` alone yields $R^2 = 0.0001$ ($r = +0.0122$), whereas `V_intra` / `S_intra` alone yield $R^2 = 0.7740$ / $0.7738$ ($r = +0.8798$), with joint incremental $\Delta R^2 = +0.7740$.
   - **Per-$W$ tilted-MCMC + Rao-Blackwellized $q_i(e_i)$ + $Q_2$/$Q_3$ joint moments at $W = 6454$ (`exp_priority1_saddle_is.c`)**: Using unbiased bounded-integer swap MCMC targeting an exponentially tilted ideal fixed-weight error distribution ($\lambda = 0.123$, `acc_rate = 0.544`, 11 strictly distinct stratified keys, 0 duplicates, 5 independent chains/key) and 2D local surface regression $\ln p(W, z) = a + b(W - 6454) + c\,z + d(W - 6454)\,z$ over exact per-$W$ slices in `[6394, 6514]`:
     - Exact local slope at $W = 6454$: $c(6454) = 0.0791 \pm 0.0021$ (`95% CI = [0.0734, 0.0848]`), with cross-term $d = -0.000058$.
     - Exact 2-block joint failure moment $Q_2(E) = [z^2]\prod_{i=1}^{46}(1 + q_i(E_i)z)$: slope $c_2(6454) = 0.1576 \pm 0.0076$ (matching $2c = 0.1582$), while $\mathbb{E}[Q_2] / \bigl(\binom{46}{2} p^2\bigr) \in [0.65, 0.99]$ reflects fixed-weight inter-block negative association.
     - Same-baseline inner comparison at $W = 6454$: exact MDS union-bound $p_{\mathrm{UB}}(6454) = 1.046778 \times 10^{-2}$ (`log2 = -6.5779`) vs uniform-message $\hat{p}(z=0, 6454) = 8.634639 \times 10^{-3}$ (`log2 = -6.8556`, single-block slack `0.2777 bits`).
     - Exact 50,000-key empirical MGF (16th-power model, zero hardcoded cumulants): $\widehat{J} = +1.3186\text{ bits}$ (`ESS = 4217.5 / 50000`).
     - *Scope note*: These results quantify local key-conditioned inner-block and 2-block/3-block failure moments under uniform messages; they do not by themselves establish or refute the full worst-case message $\delta_{\mathrm{PKE}} = \mathbb{E}_K[\max_m D(K, m)]$ bound of Spec Definition 6.2.1.

## Verification & Audit

Run the full Lean 4 build, static forbidden-token check, and strict axiom allowlist + completeness check across all 41 unique public declarations:

```bash
./scripts/audit.sh
```

Expected result:
- `PASS: Zero sorry / native_decide / axiom / admit in Lean code.`
- `Build completed successfully (3045 jobs).`
- `PASS: Strict axiom allowlist & completeness verified across all 41 unique declarations.` (`[propext, Classical.choice, Quot.sound]` only)
- `=== ALL AUDITS PASSED ===`

## Module Layout

- `HqcDfr/Core.lean` (12 public declarations): Selected Spec Section 6.1 combinatorial identities and binomial-tail monotonicity.
- `HqcDfr/Witness.lean` (17 public declarations): Algebraic RS locator theorem, exact HQC-1 cyclic convolution, GF(256)/RS/dRM implementation, and zero-stitching ideal fixed-weight three-way counterexample.
- `HqcDfr/MdsBound.lean` (5 public declarations): Auxiliary MDS inner-code combinatorial and polynomial Chernoff lemmas.
- `HqcDfr/KeySpectrum.lean` (7 public declarations): Auxiliary triangular-kernel variance decomposition, symmetric-difference parity weight, power-model pair-bias monotonicity, sufficient zero-collision condition, and finite-sample Jensen inequalities.
- `HqcDfr/CheckAxioms.lean`: `#print axioms` audit target for all 41 public declarations.
- `scripts/audit.sh`: Automated static + build + strict Python axiom allowlist & full-set completeness verifier.
- `scripts/certify_mds_outward.c`: Partial outward-rounded (semi-rigorous) MDS Model 2 upper-bound estimator.
- `scripts/verify_walsh_q.c`: 21,000-block differential verifier for the exact 1-WHT uniform-message failure probability $q_i(e_i) = 1 - 2^{-|H|}$.
- `scripts/exp_priority1_saddle_mtv.c`, `scripts/exp_priority1_saddle_is.c`: Model 2 MDS maximizer $\widehat{W}^\star$, MTV (2025/2218) comparison, and per-$W$ tilted-MCMC + $Q_2$/$Q_3$ joint moment measurement at $W = 6454$.
- `scripts/exp_track2_spectrum.c`, `scripts/exp_track2_jensen.c`, `scripts/exp_track2_condW_tail.c`: Bulk intra-block spectrum, Model 1 Jensen dispersion, and fixed-$W$ tail experiments.
- `scripts/audit_model2.c`, `scripts/sim_hqc1_full_audit.c`, `scripts/sim_perkey_hqc.c`: Independent Model 2 audit and unmodified HQC-1 Monte Carlo harnesses.
