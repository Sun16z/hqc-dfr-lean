# Paper claim → Lean status map

Red-team audit of `paper/main.tex` against the 56 kernel-checked declarations
(`[propext, Classical.choice, Quot.sound]` only; verified by `HqcDfr/CheckAxioms.lean`).

Purpose: show exactly which paper claims are *backed by a Lean proof*, which are
backed only *in part* (the Lean lemma is a component, not the stated result), and
which are *not formalized at all* and rest on C code / pen-and-paper argument.

Legend for **Lean status**:
- **Full** — the Lean theorem, read literally, is the paper's claim (modulo notation).
- **Partial** — Lean proves an algebraic ingredient; the paper's claim adds
  modeling/numeric steps that are *not* in Lean.
- **None** — no Lean content; the claim rests on C scripts or prose.

---

## 1. DFR-critical claims (what actually feeds the security conclusion)

These are the claims a reader cares about for "is HQC's DFR target met". **None of the
four load-bearing results is fully formalized** — the paper's conclusion §9 concedes this.

| Paper claim | Where | Backing Lean decls | Status | Gap |
|---|---|---|---|---|
| Thm 4.3: exact 1-WHT inner failure `q_i = 1−2^{−|H|}` (tie branch) | §4 | `odd_rep_walsh_nonzero`, `odd_rep_walsh_nonzero_of_h0_zero`, `lt_xor_iff_bit_zero` | **Partial** | The two *ingredients* (Walsh non-vanishing; bit-0 tie rule) are proved. The theorem itself — the case split, the permutation identity `h^{(m)}[ℓ]=(−1)^{s}h[ℓ⊕m_0]`, and the `2^{−|H|}` count — is pen-and-paper. §9 lists full formalization as future work. |
| Lemma 5.1: inner coefficients 127 / 254 | §5 | `mdsInnerA`, `mdsInnerA_le_choose`, `mdsInnerA_zero_of_lt_half` | **Partial** | Lean *defines* `mdsInnerA := min(C(2d,j), raw)` and proves `≤ C(2d,j)` and `=0` below half. It does **not** prove `A_j (true failure mass) ≤ raw`; that inequality (the `1−2^{−k}≤k/2` tie-counting step) is only in the paper proof. |
| MDS union bound `P[X≥r|u] ≤ C(n1,r)·E[∏q]` | §5 Eq.(6) | `indicator_ge_le_choose` | **Partial** | Lean proves only `1[r≤X] ≤ C(X,r)`. The expectation/independence/MDS-uniformity step on top is prose. |
| Chernoff polynomial coeff bound | §5 | `coeff_mul_pow_le_eval`, `coeff_le_eval_div_pow` | **Partial** | Proves `p.coeff u · t^u ≤ p.eval t` for nonneg-coeff `p`. The bivariate GF Chernoff (Lemma 5.3) and truncated-ring tail tracking (Lemma 5.2) are **not** in Lean — they live in `certify_mds_full_interval.c`. |
| Lemma 5.2 truncated-ring ℓ₁ tail; Lemma 5.3 bivariate Chernoff | §5 | — | **None** | C-only. The actual numeric certificate (−128.36 etc.) has no Lean content. |
| Certified `log2(DFR) ≤ −128.36 / −196.70 / −257.57` | Table 6 | — | **None** | Entirely `certify_mds_full_interval.c` + MPFR. Lean does not see a single floating-point bound. |

**Takeaway for reviewers:** the phrase "pure-kernel Lean 4 … Model 2 bounds" in the
title/abstract overstates. Every number in the DFR tables is C+MPFR; Lean supplies
supporting algebra only. Recommend an explicit sentence to that effect.

---

## 2. Witness / counterexample claims (§3)

Fully formalized, but on a hand-built deterministic input — kernel-checked *test
vectors*, not probabilistic statements.

| Paper claim | Backing Lean decls | Status |
|---|---|---|
| Thm 3.1 RS systematic uncorrectability (any field) | `systematic_errors_exceed_degree_uncorrectable` | **Full** (textbook: ≤t roots) |
| Thm 3.2 part 1: m_0 → 15 block errs, RS recovers | `hqc1_witness_m0_succeeds`, `hqc1_e2e_m0_succeeds` | **Full** (on the fixed witness) |
| Thm 3.2 part 2: m_1 → loses 96-vs-96 tie, RS fails | `hqc1_witness_m1_fails`, `hqc1_e2e_m1_fails` | **Full** (on the fixed witness) |
| Thm 3.2 part 3: shift → 16 errs on parity, RS recovers | `hqc1_witness_shifted_m1_succeeds`, `hqc1_e2e_shifted_m1_succeeds` | **Full** (on the fixed witness) |
| Convolution/shift plumbing | `convBit_append_right`, `listBit_shift`, `convBit_shift_cancel`, `witness_conv_cancel`, `hqcErrBit_shift_all`, `witness_err1_blocks_eq`, `witness_errShift_blocks_eq` | **Full** |
| Witness is a legal fixed-weight tuple | `witness_weights_valid`, `witness_block_masks_weights`, `rsG_has_30_roots` | **Full** |

**Caveat the paper should state louder:** these refute C1/C2/C3, which are the paper's
*own* framing. C2 is explicitly distinguished from Spec Lemma 6.2, and §9 admits the
witness says nothing about reachability from real XOF seeds. A reviewer may read
C1/C3 as claims no one asserted (the spec only uses D⇒F). The Lean work is sound; the
*significance* framing is the exposure.

---

## 3. Spectrum / key-clustering claims (§6)

Algebraically well-formalized. The empirical `R²` story is C-only and is the weak part.

| Paper claim | Backing Lean decls | Status |
|---|---|---|
| Global autocorr sum `Σ A_x(d)=|x|(|x|−1)` | `cyclic_autocorr_sum_fixed_weight` | **Full** |
| Triangular-kernel variance decomposition | `block_variance_triangular_sum`, `symmDiff_card_add_two_inter` | **Full** |
| S_intra = 0 ⟺ no intra-block collision | `sIntra_eq_zero_iff_no_intra_collision`, `sIntra_eq_zero_of_no_intra_collision` | **Full** |
| Exact V_intra–S_intra bridge Eq.(5) | `vIntra_exact_affine_bridge` | **Full** (identity on the *defined* `vIntraExact`) |
| Full quadratic remainder envelope | `pairProdRem_abs_le_quad`, `vIntra_remainder_abs_le`, `vIntra_remainder_abs_le_quad` | **Full** |
| Strict variance ordering from S_intra gap | `vIntra_strict_ranking_of_sIntra_gap` | **Full** |
| Affine-covariance monotonicity (idealized) | `blockVar_linear_sIntra_decomp`, `blockVar_mono_sIntra`, `pairBias_mono_autocorr` | **Full** (of the idealized affine model) |
| Cantelli finite-sample tail + var monotonicity | `cantelli_finite_tail_le`, `cantelli_bound_mono_var` | **Full** |
| Negative cross-block covariance conservation | `fixed_total_weight_crossBlock_cov_neg` | **Full** |
| Jensen 16th-power inflation | `jensen_pow_avg_le`, `jensen_sq_exact_gap`, `bernoulli_rat_ineq` | **Full** (the inequality; the "16th power ≈ DFR" link is a *proxy*, not proved) |
| "S_intra explains 77.4% of per-key DFR" (R²=0.774) | — | **None** (C regression) |
| V_MTV R²=0.0001 comparison | — | **None** (C regression) |

**Key gap:** `vIntra_exact_affine_bridge` is an exact identity about the Lean function
`vIntraExact`, *defined* as `γ0·B + …`. Whether `vIntraExact` equals HQC's true
hypergeometric block variance is asserted via the C scripts, not in Lean. So "exact
bridge, verified in Lean" is true of the algebra, not of the HQC-instantiation.

---

## 4. Core / Spec-6.1 proposition claims (§ appendix, legacy)

Reproductions of Spec §6.1 propositions. Full, but peripheral to the paper's new claims.

| Paper claim | Backing Lean decls | Status |
|---|---|---|
| Prop 6.1.1 count sum | `overlapCount_eq_zero_of_gt_w`, `prop_6_1_1_count_sum` | **Full** |
| Prop 6.1.2 normalization | `pTilde_nonneg`, `pTilde_le_one`, `prop_6_1_2_sum_one`, `pStar_nonneg`, `pStar_le_one` | **Full** |
| Prop 6.1.3 nonneg | `prop_6_1_3_nonneg` | **Full** |
| Prop 6.1.4 Vandermonde absorption | `vandermonde_split`, `s_minus_le_s_plus`, `prop_6_1_4_vandermonde_absorption` | **Full** |
| Thm 6.1 binomial tail monotone in p | `theorem_6_1_binomial_tail_mono` | **Full** |

---

## 5. Headcount reality check

"56 audited theorems" counts every public declaration, including one-liners
(`pTilde_nonneg`, `pStar_le_one`, `indicator_ge_le_choose`, …). A fairer framing:

- **Load-bearing for DFR conclusion:** 0 fully formalized (4 partial ingredients).
- **Witness (deterministic test vectors):** 17 full.
- **Spectrum algebra:** ~20 full, but about the *defined* functionals, not the HQC
  instantiation (which is C-checked).
- **Spec-6.1 reproductions + helpers:** the remainder, mostly short.

Recommend the paper (a) keep the count but add this breakdown, and (b) soften
"pure-kernel Lean 4 Model 2 bounds" since the bounds themselves are C+MPFR.

---

*Generated 2026-12-08 on branch `exp/worst-message-model2`. Source of truth:
`HqcDfr/{Core,Witness,MdsBound,KeySpectrum}.lean`, `HqcDfr/CheckAxioms.lean`.*
