import Mathlib.Data.Rat.Defs
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Interval
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# HQC MDS Uniform-Message Bound & Nonnegative Polynomial Chernoff Engine

Pure-kernel Lean 4 formalization of the combinatorial and probabilistic inequalities
underlying the MDS uniform-message Model 2 upper bound (bypassing multiple-tie independence
and the separate `P(T > k_1)` tail):
1. **Discrete Binomial-Moment Inequality (`indicator_ge_le_choose`)**:
   For any `X, r : ℕ`, `(if r ≤ X then 1 else 0) ≤ Nat.choose X r`. Taking expectation yields
   `P(D) ≤ P(X ≥ r) ≤ E[C(X, r)] = ∑_{|I|=r} E_z[∏_{i ∈ I} q(z_i)]` unconditionally.
2. **Exact Integer Inner-Code Bound (`mdsInnerA`)**:
   Defines `A_j` for `dRM[2d, 8, d]` with `h = d/2` and proves `0 ≤ A_j ≤ C(2d, j)` cleanly
   for all `j : ℕ`, avoiding codeword-pair intersection independence assumptions.
3. **Nonnegative Polynomial Chernoff Upper Bound (`coeff_mul_pow_le_eval`)**:
   For any polynomial `p : Polynomial ℚ` with nonnegative coefficients and any `t > 0`,
   `p.coeff u * t ^ u ≤ p.eval t` for all `u : ℕ`. This provides the exact algebraic basis
   for outward-rounded single-direction upper bounds on `[X^u] A(X)^r (1 + X)^{N - rB}`.
-/

namespace HqcDfr

open scoped BigOperators
open Polynomial

-- ===========================================================================
-- 1. Discrete Binomial-Moment Inequality: 1_{X ≥ r} ≤ C(X, r)
-- ===========================================================================

/-- For any `X, r : ℕ`, the indicator of `X ≥ r` is bounded above by `Nat.choose X r`.
Taking expectation gives `P(X ≥ r) ≤ E[C(X, r)]` with zero independence assumptions. -/
theorem indicator_ge_le_choose (X r : ℕ) :
    (if r ≤ X then 1 else 0) ≤ Nat.choose X r := by
  by_cases h : r ≤ X
  · simp only [h, ↓reduceIte]
    exact Nat.choose_pos h
  · simp [h]

-- ===========================================================================
-- 2. Exact Integer Inner-Code MDS Bound A_j (Bypassing Multiple-Tie Independence)
-- ===========================================================================

/-- Raw inner-code failure numerator `127 * C(d, h) * C(d, j - h) + 254 * ∑_{i=h+1}^d C(d, i) * C(d, j - i)`
for `j < d`, where `h = d / 2` and `B = 2 * d` (exact integer, zero floating point). -/
def mdsInnerRaw (d j : ℕ) : ℕ :=
  let h := d / 2
  let tieTerm := if h ≤ j then 127 * Nat.choose d h * Nat.choose d (j - h) else 0
  let strictTerm := 254 * ∑ i ∈ Finset.Icc (h + 1) d,
    if i ≤ j then Nat.choose d i * Nat.choose d (j - i) else 0
  tieTerm + strictTerm

/-- Clamped exact integer inner-code failure count `A_j ≤ C(2d, j)`:
equals `min(C(2d, j), mdsInnerRaw d j)` for `j < d` and `C(2d, j)` for `j ≥ d`. -/
def mdsInnerA (d j : ℕ) : ℕ :=
  if j < d then min (Nat.choose (2 * d) j) (mdsInnerRaw d j)
  else Nat.choose (2 * d) j

theorem mdsInnerA_le_choose (d j : ℕ) : mdsInnerA d j ≤ Nat.choose (2 * d) j := by
  unfold mdsInnerA
  by_cases h : j < d
  · simp only [h, ↓reduceIte]
    exact min_le_left _ _
  · simp [h]

theorem mdsInnerA_zero_of_lt_half (d j : ℕ) (hd : 2 ∣ d) (hj : j < d / 2) :
    mdsInnerA d j = 0 := by
  have hjd : j < d := by omega
  unfold mdsInnerA
  simp only [hjd, ↓reduceIte]
  have hraw : mdsInnerRaw d j = 0 := by
    unfold mdsInnerRaw
    have hnot1 : ¬ (d / 2 ≤ j) := by omega
    have hsum : ∑ i ∈ Finset.Icc (d / 2 + 1) d,
        (if i ≤ j then Nat.choose d i * Nat.choose d (j - i) else 0) = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      have hi1 : d / 2 + 1 ≤ i := (Finset.mem_Icc.mp hi).1
      have hnot2 : ¬ (i ≤ j) := by omega
      simp [hnot2]
    simp [hnot1, hsum]
  rw [hraw]
  exact Nat.min_eq_right (Nat.zero_le _)

-- ===========================================================================
-- 3. Nonnegative Polynomial Chernoff Upper Bound: [X^u] p(X) * t^u ≤ p(t)
-- ===========================================================================

/-- For any polynomial `p : Polynomial ℚ` with nonnegative coefficients and any `t ≥ 0`,
every single term `p.coeff u * t ^ u` is bounded above by `p.eval t`. -/
theorem coeff_mul_pow_le_eval (p : Polynomial ℚ) (hnn : ∀ k : ℕ, 0 ≤ p.coeff k)
    {t : ℚ} (ht : 0 ≤ t) (u : ℕ) :
    p.coeff u * t ^ u ≤ p.eval t := by
  rw [Polynomial.eval_eq_sum]
  by_cases hu : u ∈ p.support
  · exact Finset.single_le_sum (f := fun k => p.coeff k * t ^ k)
      (fun k _ => mul_nonneg (hnn k) (pow_nonneg ht k)) hu
  · have hzero : p.coeff u = 0 := Polynomial.notMem_support_iff.mp hu
    rw [hzero, zero_mul]
    exact Finset.sum_nonneg fun k _ => mul_nonneg (hnn k) (pow_nonneg ht k)

/-- Divided form of the Chernoff polynomial bound for `t > 0`:
`p.coeff u ≤ p.eval t / t ^ u`. -/
theorem coeff_le_eval_div_pow (p : Polynomial ℚ) (hnn : ∀ k : ℕ, 0 ≤ p.coeff k)
    {t : ℚ} (ht : 0 < t) (u : ℕ) :
    p.coeff u ≤ p.eval t / t ^ u := by
  have hpow : 0 < t ^ u := pow_pos ht u
  rw [le_div_iff₀ hpow]
  exact coeff_mul_pow_le_eval p hnn (le_of_lt ht) u

end HqcDfr
