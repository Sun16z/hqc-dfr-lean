import Mathlib.Data.Rat.Defs
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Interval
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# HQC Key-Level Spectral Invariant `S_intra` & Jensen DFR Inflation

Pure-kernel Lean 4 formalization of the algebraic and probabilistic foundations
behind key-dependent DFR overdispersion in HQC:
1. **Triangular-Kernel Block Variance Decomposition (`block_variance_triangular_sum`)**:
   Proves algebraically that for any block length `B` and stationary lag-covariance `f : ℕ → ℚ`,
   `∑_{i < B} ∑_{j < B} f(|i - j|) = B * f(0) + 2 * ∑_{d=1}^{B-1} (B - d) * f(d)`.
   This explains why the exact triangular kernel `(B - d)` governs `Var(W_b | x, y)`.
2. **Symmetric-Difference Parity Weight Identity (`symmDiff_card_add_two_inter`)**:
   For any equal-weight sets `A, B` of size `w`, `|A \ B| + |B \ A| + 2 |A ∩ B| = 2w`,
   so the cyclic parity-difference support size is `2w - 2 c_x(d)`.
3. **Monotonicity of Pair Bias in Cyclic Autocorrelation (`pairBias_mono_autocorr`)**:
   For any damping factor `0 < γ ≤ 1`, `γ^(4w - 2(c_x + c_y))` is monotonically nondecreasing
   in the combined cyclic autocorrelation `c_x(d) + c_y(d)`.
4. **Key-Level Jensen DFR Inflation (`jensen_pow_avg_le`, `jensen_sq_exact_gap`)**:
   For any finite non-empty key space `K` and nonnegative per-key inner error rates `p : ι → ℚ`,
   `(avg_K p)^r ≤ avg_K (p^r)` for every outer threshold `r : ℕ`, with exact variance gap at `r = 2`.
-/

namespace HqcDfr

open scoped BigOperators

-- ===========================================================================
-- 1. Triangular-Kernel Block Variance Decomposition
-- ===========================================================================

/-- Symmetric distance `|i - j|` on `ℕ`. -/
def natDist (i j : ℕ) : ℕ := (i - j) + (j - i)

private lemma natDist_self (i : ℕ) : natDist i i = 0 := by
  unfold natDist; omega

private lemma natDist_symm (i j : ℕ) : natDist i j = natDist j i := by
  unfold natDist; omega

private lemma natDist_of_lt {i j : ℕ} (h : i < j) : natDist j i = j - i := by
  unfold natDist; omega

private lemma sum_natDist_range (B : ℕ) (f : ℕ → ℚ) :
    ∑ j ∈ Finset.range B, f (natDist B j) = ∑ d ∈ Finset.Ico 1 (B + 1), f d := by
  refine Finset.sum_bij (fun j _ => B - j) ?_ ?_ ?_ ?_
  · intro j hj
    have hjB : j < B := Finset.mem_range.mp hj
    exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
  · intro j1 hj1 j2 hj2 heq
    have h1 : j1 < B := Finset.mem_range.mp hj1
    have h2 : j2 < B := Finset.mem_range.mp hj2
    omega
  · intro d hd
    have ⟨hd1, hd2⟩ := Finset.mem_Ico.mp hd
    refine ⟨B - d, Finset.mem_range.mpr (by omega), by omega⟩
  · intro j hj
    have hjB : j < B := Finset.mem_range.mp hj
    rw [natDist_of_lt hjB]

/-- Exact triangular-kernel identity for stationary lag-covariance sums over a `B`-bit block:
`∑_{i < B} ∑_{j < B} f(|i - j|) = B * f(0) + 2 * ∑_{d=1}^{B-1} (B - d) * f(d)`. -/
theorem block_variance_triangular_sum (B : ℕ) (f : ℕ → ℚ) :
    ∑ i ∈ Finset.range B, ∑ j ∈ Finset.range B, f (natDist i j) =
      (B : ℚ) * f 0 + 2 * ∑ d ∈ Finset.Ico 1 B, ((B - d : ℕ) : ℚ) * f d := by
  induction B with
  | zero => simp
  | succ B ih =>
    rw [Finset.sum_range_succ]
    have hinner :
        ∑ i ∈ Finset.range B, ∑ j ∈ Finset.range (B + 1), f (natDist i j) =
          (∑ i ∈ Finset.range B, ∑ j ∈ Finset.range B, f (natDist i j)) +
          ∑ i ∈ Finset.range B, f (natDist i B) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_range_succ]
    rw [hinner, ih, Finset.sum_range_succ, natDist_self]
    have hsym : ∑ i ∈ Finset.range B, f (natDist i B) = ∑ j ∈ Finset.range B, f (natDist B j) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [natDist_symm]
    rw [hsym, sum_natDist_range]
    have hico :
        ∑ d ∈ Finset.Ico 1 (B + 1), (((B + 1 - d : ℕ) : ℚ) * f d) =
          (∑ d ∈ Finset.Ico 1 B, ((B - d : ℕ) : ℚ) * f d) +
          ∑ d ∈ Finset.Ico 1 (B + 1), f d := by
      cases B with
      | zero => simp
      | succ B' =>
        have h1 : Finset.Ico 1 (B' + 2) = insert (B' + 1) (Finset.Ico 1 (B' + 1)) := by
          ext d
          simp only [Finset.mem_Ico, Finset.mem_insert]
          omega
        have hnotmem : B' + 1 ∉ Finset.Ico 1 (B' + 1) := by
          simp only [Finset.mem_Ico]
          omega
        rw [h1, Finset.sum_insert hnotmem, Finset.sum_insert hnotmem]
        have hcast1 : (((B' + 1 + 1 - (B' + 1) : ℕ) : ℚ)) = 1 := by norm_num
        rw [hcast1, one_mul]
        have hrest :
            ∑ d ∈ Finset.Ico 1 (B' + 1), (((B' + 1 + 1 - d : ℕ) : ℚ) * f d) =
              (∑ d ∈ Finset.Ico 1 (B' + 1), ((B' + 1 - d : ℕ) : ℚ) * f d) +
              ∑ d ∈ Finset.Ico 1 (B' + 1), f d := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun d hd => ?_
          have ⟨_, hd2⟩ := Finset.mem_Ico.mp hd
          have hsub : B' + 1 + 1 - d = (B' + 1 - d) + 1 := by omega
          rw [hsub]
          push_cast
          ring
        rw [hrest]
        ring
    rw [hico]
    push_cast
    ring

-- ===========================================================================
-- 2. Symmetric-Difference Weight Identity & Pair-Bias Monotonicity
-- ===========================================================================

/-- For any two equal-size finite sets `A, B` of cardinality `w`, the symmetric-difference
cardinality plus twice their overlap equals `2w`. -/
theorem symmDiff_card_add_two_inter {α : Type*} [DecidableEq α]
    (A B : Finset α) (w : ℕ) (hA : A.card = w) (hB : B.card = w) :
    (A \ B).card + (B \ A).card + 2 * (A ∩ B).card = 2 * w := by
  have h1 : (A \ B).card + (A ∩ B).card = A.card := Finset.card_sdiff_add_card_inter A B
  have h2 : (B \ A).card + (B ∩ A).card = B.card := Finset.card_sdiff_add_card_inter B A
  rw [Finset.inter_comm] at h2
  omega

private lemma rat_pow_le_one {γ : ℚ} (h0 : 0 ≤ γ) (h1 : γ ≤ 1) (k : ℕ) : γ ^ k ≤ 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]
    nlinarith [pow_nonneg h0 k]

private lemma rat_pow_anti_of_le_one {γ : ℚ} (h0 : 0 ≤ γ) (h1 : γ ≤ 1) {a b : ℕ} (hab : a ≤ b) :
    γ ^ b ≤ γ ^ a := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hab
  rw [pow_add]
  nlinarith [pow_nonneg h0 a, rat_pow_le_one h0 h1 k]

/-- For any damping factor `0 < γ ≤ 1`, larger combined cyclic autocorrelation `cx + cy`
yields a larger pair-correlation bias `γ^(4w - 2(cx + cy))`. -/
theorem pairBias_mono_autocorr {γ : ℚ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    {w cx1 cy1 cx2 cy2 : ℕ} (hle : cx1 + cy1 ≤ cx2 + cy2) :
    γ ^ (4 * w - 2 * (cx1 + cy1)) ≤ γ ^ (4 * w - 2 * (cx2 + cy2)) := by
  have hexp : 4 * w - 2 * (cx2 + cy2) ≤ 4 * w - 2 * (cx1 + cy1) := by omega
  exact rat_pow_anti_of_le_one (le_of_lt hγ0) hγ1 hexp

-- ===========================================================================
-- 3. Intra-Block Autocorrelation Invariant S_intra(x, y)
-- ===========================================================================

/-- Cyclic autocorrelation of a support set `s ⊆ [0, n)` at lag `d`. -/
def cyclicAutocorr (n : ℕ) (s : Finset ℕ) (d : ℕ) : ℕ :=
  (s.filter (fun u => (u + d) % n ∈ s)).card

/-- Key-level intra-block autocorrelation invariant
`S_intra(x, y) = ∑_{d=1}^{B-1} (B - d) * (c_x(d) + c_y(d))`. -/
def sIntra (n B : ℕ) (x y : Finset ℕ) : ℕ :=
  ∑ d ∈ Finset.Ico 1 B, (B - d) * (cyclicAutocorr n x d + cyclicAutocorr n y d)

/-- If neither `x` nor `y` has any cyclic lag collision `< B`, then `S_intra(x, y) = 0`. -/
theorem sIntra_eq_zero_of_no_intra_collision (n B : ℕ) (x y : Finset ℕ)
    (hx : ∀ d ∈ Finset.Ico 1 B, ∀ u ∈ x, (u + d) % n ∉ x)
    (hy : ∀ d ∈ Finset.Ico 1 B, ∀ u ∈ y, (u + d) % n ∉ y) :
    sIntra n B x y = 0 := by
  unfold sIntra
  refine Finset.sum_eq_zero fun d hd => ?_
  have hcx : cyclicAutocorr n x d = 0 := by
    unfold cyclicAutocorr
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    exact fun u hu => hx d hd u hu
  have hcy : cyclicAutocorr n y d = 0 := by
    unfold cyclicAutocorr
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    exact fun u hu => hy d hd u hu
  rw [hcx, hcy]; simp

-- ===========================================================================
-- 4. Exact Finite-Sample Key-Level Jensen Inequality for Outer DFR
-- ===========================================================================

/-- Bernoulli's inequality over `ℚ`: for any `x ≥ -1` and `r : ℕ`, `1 + r * x ≤ (1 + x)^r`. -/
theorem bernoulli_rat_ineq {x : ℚ} (hx : -1 ≤ x) (r : ℕ) :
    1 + (r : ℚ) * x ≤ (1 + x) ^ r := by
  induction r with
  | zero => simp
  | succ r ih =>
    have h1x : 0 ≤ 1 + x := by linarith
    have hmul : (1 + (r : ℚ) * x) * (1 + x) ≤ (1 + x) ^ r * (1 + x) :=
      mul_le_mul_of_nonneg_right ih h1x
    have hsq : 0 ≤ (r : ℚ) * (x * x) := mul_nonneg (Nat.cast_nonneg r) (mul_self_nonneg x)
    rw [pow_succ]
    push_cast
    nlinarith

private lemma sum_div_rat {ι : Type*} (K : Finset ι) (f : ι → ℚ) (c : ℚ) :
    (∑ k ∈ K, f k) / c = ∑ k ∈ K, f k / c := by
  rw [div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [div_eq_mul_inv]

/-- **Key-Level Jensen DFR Inflation Theorem**: For any non-empty finite key space `K`,
any nonnegative per-key inner failure probability `p : ι → ℚ`, and any outer error threshold `r`,
the key-averaged `r`-th moment is always at least the `r`-th power of the mean:
`(avg_K p)^r ≤ avg_K (p^r)`. -/
theorem jensen_pow_avg_le {ι : Type*} (K : Finset ι) (hK : K.Nonempty)
    (p : ι → ℚ) (hp : ∀ k ∈ K, 0 ≤ p k) (r : ℕ) :
    ((∑ k ∈ K, p k) / (K.card : ℚ)) ^ r ≤ (∑ k ∈ K, (p k) ^ r) / (K.card : ℚ) := by
  have hcard_pos : (0 : ℚ) < (K.card : ℚ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hK)
  set μ : ℚ := (∑ k ∈ K, p k) / (K.card : ℚ)
  have hμ_nonneg : 0 ≤ μ := div_nonneg (Finset.sum_nonneg hp) (le_of_lt hcard_pos)
  rcases eq_or_lt_of_le hμ_nonneg with hμ0 | hμ_pos
  · rw [← hμ0]
    cases r with
    | zero =>
      simp only [pow_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [div_self (ne_of_gt hcard_pos)]
    | succ r =>
      rw [zero_pow (Nat.succ_ne_zero r)]
      exact div_nonneg (Finset.sum_nonneg fun k hk => pow_nonneg (hp k hk) _) (le_of_lt hcard_pos)
  · have hterm : ∀ k ∈ K, 1 + (r : ℚ) * (p k / μ - 1) ≤ (p k / μ) ^ r := by
      intro k hk
      have hge : -1 ≤ p k / μ - 1 := by
        have hdiv : 0 ≤ p k / μ := div_nonneg (hp k hk) (le_of_lt hμ_pos)
        linarith
      have hb := bernoulli_rat_ineq hge r
      have hsimp : 1 + (p k / μ - 1) = p k / μ := by ring
      rwa [hsimp] at hb
    have hsum := Finset.sum_le_sum hterm
    have hlhs : ∑ k ∈ K, (1 + (r : ℚ) * (p k / μ - 1)) = (K.card : ℚ) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
          ← Finset.mul_sum, Finset.sum_sub_distrib, ← sum_div_rat,
          Finset.sum_const, nsmul_eq_mul, mul_one]
      have hsum_p : ∑ k ∈ K, p k = (K.card : ℚ) * μ := by
        dsimp [μ]
        exact (mul_div_cancel₀ _ (ne_of_gt hcard_pos)).symm
      have havg : (∑ k ∈ K, p k) / μ = (K.card : ℚ) := by
        rw [hsum_p, mul_div_cancel_right₀ _ (ne_of_gt hμ_pos)]
      rw [havg]
      ring
    have hrhs : ∑ k ∈ K, (p k / μ) ^ r = (∑ k ∈ K, (p k) ^ r) / μ ^ r := by
      rw [sum_div_rat]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [div_pow]
    rw [hlhs, hrhs] at hsum
    have hμr_pos : 0 < μ ^ r := pow_pos hμ_pos r
    rw [le_div_iff₀ hμr_pos] at hsum
    rw [le_div_iff₀ hcard_pos]
    linarith

/-- Exact variance-gap identity at `r = 2`: `avg_K (p^2) = (avg_K p)^2 + Var_K(p)`. -/
theorem jensen_sq_exact_gap {ι : Type*} (K : Finset ι) (hK : K.Nonempty) (p : ι → ℚ) :
    (∑ k ∈ K, (p k) ^ 2) / (K.card : ℚ) =
      ((∑ k ∈ K, p k) / (K.card : ℚ)) ^ 2 +
        (∑ k ∈ K, (p k - (∑ j ∈ K, p j) / (K.card : ℚ)) ^ 2) / (K.card : ℚ) := by
  have hcard_ne : (K.card : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr hK)
  set μ : ℚ := (∑ j ∈ K, p j) / (K.card : ℚ)
  have hsum_p : ∑ k ∈ K, p k = (K.card : ℚ) * μ := by
    dsimp [μ]
    exact (mul_div_cancel₀ _ hcard_ne).symm
  have hexpand : ∑ k ∈ K, (p k - μ) ^ 2 = (∑ k ∈ K, (p k) ^ 2) - (K.card : ℚ) * μ ^ 2 := by
    have h1 : ∑ k ∈ K, (p k - μ) ^ 2 =
        (∑ k ∈ K, (p k) ^ 2) - 2 * μ * (∑ k ∈ K, p k) + (K.card : ℚ) * μ ^ 2 := by
      have hterm : ∀ k ∈ K, (p k - μ) ^ 2 = (p k) ^ 2 - 2 * μ * p k + μ ^ 2 := fun k _ => by ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib,
          ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    rw [h1, hsum_p]
    ring
  rw [hexpand, sub_div, mul_div_cancel_left₀ _ hcard_ne]
  ring

end HqcDfr
