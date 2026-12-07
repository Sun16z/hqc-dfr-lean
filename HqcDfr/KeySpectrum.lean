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
# HQC Key-Level Spectral Invariant `S_intra`, Global Sum Invariance & Walsh Non-Vanishing

Pure-kernel Lean 4 formalization of the auxiliary algebraic and finite-sample lemmas
underlying local key-spectrum analysis in HQC:
1. **Triangular-Kernel Block Variance Decomposition (`block_variance_triangular_sum`)**:
   `∑_{i < B} ∑_{j < B} f(|i - j|) = B * f(0) + 2 * ∑_{d=1}^{B-1} (B - d) * f(d)`.
2. **Global Cyclic Autocorrelation Sum Invariance (`cyclic_autocorr_sum_fixed_weight`)**:
   For any `n > 0` and any `x ⊆ [0, n)`, `∑_{d=1}^{n-1} A_x(d) = |x| * (|x| - 1)`,
   proving that the linear first-order term of global syndrome-weight variance is
   strictly constant across all fixed-weight keys (unlike the truncated local kernel `S_intra`).
3. **Symmetric-Difference Parity Weight & Zero-Collision Equivalence**:
   `symmDiff_card_add_two_inter`, `pairBias_mono_autocorr`, `sIntra_eq_zero_iff_no_intra_collision`.
4. **Odd-Repetition Walsh Spectrum Non-Vanishing (`odd_rep_walsh_nonzero`, `odd_rep_walsh_nonzero_of_h0_zero`)**:
   For any odd repetition count `r` (such as `r = 3` in HQC-1 and `r = 5` in HQC-3/HQC-5)
   and any integer coordinate-sum vector `u : Fin 128 → ℤ`, the centered 7-stage Walsh-Hadamard
   transform `WHT(2u - r)` can never be identically zero, so `h[0] = 0 → ∃ j ≠ 0, h[j] ≠ 0`.
5. **Finite-Sample Key-Level Jensen Inequalities (`bernoulli_rat_ineq`, `jensen_pow_avg_le`, `jensen_sq_exact_gap`)**.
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

/-- Power-model pair-bias monotonicity: for `0 < γ ≤ 1`, larger `cx + cy` yields
a larger `γ^(4w - 2(cx + cy))`. -/
theorem pairBias_mono_autocorr {γ : ℚ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    {w cx1 cy1 cx2 cy2 : ℕ} (hle : cx1 + cy1 ≤ cx2 + cy2) :
    γ ^ (4 * w - 2 * (cx1 + cy1)) ≤ γ ^ (4 * w - 2 * (cx2 + cy2)) := by
  have hexp : 4 * w - 2 * (cx2 + cy2) ≤ 4 * w - 2 * (cx1 + cy1) := by omega
  exact rat_pow_anti_of_le_one (le_of_lt hγ0) hγ1 hexp

-- ===========================================================================
-- 3. Intra-Block Invariant S_intra & Global Autocorrelation Sum Invariance
-- ===========================================================================

/-- Cyclic autocorrelation of a support set `s ⊆ [0, n)` at lag `d`. -/
def cyclicAutocorr (n : ℕ) (s : Finset ℕ) (d : ℕ) : ℕ :=
  (s.filter (fun u => (u + d) % n ∈ s)).card

/-- Key-level intra-block autocorrelation invariant
`S_intra(x, y) = ∑_{d=1}^{B-1} (B - d) * (c_x(d) + c_y(d))`. -/
def sIntra (n B : ℕ) (x y : Finset ℕ) : ℕ :=
  ∑ d ∈ Finset.Ico 1 B, (B - d) * (cyclicAutocorr n x d + cyclicAutocorr n y d)

/-- **Global Cyclic Autocorrelation Sum Invariance**:
For any `n > 0` and any support set `x ⊆ [0, n)`, the sum of cyclic autocorrelations
over all nonzero lags `1 ≤ d < n` equals `|x| * (|x| - 1)` identically.
Hence the first-order linear autocorrelation sum in global syndrome variance is
strictly constant across all fixed-weight secret keys. -/
theorem cyclic_autocorr_sum_fixed_weight (n : ℕ) (x : Finset ℕ)
    (hx : ∀ u ∈ x, u < n) :
    ∑ d ∈ Finset.Ico 1 n, cyclicAutocorr n x d = x.card * (x.card - 1) := by
  have hrewrite :
      ∑ d ∈ Finset.Ico 1 n, cyclicAutocorr n x d =
        ∑ d ∈ Finset.Ico 1 n, ∑ u ∈ x, (if (u + d) % n ∈ x then 1 else 0) := by
    refine Finset.sum_congr rfl fun d _ => ?_
    unfold cyclicAutocorr
    rw [Finset.card_filter]
  rw [hrewrite, Finset.sum_comm]
  have hinner : ∀ u ∈ x,
      (∑ d ∈ Finset.Ico 1 n, if (u + d) % n ∈ x then 1 else 0) = x.card - 1 := by
    intro u hu
    have hun : u < n := hx u hu
    rw [← Finset.card_filter]
    have hcard : ((Finset.Ico 1 n).filter (fun d => (u + d) % n ∈ x)).card = (x.erase u).card := by
      refine Finset.card_bij (fun d _ => (u + d) % n) ?_ ?_ ?_
      · intro d hd
        rcases Finset.mem_filter.mp hd with ⟨hdIco, hdMem⟩
        have ⟨hd1, hdn⟩ := Finset.mem_Ico.mp hdIco
        refine Finset.mem_erase.mpr ⟨?_, hdMem⟩
        by_cases hlt : u + d < n
        · rw [Nat.mod_eq_of_lt hlt]; omega
        · have hsub : u + d = (u + d - n) + n := by omega
          rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
      · intro d1 hd1 d2 hd2 heq
        have ⟨h1a, h1b⟩ := Finset.mem_Ico.mp (Finset.mem_filter.mp hd1).1
        have ⟨h2a, h2b⟩ := Finset.mem_Ico.mp (Finset.mem_filter.mp hd2).1
        by_cases hlt1 : u + d1 < n <;> by_cases hlt2 : u + d2 < n
        · rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at heq; omega
        · have hs2 : u + d2 = (u + d2 - n) + n := by omega
          rw [Nat.mod_eq_of_lt hlt1, hs2, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at heq; omega
        · have hs1 : u + d1 = (u + d1 - n) + n := by omega
          rw [hs1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hlt2] at heq; omega
        · have hs1 : u + d1 = (u + d1 - n) + n := by omega
          have hs2 : u + d2 = (u + d2 - n) + n := by omega
          rw [hs1, hs2, Nat.add_mod_right, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at heq; omega
      · intro v hv
        rcases Finset.mem_erase.mp hv with ⟨hne, hvx⟩
        have hvn : v < n := hx v hvx
        by_cases hvu : u < v
        · refine ⟨v - u, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩, ?_⟩
          · have hadd : u + (v - u) = v := by omega
            rw [hadd, Nat.mod_eq_of_lt hvn]; exact hvx
          · have hadd : u + (v - u) = v := by omega
            rw [hadd, Nat.mod_eq_of_lt hvn]
        · refine ⟨v + n - u, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩, ?_⟩
          · have hadd : u + (v + n - u) = v + n := by omega
            rw [hadd, Nat.add_mod_right, Nat.mod_eq_of_lt hvn]; exact hvx
          · have hadd : u + (v + n - u) = v + n := by omega
            rw [hadd, Nat.add_mod_right, Nat.mod_eq_of_lt hvn]
    rw [hcard, Finset.card_erase_of_mem hu]
  rw [Finset.sum_congr rfl hinner, Finset.sum_const]; simp

/-- Exact biconditional characterization: `S_intra(x, y) = 0` iff neither `x` nor `y`
has any cyclic lag collision `< B`. -/
theorem sIntra_eq_zero_iff_no_intra_collision (n B : ℕ) (x y : Finset ℕ) :
    sIntra n B x y = 0 ↔
      (∀ d ∈ Finset.Ico 1 B, ∀ u ∈ x, (u + d) % n ∉ x) ∧
      (∀ d ∈ Finset.Ico 1 B, ∀ u ∈ y, (u + d) % n ∉ y) := by
  unfold sIntra
  rw [Finset.sum_eq_zero_iff]
  constructor
  · intro h
    constructor
    · intro d hd u hu
      have hterm := h d hd
      have hpos : B - d ≠ 0 := by
        have ⟨_, hdB⟩ := Finset.mem_Ico.mp hd; omega
      have hadd : cyclicAutocorr n x d + cyclicAutocorr n y d = 0 :=
        (Nat.mul_eq_zero.mp hterm).resolve_left hpos
      have hcx : cyclicAutocorr n x d = 0 := by omega
      unfold cyclicAutocorr at hcx
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hcx
      exact hcx hu
    · intro d hd u hu
      have hterm := h d hd
      have hpos : B - d ≠ 0 := by
        have ⟨_, hdB⟩ := Finset.mem_Ico.mp hd; omega
      have hadd : cyclicAutocorr n x d + cyclicAutocorr n y d = 0 :=
        (Nat.mul_eq_zero.mp hterm).resolve_left hpos
      have hcy : cyclicAutocorr n y d = 0 := by omega
      unfold cyclicAutocorr at hcy
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hcy
      exact hcy hu
  · rintro ⟨hx, hy⟩ d hd
    have hcx : cyclicAutocorr n x d = 0 := by
      unfold cyclicAutocorr
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      exact fun u hu => hx d hd u hu
    have hcy : cyclicAutocorr n y d = 0 := by
      unfold cyclicAutocorr
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      exact fun u hu => hy d hd u hu
    rw [hcx, hcy]; simp

/-- Retained sufficient-direction alias for backward compatibility. -/
theorem sIntra_eq_zero_of_no_intra_collision (n B : ℕ) (x y : Finset ℕ)
    (hx : ∀ d ∈ Finset.Ico 1 B, ∀ u ∈ x, (u + d) % n ∉ x)
    (hy : ∀ d ∈ Finset.Ico 1 B, ∀ u ∈ y, (u + d) % n ∉ y) :
    sIntra n B x y = 0 :=
  (sIntra_eq_zero_iff_no_intra_collision n B x y).mpr ⟨hx, hy⟩

-- ===========================================================================
-- 4. Odd-Repetition dRM Walsh Spectrum Non-Vanishing (HQC-1/3/5)
-- ===========================================================================

/-- Recursive sign `(-1)^{<i, j>}` of the `k`-variable Walsh-Hadamard matrix on `[0, 2^k)`. -/
def walshSign : ℕ → ℕ → ℕ → ℤ
  | 0, _, _ => 1
  | k + 1, i, j => (if i % 2 = 1 ∧ j % 2 = 1 then -1 else 1) * walshSign k (i / 2) (j / 2)

/-- `k`-stage Walsh-Hadamard transform on `ℕ → ℤ` over `Finset.range (2^k)`. -/
def whtInt (k : ℕ) (v : ℕ → ℤ) (j : ℕ) : ℤ :=
  ∑ i ∈ Finset.range (2 ^ k), walshSign k i j * v i

private lemma sum_range_two_mul (m : ℕ) (g : ℕ → ℤ) :
    ∑ j ∈ Finset.range (2 * m), g j = ∑ q ∈ Finset.range m, (g (2 * q) + g (2 * q + 1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h2 : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
    rw [h2, Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ]
    ring

private lemma sum_walshSign_range (k i : ℕ) :
    (∑ j ∈ Finset.range (2 ^ k), walshSign k i j) = if i % 2 ^ k = 0 then (2 ^ k : ℤ) else 0 := by
  induction k generalizing i with
  | zero => simp [walshSign, Nat.mod_one]
  | succ k ih =>
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
    rw [hpow, sum_range_two_mul]
    have hpair : ∀ q ∈ Finset.range (2 ^ k),
        walshSign (k + 1) i (2 * q) + walshSign (k + 1) i (2 * q + 1) =
          (if i % 2 = 1 then 0 else 2) * walshSign k (i / 2) q := by
      intro q _
      have heven : (2 * q) % 2 = 0 := by omega
      have hodd  : (2 * q + 1) % 2 = 1 := by omega
      have hdiv0 : (2 * q) / 2 = q := by omega
      have hdiv1 : (2 * q + 1) / 2 = q := by omega
      change (if i % 2 = 1 ∧ (2 * q) % 2 = 1 then (-1 : ℤ) else 1) * walshSign k (i / 2) ((2 * q) / 2) +
             (if i % 2 = 1 ∧ (2 * q + 1) % 2 = 1 then (-1 : ℤ) else 1) * walshSign k (i / 2) ((2 * q + 1) / 2) = _
      rw [heven, hodd, hdiv0, hdiv1]
      by_cases hi : i % 2 = 1
      · simp [hi]
      · simp [hi]; ring
    rw [Finset.sum_congr rfl hpair, ← Finset.mul_sum, ih (i / 2)]
    by_cases hi : i % 2 = 1
    · have hmod : i % (2 * 2 ^ k) ≠ 0 := by
        intro h0
        have h2d : 2 ∣ i := dvd_trans (dvd_mul_right 2 (2 ^ k)) (Nat.dvd_of_mod_eq_zero h0)
        omega
      simp [hi, hmod]
    · have hmod_iff : i % (2 * 2 ^ k) = 0 ↔ (i / 2) % 2 ^ k = 0 := by
        have hi0 : i % 2 = 0 := by omega
        have hdecomp : i = 2 * (i / 2) := by omega
        constructor
        · intro h0
          obtain ⟨t, ht⟩ := Nat.dvd_of_mod_eq_zero h0
          have hdiv : i / 2 = 2 ^ k * t := by
            have h2eq : 2 * (i / 2) = 2 * (2 ^ k * t) := by rw [← hdecomp, ht, mul_assoc]
            omega
          rw [hdiv, Nat.mul_mod_right]
        · intro h0
          obtain ⟨t, ht⟩ := Nat.dvd_of_mod_eq_zero h0
          have hmul : i = (2 * 2 ^ k) * t := by rw [hdecomp, ht, mul_assoc]
          rw [hmul, Nat.mul_mod_right]
      by_cases hdiv : (i / 2) % 2 ^ k = 0
      · have hm : i % (2 * 2 ^ k) = 0 := hmod_iff.mpr hdiv
        simp [hi, hdiv, hm]; ring
      · have hm : i % (2 * 2 ^ k) ≠ 0 := fun h => hdiv (hmod_iff.mp h)
        simp [hi, hdiv, hm]

/-- **Odd-Repetition Walsh Spectrum Non-Vanishing (for all `k : ℕ`, covering HQC-1/3/5 at `k = 7`)**:
For any odd repetition count `r` (`r % 2 = 1`, e.g. `r = 3` in HQC-1 and `r = 5` in HQC-3/HQC-5)
and any integer coordinate-sum vector `u : ℕ → ℤ`, the centered `k`-stage Walsh-Hadamard transform
`whtInt k (fun i => 2 * u i - r)` cannot vanish identically on `[0, 2^k)`. -/
theorem odd_rep_walsh_nonzero (k r : ℕ) (hodd : r % 2 = 1) (u : ℕ → ℤ) :
    ∃ j ∈ Finset.range (2 ^ k), whtInt k (fun i => 2 * u i - (r : ℤ)) j ≠ 0 := by
  by_contra hall
  have hzero_all : ∀ j ∈ Finset.range (2 ^ k), whtInt k (fun i => 2 * u i - (r : ℤ)) j = 0 :=
    fun j hj => Classical.byContradiction fun hne => hall ⟨j, hj, hne⟩
  set v : ℕ → ℤ := fun i => 2 * u i - (r : ℤ)
  have hzero : ∑ j ∈ Finset.range (2 ^ k), whtInt k v j = 0 := Finset.sum_eq_zero hzero_all
  have hsum : ∑ j ∈ Finset.range (2 ^ k), whtInt k v j = (2 ^ k : ℤ) * v 0 := by
    unfold whtInt
    rw [Finset.sum_comm]
    have h1 : ∀ i ∈ Finset.range (2 ^ k), (∑ j ∈ Finset.range (2 ^ k), walshSign k i j * v i) =
        (if i % 2 ^ k = 0 then (2 ^ k : ℤ) else 0) * v i := by
      intro i _
      rw [← Finset.sum_mul, sum_walshSign_range k i]
    rw [Finset.sum_congr rfl h1]
    have h0mem : 0 ∈ Finset.range (2 ^ k) := Finset.mem_range.mpr (by positivity)
    have h2 : ∑ i ∈ Finset.range (2 ^ k), (if i % 2 ^ k = 0 then (2 ^ k : ℤ) else 0) * v i =
        (if 0 % 2 ^ k = 0 then (2 ^ k : ℤ) else 0) * v 0 := by
      refine Finset.sum_eq_single 0 ?_ ?_
      · intro i hi hne
        have hilt : i < 2 ^ k := Finset.mem_range.mp hi
        have hmod : i % 2 ^ k ≠ 0 := by rw [Nat.mod_eq_of_lt hilt]; exact hne
        simp [hmod]
      · intro hnot; exact False.elim (hnot h0mem)
    rw [h2]; simp
  rw [hsum] at hzero
  have h2pos : (0 : ℤ) < (2 ^ k : ℤ) := by positivity
  have hv0 : v 0 = 0 := by
    rcases mul_eq_zero.mp hzero with hpow | hv
    · linarith
    · exact hv
  dsimp [v] at hv0
  omega

/-- Corollary: for odd-repetition dRM (`r = 3` or `5`), whenever the DC coefficient `h[0] = 0`
(exact half-weight error), there MUST exist a nonzero Walsh index `j ∈ [1, 2^k)` with `h[j] ≠ 0`,
so the all-zero spectrum branch is mathematically unreachable. -/
theorem odd_rep_walsh_nonzero_of_h0_zero (k r : ℕ) (hodd : r % 2 = 1) (u : ℕ → ℤ)
    (hh0 : whtInt k (fun i => 2 * u i - (r : ℤ)) 0 = 0) :
    ∃ j ∈ Finset.range (2 ^ k), j ≠ 0 ∧ whtInt k (fun i => 2 * u i - (r : ℤ)) j ≠ 0 := by
  obtain ⟨j, hj, hne⟩ := odd_rep_walsh_nonzero k r hodd u
  refine ⟨j, hj, ?_, hne⟩
  intro h0
  rw [h0] at hne
  exact hne hh0

private lemma xor_div_two (a b : ℕ) : (a ^^^ b) / 2 = (a / 2) ^^^ (b / 2) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [← Nat.shiftRight_eq_div_pow a 1, ← Nat.shiftRight_eq_div_pow b 1,
      ← Nat.shiftRight_eq_div_pow (a ^^^ b) 1]
  simp [Nat.testBit_shiftRight, Nat.testBit_xor]

private lemma xor_ne_self_of_ne_zero {a b : ℕ} (hb : b ≠ 0) : a ^^^ b ≠ a := by
  intro h
  have h1 : a ^^^ (a ^^^ b) = a ^^^ a := congrArg (a ^^^ ·) h
  rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor] at h1
  exact hb h1

/-- **Core 1-WHT Tie-Breaking Bit Characterization (`m < m ⊕ j ↔ bit_k(m) = 0`)**:
For any `m, j, k : ℕ` where `k` is the most significant set bit of `j` (`2^k ≤ j < 2^(k+1)`),
`m < m ^^^ j` holds if and only if bit `k` of `m` is `0` (`(m / 2^k) % 2 = 0`).
This is the exact algebraic core of the uniform-message tie-breaking probability `1 - 2^{-|H|}`. -/
theorem lt_xor_iff_bit_zero (m j k : ℕ) (hlo : 2 ^ k ≤ j) (hhi : j < 2 ^ (k + 1)) :
    m < (m ^^^ j) ↔ (m / 2 ^ k) % 2 = 0 := by
  induction k generalizing m j with
  | zero =>
    have hj1 : j = 1 := by simp at hlo hhi; omega
    subst hj1
    have hdiv : (m ^^^ 1) / 2 = m / 2 := by rw [xor_div_two]; simp
    have h0 : (m ^^^ 1).testBit 0 = !(m.testBit 0) := by
      rw [Nat.testBit_xor]
      simp
    rw [Nat.testBit_zero, Nat.testBit_zero] at h0
    have hmod : (m ^^^ 1) % 2 = 1 - m % 2 := by
      rcases Nat.mod_two_eq_zero_or_one m with hm | hm <;>
      rcases Nat.mod_two_eq_zero_or_one (m ^^^ 1) with hx | hx <;>
      simp [hm, hx] at h0 ⊢
    have hm_dec : m = 2 * (m / 2) + m % 2 := by omega
    have hx_dec : m ^^^ 1 = 2 * ((m ^^^ 1) / 2) + (m ^^^ 1) % 2 := by omega
    simp only [pow_zero, Nat.div_one]
    omega
  | succ k ih =>
    have hlo' : 2 ^ k ≤ j / 2 := by
      have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
      omega
    have hhi' : j / 2 < 2 ^ (k + 1) := by
      have h2 : 2 ^ (k + 2) = 2 * 2 ^ (k + 1) := by ring
      omega
    have hne0 : j / 2 ≠ 0 := by
      have hpos : 0 < 2 ^ k := by positivity
      omega
    have hdiv_ne : (m / 2) ^^^ (j / 2) ≠ m / 2 := xor_ne_self_of_ne_zero hne0
    have hdiv_eq : (m ^^^ j) / 2 = (m / 2) ^^^ (j / 2) := xor_div_two m j
    have hm_dec : m = 2 * (m / 2) + m % 2 := by omega
    have hx_dec : m ^^^ j = 2 * ((m ^^^ j) / 2) + (m ^^^ j) % 2 := by omega
    have hm2 : m % 2 < 2 := Nat.mod_lt m (by decide)
    have hx2 : (m ^^^ j) % 2 < 2 := Nat.mod_lt _ (by decide)
    have hlt_iff : m < (m ^^^ j) ↔ m / 2 < (m / 2) ^^^ (j / 2) := by
      rw [hdiv_eq] at hx_dec
      omega
    have hpow_div : (m / 2) / 2 ^ k = m / 2 ^ (k + 1) := by
      rw [Nat.div_div_eq_div_mul, mul_comm, ← pow_succ]
    rw [hlt_iff, ih (m / 2) (j / 2) hlo' hhi', hpow_div]

-- ===========================================================================
-- 5. Exact Finite-Sample Key-Level Jensen Inequality for Outer DFR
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

-- ===========================================================================
-- 6. Key-Conditioned Block-Weight Variance, Cantelli Tail & Cross-Block Conservation
-- ===========================================================================

private lemma two_mul_sum_Ico_sub (B : ℕ) :
    2 * ∑ d ∈ Finset.Ico 1 B, ((B - d : ℕ) : ℚ) = (B : ℚ) * ((B : ℚ) - 1) := by
  induction B with
  | zero => simp
  | succ B ih =>
    cases B with
    | zero => simp
    | succ B' =>
      have h1 : Finset.Ico 1 (B' + 2) = insert (B' + 1) (Finset.Ico 1 (B' + 1)) := by
        ext d; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      have hnotmem : B' + 1 ∉ Finset.Ico 1 (B' + 1) := by
        simp only [Finset.mem_Ico]; omega
      rw [h1, Finset.sum_insert hnotmem]
      have hcast1 : ((B' + 1 + 1 - (B' + 1) : ℕ) : ℚ) = 1 := by norm_num
      rw [hcast1]
      have hrest :
          ∑ d ∈ Finset.Ico 1 (B' + 1), ((B' + 1 + 1 - d : ℕ) : ℚ) =
            (∑ d ∈ Finset.Ico 1 (B' + 1), ((B' + 1 - d : ℕ) : ℚ)) +
            ∑ _d ∈ Finset.Ico 1 (B' + 1), (1 : ℚ) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun d hd => ?_
        have ⟨_, hd2⟩ := Finset.mem_Ico.mp hd
        have hsub : B' + 1 + 1 - d = (B' + 1 - d) + 1 := by omega
        rw [hsub]; push_cast; ring
      rw [hrest, Finset.sum_const, Nat.card_Ico]
      simp only [nsmul_eq_mul, mul_one]
      have hsub1 : B' + 1 - 1 = B' := by omega
      rw [hsub1]
      push_cast at ih ⊢
      linarith

/-- **Key-Conditioned First-Order Block-Weight Variance Theorem**:
Whenever stationary intra-block lag covariances satisfy the first-order affine key-spectrum law
`f d = γ₀ + β * (A_x(d) + A_y(d))` for `1 ≤ d < B`, the exact `B`-bit block-weight variance
decomposes cleanly into a key-independent baseline plus `2 * β * S_intra(x, y)`. -/
theorem blockVar_linear_sIntra_decomp (n B : ℕ) (x y : Finset ℕ) (f : ℕ → ℚ) (γ₀ β : ℚ)
    (hf : ∀ d ∈ Finset.Ico 1 B,
      f d = γ₀ + β * ((cyclicAutocorr n x d + cyclicAutocorr n y d : ℕ) : ℚ)) :
    ∑ i ∈ Finset.range B, ∑ j ∈ Finset.range B, f (natDist i j) =
      (B : ℚ) * f 0 + (B : ℚ) * ((B : ℚ) - 1) * γ₀ + 2 * β * (sIntra n B x y : ℚ) := by
  rw [block_variance_triangular_sum]
  have hsum :
      ∑ d ∈ Finset.Ico 1 B, ((B - d : ℕ) : ℚ) * f d =
        (∑ d ∈ Finset.Ico 1 B, ((B - d : ℕ) : ℚ)) * γ₀ +
        β * (sIntra n B x y : ℚ) := by
    have hterm : ∀ d ∈ Finset.Ico 1 B,
        ((B - d : ℕ) : ℚ) * f d =
          ((B - d : ℕ) : ℚ) * γ₀ +
          β * (((B - d) * (cyclicAutocorr n x d + cyclicAutocorr n y d) : ℕ) : ℚ) := by
      intro d hd
      rw [hf d hd]
      push_cast
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
    unfold sIntra
    push_cast
    rfl
  rw [hsum]
  calc
    (B : ℚ) * f 0 + 2 * ((∑ d ∈ Finset.Ico 1 B, ((B - d : ℕ) : ℚ)) * γ₀ + β * (sIntra n B x y : ℚ))
      = (B : ℚ) * f 0 + (2 * ∑ d ∈ Finset.Ico 1 B, ((B - d : ℕ) : ℚ)) * γ₀ + 2 * β * (sIntra n B x y : ℚ) := by ring
    _ = (B : ℚ) * f 0 + (B : ℚ) * ((B : ℚ) - 1) * γ₀ + 2 * β * (sIntra n B x y : ℚ) := by rw [two_mul_sum_Ico_sub]

/-- **Key-Conditioned Weak-Key Variance Monotonicity**:
Under `0 ≤ β`, any key pair `(x₁, y₁)` with `S_intra(x₁, y₁) ≤ S_intra(x₂, y₂)` has
no larger first-order block-weight variance than `(x₂, y₂)`. -/
theorem blockVar_mono_sIntra (n B : ℕ) (x₁ y₁ x₂ y₂ : Finset ℕ)
    (f₁ f₂ : ℕ → ℚ) (γ₀ β : ℚ) (hβ : 0 ≤ β) (hf0 : f₁ 0 = f₂ 0)
    (hf1 : ∀ d ∈ Finset.Ico 1 B,
      f₁ d = γ₀ + β * ((cyclicAutocorr n x₁ d + cyclicAutocorr n y₁ d : ℕ) : ℚ))
    (hf2 : ∀ d ∈ Finset.Ico 1 B,
      f₂ d = γ₀ + β * ((cyclicAutocorr n x₂ d + cyclicAutocorr n y₂ d : ℕ) : ℚ))
    (hs : sIntra n B x₁ y₁ ≤ sIntra n B x₂ y₂) :
    ∑ i ∈ Finset.range B, ∑ j ∈ Finset.range B, f₁ (natDist i j) ≤
      ∑ i ∈ Finset.range B, ∑ j ∈ Finset.range B, f₂ (natDist i j) := by
  rw [blockVar_linear_sIntra_decomp n B x₁ y₁ f₁ γ₀ β hf1,
      blockVar_linear_sIntra_decomp n B x₂ y₂ f₂ γ₀ β hf2, hf0]
  have hsq : (sIntra n B x₁ y₁ : ℚ) ≤ (sIntra n B x₂ y₂ : ℚ) := Nat.cast_le.mpr hs
  nlinarith

/-- **Finite-Sample One-Sided Cantelli Inequality over `ℚ`**:
For any nonempty finite sample space `Ω`, any statistic `X : Ω → ℚ` with mean `μ` and
variance `V = avg((X - μ)^2)`, and any positive margin `δ > 0`,
`Pr[X - μ ≥ δ] ≤ V / (V + δ^2)`. -/
theorem cantelli_finite_tail_le {ι : Type*} [DecidableEq ι] (Ω : Finset ι) (hΩ : Ω.Nonempty)
    (X : ι → ℚ) (δ : ℚ) (hδ : 0 < δ) :
    let μ : ℚ := (∑ ω ∈ Ω, X ω) / (Ω.card : ℚ)
    let V : ℚ := (∑ ω ∈ Ω, (X ω - μ) ^ 2) / (Ω.card : ℚ)
    ((Ω.filter (fun ω => δ ≤ X ω - μ)).card : ℚ) / (Ω.card : ℚ) ≤ V / (V + δ ^ 2) := by
  intro μ V
  have hcard_pos : (0 : ℚ) < (Ω.card : ℚ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hΩ)
  have hcard_ne : (Ω.card : ℚ) ≠ 0 := ne_of_gt hcard_pos
  have hV_nonneg : 0 ≤ V :=
    div_nonneg (Finset.sum_nonneg fun ω _ => sq_nonneg _) (le_of_lt hcard_pos)
  have hden_pos : 0 < V + δ ^ 2 := by nlinarith
  set t : ℚ := V / δ
  have ht_nonneg : 0 ≤ t := div_nonneg hV_nonneg (le_of_lt hδ)
  have hdt_pos : 0 < δ + t := by linarith
  have hsum_zero : ∑ ω ∈ Ω, (X ω - μ) = 0 := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    dsimp [μ]
    rw [mul_div_cancel₀ _ hcard_ne]
    ring
  have hsum_shift : ∑ ω ∈ Ω, (X ω - μ + t) ^ 2 = (Ω.card : ℚ) * (V + t ^ 2) := by
    have hterm : ∀ ω ∈ Ω, (X ω - μ + t) ^ 2 = (X ω - μ) ^ 2 + 2 * t * (X ω - μ) + t ^ 2 :=
      fun ω _ => by ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_add_distrib,
        ← Finset.mul_sum, hsum_zero, mul_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    have hV_eq : ∑ ω ∈ Ω, (X ω - μ) ^ 2 = (Ω.card : ℚ) * V := by
      dsimp [V]
      exact (mul_div_cancel₀ _ hcard_ne).symm
    rw [hV_eq]
    ring
  set A := Ω.filter (fun ω => δ ≤ X ω - μ)
  have hsub : A ⊆ Ω := Finset.filter_subset _ Ω
  have hA_le : (A.card : ℚ) * (δ + t) ^ 2 ≤ ∑ ω ∈ Ω, (X ω - μ + t) ^ 2 := by
    have h1 : (A.card : ℚ) * (δ + t) ^ 2 = ∑ _ω ∈ A, (δ + t) ^ 2 := by
      rw [Finset.sum_const, nsmul_eq_mul]
    have h2 : ∑ _ω ∈ A, (δ + t) ^ 2 ≤ ∑ ω ∈ A, (X ω - μ + t) ^ 2 := by
      refine Finset.sum_le_sum fun ω hω => ?_
      have hge : δ ≤ X ω - μ := (Finset.mem_filter.mp hω).2
      nlinarith
    have h3 : ∑ ω ∈ A, (X ω - μ + t) ^ 2 ≤ ∑ ω ∈ Ω, (X ω - μ + t) ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun ω _ _ => sq_nonneg _
    linarith
  rw [hsum_shift] at hA_le
  have hfrac : (V + t ^ 2) / (δ + t) ^ 2 = V / (V + δ ^ 2) := by
    have hdt2_ne : (δ + t) ^ 2 ≠ 0 := ne_of_gt (pow_pos hdt_pos 2)
    have hden_ne : V + δ ^ 2 ≠ 0 := ne_of_gt hden_pos
    rw [div_eq_div_iff hdt2_ne hden_ne]
    have hδ_ne : δ ≠ 0 := ne_of_gt hδ
    have ht_mul : t * δ = V := div_mul_cancel₀ V hδ_ne
    have hmul_eq : ((V + t ^ 2) * (V + δ ^ 2)) * δ ^ 2 = (V * (δ + t) ^ 2) * δ ^ 2 := by
      calc
        ((V + t ^ 2) * (V + δ ^ 2)) * δ ^ 2
          = (V * δ ^ 2 + (t * δ) ^ 2) * (V + δ ^ 2) := by ring
        _ = (V * δ ^ 2 + V ^ 2) * (V + δ ^ 2) := by rw [ht_mul]
        _ = V * (δ ^ 2 + V) ^ 2 := by ring
        _ = V * (δ ^ 2 + t * δ) ^ 2 := by rw [ht_mul]
        _ = (V * (δ + t) ^ 2) * δ ^ 2 := by ring
    exact mul_right_cancel₀ (pow_ne_zero 2 hδ_ne) hmul_eq
  rw [← hfrac]
  rw [div_le_div_iff₀ hcard_pos (pow_pos hdt_pos 2)]
  nlinarith

/-- **Key-Conditioned Cantelli Monotonicity**:
For any positive tail margin `δ > 0`, the Cantelli tail upper bound `V / (V + δ^2)` is
monotone non-decreasing in the key-conditioned block-weight variance `V`. -/
theorem cantelli_bound_mono_var {V₁ V₂ δ : ℚ} (hδ : 0 < δ) (hV1 : 0 ≤ V₁) (hle : V₁ ≤ V₂) :
    V₁ / (V₁ + δ ^ 2) ≤ V₂ / (V₂ + δ ^ 2) := by
  have hd1 : 0 < V₁ + δ ^ 2 := by nlinarith
  have hd2 : 0 < V₂ + δ ^ 2 := by nlinarith
  rw [div_le_div_iff₀ hd1 hd2]
  nlinarith

/-- **Negative Cross-Block Covariance Conservation Theorem**:
Conditioned on any fixed total truncated error weight `W_tot` (so `∑_{b < n₁} Wb b ω = W_tot`
for every `ω ∈ Ω`), the sum of all off-diagonal pairwise cross-block weight covariances equals
the exact negative of the sum of intra-block weight variances (and is therefore `≤ 0`).
Note: this identity relates conditional block-weight variances and covariances on the same
fixed-`W_tot` space; linking unconditional `V_intra` to fixed-`W` variance ordering or to
binary decoding-failure indicators `Q_2` requires separate conditioning arguments. -/
theorem fixed_total_weight_crossBlock_cov_neg {ι : Type*} (Ω : Finset ι) (hΩ : Ω.Nonempty)
    (n₁ : ℕ) (Wb : ℕ → ι → ℚ) (W_tot : ℚ)
    (hsum : ∀ ω ∈ Ω, ∑ b ∈ Finset.range n₁, Wb b ω = W_tot) :
    let μ : ℕ → ℚ := fun b => (∑ ω ∈ Ω, Wb b ω) / (Ω.card : ℚ)
    let cov : ℕ → ℕ → ℚ := fun b₁ b₂ =>
      (∑ ω ∈ Ω, (Wb b₁ ω - μ b₁) * (Wb b₂ ω - μ b₂)) / (Ω.card : ℚ)
    (∑ b₁ ∈ Finset.range n₁, ∑ b₂ ∈ (Finset.range n₁).erase b₁, cov b₁ b₂ =
      -(∑ b ∈ Finset.range n₁, cov b b)) ∧
    (∑ b₁ ∈ Finset.range n₁, ∑ b₂ ∈ (Finset.range n₁).erase b₁, cov b₁ b₂ ≤ 0) := by
  intro μ cov
  have hcard_pos : (0 : ℚ) < (Ω.card : ℚ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hΩ)
  have hcard_ne : (Ω.card : ℚ) ≠ 0 := ne_of_gt hcard_pos
  have hsum_μ : ∑ b ∈ Finset.range n₁, μ b = W_tot := by
    dsimp [μ]
    rw [← sum_div_rat, Finset.sum_comm]
    have h1 : ∑ ω ∈ Ω, ∑ b ∈ Finset.range n₁, Wb b ω = (Ω.card : ℚ) * W_tot := by
      rw [Finset.sum_congr rfl hsum, Finset.sum_const, nsmul_eq_mul]
    rw [h1, mul_div_cancel_left₀ _ hcard_ne]
  have htot_zero : ∑ b₁ ∈ Finset.range n₁, ∑ b₂ ∈ Finset.range n₁, cov b₁ b₂ = 0 := by
    have h1 :
        ∑ b₁ ∈ Finset.range n₁, ∑ b₂ ∈ Finset.range n₁, cov b₁ b₂ =
          (∑ ω ∈ Ω, (∑ b₁ ∈ Finset.range n₁, (Wb b₁ ω - μ b₁)) *
                    (∑ b₂ ∈ Finset.range n₁, (Wb b₂ ω - μ b₂))) / (Ω.card : ℚ) := by
      dsimp [cov]
      simp_rw [← sum_div_rat]
      congr 1
      calc
        ∑ b₁ ∈ Finset.range n₁, ∑ b₂ ∈ Finset.range n₁,
            ∑ ω ∈ Ω, (Wb b₁ ω - μ b₁) * (Wb b₂ ω - μ b₂)
          = ∑ b₁ ∈ Finset.range n₁, ∑ ω ∈ Ω, ∑ b₂ ∈ Finset.range n₁,
            (Wb b₁ ω - μ b₁) * (Wb b₂ ω - μ b₂) := by
              refine Finset.sum_congr rfl fun b₁ _ => Finset.sum_comm
        _ = ∑ ω ∈ Ω, ∑ b₁ ∈ Finset.range n₁, ∑ b₂ ∈ Finset.range n₁,
            (Wb b₁ ω - μ b₁) * (Wb b₂ ω - μ b₂) := Finset.sum_comm
        _ = ∑ ω ∈ Ω, (∑ b₁ ∈ Finset.range n₁, (Wb b₁ ω - μ b₁)) *
                     (∑ b₂ ∈ Finset.range n₁, (Wb b₂ ω - μ b₂)) := by
              refine Finset.sum_congr rfl fun ω _ => ?_
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun b₁ _ => ?_
              rw [Finset.mul_sum]
    rw [h1]
    have hzero_ω : ∀ ω ∈ Ω, ∑ b ∈ Finset.range n₁, (Wb b ω - μ b) = 0 := by
      intro ω hω
      rw [Finset.sum_sub_distrib, hsum ω hω, hsum_μ, sub_self]
    have hnum : ∑ ω ∈ Ω, (∑ b₁ ∈ Finset.range n₁, (Wb b₁ ω - μ b₁)) *
                          (∑ b₂ ∈ Finset.range n₁, (Wb b₂ ω - μ b₂)) = 0 := by
      refine Finset.sum_eq_zero fun ω hω => ?_
      rw [hzero_ω ω hω, zero_mul]
    rw [hnum, zero_div]
  have hsplit :
      ∑ b₁ ∈ Finset.range n₁, ∑ b₂ ∈ Finset.range n₁, cov b₁ b₂ =
        (∑ b₁ ∈ Finset.range n₁, cov b₁ b₁) +
        (∑ b₁ ∈ Finset.range n₁, ∑ b₂ ∈ (Finset.range n₁).erase b₁, cov b₁ b₂) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b₁ hb₁ => ?_
    exact (Finset.add_sum_erase (Finset.range n₁) (fun b₂ => cov b₁ b₂) hb₁).symm
  have heq :
      ∑ b₁ ∈ Finset.range n₁, ∑ b₂ ∈ (Finset.range n₁).erase b₁, cov b₁ b₂ =
        -(∑ b ∈ Finset.range n₁, cov b b) := by
    linarith
  have hdiag_nonneg : 0 ≤ ∑ b ∈ Finset.range n₁, cov b b := by
    refine Finset.sum_nonneg fun b _ => ?_
    dsimp [cov]
    refine div_nonneg (Finset.sum_nonneg fun ω _ => ?_) (le_of_lt hcard_pos)
    nlinarith
  exact ⟨heq, by linarith⟩

-- ===========================================================================
-- 7. Exact Hypergeometric Bridge: V_intra(K) = C + 2β·S_intra(K) + R(K)
-- ===========================================================================

/-- Exact key-conditioned intra-block variance functional `V_intra(x, y)` induced by
arbitrary per-lag overlap characteristic function `χ : ℕ → ℚ` (e.g. exact hypergeometric
`E[(-1)^{z_0 + z_d} | overlap = c]` in HQC-1/3/5), with NO affine assumption. -/
def vIntraExact (n B : ℕ) (x y : Finset ℕ) (γ0 χe1 μχ : ℚ) (χ : ℕ → ℚ) : ℚ :=
  (B : ℚ) * γ0 +
    2 * ∑ d ∈ Finset.Ico 1 B,
      ((B - d : ℕ) : ℚ) *
        ((χ (cyclicAutocorr n x d) * χ (cyclicAutocorr n y d) * χe1 - μχ ^ 2) / 4)

/-- Exact nonlinear remainder `ρ(c) = χ(c) - (χ(0) + (χ(1) - χ(0)) * c)` (vanishes at `c = 0, 1`). -/
def chiNonlinearRem (χ : ℕ → ℚ) (c : ℕ) : ℚ :=
  χ c - (χ 0 + (χ 1 - χ 0) * (c : ℚ))

/-- Exact pairwise product remainder `χ(cx)*χ(cy) - (χ(0)^2 + χ(0)*(χ(1)-χ(0))*(cx + cy))`. -/
def pairProdRem (χ : ℕ → ℚ) (cx cy : ℕ) : ℚ :=
  let χ0 := χ 0
  let δ1 := χ 1 - χ 0
  let rx := chiNonlinearRem χ cx
  let ry := chiNonlinearRem χ cy
  δ1 ^ 2 * (cx : ℚ) * (cy : ℚ) +
    (χ0 + δ1 * (cy : ℚ)) * rx +
    (χ0 + δ1 * (cx : ℚ)) * ry +
    rx * ry

/-- Exact key-level nonlinear remainder `R(x, y)` separating `V_intra(x, y)` from its
linear `S_intra(x, y)` projection. -/
def vIntraRemainder (n B : ℕ) (x y : Finset ℕ) (χe1 : ℚ) (χ : ℕ → ℚ) : ℚ :=
  (χe1 / 2) * ∑ d ∈ Finset.Ico 1 B,
    ((B - d : ℕ) : ℚ) * pairProdRem χ (cyclicAutocorr n x d) (cyclicAutocorr n y d)

private lemma pairProd_exact_decomp (χ : ℕ → ℚ) (cx cy : ℕ) :
    χ cx * χ cy =
      χ 0 ^ 2 + χ 0 * (χ 1 - χ 0) * ((cx + cy : ℕ) : ℚ) + pairProdRem χ cx cy := by
  unfold pairProdRem chiNonlinearRem
  push_cast
  ring

/-- **Exact Hypergeometric Bridge Theorem (`V_intra = C + 2β·S_intra + R`)**:
Without assuming an affine covariance model, the exact key-conditioned block-weight
variance decomposes identically into a key-independent constant `C_exact`, the linear
`S_intra` term `2 * β_exact * S_intra(x, y)` with `β_exact = χe1 * χ(0) * (χ(1) - χ(0)) / 4`,
and the explicit quadratic/nonlinear remainder `vIntraRemainder`. -/
theorem vIntra_exact_affine_bridge (n B : ℕ) (x y : Finset ℕ) (γ0 χe1 μχ : ℚ) (χ : ℕ → ℚ) :
    vIntraExact n B x y γ0 χe1 μχ χ =
      ((B : ℚ) * γ0 + (B : ℚ) * ((B : ℚ) - 1) * ((χ 0 ^ 2 * χe1 - μχ ^ 2) / 4)) +
      2 * (χe1 * χ 0 * (χ 1 - χ 0) / 4) * (sIntra n B x y : ℚ) +
      vIntraRemainder n B x y χe1 χ := by
  unfold vIntraExact vIntraRemainder
  have hterm : ∀ d ∈ Finset.Ico 1 B,
      ((B - d : ℕ) : ℚ) *
        ((χ (cyclicAutocorr n x d) * χ (cyclicAutocorr n y d) * χe1 - μχ ^ 2) / 4) =
      ((B - d : ℕ) : ℚ) * ((χ 0 ^ 2 * χe1 - μχ ^ 2) / 4) +
      (χe1 * χ 0 * (χ 1 - χ 0) / 4) *
        (((B - d) * (cyclicAutocorr n x d + cyclicAutocorr n y d) : ℕ) : ℚ) +
      (χe1 / 4) * (((B - d : ℕ) : ℚ) *
        pairProdRem χ (cyclicAutocorr n x d) (cyclicAutocorr n y d)) := by
    intro d _
    rw [pairProd_exact_decomp]
    push_cast
    ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.mul_sum]
  have hs : ∑ d ∈ Finset.Ico 1 B,
      (((B - d) * (cyclicAutocorr n x d + cyclicAutocorr n y d) : ℕ) : ℚ) =
      (sIntra n B x y : ℚ) := by
    unfold sIntra
    push_cast
    rfl
  rw [hs]
  set S1 : ℚ := ∑ d ∈ Finset.Ico 1 B, ((B - d : ℕ) : ℚ)
  set Srem : ℚ := ∑ d ∈ Finset.Ico 1 B,
      ((B - d : ℕ) : ℚ) * pairProdRem χ (cyclicAutocorr n x d) (cyclicAutocorr n y d)
  have htri : 2 * S1 = (B : ℚ) * ((B : ℚ) - 1) := two_mul_sum_Ico_sub B
  calc
    (B : ℚ) * γ0 +
        2 * (S1 * ((χ 0 ^ 2 * χe1 - μχ ^ 2) / 4) +
             χe1 * χ 0 * (χ 1 - χ 0) / 4 * (sIntra n B x y : ℚ) +
             χe1 / 4 * Srem)
      = (B : ℚ) * γ0 + (2 * S1) * ((χ 0 ^ 2 * χe1 - μχ ^ 2) / 4) +
          2 * (χe1 * χ 0 * (χ 1 - χ 0) / 4) * (sIntra n B x y : ℚ) +
          (χe1 / 2) * Srem := by ring
    _ = ((B : ℚ) * γ0 + (B : ℚ) * ((B : ℚ) - 1) * ((χ 0 ^ 2 * χe1 - μχ ^ 2) / 4)) +
          2 * (χe1 * χ 0 * (χ 1 - χ 0) / 4) * (sIntra n B x y : ℚ) +
          (χe1 / 2) * Srem := by rw [htri]

/-- **Certified Remainder Envelope (`|R(x, y)| ≤ ε(x, y)`)**:
Any nonnegative per-lag bound `|pairProdRem χ cx cy| ≤ η cx cy` yields an explicit
key-conditioned remainder envelope `ε(x, y)` on `|vIntraRemainder|`. -/
theorem vIntra_remainder_abs_le (n B : ℕ) (x y : Finset ℕ) (χe1 : ℚ) (hχe1 : 0 ≤ χe1)
    (χ : ℕ → ℚ) (η : ℕ → ℕ → ℚ)
    (hη : ∀ d ∈ Finset.Ico 1 B,
      |pairProdRem χ (cyclicAutocorr n x d) (cyclicAutocorr n y d)| ≤
        η (cyclicAutocorr n x d) (cyclicAutocorr n y d)) :
    |vIntraRemainder n B x y χe1 χ| ≤
      (χe1 / 2) * ∑ d ∈ Finset.Ico 1 B,
        ((B - d : ℕ) : ℚ) * η (cyclicAutocorr n x d) (cyclicAutocorr n y d) := by
  unfold vIntraRemainder
  rw [abs_mul, abs_of_nonneg (by linarith : (0 : ℚ) ≤ χe1 / 2)]
  refine mul_le_mul_of_nonneg_left ?_ (by linarith)
  calc
    |∑ d ∈ Finset.Ico 1 B,
        ((B - d : ℕ) : ℚ) * pairProdRem χ (cyclicAutocorr n x d) (cyclicAutocorr n y d)|
      ≤ ∑ d ∈ Finset.Ico 1 B,
          |((B - d : ℕ) : ℚ) * pairProdRem χ (cyclicAutocorr n x d) (cyclicAutocorr n y d)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ d ∈ Finset.Ico 1 B,
          ((B - d : ℕ) : ℚ) * η (cyclicAutocorr n x d) (cyclicAutocorr n y d) := by
        refine Finset.sum_le_sum fun d hd => ?_
        rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
        exact mul_le_mul_of_nonneg_left (hη d hd) (Nat.cast_nonneg _)

/-- Quadratic single-support nonlinear bound `b(c) = M₂ * c * (c - 1)` (vanishes at `c = 0, 1`). -/
def quadRemBound (M₂ : ℚ) (c : ℕ) : ℚ :=
  M₂ * ((c * (c - 1) : ℕ) : ℚ)

/-- Full per-lag quadratic remainder envelope `η_quad(cx, cy)` matching the exact C/paper formula:
`δ₁²·cx·cy + (|χ₀| + |δ₁|·cy)·b(cx) + (|χ₀| + |δ₁|·cx)·b(cy) + b(cx)·b(cy)`. -/
def pairProdEtaQuad (χ : ℕ → ℚ) (M₂ : ℚ) (cx cy : ℕ) : ℚ :=
  let χ0 := χ 0
  let δ1 := χ 1 - χ 0
  let bx := quadRemBound M₂ cx
  let by_ := quadRemBound M₂ cy
  δ1 ^ 2 * (cx : ℚ) * (cy : ℚ) +
    (|χ0| + |δ1| * (cy : ℚ)) * bx +
    (|χ0| + |δ1| * (cx : ℚ)) * by_ +
    bx * by_

/-- **Full Per-Lag Quadratic Remainder Envelope Lemma**:
Whenever `|ρ(cx)| ≤ M₂·cx·(cx - 1)` and `|ρ(cy)| ≤ M₂·cy·(cy - 1)`, the exact pairwise
product remainder satisfies `|pairProdRem χ cx cy| ≤ pairProdEtaQuad χ M₂ cx cy`, including
single-support nonlinear terms when `cx ≥ 2, cy = 0` or `cx = 0, cy ≥ 2`. -/
theorem pairProdRem_abs_le_quad (χ : ℕ → ℚ) (M₂ : ℚ) (cx cy : ℕ)
    (hrx : |chiNonlinearRem χ cx| ≤ quadRemBound M₂ cx)
    (hry : |chiNonlinearRem χ cy| ≤ quadRemBound M₂ cy) :
    |pairProdRem χ cx cy| ≤ pairProdEtaQuad χ M₂ cx cy := by
  unfold pairProdRem pairProdEtaQuad
  dsimp only
  set χ0 : ℚ := χ 0
  set δ1 : ℚ := χ 1 - χ 0
  set rx : ℚ := chiNonlinearRem χ cx
  set ry : ℚ := chiNonlinearRem χ cy
  set bx : ℚ := quadRemBound M₂ cx
  set by_ : ℚ := quadRemBound M₂ cy
  have hbx : 0 ≤ bx := le_trans (abs_nonneg rx) hrx
  have hby : 0 ≤ by_ := le_trans (abs_nonneg ry) hry
  have h1 : |δ1 ^ 2 * (cx : ℚ) * (cy : ℚ)| = δ1 ^ 2 * (cx : ℚ) * (cy : ℚ) := by
    exact abs_of_nonneg (by positivity)
  have h2 : |(χ0 + δ1 * (cy : ℚ)) * rx| ≤ (|χ0| + |δ1| * (cy : ℚ)) * bx := by
    rw [abs_mul]
    have hcy : |(cy : ℚ)| = (cy : ℚ) := abs_of_nonneg (Nat.cast_nonneg cy)
    have hc : |χ0 + δ1 * (cy : ℚ)| ≤ |χ0| + |δ1| * (cy : ℚ) := by
      calc |χ0 + δ1 * (cy : ℚ)| ≤ |χ0| + |δ1 * (cy : ℚ)| := abs_add_le _ _
        _ = |χ0| + |δ1| * (cy : ℚ) := by rw [abs_mul, hcy]
    exact mul_le_mul hc hrx (abs_nonneg rx) (by positivity)
  have h3 : |(χ0 + δ1 * (cx : ℚ)) * ry| ≤ (|χ0| + |δ1| * (cx : ℚ)) * by_ := by
    rw [abs_mul]
    have hcx : |(cx : ℚ)| = (cx : ℚ) := abs_of_nonneg (Nat.cast_nonneg cx)
    have hc : |χ0 + δ1 * (cx : ℚ)| ≤ |χ0| + |δ1| * (cx : ℚ) := by
      calc |χ0 + δ1 * (cx : ℚ)| ≤ |χ0| + |δ1 * (cx : ℚ)| := abs_add_le _ _
        _ = |χ0| + |δ1| * (cx : ℚ) := by rw [abs_mul, hcx]
    exact mul_le_mul hc hry (abs_nonneg ry) (by positivity)
  have h4 : |rx * ry| ≤ bx * by_ := by
    rw [abs_mul]
    exact mul_le_mul hrx hry (abs_nonneg ry) hbx
  have htri : |δ1 ^ 2 * (cx : ℚ) * (cy : ℚ) + (χ0 + δ1 * (cy : ℚ)) * rx +
        (χ0 + δ1 * (cx : ℚ)) * ry + rx * ry| ≤
      |δ1 ^ 2 * (cx : ℚ) * (cy : ℚ)| + |(χ0 + δ1 * (cy : ℚ)) * rx| +
        |(χ0 + δ1 * (cx : ℚ)) * ry| + |rx * ry| := by
    calc |δ1 ^ 2 * (cx : ℚ) * (cy : ℚ) + (χ0 + δ1 * (cy : ℚ)) * rx +
            (χ0 + δ1 * (cx : ℚ)) * ry + rx * ry|
        ≤ |δ1 ^ 2 * (cx : ℚ) * (cy : ℚ) + (χ0 + δ1 * (cy : ℚ)) * rx +
            (χ0 + δ1 * (cx : ℚ)) * ry| + |rx * ry| := abs_add_le _ _
      _ ≤ |δ1 ^ 2 * (cx : ℚ) * (cy : ℚ) + (χ0 + δ1 * (cy : ℚ)) * rx| +
            |(χ0 + δ1 * (cx : ℚ)) * ry| + |rx * ry| := by linarith [abs_add_le (δ1 ^ 2 * (cx : ℚ) * (cy : ℚ) + (χ0 + δ1 * (cy : ℚ)) * rx) ((χ0 + δ1 * (cx : ℚ)) * ry)]
      _ ≤ |δ1 ^ 2 * (cx : ℚ) * (cy : ℚ)| + |(χ0 + δ1 * (cy : ℚ)) * rx| +
            |(χ0 + δ1 * (cx : ℚ)) * ry| + |rx * ry| := by linarith [abs_add_le (δ1 ^ 2 * (cx : ℚ) * (cy : ℚ)) ((χ0 + δ1 * (cy : ℚ)) * rx)]
  linarith

/-- **Key-Level Full Quadratic Remainder Envelope (`|R(x, y)| ≤ ε_quad(x, y)`)**:
Direct specialization of `vIntra_remainder_abs_le` using the full per-lag quadratic
envelope `pairProdEtaQuad`, bridging the algebraic identity directly to the concrete
`M₂`-based envelope evaluated in `scripts/exp_step3_xof_model_verify.c`. -/
theorem vIntra_remainder_abs_le_quad (n B : ℕ) (x y : Finset ℕ) (χe1 : ℚ) (hχe1 : 0 ≤ χe1)
    (χ : ℕ → ℚ) (M₂ : ℚ)
    (hχ : ∀ d ∈ Finset.Ico 1 B,
      |chiNonlinearRem χ (cyclicAutocorr n x d)| ≤ quadRemBound M₂ (cyclicAutocorr n x d) ∧
      |chiNonlinearRem χ (cyclicAutocorr n y d)| ≤ quadRemBound M₂ (cyclicAutocorr n y d)) :
    |vIntraRemainder n B x y χe1 χ| ≤
      (χe1 / 2) * ∑ d ∈ Finset.Ico 1 B,
        ((B - d : ℕ) : ℚ) * pairProdEtaQuad χ M₂ (cyclicAutocorr n x d) (cyclicAutocorr n y d) :=
  vIntra_remainder_abs_le n B x y χe1 hχe1 χ (pairProdEtaQuad χ M₂) fun d hd =>
    pairProdRem_abs_le_quad χ M₂ _ _ (hχ d hd).1 (hχ d hd).2

/-- **Strict Key-Ranking Sufficient Condition (`2β(S₂ - S₁) > ε₁ + ε₂ → V_intra(K₁) < V_intra(K₂)`)**:
Whenever two keys `K₁, K₂` satisfy `|R(K₁)| ≤ ε₁` and `|R(K₂)| ≤ ε₂` and their `S_intra`
separation exceeds the combined remainder envelopes, the exact functional `vIntraExact`
is strictly ordered without assuming an affine covariance law. -/
theorem vIntra_strict_ranking_of_sIntra_gap (n B : ℕ) (x₁ y₁ x₂ y₂ : Finset ℕ)
    (γ0 χe1 μχ : ℚ) (χ : ℕ → ℚ) (ε₁ ε₂ : ℚ)
    (h1 : |vIntraRemainder n B x₁ y₁ χe1 χ| ≤ ε₁)
    (h2 : |vIntraRemainder n B x₂ y₂ χe1 χ| ≤ ε₂)
    (hgap : ε₁ + ε₂ <
      2 * (χe1 * χ 0 * (χ 1 - χ 0) / 4) * ((sIntra n B x₂ y₂ : ℚ) - (sIntra n B x₁ y₁ : ℚ))) :
    vIntraExact n B x₁ y₁ γ0 χe1 μχ χ < vIntraExact n B x₂ y₂ γ0 χe1 μχ χ := by
  rw [vIntra_exact_affine_bridge n B x₁ y₁ γ0 χe1 μχ χ,
      vIntra_exact_affine_bridge n B x₂ y₂ γ0 χe1 μχ χ]
  have ⟨h1l, h1u⟩ := abs_le.mp h1
  have ⟨h2l, h2u⟩ := abs_le.mp h2
  linarith

end HqcDfr
