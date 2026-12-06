import Mathlib.Data.Rat.Defs
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Interval
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# HQC 2026-10-12 Specification Section 6.1 — Pure-Kernel Lean 4 Core

Formalizes the core combinatorial and probabilistic theorems of the HQC October 12, 2026
specification (Section 6.1) directly in the Lean 4 pure kernel:
- **Proposition 6.1.1**: Exact hypergeometric count identity and coordinate probability `pTilde`.
- **Proposition 6.1.2**: Exact error coordinate distribution `pStar` and unit-sum / `[0, 1]` bounds.
- **Proposition 6.1.3**: Duplicated Reed-Muller simple union bound `rmSimpleBound`.
- **Proposition 6.1.4**: Exact Vandermonde absorption inequality (Spec p. 53) proving that for
  `ω ≥ d_i` the all-one codeword and complementary pairs need no separate treatment.
- **Theorem 6.1**: Exact algebraic proof of binomial tail monotonicity (`theorem_6_1_binomial_tail_mono`).
-/

namespace HqcDfr

open scoped BigOperators

-- ---------------------------------------------------------------------------
-- 1. Proposition 6.1.1: Exact Hypergeometric Overlap Count & pTilde
-- ---------------------------------------------------------------------------

/-- Exact count `C_ℓ = C(n, ℓ) * C(n - ℓ, ω - ℓ) * C(n - ω, ω_r - ℓ)` of pairs `(x, r)`
of weights `(ω, ω_r)` overlapping in exactly `ℓ` coordinates (HQC Spec Prop. 6.1.1).
Explicitly returns `0` outside the valid domain `ℓ ≤ ω ∧ ℓ ≤ ω_r ∧ ω ≤ n` to prevent
`Nat` truncated-subtraction artifacts (e.g. `overlapCount 5 1 1 2 = 0`). -/
def overlapCount (n w wr ell : ℕ) : ℕ :=
  if ell ≤ w ∧ ell ≤ wr ∧ w ≤ n then
    Nat.choose n ell * Nat.choose (n - ell) (w - ell) * Nat.choose (n - w) (wr - ell)
  else 0

theorem overlapCount_eq_zero_of_gt_w {n w wr ell : ℕ} (h : w < ell) :
    overlapCount n w wr ell = 0 := by
  unfold overlapCount
  have hnot : ¬ (ell ≤ w ∧ ell ≤ wr ∧ w ≤ n) := by omega
  simp [hnot]

/-- Key binomial identity: `C(n, ℓ) * C(n - ℓ, ω - ℓ) = C(n, ω) * C(ω, ℓ)` for `ℓ ≤ ω ≤ n`. -/
private lemma choose_mul_symm_eq (n w ell : ℕ) (hell : ell ≤ w) :
    Nat.choose n ell * Nat.choose (n - ell) (w - ell) = Nat.choose n w * Nat.choose w ell := by
  have h1 := Nat.choose_mul (n := n) (k := w) (s := ell) hell
  simpa [mul_comm, mul_assoc] using h1.symm

/-- Proposition 6.1.1 normalization identity: summing `C_ℓ` over all `0 ≤ ℓ ≤ min(ω, ω_r)`
recovers the exact total pair count `C(n, ω) * C(n, ω_r)`. -/
theorem prop_6_1_1_count_sum (n w wr : ℕ) (hw : w ≤ n) :
    ∑ ell ∈ Finset.range (min w wr + 1), overlapCount n w wr ell =
      Nat.choose n w * Nat.choose n wr := by
  have hsub : ∀ ell ∈ Finset.range (min w wr + 1),
      overlapCount n w wr ell = Nat.choose n w * (Nat.choose w ell * Nat.choose (n - w) (wr - ell)) := by
    intro ell hell
    have hle : ell ≤ min w wr := Nat.lt_succ_iff.mp (Finset.mem_range.mp hell)
    have hlew : ell ≤ w := le_trans hle (min_le_left w wr)
    have hlewr : ell ≤ wr := le_trans hle (min_le_right w wr)
    unfold overlapCount
    simp only [hlew, hlewr, hw, and_self, ↓reduceIte]
    rw [choose_mul_symm_eq n w ell hlew, mul_assoc]
  rw [Finset.sum_congr rfl hsub, ← Finset.mul_sum]
  congr 1
  have hv := Nat.add_choose_eq w (n - w) wr
  rw [Nat.add_sub_of_le hw] at hv
  rw [hv, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => Nat.choose w i * Nat.choose (n - w) j) wr]
  refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (min_le_right w wr))) ?_
  intro ell hell hnot
  have hgt : min w wr < ell := by
    by_contra hle
    exact hnot (Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_of_not_lt hle)))
  have hle_wr : ell ≤ wr := Nat.lt_succ_iff.mp (Finset.mem_range.mp hell)
  have hgt_w : w < ell := by omega
  simp [Nat.choose_eq_zero_of_lt hgt_w]

/-- Exact coordinate probability `p̃ = P(z_k = 1)` for `z = x · r` (HQC Spec Prop. 6.1.1). -/
def pTilde (n w wr : ℕ) : ℚ :=
  ((∑ ell ∈ (Finset.range (min w wr + 1)).filter (fun ell => ell % 2 = 1),
      overlapCount n w wr ell : ℕ) : ℚ) /
    ((Nat.choose n w * Nat.choose n wr : ℕ) : ℚ)

theorem pTilde_nonneg (n w wr : ℕ) : 0 ≤ pTilde n w wr := by
  unfold pTilde
  positivity

theorem pTilde_le_one (n w wr : ℕ) (hw : w ≤ n) : pTilde n w wr ≤ 1 := by
  unfold pTilde
  have hsum_le :
      ∑ ell ∈ (Finset.range (min w wr + 1)).filter (fun ell => ell % 2 = 1), overlapCount n w wr ell ≤
        Nat.choose n w * Nat.choose n wr := by
    rw [← prop_6_1_1_count_sum n w wr hw]
    exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  have hsum_q :
      ((∑ ell ∈ (Finset.range (min w wr + 1)).filter (fun ell => ell % 2 = 1),
          overlapCount n w wr ell : ℕ) : ℚ) ≤
        ((Nat.choose n w * Nat.choose n wr : ℕ) : ℚ) := by
    exact_mod_cast hsum_le
  by_cases hden : ((Nat.choose n w * Nat.choose n wr : ℕ) : ℚ) = 0
  · simp [hden]
  · have hpos : (0 : ℚ) < ((Nat.choose n w * Nat.choose n wr : ℕ) : ℚ) :=
      lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm hden)
    exact (div_le_one hpos).mpr hsum_q

-- ---------------------------------------------------------------------------
-- 2. Proposition 6.1.2: Exact Error Coordinate Distribution pStar
-- ---------------------------------------------------------------------------

/-- Exact probability `p⋆ = P(e'_k = 1)` (HQC Spec Prop. 6.1.2, Eq. 2). -/
def pStar (n w wr we : ℕ) : ℚ :=
  let pt := pTilde n w wr
  let q := (we : ℚ) / (n : ℚ)
  2 * pt * (1 - pt) * (1 - q) + ((1 - pt) ^ 2 + pt ^ 2) * q

/-- Exact probability `P(e'_k = 0)` (HQC Spec Prop. 6.1.2, Eq. 2). -/
def pStarZero (n w wr we : ℕ) : ℚ :=
  let pt := pTilde n w wr
  let q := (we : ℚ) / (n : ℚ)
  ((1 - pt) ^ 2 + pt ^ 2) * (1 - q) + 2 * pt * (1 - pt) * q

/-- Proposition 6.1.2 normalization: `P(e'_k = 1) + P(e'_k = 0) = 1`. -/
theorem prop_6_1_2_sum_one (n w wr we : ℕ) :
    pStar n w wr we + pStarZero n w wr we = 1 := by
  unfold pStar pStarZero
  ring

theorem pStar_nonneg (n w wr we : ℕ) (hw : w ≤ n) (hwe : we ≤ n) :
    0 ≤ pStar n w wr we := by
  unfold pStar
  have hpt0 : 0 ≤ pTilde n w wr := pTilde_nonneg n w wr
  have hpt1 : pTilde n w wr ≤ 1 := pTilde_le_one n w wr hw
  have hq0 : (0 : ℚ) ≤ (we : ℚ) / (n : ℚ) := by positivity
  have hq1 : (we : ℚ) / (n : ℚ) ≤ 1 := by
    by_cases hn : (n : ℚ) = 0
    · simp [hn]
    · have hpos : (0 : ℚ) < (n : ℚ) := lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm hn)
      exact (div_le_one hpos).mpr (by exact_mod_cast hwe)
  have h1 : 0 ≤ 2 * pTilde n w wr * (1 - pTilde n w wr) := by nlinarith
  have h2 : 0 ≤ (1 - pTilde n w wr) ^ 2 + (pTilde n w wr) ^ 2 := by nlinarith
  nlinarith

theorem pStar_le_one (n w wr we : ℕ) (hw : w ≤ n) (hwe : we ≤ n) :
    pStar n w wr we ≤ 1 := by
  have hzero_nonneg : 0 ≤ pStarZero n w wr we := by
    unfold pStarZero
    have hpt0 : 0 ≤ pTilde n w wr := pTilde_nonneg n w wr
    have hpt1 : pTilde n w wr ≤ 1 := pTilde_le_one n w wr hw
    have hq0 : (0 : ℚ) ≤ (we : ℚ) / (n : ℚ) := by positivity
    have hq1 : (we : ℚ) / (n : ℚ) ≤ 1 := by
      by_cases hn : (n : ℚ) = 0
      · simp [hn]
      · have hpos : (0 : ℚ) < (n : ℚ) := lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm hn)
        exact (div_le_one hpos).mpr (by exact_mod_cast hwe)
    have h1 : 0 ≤ 2 * pTilde n w wr * (1 - pTilde n w wr) := by nlinarith
    have h2 : 0 ≤ (1 - pTilde n w wr) ^ 2 + (pTilde n w wr) ^ 2 := by nlinarith
    nlinarith
  have hsum := prop_6_1_2_sum_one n w wr we
  linarith

-- ---------------------------------------------------------------------------
-- 3. Proposition 6.1.3: Simple RM Union Bound
-- ---------------------------------------------------------------------------

/-- Simple duplicated Reed-Muller DFR upper bound `p_i = 255 ∑_{j=d_i/2}^{d_i} C(d_i, j) p^j (1-p)^{d_i-j}`
(HQC Spec Prop. 6.1.3). -/
def rmSimpleBound (di : ℕ) (p : ℚ) : ℚ :=
  255 * ∑ j ∈ Finset.Icc (di / 2) di, (Nat.choose di j : ℚ) * p ^ j * (1 - p) ^ (di - j)

theorem prop_6_1_3_nonneg (di : ℕ) (p : ℚ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    0 ≤ rmSimpleBound di p := by
  unfold rmSimpleBound
  refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun j _ => ?_)
  have hq : 0 ≤ 1 - p := by linarith
  positivity

-- ---------------------------------------------------------------------------
-- 4. Proposition 6.1.4: Exact Vandermonde Absorption Inequality (Spec p. 53)
-- ---------------------------------------------------------------------------

/-- `S_- = ∑_{j < h} C(2h, j) * C(2h, ω - j)` where `d_i = 2h`. -/
def sMinus (h w : ℕ) : ℕ :=
  ∑ j ∈ Finset.range h, Nat.choose (2 * h) j * Nat.choose (2 * h) (w - j)

/-- Middle term `C(2h, h) * C(2h, ω - h)`. -/
def sMid (h w : ℕ) : ℕ :=
  Nat.choose (2 * h) h * Nat.choose (2 * h) (w - h)

/-- `S_+ = ∑_{h < j ≤ 2h} C(2h, j) * C(2h, ω - j)` where `d_i = 2h`. -/
def sPlus (h w : ℕ) : ℕ :=
  ∑ j ∈ Finset.Icc (h + 1) (2 * h), Nat.choose (2 * h) j * Nat.choose (2 * h) (w - j)

/-- Vandermonde split for `ω ≥ 2h`: `C(4h, ω) = S_- + C(2h, h) C(2h, ω - h) + S_+`. -/
theorem vandermonde_split (h w : ℕ) (hw : 2 * h ≤ w) :
    Nat.choose (4 * h) w = sMinus h w + sMid h w + sPlus h w := by
  have hv := Nat.add_choose_eq (2 * h) (2 * h) w
  have h4 : 2 * h + 2 * h = 4 * h := by omega
  rw [h4] at hv
  rw [hv, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => Nat.choose (2 * h) i * Nat.choose (2 * h) j) w]
  have heq_range :
      ∑ k ∈ Finset.range (w + 1), Nat.choose (2 * h) k * Nat.choose (2 * h) (w - k) =
      ∑ k ∈ Finset.range (2 * h + 1), Nat.choose (2 * h) k * Nat.choose (2 * h) (w - k) := by
    symm
    refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hw)) ?_
    intro k hk hnot
    have hgt : 2 * h < k := by
      by_contra hle'
      exact hnot (Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_of_not_lt hle')))
    simp [Nat.choose_eq_zero_of_lt hgt]
  rw [heq_range]
  unfold sMinus sMid sPlus
  have hsplit1 : Finset.range (2 * h + 1) = Finset.range (h + 1) ∪ Finset.Icc (h + 1) (2 * h) := by
    ext k; simp; omega
  have hdisj1 : Disjoint (Finset.range (h + 1)) (Finset.Icc (h + 1) (2 * h)) := by
    rw [Finset.disjoint_left]; intro k hk1 hk2; simp at hk1 hk2; omega
  rw [hsplit1, Finset.sum_union hdisj1, Finset.sum_range_succ]

/-- Injection `j ↦ w - j` sends `{j < h}` into `{h + 1 ≤ j' ≤ 2h}` when `2h ≤ w`,
giving `S_- ≤ S_+` (HQC Spec p. 53). -/
theorem s_minus_le_s_plus (h w : ℕ) (hw : 2 * h ≤ w) :
    sMinus h w ≤ sPlus h w := by
  unfold sMinus sPlus
  let f : ℕ → ℕ := fun j => Nat.choose (2 * h) j * Nat.choose (2 * h) (w - j)
  change ∑ j ∈ Finset.range h, f j ≤ ∑ j ∈ Finset.Icc (h + 1) (2 * h), f j
  have hfilt : ∑ j ∈ Finset.range h, f j =
      ∑ j ∈ (Finset.range h).filter (fun j => w - j ≤ 2 * h), f j := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) ?_
    intro j hj hnot
    simp only [Finset.mem_filter, hj, true_and, not_le] at hnot
    dsimp [f]
    simp [Nat.choose_eq_zero_of_lt hnot]
  rw [hfilt]
  have himg : ∑ j ∈ (Finset.range h).filter (fun j => w - j ≤ 2 * h), f j =
      ∑ j' ∈ ((Finset.range h).filter (fun j => w - j ≤ 2 * h)).image (fun j => w - j), f j' := by
    rw [Finset.sum_image]
    · refine Finset.sum_congr rfl fun j hj => ?_
      have hjlt : j < h := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
      dsimp [f]
      have hsub : w - (w - j) = j := by omega
      rw [hsub, mul_comm]
    · intro a ha b hb hab
      dsimp at hab
      have ha' : a < h := Finset.mem_range.mp (Finset.mem_filter.mp ha).1
      have hb' : b < h := Finset.mem_range.mp (Finset.mem_filter.mp hb).1
      omega
  rw [himg]
  refine Finset.sum_le_sum_of_subset ?_
  intro j' hj'
  rcases Finset.mem_image.mp hj' with ⟨j, hj, rfl⟩
  have hj1 : j < h := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
  have hj2 : w - j ≤ 2 * h := (Finset.mem_filter.mp hj).2
  exact Finset.mem_Icc.mpr ⟨by omega, hj2⟩

/-- **Proposition 6.1.4 Vandermonde Absorption Inequality (HQC Spec p. 53)**:
For any even inner distance `d_i = 2h` and any error weight `ω ≥ d_i`,
`2 * C(2*d_i, ω) ≤ 255 * C(d_i, d_i/2) * C(d_i, ω - d_i/2) + 510 * S_+`,
i.e. `(255/2) * C(d_i, d_i/2) * C(d_i, ω - d_i/2) + 255 * S_+ ≥ C(2*d_i, ω)`. -/
theorem prop_6_1_4_vandermonde_absorption (h w : ℕ) (hw : 2 * h ≤ w) :
    2 * Nat.choose (4 * h) w ≤ 255 * sMid h w + 510 * sPlus h w := by
  have hv := vandermonde_split h w hw
  have hs := s_minus_le_s_plus h w hw
  omega

-- ---------------------------------------------------------------------------
-- 5. Theorem 6.1: Exact Algebraic Proof of Binomial Tail Monotonicity
-- ---------------------------------------------------------------------------

/-- Binomial tail probability `∑_{l = k}^{n} C(n, l) p^l (1 - p)^{n - l}`. -/
def binomTail (n k : ℕ) (p : ℚ) : ℚ :=
  ∑ l ∈ Finset.range (n + 1), if k ≤ l then (Nat.choose n l : ℚ) * p ^ l * (1 - p) ^ (n - l) else 0

/-- Concatenated code DFR upper bound under Model 1 (HQC Spec Theorem 6.1). -/
def concatDfr (n1 t1 : ℕ) (pi : ℚ) : ℚ :=
  binomTail n1 (t1 + 1) pi

private lemma binomTail_zero (n : ℕ) (p : ℚ) : binomTail n 0 p = 1 := by
  unfold binomTail
  simp only [Nat.zero_le, ↓reduceIte]
  calc
    ∑ l ∈ Finset.range (n + 1), (Nat.choose n l : ℚ) * p ^ l * (1 - p) ^ (n - l)
      = ∑ l ∈ Finset.range (n + 1), p ^ l * (1 - p) ^ (n - l) * (Nat.choose n l : ℚ) := by
          refine Finset.sum_congr rfl fun l _ => by ring
    _ = (p + (1 - p)) ^ n := (add_pow p (1 - p) n).symm
    _ = 1 := by rw [show p + (1 - p) = 1 by ring, one_pow]

private lemma binomTail_antitone_succ (n k : ℕ) (p : ℚ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    binomTail n (k + 1) p ≤ binomTail n k p := by
  unfold binomTail
  refine Finset.sum_le_sum fun l _ => ?_
  by_cases h1 : k + 1 ≤ l
  · have h2 : k ≤ l := by omega
    simp [h1, h2]
  · by_cases h2 : k ≤ l
    · simp only [h1, ↓reduceIte, h2]
      have hq : 0 ≤ 1 - p := by linarith
      positivity
    · simp [h1, h2]

private lemma binomTail_succ_succ (n k : ℕ) (p : ℚ) :
    binomTail (n + 1) (k + 1) p = p * binomTail n k p + (1 - p) * binomTail n (k + 1) p := by
  unfold binomTail
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  rw [Finset.sum_range_succ']
  simp only [Nat.not_add_one_le_zero, ↓reduceIte, add_zero]
  -- Now LHS sums over `l ∈ range (n + 1)` with index `l + 1`
  have hsplit :
      ∑ l ∈ Finset.range (n + 1),
        (if k + 1 ≤ l + 1 then (Nat.choose (n + 1) (l + 1) : ℚ) * p ^ (l + 1) * (1 - p) ^ (n + 1 - (l + 1)) else 0) =
      (∑ l ∈ Finset.range (n + 1),
        if k ≤ l then (Nat.choose n l : ℚ) * p ^ (l + 1) * (1 - p) ^ (n - l) else 0) +
      (∑ l ∈ Finset.range (n + 1),
        if k ≤ l then (Nat.choose n (l + 1) : ℚ) * p ^ (l + 1) * (1 - p) ^ (n - l) else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    have hiff : k + 1 ≤ l + 1 ↔ k ≤ l := Nat.succ_le_succ_iff
    simp only [hiff, Nat.succ_sub_succ_eq_sub, Nat.choose_succ_succ]
    split_ifs
    · push_cast; ring
    · simp
  rw [hsplit]
  have hterm1 :
      (∑ l ∈ Finset.range (n + 1),
        if k ≤ l then (Nat.choose n l : ℚ) * p ^ (l + 1) * (1 - p) ^ (n - l) else 0) =
      ∑ l ∈ Finset.range (n + 1),
        p * (if k ≤ l then (Nat.choose n l : ℚ) * p ^ l * (1 - p) ^ (n - l) else 0) := by
    refine Finset.sum_congr rfl fun l _ => ?_
    split_ifs <;> ring
  have hterm2 :
      (∑ l ∈ Finset.range (n + 1),
        if k ≤ l then (Nat.choose n (l + 1) : ℚ) * p ^ (l + 1) * (1 - p) ^ (n - l) else 0) =
      ∑ l ∈ Finset.range (n + 1),
        (1 - p) * (if k + 1 ≤ l then (Nat.choose n l : ℚ) * p ^ l * (1 - p) ^ (n - l) else 0) := by
    rw [Finset.sum_range_succ, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self n)]
    simp only [Nat.cast_zero, zero_mul, ite_self, add_zero]
    symm
    rw [Finset.sum_range_succ']
    simp only [Nat.not_add_one_le_zero, ↓reduceIte, mul_zero, add_zero]
    refine Finset.sum_congr rfl fun l hl => ?_
    have hlt : l < n := Finset.mem_range.mp hl
    have hiff : k + 1 ≤ l + 1 ↔ k ≤ l := Nat.succ_le_succ_iff
    simp only [hiff]
    split_ifs
    · have hsub : n - l = (n - (l + 1)) + 1 := by omega
      rw [hsub, pow_succ]
      ring
    · ring
  rw [hterm1, hterm2, ← Finset.sum_add_distrib]

/-- **Theorem 6.1 Monotonicity (HQC Spec p. 54)**:
The binomial tail `concatDfr n1 t1 pi = binomTail n1 (t1 + 1) pi` is monotone non-decreasing
in `pi ∈ [0, 1]`. -/
theorem theorem_6_1_binomial_tail_mono (n k : ℕ) {p1 p2 : ℚ}
    (hp1_0 : 0 ≤ p1) (hp12 : p1 ≤ p2) (hp2_1 : p2 ≤ 1) :
    binomTail n k p1 ≤ binomTail n k p2 := by
  induction n generalizing k with
  | zero =>
    unfold binomTail
    cases k with
    | zero => simp
    | succ k' => simp
  | succ n ih =>
    cases k with
    | zero => rw [binomTail_zero, binomTail_zero]
    | succ k' =>
      rw [binomTail_succ_succ, binomTail_succ_succ]
      have h1 : binomTail n k' p1 ≤ binomTail n k' p2 := ih k'
      have h2 : binomTail n (k' + 1) p1 ≤ binomTail n (k' + 1) p2 := ih (k' + 1)
      have h3 : binomTail n (k' + 1) p2 ≤ binomTail n k' p2 :=
        binomTail_antitone_succ n k' p2 (le_trans hp1_0 hp12) hp2_1
      have h1mp1 : 0 ≤ 1 - p1 := by linarith
      nlinarith

end HqcDfr
