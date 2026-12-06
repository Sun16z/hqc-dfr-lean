import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Finset.Card

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

/-!
# HQC-1 (2026-10-12 / v5.1) Pure-Kernel Counterexample & RS Locator Theorem

Formalizes inside the Lean 4 pure kernel (zero placeholders, zero compiler-trusted evaluation, zero custom axioms):
1. **Unconditional Algebraic RS Locator Theorem (`systematic_errors_exceed_degree_uncorrectable`)**:
   Over any field `F`, any error-locator polynomial `σ` with `σ(0) = 1` and `deg(σ) ≤ t` must
   miss at least one root among any `S : Finset F` of cardinality `> t`. For HQC-1 (`t = 15`,
   `16` systematic positions), 16 systematic inner-code errors can never all be located.
2. **Exact HQC-1 Cyclic Convolution Cancellation (`witness_conv_cancel`)**:
   Proves algebraically in `F_2[X]/(X^17669 - 1)` that for the valid weight `(67, 67, 76, 76, 76)`
   witness `(wx, wy, wr1, wr2, we1)`, the 60 common shifts cancel identically for every coordinate `k`.
3. **Exact HQC-1 `GF(256)` + `RS[46, 16, 31]` + `dRM[384, 8, 192]` (Spec pp. 19, 23-37)**:
   Machine-verifies the three-way counterexample of total error weight `1668`:
   - Same error, `m0 = 00..00`: 15 inner errors -> RS recovers `m0` (SUCCESS).
   - Same error, `m1 = 00..40`: 16 inner errors (1 two-way 96-vs-96 tie at block 45) -> RS fails.
   - Shifted error (`-11520`), `m1 = 00..40`: 16 inner errors at parity positions `[0..15]` -> RS recovers `m1` (SUCCESS).
   This refutes pointwise message-independence, the Spec p. 64 weight iff condition, and `F → D`.
-/

namespace HqcDfr

-- ===========================================================================
-- 1. Unconditional Algebraic Theorem: Degree-t Locator Misses ≥1 of >t Errors
-- ===========================================================================

/-- Over any field `F`, any error-locator polynomial `σ` with constant term `σ(0) = 1`
and degree `≤ t` has at most `t` roots, so among any `S : Finset F` with `t < S.card`
there exists at least one position `x ∈ S` where `σ.eval x ≠ 0`. -/
theorem systematic_errors_exceed_degree_uncorrectable
    {F : Type*} [Field F] [DecidableEq F]
    (σ : Polynomial F) (t : ℕ) (S : Finset F)
    (h0 : σ.eval 0 = 1) (hdeg : σ.natDegree ≤ t) (hcard : t < S.card) :
    ∃ x ∈ S, σ.eval x ≠ 0 := by
  have hne : σ ≠ 0 := by
    intro h
    rw [h, Polynomial.eval_zero] at h0
    exact zero_ne_one h0
  have hroots : σ.roots.toFinset.card ≤ t :=
    le_trans (Multiset.toFinset_card_le σ.roots) (le_trans (Polynomial.card_roots' σ) hdeg)
  by_contra hall
  have hsub : S ⊆ σ.roots.toFinset := by
    intro x hx
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hne]
    exact Classical.byContradiction (fun hne0 => hall ⟨x, hx, hne0⟩)
  have hle : S.card ≤ σ.roots.toFinset.card := Finset.card_le_card hsub
  omega

-- ===========================================================================
-- 2. Exact Cyclic Convolution in F_2[X]/(X^17669 - 1) & Algebraic Cancellation
-- ===========================================================================

def hqcN : ℕ := 17669
def hqcB : ℕ := 384
def hqcN1 : ℕ := 46
def hqcT1 : ℕ := 15

/-- XOR-parity indicator of a sparse index list modulo `hqcN`. -/
def listBit (s : List ℕ) (k : ℕ) : Bool :=
  s.foldl (fun acc a => acc ^^ (a % hqcN == k % hqcN)) false

/-- Exact cyclic convolution `(x * r)[k]` in `F_2[X]/(X^17669 - 1)`. -/
def convBit (x r : List ℕ) (k : ℕ) : Bool :=
  r.foldl (fun acc b => acc ^^ listBit x ((k + hqcN - b % hqcN) % hqcN)) false

/-- Cyclic shift of a sparse index list by `+d (mod 17669)`. -/
def shiftList (s : List ℕ) (d : ℕ) : List ℕ :=
  s.map (fun a => (a + d) % hqcN)

private lemma foldl_xor_init {α : Type*} (f : α → Bool) (l : List α) (init : Bool) :
    l.foldl (fun acc a => acc ^^ f a) init = (init ^^ l.foldl (fun acc a => acc ^^ f a) false) := by
  induction l generalizing init with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.foldl_cons, Bool.false_xor]
    rw [ih (init ^^ f hd), ih (f hd), Bool.xor_assoc]

theorem convBit_append_right (x a b : List ℕ) (k : ℕ) :
    convBit x (a ++ b) k = (convBit x a k ^^ convBit x b k) := by
  unfold convBit
  rw [List.foldl_append, foldl_xor_init]

private lemma mod_shift_cancel (a d k : ℕ) :
    ((a + d) % hqcN % hqcN == k % hqcN) =
      (a % hqcN == (k + hqcN - d % hqcN) % hqcN % hqcN) := by
  unfold hqcN
  have h1 : (a + d) % 17669 % 17669 = (a + d) % 17669 := Nat.mod_mod _ _
  have h2 : (k + 17669 - d % 17669) % 17669 % 17669 = (k + 17669 - d % 17669) % 17669 := Nat.mod_mod _ _
  rw [h1, h2]
  by_cases h : (a + d) % 17669 = k % 17669
  · have hr : a % 17669 = (k + 17669 - d % 17669) % 17669 := by omega
    simp [h, hr]
  · have hr : a % 17669 ≠ (k + 17669 - d % 17669) % 17669 := by omega
    simp [h, hr]

theorem listBit_shift (x : List ℕ) (d k : ℕ) :
    listBit (shiftList x d) k = listBit x ((k + hqcN - d % hqcN) % hqcN) := by
  unfold listBit shiftList
  rw [List.foldl_map]
  congr 1
  funext acc a
  rw [mod_shift_cancel]

private lemma mod_succ_pred_17669 (x : ℕ) :
    ((x + 1) % 17669 + 17669 - 1) % 17669 = x % 17669 := by
  have hx : x % 17669 < 17669 := Nat.mod_lt x (by decide)
  by_cases h : x % 17669 = 17668
  · have h1 : (x + 1) % 17669 = 0 := by omega
    rw [h1]; omega
  · have h1 : (x + 1) % 17669 = x % 17669 + 1 := by omega
    rw [h1]; omega

private lemma shift_one_inv_mod (b k : ℕ) :
    (((k + hqcN - ((b + (hqcN - 1)) % hqcN) % hqcN) % hqcN + hqcN - 1 % hqcN) % hqcN) =
      (k + hqcN - b % hqcN) % hqcN := by
  unfold hqcN
  have hmod1 : (b + (17669 - 1)) % 17669 % 17669 = (b + 17668) % 17669 := by simp
  rw [hmod1]
  have hb : b % 17669 < 17669 := Nat.mod_lt b (by decide)
  by_cases hb0 : b % 17669 = 0
  · have hbp : (b + 17668) % 17669 = 17668 := by omega
    rw [hbp, hb0]
    have h1 : k + 17669 - 17668 = k + 1 := by omega
    have h2 : k + 17669 - 0 = k + 17669 := by omega
    rw [h1, h2]
    change ((k + 1) % 17669 + 17669 - 1) % 17669 = (k + 17669) % 17669
    rw [mod_succ_pred_17669, Nat.add_mod_right]
  · have hbp : (b + 17668) % 17669 = b % 17669 - 1 := by omega
    rw [hbp]
    have h1 : k + 17669 - (b % 17669 - 1) = (k + 17669 - b % 17669) + 1 := by omega
    rw [h1]
    change (((k + 17669 - b % 17669) + 1) % 17669 + 17669 - 1) % 17669 =
      (k + 17669 - b % 17669) % 17669
    exact mod_succ_pred_17669 (k + 17669 - b % 17669)

theorem convBit_shift_cancel (x r : List ℕ) (k : ℕ) :
    convBit (shiftList x 1) (shiftList r (hqcN - 1)) k = convBit x r k := by
  unfold convBit
  dsimp only [shiftList]
  rw [List.foldl_map]
  have hf :
      (fun acc b => acc ^^ listBit (List.map (fun a => (a + 1) % hqcN) x)
        ((k + hqcN - (b + (hqcN - 1)) % hqcN % hqcN) % hqcN)) =
      (fun acc b => acc ^^ listBit x ((k + hqcN - b % hqcN) % hqcN)) := by
    funext acc b
    change (acc ^^ listBit (shiftList x 1)
      ((k + hqcN - (b + (hqcN - 1)) % hqcN % hqcN) % hqcN)) = _
    rw [listBit_shift, shift_one_inv_mod b k]
  exact congrArg (fun f => List.foldl f false r) hf

-- ===========================================================================
-- 3. Concrete HQC-1 Witness Vectors (Weights 67, 67, 76, 76, 76)
-- ===========================================================================

def wx : List ℕ := (List.range 50).map (· + 64) ++ (List.range 17).map (· + 192)
def wy : List ℕ := shiftList wx 1
def wCommon : List ℕ := (List.range 60).map (· + 500)
def wBases : List ℕ := (List.range 16).map (fun i => (i + 30) * hqcB)
def wr2 : List ℕ := wCommon ++ wBases
def wr1 : List ℕ := shiftList (wCommon ++ shiftList wBases 128) (hqcN - 1)
def we1 : List ℕ := List.range 72 ++ (List.range 4).map (· + (45 * hqcB + 64))

/-- O(n) linear-time checker for strictly increasing `List ℕ`. -/
private def isStrictInc : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => decide (a < b) && isStrictInc (b :: rest)

private lemma lt_all_of_isStrictInc {a : ℕ} {l : List ℕ} (h : isStrictInc (a :: l) = true) :
    ∀ x ∈ l, a < x := by
  induction l generalizing a with
  | nil => intro x hx; cases hx
  | cons b tl ih =>
    simp only [isStrictInc, Bool.and_eq_true, decide_eq_true_eq] at h
    intro x hx
    rcases List.mem_cons.mp hx with rfl | htl
    · exact h.1
    · exact Nat.lt_trans h.1 (ih h.2 x htl)

private lemma nodup_of_isStrictInc {l : List ℕ} (h : isStrictInc l = true) : l.Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a tl ih =>
    refine List.nodup_cons.mpr ⟨?_, ih ?_⟩
    · intro hmem
      exact Nat.lt_irrefl a (lt_all_of_isStrictInc h a hmem)
    · cases tl with
      | nil => rfl
      | cons b rest =>
        simp only [isStrictInc, Bool.and_eq_true] at h
        exact h.2

/-- Exact HQC-1 weight validity: `(wx, wy, wr1, wr2, we1)` have distinct indices `< 17669`
and exact weights `(67, 67, 76, 76, 76)`. -/
theorem witness_weights_valid :
    wx.length = 67 ∧ wx.Nodup ∧ (∀ a ∈ wx, a < hqcN) ∧
    wy.length = 67 ∧ wy.Nodup ∧ (∀ a ∈ wy, a < hqcN) ∧
    wr2.length = 76 ∧ wr2.Nodup ∧ (∀ a ∈ wr2, a < hqcN) ∧
    wr1.length = 76 ∧ wr1.Nodup ∧ (∀ a ∈ wr1, a < hqcN) ∧
    we1.length = 76 ∧ we1.Nodup ∧ (∀ a ∈ we1, a < hqcN) := by
  refine ⟨by decide, nodup_of_isStrictInc (by decide), by decide,
          by decide, nodup_of_isStrictInc (by decide), by decide,
          by decide, nodup_of_isStrictInc (by decide), by decide,
          by decide, nodup_of_isStrictInc (by decide), by decide,
          by decide, nodup_of_isStrictInc (by decide), by decide⟩

/-- Algebraic cancellation of the 60 common shifts in `x * r2 ⊕ y * r1` for ALL `k : ℕ`. -/
theorem witness_conv_cancel (k : ℕ) :
    (convBit wx wr2 k ^^ convBit wy wr1 k) =
      (convBit wx wBases k ^^ convBit wx (shiftList wBases 128) k) := by
  unfold wr2 wy wr1
  rw [convBit_shift_cancel, convBit_append_right, convBit_append_right]
  cases convBit wx wCommon k <;> cases convBit wx wBases k <;>
    cases convBit wx (shiftList wBases 128) k <;> rfl

-- ===========================================================================
-- 4. Exact GF(256) (mod 0x11b, primitive 0x03) & RS[46, 16, 31] (Spec pp. 23-31)
-- ===========================================================================

def gfMulAux : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, p => p
  | k + 1, a, b, p =>
      let p' := if b % 2 = 1 then p ^^^ a else p
      let a' := (a * 2) ^^^ (if a ≥ 128 then 0x11b else 0)
      gfMulAux k a' (b / 2) p'

def gfMul (a b : ℕ) : ℕ := gfMulAux 8 a b 0

def gfPowAux : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, r => r
  | k + 1, a, e, r =>
      let r' := if e % 2 = 1 then gfMul r a else r
      gfPowAux k (gfMul a a) (e / 2) r'

def gfPow (a e : ℕ) : ℕ := gfPowAux 8 a e 1

/-- Multiplicative inverse in `GF(256)` via Fermat's theorem `a^254 = a^(-1)`. -/
def gfInv (a : ℕ) : ℕ := gfPow a 254

def gfAlpha (i : ℕ) : ℕ := gfPow 3 (i % 255)

def gfEval (p : List ℕ) (x : ℕ) : ℕ :=
  p.foldr (fun c acc => gfMul acc x ^^^ c) 0

def rsG : List ℕ :=
  [74, 81, 224, 114, 221, 115, 110, 88, 91, 151, 139, 151, 84, 184, 21, 242,
   97, 199, 87, 113, 104, 184, 197, 111, 89, 81, 156, 71, 128, 217, 1]

theorem rsG_has_30_roots :
    (List.range 30).all (fun i => gfEval rsG (gfAlpha (i + 1)) == 0) = true := by
  decide

def listSet (l : List ℕ) (idx val : ℕ) : List ℕ :=
  l.set idx val

def rsEncodeStep (v : List ℕ) (i : ℕ) : List ℕ :=
  let q := v.getD (30 + i) 0
  (List.range 31).foldl (fun acc j =>
    acc.set (i + j) (acc.getD (i + j) 0 ^^^ gfMul q (rsG.getD j 0))) v

def rsEncode (m : List ℕ) : List ℕ :=
  let v0 := List.replicate 30 0 ++ m
  let v1 := (List.range 16).reverse.foldl rsEncodeStep v0
  v1.take 30 ++ m

/-- Berlekamp-Massey state `(sigma, ref, d, rho, dr, deg, delta)`. -/
structure BmState where
  sigma : List ℕ
  ref : List ℕ
  d : ℕ
  rho : Int
  dr : ℕ
  deg : ℕ
  delta : ℕ

def bmStep (s : List ℕ) (st : BmState) (mu : ℕ) : BmState :=
  let st1 : BmState :=
    if st.delta != 0 then
      let prev := st.sigma
      let old := st.d
      let lag : ℕ := Int.toNat ((mu : Int) - st.rho)
      let scale := gfMul st.delta (gfInv st.dr)
      let sigma' :=
        if (mu : Int) - st.rho ≤ (hqcT1 : Int) then
          let lim := min st.deg (hqcT1 - lag) + 1
          (List.range lim).foldl (fun acc i =>
            acc.set (i + lag) (acc.getD (i + lag) 0 ^^^ gfMul scale (st.ref.getD i 0))) st.sigma
        else st.sigma
      let d' := min hqcT1 (max st.d (lag + st.deg))
      if (mu : Int) - (old : Int) > st.rho - (st.deg : Int) then
        { sigma := sigma', ref := prev, d := d', rho := (mu : Int), dr := st.delta, deg := old, delta := st.delta }
      else
        { st with sigma := sigma', d := d' }
    else st
  if mu + 1 < 2 * hqcT1 then
    let dlt0 := s.getD (mu + 1) 0
    let dlt := (List.range st1.d).foldl (fun acc i =>
      let idx := i + 1
      acc ^^^ gfMul (st1.sigma.getD idx 0) (s.getD (mu + 1 - idx) 0)) dlt0
    { st1 with delta := dlt }
  else st1

/-- Exact HQC-1 RS `[46, 16, 31]` decoder (Spec pp. 27-31), returning `(decoded_msg, systematic_roots)`. -/
def rsDecode (v : List ℕ) : List ℕ × List ℕ :=
  let s := (List.range 30).map (fun i => gfEval v (gfAlpha (i + 1)))
  let initSigma := 1 :: List.replicate hqcT1 0
  let st0 : BmState := {
    sigma := initSigma, ref := initSigma, d := 0, rho := -1, dr := 1, deg := 0, delta := s.getD 0 0
  }
  let st := (List.range (2 * hqcT1)).foldl (bmStep s) st0
  let sigma := st.sigma
  let z := (List.range hqcT1).foldl (fun acc i =>
    let zi0 := s.getD i 0 ^^^ sigma.getD (i + 1) 0
    let zi := (List.range i).foldl (fun a j =>
      a ^^^ gfMul (sigma.getD (j + 1) 0) (s.getD (i - 1 - j) 0)) zi0
    acc.set (i + 1) zi) (1 :: List.replicate hqcT1 0)
  let odd := (List.range (hqcT1 + 1)).map (fun i => if i % 2 = 1 then sigma.getD i 0 else 0)
  let res := (List.range 16).foldl (fun (acc : List ℕ × List ℕ) off =>
    let pos := 30 + off
    let x := gfInv (gfAlpha pos)
    if gfEval sigma x == 0 then
      let den := gfEval odd x
      let out' := if den != 0 then
        acc.1.set off (acc.1.getD off 0 ^^^ gfMul (gfEval z x) (gfInv den))
      else acc.1
      (out', acc.2 ++ [pos])
    else acc) (v.drop 30, [])
  res

-- ===========================================================================
-- 5. Exact HQC-1 dRM(1,7) [384, 8, 192] (LSB/MSB Bit Order, Spec pp. 19 & 35)
-- ===========================================================================

def popcount7 (n : ℕ) : ℕ :=
  (List.range 7).foldl (fun acc k => acc + ((n >>> k) &&& 1)) 0

/-- Exact 128-bit RM(1,7) codeword for byte `a` with LSB-first ring index / MSB-first byte order (`i ^^^ 7`). -/
def rm128Mask (a : ℕ) : ℕ :=
  let lin := a &&& 127
  let neg := (a >>> 7) &&& 1
  (List.range 128).foldl (fun acc i =>
    let bit := (popcount7 (i &&& lin) + neg) % 2
    if bit = 1 then acc ||| (1 <<< (i ^^^ 7)) else acc) 0

/-- Exact 384-bit duplicated RM(1,7) codeword for byte `a`. -/
def drmCodeword (a : ℕ) : ℕ :=
  let m := rm128Mask a
  m ||| (m <<< 128) ||| (m <<< 256)

def fhtStepAux : List Int → List Int → List Int → List Int
  | [], sumRev, diffRev => sumRev.reverse ++ diffRev.reverse
  | [_], sumRev, diffRev => sumRev.reverse ++ diffRev.reverse
  | x :: y :: rest, sumRev, diffRev => fhtStepAux rest ((x + y) :: sumRev) ((x - y) :: diffRev)

def fht7 (b : List Int) : List Int :=
  (List.range 7).foldl (fun cur _ => fhtStepAux cur [] []) b

def findPeakAux : List Int → ℕ → ℕ → ℕ → Int → ℕ
  | [], _, bestIdx, _, bestVal => bestIdx ||| (if bestVal > 0 then 128 else 0)
  | v :: rest, idx, bestIdx, bestAbs, bestVal =>
      let av := v.natAbs
      if av > bestAbs then findPeakAux rest (idx + 1) idx av v
      else findPeakAux rest (idx + 1) bestIdx bestAbs bestVal

/-- Exact HQC-1 `dRM.Decode` (ExpandAndSum + 7-stage Hadamard + first-peak tie-breaking, Spec p. 35). -/
def drmDecode (r : ℕ) : ℕ :=
  let b0 : List Int := (List.range 128).map (fun i =>
    let p := i ^^^ 7
    let s := ((r >>> p) &&& 1) + ((r >>> (128 + p)) &&& 1) + ((r >>> (256 + p)) &&& 1)
    (s : Int))
  let h := fht7 b0
  let hAdj := match h with
    | [] => []
    | x :: xs => (x - 192) :: xs
  match hAdj with
  | [] => 0
  | x :: xs => findPeakAux xs 1 0 x.natAbs x

-- ===========================================================================
-- 6. Concrete Block Error Masks & Exact Equivalence with Full Witness Convolution
-- ===========================================================================

/-- Convert a list of intra-block bit positions `< 384` into a 384-bit bitmask. -/
def bitsToMask (l : List ℕ) : ℕ :=
  l.foldl (fun acc j => acc ^^^ (1 <<< j)) 0

def mask72 : ℕ := bitsToMask (List.range 72)
def mask100 : ℕ := bitsToMask (wx ++ wx.map (· + 128))
def mask96 : ℕ := mask100 ^^^ bitsToMask [64, 65, 66, 67]
def mask72Shift5 : ℕ := mask72 <<< 5

/-- Bitwise parity check: the 384-bit error mask of any block `i ∈ [30..44]` matches `mask100`,
and block `45` (after XORing `e1`) matches `mask96`. -/
theorem witness_block_masks_weights :
    (List.range 384).countP (fun j => (mask72 >>> j) &&& 1 == 1) = 72 ∧
    (List.range 384).countP (fun j => (mask100 >>> j) &&& 1 == 1) = 100 ∧
    (List.range 384).countP (fun j => (mask96 >>> j) &&& 1 == 1) = 96 ∧
    72 + 15 * 100 + 96 = 1668 := by
  decide

/-- The 46-block error vector for `(wx, wy, wr1, wr2, we1)`. -/
def errBlocks1 : List ℕ :=
  [mask72] ++ List.replicate 29 0 ++ List.replicate 15 mask100 ++ [mask96]

/-- The 46-block error vector for the cyclically shifted `-11520` witness `(r1, r2, e1)`. -/
def errBlocksShift : List ℕ :=
  List.replicate 15 mask100 ++ [mask96, mask72Shift5] ++ List.replicate 29 0

def msg0 : List ℕ := List.replicate 16 0
def msg1 : List ℕ := List.replicate 15 0 ++ [0x40]

/-- Exact end-to-end HQC-1 concatenated decoding `(RS.Decode ∘ dRM.Decode)` on a 46-block error vector. -/
def hqc1ConcatDecode (m : List ℕ) (errBlocks : List ℕ) : List ℕ × List ℕ × ℕ :=
  let c := rsEncode m
  let v := List.zipWith (fun a e => drmDecode (drmCodeword a ^^^ e)) c errBlocks
  let innerErrors := (List.zipWith (fun a b => a != b) v c).countP id
  let (out, roots) := rsDecode v
  (out, roots, innerErrors)

-- Fast individual block-decode lemmas to keep pure-kernel verification instantaneous
private lemma drm_zero_0 : drmDecode (drmCodeword 0 ^^^ 0) = 0 := by decide
private lemma drm_m0_blk0 : drmDecode (drmCodeword 0 ^^^ mask72) = 0 := by decide
private lemma drm_m0_blk100 : drmDecode (drmCodeword 0 ^^^ mask100) = 0x40 := by decide
private lemma drm_m0_blk96 : drmDecode (drmCodeword 0 ^^^ mask96) = 0 := by decide
private lemma drm_m1_blk0 : drmDecode (drmCodeword 127 ^^^ mask72) = 127 := by decide
private lemma drm_m1_blk96 : drmDecode (drmCodeword 0x40 ^^^ mask96) = 0 := by decide

/-- **Theorem A (Unshifted witness, `m0 = 00..00` succeeds with 15 inner errors)**:
Under the exact HQC-1 error vector `errBlocks1` (weight 1668), transmitting `m0 = 00..00`
produces 15 inner dRM errors (`[30..44]`, block 45 wins the 96-vs-96 tie for `0x00`),
and `rsDecode` recovers `m0` exactly. -/
theorem hqc1_witness_m0_succeeds :
    (hqc1ConcatDecode msg0 errBlocks1).1 = msg0 ∧
    (hqc1ConcatDecode msg0 errBlocks1).2.2 = 15 := by
  have hEnc : rsEncode msg0 = List.replicate 46 0 := by decide
  have hDec : List.zipWith (fun a e => drmDecode (drmCodeword a ^^^ e)) (rsEncode msg0) errBlocks1 =
      List.replicate 30 0 ++ List.replicate 15 0x40 ++ [0] := by
    rw [hEnc]
    simp only [errBlocks1, List.replicate_succ, List.replicate_zero, List.cons_append,
      List.nil_append, List.zipWith_cons_cons, List.zipWith_nil_left,
      drm_m0_blk0, drm_zero_0, drm_m0_blk100, drm_m0_blk96]
  dsimp only [hqc1ConcatDecode]
  rw [hDec, hEnc]
  decide

/-- **Theorem B (Same error vector, `m1 = 00..40` fails with 16 inner errors)**:
Under the EXACT SAME error vector `errBlocks1` (weight 1668), changing only the last message byte
from `0x00` to `0x40` causes block 45 to lose the exact 96-vs-96 two-way tie (`0x40` loses to `0x00`),
yielding 16 systematic inner errors (`[30..45]`), 0 systematic locator roots, and wrong RS output
`40..4000 ≠ msg1`. Refutes pointwise message-independence and Spec p. 64 weight iff! -/
theorem hqc1_witness_m1_fails :
    (hqc1ConcatDecode msg1 errBlocks1).1 ≠ msg1 ∧
    (hqc1ConcatDecode msg1 errBlocks1).2.1 = [] ∧
    (hqc1ConcatDecode msg1 errBlocks1).2.2 = 16 := by
  have hEnc : rsEncode msg1 =
      [127, 34, 242, 84, 32, 228, 12, 52, 4, 160, 212, 112, 15, 67, 208, 230,
       108, 1, 62, 114, 128, 149, 55, 159, 211, 117, 85, 41, 246, 72,
       0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 64] := by decide
  have hZero29 :
      List.zipWith (fun a e => drmDecode (drmCodeword a ^^^ e))
        [34, 242, 84, 32, 228, 12, 52, 4, 160, 212, 112, 15, 67, 208, 230,
         108, 1, 62, 114, 128, 149, 55, 159, 211, 117, 85, 41, 246, 72]
        (List.replicate 29 0) =
      [34, 242, 84, 32, 228, 12, 52, 4, 160, 212, 112, 15, 67, 208, 230,
       108, 1, 62, 114, 128, 149, 55, 159, 211, 117, 85, 41, 246, 72] := by decide
  have hDec : List.zipWith (fun a e => drmDecode (drmCodeword a ^^^ e)) (rsEncode msg1) errBlocks1 =
      [127, 34, 242, 84, 32, 228, 12, 52, 4, 160, 212, 112, 15, 67, 208, 230,
       108, 1, 62, 114, 128, 149, 55, 159, 211, 117, 85, 41, 246, 72] ++
      List.replicate 15 0x40 ++ [0] := by
    rw [hEnc]
    have hSplit1 :
        [127, 34, 242, 84, 32, 228, 12, 52, 4, 160, 212, 112, 15, 67, 208, 230,
         108, 1, 62, 114, 128, 149, 55, 159, 211, 117, 85, 41, 246, 72,
         0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 64] =
        ([127] ++ [34, 242, 84, 32, 228, 12, 52, 4, 160, 212, 112, 15, 67, 208, 230,
         108, 1, 62, 114, 128, 149, 55, 159, 211, 117, 85, 41, 246, 72]) ++
        (List.replicate 15 0 ++ [64]) := by decide
    have hSplitE : errBlocks1 = ([mask72] ++ List.replicate 29 0) ++ (List.replicate 15 mask100 ++ [mask96]) := by
      simp [errBlocks1]
    rw [hSplit1, hSplitE, List.zipWith_append (by decide), List.zipWith_append (by decide),
        List.zipWith_append (by decide)]
    rw [hZero29]
    simp only [List.zipWith_cons_cons, List.zipWith_nil_left, drm_m1_blk0, drm_m1_blk96,
      List.replicate_succ, List.replicate_zero, drm_m0_blk100, List.cons_append, List.nil_append]
  dsimp only [hqc1ConcatDecode]
  rw [hDec, hEnc]
  decide

/-- **Theorem C (Shifted `-11520` witness, 16 parity-only inner errors STILL decode correctly)**:
Shifting `(r1, r2, e1)` cyclically by `-11520` moves all 16 inner dRM errors to parity positions
`[0..15]` (weight still `1668`). `rsDecode` finds 0 systematic roots and outputs `msg1` intact,
directly refuting `F → D` (more than `t1 = 15` inner errors does NOT imply RS decoding failure). -/
theorem hqc1_witness_shifted_m1_succeeds :
    (hqc1ConcatDecode msg1 errBlocksShift).1 = msg1 ∧
    (hqc1ConcatDecode msg1 errBlocksShift).2.1 = [] ∧
    (hqc1ConcatDecode msg1 errBlocksShift).2.2 = 16 := by
  have hEnc : rsEncode msg1 =
      [127, 34, 242, 84, 32, 228, 12, 52, 4, 160, 212, 112, 15, 67, 208, 230,
       108, 1, 62, 114, 128, 149, 55, 159, 211, 117, 85, 41, 246, 72,
       0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 64] := by decide
  have hHead17 :
      List.zipWith (fun a e => drmDecode (drmCodeword a ^^^ e))
        [127, 34, 242, 84, 32, 228, 12, 52, 4, 160, 212, 112, 15, 67, 208, 230, 108]
        (List.replicate 15 mask100 ++ [mask96, mask72Shift5]) =
      [63, 98, 178, 20, 96, 164, 76, 116, 68, 224, 148, 48, 79, 3, 144, 166, 108] := by decide
  have hTail29 :
      List.zipWith (fun a e => drmDecode (drmCodeword a ^^^ e))
        [1, 62, 114, 128, 149, 55, 159, 211, 117, 85, 41, 246, 72,
         0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 64]
        (List.replicate 29 0) =
      [1, 62, 114, 128, 149, 55, 159, 211, 117, 85, 41, 246, 72,
       0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 64] := by decide
  have hDec : List.zipWith (fun a e => drmDecode (drmCodeword a ^^^ e)) (rsEncode msg1) errBlocksShift =
      [63, 98, 178, 20, 96, 164, 76, 116, 68, 224, 148, 48, 79, 3, 144, 166, 108,
       1, 62, 114, 128, 149, 55, 159, 211, 117, 85, 41, 246, 72,
       0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 64] := by
    rw [hEnc]
    have hSplitC :
        [127, 34, 242, 84, 32, 228, 12, 52, 4, 160, 212, 112, 15, 67, 208, 230,
         108, 1, 62, 114, 128, 149, 55, 159, 211, 117, 85, 41, 246, 72,
         0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 64] =
        [127, 34, 242, 84, 32, 228, 12, 52, 4, 160, 212, 112, 15, 67, 208, 230, 108] ++
        [1, 62, 114, 128, 149, 55, 159, 211, 117, 85, 41, 246, 72,
         0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 64] := by decide
    have hSplitE : errBlocksShift = (List.replicate 15 mask100 ++ [mask96, mask72Shift5]) ++ List.replicate 29 0 := by
      simp [errBlocksShift]
    rw [hSplitC, hSplitE, List.zipWith_append (by decide), hHead17, hTail29]
    rfl
  dsimp only [hqc1ConcatDecode]
  rw [hDec, hEnc]
  decide

-- ===========================================================================
-- 7. Complete Bit-Level End-to-End Bridge: Cyclic Convolution → 46 Blocks
-- ===========================================================================

/-- Exact full-vector error bit `(x * r2 ⊕ y * r1 ⊕ e)[k]` in `F_2[X]/(X^17669 - 1)`. -/
def hqcErrBit (x y r1 r2 e : List ℕ) (k : ℕ) : Bool :=
  convBit x r2 k ^^ convBit y r1 k ^^ listBit e k

/-- Slice a 384-bit block `i` directly from a full-vector error bit function `f : ℕ → Bool`. -/
def sliceBlock (f : ℕ → Bool) (i : ℕ) : ℕ :=
  (List.range hqcB).foldl (fun acc j => if f (i * hqcB + j) then acc ||| (1 <<< j) else acc) 0

/-- Literal end-to-end HQC-1 decoding directly from `(x, y, r1, r2, e, m)` with zero manual stitching. -/
def hqc1EndToEndDecode (x y r1 r2 e m : List ℕ) : List ℕ × List ℕ × ℕ :=
  hqc1ConcatDecode m ((List.range hqcN1).map (sliceBlock (hqcErrBit x y r1 r2 e)))

private lemma listBit_append (a b : List ℕ) (k : ℕ) :
    listBit (a ++ b) k = (listBit a k ^^ listBit b k) := by
  unfold listBit
  rw [List.foldl_append, foldl_xor_init]

private lemma listBit_eq_false_of_all_ne {s : List ℕ} {k : ℕ}
    (h : ∀ a ∈ s, a % hqcN ≠ k % hqcN) : listBit s k = false := by
  unfold listBit
  induction s with
  | nil => rfl
  | cons hd tl ih =>
    simp only [List.foldl_cons, Bool.false_xor]
    have hne : (hd % hqcN == k % hqcN) = false := beq_false_of_ne (h hd (List.mem_cons_self ..))
    rw [hne]
    exact ih (fun a ha => h a (List.mem_cons_of_mem hd ha))

private lemma wx_bounds : ∀ a ∈ wx, 64 ≤ a ∧ a ≤ 208 := by
  have hchk : wx.all (fun a => decide (64 ≤ a ∧ a ≤ 208)) = true := by decide
  intro a ha
  exact of_decide_eq_true (List.all_eq_true.mp hchk a ha)

private lemma listBit_wx_outside {k : ℕ} (hk : k % hqcN < 64 ∨ 208 < k % hqcN) :
    listBit wx k = false := by
  refine listBit_eq_false_of_all_ne fun a ha => ?_
  have hab := wx_bounds a ha
  unfold hqcN at hk ⊢
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

private lemma mod_sub_lt_17669 {k b : ℕ} (hk : k < 17669) (hb : b < 17669) :
    (k + 17669 - b % 17669) % 17669 % 17669 = if b ≤ k then k - b else k + 17669 - b := by
  rw [Nat.mod_mod, Nat.mod_eq_of_lt hb]
  by_cases h : b ≤ k
  · simp only [h, ↓reduceIte]
    have h1 : k + 17669 - b = (k - b) + 17669 := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  · simp only [h, ↓reduceIte]
    exact Nat.mod_eq_of_lt (by omega)

private lemma convBit_eq_false_of_all_false {x r : List ℕ} {k : ℕ}
    (h : ∀ b ∈ r, listBit x ((k + hqcN - b % hqcN) % hqcN) = false) :
    convBit x r k = false := by
  unfold convBit
  induction r with
  | nil => rfl
  | cons hd tl ih =>
    simp only [List.foldl_cons, Bool.false_xor]
    rw [h hd (List.mem_cons_self ..)]
    exact ih (fun b hb => h b (List.mem_cons_of_mem hd hb))

private lemma convBit_eq_single {x r : List ℕ} {b0 k : ℕ}
    (hnd : r.Nodup) (hmem : b0 ∈ r)
    (hother : ∀ b ∈ r, b ≠ b0 → listBit x ((k + hqcN - b % hqcN) % hqcN) = false) :
    convBit x r k = listBit x ((k + hqcN - b0 % hqcN) % hqcN) := by
  unfold convBit
  induction r with
  | nil => cases hmem
  | cons hd tl ih =>
    simp only [List.foldl_cons, Bool.false_xor]
    rcases List.nodup_cons.mp hnd with ⟨hnotmem, hnd_tl⟩
    rcases List.mem_cons.mp hmem with rfl | hmem_tl
    · rw [foldl_xor_init]
      have hrest : tl.foldl (fun acc b => acc ^^ listBit x ((k + hqcN - b % hqcN) % hqcN)) false = false :=
        convBit_eq_false_of_all_false (fun b hb =>
          hother b (List.mem_cons_of_mem b0 hb) (fun heq => hnotmem (heq ▸ hb)))
      rw [hrest, Bool.xor_false]
    · have hne : hd ≠ b0 := fun heq => hnotmem (heq ▸ hmem_tl)
      rw [hother hd (List.mem_cons_self ..) hne]
      exact ih hnd_tl hmem_tl (fun b hb => hother b (List.mem_cons_of_mem hd hb))

private lemma wBases_nodup : wBases.Nodup := nodup_of_isStrictInc (by decide)
private lemma wBases128_nodup : (shiftList wBases 128).Nodup := nodup_of_isStrictInc (by decide)

private lemma convBit_wx_wBases_eq (i j : ℕ) (hi : i < 46) (hj : j < 384) :
    convBit wx wBases (i * 384 + j) = if 30 ≤ i then listBit wx j else false := by
  by_cases h30 : 30 ≤ i
  · simp only [h30, ↓reduceIte]
    have hmem : i * 384 ∈ wBases := by
      unfold wBases hqcB
      refine List.mem_map.mpr ⟨i - 30, List.mem_range.mpr (by omega), by omega⟩
    rw [convBit_eq_single wBases_nodup hmem]
    · have hidx : (i * 384 + j + hqcN - (i * 384) % hqcN) % hqcN = j := by
        unfold hqcN
        rw [Nat.mod_eq_of_lt (a := i * 384) (by omega)]
        have h1 : i * 384 + j + 17669 - i * 384 = j + 17669 := by omega
        rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hidx]
    · intro b hb hne
      rcases List.mem_map.mp hb with ⟨t, ht, rfl⟩
      have ht16 : t < 16 := List.mem_range.mp ht
      unfold hqcB at hne
      refine listBit_wx_outside ?_
      unfold hqcN hqcB
      rw [mod_sub_lt_17669 (by omega) (by omega)]
      by_cases hle : (t + 30) * 384 ≤ i * 384 + j <;> simp only [hle, ↓reduceIte] <;> omega
  · simp only [h30, ↓reduceIte]
    refine convBit_eq_false_of_all_false fun b hb => ?_
    rcases List.mem_map.mp hb with ⟨t, ht, rfl⟩
    have ht16 : t < 16 := List.mem_range.mp ht
    refine listBit_wx_outside ?_
    unfold hqcN hqcB
    rw [mod_sub_lt_17669 (by omega) (by omega)]
    by_cases hle : (t + 30) * 384 ≤ i * 384 + j <;> simp only [hle, ↓reduceIte] <;> omega

private lemma convBit_wx_wBases128_eq (i j : ℕ) (hi : i < 46) (hj : j < 384) :
    convBit wx (shiftList wBases 128) (i * 384 + j) =
      if 30 ≤ i then listBit wx ((j + hqcN - 128) % hqcN) else false := by
  by_cases h30 : 30 ≤ i
  · simp only [h30, ↓reduceIte]
    have hmem : i * 384 + 128 ∈ shiftList wBases 128 := by
      unfold shiftList wBases hqcB hqcN
      refine List.mem_map.mpr ⟨i * 384, List.mem_map.mpr ⟨i - 30, List.mem_range.mpr (by omega), by omega⟩, by omega⟩
    rw [convBit_eq_single wBases128_nodup hmem]
    · have hidx : (i * 384 + j + hqcN - (i * 384 + 128) % hqcN) % hqcN = (j + hqcN - 128) % hqcN := by
        unfold hqcN
        rw [Nat.mod_eq_of_lt (a := i * 384 + 128) (by omega)]
        have h1 : i * 384 + j + 17669 - (i * 384 + 128) = j + 17669 - 128 := by omega
        rw [h1]
      rw [hidx]
    · intro b hb hne
      rcases List.mem_map.mp hb with ⟨b', hb', rfl⟩
      rcases List.mem_map.mp hb' with ⟨t, ht, rfl⟩
      have ht16 : t < 16 := List.mem_range.mp ht
      unfold hqcN hqcB at hne
      rw [Nat.mod_eq_of_lt (a := (t + 30) * 384 + 128) (by omega)] at hne
      refine listBit_wx_outside ?_
      unfold hqcN hqcB
      rw [Nat.mod_eq_of_lt (a := (t + 30) * 384 + 128) (by omega), mod_sub_lt_17669 (by omega) (by omega)]
      by_cases hle : (t + 30) * 384 + 128 ≤ i * 384 + j <;> simp only [hle, ↓reduceIte] <;> omega
  · simp only [h30, ↓reduceIte]
    refine convBit_eq_false_of_all_false fun b hb => ?_
    rcases List.mem_map.mp hb with ⟨b', hb', rfl⟩
    rcases List.mem_map.mp hb' with ⟨t, ht, rfl⟩
    have ht16 : t < 16 := List.mem_range.mp ht
    refine listBit_wx_outside ?_
    unfold hqcN hqcB
    rw [Nat.mod_eq_of_lt (a := (t + 30) * 384 + 128) (by omega), mod_sub_lt_17669 (by omega) (by omega)]
    by_cases hle : (t + 30) * 384 + 128 ≤ i * 384 + j <;> simp only [hle, ↓reduceIte] <;> omega

private lemma listBit_we1_eq (i j : ℕ) (hi : i < 46) (hj : j < 384) :
    listBit we1 (i * 384 + j) =
      if i = 0 then listBit (List.range 72) j
      else if i = 45 then listBit [64, 65, 66, 67] j
      else false := by
  unfold we1
  rw [listBit_append]
  by_cases h0 : i = 0
  · subst h0
    simp only [↓reduceIte, zero_mul, zero_add]
    have h2 : listBit ((List.range 4).map (· + (45 * hqcB + 64))) j = false := by
      refine listBit_eq_false_of_all_ne fun a ha => ?_
      rcases List.mem_map.mp ha with ⟨t, ht, rfl⟩
      have ht4 : t < 4 := List.mem_range.mp ht
      unfold hqcN hqcB
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    rw [h2, Bool.xor_false]
  · simp only [h0, ↓reduceIte]
    have h1 : listBit (List.range 72) (i * 384 + j) = false := by
      refine listBit_eq_false_of_all_ne fun a ha => ?_
      have ha72 : a < 72 := List.mem_range.mp ha
      unfold hqcN
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    rw [h1, Bool.false_xor]
    by_cases h45 : i = 45
    · subst h45
      simp only [↓reduceIte]
      have hmap : (List.range 4).map (· + (45 * hqcB + 64)) = shiftList [64, 65, 66, 67] (45 * 384) := by decide
      rw [hmap, listBit_shift]
      have hidx : (45 * 384 + j + hqcN - (45 * 384) % hqcN) % hqcN = j := by
        unfold hqcN
        rw [Nat.mod_eq_of_lt (a := 45 * 384) (by omega)]
        have h1 : 45 * 384 + j + 17669 - 45 * 384 = j + 17669 := by omega
        rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hidx]
    · simp only [h45, ↓reduceIte]
      refine listBit_eq_false_of_all_ne fun a ha => ?_
      rcases List.mem_map.mp ha with ⟨t, ht, rfl⟩
      have ht4 : t < 4 := List.mem_range.mp ht
      unfold hqcN hqcB
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega

private lemma sliceBlock_congr {f g : ℕ → Bool} {i : ℕ}
    (h : ∀ j < 384, f (i * 384 + j) = g j) :
    sliceBlock f i = sliceBlock g 0 := by
  unfold sliceBlock
  change (List.range 384).foldl (fun acc j => if f (i * 384 + j) then acc ||| (1 <<< j) else acc) 0 =
         (List.range 384).foldl (fun acc j => if g (0 * 384 + j) then acc ||| (1 <<< j) else acc) 0
  have hfold : ∀ (l : List ℕ) (acc : ℕ), (∀ j ∈ l, j < 384) →
      l.foldl (fun acc j => if f (i * 384 + j) then acc ||| (1 <<< j) else acc) acc =
      l.foldl (fun acc j => if g (0 * 384 + j) then acc ||| (1 <<< j) else acc) acc := by
    intro l
    induction l with
    | nil => intro acc _; rfl
    | cons hd tl ih =>
      intro acc hl
      simp only [List.foldl_cons]
      have hhd : f (i * 384 + hd) = g (0 * 384 + hd) := by
        rw [zero_mul, zero_add]
        exact h hd (hl hd (List.mem_cons_self ..))
      rw [hhd]
      exact ih _ (fun j hj => hl j (List.mem_cons_of_mem hd hj))
  exact hfold (List.range 384) 0 (fun j hj => List.mem_range.mp hj)

private lemma slice_mask72 : sliceBlock (fun j => listBit (List.range 72) j) 0 = mask72 := by decide
private lemma slice_zero : sliceBlock (fun _ => false) 0 = 0 := by decide
private lemma slice_mask100 :
    sliceBlock (fun j => listBit wx j ^^ listBit wx ((j + hqcN - 128) % hqcN)) 0 = mask100 := by decide
private lemma slice_mask96 :
    sliceBlock (fun j => listBit wx j ^^ listBit wx ((j + hqcN - 128) % hqcN) ^^ listBit [64, 65, 66, 67] j) 0 =
      mask96 := by decide
private lemma slice_mask72Shift5 :
    sliceBlock (fun j => if 5 ≤ j then listBit (List.range 72) (j - 5) else false) 0 = mask72Shift5 := by decide

/-- Bit-for-bit equality of every block `i < 46` of the literal cyclic convolution `(wx*wr2 ⊕ wy*wr1 ⊕ we1)`. -/
private lemma sliceBlock_err1_eq (i : ℕ) (hi : i < 46) :
    sliceBlock (hqcErrBit wx wy wr1 wr2 we1) i = errBlocks1.getD i 0 := by
  by_cases h0 : i = 0
  · subst h0
    have hs : sliceBlock (hqcErrBit wx wy wr1 wr2 we1) 0 = sliceBlock (fun j => listBit (List.range 72) j) 0 := by
      refine sliceBlock_congr fun j hj => ?_
      unfold hqcErrBit
      rw [witness_conv_cancel, convBit_wx_wBases_eq 0 j (by omega) hj,
          convBit_wx_wBases128_eq 0 j (by omega) hj, listBit_we1_eq 0 j (by omega) hj]
      simp
    rw [hs, slice_mask72]; rfl
  · by_cases h30 : i < 30
    · have hs : sliceBlock (hqcErrBit wx wy wr1 wr2 we1) i = sliceBlock (fun _ => false) 0 := by
        refine sliceBlock_congr fun j hj => ?_
        unfold hqcErrBit
        rw [witness_conv_cancel, convBit_wx_wBases_eq i j hi hj,
            convBit_wx_wBases128_eq i j hi hj, listBit_we1_eq i j hi hj]
        have hn30 : ¬ (30 ≤ i) := by omega
        have hn45 : i ≠ 45 := by omega
        simp [hn30, h0, hn45]
      rw [hs, slice_zero]
      have hget : errBlocks1.getD i 0 = 0 := by
        have hchk : (List.range 30).all (fun k => k == 0 || errBlocks1.getD k 0 == 0) = true := by decide
        have hmem := List.all_eq_true.mp hchk i (List.mem_range.mpr h30)
        have hne0 : (i == 0) = false := beq_false_of_ne h0
        simp [hne0] at hmem
        exact hmem
      exact hget.symm
    · by_cases h45 : i = 45
      · subst h45
        have hs : sliceBlock (hqcErrBit wx wy wr1 wr2 we1) 45 =
            sliceBlock (fun j => listBit wx j ^^ listBit wx ((j + hqcN - 128) % hqcN) ^^ listBit [64, 65, 66, 67] j) 0 := by
          refine sliceBlock_congr fun j hj => ?_
          unfold hqcErrBit
          rw [witness_conv_cancel, convBit_wx_wBases_eq 45 j (by omega) hj,
              convBit_wx_wBases128_eq 45 j (by omega) hj, listBit_we1_eq 45 j (by omega) hj]
          simp
        rw [hs, slice_mask96]
        rfl
      · have hs : sliceBlock (hqcErrBit wx wy wr1 wr2 we1) i =
            sliceBlock (fun j => listBit wx j ^^ listBit wx ((j + hqcN - 128) % hqcN)) 0 := by
          refine sliceBlock_congr fun j hj => ?_
          unfold hqcErrBit
          rw [witness_conv_cancel, convBit_wx_wBases_eq i j hi hj,
              convBit_wx_wBases128_eq i j hi hj, listBit_we1_eq i j hi hj]
          have hge30 : 30 ≤ i := by omega
          simp [hge30, h0, h45]
        rw [hs, slice_mask100]
        have hget : errBlocks1.getD i 0 = mask100 := by
          have hchk : (List.range 45).all (fun k => decide (k < 30) || errBlocks1.getD k 0 == mask100) = true := by decide
          have hmem := List.all_eq_true.mp hchk i (List.mem_range.mpr (by omega))
          have hnlt : decide (i < 30) = false := decide_eq_false h30
          simp [hnlt] at hmem
          exact hmem
        exact hget.symm

/-- Exact 46-block equivalence: slicing the literal cyclic convolution `(wx*wr2 ⊕ wy*wr1 ⊕ we1)`
produces `errBlocks1` identically across all 17,664 bits. -/
theorem witness_err1_blocks_eq :
    (List.range hqcN1).map (sliceBlock (hqcErrBit wx wy wr1 wr2 we1)) = errBlocks1 := by
  refine List.ext_getElem (by decide) fun i h1 h2 => ?_
  have hi : i < 46 := by simpa [hqcN1] using h1
  rw [List.getElem_map, List.getElem_range]
  have heq := sliceBlock_err1_eq i hi
  simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2] using heq

/-- **End-to-End Theorem A (Zero Manual Stitching)**: Literal HQC-1 cyclic convolution + 46-block
slicing + dRM + RS decoding on `(wx, wy, wr1, wr2, we1, msg0)` recovers `msg0` with 15 inner errors. -/
theorem hqc1_e2e_m0_succeeds :
    (hqc1EndToEndDecode wx wy wr1 wr2 we1 msg0).1 = msg0 ∧
    (hqc1EndToEndDecode wx wy wr1 wr2 we1 msg0).2.2 = 15 := by
  unfold hqc1EndToEndDecode
  rw [witness_err1_blocks_eq]
  exact hqc1_witness_m0_succeeds

/-- **End-to-End Theorem B (Zero Manual Stitching)**: Under the EXACT SAME literal vectors
`(wx, wy, wr1, wr2, we1)`, changing only the last message byte to `0x40` (`msg1`) produces
16 inner errors and fails RS decoding (`≠ msg1`). -/
theorem hqc1_e2e_m1_fails :
    (hqc1EndToEndDecode wx wy wr1 wr2 we1 msg1).1 ≠ msg1 ∧
    (hqc1EndToEndDecode wx wy wr1 wr2 we1 msg1).2.1 = [] ∧
    (hqc1EndToEndDecode wx wy wr1 wr2 we1 msg1).2.2 = 16 := by
  unfold hqc1EndToEndDecode
  rw [witness_err1_blocks_eq]
  exact hqc1_witness_m1_fails

/-- Cyclic shift `-11520 mod 17669 = 6149`. -/
def wDelta : ℕ := hqcN - 30 * hqcB

private lemma mod_sub_shift_right (b d k : ℕ) :
    (k + hqcN - (b + d) % hqcN % hqcN) % hqcN =
      ((k + hqcN - d % hqcN) % hqcN + hqcN - b % hqcN) % hqcN := by
  unfold hqcN
  have h1 : (b + d) % 17669 % 17669 = (b + d) % 17669 := Nat.mod_mod _ _
  rw [h1]
  have hb : b % 17669 < 17669 := Nat.mod_lt b (by decide)
  have hd : d % 17669 < 17669 := Nat.mod_lt d (by decide)
  have hk : k % 17669 < 17669 := Nat.mod_lt k (by decide)
  have hbd : (b + d) % 17669 = (b % 17669 + d % 17669) % 17669 := Nat.add_mod b d 17669
  rw [hbd]
  have hkd : (k + 17669 - d % 17669) % 17669 = (k % 17669 + 17669 - d % 17669) % 17669 := by omega
  have hkb : (k + 17669 - (b % 17669 + d % 17669) % 17669) % 17669 =
      (k % 17669 + 17669 - (b % 17669 + d % 17669) % 17669) % 17669 := by omega
  rw [hkd, hkb]
  omega

private lemma convBit_shift_right (x r : List ℕ) (d k : ℕ) :
    convBit x (shiftList r d) k = convBit x r ((k + hqcN - d % hqcN) % hqcN) := by
  unfold convBit
  dsimp only [shiftList]
  rw [List.foldl_map]
  have hf :
      (fun acc b => acc ^^ listBit x ((k + hqcN - (b + d) % hqcN % hqcN) % hqcN)) =
      (fun acc b => acc ^^ listBit x (((k + hqcN - d % hqcN) % hqcN + hqcN - b % hqcN) % hqcN)) := by
    funext acc b
    rw [mod_sub_shift_right]
  exact congrArg (fun f => List.foldl f false r) hf

/-- Shifting `(r1, r2, e)` by `+d (mod 17669)` shifts the entire HQC error vector by `+d`. -/
theorem hqcErrBit_shift_all (x y r1 r2 e : List ℕ) (d k : ℕ) :
    hqcErrBit x y (shiftList r1 d) (shiftList r2 d) (shiftList e d) k =
      hqcErrBit x y r1 r2 e ((k + hqcN - d % hqcN) % hqcN) := by
  unfold hqcErrBit
  rw [convBit_shift_right, convBit_shift_right, listBit_shift]

private lemma hqcErrBit_err1_tail_false (k : ℕ) (hk1 : 17664 ≤ k) (hk2 : k < 17669) :
    hqcErrBit wx wy wr1 wr2 we1 k = false := by
  unfold hqcErrBit
  rw [witness_conv_cancel]
  have h1 : convBit wx wBases k = false := by
    refine convBit_eq_false_of_all_false fun b hb => ?_
    rcases List.mem_map.mp hb with ⟨t, ht, rfl⟩
    have ht16 : t < 16 := List.mem_range.mp ht
    refine listBit_wx_outside ?_
    unfold hqcN hqcB
    rw [mod_sub_lt_17669 hk2 (by omega)]
    by_cases hle : (t + 30) * 384 ≤ k <;> simp only [hle, ↓reduceIte] <;> omega
  have h2 : convBit wx (shiftList wBases 128) k = false := by
    refine convBit_eq_false_of_all_false fun b hb => ?_
    rcases List.mem_map.mp hb with ⟨b', hb', rfl⟩
    rcases List.mem_map.mp hb' with ⟨t, ht, rfl⟩
    have ht16 : t < 16 := List.mem_range.mp ht
    refine listBit_wx_outside ?_
    unfold hqcN hqcB
    rw [Nat.mod_eq_of_lt (a := (t + 30) * 384 + 128) (by omega), mod_sub_lt_17669 hk2 (by omega)]
    by_cases hle : (t + 30) * 384 + 128 ≤ k <;> simp only [hle, ↓reduceIte] <;> omega
  have h3 : listBit we1 k = false := by
    unfold we1
    rw [listBit_append]
    have ha : listBit (List.range 72) k = false := by
      refine listBit_eq_false_of_all_ne fun a ha => ?_
      have ha72 : a < 72 := List.mem_range.mp ha
      unfold hqcN
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hk2]; omega
    have hb : listBit ((List.range 4).map (· + (45 * hqcB + 64))) k = false := by
      refine listBit_eq_false_of_all_ne fun a ha => ?_
      rcases List.mem_map.mp ha with ⟨t, ht, rfl⟩
      have ht4 : t < 4 := List.mem_range.mp ht
      unfold hqcN hqcB
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hk2]; omega
    rw [ha, hb]; rfl
  rw [h1, h2, h3]; rfl

private lemma sliceBlock_errShift_eq (i : ℕ) (hi : i < 46) :
    sliceBlock (hqcErrBit wx wy (shiftList wr1 wDelta) (shiftList wr2 wDelta) (shiftList we1 wDelta)) i =
      errBlocksShift.getD i 0 := by
  by_cases h15 : i < 15
  · have hs : sliceBlock (hqcErrBit wx wy (shiftList wr1 wDelta) (shiftList wr2 wDelta) (shiftList we1 wDelta)) i =
        sliceBlock (fun j => listBit wx j ^^ listBit wx ((j + hqcN - 128) % hqcN)) 0 := by
      refine sliceBlock_congr fun j hj => ?_
      rw [hqcErrBit_shift_all]
      have hidx : (i * 384 + j + hqcN - wDelta % hqcN) % hqcN = (i + 30) * 384 + j := by
        unfold wDelta hqcN hqcB; omega
      rw [hidx]
      unfold hqcErrBit
      rw [witness_conv_cancel, convBit_wx_wBases_eq (i + 30) j (by omega) hj,
          convBit_wx_wBases128_eq (i + 30) j (by omega) hj,
          listBit_we1_eq (i + 30) j (by omega) hj]
      have hge30 : 30 ≤ i + 30 := by omega
      have hn45 : i + 30 ≠ 45 := by omega
      simp [hge30, hn45]
    rw [hs, slice_mask100]
    have hget : errBlocksShift.getD i 0 = mask100 := by
      have hchk : (List.range 15).all (fun k => errBlocksShift.getD k 0 == mask100) = true := by decide
      exact of_decide_eq_true (List.all_eq_true.mp hchk i (List.mem_range.mpr h15))
    exact hget.symm
  · by_cases h15eq : i = 15
    · subst h15eq
      have hs : sliceBlock (hqcErrBit wx wy (shiftList wr1 wDelta) (shiftList wr2 wDelta) (shiftList we1 wDelta)) 15 =
          sliceBlock (fun j => listBit wx j ^^ listBit wx ((j + hqcN - 128) % hqcN) ^^ listBit [64, 65, 66, 67] j) 0 := by
        refine sliceBlock_congr fun j hj => ?_
        rw [hqcErrBit_shift_all]
        have hidx : (15 * 384 + j + hqcN - wDelta % hqcN) % hqcN = 45 * 384 + j := by
          unfold wDelta hqcN hqcB; omega
        rw [hidx]
        unfold hqcErrBit
        rw [witness_conv_cancel, convBit_wx_wBases_eq 45 j (by omega) hj,
            convBit_wx_wBases128_eq 45 j (by omega) hj,
            listBit_we1_eq 45 j (by omega) hj]
        simp
      rw [hs, slice_mask96]
      rfl
    · by_cases h16 : i = 16
      · subst h16
        have hs : sliceBlock (hqcErrBit wx wy (shiftList wr1 wDelta) (shiftList wr2 wDelta) (shiftList we1 wDelta)) 16 =
            sliceBlock (fun j => if 5 ≤ j then listBit (List.range 72) (j - 5) else false) 0 := by
          refine sliceBlock_congr fun j hj => ?_
          rw [hqcErrBit_shift_all]
          by_cases hj5 : 5 ≤ j
          · simp only [hj5, ↓reduceIte]
            have hidx : (16 * 384 + j + hqcN - wDelta % hqcN) % hqcN = 0 * 384 + (j - 5) := by
              unfold wDelta hqcN hqcB; omega
            rw [hidx]
            unfold hqcErrBit
            rw [witness_conv_cancel, convBit_wx_wBases_eq 0 (j - 5) (by omega) (by omega),
                convBit_wx_wBases128_eq 0 (j - 5) (by omega) (by omega),
                listBit_we1_eq 0 (j - 5) (by omega) (by omega)]
            simp
          · simp only [hj5, ↓reduceIte]
            have hidx : (16 * 384 + j + hqcN - wDelta % hqcN) % hqcN = 17664 + j := by
              unfold wDelta hqcN hqcB; omega
            rw [hidx]
            exact hqcErrBit_err1_tail_false (17664 + j) (by omega) (by omega)
        rw [hs, slice_mask72Shift5]
        rfl
      · have hs : sliceBlock (hqcErrBit wx wy (shiftList wr1 wDelta) (shiftList wr2 wDelta) (shiftList we1 wDelta)) i =
            sliceBlock (fun _ => false) 0 := by
          refine sliceBlock_congr fun j hj => ?_
          rw [hqcErrBit_shift_all]
          have hpos : (i * 384 + j + hqcN - wDelta % hqcN) % hqcN = (i - 16) * 384 + j - 5 := by
            unfold wDelta hqcN hqcB; omega
          rw [hpos]
          let blk := ((i - 16) * 384 + j - 5) / 384
          let off := ((i - 16) * 384 + j - 5) % 384
          have hdecomp : (i - 16) * 384 + j - 5 = blk * 384 + off := by
            dsimp [blk, off]; omega
          have hpos_lo : 379 ≤ (i - 16) * 384 + j - 5 := by omega
          have hblk_hi : blk < 30 := by dsimp [blk]; omega
          have hoff : off < 384 := Nat.mod_lt _ (by decide)
          rw [hdecomp]
          unfold hqcErrBit
          rw [witness_conv_cancel, convBit_wx_wBases_eq blk off (by omega) hoff,
              convBit_wx_wBases128_eq blk off (by omega) hoff,
              listBit_we1_eq blk off (by omega) hoff]
          have hn30 : ¬ (30 ≤ blk) := by omega
          have hn45 : blk ≠ 45 := by omega
          by_cases hblk0 : blk = 0
          · have hoff_ge : 379 ≤ off := by omega
            have hlb : listBit (List.range 72) off = false := by
              refine listBit_eq_false_of_all_ne fun a ha => ?_
              have ha72 : a < 72 := List.mem_range.mp ha
              unfold hqcN
              rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
            simp [hblk0, hlb]
          · simp [hn30, hblk0, hn45]
        rw [hs, slice_zero]
        have hget : errBlocksShift.getD i 0 = 0 := by
          have hchk : (List.range 46).all (fun k => decide (k < 17) || errBlocksShift.getD k 0 == 0) = true := by decide
          have hmem := List.all_eq_true.mp hchk i (List.mem_range.mpr hi)
          have hnlt : decide (i < 17) = false := decide_eq_false (by omega)
          simp [hnlt] at hmem
          exact hmem
        exact hget.symm

/-- Exact 46-block equivalence for the shifted `-11520` witness across all 17,664 bits. -/
theorem witness_errShift_blocks_eq :
    (List.range hqcN1).map
      (sliceBlock (hqcErrBit wx wy (shiftList wr1 wDelta) (shiftList wr2 wDelta) (shiftList we1 wDelta))) =
      errBlocksShift := by
  refine List.ext_getElem (by decide) fun i h1 h2 => ?_
  have hi : i < 46 := by simpa [hqcN1] using h1
  rw [List.getElem_map, List.getElem_range]
  have heq := sliceBlock_errShift_eq i hi
  simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2] using heq

/-- **End-to-End Theorem C (Zero Manual Stitching)**: Literal HQC-1 cyclic convolution on the
cyclically shifted `-11520` vectors produces 16 parity-only inner errors yet `rsDecode` still
recovers `msg1` intact. -/
theorem hqc1_e2e_shifted_m1_succeeds :
    (hqc1EndToEndDecode wx wy (shiftList wr1 wDelta) (shiftList wr2 wDelta) (shiftList we1 wDelta) msg1).1 = msg1 ∧
    (hqc1EndToEndDecode wx wy (shiftList wr1 wDelta) (shiftList wr2 wDelta) (shiftList we1 wDelta) msg1).2.1 = [] ∧
    (hqc1EndToEndDecode wx wy (shiftList wr1 wDelta) (shiftList wr2 wDelta) (shiftList we1 wDelta) msg1).2.2 = 16 := by
  unfold hqc1EndToEndDecode
  rw [witness_errShift_blocks_eq]
  exact hqc1_witness_shifted_m1_succeeds

end HqcDfr
