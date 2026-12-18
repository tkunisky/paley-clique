/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.PairTreeCheck
import all Paley.Higher.Row13TreeCert
import Mathlib.Tactic

/-!
# Larger triangular congruences for the four-input comparison

One entry of the lower triangle can be as large as 1,565,514.
Use signed 24-bit fields and reserve 192 bits for each residual.
The bound on the residual is checked before interpreting the packed digits.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Higher.WideTree

open Matrix Finset Paley.Tree Paley.Tree.Cholesky
open Row13Tree (chunks embed)

noncomputable section

open Row13Tree (fastDot fastDot_eq tally tally_eq Op dot dot_bound strict)
open AnchorTree (every_iff entries action action_eq batches_sound inBatches)

variable {n : ℕ}

def place (i : ℕ) : ℕ := 1 <<< (192 * i)

private def pack (n : ℕ) (f : ℕ → ℤ) : ℤ := ∑ j ∈ range n, f j * place j

private lemma place_succ (j : ℕ) : place (j + 1) = 2 ^ 192 * place j := by
  simp only [place, Nat.shiftLeft_eq, one_mul, mul_add, mul_one, pow_add]
  rw [mul_comm]

private lemma pack_succ (n : ℕ) (f : ℕ → ℤ) :
    pack (n + 1) f = f 0 + 2 ^ 192 * pack n (fun j => f (j + 1)) := by
  rw [pack, sum_range_succ', add_comm]
  simp only [pack, place_succ, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Finset.mul_sum,
    show place 0 = 1 from rfl, Nat.cast_one, mul_one, mul_left_comm (2 ^ 192 : ℤ)]

def mask (n : ℕ) : ℕ :=
  Nat.rec 0 (fun _ s => (2 ^ 122 - 1) + 2 ^ 192 * s) n

def small (n : ℕ) (z : ℤ) : Bool :=
  decide (0 ≤ z) && Nat.beq (z.toNat &&& mask n) z.toNat

private lemma small_step {z : ℕ} (h : z &&& mask (n + 1) = z) :
    z % 2 ^ 192 < 2 ^ 122 ∧ (z / 2 ^ 192) &&& mask n = z / 2 ^ 192 := by
  change z &&& ((2 ^ 122 - 1) + 2 ^ 192 * mask n) = z at h
  constructor
  · have hm := congrArg (· % 2 ^ 192) h
    rw [Nat.and_mod_two_pow, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (by decide +kernel : 2 ^ 122 - 1 < (2 : ℕ) ^ 192)] at hm
    exact hm ▸ (Nat.lt_of_le_of_lt Nat.and_le_right (by decide +kernel :
      2 ^ 122 - 1 < (2 : ℕ) ^ 122))
  · have ht := congrArg (· >>> 192) h
    rw [Nat.shiftRight_and_distrib, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
      Nat.add_mul_div_left _ _ (by decide +kernel),
      Nat.div_eq_of_lt (by decide +kernel : 2 ^ 122 - 1 < (2 : ℕ) ^ 192),
      zero_add] at ht
    exact ht

private lemma unpack {f : ℕ → ℤ} (h : small n (pack n f) = true)
    (hb : ∀ i < n, |f i| ≤ 2 ^ 190) : ∀ i < n, 0 ≤ f i ∧ f i < 2 ^ 122 := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    simp only [small, Bool.and_eq_true, decide_eq_true_eq, Nat.beq_eq] at h
    obtain ⟨hm, ht⟩ := small_step h.2
    have he := Nat.mod_add_div (pack (n + 1) f).toNat (2 ^ 192)
    have h0 := abs_le.mp (hb 0 (Nat.succ_pos _))
    have hp := pack_succ n f
    have hd : f 0 = ((pack (n + 1) f).toNat % 2 ^ 192 : ℕ) ∧
        pack n (fun j => f (j + 1)) = ((pack (n + 1) f).toNat / 2 ^ 192 : ℕ) := by
      omega
    rintro (_ | i) hi
    · omega
    apply ih (f := fun j => f (j + 1)) _ (fun j hj => hb _ (Nat.succ_lt_succ hj))
      i (Nat.lt_of_succ_lt_succ hi)
    simp only [small, hd.2, Int.natCast_nonneg, decide_true, Bool.true_and, Int.toNat_natCast,
      Nat.beq_eq, ht]

/- The lower triangle of W is stored by columns. Each 24-bit field is biased by 2^23.
The zeros above the diagonal take no space and do not enter either product. -/
def coeff (W : ℕ → ℕ) (i j : ℕ) : ℕ :=
  Nat.land (Nat.shiftRight (W j) (Nat.mul 24 (Nat.sub i j))) 16777215

private def lowerW (W : ℕ → ℕ) : Table := fun i j =>
  if j ≤ i then (coeff W i j : ℤ) - 8388608 else 0

def series (n : ℕ) : ℤ := (tally n place : ℤ)

def input (n : ℕ) (W : ℕ → ℕ) (j : ℕ) : ℤ :=
  (tally (n - j) (fun k =>
    Nat.shiftLeft (Nat.land (Nat.shiftRight (W j) (Nat.mul 24 k)) 16777215)
      (Nat.mul 192 (Nat.add j k))) : ℤ) -
      8388608 * (series n - series j)

private lemma input_eq (W : ℕ → ℕ) {j : ℕ} (hj : j < n) :
    input n W j = pack n (fun k => lowerW W k j) := by
  have hs : series n - series j = ∑ k ∈ range (n - j), (place (j + k) : ℤ) := by
    simp only [series, tally_eq]
    rw [sub_eq_iff_eq_add, add_comm, ← sum_range_add, Nat.add_sub_of_le hj.le]
  rw [input, hs, tally_eq, Finset.mul_sum, ← sum_sub_distrib, pack]
  conv_rhs => arg 1; rw [← Nat.add_sub_of_le hj.le]
  rw [sum_range_add, sum_eq_zero (f := fun k => lowerW W k j * (place k : ℤ))
    (s := range j) (fun k hk => by simp [lowerW, (mem_range.mp hk).not_ge]), zero_add]
  refine sum_congr rfl fun k _ => ?_
  have he : Nat.sub (j + k) j = k := Nat.add_sub_cancel_left j k
  simp only [lowerW, coeff, he]
  change (((Nat.land (Nat.shiftRight (W j) (Nat.mul 24 k)) 16777215) <<<
    (192 * (j + k)) : ℕ) : ℤ) - _ = _
  simp only [Nat.le_add_right, ↓reduceIte, place, Nat.shiftLeft_eq, one_mul,
    Nat.cast_mul, sub_mul]

def product (n : ℕ) (A : Op) (W : ℕ → ℕ) (i : ℕ) : ℤ :=
  fastDot (i + 1) 8388608 (coeff W i) (A (input n W))

def checkRow (n : ℕ) (A : Op) (W : ℕ → ℕ) (d : ℤ) (i : ℕ) : Bool :=
  small n (product n A W i + 2 ^ 121 * series n - d * place i)

private def congr (n : ℕ) (A : Table) (W : ℕ → ℕ) : Table := fun i j =>
  dot n (lowerW W i) (fun k => dot n (A k) (lowerW W j))

private lemma dot_pack (a : ℕ → ℤ) (M : Table) :
    dot n a (fun j => pack n (M j)) = pack n (fun i => dot n a (fun j => M j i)) := by
  simp only [dot, pack, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  rw [sum_comm]

private lemma product_eq (A : Table) (W : ℕ → ℕ) (F : Op)
    (h : ∀ v i, i < n → F v i = dot n (A i) v) {i : ℕ} (hi : i < n) :
    product n F W i = pack n (congr n A W i) := by
  rw [product, fastDot_eq]
  unfold congr
  rw [← dot_pack (lowerW W i) (fun k j => dot n (A k) (lowerW W j))]
  symm
  refine (sum_subset (range_mono hi) ?_).symm.trans ?_
  · intro k _ hk
    simp [lowerW, show ¬ k ≤ i by simp only [mem_range] at hk; omega]
  refine sum_congr rfl fun k hk => ?_
  have hk' := Nat.le_of_lt_succ (mem_range.mp hk)
  rw [h _ _ (hk'.trans_lt hi)]
  simp only [lowerW, hk', ↓reduceIte, Nat.cast_ofNat]
  congr 1
  refine (dot_pack (n := n) (A k) (flip (lowerW W))).symm.trans ?_
  refine sum_congr rfl fun j hj => ?_
  rw [input_eq W (mem_range.mp hj)]
  rfl

private lemma lower_bound (W : ℕ → ℕ) (i j : ℕ) : |lowerW W i j| ≤ 2 ^ 23 := by
  have hc : coeff W i j ≤ 16777215 := Nat.and_le_right
  rw [lowerW, abs_le]
  split <;> omega

private def residual (n : ℕ) (A : Table) (W : ℕ → ℕ) (d : ℤ) (i j : ℕ) : ℤ :=
  congr n A W i j + 2 ^ 121 - if j = i then d else 0

private lemma error_bound {A : Table} {W : ℕ → ℕ} {d : ℤ} (hn : n ≤ 512)
    (hd : 0 < d) (hd' : d ≤ 2 ^ 130) {F : Op}
    (hfwd : ∀ v i, i < n → F v i = dot n (A i) v) (ha : ∀ i < n, ∀ j < n, |A i j| ≤ 2 ^ 116)
    {i : ℕ} (hi : i < n) (hc : checkRow n F W d i = true) (j : ℕ) (hj : j < n) :
    |congr n A W i j - (if j = i then d else 0)| ≤ 2 ^ 121 := by
  have hf : pack n (residual n A W d i) =
      product n F W i + 2 ^ 121 * series n - d * place i := by
    rw [product_eq A W F hfwd hi]
    simp only [pack, residual, sub_mul, add_mul, ite_mul, zero_mul, sum_sub_distrib,
      sum_add_distrib, sum_ite_eq', mem_range, hi, ↓reduceIte, series, tally_eq, Finset.mul_sum]
  have h : small n (product n F W i + 2 ^ 121 * series n - d * place i) = true := hc
  rw [← hf] at h
  have hb (k : ℕ) (_ : k < n) : |residual n A W d i k| ≤ 2 ^ 190 := by
    have ht (l : ℕ) (hl : l < n) :
        |dot n (A l) (lowerW W k)| ≤ 512 * (2 ^ 116 * 2 ^ 23) := by
      refine (dot_bound (a := 2 ^ 116) (b := 2 ^ 23) ?_
        (fun m _ => lower_bound W k m)).trans ?_
      · exact ha l hl
      · omega
    have hx : |congr n A W i k| ≤ (n : ℤ) * (2 ^ 23 * (512 * (2 ^ 116 * 2 ^ 23))) :=
      dot_bound (fun l _ => lower_bound W i l) ht
    rw [abs_le] at hx
    rw [residual, abs_le]
    split <;> omega
  have := unpack h hb j hj
  unfold residual at this
  rw [abs_le]
  omega

private lemma congr_real (n : ℕ) (A : Table) (W : ℕ → ℕ) (i j : Fin n) :
    (congr n A W i j : ℝ) =
      (scaled n (lowerW W) 1 * scaled n A 1 * (scaled n (lowerW W) 1)ᵀ) i j := by
  rw [Matrix.mul_assoc]
  simp only [congr, dot, Int.cast_sum, Int.cast_mul, Matrix.mul_apply, scaled, of_apply,
    Int.cast_one, div_one, transpose_apply]
  simp only [← Fin.sum_univ_eq_sum_range]

/-- The checker uses a sparse matrix action, a packed lower triangular witness
and an integer target diagonal. It needs no assumption on the rank of the witness. -/
theorem posDef_of_sparseCongruence {A : Table} {W : ℕ → ℕ} {q d : ℤ}
    (hq : 0 < q) (hn : n ≤ 512) (hd : (n + 2 : ℤ) * 2 ^ 121 < d) (hd' : d ≤ 2 ^ 130)
    {F : Op} (hfwd : ∀ v i, i < n → F v i = dot n (A i) v)
    (hs : ∀ i < n, ∀ j < n, A i j = A j i) (ha : ∀ i < n, ∀ j < n, |A i j| ≤ 2 ^ 116)
    (hc : every n (checkRow n F W d) = true) : (scaled n A q).PosDef := by
  have hp : (scaled n A 1).PosDef := by
    apply posDef_of_congruence_strictDiagDom (W := scaled n (lowerW W) 1)
    · exact IsSymm.ext fun i j => by
        simp only [scaled, of_apply, hs _ i.isLt _ j.isLt]
    apply strict (b := 2 ^ 121) (d := d) (by exact_mod_cast hd) (by positivity)
    intro i j
    rw [← congr_real]
    have he := error_bound (A := A) hn (by omega : 0 < d) hd'
      hfwd ha i.isLt (every_iff.mp hc _ i.isLt) j j.isLt
    simpa only [Int.cast_abs, Int.cast_sub, apply_ite Int.cast, Int.cast_zero, Int.cast_pow,
      Int.cast_ofNat, Fin.val_inj] using (Int.cast_le (R := ℝ)).mpr he
  have he : scaled n A q = (q : ℝ)⁻¹ • scaled n A 1 := by
    ext
    simp only [scaled, of_apply, Matrix.smul_apply, smul_eq_mul, Int.cast_one, inv_one,
      mul_one, div_eq_mul_inv]
    rw [mul_comm]
  rw [he]
  exact hp.smul (inv_pos.mpr (by exact_mod_cast hq))

def check (n : ℕ) (A : Table) (W : ℕ → ℕ) (d : ℤ) :=
  inBatches n (checkRow n (action n A) W d)

theorem positive {A : Table} {q d : ℤ} {W : ℕ → ℕ} (hq : 0 < q) (hn : n ≤ 512)
    (hd : (n + 2 : ℤ) * 2 ^ 121 < d) (hd' : d ≤ 2 ^ 130)
    (ha : entries n A = true) (hc : check n A W d = true) : (scaled n A q).PosDef := by
  have h := batches_sound ha
  simp only [every_iff, decide_eq_true_eq] at h
  exact posDef_of_sparseCongruence hq hn hd hd' (fun v i _ => action_eq _ _ v i)
    (fun i hi j hj => (h i hi j hj).1) (fun i hi j hj => (h i hi j hj).2) (batches_sound hc)

end

end Paley.Higher.WideTree
