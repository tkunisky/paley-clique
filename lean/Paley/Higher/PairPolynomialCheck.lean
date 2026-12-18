/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.SignedAdaptiveEngine
import all Paley.Higher.SignedAdaptiveEngine

/-!
# Checking polynomial square factors through dimension 56

The Jacobi chain for the pair penalty has ten blocks of size five.
We use the packing from `FinalSignedAdaptiveCert`, with its bounds enlarged here.
The same masks handle the outer tests on six coordinates.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Higher.PairCert

open Matrix Finset Paley.Tree Paley.Tree.Cholesky FinalSigned BlockCert
open FinalSigned.Adaptive (place encode positiveDigits Codes coeff fastDot decode
  total_eq every_iff coeff_bound total_bound gram_symm encode_gram)

set_option exponentiation.threshold 1024

variable {n m d : ℕ}

private lemma gram_bound (hn : n ≤ 56) (hm : m ≤ 8) (a : ℕ) (X : Codes) (k i j : ℕ) :
    |gramCoeff n m a (coeff X) k i j| ≤ 2 ^ 119 := by
  have h (l r : ℕ) : |tableProduct n (coeff X l) (coeff X r) i j| ≤ 56 * 2 ^ 110 := by
    refine (total_bound (b := 2 ^ 110) ?_).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hn) (by decide +kernel))
    intro v _
    rw [abs_mul]
    exact mul_le_mul (coeff_bound ..) (coeff_bound ..) (abs_nonneg _) (by decide +kernel)
  refine (total_bound (b := 56 * 2 ^ 110) ?_).trans ?_
  · intro l _
    split
    · apply h
    · decide +kernel
  · exact (mul_le_mul_of_nonneg_right (show ((m + 1 : ℕ) : ℤ) ≤ 9 by omega)
      (by decide +kernel : (0 : ℤ) ≤ 56 * 2 ^ 110)).trans (by decide +kernel)

/-! ## Testing the remainder -/

/-- The integer supplied for a matrix entry is the evaluation of its unnormalized
Bernstein coefficients at a power of two. -/
def packed (d : ℕ) (A : ℕ → Table) : Table := fun i j =>
  encode (d + 1) fun k => (d.choose k : ℤ) * A k i j

def radius (d : ℕ) (e : ℤ) : ℤ :=
  encode (d + 1) fun k => (d.choose k : ℤ) * e

def center (e : ℤ) (i j : ℕ) : ℤ := if i = j then 64 * e else 0

/-- Two masks per lower triangular entry suffice, irrespective of degree. -/
def check (n m : ℕ) (P : Table) (X Y : Codes) (r e : ℤ) : Bool :=
  let d := 2 * (m + 1)
  decide (n ≤ 56 ∧ m ≤ 7 ∧ 0 ≤ r ∧ r ≤ 2 ^ 320 ∧ 0 < e ∧ e ≤ 2 ^ 320) &&
  (every (d + 1) fun k =>
    let c : ℤ := d.choose k
    decide (0 < c ∧ c ≤ 2 ^ 16 ∧ c * (r / c) = r)) &&
  every n fun i => every (i + 1) fun j =>
    let t := radius d e
    let u := P i j - center t i j -
      r * (fastDot n (m + 1) X i j + (place 1 : ℤ) * fastDot n m Y i j)
    positiveDigits (d + 1) (t + u) && positiveDigits (d + 1) (t - u)

/-- External controls can be checked directly or bounded once at their source. -/
def admissible (n d : ℕ) (A : ℕ → Table) : Prop :=
  ∀ k < d + 1, ∀ i < n, ∀ j < n, A k j i = A k i j ∧ |A k i j| ≤ 2 ^ 320

def checkInputs (n d : ℕ) (A : ℕ → Table) : Bool :=
  every (d + 1) fun k => every n fun i => every n fun j =>
    decide (A k j i = A k i j ∧ |A k i j| ≤ 2 ^ 320)

theorem admissible_of_checkInputs {A : ℕ → Table} (h : checkInputs n d A = true) :
    admissible n d A := by
  simpa only [admissible, checkInputs, every_iff, decide_eq_true_eq] using h

private def gram (n m : ℕ) (X Y : Codes) (k : ℕ) : Table := fun i j =>
  gramCoeff n (m + 1) 0 (coeff X) k i j + gramCoeff n m 1 (coeff Y) k i j

private def rest (n m : ℕ) (A : ℕ → Table) (X Y : Codes) (r : ℤ) (k : ℕ) : Table :=
  fun i j => A k i j - r / ((2 * (m + 1)).choose k : ℤ) * gram n m X Y k i j

private lemma two_masks {f g : ℕ → ℤ}
    (ha : positiveDigits n (encode n f + encode n g) = true)
    (hb : positiveDigits n (encode n f - encode n g) = true)
    (hf : ∀ k < n, |f k| ≤ 2 ^ 500) (hg : ∀ k < n, |g k| ≤ 2 ^ 500)
    (k : ℕ) (hk : k < n) : |g k| ≤ f k := by
  have h₁ : positiveDigits n (encode n (fun i => f i + g i)) = true := by
    simpa only [encode, total_eq, mul_add, sum_add_distrib] using ha
  have h₂ : positiveDigits n (encode n (fun i => f i - g i)) = true := by
    simpa only [encode, total_eq, mul_sub, sum_sub_distrib] using hb
  have h₃ := decode h₁ (fun i hi => (abs_add_le ..).trans
    ((add_le_add (hf i hi) (hg i hi)).trans (by decide +kernel))) k hk
  have h₄ := decode h₂ (fun i hi => (abs_sub ..).trans
    ((add_le_add (hf i hi) (hg i hi)).trans (by decide +kernel))) k hk
  rw [abs_le]
  omega

private lemma packed_error (n m : ℕ) (A : ℕ → Table) (X Y : Codes) (r e : ℤ)
    (i j : ℕ) (hd : d = 2 * (m + 1)) :
    packed d A i j - center (radius d e) i j -
        r * (fastDot n (m + 1) X i j + (place 1 : ℤ) * fastDot n m Y i j) =
      encode (d + 1) fun k =>
        (d.choose k : ℤ) * (A k i j - center e i j) - r * gram n m X Y k i j := by
  have h₁ := encode_gram n (m + 1) 0 d (by omega) X i j
  rw [show place 0 = 1 from rfl, Nat.cast_one, one_mul] at h₁
  rw [← h₁, ← encode_gram n m 1 d hd.symm]
  have hc : center (radius d e) i j =
      encode (d + 1) (fun k => (d.choose k : ℤ) * center e i j) := by
    unfold center
    split <;> simp only [radius, encode, total_eq, mul_zero, sum_const_zero, Finset.mul_sum,
      mul_left_comm]
  rw [hc]
  simp only [packed, encode, gram, total_eq, mul_sub, mul_add, sum_sub_distrib,
    sum_add_distrib, Finset.mul_sum, mul_left_comm]

private lemma rest_estimate {A : ℕ → Table} {X Y : Codes} {r e : ℤ}
    (ha : admissible n (2 * (m + 1)) A)
    (h : check n m (packed (2 * (m + 1)) A) X Y r e = true)
    {k i j : ℕ} (hk : k < 2 * (m + 1) + 1) (hi : i < n) (hj : j < i + 1) :
    |rest n m A X Y r k i j - center e i j| ≤ e := by
  simp only [check, Bool.and_eq_true, every_iff, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hn, hm, hr, hr', he, he'⟩, hc⟩, h⟩ := h
  have hu := h i hi j hj
  rw [packed_error _ _ _ _ _ _ _ _ _ rfl] at hu
  have hh : |center e i j| ≤ 64 * 2 ^ 320 := by
    unfold center
    split <;> rw [abs_le] <;> omega
  have hc' (l : ℕ) (hl : l < 2 * (m + 1) + 1) :
      |((2 * (m + 1)).choose l : ℤ)| ≤ 2 ^ 16 :=
    (abs_of_pos (hc l hl).1).trans_le (hc l hl).2.1
  have hf := two_masks hu.1 hu.2 (fun l hl => by
    rw [abs_mul, abs_of_pos he]
    exact (mul_le_mul (hc' l hl) he' he.le (by decide +kernel)).trans (by decide +kernel))
    (fun l hl => by
      have hg := (abs_add_le ..).trans (add_le_add
        (gram_bound hn (Nat.succ_le_succ hm) 0 X l i j)
        (gram_bound hn (by omega : m ≤ 8) 1 Y l i j))
      refine (abs_sub ..).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg hr]
      have hs := (abs_sub ..).trans (add_le_add (ha l hl i hi j (by omega)).2 hh)
      exact (add_le_add (mul_le_mul (hc' l hl) hs (abs_nonneg _) (by decide +kernel))
        (mul_le_mul hr' hg (abs_nonneg _) (by decide +kernel))).trans (by decide +kernel))
    k hk
  refine le_of_mul_le_mul_left ?_ (hc k hk).1
  rw [← abs_of_pos (hc k hk).1, ← abs_mul, abs_of_pos (hc k hk).1]
  unfold rest
  rw [mul_sub, mul_sub, ← mul_assoc, (hc k hk).2.2, sub_right_comm, ← mul_sub]
  exact hf

private lemma ident_mul (n : ℕ) (M : Table) (i j : ℕ) (hi : i < n) :
    tableProduct n ident M i j = M j i := by
  rw [tableProduct, total_eq, sum_eq_single_of_mem i (mem_range.mpr hi)]
  · simp [ident]
  · intro k _ hk
    simp [ident, Ne.symm hk]

private lemma leaf_sound {n d : ℕ} {C : ℕ → Table}
    (h : (every (d + 1) fun k => dominant n (C k)) = true) :
    checkBernsteinTree (BernsteinTree.leaf (d := d) (n := n) fun _ => ident) C = true := by
  simp only [checkBernsteinTree, every_iff]
  intro k hk
  rw [dite_eq_left hk, checkCongruencePD, every_iff]
  intro i hi
  have he (j : ℕ) (hj : j < n) :
      tableProduct n (tableProduct n ident (flip (C k))) ident i j = C k i j := by
    rw [tableProduct, total_eq, sum_eq_single_of_mem j (mem_range.mpr hj), ident_mul _ _ _ _ hi]
    · simp [ident, flip]
    · intro l _ hl
      simp [ident, Ne.symm hl]
  have hf : total n (fun j => (tableProduct n (tableProduct n ident (flip (C k))) ident i j
      ).natAbs) = total n fun j => ((C k i j).natAbs : ℤ) := by
    rw [total_eq, total_eq]
    exact sum_congr rfl fun j hj => by rw [he j (mem_range.mp hj)]
  rw [hf, he i hi]
  simp only [every_iff, dominant] at h
  simpa only [every_iff] using h k hk i hi

private lemma dominant_of_estimate {C : Table} {e : ℤ} (hn : n ≤ 56) (he : 0 < e)
    (hs : ∀ i < n, ∀ j < n, C j i = C i j)
    (h : ∀ i < n, ∀ j < i + 1, |C i j - center e i j| ≤ e) : dominant n C = true := by
  simp only [dominant, every_iff, Bool.and_eq_true, decide_eq_true_eq]
  intro i hi
  refine ⟨hs i hi, ?_⟩
  have hd := abs_le.mp (h i hi i (by omega))
  simp only [center, ↓reduceIte] at hd
  have hh (j : ℕ) (hj : j ∈ range n) :
      ((C i j).natAbs : ℤ) ≤ e + (if i = j then 64 * e else 0) := by
    rw [Int.natCast_natAbs]
    by_cases hij : j ≤ i
    · have hu := abs_le.mp (h i hi j (by omega))
      unfold center at hu
      rw [abs_le]
      split <;> split_ifs at hu <;> omega
    · rw [← hs i hi j (mem_range.mp hj), ite_eq_right (by omega), add_zero]
      simpa only [center, ite_eq_right (by omega : j ≠ i), sub_zero] using
        h j (mem_range.mp hj) i (by omega)
  rw [total_eq]
  refine (sum_le_sum hh).trans_lt ?_
  rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
  simp only [sum_ite_eq, mem_range, hi, ↓reduceIte]
  have := mul_le_mul_of_nonneg_right (show (n : ℤ) ≤ 56 by omega) he.le
  omega

/-- Soundness for any even degree from 2 through 16. The polynomial square factors
are rectangular, with only n columns, even when the square Gram matrices are much larger. -/
theorem check_posDef {A : ℕ → Table} {X Y : Codes} {q r e : ℤ}
    (hq : 0 < q) (ha : admissible n (2 * (m + 1)) A)
    (h : check n m (packed (2 * (m + 1)) A) X Y r e = true)
    {s : ℝ} (hs : s ∈ Set.Icc (-1 : ℝ) 1) :
    (bernsteinPoly (2 * (m + 1)) (fun k => scaled n (A k) q) s).PosDef := by
  have hh := h
  simp only [check, Bool.and_eq_true, every_iff, decide_eq_true_eq] at hh
  obtain ⟨⟨⟨hn, _, hr, _, he, _⟩, hc⟩, _⟩ := hh
  refine checkSquares_posDef (C := rest n m A X Y r) (X := coeff X) (Y := coeff Y)
    hq hr ?_ _ (leaf_sound ?_) s hs
  · simp only [checkSquares, every_iff, decide_eq_true_eq]
    intro k hk i _ j _
    rw [rest, sub_sub_cancel, ← mul_assoc, (hc k hk).2.2]
    rfl
  · rw [every_iff]
    intro k hk
    refine dominant_of_estimate hn he ?_ (fun _ hi _ hj => rest_estimate ha h hk hi hj)
    intro i hi j hj
    unfold rest gram
    rw [(ha k hk i hi j hj).1, gram_symm _ _ _ _ _ j i, gram_symm _ m _ _ _ j i]

theorem cheb_posDef {B A : ℕ → Table} {X Y : Codes} {q r e : ℤ}
    (hq : 0 < q) (hc : checkConversion (2 * (m + 1)) n B A = true)
    (ha : checkInputs n (2 * (m + 1)) A = true)
    (h : check n m (packed (2 * (m + 1)) A) X Y r e = true)
    {s : ℝ} (hs : s ∈ Set.Icc (-1 : ℝ) 1) :
    (chebEval (2 * (m + 1)) (fun k => scaled n (B k) q) s).PosDef := by
  rw [chebEval_eq_bernsteinPoly B A q hc]
  exact check_posDef hq (admissible_of_checkInputs ha) h hs

end Paley.Higher.PairCert
