/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Tree.FiniteFaceTest
public import Paley.Tree.BernsteinPositivity
public import Mathlib.LinearAlgebra.Matrix.Block

import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.List.FinRange
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Five-face forcing for the weighted and semicircular tests

This module checks the finite face part of Theorems 12.4 and 13.3.
The two inputs use the rational knots and adjustments of the verification certificate.
All comparisons, including the matrix factorizations, use integer arithmetic.
-/

public section

namespace Paley.Tree

open Matrix Finset

variable {m n : ℕ}

/-- Sum the singleton, pair and triple contributions over positions, including repetitions
of the same knot at different positions. Removing the head turns each pair containing it
into a singleton and each triple containing it into a pair. -/
@[expose] def faceSum {ι R : Type} [Add R] [Zero R] (one : ι → R) (two : ι → ι → R)
    (three : ι → ι → ι → R) : List ι → R
  | [] => 0
  | i :: l => one i + faceSum (fun j => one j + two i j)
      (fun j k => two j k + three i j k) three l

/-- Each loop starts at the last chosen index, so all five positions may coincide. -/
@[expose] def checkSortedFaces (one : Fin n → ℤ) (two : Fin n → Fin n → ℤ)
    (three : Fin n → Fin n → Fin n → ℤ) (bound : ℤ) : Bool :=
  let l := List.finRange n
  l.all fun i => (l.drop i.val).all fun j => (l.drop j.val).all fun k =>
    (l.drop k.val).all fun u => (l.drop u.val).all fun v =>
      decide (bound < faceSum one two three [i, j, k, u, v])

/-- The recurrence gives one term per nonempty subset of at most three positions.
In particular the two occurrences of a repeated knot are counted separately. -/
theorem faceSum_five {ι R : Type} [AddCommMonoid R] (a : ι → R) (b : ι → ι → R)
    (c : ι → ι → ι → R) (i j k u v : ι) :
    faceSum a b c [i, j, k, u, v] =
      (a i + a j + a k + a u + a v) +
      (b i j + b i k + b i u + b i v + b j k + b j u + b j v + b k u + b k v + b u v) +
      (c i j k + c i j u + c i j v + c i k u + c i k v + c i u v +
        c j k u + c j k v + c j u v + c k u v) := by
  simp only [faceSum, add_zero]
  ac_rfl

section Interpolation

variable {t : Fin (m + 2) → ℝ} (v : Fin (m + 2) → ℝ)

/-- The line through the two samples on interval i. -/
@[expose] noncomputable def cellLine (t v : Fin (m + 2) → ℝ) (i : Fin (m + 1)) (x : ℝ) : ℝ :=
  v i.castSucc + (x - t i.castSucc) / (t i.succ - t i.castSucc) * (v i.succ - v i.castSucc)

/-- Linear interpolation, extended by zero outside the union of the cells. -/
@[expose] noncomputable def piecewiseLinear (t v : Fin (m + 2) → ℝ) (x : ℝ) : ℝ :=
  open Classical in
  if h : ∃ i : Fin (m + 1), x ∈ Set.Icc (t i.castSucc) (t i.succ) then
    cellLine t v h.choose x
  else 0

private theorem cellLine_agree (ht : StrictMono t) {i j : Fin (m + 1)} {x : ℝ}
    (hi : x ∈ Set.Icc (t i.castSucc) (t i.succ))
    (hj : x ∈ Set.Icc (t j.castSucc) (t j.succ)) : cellLine t v i x = cellLine t v j x := by
  wlog h : i ≤ j generalizing i j
  · exact (this hj hi (le_of_not_ge h)).symm
  rcases h.eq_or_lt with rfl | h
  · rfl
  have hl : t i.succ ≤ t j.castSucc := ht.monotone (show i.val + 1 ≤ j.val from h)
  have he := hl.antisymm (hj.1.trans hi.2)
  have hx := hi.2.antisymm (he.le.trans hj.1)
  have hd := sub_ne_zero.mpr (ht (show i.castSucc < i.succ from Fin.castSucc_lt_succ)).ne'
  rw [cellLine, cellLine, hx, ← ht.injective he, div_self hd, sub_self, zero_div]
  ring

theorem piecewiseLinear_on_cell (ht : StrictMono t) (i : Fin (m + 1)) {x : ℝ}
    (hx : x ∈ Set.Icc (t i.castSucc) (t i.succ)) :
    piecewiseLinear t v x = cellLine t v i x := by
  have he : ∃ j : Fin (m + 1), x ∈ Set.Icc (t j.castSucc) (t j.succ) := ⟨i, hx⟩
  rw [piecewiseLinear, dite_eq_left he]
  exact cellLine_agree v ht he.choose_spec hx

theorem piecewiseLinear_affine (ht : StrictMono t) (i : Fin (m + 1))
    {s : ℝ} (hs : 0 ≤ s) (hu : s ≤ 1) :
    piecewiseLinear t v ((1 - s) * t i.castSucc + s * t i.succ) =
      (1 - s) * v i.castSucc + s * v i.succ := by
  have hd := sub_pos.mpr (ht (show i.castSucc < i.succ from Fin.castSucc_lt_succ))
  rw [piecewiseLinear_on_cell v ht i, cellLine]
  · field_simp
    ring
  · exact ⟨by linarith only [mul_nonneg hs hd.le],
      by linarith only [mul_nonneg (sub_nonneg.mpr hu) hd.le]⟩

theorem piecewiseLinear_knot (ht : StrictMono t) (j : Fin (m + 2)) :
    piecewiseLinear t v (t j) = v j := by
  cases j using Fin.lastCases with
  | last =>
    simpa using piecewiseLinear_affine v ht (Fin.last m) zero_le_one le_rfl
  | cast i =>
    simpa using piecewiseLinear_affine v ht i le_rfl zero_le_one

end Interpolation

section FaceForm

variable {t : Fin (m + 2) → ℝ} {one : Fin (m + 2) → ℝ}
  {two : Fin (m + 2) → Fin (m + 2) → ℝ}
  {three : Fin (m + 2) → Fin (m + 2) → Fin (m + 2) → ℝ}

/-- Tensor product of five nodal basis functions. -/
@[expose] noncomputable def faceBasis (t : Fin (m + 2) → ℝ)
    (idx : Fin 5 → Fin (m + 2)) (x : Fin 5 → ℝ) : ℝ :=
  ∏ j, piecewiseLinear t (fun i => if i = idx j then 1 else 0) (x j)

/-- Interpolate the five singleton, ten pair and ten triple terms on each knot cell. -/
@[expose] noncomputable def fiveFaceForm (t one : Fin (m + 2) → ℝ)
    (two : Fin (m + 2) → Fin (m + 2) → ℝ)
    (three : Fin (m + 2) → Fin (m + 2) → Fin (m + 2) → ℝ) (x : Fin 5 → ℝ) : ℝ :=
  ∑ idx, faceBasis t idx x * faceSum one two three (List.ofFn idx)

theorem fiveFaceForm_knot (ht : StrictMono t) (idx : Fin 5 → Fin (m + 2)) :
    fiveFaceForm t one two three (t ∘ idx) = faceSum one two three (List.ofFn idx) := by
  unfold fiveFaceForm
  rw [sum_eq_single_of_mem idx (mem_univ _)]
  · simp [faceBasis, piecewiseLinear_knot _ ht]
  · intro v _ hv
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hv
    apply mul_eq_zero_of_left
    unfold faceBasis
    apply prod_eq_zero (mem_univ j)
    simp [piecewiseLinear_knot _ ht, Ne.symm hj]

private theorem faceBasis_affine (ht : StrictMono t) (idx : Fin 5 → Fin (m + 2)) :
    IsPiecewiseMultilinear t (faceBasis t idx) := by
  intro r x _ i s hs hu
  let v := fun j k => if k = idx j then (1 : ℝ) else 0
  have h (y : ℝ) : faceBasis t idx (Function.update x r y) =
      piecewiseLinear t (v r) y *
        ∏ j ∈ univ.erase r, piecewiseLinear t (v j) (x j) := by
    rw [faceBasis, ← mul_prod_erase _ _ (mem_univ r), Function.update_self]
    congr 1
    exact prod_congr rfl fun j hj => by rw [Function.update_of_ne (mem_erase.mp hj).1]
  rw [h, h, h, piecewiseLinear_affine _ ht i hs hu, piecewiseLinear_knot _ ht,
    piecewiseLinear_knot _ ht]
  ring

theorem fiveFaceForm_isPiecewiseMultilinear (ht : StrictMono t) :
    IsPiecewiseMultilinear t (fiveFaceForm t one two three) := by
  intro r x hx i s hs hu
  simp only [fiveFaceForm, Finset.mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun idx _ => ?_
  rw [faceBasis_affine ht idx r x hx i s hs hu]
  ring

private theorem faceSum_perm {ι : Type} {a : ι → ℝ} {b : ι → ι → ℝ}
    {c : ι → ι → ι → ℝ} (hb : ∀ i j, b i j = b j i)
    (hc : ∀ i j k, c i j k = c j i k) (hd : ∀ i j k, c i j k = c i k j)
    {l l' : List ι} (hp : l.Perm l') : faceSum a b c l = faceSum a b c l' := by
  induction hp generalizing a b with
  | nil => rfl
  | cons i _ ih =>
    rw [faceSum, faceSum]
    exact congrArg (a i + ·) (ih fun j k => by rw [hb j k, hd i j k])
  | swap i j l =>
    simp only [faceSum]
    have h₁ : (fun k => a k + b j k + (b i k + c j i k)) =
        fun k => a k + b i k + (b j k + c i j k) := by
      funext k
      rw [hc j i k]
      ring
    have h₂ : (fun k u => b k u + c j k u + c i k u) =
        fun k u => b k u + c i k u + c j k u := by
      funext k u
      ring
    rw [h₁, h₂, hb j i]
    ring
  | trans _ _ ih₁ ih₂ => exact (ih₁ hb).trans (ih₂ hb)

theorem fiveFaceForm_symmetric (h₂ : ∀ i j, two i j = two j i)
    (h₃ : ∀ i j k, three i j k = three j i k)
    (h₄ : ∀ i j k, three i j k = three i k j)
    (x : Fin 5 → ℝ) (σ : Equiv.Perm (Fin 5)) :
    fiveFaceForm t one two three (x ∘ σ) = fiveFaceForm t one two three x := by
  symm
  apply Fintype.sum_equiv (σ.symm.arrowCongr (Equiv.refl _))
  intro idx
  change faceBasis t idx x * _ =
    faceBasis t (idx ∘ σ) (x ∘ σ) * faceSum one two three (List.ofFn (idx ∘ σ))
  rw [faceSum_perm h₂ h₃ h₄ (σ.ofFn_comp_perm idx)]
  exact congrArg (· * faceSum one two three (List.ofFn idx)) (Equiv.prod_comp σ
    (fun j => piecewiseLinear t (fun i => if i = idx j then 1 else 0) (x j))).symm

end FaceForm

section Reduction

private theorem in_tail {i j : Fin n} (h : i ≤ j) : j ∈ (List.finRange n).drop i.val := by
  refine List.mem_drop_iff_getElem.mpr ⟨j.val - i.val, ?_, ?_⟩
  · rw [List.length_finRange]
    omega
  · rw [List.getElem_finRange]
    exact Fin.ext (Nat.add_sub_of_le h)

theorem checkSortedFaces_sound {a : Fin n → ℤ} {b : Fin n → Fin n → ℤ}
    {c : Fin n → Fin n → Fin n → ℤ} {z : ℤ}
    (hc : checkSortedFaces a b c z = true) (idx : Fin 5 → Fin n) (hm : Monotone idx) :
    z < faceSum a b c (List.ofFn idx) := by
  simp only [checkSortedFaces, List.all_eq_true, decide_eq_true_eq] at hc
  have h := hc (idx 0) (List.mem_finRange _) (idx 1) (in_tail (hm (by decide)))
    (idx 2) (in_tail (hm (by decide))) (idx 3) (in_tail (hm (by decide)))
    (idx 4) (in_tail (hm (by decide)))
  rw [show List.ofFn idx = [idx 0, idx 1, idx 2, idx 3, idx 4] by
    simp only [List.ofFn_succ, List.ofFn_zero]; rfl]
  exact h

private theorem faceSum_scale {ι : Type} {a : ι → ℤ} {b : ι → ι → ℤ} {c : ι → ι → ι → ℤ}
    {one : ι → ℝ} {two : ι → ι → ℝ} {three : ι → ι → ι → ℝ} {q : ℝ}
    (ha : ∀ i, (a i : ℝ) = q * one i) (hb : ∀ i j, (b i j : ℝ) = q * two i j)
    (hc : ∀ i j k, (c i j k : ℝ) = q * three i j k) (l : List ι) :
    ((faceSum a b c l : ℤ) : ℝ) = q * faceSum one two three l := by
  induction l generalizing a b one two with
  | nil => simp [faceSum]
  | cons i l ih =>
    rw [faceSum, faceSum, Int.cast_add, ha, mul_add]
    exact congrArg (q * one i + ·) (ih (fun j => by rw [Int.cast_add, ha, hb, mul_add])
      (fun j k => by rw [Int.cast_add, hb, hc, mul_add]))

variable {t one : Fin (m + 2) → ℝ} {two : Fin (m + 2) → Fin (m + 2) → ℝ}
  {three : Fin (m + 2) → Fin (m + 2) → Fin (m + 2) → ℝ}
  {a : Fin (m + 2) → ℤ} {b : Fin (m + 2) → Fin (m + 2) → ℤ}
  {c : Fin (m + 2) → Fin (m + 2) → Fin (m + 2) → ℤ} {z : ℤ} {q : ℝ}

/-- Sort the positions, preserving multiplicities, then remove the common positive scale. -/
theorem fiveFaceForm_knot_gt_of_sorted_int_check (ht : StrictMono t)
    (h₂ : ∀ i j, two i j = two j i) (h₃ : ∀ i j k, three i j k = three j i k)
    (h₄ : ∀ i j k, three i j k = three i k j)
    (hq : 0 < q) (ha : ∀ i, (a i : ℝ) = q * one i)
    (hb : ∀ i j, (b i j : ℝ) = q * two i j)
    (hc : ∀ i j k, (c i j k : ℝ) = q * three i j k)
    (h : checkSortedFaces a b c z = true) (idx : Fin 5 → Fin (m + 2)) :
    (z : ℝ) / q < fiveFaceForm t one two three (t ∘ idx) := by
  have hsort := checkSortedFaces_sound h _ (Tuple.monotone_sort idx)
  rw [← fiveFaceForm_symmetric h₂ h₃ h₄ _ (Tuple.sort idx), Function.comp_assoc,
    fiveFaceForm_knot ht, div_lt_iff₀ hq, mul_comm, ← faceSum_scale ha hb hc]
  exact_mod_cast hsort

/-- A strict integer test implies a uniform positive margin on the entire box. -/
theorem fiveFaceForm_pos_of_sorted_int_check (ht : StrictMono t)
    (h₂ : ∀ i j, two i j = two j i) (h₃ : ∀ i j k, three i j k = three j i k)
    (h₄ : ∀ i j k, three i j k = three i k j)
    (hq : 0 < q) (ha : ∀ i, (a i : ℝ) = q * one i)
    (hb : ∀ i j, (b i j : ℝ) = q * two i j)
    (hc : ∀ i j k, (c i j k : ℝ) = q * three i j k)
    (hz : 0 ≤ z) (h : checkSortedFaces a b c z = true) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x : Fin 5 → ℝ,
      (∀ j, t 0 ≤ x j ∧ x j ≤ t (Fin.last (m + 1))) → δ ≤ fiveFaceForm t one two three x := by
  have hpos (idx : Fin 5 → Fin (m + 2)) : 0 < fiveFaceForm t one two three (t ∘ idx) :=
    lt_of_le_of_lt (div_nonneg (show (0 : ℝ) ≤ z by exact_mod_cast hz) hq.le)
      (fiveFaceForm_knot_gt_of_sorted_int_check ht h₂ h₃ h₄ hq ha hb hc h idx)
  simpa only [zero_add] using piecewiseMultilinear_gt_of_knots
    (fun _ => ht.monotone (Fin.castSucc_le_succ _)) (fiveFaceForm_isPiecewiseMultilinear ht) hpos

end Reduction

section LDLT

/-- A nonzero diagonal suffices, allowing us to clear denominators column by column. -/
theorem posDef_of_ldlt_nonzero {A L : Matrix (Fin n) (Fin n) ℝ} {d : Fin n → ℝ}
    (hd : ∀ i, 0 < d i) (hl : L.IsLowerTriangular) (hn : ∀ i, L i i ≠ 0)
    (he : A = L * diagonal d * Lᵀ) : A.PosDef := by
  have hu := (isUnit_iff_isUnit_det L).mpr (isUnit_iff_ne_zero.mpr (hl.det_ne_zero_iff.mpr hn))
  rw [he]
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    (PosDef.diagonal hd).mul_mul_conjTranspose_same (vecMul_injective_of_isUnit hu)

/-- The usual unit lower triangular form of the factorization criterion. -/
theorem posDef_of_ldlt {A L : Matrix (Fin n) (Fin n) ℝ} {d : Fin n → ℝ}
    (hd : ∀ i, 0 < d i) (hl : L.IsLowerTriangular) (hn : ∀ i, L i i = 1)
    (he : A = L * diagonal d * Lᵀ) : A.PosDef :=
  posDef_of_ldlt_nonzero hd hl (fun i => (hn i).symm ▸ one_ne_zero) he

/-- Check the scaled identity entrywise. This costs one matrix product. -/
@[expose] def checkLDLT (A L : Matrix (Fin n) (Fin n) ℤ) (d : Fin n → ℤ) (q : ℤ) : Bool :=
  decide (0 < q) && (List.finRange n).all fun i =>
    decide (0 < d i ∧ L i i ≠ 0) && (List.finRange n).all fun j =>
      decide ((i < j → L i j = 0) ∧
        q * A i j = (List.ofFn fun k => L i k * d k * L j k).sum)

theorem checkLDLT_posDef {A L : Matrix (Fin n) (Fin n) ℤ} {d : Fin n → ℤ} {q : ℤ}
    (h : checkLDLT A L d q = true) : (A.map (Int.cast : ℤ → ℝ)).PosDef := by
  simp only [checkLDLT, Bool.and_eq_true, List.all_eq_true, List.mem_finRange,
    forall_const, decide_eq_true_eq, Fin.sum_ofFn] at h
  have hq : (0 : ℝ) < q := by exact_mod_cast h.1
  suffices hp : ((q : ℝ) • A.map (Int.cast : ℤ → ℝ)).PosDef by
    simpa only [inv_smul_smul₀ hq.ne'] using hp.smul (inv_pos.mpr hq)
  refine posDef_of_ldlt_nonzero (L := L.map (↑)) (d := fun i => (d i : ℝ)) ?_ ?_ ?_ ?_
  · intro i
    exact_mod_cast (h.2 i).1.1
  · intro i j hij
    simp only [map_apply, (h.2 i).2 j |>.1 hij, Int.cast_zero]
  · intro i
    rw [Matrix.map_apply]
    exact_mod_cast (h.2 i).1.2
  · apply Matrix.ext
    intro i j
    rw [Matrix.smul_apply, smul_eq_mul, Matrix.map_apply, Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, Matrix.transpose_apply, Matrix.map_apply]
    exact_mod_cast ((h.2 i).2 j).2

/-- Bareiss elimination proposes integer factors. The verifier checks their product
independently, so no exact-division or nonzero-pivot assumption is needed here. -/
@[expose] def bareissStep (A : Matrix (Fin n) (Fin n) ℤ) :
    ℕ → ℤ × Matrix (Fin n) (Fin n) ℤ
  | 0 => (1, A)
  | k + 1 =>
    let (p, B) := bareissStep A k
    if hk : k < n then
      let u : Fin n := ⟨k, hk⟩
      (B u u, of fun i j => (B u u * B i j - B i u * B u j) / p)
    else (p, B)

/-- Each column consists of bordered minors. Its diagonal weight has denominator
the product of two successive leading minors. -/
@[expose] def checkBareissLDLT (A : Matrix (Fin n) (Fin n) ℤ) : Bool :=
  let L := Matrix.of fun i j : Fin n =>
    if i < j then 0 else (bareissStep A j.val).snd i j
  let q := (List.ofFn fun i => L i i).prod
  let d := fun i => q / ((bareissStep A i.val).fst * L i i)
  checkLDLT A L d q

theorem checkBareissLDLT_posDef {A : Matrix (Fin n) (Fin n) ℤ}
    (h : checkBareissLDLT A = true) : (A.map (Int.cast : ℤ → ℝ)).PosDef :=
  checkLDLT_posDef (A := A) (L := Matrix.of fun i j : Fin n =>
    if i < j then 0 else (bareissStep A j.val).snd i j)
    (d := _) (q := _) h

end LDLT

/-- Common-denominator input. The numerators of `a` are supplied before the subtraction
of `f² / 16000`. The entries of `K` and `g` already include their adjustments. -/
structure FaceData (n : ℕ) where
  D : ℤ
  c : ℤ
  r : ℤ
  g : ℤ
  alpha : ℤ
  t : Fin n → ℤ
  a : Fin n → ℤ
  h : Fin n → ℤ
  K : Matrix (Fin n) (Fin n) ℤ

namespace FaceData

variable (w : FaceData n)

@[expose] def fInt (i : Fin n) : ℤ := w.D ^ 2 + w.r * (w.t i - w.c)

@[expose] def scale : ℤ := 40 * 16000 * w.D ^ 7

@[expose] def oneInt (i : Fin n) : ℤ :=
  8 * (16000 * (w.a i * w.D - w.alpha * (w.t i - w.c)) * w.D ^ 2 - w.fInt i ^ 2) *
    w.D ^ 3

@[expose] def twoInt (i j : Fin n) : ℤ :=
  4 * 16000 * (w.c * (w.h i * w.fInt j + w.h j * w.fInt i) - w.K i j * w.D ^ 3) *
    w.D ^ 3

@[expose] def threeInt (i j k : Fin n) : ℤ :=
  16000 * w.c * (w.D + w.g) *
    (w.t i * w.fInt j * w.fInt k + w.t j * w.fInt i * w.fInt k + w.t k * w.fInt i * w.fInt j)

end FaceData

/-- The denominators of c and r are 10⁵ and 10³. The knot denominator is T, and the
remaining coefficients use 10²⁰. Add 10⁻⁷ to the diagonal and subtract 1/20000 from g. -/
@[expose] def decimalFaces (T c r g alpha : ℤ) (t a h : Fin n → ℤ)
    (K : Matrix (Fin n) (Fin n) ℤ) : FaceData n where
  D := T * 10 ^ 20
  c := T * c * 10 ^ 15
  r := T * r * 10 ^ 17
  g := T * (g - 5 * 10 ^ 15)
  alpha := T * alpha
  t i := t i * 10 ^ 20
  a i := T * a i
  h i := T * h i
  K := of fun i j => T * (K i j + if i = j then 10 ^ 13 else 0)

namespace FaceData

noncomputable section

variable (w : FaceData n)

@[expose] def knots (i : Fin n) : ℝ := (w.t i : ℝ) / w.D

@[expose] def target : ℝ := (w.c : ℝ) / w.D

@[expose] def slope : ℝ := (w.r : ℝ) / w.D

@[expose] def weight (x : ℝ) : ℝ := 1 + w.slope * (x - w.target)

@[expose] def f (i : Fin n) : ℝ := w.weight (w.knots i)

@[expose] def kernel : Matrix (Fin n) (Fin n) ℝ := of fun i j => (w.K i j : ℝ) / w.D

@[expose] def adjustedA (i : Fin n) : ℝ := (w.a i : ℝ) / w.D - w.f i ^ 2 / 16000

@[expose] def one (i : Fin n) : ℝ :=
  (w.adjustedA i - (w.alpha : ℝ) / w.D * (w.knots i - w.target)) / 5

@[expose] def two (i j : Fin n) : ℝ :=
  (w.target * ((w.h i : ℝ) / w.D * w.f j + (w.h j : ℝ) / w.D * w.f i) - w.kernel i j) / 10

@[expose] def three (i j k : Fin n) : ℝ :=
  w.target * (1 + (w.g : ℝ) / w.D) *
    (w.knots i * w.f j * w.f k + w.knots j * w.f i * w.f k + w.knots k * w.f i * w.f j) / 40

@[expose] def form (u : FaceData (m + 2)) : (Fin 5 → ℝ) → ℝ :=
  fiveFaceForm u.knots u.one u.two u.three

theorem kernel_posDef (hd : 0 < w.D) (h : checkBareissLDLT w.K = true) : w.kernel.PosDef := by
  have hp : (0 : ℝ) < w.D := by exact_mod_cast hd
  have he : w.kernel = (w.D : ℝ)⁻¹ • w.K.map (Int.cast : ℤ → ℝ) := by
    apply Matrix.ext
    intro i j
    rw [kernel, of_apply, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply, div_eq_inv_mul]
  rw [he]
  exact (checkBareissLDLT_posDef h).smul (inv_pos.mpr hp)

theorem fInt_eq (hd : 0 < w.D) (i : Fin n) : (w.fInt i : ℝ) = w.D ^ 2 * w.f i := by
  have hp : (0 : ℝ) < w.D := by exact_mod_cast hd
  unfold fInt f weight slope knots target
  push_cast
  field_simp

theorem oneInt_eq (hd : 0 < w.D) (i : Fin n) : (w.oneInt i : ℝ) = w.scale * w.one i := by
  have hp : (0 : ℝ) < w.D := by exact_mod_cast hd
  unfold oneInt scale one adjustedA knots target
  push_cast
  rw [w.fInt_eq hd]
  field_simp
  ring

theorem twoInt_eq (hd : 0 < w.D) (i j : Fin n) : (w.twoInt i j : ℝ) = w.scale * w.two i j := by
  have hp : (0 : ℝ) < w.D := by exact_mod_cast hd
  simp only [twoInt, scale, two, target, kernel, of_apply]
  push_cast
  rw [w.fInt_eq hd, w.fInt_eq hd]
  field_simp
  ring

theorem threeInt_eq (hd : 0 < w.D) (i j k : Fin n) :
    (w.threeInt i j k : ℝ) = w.scale * w.three i j k := by
  have hp : (0 : ℝ) < w.D := by exact_mod_cast hd
  unfold threeInt scale three target knots
  push_cast
  simp only [w.fInt_eq hd]
  field_simp
  ring

theorem f_pos (hd : 0 < w.D) (hf : ∀ i, 0 < w.fInt i) (i : Fin n) : 0 < w.f i := by
  have h : (0 : ℝ) < w.fInt i := by exact_mod_cast hf i
  rw [w.fInt_eq hd] at h
  exact pos_of_mul_pos_right h (sq_nonneg _)

theorem two_symm (hk : w.kernel.PosDef) (i j : Fin n) : w.two i j = w.two j i := by
  have hs : w.kernel j i = w.kernel i j := by
    simpa using congrArg (fun A => A i j) hk.isHermitian.eq
  unfold two
  rw [hs, add_comm]

theorem three_swap_left (i j k : Fin n) : w.three i j k = w.three j i k := by
  unfold three
  ring

theorem three_swap_right (i j k : Fin n) : w.three i j k = w.three i k j := by
  unfold three
  ring

end

end FaceData

namespace FaceData

variable (w : FaceData (m + 2))

theorem form_symmetric (hk : w.kernel.PosDef) (x : Fin 5 → ℝ) (σ : Equiv.Perm (Fin 5)) :
    w.form (x ∘ σ) = w.form x :=
  fiveFaceForm_symmetric (w.two_symm hk) w.three_swap_left w.three_swap_right x σ

/-- Verify the ordering using consecutive numerators. -/
theorem knots_strictMono (hd : 0 < w.D)
    (ht : ∀ i : Fin (m + 1), w.t i.castSucc < w.t i.succ) : StrictMono w.knots := by
  have hp : (0 : ℝ) < w.D := by exact_mod_cast hd
  apply Fin.strictMono_iff_lt_succ.mpr
  intro i
  exact (div_lt_div_iff_of_pos_right hp).mpr (by exact_mod_cast ht i)

theorem knot_gt (hd : 0 < w.D) (ht : StrictMono w.knots) (hk : w.kernel.PosDef)
    {z p q : ℤ} (hq_pos : 0 < q) (he : z * q = p * w.scale)
    (hc : checkSortedFaces w.oneInt w.twoInt w.threeInt z = true)
    (idx : Fin 5 → Fin (m + 2)) :
    (p : ℝ) / q < w.form (w.knots ∘ idx) := by
  have hq : (0 : ℝ) < w.scale := by
    have : 0 < w.scale := by unfold scale; positivity
    exact_mod_cast this
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq_pos
  have hr : (p : ℝ) / q = (z : ℝ) / w.scale := by
    rw [div_eq_div_iff hq'.ne' hq.ne']
    exact_mod_cast he.symm
  rw [hr]
  exact fiveFaceForm_knot_gt_of_sorted_int_check ht (w.two_symm hk) w.three_swap_left
    w.three_swap_right hq (w.oneInt_eq hd) (w.twoInt_eq hd) (w.threeInt_eq hd) hc idx

/-- Keep the strict lower bound after interpolation, including the boundary of the box. -/
theorem form_gt (hd : 0 < w.D) (ht : StrictMono w.knots)
    (hlo : w.t 0 = -2 * w.D) (hhi : w.t (Fin.last (m + 1)) = 2 * w.D)
    {b : ℝ} (h : ∀ idx, b < w.form (w.knots ∘ idx))
    (x : Fin 5 → ℝ) (hx : ∀ j, -2 ≤ x j ∧ x j ≤ 2) : b < w.form x := by
  have hp : (0 : ℝ) < w.D := by exact_mod_cast hd
  have hl : w.knots 0 = -2 := by
    rw [knots, div_eq_iff hp.ne']
    exact_mod_cast hlo
  have hu : w.knots (Fin.last (m + 1)) = 2 := by
    rw [knots, div_eq_iff hp.ne']
    exact_mod_cast hhi
  have hf : IsPiecewiseMultilinear w.knots w.form := fiveFaceForm_isPiecewiseMultilinear ht
  obtain ⟨δ, hδ, hbound⟩ := piecewiseMultilinear_gt_of_knots
    (fun _ => ht.monotone (Fin.castSucc_le_succ _)) hf h
  exact (lt_add_of_pos_right _ hδ).trans_le (hbound x (by rwa [hl, hu]))

end FaceData

/-- Exact data from the verification certificate, with the knots from `0431/check.py`. -/
@[expose] def weightedData : FaceData 12 :=
  decimalFaces 35252754103946175201714890784147432873734648584926037030543
     65785 68 (-1619184380778236600) 55636649312355830000
    ![-70505508207892350403429781568294865747469297169852074061086,
      -63454957627120729475264607860008197067628535230147925938914,
      -56404406970316330567973526186951082446944112830147925938914,
      -49353855998007702196176162747405197005176342830147925938914,
      -42303305121920402766535156137940378721638652930147925938914,
      -35252754103946175201714890784147432873734648584926037030543,
      35252754103946175201714890784147432873734648584926037030543,
      42303305121920402766535156137940378721638652930147925938914,
      49353855998007702196176162747405197005176342830147925938914,
      56404406970316330567973526186951082446944112830147925938914,
      63454957627120729475264607860008197067628535230147925938914,
      70505508207892350403429781568294865747469297169852074061086]
    ![-28322186218827670000, -28771470013705500000, -29212079156933020000, -29658245756426893000,
      -30109088127662060000, -30573387348422770000, -36080577773314480000,
      -36680971243019617000, -37290963894894150000, -37906542108635260000,
      -38513673722697256000, -39117051516732930000]
    ![-6971548150071662000, -6542730456345772000, -6048588913292554000, -5494783120004989000,
      -4892107666331991000, -4199128331499571400, 3911570821795009500, 4792097775684073000,
      5683300607873333000, 6583110886145704000, 7489420109595021000, 8415980720738225000]
    !![46863664042249575000, 43390423157300084000, 39912843937147824000, 36439032970679314000,
      32936175263955860000, 29469378828125170000, -6031327759816429000, -9563993352929104000,
      -13087841808073228000, -16600970645857357000, -20278551832801540000,
      -23959268944480858000;
    43390423157300084000, 40185083695134194000, 36968373073971010000, 33741576190591610000,
      30484690310400100000, 27292011086282014000, -5571721668024351000, -8852253511232873000,
      -12121961496260238000, -15380371617546115000, -18778061900213510000,
      -22180879197288275000;
    39912843937147824000, 36968373073971010000, 34010732311353165000, 31038559970541196000,
      28037460319480345000, 25107231023763854000, -5120426441305813600, -8141607931408919000,
      -11152065246850963000, -14151398203832685000, -17273996429402175000,
      -20402142596685090000;
    36439032970679314000, 33741576190591610000, 31038559970541196000, 28334323236145460000,
      25606489076411830000, 22916080736826770000, -4685895621950710000, -7435612270518910000,
      -10177795128145588000, -12911107500388627000, -15768409213179050000,
      -18628817571448109000;
    32936175263955860000, 30484690310400100000, 28037460319480345000, 25606489076411830000,
      23158306897084172000, 20704605997474831000, -4251449458446865000, -6724605878702372000,
      -9194113175218373000, -11657551532260770000, -14249511860537326000, -16841463035026644000;
    29469378828125170000, 27292011086282014000, 25107231023763854000, 22916080736826770000,
      20704605997474831000, 18535617001266916000, -3784634624822650000, -6012246758009139000,
      -8232718475189699000, -10445479072355596000, -12753364909012133000, -15064638794799562000;
    -6031327759816429000, -5571721668024351000, -5120426441305813600, -4685895621950710000,
      -4251449458446865000, -3784634624822650000, 791417109591445500, 1234354059224083600,
      1679503134886861600, 2124797097857450000, 2606925344817451000, 3086770142200096300;
    -9563993352929104000, -8852253511232873000, -8141607931408919000, -7435612270518910000,
      -6724605878702372000, -6012246758009139000, 1234354059224083600, 1952716682958738300,
      2669765123581043600, 3385226981859975000, 4137788920508126600, 4890391592134179000;
    -13087841808073228000, -12121961496260238000, -11152065246850963000, -10177795128145588000,
      -9194113175218373000, -8232718475189699000, 1679503134886861600, 2669765123581043600,
      3656800678168168500, 4640060673062949000, 5664247635797179500, 6690164108366975000;
    -16600970645857357000, -15380371617546115000, -14151398203832685000, -12911107500388627000,
      -11657551532260770000, -10445479072355596000, 2124797097857450000, 3385226981859975000,
      4640060673062949000, 5889813541245345000, 7185728411354866000, 8484826713707085000;
    -20278551832801540000, -18778061900213510000, -17273996429402175000, -15768409213179050000,
      -14249511860537326000, -12753364909012133000, 2606925344817451000, 4137788920508126600,
      5664247635797179500, 7185728411354866000, 8775372009865606000, 10366884893988994000;
    -23959268944480858000, -22180879197288275000, -20402142596685090000, -18628817571448109000,
      -16841463035026644000, -15064638794799562000, 3086770142200096300, 4890391592134179000,
      6690164108366975000, 8484826713707085000, 10366884893988994000, 12249979338521433000]

/-- Exact data from the verification certificate, with the knots from `0431/check.py`. -/
@[expose] def semiweightData : FaceData 13 :=
  decimalFaces 863136845555285097225942800537394048130674848689311266417799569544066054173
     63299 168 (-2719995305545796400) 60896280804083310000
    ![-1726273691110570194451885601074788096261349697378622532835599139088132108346,
      -1438561417267278260206235080307398679508094182714636980501970860911867891654,
      -1150849139201600610398209196659566276359818551629370987929720860911867891654,
      -863136866162977734172220221612358995821124742670115516091570860911867891654,
      -575424566278405004526384450692812605553563121677941552026530860911867891654,
      -287712291241730083055445024752983993317660032027005799952506908911867891654, 0,
      287712291241730083055445024752983993317660032027005799952506908911867891654,
      575424566278405004526384450692812605553563121677941552026530860911867891654,
      863136866162977734172220221612358995821124742670115516091570860911867891654,
      1150849139201600610398209196659566276359818551629370987929720860911867891654,
      1438561417267278260206235080307398679508094182714636980501970860911867891654,
      1726273691110570194451885601074788096261349697378622532835599139088132108346]
    ![-19256015625949005000, -21209846840008248000, -22782959079079368000, -24307219942490620000,
      -25977368071348280000, -27849367444335560000, -29900801161958984000,
      -32224074919159190000, -34600233836186856000, -37104039442284350000,
      -39607016946706220000, -42153613549638500000, -44677439814250547000]
    ![-8599326529753115000, -8882471337379273000, -8599232457388122000, -7692472857144020000,
      -6142927409467706000, -4055753346269543000, -1540443773836857100, 1365136841384647300,
      4373059698193288000, 7527064547181610000, 10768006624186197000, 14149414580260503000,
      17669983795740374000]
    !![106265790235401280000, 93861293108581460000, 81190574744157980000, 68157488726972390000,
      54771016154143640000, 41067122924181676000, 27038738823063600000, 12678537640175094000,
      -1819513298926028000, -15904773071034180000, -29442884769526206000,
      -42753269751708530000, -56300647839832370000;
    93861293108581460000, 82922169065823800000, 71711098576429190000, 60186754086507100000,
      48398165531354450000, 36276238032827607000, 23878302010922967000, 11194211880592851000,
      -1603537490284469600, -14051178992189325000, -25992636609735886000,
      -37776343273965224000, -49733072406969190000;
    81190574744157980000, 71711098576429190000, 62032535067750070000, 52076304692477930000,
      41844450244582090000, 31376301169386306000, 20658986318519226000, 9687335003288983000,
      -1390588325726474500, -12151425652334844000, -22496910900744310000,
      -32663306330306170000, -43015039283709290000;
    68157488726972390000, 60186754086507100000, 52076304692477930000, 43727707066081170000,
      35112020313840125000, 26337464560503465000, 17345830062233020000, 8135522782018238000,
      -1170036798314059100, -10198598209151853000, -18895561957216778000,
      -27409833310996173000, -36106756609466345000;
    54771016154143640000, 48398165531354450000, 41844450244582090000, 35112020313840125000,
      28254283030878420000, 21170078804532750000, 13931216033598312000, 6529550319352104000,
      -933552584355892500, -8201104380802098000, -15159463141761367000, -22051942447417888000,
      -29023489712346395000;
    41067122924181676000, 36276238032827607000, 31376301169386306000, 26337464560503465000,
      21170078804532750000, 15871154839155557000, 10448601259778281000, 4898977469073746000,
      -702563787957049900, -6147004903735513000, -11376163634347420000, -16524582545664535000,
      -21758507540265662000;
    27038738823063600000, 23878302010922967000, 20658986318519226000, 17345830062233020000,
      13931216033598312000, 10448601259778281000, 6880868617184516000, 3227032769459802600,
      -463827437471796100, -4046165807994374000, -7494798706550208000, -10875033491410432000,
      -14324318675354342000;
    12678537640175094000, 11194211880592851000, 9687335003288983000, 8135522782018238000,
      6529550319352104000, 4898977469073746000, 3227032769459802600, 1513762884797456000,
      -217983139672374800, -1896846904083250000, -3516168852521025400, -5097449448024203000,
      -6716101098521568000;
    -1819513298926028000, -1603537490284469600, -1390588325726474500, -1170036798314059100,
      -933552584355892500, -702563787957049900, -463827437471796100, -217983139672374800,
      31894788636825290, 271708649208984030, 506885864182647550, 729208973840179360,
      963079602253413300;
    -15904773071034180000, -14051178992189325000, -12151425652334844000, -10198598209151853000,
      -8201104380802098000, -6147004903735513000, -4046165807994374000, -1896846904083250000,
      271708649208984030, 2380980162719652600, 4404415472145464000, 6401222615488380000,
      8427266822034572000;
    -29442884769526206000, -25992636609735886000, -22496910900744310000, -18895561957216778000,
      -15159463141761367000, -11376163634347420000, -7494798706550208000, -3516168852521025400,
      506885864182647550, 4404415472145464000, 8167968198583292000, 11835046404659126000,
      15595713133574490000;
    -42753269751708530000, -37776343273965224000, -32663306330306170000, -27409833310996173000,
      -22051942447417888000, -16524582545664535000, -10875033491410432000,
      -5097449448024203000, 729208973840179360, 6401222615488380000, 11835046404659126000,
      17211461665043150000, 22654601598795818000;
    -56300647839832370000, -49733072406969190000, -43015039283709290000, -36106756609466345000,
      -29023489712346395000, -21758507540265662000, -14324318675354342000,
      -6716101098521568000, 963079602253413300, 8427266822034572000, 15595713133574490000,
      22654601598795818000, 29829770262489935000]

set_option maxHeartbeats 4000000 in
-- Kernel-checked Bareiss LDL^T positivity for the 12x12 weighted kernel matrix.
set_option maxRecDepth 4096 in
private theorem weighted_ldlt : checkBareissLDLT weightedData.K = true := by
  decide +kernel

set_option maxHeartbeats 4000000 in
-- Kernel-checked Bareiss LDL^T positivity for the 13x13 semiweighted kernel matrix.
set_option maxRecDepth 4096 in
private theorem semiweight_ldlt : checkBareissLDLT semiweightData.K = true := by
  decide +kernel

set_option maxHeartbeats 8000000 in
-- Kernel-checked positivity across all 4368 sorted 5-tuples for the weighted certificate.
set_option maxRecDepth 4096 in
private theorem weighted_checked :
    checkSortedFaces weightedData.oneInt weightedData.twoInt weightedData.threeInt
      (3875 * (weightedData.scale / 100000000)) = true := by
  decide +kernel

set_option maxHeartbeats 8000000 in
-- Kernel-checked positivity across all 6188 sorted 5-tuples for the semiweighted certificate.
set_option maxRecDepth 4096 in
private theorem semiweight_checked :
    checkSortedFaces semiweightData.oneInt semiweightData.twoInt semiweightData.threeInt
      (1236 * (semiweightData.scale / 10000000)) = true := by
  decide +kernel

section Weighted

private theorem weighted_den_pos : 0 < weightedData.D := by decide +kernel

theorem weighted_target : weightedData.target = 65785 / 100000 := by
  have h : weightedData.c * 100000 = 65785 * weightedData.D := by decide +kernel
  have hd : (0 : ℝ) < weightedData.D := by exact_mod_cast weighted_den_pos
  rw [FaceData.target, div_eq_div_iff hd.ne' (by norm_num)]
  exact_mod_cast h

theorem weighted_slope : weightedData.slope = 68 / 1000 := by
  have h : weightedData.r * 1000 = 68 * weightedData.D := by decide +kernel
  have hd : (0 : ℝ) < weightedData.D := by exact_mod_cast weighted_den_pos
  rw [FaceData.slope, div_eq_div_iff hd.ne' (by norm_num)]
  exact_mod_cast h

theorem weighted_weight_pos {x : ℝ} (hx : -2 ≤ x) : 0 < weightedData.weight x := by
  rw [FaceData.weight, weighted_slope, weighted_target]
  linarith

theorem weighted_f_pos : ∀ i, 0 < weightedData.f i :=
  weightedData.f_pos weighted_den_pos (by decide +kernel)

theorem weighted_signs :
    0 < weightedData.target ∧ 0 ≤ (weightedData.alpha : ℝ) / weightedData.D := by
  rw [weighted_target]
  have ha : 0 ≤ weightedData.alpha := by decide +kernel
  have hd := weighted_den_pos
  constructor <;> positivity

theorem weighted_knots_strictMono : StrictMono weightedData.knots :=
  weightedData.knots_strictMono weighted_den_pos (by decide +kernel)

theorem weighted_K_posDef : weightedData.kernel.PosDef :=
  weightedData.kernel_posDef weighted_den_pos weighted_ldlt

theorem weighted_fiveFace_knot_gt (idx : Fin 5 → Fin 12) :
    3875 / 100000000 < weightedData.form (weightedData.knots ∘ idx) := by
  have h := weightedData.knot_gt weighted_den_pos weighted_knots_strictMono
    weighted_K_posDef (p := 3875) (q := 100000000) (by decide) (by decide +kernel)
    weighted_checked idx
  norm_num at h ⊢
  exact h

theorem weighted_fiveFace_pos (idx : Fin 5 → Fin 12) :
    0 < weightedData.form (weightedData.knots ∘ idx) :=
  lt_trans (by norm_num : (0 : ℝ) < 3875 / 100000000) (weighted_fiveFace_knot_gt idx)

/-- The strict forcing bound for Theorem 12.4 (`thm:weighted`) on the full
cube, matching the manuscript threshold `0.00003875`. -/
theorem weighted_fiveFace_gt (x : Fin 5 → ℝ) (hx : ∀ j, -2 ≤ x j ∧ x j ≤ 2) :
    3875 / 100000000 < weightedData.form x :=
  weightedData.form_gt weighted_den_pos weighted_knots_strictMono
    (by decide +kernel) (by decide +kernel) weighted_fiveFace_knot_gt x hx

theorem weighted_fiveFace_uniform_margin :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x : Fin 5 → ℝ, (∀ j, -2 ≤ x j ∧ x j ≤ 2) →
      δ ≤ weightedData.form x :=
  ⟨3875 / 100000000, by norm_num, fun x hx => (weighted_fiveFace_gt x hx).le⟩

end Weighted

section Semiweighted

private theorem semiweight_den_pos : 0 < semiweightData.D := by decide +kernel

theorem semiweight_target : semiweightData.target = 63299 / 100000 := by
  have h : semiweightData.c * 100000 = 63299 * semiweightData.D := by decide +kernel
  have hd : (0 : ℝ) < semiweightData.D := by exact_mod_cast semiweight_den_pos
  rw [FaceData.target, div_eq_div_iff hd.ne' (by norm_num)]
  exact_mod_cast h

theorem semiweight_slope : semiweightData.slope = 168 / 1000 := by
  have h : semiweightData.r * 1000 = 168 * semiweightData.D := by decide +kernel
  have hd : (0 : ℝ) < semiweightData.D := by exact_mod_cast semiweight_den_pos
  rw [FaceData.slope, div_eq_div_iff hd.ne' (by norm_num)]
  exact_mod_cast h

theorem semiweight_weight_pos {x : ℝ} (hx : -2 ≤ x) : 0 < semiweightData.weight x := by
  rw [FaceData.weight, semiweight_slope, semiweight_target]
  linarith

theorem semiweight_f_pos : ∀ i, 0 < semiweightData.f i :=
  semiweightData.f_pos semiweight_den_pos (by decide +kernel)

theorem semiweight_signs :
    0 < semiweightData.target ∧ 0 ≤ (semiweightData.alpha : ℝ) / semiweightData.D := by
  rw [semiweight_target]
  have ha : 0 ≤ semiweightData.alpha := by decide +kernel
  have hd := semiweight_den_pos
  constructor <;> positivity

theorem semiweight_knots_strictMono : StrictMono semiweightData.knots :=
  semiweightData.knots_strictMono semiweight_den_pos (by decide +kernel)

theorem semiweight_K_posDef : semiweightData.kernel.PosDef :=
  semiweightData.kernel_posDef semiweight_den_pos semiweight_ldlt

theorem semiweight_fiveFace_knot_gt (idx : Fin 5 → Fin 13) :
    1236 / 10000000 < semiweightData.form (semiweightData.knots ∘ idx) := by
  have h := semiweightData.knot_gt semiweight_den_pos semiweight_knots_strictMono
    semiweight_K_posDef (p := 1236) (q := 10000000) (by decide) (by decide +kernel)
    semiweight_checked idx
  norm_num at h ⊢
  exact h

theorem semiweight_fiveFace_pos (idx : Fin 5 → Fin 13) :
    0 < semiweightData.form (semiweightData.knots ∘ idx) :=
  lt_trans (by norm_num : (0 : ℝ) < 1236 / 10000000) (semiweight_fiveFace_knot_gt idx)

/-- The strict forcing bound for Theorem 13.3 on the full cube. -/
theorem semiweight_fiveFace_gt (x : Fin 5 → ℝ) (hx : ∀ j, -2 ≤ x j ∧ x j ≤ 2) :
    1236 / 10000000 < semiweightData.form x :=
  semiweightData.form_gt semiweight_den_pos semiweight_knots_strictMono
    (by decide +kernel) (by decide +kernel) semiweight_fiveFace_knot_gt x hx

theorem semiweight_fiveFace_uniform_margin :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x : Fin 5 → ℝ, (∀ j, -2 ≤ x j ∧ x j ≤ 2) →
      δ ≤ semiweightData.form x :=
  ⟨1236 / 10000000, by norm_num, fun x hx => (semiweight_fiveFace_gt x hx).le⟩

end Semiweighted

end Paley.Tree
