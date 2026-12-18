/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.Row13DeterministicPencil

import Mathlib.Tactic

/-!
The root form in the four source coordinates

Only the constant and the average over the four neighbors enter the root charge.
The order of those neighbors can be arbitrary.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Higher.SignedLines

open Paley.FreeProb Rows7To12ModelComparisonsPush
open Paley.Tree
open scoped RealInnerProductSpace

noncomputable section

variable (ho : Rows6To23.OpenWordCancellationStmt)

open Cholesky Row13Tree Finset

section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def foldRoot (i : Fin 10) : Fin 4 :=
  ⟨2 * weight i + i.val % 2, by unfold weight; split <;> omega⟩

def gather (x : Fin 10 → H) (a : Fin 4) :=
  ∑ i, if foldRoot i = a then ((4 : ℝ) ^ weight i)⁻¹ • x i else 0

theorem sum_four {ι κ μ ν : Type*} [Fintype ι] [Fintype κ] [Fintype μ] [Fintype ν]
    (f : ι → κ → μ → ν → ℝ) :
    ∑ i, ∑ j, ∑ k, ∑ l, f i j k l = ∑ k, ∑ l, ∑ i, ∑ j, f i j k l := by
  conv_lhs =>
    arg 2; ext i; rw [sum_triple]
  rw [sum_triple]

theorem gather_form (v : ℕ → H) :
    qform 10 (raw rootR) v = quad row13R (gather fun i => v i) := by
  rw [qform_eq]
  simp only [quad, scaled, Matrix.of_apply, root_R_eq, gather, sum_inner]
  simp only [inner_sum, mul_sum]
  conv_rhs => rw [sum_four]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rw [sum_eq_single (foldRoot i)]
  · rw [sum_eq_single (foldRoot j)]
    · simp only [ite_true, real_inner_smul_left, real_inner_smul_right, foldRoot, pow_add]
      ring
    · intro b _ hb; simp [Ne.symm hb]
    · simp
  · intro a _ ha; simp [Ne.symm ha]
  · simp

theorem quad_proj_mono {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (ha : A.PosSemidef)
    {P Q : H →L[ℝ] H} (hp : OrthoProj P) (hq : OrthoProj Q) (h : ∀ w, Q (P w) = P w)
    (v : Fin n → H) : quad A (fun i => P (v i)) ≤ quad A (fun i => Q (v i)) := by
  have hinner (x y : H) :
      ⟪Q x - P x,Q y - P y⟫ = ⟪Q x,Q y⟫ - ⟪P x,P y⟫ := by
    rw [inner_sub_left, inner_sub_right, inner_sub_right, hq.symm x (P y), h,
      ← hq.symm (P x) y, h, hp.symm x y, hp.symm x (P y), hp.idem]
    ring
  have hpos := quad_pos ha (fun i => Q (v i) - P (v i))
  simpa only [quad, hinner, mul_sub, sum_sub_distrib, sub_nonneg] using hpos

def bundle (x : Fin 2 → H) (y : Fin 2 → H) : Fin 4 → H :=
  ![x 0, x 1, y 0, y 1]

theorem gather_eq (v : Fin 10 → H) :
    gather v = bundle (fun i => v ⟨i.val, by omega⟩)
      (fun i => (1 / 4 : ℝ) • ∑ r : Fin 4, v ⟨2 + 2 * r.val + i.val, by omega⟩) := by
  funext a
  fin_cases a <;>
    simp (config := { decide := true }) [gather, bundle, Fin.sum_univ_succ, smul_add, weight]
end

def source (x : Inputs ho) := bundle x (fun i => meanStep ho (x i))

def rootVector (x : Inputs ho) (σ : Label) (i : Fin 10) :=
  atNodes ho 4 σ x (rootIndex i)

theorem root_zero (x : Inputs ho) (σ : Label) (a : Fin 2) :
    rootVector ho x σ ⟨a.val, by omega⟩ = proj ho (.inl none) (x a) := by
  fin_cases a <;> change proj ho (.inl none) (travel ho [] _) = _ <;>
    rw [travel_nil, one_apply_eq_self] <;> rfl

theorem root_step (x : Inputs ho) (σ : Label) (a : Fin 2) (i : Color) :
    rootVector ho x σ ⟨2 + 2 * i.val + a.val, by omega⟩ =
      proj ho (.inl none) (step ho (σ i) (x a)) := by
  have h : ∀ b : Fin 2, ∀ j : Color,
      cell 4 (rootIndex (2 + 2 * j.val + b.val) / 2) = [j] ∧
      coord (rootIndex (2 + 2 * j.val + b.val)) = b := by decide +kernel
  unfold rootVector atNodes packet
  rw [(h a i).1, (h a i).2, marked, List.map_cons, List.map_nil, travel_cons,
    travel_nil, mul_one]
  rfl

theorem gather_root (x : Inputs ho) (σ : Label) :
    gather (rootVector ho x σ) = fun i => proj ho (.inl none) (source ho x i) := by
  rw [gather_eq]
  simp_rw [root_zero, root_step, ← map_sum, ← map_smul]
  have h (a : Fin 2) : ∑ i : Color, step ho (σ i) (x a) = ∑ i : Color, step ho i (x a) :=
    Equiv.sum_comp σ (fun i => step ho i (x a))
  simp_rw [h]
  funext i
  fin_cases i <;> simp [source, bundle, meanStep, _root_.smul_apply, _root_.sum_apply]

theorem root_price (x : Inputs ho) (σ : Label) :
    rootPrice x σ = quad row13R (fun i => proj ho (.inl none) (source ho x i)) := by
  rw [rootPrice, gather_form, ← gather_root ho x σ]
  rfl

theorem root_bound (x : Inputs ho) :
    quad row13R (fun i => starts ho (source ho x i)) +
      (∑ a, signedCost ho x a) / 6 ≤ polynomialForm ho x := by
  have h := comparison_forms ho x
  simp only [root_price, sum_const, card_univ, labels_card, nsmul_eq_mul, Nat.cast_ofNat] at h
  have e := sum_axis (signedCost ho x)
  have hh := quad_proj_mono row13_R_posDef.posSemidef (starts_proj ho)
    (proj_ortho ho (.inl none)) (proj_vertex ho) (source ho x)
  linarith only [h, e, hh]

end

end Paley.Higher.SignedLines
