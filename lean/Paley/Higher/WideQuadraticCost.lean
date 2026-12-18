/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.WideSignedSignals

import Mathlib.Tactic

/-!
# The cost of eliminating the eight auxiliary inputs

The same inverse matrix occurs in the model inequality and in the
finite completion of squares.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Higher.WideCert

open Paley.FreeProb Rows7To12ModelComparisonsPush
open Paley.Tree Paley.Tree.Cholesky SignedLines Finset
open scoped RealInnerProductSpace

noncomputable section

variable (ho : Rows6To23.OpenWordCancellationStmt)

open PairCert (Vec Mat mode mode_zero mode_one scalar sideValue affine
  offLine combo_op cut delta timesShift)

section Cost

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def mix (A : Square n) (x : Fin n → E) (i : Fin n) := ∑ j, A i j • x j

def invCost (M : Square n) (v : Fin n → E) : ℝ :=
  ∑ i, ∑ j, M⁻¹ i j * ⟪v i, v j⟫

theorem solve {M : Square n} (h : M.PosDef) (x : Fin n → E) (i : Fin n) :
    mix M (mix M⁻¹ x) i = x i := by
  have he : M * M⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp h.isUnit)
  simp only [mix, smul_sum, smul_smul]
  rw [sum_comm]
  simp only [← sum_smul, ← Matrix.mul_apply, he, Matrix.one_apply, ite_smul,
    zero_smul, one_smul, sum_ite_eq, mem_univ, ↓reduceIte]

theorem cost_eq (M : Square n) (v : Fin n → E) :
    invCost M v = ∑ i, ⟪mix M⁻¹ v i, v i⟫ := by
  simp only [invCost, mix, sum_inner, real_inner_smul_left]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => congrArg _ (real_inner_comm _ _)

end Cost

theorem optimize {n : ℕ} {M : Square n} (h : M.PosDef) (v : Vec ho n) :
    let y := -mix M⁻¹ v
    evalForm ho M 1 y + 2 * (∑ i, ⟪y i, v i⟫) = -invCost M v := by
  have hm : evalForm ho M 1 (-mix M⁻¹ v) = invCost M v := by
    rw [cost_eq]
    conv_rhs => enter [2,i,3]; rw [← solve h v i]
    simp only [evalForm, Pi.neg_apply, inner_neg_left, one_apply_eq_self, inner_neg_right,
      neg_neg]
    simp only [mix, inner_sum, real_inner_smul_right]
  simp only [hm, Pi.neg_apply, inner_neg_left, sum_neg_distrib, cost_eq]
  ring

theorem discard (a : Axis) {r : ℝ} (hr : 0 ≤ r) (y : Vec ho 8) :
    0 ≤ evalForm ho (r • (1 : Square 8)) (offLine ho a) y := by
  simp only [evalForm, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one,
    mul_zero, ite_mul, zero_mul, sum_ite_eq, mem_univ, ite_true]
  exact sum_nonneg fun i _ => mul_nonneg hr (PairCert.off_nonneg ho a _)

open Matrix

variable {n : ℕ}

def form {ι : Type*} [Fintype ι] (M : Square n) (x : Fin n → ι → ℝ) :=
  ∑ i, ∑ j, M i j * (x i ⬝ᵥ x j)

theorem form_scalar (M : Square n) (x : Fin n → ℝ) :
    ∑ i, ∑ j, M i j * (x i * x j) = x ⬝ᵥ M *ᵥ x := by
  simp only [dotProduct, mulVec, Finset.mul_sum, mul_left_comm (x _) (M _ _)]

theorem complete_scalar {M : Square n} (h : M.PosDef) (x u : Fin n → ℝ) :
    0 ≤ x ⬝ᵥ M⁻¹ *ᵥ x + 2 * (u ⬝ᵥ x) + u ⬝ᵥ M *ᵥ u := by
  let v := M⁻¹ *ᵥ x
  have hv : M *ᵥ v = x := by
    rw [show v = _ from rfl, mulVec_mulVec,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp h.isUnit), one_mulVec]
  have hs : Mᵀ = M := by
    rw [← conjTranspose_eq_transpose_of_trivial]
    exact h.isHermitian
  have he : v ⬝ᵥ M *ᵥ u = u ⬝ᵥ x := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hs, hv, dotProduct_comm]
  have hh := h.posSemidef.dotProduct_mulVec_nonneg (v + u)
  simp only [star_trivial, mulVec_add, hv, add_dotProduct, dotProduct_add, he,
    dotProduct_comm v x] at hh
  change 0 ≤ x ⬝ᵥ v + _ + _
  linarith only [hh]

theorem complete_square {M : Square n} (h : M.PosDef) {ι : Type*} [Fintype ι]
    (x u : Fin n → ι → ℝ) :
    0 ≤ form M⁻¹ x + 2 * (∑ i, u i ⬝ᵥ x i) + form M u := by
  have hf (A : Square n) (v : Fin n → ι → ℝ) :
      form A v = ∑ t, (fun i => v i t) ⬝ᵥ A *ᵥ (fun i => v i t) := by
    simp only [← form_scalar]
    simp only [form, dotProduct, Finset.mul_sum]
    conv_rhs => rw [sum_triple]
  rw [hf, hf, show (∑ i, u i ⬝ᵥ x i) = ∑ t, (fun i => u i t) ⬝ᵥ (fun i => x i t)
    from sum_comm]
  simp only [Finset.mul_sum, ← sum_add_distrib]
  exact sum_nonneg fun _ _ => complete_scalar h _ _

end

end Paley.Higher.WideCert
