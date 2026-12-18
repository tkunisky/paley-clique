/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.SignedLineResolvent
import all Paley.Tree.FreeProductProjection
import all Paley.Higher.LobattoQuadratureBound
import Mathlib.Tactic

/-!
# The signed matrix comparison at each point of the axis

Normalize the two-coordinate pencil. Apply the scalar inequality in its
diagonal basis and undo the change of variables on the dual vectors.
The certified Schur bound then absorbs the cost on tails.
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

open scoped Kronecker Matrix.Norms.Elementwise

open Matrix

theorem diagonal_dual {n : ℕ} (t : Fin n → ℝ) (ht : ∀ i, |t i| < 1 / 2)
    (x y : Column n (Space ho)) :
    2 * ⟪x, diagAct (lineAway ho) y⟫ ≤
      ⟪x,x⟫ - ⟪x, matrixLift (diagonal t) (diagAct (signedMean ho) x)⟫ +
      ⟪diagAct (lineAway ho) y, matrixLift (diagonal (fun i => discreteValue (t i)))
        (diagAct (lineAway ho) y)⟫ := by
  rw [lift_diag, lift_diag, PiLp.inner_apply, PiLp.inner_apply, Finset.mul_sum,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply sum_le_sum
  intro i _
  have h := signed_scalar ho (ht i) (x i) (y i)
  rw [linePencil, _root_.sub_apply, one_apply_eq_self, _root_.smul_apply, inner_sub_right,
    real_inner_smul_right] at h
  exact h

theorem pencil_dual {n : ℕ} {A B P : Square n} {t : Fin n → ℝ}
    (hu : IsUnit P) (ha : Pᴴ * A * P = 1) (hb : Pᴴ * B * P = diagonal t)
    (ht : ∀ i, |t i| < 1 / 2) (x y : Column n (Space ho)) :
    2 * ⟪x, diagAct (lineAway ho) y⟫ ≤
      ⟪x,matrixLift A x⟫ - ⟪x, matrixLift B (diagAct (signedMean ho) x)⟫ +
      ⟪diagAct (lineAway ho) y, matrixLift (P * diagonal (fun i => discreteValue (t i)) * Pᴴ)
        (diagAct (lineAway ho) y)⟫ := by
  obtain ⟨v, rfl⟩ : ∃ v, x = matrixLift P v := ⟨_, (matrixLift_inv hu x).symm⟩
  rw [matrixLift_comm, lift_congr, ha, matrixLift_one, lift_congr, hb,
    matrixLift_adjoint P v, ← matrixLift_comm]
  have e : ∀ u : Column n (Space ho),
      ⟪u, matrixLift (P * diagonal (fun i => discreteValue (t i)) * Pᴴ) u⟫ =
      ⟪matrixLift Pᴴ u, matrixLift (diagonal (fun i => discreteValue (t i))) (matrixLift Pᴴ u)⟫ :=
    fun u => by rw [lift_congr, conjTranspose_conjTranspose]
  rw [e, ← matrixLift_comm (lineAway ho)]
  exact diagonal_dual ho t ht _ _

theorem pencil_bound {n : ℕ} {A B T : Square n} (hT : T.PosDef)
    (hm : (A - (2 : ℝ) • B).PosDef) (hp : (A + (2 : ℝ) • B).PosDef)
    (htest : (T⁻¹ - (((1 : Square 10) ⊗ₖ A - lobattoOperator 10 ⊗ₖ B)⁻¹).submatrix
      (fun i => (0, i)) (fun i => (0, i))).PosDef) (x : Column n (Space ho)) :
    ⟪x, matrixLift T (diagAct (lineAway ho) x)⟫ ≤
      ⟪x, matrixLift A x⟫ - ⟪x, matrixLift B (diagAct (signedMean ho) x)⟫ := by
  obtain ⟨P, t, hu, ha, hb, ht⟩ := lobatto_pencil_basis hm hp
  have h := (discrete_pencil (lobattoOperator_isHermitian 10) lobatto_eigenvalues_mem
    hu ha hb ht).2
  rw [h] at htest
  let y := matrixLift T (diagAct (lineAway ho) x)
  have hy : diagAct (lineAway ho) y = y := by
    rw [show y = _ from rfl, matrixLift_comm, diagAct_idem (lineAway_proj ho)]
  have he : ⟪y, matrixLift T⁻¹ y⟫ = ⟪x,y⟫ := by
    have hinv : matrixLift T⁻¹ y = diagAct (lineAway ho) x :=
      matrixLift_inv_left hT.isUnit _
    rw [hinv, ← diagAct_symm (lineAway_proj ho).symm, hy, real_inner_comm]
  have hv := pencil_dual ho hu ha hb ht x y
  rw [hy] at hv
  have hle := matrixLift_le htest.posSemidef y
  rw [he] at hle
  change ⟪x,y⟫ ≤ _
  unfold discreteValue at hv
  linarith only [hv, hle]

theorem matrix_signed (s : ℝ) (hs : s ∈ Set.Icc (-1 : ℝ) 1) (x : Column 2 (Space ho)) :
    ⟪x, matrixLift row13Coupling (diagAct (signedMean ho) x)⟫ ≤
      ⟪x, matrixLift (row13DEval s) x⟫ +
      ⟪x, matrixLift (row13T s) (diagAct (lineStart ho) x)⟫ := by
  have hh := (row13_continuous_signed_bound s hs).1
  have hp := hh (-2) (by constructor <;> norm_num)
  rw [neg_smul, sub_neg_eq_add] at hp
  have h := pencil_bound ho (row13_T_posDef s hs)
    (hh 2 (by constructor <;> norm_num)) hp (row13_discrete_signed_bound s hs).2 x
  have hsum (A B : Square 2) : matrixLift (A+B) x = matrixLift A x + matrixLift B x := by
    ext i
    simp [matrixLift, add_smul, sum_add_distrib]
  have hspl : matrixLift (row13T s) (diagAct (lineStart ho) x) =
      matrixLift (row13T s) x - matrixLift (row13T s) (diagAct (lineAway ho) x) := by
    ext i
    simp [matrixLift, diagAct, lineStart, smul_sub, sum_sub_distrib]
  rw [hsum, inner_add_right] at h
  rw [hspl, inner_sub_right]
  linarith only [h]

def evalForm {n : ℕ} (M : Square n) (L : Op ho) (x : Fin n → Space ho) :=
  ∑ a, ∑ b, M a b * ⟪x a,L (x b)⟫

theorem evalForm_inner {n : ℕ} (M : Square n) (L : Op ho) (x : Column n (Space ho)) :
    evalForm ho M L x = ⟪x, matrixLift M (diagAct L x)⟫ := by
  simp only [evalForm, matrixLift, PiLp.inner_apply, diagAct, inner_sum, real_inner_smul_right]

theorem signed_pointwise (s : ℝ) (hs : s ∈ Set.Icc (-1 : ℝ) 1) (x : Inputs ho) :
    evalForm ho row13Coupling (signedMean ho) x ≤
      evalForm ho (row13DEval s) 1 x + evalForm ho (row13T s) (lineStart ho) x := by
  let y : Column 2 (Space ho) := WithLp.toLp 2 x
  have h := matrix_signed ho s hs y
  have he : diagAct 1 y = y := by ext i; rfl
  rw [show x = y.ofLp from rfl, evalForm_inner, evalForm_inner, evalForm_inner, he]
  exact h

end

end Paley.Higher.SignedLines
