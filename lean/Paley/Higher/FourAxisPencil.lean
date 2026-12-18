/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.FourAxisScalarCost
public import Paley.Higher.WideChainComparison
import all Paley.FreeProb.Rows7To12FromOpenWordCascade
import all Paley.Arithmetic.Toolkit.AdmissiblePaths
import all Paley.Tree.FreeProductRealization
import all Paley.Tree.FreeProductProjection
import all Paley.Higher.LobattoQuadratureBound
import all Paley.Tree.CliqueStateFaces
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric

import Mathlib.Tactic

/-!
The old signed shift on the enlarged space.
The ten-node matrix comparison follows Row13SignedPointwise and WideChainComparison.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Higher.FourAxis

open Paley.Arithmetic AppendixAAdmissible AppendixAL2
open MellinByConference.Curve.Convolution.Vertex
open MellinBlocks.Radial (Token Script project extent)
open Paley.FreeProb Row5PunctureAndRuleCombinatorics Row5DetAndAltOpenPaths Row5SineDiagonalization
open AmalgamatedCentering Row10AndRow7OpenWordBridge ChartToOpenPathComparison
open Rows6And8And10ChartBridge QuartetFreeMoments
open Rows9And11And12OutlierSectorBridge CliqueFrameArithmeticBridge
open Paley.Tree Paley.Quartet Filter Topology Matrix
open scoped RealInnerProductSpace Matrix
open SignedLines (discreteValue)
open WideCert (corner chain)

noncomputable section

attribute [local instance] instPrime
open UniformSpace

variable (ho : Rate)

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
  have h := signed_scalar ho false (old_compression ho) (ht i) (x i) (y i)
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

theorem endpoint {n : ℕ} {A B : Square n}
    (hm : (A - (2 : ℝ) • B).PosDef) (hp : (A + (2 : ℝ) • B).PosDef)
    (x : Column n (Space ho)) :
    ⟪x, matrixLift B (diagAct (signedMean ho) x)⟫ ≤ ⟪x, matrixLift A x⟫ := by
  obtain ⟨P, t, hu, ha, hb, ht⟩ := lobatto_pencil_basis hm hp
  have h := pencil_dual ho hu ha hb ht x 0
  have hz : diagAct (k := n) (lineAway ho) 0 = 0 := by ext i; exact map_zero _
  rw [hz, inner_zero_right, inner_zero_left, mul_zero, add_zero, sub_nonneg] at h
  exact h

theorem chain_bound
    {A B T : Square 12} (ht : T.PosDef) (hs : (chain A B T).PosDef)
    (x : Column 12 (Space ho)) :
    ⟪x, matrixLift T (diagAct (lineAway ho) x)⟫ ≤
      ⟪x, matrixLift A x⟫ - ⟪x, matrixLift B (diagAct (signedMean ho) x)⟫ := by
  obtain ⟨hk, hstrict⟩ := corner ht hs
  have hnode := posDef_at_lobatto_node (lobattoOperator_isHermitian 10) hk
  obtain ⟨i, hi⟩ := lobatto_endpoints.1
  obtain ⟨j, hj⟩ := lobatto_endpoints.2
  have hp := hnode i
  have hm := hnode j
  rw [hi, neg_smul, sub_neg_eq_add] at hp
  rw [hj] at hm
  exact pencil_bound ho ht hm hp hstrict x

end

end Paley.Higher.FourAxis
