/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.VertexPairLink
public import Paley.Higher.Row13FiniteDefect
import Mathlib.Tactic

/-!
Estimating the correction from the marked pair kernel
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Higher.VertexTest

open Paley.FreeProb Paley.Quartet Paley.Spectral Paley.Tree
open CliqueFrameArithmeticBridge Row12TwoCopyOperatorBridge Row12FromOpenWordBridge
open Row12AndRows911BulkMomentsPush FiveFaceCliqueBridge
open Paley.Arithmetic Row5SineDiagonalization ChartToOpenPathComparison
open Filter Topology Matrix Finset
open scoped BigOperators

noncomputable section

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
variable {S : Finset (Option K)} {T : Option K × Option K × Option K}

open Rows7To12ModelComparisonsPush Realization
open SignedLines

variable (d : VertexTest)

theorem weight_diag (i : Fin 2) : (d.weights i).diag K = liftCol K d.shift i := by
  fin_cases i
  · exact Weight.diag_one
  · rfl

theorem weight_norm (habs : |d.c| ≤ 1) (hq : Fintype.card K % 4 = 1) (i : Fin 2) :
    matOpNormLe ((d.weights i).diag K) 3 := by
  apply matOpNormLe_diagonal (by norm_num)
  intro x
  have hx := vertex_box hq x
  obtain ⟨hl,hr⟩ := abs_le.mp habs
  fin_cases i
  · change |(1 : ℝ)| ≤ 3
    norm_num
  · change |vertexV K x - d.c| ≤ 3
    rw [abs_le]
    constructor <;> linarith [hx.1,hx.2]

def correctionFactor := ∑ i, ∑ j, |(4 / 3) * d.U i j| * 9

def correctionMatrix (K : Type) [Field K] [Fintype K] [DecidableEq K] : ChartMat K :=
  ∑ i, ∑ j, (4 / 3 * d.U i j) •
    ((d.weights i).diag K * markError K * (d.weights j).diag K)

theorem state_correction (habs : |d.c| ≤ 1) (hq : Fintype.card K % 4 = 1)
    (hc : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → projConfR K x y = 1) (hn : 5 ≤ S.card) :
    -(d.correctionFactor * errorSize (Fintype.card K)) ≤ state S (d.correctionMatrix K) := by
  simp only [correctionFactor, correctionMatrix, map_sum, sum_mul, ← sum_neg_distrib]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  let m := 4 / 3 * d.U i j
  have he : state S ((d.weights i).diag K * markError K * (d.weights j).diag K) =
      state S ((d.weights i).diag K * smallError K * (d.weights j).diag K) :=
    state_mark_error hq hc _ _
  have hd := matOpNormLe_smul (matOpNormLe_mul (matOpNormLe_mul (d.weight_norm habs hq i)
    (smallError_norm hq)) (d.weight_norm habs hq j)) m
  rw [map_smul, he, ← map_smul]
  refine le_trans ?_ (state_bound hd (state_unit hq hc hn))
  exact le_of_eq (by unfold m; ring)

theorem correction_terms (i j : Fin 2) :
    (∑ k : Fin 3, (d.terms (.inl (i,j,k))).1 • run K 1 (d.terms (.inl (i,j,k))).2) =
      (4 / 3 * d.U i j) •
        ((d.weights i).diag K * markError K * (d.weights j).diag K) := by
  simp [Fin.sum_univ_three, terms, run, markError, Weight.diag_mul, Weight.diag_one,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc, smul_add, smul_smul,
    div_eq_mul_inv, sub_eq_add_neg]

end

end Paley.Higher.VertexTest
