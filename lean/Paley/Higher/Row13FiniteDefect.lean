/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.SignedLineCubicMasks

import Mathlib.Tactic

/-!
The pair correction on a clique

The signed coupling is not assumed positive.
On the support of a clique chart the all-ones matrix agrees with I plus √q times X.
The resulting operator has norm tending to zero.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Higher.SignedLines

open Paley.FreeProb Paley.Quartet Paley.Spectral Paley.Tree
open CliqueFrameArithmeticBridge Row12TwoCopyOperatorBridge Row12FromOpenWordBridge
open Row12AndRows911BulkMomentsPush FiveFaceCliqueBridge
open Paley.Arithmetic Row5SineDiagonalization ChartToOpenPathComparison
open Filter Topology Matrix Finset
open scoped BigOperators

noncomputable section

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
variable {S : Finset (Option K)} {T : Option K × Option K × Option K}

def markError (K : Type) [Field K] [Fintype K] [DecidableEq K] : ChartMat K :=
  opBb K 1 - localX K * localX K + (1 / 4 : ℝ) • 1

def smallError (K : Type) [Field K] [Fintype K] [DecidableEq K] : ChartMat K :=
  let q := (Fintype.card K : ℝ)
  (9 / (4*q)) • 1 + (3 / (2 * Real.sqrt q)) • localX K

def errorSize (q : ℝ) := 9 / (4*q) + 3 / (2 * Real.sqrt q)

theorem smallError_norm (hq : Fintype.card K % 4 = 1) :
    matOpNormLe (smallError K) (errorSize (Fintype.card K)) := by
  let q := (Fintype.card K : ℝ)
  have h := matOpNormLe_add (matOpNormLe_smul (matOpNormLe_one (α := localSet K)) (9 / (4*q)))
    (matOpNormLe_smul (matOpNormLe_localX hq) (3 / (2 * Real.sqrt q)))
  rw [abs_of_nonneg (by unfold q; positivity : 0 ≤ 9 / (4*q)),
    abs_of_nonneg (by positivity : 0 ≤ 3 / (2 * Real.sqrt q)), mul_one, mul_one] at h
  exact h

theorem errorSize_limit : Tendsto errorSize atTop (𝓝 0) := by
  have h : Tendsto (fun p : ℝ => 9 / (4 * p)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_id.const_mul_atTop (by norm_num))
  have g : Tendsto (fun p : ℝ => 3 / (2 * Real.sqrt p)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.const_mul_atTop (by norm_num))
  unfold errorSize
  simpa only [zero_add] using h.add g

theorem mark_error_eq (hq : Fintype.card K % 4 = 1) (x y : localSet K)
    (hxy : x ≠ y → projConfR K (some x.val) (some y.val) = 1) :
    markError K x y = smallError K x y := by
  have e : opBb K 1 x y = opB0 K x y := by
    by_cases h : x = y
    · subst y; simp [opBb, opB1, opB0]
    · simp [opBb, opB1, hxy h]
  let q := (Fintype.card K : ℝ)
  have hq0 : 0 < q := by unfold q; positivity
  have h := congrArg (fun M : ChartMat K => M x y) (quarter_add_opB0_sub_localX_sq hq)
  change _ = ((9 / (4*q)) • (1 : ChartMat K) + (3 / (2 * Real.sqrt q)) • localX K) x y
  simp only [markError, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, e,
    Row12TwoCopyOperatorBridge.chartOnes, of_apply] at h ⊢
  have hc : 3 / (2 * Real.sqrt q) * localX K x y =
      3 / (2*q) * (1 - (1 : ChartMat K) x y) := by
    change _ * (1 / Real.sqrt q * projConfR K (some x.val) (some y.val)) = _
    by_cases he : x = y
    · subst y; simp [projConfR_diag hq]
    rw [hxy he, Matrix.one_apply_ne he, sub_zero, mul_one, mul_one]
    field_simp
    nlinarith [Real.sq_sqrt hq0.le]
  rw [hc]
  unfold q
  linear_combination h

theorem state_mark_error (hq : Fintype.card K % 4 = 1)
    (hc : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → projConfR K x y = 1) (f g : localSet K → ℝ) :
    state S (diagonal f * markError K * diagonal g) =
      state S (diagonal f * smallError K * diagonal g) := by
  rw [state_eq, state_eq]
  refine expect_congr rfl fun t ht => ?_
  simp only [dotProduct, mulVec, Finset.mul_sum, Matrix.mul_diagonal, Matrix.diagonal_mul]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  by_cases hi : cliqueChartVec S t i = 0
  · simp [hi]
  by_cases hj : cliqueChartVec S t j = 0
  · simp [hj]
  rw [mark_error_eq hq i j (projConfR_eq_one_of_cliqueChartVec hq hc ht hi hj)]

theorem vertex_box (hq : Fintype.card K % 4 = 1) (x : localSet K) :
    vertexV K x ∈ Set.Icc (-2 : ℝ) 2 :=
  abs_le.mp (AppendixAL2.abs_torusVertexV_le_two hq (localToUnit x))

theorem weight_diag (i : Fin 2) : (weights i).diag K = liftCol K shift i := by
  fin_cases i
  · exact Weight.diag_one
  · rfl

theorem weight_norm (hq : Fintype.card K % 4 = 1) (i : Fin 2) :
    matOpNormLe ((weights i).diag K) 3 := by
  apply matOpNormLe_diagonal (by norm_num)
  intro x
  have hx := vertex_box hq x
  obtain ⟨hl,hr,_⟩ := row13_params_valid
  fin_cases i
  · change |(1 : ℝ)| ≤ 3
    norm_num
  · change |vertexV K x - row13C| ≤ 3
    rw [abs_le]
    constructor <;> linarith [hx.1,hx.2]

def correctionFactor := ∑ i, ∑ j, |(4 / 3) * row13Coupling i j| * 9

def correctionMatrix (K : Type) [Field K] [Fintype K] [DecidableEq K] : ChartMat K :=
  ∑ i, ∑ j, (4 / 3 * row13Coupling i j) •
    ((weights i).diag K * markError K * (weights j).diag K)

theorem state_correction (hq : Fintype.card K % 4 = 1)
    (hc : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → projConfR K x y = 1) (hn : 5 ≤ S.card) :
    -(correctionFactor * errorSize (Fintype.card K)) ≤ state S (correctionMatrix K) := by
  simp only [correctionFactor, correctionMatrix, map_sum, sum_mul, ← sum_neg_distrib]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  let m := 4 / 3 * row13Coupling i j
  have he : state S ((weights i).diag K * markError K * (weights j).diag K) =
      state S ((weights i).diag K * smallError K * (weights j).diag K) :=
    state_mark_error hq hc _ _
  have hd := matOpNormLe_smul (matOpNormLe_mul (matOpNormLe_mul (weight_norm hq i)
    (smallError_norm hq)) (weight_norm hq j)) m
  rw [map_smul, he, ← map_smul]
  refine le_trans ?_ (state_bound hd (state_unit hq hc hn))
  exact le_of_eq (by unfold m; ring)

theorem correction_terms (i j : Fin 2) :
    (∑ k : Fin 3, (terms (.inl (i,j,k))).1 • run K 1 (terms (.inl (i,j,k))).2) =
      (4 / 3 * row13Coupling i j) •
        ((weights i).diag K * markError K * (weights j).diag K) := by
  simp [Fin.sum_univ_three, terms, run, markError, Weight.diag_mul, Weight.diag_one,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc, smul_add, smul_smul,
    div_eq_mul_inv, sub_eq_add_neg]

end

end Paley.Higher.SignedLines
