/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.Row13SignedAverage
public import Paley.Higher.TreeComparisonFromFreeProb
import all Paley.Higher.TreeComparisonFromFreeProb
import Mathlib.Tactic

/-!
The Row 13 matrix on the continuous vertex algebra

Compress the original polynomial before taking its inverse.
The semicircle mean is therefore the same matrix as in the certificate.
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

open Realization MeasureTheory Row12AndRows911BulkMomentsPush
open Row12IndependentMarkBridge
open FinalTreeComparisonFromFreeProbPush (amplifyV_pos clipped_integrable)
open scoped Matrix.Norms.Elementwise

def q13 (z : Box) := row13V (z / 2)

theorem q13_pos (z : Box) : (q13 z).PosDef :=
  row13_V_posDef _ ⟨by linarith [z.property.1], by linarith [z.property.2]⟩

theorem q13_cont : Continuous q13 := by
  unfold q13 row13V chebEval
  exact continuous_finsetSum _ fun k _ => ((continuous_chebHalf k).comp
    (by fun_prop : Continuous fun z : Box => 2 * ((z : ℝ) / 2))).smul continuous_const

theorem q13_inv_cont : Continuous fun z => (q13 z)⁻¹ := by
  refine continuous_iff_continuousAt.mpr fun z => ?_
  exact (continuousAt_matrix_inv (q13 z) (by
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ (q13_pos z).det_pos.ne')).comp
      (f := q13) (x := z) q13_cont.continuousAt

def precision : FourV := entries q13 q13_cont

def green : FourV := entries (fun z => (q13 z)⁻¹) q13_inv_cont

def price : FourV := constantFour row13R - constantFour row13R * green * constantFour row13R

theorem price_eq (z : Box) :
    atBox price z = twoCopiesG row13R (q13 z)⁻¹ := by
  have hs (M N : FourV) : atBox (M - N) z = atBox M z - atBox N z := rfl
  rw [price, hs, box_mul, box_mul]
  rfl

theorem precision_symm : SymOp (fourAct ho precision) :=
  four_symm ho precision fun z => (q13_pos z).isHermitian

theorem precision_pos : PosOp (fourAct ho precision) :=
  amplifyV_pos ho precision fun z => (q13_pos z).posSemidef

theorem precision_green (x : Column 4 (Space ho)) :
    fourAct ho precision (fourAct ho green x) = x := by
  have he : precision * green = constantFour 1 := by
    apply box_ext
    intro z
    rw [box_mul]
    exact Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (q13_pos z).det_pos.ne')
  rw [← four_mul, he, constantFour_act, matrixLift_one]

def averageQ := ∫ t in (-2 : ℝ)..2, Quartet.semicircleDensity t • row13V (t / 2)

theorem precision_mean (i k : Fin 4) : meanV (precision i k) = averageQ i k := by
  let L : Four →L[ℝ] ℝ :=
    { Matrix.entryLinearMap ℝ ℝ i k with
      cont := (continuous_apply k).comp (continuous_apply i) }
  have he : averageQ = ∫ t, q13 (clip t) ∂semicircle := by
    rw [averageQ, ← semicircle_integral]
    apply integral_congr_ae
    filter_upwards [semicircle_interval] with t ht
    rw [q13, clip_eq ht]
  rw [he]
  exact L.integral_comp_comm (clipped_integrable q13_cont)

theorem precision_compression (v : Column 4 (Space ho)) :
    let w := diagAct (away ho) v
    ⟪w, fourAct ho precision w⟫ = ⟪w, matrixLift averageQ w⟫ := by
  intro w
  simp only [PiLp.inner_apply, fourAct, matrixLift, inner_sum, real_inner_smul_right]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [← precision_mean]
  exact V_compression ho (precision i j) (v i) (v j)

theorem price_form (v : Column 4 (Space ho)) :
    let z := matrixLift row13R v
    ⟪v, fourAct ho price v⟫ = ⟪v, z⟫ - ⟪z, fourAct ho green z⟫ := by
  have hs (M N : FourV) : fourAct ho (M - N) v = fourAct ho M v - fourAct ho N v := by
    ext i
    simp [fourAct, Finset.sum_sub_distrib]
  dsimp only
  rw [price, hs, four_mul, four_mul, constantFour_act, constantFour_act,
    inner_sub_right, matrixLift_symm row13_R_posDef.isHermitian v (fourAct ho green _)]

theorem outer13 (v : Column 4 (Space ho)) :
    ⟪v, fourAct ho price v⟫ ≤ quad row13R (fun i => starts ho (v i)) := by
  let w := diagAct (away ho) v
  let z := matrixLift row13R v
  have hw : ⟪w, fourAct ho precision w⟫ ≤ ⟪w, z⟫ := by
    have hh : ⟪w, matrixLift row13R w⟫ = ⟪w, z⟫ := by
      unfold w z
      rw [← matrixLift_comm, ← diagAct_symm (away_proj ho).symm, diagAct_idem (away_proj ho)]
    have h : (row13R - averageQ).PosSemidef := row13_R_sub_semicircle_posDef.posSemidef
    exact (precision_compression ho v).trans_le ((matrixLift_le h w).trans_eq hh)
  have hp := precision_pos ho (fourAct ho green z - w)
  have he : fourAct ho precision (fourAct ho green z - w) = z - fourAct ho precision w := by
    apply ext_inner_left ℝ
    intro x
    rw [← precision_symm, inner_sub_right, precision_symm, precision_green, precision_symm,
      inner_sub_right]
  rw [he, inner_sub_left, inner_sub_right, inner_sub_right, ← precision_symm, precision_green,
    real_inner_comm w z, real_inner_comm z (fourAct ho green z)] at hp
  have hm : matrixLift row13R (diagAct (starts ho) v) =
      matrixLift row13R v - matrixLift row13R w := by
    ext
    simp [matrixLift, starts, w, diagAct, smul_sub, Finset.sum_sub_distrib]
  change _ ≤ quad row13R (diagAct (starts ho) v)
  rw [quad_inner, diagAct_symm (starts_proj ho).symm, matrixLift_comm,
    diagAct_idem (starts_proj ho), price_form, hm, inner_sub_right]
  apply sub_le_sub_left
  rw [← matrixLift_symm row13_R_posDef.isHermitian, real_inner_comm]
  change ⟪w, z⟫ ≤ ⟪z, fourAct ho green z⟫
  linarith only [hw, hp]

end

end Paley.Higher.SignedLines
