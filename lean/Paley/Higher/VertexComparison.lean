/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.Row13ChartBound
import all Paley.Higher.TreeComparisonFromFreeProb
import Mathlib.Tactic

/-!
Lifting a positive matrix polynomial with a semicircle mean bound
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Higher

open Paley.FreeProb Rows7To12ModelComparisonsPush Paley.Tree

open scoped Matrix.Norms.Elementwise

/-- Data needed to move the four-by-four comparison to vertex weights. -/
structure VertexTest where
  c : ℝ
  U : Square 2
  H : Square 4
  R : Square 4
  Q : ℝ → Square 4
  Qpos : ∀ s ∈ Set.Icc (-1 : ℝ) 1, (Q s).PosDef
  Qcont : Continuous fun z : Box => Q (z / 2)
  Rpos : R.PosDef
  mean : (R - ∫ t in (-2 : ℝ)..2, Quartet.semicircleDensity t • Q (t / 2)).PosDef

end Paley.Higher

namespace Paley.Higher.VertexTest

open Paley.FreeProb Rows7To12ModelComparisonsPush
open Paley.Tree Paley.Tree.Cholesky SignedLines
open Row13Tree (embed)
open scoped RealInnerProductSpace

noncomputable section

variable (d : VertexTest) (ho : Rows6To23.OpenWordCancellationStmt)

open Realization MeasureTheory Row12AndRows911BulkMomentsPush
open Row12IndependentMarkBridge
open FinalTreeComparisonFromFreeProbPush (amplifyV_pos clipped_integrable)
open scoped Matrix.Norms.Elementwise

def q (z : Box) := d.Q (z / 2)

theorem q_pos (z : Box) : (d.q z).PosDef :=
  d.Qpos _ ⟨by linarith [z.property.1], by linarith [z.property.2]⟩

theorem q_cont : Continuous d.q := d.Qcont

theorem q_inv_cont : Continuous fun z => (d.q z)⁻¹ := by
  refine continuous_iff_continuousAt.mpr fun z => ?_
  exact (continuousAt_matrix_inv (d.q z) (by
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ (d.q_pos z).det_pos.ne')).comp
      (f := d.q) (x := z) d.q_cont.continuousAt

def precision : FourV := entries d.q d.q_cont

def green : FourV := entries (fun z => (d.q z)⁻¹) d.q_inv_cont

def price : FourV := constantFour d.R - constantFour d.R * d.green * constantFour d.R

theorem price_eq (z : Box) :
    atBox d.price z = twoCopiesG d.R (d.q z)⁻¹ := by
  have hs (M N : FourV) : atBox (M - N) z = atBox M z - atBox N z := rfl
  rw [price, hs, box_mul, box_mul]
  rfl

theorem precision_symm : SymOp (fourAct ho d.precision) :=
  four_symm ho d.precision fun z => (d.q_pos z).isHermitian

theorem precision_pos : PosOp (fourAct ho d.precision) :=
  amplifyV_pos ho d.precision fun z => (d.q_pos z).posSemidef

theorem precision_green (x : Column 4 (Space ho)) :
    fourAct ho d.precision (fourAct ho d.green x) = x := by
  have he : d.precision * d.green = constantFour 1 := by
    apply box_ext
    intro z
    rw [box_mul]
    exact Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (d.q_pos z).det_pos.ne')
  rw [← four_mul, he, constantFour_act, matrixLift_one]

def averageQ := ∫ t in (-2 : ℝ)..2, Quartet.semicircleDensity t • d.Q (t / 2)

theorem precision_mean (i k : Fin 4) : meanV (d.precision i k) = d.averageQ i k := by
  let L : Four →L[ℝ] ℝ :=
    { Matrix.entryLinearMap ℝ ℝ i k with
      cont := (continuous_apply k).comp (continuous_apply i) }
  have he : d.averageQ = ∫ t, d.q (clip t) ∂semicircle := by
    rw [averageQ, ← semicircle_integral]
    apply integral_congr_ae
    filter_upwards [semicircle_interval] with t ht
    rw [q, clip_eq ht]
  rw [he]
  exact L.integral_comp_comm (clipped_integrable d.q_cont)

theorem precision_compression (v : Column 4 (Space ho)) :
    let w := diagAct (away ho) v
    ⟪w, fourAct ho d.precision w⟫ = ⟪w, matrixLift d.averageQ w⟫ := by
  intro w
  simp only [PiLp.inner_apply, fourAct, matrixLift, inner_sum, real_inner_smul_right]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [← d.precision_mean]
  exact V_compression ho (d.precision i j) (v i) (v j)

theorem price_form (v : Column 4 (Space ho)) :
    let z := matrixLift d.R v
    ⟪v, fourAct ho d.price v⟫ = ⟪v, z⟫ - ⟪z, fourAct ho d.green z⟫ := by
  have hs (M N : FourV) : fourAct ho (M - N) v = fourAct ho M v - fourAct ho N v := by
    ext i
    simp [fourAct, Finset.sum_sub_distrib]
  dsimp only
  rw [price, hs, four_mul, four_mul, constantFour_act, constantFour_act,
    inner_sub_right, matrixLift_symm d.Rpos.isHermitian v (fourAct ho d.green _)]

theorem outer (v : Column 4 (Space ho)) :
    ⟪v, fourAct ho d.price v⟫ ≤ quad d.R (fun i => starts ho (v i)) := by
  let w := diagAct (away ho) v
  let z := matrixLift d.R v
  have hw : ⟪w, fourAct ho d.precision w⟫ ≤ ⟪w, z⟫ := by
    have hh : ⟪w, matrixLift d.R w⟫ = ⟪w, z⟫ := by
      unfold w z
      rw [← matrixLift_comm, ← diagAct_symm (away_proj ho).symm, diagAct_idem (away_proj ho)]
    have h : (d.R - d.averageQ).PosSemidef := d.mean.posSemidef
    exact (d.precision_compression ho v).trans_le ((matrixLift_le h w).trans_eq hh)
  have hp := d.precision_pos ho (fourAct ho d.green z - w)
  have he : fourAct ho d.precision (fourAct ho d.green z - w) = z - fourAct ho d.precision w := by
    apply ext_inner_left ℝ
    intro x
    rw [← d.precision_symm, inner_sub_right, d.precision_symm, d.precision_green, d.precision_symm,
      inner_sub_right]
  rw [he, inner_sub_left, inner_sub_right, inner_sub_right, ← d.precision_symm, d.precision_green,
    real_inner_comm w z, real_inner_comm z (fourAct ho d.green z)] at hp
  have hm : matrixLift d.R (diagAct (starts ho) v) =
      matrixLift d.R v - matrixLift d.R w := by
    ext
    simp [matrixLift, starts, w, diagAct, smul_sub, Finset.sum_sub_distrib]
  change _ ≤ quad d.R (diagAct (starts ho) v)
  rw [quad_inner, diagAct_symm (starts_proj ho).symm, matrixLift_comm,
    diagAct_idem (starts_proj ho), d.price_form, hm, inner_sub_right]
  apply sub_le_sub_left
  rw [← matrixLift_symm d.Rpos.isHermitian, real_inner_comm]
  change ⟪w, z⟫ ≤ ⟪z, fourAct ho d.green z⟫
  linarith only [hw, hp]

def energy := d.price - constantFour d.H

theorem energy_eval (z : Box) :
    atBox d.energy z = twoCopiesG d.R (d.q z)⁻¹ - d.H := by
  change atBox d.price z - d.H = _
  rw [d.price_eq]

theorem energy_action (v : Column 4 (Space ho)) :
    ⟪v, fourAct ho d.energy v⟫ = ⟪v, fourAct ho d.price v⟫ - quad d.H v := by
  have hs (M N : FourV) : fourAct ho (M - N) v = fourAct ho M v - fourAct ho N v := by
    ext i
    simp [fourAct, Finset.sum_sub_distrib]
  rw [energy, hs, constantFour_act, inner_sub_right, quad_inner]

end

end Paley.Higher.VertexTest
