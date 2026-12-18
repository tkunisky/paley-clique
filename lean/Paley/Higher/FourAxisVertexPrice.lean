/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.FourAxisFourFunctions
import all Paley.FreeProb.Rows7To12FromOpenWordCascade
import all Paley.Arithmetic.Toolkit.AdmissiblePaths
import all Paley.Tree.FreeProductRealization
import all Paley.Tree.FreeProductProjection
import all Paley.Tree.CliqueStateFaces
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
import all Paley.FreeProb.Rows7To12ModelComparisons
import all Paley.FreeProb.Rows7To12UnconditionalComparison
import Mathlib.Tactic

/-!
Precision, inverse and upper bound for the vertex contribution.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Higher.VertexTest

open Paley.Arithmetic AppendixAAdmissible AppendixAL2
open MellinByConference.Curve.Convolution.Vertex
open MellinBlocks.Radial (Token Script project extent)
open Paley.FreeProb Row5PunctureAndRuleCombinatorics Row5DetAndAltOpenPaths Row5SineDiagonalization
open AmalgamatedCentering Row10AndRow7OpenWordBridge ChartToOpenPathComparison
open Rows6And8And10ChartBridge QuartetFreeMoments
open Rows9And11And12OutlierSectorBridge CliqueFrameArithmeticBridge
open Paley.Tree Paley.Quartet Filter Topology Matrix
open scoped RealInnerProductSpace Matrix
open Rows7To12FromOpenWordCascadePush (comboWord VWeight)
open Rows7To12ModelComparisonsPush (coordinate vfun extend_eq meanV Box Four FourV atBox box_ext
  box_mul constantFour)
open Row12FromOpenWordBridge Row12AndRows911BulkMomentsPush
open Row12TwoCopyOperatorBridge WeightedInverse Row12IndependentMarkBridge
open Realization MeasureTheory
open SignedLines (quad quad_inner)
open scoped Matrix.Norms.Elementwise
open FourAxis

noncomputable section

variable (d : VertexTest) (ho : Rate)

theorem radial_precision_symm : SymOp (fourAct ho d.precision) :=
  four_symmetric ho d.precision fun z => (d.q_pos z).isHermitian

theorem radial_precision_pos : PosOp (fourAct ho d.precision) :=
  amplifyV_pos ho d.precision fun z => (d.q_pos z).posSemidef

theorem radial_precision_green (x : Column 4 (Space ho)) :
    fourAct ho d.precision (fourAct ho d.green x) = x := by
  have he : d.precision * d.green = constantFour 1 := by
    apply box_ext
    intro z
    rw [box_mul]
    exact Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (d.q_pos z).det_pos.ne')
  rw [← four_mul, he, constantFour_act, matrixLift_one]

theorem radial_precision_compression (v : Column 4 (Space ho)) :
    let w := diagAct (away ho) v
    ⟪w, fourAct ho d.precision w⟫ = ⟪w, matrixLift d.averageQ w⟫ := by
  intro w
  simp only [PiLp.inner_apply, fourAct, matrixLift, inner_sum, real_inner_smul_right]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [← d.precision_mean]
  exact V_compression ho (d.precision i j) (v i) (v j)

theorem radial_price_form (v : Column 4 (Space ho)) :
    let z := matrixLift d.R v
    ⟪v, fourAct ho d.price v⟫ = ⟪v, z⟫ - ⟪z, fourAct ho d.green z⟫ := by
  have hs (M N : FourV) : fourAct ho (M - N) v = fourAct ho M v - fourAct ho N v := by
    ext i
    simp [fourAct, Finset.sum_sub_distrib]
  dsimp only
  rw [price, hs, four_mul, four_mul, constantFour_act, constantFour_act,
    inner_sub_right, matrixLift_symm d.Rpos.isHermitian v (fourAct ho d.green _)]

theorem radial_outer (v : Column 4 (Space ho)) :
    ⟪v, fourAct ho d.price v⟫ ≤ quad d.R (fun i => starts ho (v i)) := by
  let w := diagAct (away ho) v
  let z := matrixLift d.R v
  have hw : ⟪w, fourAct ho d.precision w⟫ ≤ ⟪w, z⟫ := by
    have hh : ⟪w, matrixLift d.R w⟫ = ⟪w, z⟫ := by
      unfold w z
      rw [← matrixLift_comm, ← diagAct_symm (away_proj ho).symm, diagAct_idem (away_proj ho)]
    have h : (d.R - d.averageQ).PosSemidef := d.mean.posSemidef
    exact (d.radial_precision_compression ho v).trans_le ((matrixLift_le h w).trans_eq hh)
  have hp := d.radial_precision_pos ho (fourAct ho d.green z - w)
  have he : fourAct ho d.precision (fourAct ho d.green z - w) = z - fourAct ho d.precision w := by
    apply ext_inner_left ℝ
    intro x
    rw [← d.radial_precision_symm, inner_sub_right, d.radial_precision_symm,
      d.radial_precision_green, d.radial_precision_symm,
      inner_sub_right]
  rw [he, inner_sub_left, inner_sub_right, inner_sub_right, ← d.radial_precision_symm,
      d.radial_precision_green,
    real_inner_comm w z, real_inner_comm z (fourAct ho d.green z)] at hp
  have hm : matrixLift d.R (diagAct (starts ho) v) =
      matrixLift d.R v - matrixLift d.R w := by
    ext
    simp [matrixLift, starts, w, diagAct, smul_sub, Finset.sum_sub_distrib]
  change _ ≤ quad d.R (diagAct (starts ho) v)
  rw [quad_inner, diagAct_symm (starts_proj ho).symm, matrixLift_comm,
    diagAct_idem (starts_proj ho), d.radial_price_form, hm, inner_sub_right]
  apply sub_le_sub_left
  rw [← matrixLift_symm d.Rpos.isHermitian, real_inner_comm]
  change ⟪w, z⟫ ≤ ⟪z, fourAct ho d.green z⟫
  linarith only [hw, hp]

theorem radial_energy_action (v : Column 4 (Space ho)) :
    ⟪v, fourAct ho d.energy v⟫ = ⟪v, fourAct ho d.price v⟫ - quad d.H v := by
  have hs (M N : FourV) : fourAct ho (M - N) v = fourAct ho M v - fourAct ho N v := by
    ext i
    simp [fourAct, Finset.sum_sub_distrib]
  rw [energy, hs, constantFour_act, inner_sub_right, quad_inner]

end

end Paley.Higher.VertexTest
