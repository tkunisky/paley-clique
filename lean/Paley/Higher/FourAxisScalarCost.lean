/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.FourAxisCubicResolvent
import all Paley.FreeProb.Rows7To12FromOpenWordCascade
import all Paley.Arithmetic.Toolkit.AdmissiblePaths
import all Paley.Tree.FreeProductRealization
import all Paley.Tree.FreeProductProjection
import all Paley.Tree.CliqueStateFaces
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric

import Mathlib.Tactic

/-!
Use the available coefficient on the orthogonal complement to pay for the cubic mean.
The last scalar condition is the determinant test for the three-node comparison.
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

noncomputable section

variable (ho : Rate)
local notation "A" => cubicMean ho
local notation "P" => oldProjection ho
local notation "H" => linePencil ho true
variable {t : ℝ}

theorem cubic_lower (ht : |t| < 1 / 2) {u : ℝ} (hu : 0 ≤ u)
    (hc : u * (1 - 7 / 2 * t ^ 2) ≤ 1 - 4 * t ^ 2) (x : Space ho) :
    u * ⟪P x,P x⟫ ≤ ⟪x,x⟫ - t * ⟪x,A x⟫ := by
  have hi := (linePencil_coercive ho true t).isUnit (by linarith)
  let r := Ring.inverse (H t) (P x)
  have hr : H t r = P x := op_inverse_apply hi _
  have h := cubic_inverse ho ht hr
  have hl : 0 < 1 - 4 * t ^ 2 := by
    nlinarith [sq_abs t, abs_nonneg t]
  have he : u * ⟪P x,r⟫ ≤ ⟪P x,P x⟫ := by
    apply le_of_mul_le_mul_left _ hl
    linarith only [mul_le_mul_of_nonneg_left h hu,
      mul_le_mul_of_nonneg_right hc (real_inner_self_nonneg (x := P x))]
  have hp := linePencil_positive ho true ht.le (x - u • r)
  have e : ⟪x,P x⟫ = ⟪P x,P x⟫ := by
    rw [(oldProjection_proj ho).symm, (oldProjection_proj ho).idem]
  rw [map_sub, map_smul, inner_sub_left, inner_sub_right, inner_sub_right,
    real_inner_smul_left, real_inner_smul_left, real_inner_smul_right,
    real_inner_smul_right, ← linePencil_symmetric ho true t r, hr, real_inner_comm (P x) r,
    real_inner_comm x (P x), e, cubic_action, inner_sub_right, real_inner_smul_right] at hp
  linarith only [hp, mul_le_mul_of_nonneg_left he hu]

structure ScalarTest (p s l : ℝ) : Prop where
  strict : 2 * |l| < s
  order : p ≤ s
  det : l ^ 2 * s ≤ p * (2 * s ^ 2 - 7 * l ^ 2)

theorem scalar_cost {p s l : ℝ} (h : ScalarTest p s l) (x : Space ho) :
    0 ≤ p * ⟪P x,P x⟫ + s * ⟪x - P x,x - P x⟫ + l * ⟪x,A x⟫ := by
  have hs : 0 < s := by linarith [abs_nonneg l, h.strict]
  have ht : |-l / s| < 1 / 2 := by
    rw [abs_div, abs_neg, abs_of_pos hs, div_lt_iff₀ hs]
    linarith [h.strict]
  have hu : 0 ≤ (s - p) / s := div_nonneg (sub_nonneg.mpr h.order) hs.le
  have hc : (s - p) / s * (1 - 7 / 2 * (-l / s) ^ 2) ≤ 1 - 4 * (-l / s) ^ 2 := by
    field_simp
    linarith only [h.det]
  have hd := cubic_lower ho ht hu hc x
  field_simp at hd
  have e : ⟪P x,P x⟫ = ⟪x,P x⟫ := by
    rw [(oldProjection_proj ho).symm, (oldProjection_proj ho).idem]
  rw [inner_sub_left, inner_sub_right, inner_sub_right, e, real_inner_comm x (P x)]
  rw [e] at hd
  linarith only [hd]

end

end Paley.Higher.FourAxis
