/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.FourAxisProductAmplify
import all Paley.FreeProb.Rows7To12FromOpenWordCascade
import all Paley.Arithmetic.Toolkit.AdmissiblePaths
import all Paley.Tree.FreeProductRealization
import all Paley.Tree.FreeProductProjection
import all Paley.Tree.CliqueStateFaces
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric

import Mathlib.Tactic

/-!
Average both endpoint inequalities. The resulting rule uses both signed operators.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Higher.FourAxis.ProductRule

open Paley.Arithmetic AppendixAAdmissible AppendixAL2
open MellinByConference.Curve.Convolution.Vertex
open MellinBlocks.Radial (Token Script project extent)
open Paley.FreeProb Row5PunctureAndRuleCombinatorics Row5DetAndAltOpenPaths Row5SineDiagonalization
open AmalgamatedCentering Row10AndRow7OpenWordBridge ChartToOpenPathComparison
open Rows6And8And10ChartBridge QuartetFreeMoments
open Rows9And11And12OutlierSectorBridge CliqueFrameArithmeticBridge
open Paley.Tree Paley.Quartet Filter Topology Matrix
open scoped RealInnerProductSpace Matrix
open Cholesky Row13Tree Finset
open Polynomial hiding degree
open scoped Kronecker Matrix.Norms.Elementwise

noncomputable section

namespace Rule

variable {n : ℕ} (r : Rule n) (ho : Rate)

local notation "P" => oldProjection ho
local notation "Y" => r.operator ho
local notation "S" => signedMean ho
local notation "J" => aeval (r.operator ho)
local notation "V" => Space ho

variable {d : ℕ}

local notation "W" => Column d (Space ho)

def cubicScore (A B C : Square d) (x : W) :=
  score ho A B x + ⟪x,matrixLift C (diagAct Y x)⟫

theorem linear (A C : Square d) (v : ℝ) (x y : W) :
    ⟪x,matrixLift (A + v • C) y⟫ = ⟪x,matrixLift A y⟫ + v * ⟪x,matrixLift C y⟫ := by
  simp only [PiLp.inner_apply, matrixLift, inner_sum,
    real_inner_smul_right, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    add_mul, mul_assoc, sum_add_distrib, mul_sum]

theorem add_at (v : ℝ) (A B C : Square d) (x : W) :
    score ho (A + v • C) B x = score ho A B x + v * ⟪x,matrixLift C x⟫ := by
  rw [score, score, linear]
  ring

theorem pencil_form (A : Square d) (b : ℝ) (x y : W) :
    ⟪x,matrixLift A (diagAct (factor r ho b) y)⟫ =
      ⟪x,matrixLift A y⟫ - b * ⟪x,matrixLift A (diagAct Y y)⟫ := by
  simp only [PiLp.inner_apply, matrixLift, diagAct, WithLp.ofLp_toLp, inner_sum,
    real_inner_smul_right, factor, _root_.sub_apply, one_apply_eq_self, _root_.smul_apply,
    inner_sub_right, mul_sub, sum_sub_distrib, mul_sum, mul_left_comm]

theorem average (A B C : Square d) (x : W) :
    cut r ho r.radius⁻¹ (A + -r.radius • C) B x +
      cut r ho (-r.radius⁻¹) (A + r.radius • C) B x =
      2 * cubicScore r ho A B C x := by
  have he (b : ℝ) : diagAct (factor r ho b * S) x =
      diagAct (factor r ho b) (diagAct S x) := rfl
  simp only [cut, he, pencil_form, linear, cubicScore, score]
  field_simp [r.rad_pos.ne']
  ring

theorem pencil {A B C : Square d}
    (hm : ∀ x ∈ ({-r.radius,r.radius} : Set ℝ), (A + x • C - (2 : ℝ) • B).PosDef)
    (hp : ∀ x ∈ ({-r.radius,r.radius} : Set ℝ), (A + x • C + (2 : ℝ) • B).PosDef)
    (x : W) :
    (∑ i, r.w i * score ho (A + r.z i • C) B (diagAct (r.sample ho i) x)) ≤
      cubicScore r ho A B C x := by
  obtain ⟨k,hk⟩ := r.right
  obtain ⟨j,hj⟩ := r.left
  have h := r.rad_pos
  have hr : |r.radius⁻¹| * r.radius ≤ 1 := by
    rw [abs_of_pos (inv_pos.mpr h), inv_mul_cancel₀ h.ne']
  have e := add_le_add
    (r.endpoint_bound ho (k := k) (b := r.radius⁻¹) (by rw [hk, inv_mul_cancel₀ h.ne']) hr
      (hm (-r.radius) (by simp)) (hp (-r.radius) (by simp)) x)
    (r.endpoint_bound ho (k := j) (b := -r.radius⁻¹)
      (by rw [hj, neg_mul_neg, inv_mul_cancel₀ h.ne']) (by rwa [abs_neg])
      (hm r.radius (by simp))
      (hp r.radius (by simp)) x)
  rw [average, ← sum_add_distrib] at e
  apply le_of_mul_le_mul_left _ (by norm_num : (0 : ℝ) < 2)
  refine le_trans ?_ e
  rw [mul_sum]
  apply le_of_eq
  refine sum_congr rfl fun i _ => ?_
  simp only [add_at]
  field_simp [h.ne']
  ring

end Rule

end

end Paley.Higher.FourAxis.ProductRule
