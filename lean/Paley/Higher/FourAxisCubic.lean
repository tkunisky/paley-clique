/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.JacobiCubeUniform
public import Paley.FreeProb.Rows7To12FromOpenWordCascade
import all Paley.Arithmetic.Row5MellinCommutationCollapse
import all Paley.Arithmetic.Toolkit.AdmissiblePaths
import all Paley.FreeProb.Rows7To12FromOpenWordCascade
import Mathlib.Tactic

/-!
Inversion, symmetry and exact operator norm bounds for the Chebyshev polynomials of the signed cube.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Higher.FourAxis

open Paley.Arithmetic AppendixAAdmissible AppendixAL2 AppendixAMellinStep
open MellinByConference.Curve.Convolution MellinBlocks
open MellinByConference.Curve.Convolution.Vertex
open Radial (Token Script project extent)
open Paley.FreeProb Row5PureCovariantMarginalClosure
open Row5MellinCommutationCollapsePush Row5CycleWitnessAndBalancedCovClosure
open Row5PunctureAndRuleCombinatorics Row5DetRuleAndCenterComplete
open Row5RuleAndCenterClosing Row5DetAndAltOpenPaths Row5SineDiagonalization
open AmalgamatedCentering NonRetainedDetSheafPush TwistedNonRetainedClosing
open Finset Polynomial.Chebyshev
open scoped Matrix

noncomputable section

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
variable (hq : Fintype.card K % 4 = 1)
local notation "M" => Matrix Kˣ Kˣ ℝ
local notation "D" => maskMat K true false

open LegendreSymPower

theorem op_comm (n m : ℕ) : Third.op K n * Third.op K m = Third.op K m * Third.op K n := by
  rw [Third.op, Third.op, convMat_mul, convMat_mul, AppendixAColumnL2.mconv_comm]

include hq

theorem cube_symm (n : ℕ) : (Third.op K n)ᵀ = Third.op K n := by
  have h : (Third.op K 1)ᵀ = Third.op K 1 := by
    ext x y
    rw [Matrix.transpose_apply, Third.op_one, convMat_apply, convMat_apply,
      ← Third.entry_inv hq, mul_inv_rev, inv_inv]
  induction n using Nat.twoStepInduction with
  | zero => rw [Third.op_zero, Matrix.transpose_one]
  | one => exact h
  | more n i j => rw [Third.op_rec, Matrix.transpose_sub, Matrix.transpose_mul, j, i, h, op_comm]

theorem cube_inversion (n : ℕ) :
    Third.op K n * permTorusMat K permRj = permTorusMat K permRj * Third.op K n := by
  ext x y
  rw [AppendixAColumnL2.mul_permRj_apply, AppendixAColumnL2.permRj_mul_apply]
  conv_lhs => rw [← cube_symm hq n, Matrix.transpose_apply]
  rw [Third.op, convMat_apply, convMat_apply, inv_inv, inv_inv, mul_comm]

theorem cube_act (v : Kˣ → ℝ) (n : ℕ) :
    Third.op K n *ᵥ v = mconv v (Third.kernel K n) := by
  funext x
  simp only [Matrix.mulVec, dotProduct, mconv]
  apply sum_congr rfl
  intro y _
  rw [← cube_symm hq n, Matrix.transpose_apply, Third.op, convMat_apply, mul_comm]

theorem cube_bound (n : ℕ) : Quartet.matOpNormLe (Third.op K n) ((n+1 : ℕ) : ℝ) := by
  let _ : Fact (ringChar K ≠ 2) := ⟨Basic.ringChar_ne_two_of_card_mod_four hq⟩
  let _ := Fintype.ofFinite (MulChar K ℂ)
  refine ⟨by positivity, fun v ↦ ?_⟩
  refine le_of_mul_le_mul_left ?_ (by positivity : (0 : ℝ) < Fintype.card (MulChar K ℂ))
  rw [← Third.energy, mul_left_comm, ← Third.energy, Finset.mul_sum, cube_act hq]
  refine sum_le_sum fun η _ ↦ ?_
  have h : |(Cube.multiplier η).re / 2| ≤ 1 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith [(Complex.abs_re_le_norm _).trans (Cube.bound hq η)]
  have e := Third.eigen hq η n
  unfold mellinTransform at e
  rw [mellinTransform, sum_mulChar_mconv, e, norm_mul, mul_pow, mul_comm,
    Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (abs_nonneg _) (abs_chebyshev_U_eval_le n h) _) (sq_nonneg _)

theorem cube_action (n : ℕ) (η : MulChar K ℂ) (x : Kˣ) :
    ∑ y : Kˣ, (Third.op K n x y : ℂ) * η (y : K) =
      (chebUHalf n (Cube.multiplier η).re : ℂ) * η (x : K) := by
  rw [Third.op, ← Third.eigen hq η n, mellinTransform, Finset.sum_mul]
  symm
  refine Fintype.sum_equiv (Equiv.mulRight x) _ _ fun t => ?_
  simp only [convMat_apply, Equiv.coe_mulRight, mul_inv_cancel_right, Units.val_mul, map_mul]
  ring

end

end Paley.Higher.FourAxis
