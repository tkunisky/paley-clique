/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.SixAxisMixed
import all Paley.FreeProb.Rows7To12FromOpenWordCascade
import all Paley.Arithmetic.Toolkit.AdmissiblePaths
import all Paley.Tree.FreeProductRealization
import all Paley.Tree.FreeProductProjection
import all Paley.Tree.CliqueStateFaces
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
import all Paley.FreeProb.Rows7To12ModelComparisons
import all Paley.FreeProb.Rows7To12UnconditionalComparison
import all Paley.Higher.SignedLineMoments
import all Paley.Arithmetic.Row5MellinCommutationCollapse
import Mathlib.Tactic

/-!
Compressed moments for any linear combination of the cubic and centered-square averages.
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
open AppendixACofactor MonodromyRecord Row5PureCovariantMarginalClosure
open Row5DetRuleAndCenterComplete
open scoped Matrix.Norms.Elementwise
open Row5MellinCommutationCollapsePush
open SignedLines (visits check_visits)

noncomputable section

attribute [local instance] instPrime
open UniformSpace

variable (ho : Rate)

def weightedMean (u : ℝ) := cubicMean ho + u • squareMean ho

theorem weightedMean_symm (u : ℝ) : SymOp (weightedMean ho u) := by
  intro x y
  rw [weightedMean, _root_.add_apply, _root_.smul_apply, _root_.add_apply, _root_.smul_apply,
    inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    cubicMean_symm ho, squareMean_symm ho]

theorem weightedMean_bound (u : ℝ) : ‖weightedMean ho u‖ ≤ 2 + |u| * 2 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
  rw [weightedMean, _root_.add_apply, add_mul]
  refine (norm_add_le _ _).trans (add_le_add ((cubicMean ho).le_opNorm x |>.trans
    (mul_le_mul_of_nonneg_right (cubicMean_bound ho) (norm_nonneg x))) ?_)
  rw [_root_.smul_apply, norm_smul, Real.norm_eq_abs, mul_assoc]
  exact mul_le_mul_of_nonneg_left (((squareMean ho).le_opNorm x).trans
    (mul_le_mul_of_nonneg_right (squareMean_bound ho) (norm_nonneg x))) (abs_nonneg _)

open Finset

def weightedMoment (u : ℝ) (n : ℕ) :=
  ∑ k ∈ range (n+1), (n.choose k : ℝ) * u^(n-k) * pairMoment (n-k) * pairMoment k

theorem weighted_moments (u : ℝ) (x y : Space ho) (n : ℕ) :
    ⟪oldProjection ho x, (weightedMean ho u ^ n) (oldProjection ho y)⟫ =
      weightedMoment u n * ⟪oldProjection ho x, oldProjection ho y⟫ := by
  have h := (squareMean_commute ho).symm.smul_right u
  rw [weightedMean, h.add_pow, _root_.sum_apply, inner_sum, weightedMoment, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k _
  rw [← Nat.cast_comm (n.choose k) (_ : Op ho), ← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul ℝ,
    smul_pow, mul_smul_comm,
    _root_.smul_apply, _root_.smul_apply, real_inner_smul_right, real_inner_smul_right,
    mul_apply_eq_comp, both_moments]
  ring

end

end Paley.Higher.FourAxis
