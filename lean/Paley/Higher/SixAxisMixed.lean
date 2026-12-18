/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.SixAxisReturn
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
Mixed moments of the two new signed averages conditional on the first pair.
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

def squareMean : Op ho := pairAverage ho (lastCheb ho)

theorem squareMean_symm : SymOp (squareMean ho) := by
  intro x y
  simp only [squareMean, pairAverage, _root_.smul_apply, _root_.add_apply,
    real_inner_smul_left, real_inner_smul_right, inner_add_left, inner_add_right,
    last_symm ho _ _ x y]

theorem squareMean_bound : ‖squareMean ho‖ ≤ 2 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro x
  rw [squareMean, pairAverage, _root_.smul_apply, _root_.add_apply, norm_smul, Real.norm_eq_abs,
    abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have aux (a b : ℕ) := ((lastCheb ho a b).le_opNorm x).trans
    (mul_le_mul_of_nonneg_right (last_bound ho a b) (norm_nonneg x))
  have h := (norm_add_le _ _).trans (add_le_add (aux 1 0) (aux 0 1))
  norm_num at h
  linarith only [h]

theorem squareMean_commute : Commute (squareMean ho) (cubicMean ho) := by
  have h (a b i j : ℕ) : Commute (lastCheb ho i j) (otherCheb ho a b) :=
    (final_reverse ho a b i j).trans (final_forward ho a b i j).symm
  exact ((((h 1 0 1 0).add_right (h 0 1 1 0)).add_left
    ((h 1 0 0 1).add_right (h 0 1 0 1))).smul_left _).smul_right _

theorem squareMean_signed : Commute (squareMean ho) (signedMean ho) := by
  have h (a b i j : ℕ) : Commute (lastCheb ho i j) (signedCheb ho a b) :=
    (final_first ho 0 0 i j a b).trans (first_final ho 0 0 i j a b).symm
  exact ((((h 1 0 1 0).add_right (h 0 1 1 0)).add_left
    ((h 1 0 0 1).add_right (h 0 1 0 1))).smul_left _).smul_right _

local notation "P" => oldProjection ho

private def coefficient (x y : Space ho) (A : Op ho) : Op ho →ₗ[ℝ] ℝ where
  toFun T := ⟪P x, A (T (P y))⟫
  map_add' _ _ := by rw [_root_.add_apply, map_add, inner_add_right]
  map_smul' _ _ := by rw [_root_.smul_apply, map_smul, real_inner_smul_right]; rfl

theorem cubic_last (x y : Space ho) (m a b : ℕ) (h : 0 < a + b) :
    ⟪P x, (cubicMean ho ^ m) (lastCheb ho a b (P y))⟫ = 0 := by
  let φ : Op ho →ₗ[ℝ] ℝ :=
    { toFun := fun T => ⟪P x, T (lastCheb ho a b (P y))⟫
      map_add' := by intros; rw [_root_.add_apply, inner_add_right]
      map_smul' := by intros; rw [_root_.smul_apply, real_inner_smul_right]; rfl }
  have hf : ∀ i j, 0 < i + j → φ (pairOp ho true i j) = 0 := by
    intro i j _
    change ⟪P x, otherCheb ho i j (lastCheb ho a b (P y))⟫ = 0
    rw [← mul_apply_eq_comp, final_forward]
    exact final_compression ho (by omega) _ _
  have he := pair_return ho (pairOp ho true) (pair_fuse ho true) (pair_zero ho true) φ hf m
  have h₀ : φ 1 = 0 := final_compression ho (a := 0) (b := 0) (c := a) (d := b) (by omega) x y
  rw [h₀, mul_zero] at he
  exact he

theorem both_moments (x y : Space ho) (m n : ℕ) :
    ⟪P x, (cubicMean ho ^ m) ((squareMean ho ^ n) (P y))⟫ =
      pairMoment n * (pairMoment m * ⟪P x, P y⟫) := by
  have he := pair_return ho (lastCheb ho) (last_fuse ho) (last_zero ho)
    (coefficient ho x y (cubicMean ho ^ m)) (cubic_last ho x y m) n
  exact he.trans (congrArg (pairMoment n * ·) (cubic_moments ho x y m))

end

end Paley.Higher.FourAxis
