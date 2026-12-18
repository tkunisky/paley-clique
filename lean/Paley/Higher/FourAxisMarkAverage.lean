/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.FourAxisLineOperators
public import Paley.Higher.Row13SignedAverage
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
The three marks give the mean of the six ordinary signed line operators.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Higher.FourAxis

open Paley.Arithmetic AppendixAAdmissible AppendixAL2
open MellinByConference.Curve.Convolution.Vertex
open MellinBlocks.SquareAxis (Token Script project extent)
open Paley.FreeProb Row5PunctureAndRuleCombinatorics Row5DetAndAltOpenPaths Row5SineDiagonalization
open AmalgamatedCentering Row10AndRow7OpenWordBridge ChartToOpenPathComparison
open Rows6And8And10ChartBridge QuartetFreeMoments
open Rows9And11And12OutlierSectorBridge CliqueFrameArithmeticBridge
open Paley.Tree Paley.Quartet Filter Topology Matrix
open scoped RealInnerProductSpace Matrix
open AppendixACofactor MonodromyRecord Row5PureCovariantMarginalClosure
open Row5DetRuleAndCenterComplete
open scoped Matrix.Norms.Elementwise
open SignedLines (Color Axis Marks maskLetters rot frame edge edges edge_nf edges_nf frame_gap
  frames_separate frame_cover pull Along axis_stabilizer edge_stabilizer frame_mask Tracks Position
  Outward first second pairAxis along_iff along_pair first_ne axis_ext Label relabel relabel_along
  relabel_pair relabel_mul onLines axis axis_along axis_mul axis_surjective labels_card
  label_sum scalar_sum sum_branch sum_axis site sum_positions)
open SignedLines (evenLine oddLine)
open Finset

noncomputable section

attribute [local instance] instPrime
open UniformSpace

variable (ho : Rate)

theorem frame_on_chart (i : Fin 3) (x : Space ho) (hx : chart ho x = x) :
    shiftBy ho (detPathAdj (frame (oddLine i))) x =
      shiftBy ho (detPathAdj (frame (evenLine i))) x := by
  let g := frame (evenLine i) ++ detPathAdj (frame (oddLine i))
  have ht : ∀ j : Fin 3,
      let u := detNormalForm (frame (evenLine j) ++ detPathAdj (frame (oddLine j)))
      u.confWord = [] ∧ u.perm = 1 := by decide +kernel
  have hm (c : Color) : detNormalForm (maskLetters c) = ⟨[],c,1⟩ := by
    fin_cases c <;> rfl
  have he : shiftBy ho g = maskOp ho (detNormalForm g).mask := by
    change shiftBy ho g = shiftBy ho (maskLetters _)
    apply act_normal
    rw [hm, ← show (detNormalForm g).confWord = [] from (ht i).1,
      ← show (detNormalForm g).perm = 1 from (ht i).2]
  have h : shiftBy ho g x = x := by
    rw [he]
    conv_lhs => rw [← hx, ← mul_apply_eq_comp, mask_chart, hx]
  unfold g at h
  rw [act_append, mul_apply_eq_comp] at h
  conv_rhs => rw [← h, act_inverse]

theorem line_pair (i : Fin 3) (x y : Space ho) (hx : chart ho x = x) (hy : chart ho y = y) :
    ⟪x,lineMean ho (oddLine i) y⟫ = ⟪x,lineMean ho (evenLine i) y⟫ := by
  have he (a : Axis) : ⟪x,lineMean ho a y⟫ =
      ⟪shiftBy ho (detPathAdj (frame a)) x,
        signedMean ho (shiftBy ho (detPathAdj (frame a)) y)⟫ := by
    rw [lineMean, reindex_apply, act_adjoint, detPathAdj_involutive]
  rw [he, he, frame_on_chart ho i _ hx, frame_on_chart ho i _ hy]

theorem phi_mean : op ho (promote (phiCombo 1 0)) = (1 / 2 : ℝ) • signedMean ho := by
  have h : promote (phiCombo 1 0) =
      scaleCombo (1 / 4) (single [.mellin 1 0 0 0 0 0] ++ single [.mellin 0 1 0 0 0 0]) := by
    norm_num [phiCombo, promote, scaleCombo, single]
    exact ⟨rfl,rfl⟩
  rw [h, op_scale, op_append, signedMean, smul_smul, show (1/2 : ℝ) * (1/2) = 1/4 by norm_num]
  rfl

theorem mark_mean (i : Fin 3) :
    op ho (promote (signedTermCombo (rot i))) = (1/4 : ℝ) • lineMean ho (evenLine i) := by
  rw [signedTermCombo, promote_scale, promote_mul, promote_mul, phi_mean, mul_smul_comm,
    smul_mul_assoc, smul_smul, show (1/2 : ℝ) * (1/2) = 1/4 by norm_num]
  have f : frame (evenLine i) = [.perm (rot i)⁻¹] := by fin_cases i <;> rfl
  have g : detPathAdj (frame (evenLine i)) = [.perm (rot i)] := by
    rw [f]
    change [DetLetter.perm ((rot i)⁻¹)⁻¹] = _
    rw [inv_inv]
  rw [lineMean, reindex, g, f]
  rfl

theorem B_one : B ho 1 = chart ho * (∑ i, (1 / 4 : ℝ) • lineMean ho (evenLine i)) * chart ho := by
  rw [B, Rows7To12FromOpenWordCascadePush.mark, promote_add, promote_scale, promote_scale,
    sub_self, zero_smul, zero_add, one_smul,
    opB1Combo, promote_mul, promote_mul, opB1TorusCombo, promote_add, promote_add]
  simp_rw [← mark_mean]
  rw [Fin.sum_univ_three]
  rfl

theorem B_form (x y : Space ho) (hx : chart ho x = x) (hy : chart ho y = y) :
    (∑ a, ⟪x,lineMean ho a y⟫) = 8 * ⟪x,B ho 1 y⟫ := by
  rw [B_one, mul_apply_eq_comp, hy, mul_apply_eq_comp, ← (chart_projection ho).symm, hx,
    _root_.sum_apply, inner_sum]
  simp only [_root_.smul_apply, real_inner_smul_right]
  have he (f : Axis → ℝ) : ∑ a, f a = ∑ i, (f (evenLine i) + f (oddLine i)) := by
    simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, sum_empty]
    simp [evenLine, oddLine, add_assoc]
  rw [he]
  simp_rw [line_pair ho _ x y hx hy, ← mul_sum, sum_add_distrib]
  ring

end

end Paley.Higher.FourAxis
