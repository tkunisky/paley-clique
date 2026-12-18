/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.Row13RootSource
import all Paley.FreeProb.Rows7To12UnconditionalComparison
import all Paley.FreeProb.Rows7To12ModelComparisons
import all Paley.Arithmetic.Toolkit.AdmissiblePaths
import all Paley.FreeProb.Rows7To12FromOpenWordCascade
import all Paley.Arithmetic.Row5MellinCommutationCollapse
import Mathlib.Tactic

/-!
The six signed lines on the chart

The two lines corresponding to each mark permutation agree after compression.
Their average is four thirds of the operator B at weight one.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Higher.SignedLines

open Paley.FreeProb Rows7To12ModelComparisonsPush Rows7To12UnconditionalComparisonPush
open Rows7To12FromOpenWordCascadePush
open Paley.Arithmetic hiding Tail
open AppendixAAdmissible Row5PunctureAndRuleCombinatorics Row5DetAndAltOpenPaths
open AmalgamatedCentering Paley.Tree
open scoped RealInnerProductSpace

noncomputable section

variable (ho : Rows6To23.OpenWordCancellationStmt)

open ChartToOpenPathComparison Row13Tree Finset

def evenLine (i : Fin 3) : Axis := ⟨2 * i.val, by omega⟩

def oddLine (i : Fin 3) : Axis := ⟨2 * i.val + 1, by omega⟩

theorem frame_on_chart (i : Fin 3) (x : Space ho) (hx : chart ho x = x) :
    act ho (detPathAdj (frame (oddLine i))) x =
      act ho (detPathAdj (frame (evenLine i))) x := by
  let g := frame (evenLine i) ++ detPathAdj (frame (oddLine i))
  have ht : ∀ j : Fin 3,
      let u := detNormalForm (frame (evenLine j) ++ detPathAdj (frame (oddLine j)))
      u.confWord = [] ∧ u.perm = 1 := by decide +kernel
  have hm (c : Color) : detNormalForm (maskLetters c) = ⟨[],c,1⟩ := by
    fin_cases c <;> rfl
  have he : act ho g = maskOp ho (detNormalForm g).mask := by
    change act ho g = act ho (maskLetters _)
    apply act_normal
    rw [hm, ← show (detNormalForm g).confWord = [] from (ht i).1,
      ← show (detNormalForm g).perm = 1 from (ht i).2]
  have h : act ho g x = x := by
    rw [he]
    conv_lhs => rw [← hx, ← mul_apply_eq_comp, mask_chart, hx]
  unfold g at h
  rw [act_append, mul_apply_eq_comp] at h
  conv_rhs => rw [← h, act_inverse]

theorem line_pair (i : Fin 3) (x y : Space ho) (hx : chart ho x = x) (hy : chart ho y = y) :
    ⟪x,lineMean ho (oddLine i) y⟫ = ⟪x,lineMean ho (evenLine i) y⟫ := by
  have he (a : Axis) : ⟪x,lineMean ho a y⟫ =
      ⟪act ho (detPathAdj (frame a)) x,signedMean ho (act ho (detPathAdj (frame a)) y)⟫ := by
    rw [lineMean, reindex_apply, act_adjoint, detPathAdj_involutive]
  rw [he, he, frame_on_chart ho i _ hx, frame_on_chart ho i _ hy]

theorem phi_mean : op ho (phiCombo 1 0) = (1 / 2 : ℝ) • signedMean ho := by
  have h : phiCombo 1 0 =
      scaleCombo (1 / 4) (single [.mellin 1 0] ++ single [.mellin 0 1]) := by
    norm_num [phiCombo, scaleCombo, single]
  rw [h, op_scale, op_append, signedMean, smul_smul, show (1/2 : ℝ) * (1/2) = 1/4 by norm_num]
  rfl

theorem mark_mean (i : Fin 3) :
    op ho (signedTermCombo (rot i)) = (1/4 : ℝ) • lineMean ho (evenLine i) := by
  rw [signedTermCombo, op_scale, op_mul, op_mul, phi_mean, mul_smul_comm, smul_mul_assoc,
    smul_smul, show (1/2 : ℝ) * (1/2) = 1/4 by norm_num]
  have f : frame (evenLine i) = [.perm (rot i)⁻¹] := by fin_cases i <;> rfl
  have g : detPathAdj (frame (evenLine i)) = [.perm (rot i)] := by
    rw [f]
    change [DetLetter.perm ((rot i)⁻¹)⁻¹] = _
    rw [inv_inv]
  rw [lineMean, reindex, g, f]
  rfl

theorem B_one : B ho 1 = chart ho * (∑ i, (1 / 4 : ℝ) • lineMean ho (evenLine i)) * chart ho := by
  rw [B, mark, op_append, op_scale, op_scale, sub_self, zero_smul, zero_add, one_smul,
    opB1Combo, op_mul, op_mul, opB1TorusCombo, op_append, op_append]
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

theorem B_cost (x : Inputs ho) (hx : ∀ i, chart ho (x i) = x i) :
    (∑ a, signedCost ho x a) / 6 = (4 / 3) * evalForm ho row13Coupling (B ho 1) x := by
  simp only [signedCost, evalForm]
  rw [sum_triple]
  simp only [← mul_sum, B_form ho _ _ (hx _) (hx _)]
  simp only [sum_div, mul_sum]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

theorem on_chart (x : Space ho) (hx : chart ho x = x) : meanStep ho x = X ho x :=
  T_chart ho x hx

end

end Paley.Higher.SignedLines
