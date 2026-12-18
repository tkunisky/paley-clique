/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.FourAxisCross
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
The compressed pair algebra in the four-axis representation.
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
open SignedLines (Color Axis Marks maskLetters rot frame edge edges edge_nf edges_nf frame_gap
  frames_separate frame_cover pull Along axis_stabilizer edge_stabilizer frame_mask Tracks Position
  Outward first second pairAxis along_iff along_pair first_ne axis_ext Label relabel relabel_along
  relabel_pair relabel_mul onLines axis axis_along axis_mul axis_surjective labels_card
  label_sum scalar_sum sum_branch sum_axis site sum_positions)
open Rows7To12FromOpenWordCascadePush (Represents)
open SignedLines (localDet localDet_rep localDet_transpose symmetricDet wordCombo
  adjCombo adj_eval selfPart rep_mul rep_adj fieldCubic PairExpr)
open Finset
open SignedLines (evenLine oddLine)
open SignedLines.PairExpr

noncomputable section

attribute [local instance] instPrime
open UniformSpace

variable (ho : Rate)

def pairMaskOp : Op ho := shiftBy ho (maskLetters 2)

def baseAdj : Op ho := (1/2 : ℝ) • (step ho 0 + step ho 2)

theorem pairMask_sq : pairMaskOp ho * pairMaskOp ho = 1 :=
  act_cancel ho (maskLetters 2)

theorem pairMask_adj : pairMaskOp ho * step ho 0 * pairMaskOp ho = step ho 2 := by
  rw [pairMaskOp, step, ← act_append, ← act_append]
  rfl

theorem pairMask_commutes : Commute (signedMean ho) (pairMaskOp ho) :=
  mean_stabilizer ho false (g := maskLetters 2) ⟨rfl,.inr rfl,rfl⟩

theorem posMask_combo : old ho qPlusCombo = (1/2 : ℝ) • (1 + pairMaskOp ho) := by
  have e : qPlusCombo = scaleCombo (1/2)
      (Rows7To12ModelComparisonsPush.single [] ++
       Rows7To12ModelComparisonsPush.single [.det (.mask true false)]) := by
    simp [qPlusCombo, scaleCombo, Rows7To12ModelComparisonsPush.single]
  rw [e, old_scale, old_add, show old ho (Rows7To12ModelComparisonsPush.single []) = 1 from
    path_id ho]
  rfl

theorem posMask_fixed {x : Space ho} (hx : pairMaskOp ho x = x) : old ho qPlusCombo x = x := by
  rw [posMask_combo, _root_.smul_apply, _root_.add_apply, one_apply_eq_self, hx]
  module

theorem posMask_apply (x : Space ho) :
    pairMaskOp ho (old ho qPlusCombo x) = old ho qPlusCombo x := by
  rw [← mul_apply_eq_comp, posMask_combo, mul_smul_comm, mul_add, pairMask_sq, mul_one,
    add_comm]

theorem baseAdj_apply {x : Space ho} (hx : pairMaskOp ho x = x) :
    old ho PairExpr.adj.combo x = baseAdj ho x := by
  rw [PairExpr.combo, compressCombo, old_mul, old_mul, mul_apply_eq_comp, posMask_fixed ho hx,
    mul_apply_eq_comp, posMask_combo, baseAdj, ← pairMask_adj, _root_.smul_apply,
    _root_.smul_apply, _root_.add_apply, _root_.add_apply, mul_apply_eq_comp, hx,
    mul_apply_eq_comp, one_apply_eq_self]
  rfl

theorem baseSigned_fixed {x : Space ho} (hx : pairMaskOp ho x = x) :
    pairMaskOp ho (signedMean ho x) = signedMean ho x := by
  rw [← mul_apply_eq_comp, ← (pairMask_commutes ho).eq, mul_apply_eq_comp, hx]

theorem baseSigned_apply {x : Space ho} (hx : pairMaskOp ho x = x) :
    old ho PairExpr.signed.combo x = signedMean ho x := by
  rw [PairExpr.combo, compressCombo, old_scale, old_mul, old_mul,
    show old ho (phiCombo 1 0) = _ from phi_mean ho, mul_smul_comm,
    smul_mul_assoc, smul_smul, show (2 : ℝ) * (1/2) = 1 by norm_num, one_smul,
    mul_apply_eq_comp, posMask_fixed ho hx, mul_apply_eq_comp,
    posMask_fixed ho (baseSigned_fixed ho hx)]

def pairBase (a : PairExpr) := a.eval 1 (baseAdj ho) (signedMean ho)

theorem pair_on_base (a : PairExpr) (x : Space ho) (hx : pairMaskOp ho x = x) :
    old ho a.combo x = pairBase ho a x ∧ pairMaskOp ho (pairBase ho a x) = pairBase ho a x := by
  unfold pairBase
  induction a generalizing x with
  | one => rw [combo, PairExpr.eval, one_apply_eq_self]; exact ⟨posMask_fixed ho hx,hx⟩
  | adj =>
    refine ⟨baseAdj_apply ho hx, ?_⟩
    rw [PairExpr.eval, ← baseAdj_apply ho hx, combo, compressCombo, old_mul, old_mul,
      mul_apply_eq_comp, mul_apply_eq_comp]
    exact posMask_apply ho _
  | signed => exact ⟨baseSigned_apply ho hx, baseSigned_fixed ho hx⟩
  | scale r a ih =>
    rw [combo, old_scale, PairExpr.eval, _root_.smul_apply, _root_.smul_apply, (ih _ hx).1,
      map_smul, (ih _ hx).2]
    exact ⟨rfl,rfl⟩
  | add a b ha hb =>
    rw [combo, old_add, PairExpr.eval, _root_.add_apply, _root_.add_apply, (ha _ hx).1, (hb _ hx).1,
      map_add, (ha _ hx).2, (hb _ hx).2]
    exact ⟨rfl,rfl⟩
  | mul a b ha hb =>
    rw [combo, old_mul, PairExpr.eval, mul_apply_eq_comp, mul_apply_eq_comp, (hb _ hx).1]
    exact ha _ (hb _ hx).2

theorem pairMask_framed (a : Axis) (x : Space ho) (hx : chart ho x = x) :
    pairMaskOp ho (shiftBy ho (detPathAdj (frame a)) x) =
      shiftBy ho (detPathAdj (frame a)) x := by
  let f (b : Axis) := frame b ++ maskLetters 2 ++ detPathAdj (frame b)
  have ht : ∀ b, (detNormalForm (f b)).confWord = [] ∧
      (detNormalForm (f b)).perm = 1 := by unfold f; decide +kernel
  have hm (c : Color) : detNormalForm (maskLetters c) = ⟨[],c,1⟩ := by
    fin_cases c <;> rfl
  have he : shiftBy ho (f a) = maskOp ho (detNormalForm (f a)).mask := by
    change shiftBy ho (f a) = shiftBy ho (maskLetters _)
    apply act_normal
    rw [hm, ← (ht a).1, ← (ht a).2]
  have h : shiftBy ho (f a) x = x := by
    rw [he]
    conv_lhs => rw [← hx, ← mul_apply_eq_comp, mask_chart, hx]
  unfold f at h
  rw [act_append, act_append, mul_apply_eq_comp, mul_apply_eq_comp] at h
  conv_rhs => rw [← h, act_inverse]
  rfl

end

end Paley.Higher.FourAxis
