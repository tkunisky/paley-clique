/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.RepresentedProducts
import all Paley.FreeProb.Rows7To12UnconditionalComparison
import all Paley.FreeProb.Rows7To12ModelComparisons
import all Paley.Arithmetic.Toolkit.AdmissiblePaths
import all Paley.FreeProb.Rows7To12FromOpenWordCascade
import all Paley.Arithmetic.Row5MellinCommutationCollapse
import Mathlib.Tactic

/-!
The pair symbols on the base line.

Projection to the positive sign of the first mask changes a conference
step into the mean of two steps. The signed symbol preserves this subspace.
Consequently multiplication of the two symbols can be evaluated there.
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

open ChartToOpenPathComparison Finset

def pairMaskOp : Op ho := act ho (maskLetters 2)

def baseAdj : Op ho := (1/2 : ℝ) • (step ho 0 + step ho 2)

theorem pairMask_sq : pairMaskOp ho * pairMaskOp ho = 1 :=
  act_cancel ho (maskLetters 2)

theorem pairMask_adj : pairMaskOp ho * step ho 0 * pairMaskOp ho = step ho 2 := by
  rw [pairMaskOp, step, ← act_append, ← act_append]
  rfl

theorem pairMask_commutes : Commute (signedMean ho) (pairMaskOp ho) :=
  mean_stabilizer ho (g := maskLetters 2) ⟨rfl,.inr rfl,rfl⟩

theorem posMask_combo : op ho qPlusCombo = (1/2 : ℝ) • (1 + pairMaskOp ho) := by
  have e : qPlusCombo = scaleCombo (1/2) (single [] ++ single [.det (.mask true false)]) := by
    simp [qPlusCombo, scaleCombo, single]
  rw [e, op_scale, op_append, ← path, path_id]
  rfl

theorem posMask_fixed {x : Space ho} (hx : pairMaskOp ho x = x) : op ho qPlusCombo x = x := by
  rw [posMask_combo, _root_.smul_apply, _root_.add_apply, one_apply_eq_self, hx]
  module

theorem posMask_apply (x : Space ho) :
    pairMaskOp ho (op ho qPlusCombo x) = op ho qPlusCombo x := by
  rw [← mul_apply_eq_comp, posMask_combo, mul_smul_comm, mul_add, pairMask_sq, mul_one,
    add_comm]

theorem baseAdj_apply {x : Space ho} (hx : pairMaskOp ho x = x) :
    op ho PairExpr.adj.combo x = baseAdj ho x := by
  rw [PairExpr.combo, compressCombo, op_mul, op_mul, mul_apply_eq_comp, posMask_fixed ho hx,
    mul_apply_eq_comp, posMask_combo, baseAdj, ← pairMask_adj, _root_.smul_apply,
    _root_.smul_apply, _root_.add_apply, _root_.add_apply, mul_apply_eq_comp, hx,
    mul_apply_eq_comp, one_apply_eq_self]
  rfl

theorem baseSigned_fixed {x : Space ho} (hx : pairMaskOp ho x = x) :
    pairMaskOp ho (signedMean ho x) = signedMean ho x := by
  rw [← mul_apply_eq_comp, ← (pairMask_commutes ho).eq, mul_apply_eq_comp, hx]

theorem baseSigned_apply {x : Space ho} (hx : pairMaskOp ho x = x) :
    op ho PairExpr.signed.combo x = signedMean ho x := by
  rw [PairExpr.combo, compressCombo, op_scale, op_mul, op_mul, phi_mean, mul_smul_comm,
    smul_mul_assoc, smul_smul, show (2 : ℝ) * (1/2) = 1 by norm_num, one_smul,
    mul_apply_eq_comp, posMask_fixed ho hx, mul_apply_eq_comp,
    posMask_fixed ho (baseSigned_fixed ho hx)]

def PairExpr.base (a : PairExpr) := a.eval 1 (baseAdj ho) (signedMean ho)

theorem PairExpr.on_base (a : PairExpr) (x : Space ho) (hx : pairMaskOp ho x = x) :
    op ho a.combo x = a.base ho x ∧ pairMaskOp ho (a.base ho x) = a.base ho x := by
  unfold base
  induction a generalizing x with
  | one => rw [combo, eval, one_apply_eq_self]; exact ⟨posMask_fixed ho hx,hx⟩
  | adj =>
    refine ⟨baseAdj_apply ho hx, ?_⟩
    rw [eval, ← baseAdj_apply ho hx, combo, compressCombo, op_mul, op_mul, mul_apply_eq_comp,
      mul_apply_eq_comp]
    exact posMask_apply ho _
  | signed => exact ⟨baseSigned_apply ho hx, baseSigned_fixed ho hx⟩
  | scale r a ih =>
    rw [combo, op_scale, eval, _root_.smul_apply, _root_.smul_apply, (ih _ hx).1, map_smul,
      (ih _ hx).2]
    exact ⟨rfl,rfl⟩
  | add a b ha hb =>
    rw [combo, op_append, eval, _root_.add_apply, _root_.add_apply, (ha _ hx).1, (hb _ hx).1,
      map_add, (ha _ hx).2, (hb _ hx).2]
    exact ⟨rfl,rfl⟩
  | mul a b ha hb =>
    rw [combo, op_mul, eval, mul_apply_eq_comp, mul_apply_eq_comp, (hb _ hx).1]
    exact ha _ (hb _ hx).2

theorem pairMask_framed (a : Axis) (x : Space ho) (hx : chart ho x = x) :
    pairMaskOp ho (act ho (detPathAdj (frame a)) x) =
      act ho (detPathAdj (frame a)) x := by
  let f (b : Axis) := frame b ++ maskLetters 2 ++ detPathAdj (frame b)
  have ht : ∀ b, (detNormalForm (f b)).confWord = [] ∧
      (detNormalForm (f b)).perm = 1 := by unfold f; decide +kernel
  have hm (c : Color) : detNormalForm (maskLetters c) = ⟨[],c,1⟩ := by
    fin_cases c <;> rfl
  have he : act ho (f a) = maskOp ho (detNormalForm (f a)).mask := by
    change act ho (f a) = act ho (maskLetters _)
    apply act_normal
    rw [hm, ← (ht a).1, ← (ht a).2]
  have h : act ho (f a) x = x := by
    rw [he]
    conv_lhs => rw [← hx, ← mul_apply_eq_comp, mask_chart, hx]
  unfold f at h
  rw [act_append, act_append, mul_apply_eq_comp, mul_apply_eq_comp] at h
  conv_rhs => rw [← h, act_inverse]
  rfl

end

end Paley.Higher.SignedLines
