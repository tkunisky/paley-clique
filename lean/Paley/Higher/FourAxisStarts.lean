/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.FourAxisPaths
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
Every reduced nonempty conference word sends the range of the ordinary projection
into the space of admissible tails, also with all six Mellin axes.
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

noncomputable section

attribute [local instance] instPrime
open UniformSpace

variable (ho : Rate)

theorem eval_dets {K : Type} [Field K] [Fintype K] [DecidableEq K]
    (hq : Fintype.card K % 4 = 1) (g : List DetLetter) :
    QuartetSquare.eval hq (dets g) = evalOpenPath K hq (g.map .det) := eval_ds hq g

theorem path_id : path ho [] = 1 := by
  rw [path, op, ← map_one (rep ho)]
  apply congrArg (rep ho)
  apply Subtype.ext
  funext n
  exact ev_single [] n

theorem det_eq {f g : List DetLetter} (he : detNormalForm f = detNormalForm g) :
    path ho (dets f) = path ho (dets g) := by
  apply op_eq ho (A := fun n => nfMat (FieldAt n) (detNormalForm g))
    (R := 22 * (f.length : ℝ) ^ 2) (S := 22 * (g.length : ℝ) ^ 2)
  · intro n
    rw [ev_single, eval_dets, ← he]
    exact (near_evalDetPath_nfMat (card_zmod_mod_four _ (good n)) f).symm
  · intro n
    rw [ev_single, eval_dets]
    exact (near_evalDetPath_nfMat (card_zmod_mod_four _ (good n)) g).symm

theorem path_sum {ι : Type} {w : Script} {S : Finset ι} {u : ι → Script}
    {R : ℝ} (h : ∀ n, let e := QuartetSquare.eval (card_zmod_mod_four _ (good n))
      Near (e w) (∑ i ∈ S, e (u i)) R) : path ho w = ∑ i ∈ S, path ho (u i) := by
  let L := ∑ i ∈ S, elt (single (u i))
  have he (n : ℕ) : L.val n = ∑ i ∈ S, ev (single (u i)) n := by
    change words.val (∑ i ∈ S, elt (single (u i))) n = _
    rw [map_sum, Finset.sum_apply]
    rfl
  obtain ⟨l, hl⟩ := all_words L
  have hm : path ho w = op ho l := by
    refine op_eq ho (A := fun n => ev l n) (R := R) (S := 0) ?_
      (fun _ => by rw [sub_self]; exact remBound_zero)
    intro n
    rw [show ev l n = L.val n by rw [hl]; rfl, he, ev_single]
    simp_rw [ev_single]
    exact (h n).symm
  rw [hm, op, ← hl]
  exact map_sum (rep ho) _ _

theorem path_branch {w : Script} {S : Finset Sextet} {u : Sextet → Script}
    (h : Branch w S u) : path ho w = ∑ i ∈ S, path ho (u i) :=
  path_sum ho (R := 48 * 3 ^ size w * weight w) fun n =>
    h.2.2 _ (card_zmod_mod_four _ (good n))

theorem ket_span (F : Op ho)
    (h : ∀ w, adm none [] w → F (ket ho w) = 0) (x : Space ho) : F x = 0 := by
  have hk (w : Script) : F (ket ho w) = 0 := by
    obtain ⟨m, hm⟩ := exists_centering w
    induction hm with
    | det g =>
      apply h
      rw [← List.append_nil (g.map Token.det), adm_det]
      trivial
    | reduced ha => exact h _ ha.2
    | sum hb _ ih =>
      rw [ket, path_branch ho hb, _root_.sum_apply, map_sum]
      exact Finset.sum_eq_zero ih
  refine (dense ho).induction_on x (isClosed_eq (by fun_prop) continuous_const) ?_
  intro a
  obtain ⟨L, rfl⟩ := all_words a
  rw [← mul_one (elt L), ← op_vec]
  induction L with
  | nil =>
    have hz : elt [] = 0 := Subtype.ext (funext fun n =>
      runCombo_nil (hq := card_zmod_mod_four _ (good n)))
    simp [op, hz]
  | cons t l ih =>
    have hc : op ho (t :: l) = t.1 • path ho t.2 + op ho l := by
      rw [path, ← op_scale, ← op_append]
      simp [scaleCombo, single]
    rw [hc, _root_.add_apply, _root_.smul_apply, map_add, map_smul, ih, add_zero]
    exact (congrArg (t.1 • ·) (hk _)).trans (smul_zero _)

theorem tail_fixed {w : Script} (h : Tail w) : away ho (ket ho w) = ket ho w :=
  (tails ho).starProjection_eq_self_iff.mpr
    (Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨w, h, rfl⟩))

theorem tails_zero {w : Script} (h : Tail w) : starts ho (ket ho w) = 0 := by
  simp [starts, tail_fixed ho h]

theorem split_head (w : Script) (g : List DetLetter) (ha : adm none g w)
    (hn : ¬adm (some true) g w) :
    ∃ f d v, dets g ++ w = dets f ++ .ordinary d :: v ∧ inMaskPermGap f ∧ 2 ≤ d ∧ Tail v := by
  induction w generalizing g with
  | nil => exact (hn trivial).elim
  | cons a w ih =>
    cases a with
    | det l =>
      simpa [dets] using ih (g ++ [l]) ha hn
    | ordinary d =>
      exact ⟨g, d, w, rfl, by by_contra h; exact hn ⟨ha.1, fun _ => h, ha.2.2⟩,
        ha.1, ha.2.2⟩
    | mellin a b c d => exact (hn ⟨ha.1, by simp, ha.2.2⟩).elim

theorem mask_tail {w : Script} {g : List DetLetter} (hg : inMaskPermGap g)
    (hw : Tail w) : Tail (dets g ++ w) := by
  rw [Tail, adm, project_add, dets, project_dets]
  exact Rows7To12UnconditionalComparisonPush.mask_tail hg hw

theorem prepend (g : Script) (w : Script) :
    path ho g (ket ho w) = ket ho (g ++ w) := by
  rw [ket, ket, path_append, mul_apply_eq_comp]

theorem head_fixed {w : Script} {g : List DetLetter} {d : ℕ}
    (hg : inMaskPermGap g) (hd : 2 ≤ d) (hw : Tail w) :
    starts ho (ket ho (dets g ++ .ordinary d :: w)) =
      ket ho (dets g ++ .ordinary d :: w) := by
  suffices away ho (ket ho (dets g ++ .ordinary d :: w)) = 0 by
    simp [starts, this]
  apply ext_inner_left ℝ
  intro x
  rw [← (away_proj ho).symm, inner_zero_right, real_inner_comm]
  apply on_tails ho (innerₗ (Space ho) _) (continuous_const.inner continuous_id) _ x
  intro u hu
  change ⟪ket ho (dets g ++ .ordinary d :: w), ket ho u⟫ = 0
  rw [← prepend, path_dual, prepend, dets, adj_dets, real_inner_comm]
  have ht := mask_tail ((inMaskPermGap_detPathAdj_iff _).mpr hg) hu
  have h := ordinary_compression ho hd (ket ho (dets (detPathAdj g) ++ u)) (ket ho w)
  rw [tail_fixed ho ht, tail_fixed ho hw, ordinary, prepend] at h
  exact h

/-- Every nonempty reduced conference word sends the range of the
vertex projection into the subspace of admissible tails. -/
theorem shift_starts {f : List DetLetter} (hf : isOutsideMaskPermGap f) (x : Space ho) :
    starts ho (path ho (dets f) (starts ho x)) = 0 := by
  apply ket_span ho (starts ho * path ho (dets f) * starts ho)
  intro w ha
  simp only [mul_apply_eq_comp]
  by_cases hw : Tail w
  · rw [tails_zero ho hw, map_zero, map_zero]
  obtain ⟨g, d, v, he, hg, hd, hv⟩ := split_head w [] ha hw
  rw [show w = _ from he, head_fixed ho hg hd hv, prepend, ← List.append_assoc]
  apply tails_zero
  rw [dets, dets, ← List.map_append, Tail, adm_det, List.nil_append]
  refine ⟨hd, fun _ h => hf ?_, hv⟩
  have hh := inMaskPermGap_append h ((inMaskPermGap_detPathAdj_iff _).mpr hg)
  rwa [inMaskPermGap, List.append_assoc, detNormalForm_append,
    detNormalForm_append_detPathAdj, detNormalFormMul_one_right _ (detNormalForm_reduced _)] at hh

end

end Paley.Higher.FourAxis
