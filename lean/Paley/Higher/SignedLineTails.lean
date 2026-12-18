/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.FreeProb.Rows7To12UnconditionalComparison
import all Paley.FreeProb.Rows7To12UnconditionalComparison
import all Paley.FreeProb.Rows7To12ModelComparisons
import all Paley.Arithmetic.Toolkit.AdmissiblePaths
import Mathlib.Tactic

/-!
# Orthogonal projection for a signed line

Fix the pair chart underlying the two Mellin coordinates.
A tail admits a nonconstant Mellin polynomial on the left without reduction.
The compression of every such polynomial to the closed span of the tails is zero.
The orthogonal complement detects the first insertion on this line.

-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Higher.SignedLines

open Paley.FreeProb Rows7To12ModelComparisonsPush Rows7To12UnconditionalComparisonPush
open Paley.Arithmetic hiding Tail
open AppendixAAdmissible Row5PunctureAndRuleCombinatorics Row5DetAndAltOpenPaths
open AmalgamatedCentering Paley.Tree
open scoped RealInnerProductSpace

noncomputable section

variable (ho : Rows6To23.OpenWordCancellationStmt)

def LineTail (w : OpenPath) := AdmissibleFrom (some false) [] w

def signedCheb (a b : ℕ) : Op ho := path ho [.mellin a b]

theorem signedCheb_symm (a b : ℕ) : SymOp (signedCheb ho a b) :=
  fun x y => path_dual ho [.mellin a b] x y

private theorem insert {u v : OpenPath} (hu : LineTail u) (hv : LineTail v)
    {a b : ℕ} (hp : 0 < a + b) :
    AdmissibleOpenPath (u.adj ++ [.mellin a b] ++ v) := by
  have hm : AdmissibleOpenPath (.mellin a b :: u) :=
    ⟨⟨_, List.mem_cons_self, rfl⟩, hp, by simp, hu⟩
  have hh := ((admissibleOpenPath_adj_iff _).mpr hm).2
  rw [OpenPath.adj_cons, show (OpenLetter.mellin a b).adj = .mellin a b from rfl] at hh
  refine ⟨⟨.mellin a b, by simp, rfl⟩, (admissibleFrom_append ..).mpr ⟨hh, ?_⟩⟩
  rw [trailingState_append]
  exact hv

def lineTails : Submodule ℝ (Space ho) :=
  (Submodule.span ℝ (ket ho '' {w | LineTail w})).topologicalClosure

instance : CompleteSpace (lineTails ho) :=
  (Submodule.isClosed_topologicalClosure _).completeSpace_coe

def lineAway : Op ho := (lineTails ho).starProjection

def lineStart : Op ho := 1 - lineAway ho

theorem lineAway_proj : OrthoProj (lineAway ho) :=
  ⟨(lineTails ho).inner_starProjection_left_eq_right, fun x =>
    (lineTails ho).starProjection_eq_self_iff.mpr ((lineTails ho).starProjection_apply_mem x)⟩

theorem lineStart_proj : OrthoProj (lineStart ho) := by
  constructor
  · intro x y
    simp only [lineStart, _root_.sub_apply, one_apply_eq_self, inner_sub_left, inner_sub_right,
      (lineAway_proj ho).symm _ _]
  · intro x
    simp [lineStart, (lineAway_proj ho).idem]

theorem on_lineTails (f : Space ho →ₗ[ℝ] ℝ) (hf : Continuous f)
    (h : ∀ u, LineTail u → f (ket ho u) = 0) (x : Space ho) : f (lineAway ho x) = 0 := by
  have hc : lineTails ho ≤ LinearMap.ker f := by
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_)
      (isClosed_eq hf continuous_const)
    rintro _ ⟨u, hu, rfl⟩
    exact h u hu
  exact hc ((lineTails ho).starProjection_apply_mem x)

theorem line_compression {a b : ℕ} (hp : 0 < a + b) (x y : Space ho) :
    ⟪lineAway ho x, signedCheb ho a b (lineAway ho y)⟫ = 0 := by
  rw [real_inner_comm]
  refine on_lineTails ho (innerₗ (Space ho) (signedCheb ho a b (lineAway ho y)))
    (continuous_const.inner continuous_id) ?_ x
  intro u hu
  change ⟪signedCheb ho a b (lineAway ho y), ket ho u⟫ = 0
  rw [real_inner_comm]
  let f := (innerₗ (Space ho) (ket ho u)).comp (signedCheb ho a b).toLinearMap
  refine on_lineTails ho f ?_ (fun v hv => ?_) y
  · change Continuous fun z => ⟪ket ho u, signedCheb ho a b z⟫
    fun_prop
  change ⟪ket ho u, path ho [.mellin a b] (ket ho v)⟫ = 0
  rw [path_gram]
  exact Rows7To12FromOpenWordCascadePush.modelTrace_admissible ho (insert hu hv hp)

theorem lineAway_fixed {w : OpenPath} (h : LineTail w) :
    lineAway ho (ket ho w) = ket ho w :=
  (lineTails ho).starProjection_eq_self_iff.mpr
    (Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨w, h, rfl⟩))

theorem lineStart_zero {w : OpenPath} (h : LineTail w) : lineStart ho (ket ho w) = 0 := by
  simp [lineStart, lineAway_fixed ho h]

theorem split_line (w : OpenPath) (g : List DetLetter) (ha : AdmissibleFrom none g w)
    (hn : ¬AdmissibleFrom (some false) g w) :
    ∃ f a b v, dets g ++ w = dets f ++ .mellin a b :: v ∧
      inPairStabGap f ∧ 0 < a + b ∧ LineTail v := by
  induction w generalizing g with
  | nil => exact (hn trivial).elim
  | cons a w ih =>
    cases a with
    | det l => simpa [dets] using ih (g ++ [l]) ha hn
    | ordinary d => exact (hn ⟨ha.1, by simp, ha.2.2⟩).elim
    | mellin a b =>
      exact ⟨g, a, b, w, rfl, by by_contra h; exact hn ⟨ha.1, fun _ => h, ha.2.2⟩,
        ha.1, ha.2.2⟩

theorem lineTail_det {w : OpenPath} {g : List DetLetter} (hg : inPairStabGap g)
    (hw : LineTail w) : LineTail (dets g ++ w) := by
  rw [LineTail, dets, admissibleFrom_append_det, List.nil_append]
  exact mel_gap hg hw

theorem lineStart_fixed {w : OpenPath} {g : List DetLetter} {a b : ℕ}
    (hg : inPairStabGap g) (hp : 0 < a + b) (hw : LineTail w) :
    lineStart ho (ket ho (dets g ++ .mellin a b :: w)) =
      ket ho (dets g ++ .mellin a b :: w) := by
  suffices lineAway ho (ket ho (dets g ++ .mellin a b :: w)) = 0 by
    simp [lineStart, this]
  apply ext_inner_left ℝ
  intro x
  rw [← (lineAway_proj ho).symm, inner_zero_right, real_inner_comm]
  apply on_lineTails ho (innerₗ (Space ho) _) (continuous_const.inner continuous_id) _ x
  intro u hu
  change ⟪ket ho (dets g ++ .mellin a b :: w), ket ho u⟫ = 0
  rw [← prepend, path_dual, prepend, dets, OpenPath.adj_map_det, real_inner_comm]
  have ht := lineTail_det ((inPairStabGap_detPathAdj_iff _).mpr hg) hu
  have h := line_compression ho hp (ket ho (dets (detPathAdj g) ++ u)) (ket ho w)
  rw [lineAway_fixed ho ht, lineAway_fixed ho hw, signedCheb, prepend] at h
  exact h

/-- Distinct lines give orthogonal subspaces, even with arbitrary continuations. -/
theorem shift_lineStart {f : List DetLetter} (hf : isOutsidePairStabGap f) (x : Space ho) :
    lineStart ho (path ho (dets f) (lineStart ho x)) = 0 := by
  apply ket_span ho (lineStart ho * path ho (dets f) * lineStart ho)
  intro w ha
  simp only [mul_apply_eq_comp]
  by_cases hw : LineTail w
  · rw [lineStart_zero ho hw, map_zero, map_zero]
  obtain ⟨g, a, b, v, he, hg, hp, hv⟩ := split_line w [] ha hw
  rw [show w = _ from he, lineStart_fixed ho hg hp hv, prepend, ← List.append_assoc]
  apply lineStart_zero
  rw [dets, dets, ← List.map_append, LineTail, admissibleFrom_append_det, List.nil_append]
  refine ⟨hp, fun _ h => hf ?_, hv⟩
  have hh := inPairStabGap_append h ((inPairStabGap_detPathAdj_iff _).mpr hg)
  rwa [inPairStabGap, List.append_assoc, detNormalForm_append,
    detNormalForm_append_detPathAdj, detNormalFormMul_one_right _ (detNormalForm_reduced _)] at hh

theorem lineStart_vertex (f : List DetLetter) (x : Space ho) :
    lineStart ho (path ho (dets f) (starts ho x)) = 0 := by
  apply ket_span ho (lineStart ho * path ho (dets f) * starts ho)
  intro w ha
  simp only [mul_apply_eq_comp]
  by_cases hw : Tail w
  · rw [tails_zero ho hw, map_zero, map_zero]
  obtain ⟨g, d, v, he, hg, hd, hv⟩ := split_head w [] ha hw
  rw [show w = _ from he, head_fixed ho hg hd hv, prepend, ← List.append_assoc]
  apply lineStart_zero
  rw [dets, dets, ← List.map_append, LineTail, admissibleFrom_append_det]
  exact ⟨hd, by simp, hv⟩

theorem vertex_lineStart (f : List DetLetter) (x : Space ho) :
    starts ho (path ho (dets f) (lineStart ho x)) = 0 := by
  apply ket_span ho (starts ho * path ho (dets f) * lineStart ho)
  intro w ha
  simp only [mul_apply_eq_comp]
  by_cases hw : LineTail w
  · rw [lineStart_zero ho hw, map_zero, map_zero]
  obtain ⟨g, a, b, v, he, hg, hp, hv⟩ := split_line w [] ha hw
  rw [show w = _ from he, lineStart_fixed ho hg hp hv, prepend, ← List.append_assoc]
  apply tails_zero
  rw [dets, dets, ← List.map_append, Tail, admissibleFrom_append_det]
  exact ⟨hp, by simp, hv⟩

/-- The stabilizer preserves both summands. -/
theorem commute_lineStart {f : List DetLetter} (hf : inPairStabGap f) :
    Commute (lineStart ho) (path ho (dets f)) := by
  change lineStart ho * path ho (dets f) = path ho (dets f) * lineStart ho
  rw [← sub_eq_zero]
  ext x
  rw [_root_.zero_apply]
  apply ket_span ho (lineStart ho * path ho (dets f) - path ho (dets f) * lineStart ho)
  intro w ha
  simp only [_root_.sub_apply, mul_apply_eq_comp]
  by_cases hw : LineTail w
  · rw [lineStart_zero ho hw, map_zero, prepend, lineStart_zero ho (lineTail_det hf hw), sub_self]
  obtain ⟨g, a, b, v, he, hg, hp, hv⟩ := split_line w [] ha hw
  rw [show w = _ from he, lineStart_fixed ho hg hp hv, prepend, ← List.append_assoc,
    dets, dets, ← List.map_append]
  exact sub_eq_zero.mpr (lineStart_fixed ho (inPairStabGap_append hf hg) hp hv)

theorem commute_lineAway {f : List DetLetter} (hf : inPairStabGap f) :
    Commute (lineAway ho) (path ho (dets f)) := by
  rw [show lineAway ho = 1 - lineStart ho by simp [lineStart]]
  exact (Commute.one_left _).sub_left (commute_lineStart ho hf)

end

end Paley.Higher.SignedLines
