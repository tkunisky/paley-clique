/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.FourAxisCenters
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
Orthogonal positions at the vertex, on a signed line and on a branch.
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

noncomputable section

attribute [local instance] instPrime
open UniformSpace

variable (ho : Rate)

inductive AtPos : Position → Space ho → Prop
  | center {a : Option Axis} {x : Space ho} (h : Center ho a x) : AtPos (.inl a) x
  | move {i : Color} {p : Position} {x : Space ho} (h : AtPos p x) (hi : Outward p i) :
      AtPos (.inr i) (step ho i x)

theorem AtPos.walk {p : Position} {x : Space ho} (h : AtPos ho p x)
    {i : Color} (hi : Outward p i) :
    ∃ t y w, Center ho t y ∧ Arithmetic.ReducedWord (i :: w) ∧
      (∃ j ∈ i :: w, ¬ Tracks t j) ∧ step ho i x = travel ho (i :: w) y := by
  induction h generalizing i with
  | @center t x h =>
    exact ⟨t, x, [], h, ⟨by simp, trivial⟩, ⟨i, List.mem_cons_self, hi⟩,
      by rw [travel_cons, travel_nil, mul_one]⟩
  | @move j p x _ hj ih =>
    obtain ⟨t, y, w, hy, hw, ⟨k, hk, hn⟩, he⟩ := ih hj
    refine ⟨t, y, j :: w, hy, ⟨?_, hw⟩, ⟨k, List.mem_cons_of_mem _ hk, hn⟩, ?_⟩
    · simpa using (Ne.symm (show i ≠ j from hi))
    · rw [he, travel_cons ho i, mul_apply_eq_comp]

theorem AtPos.distinct {p q : Position} {x y : Space ho} (hx : AtPos ho p x)
    (hy : AtPos ho q y) (hpq : p ≠ q) : ⟪x,y⟫ = 0 := by
  induction hx generalizing q y with
  | @center t x hx =>
    cases hy with
    | @center s y hy =>
      have h := Center.separate ho hx hy (w := []) trivial
        (.inl (fun e => hpq (congrArg Sum.inl e)))
      rwa [travel_nil, one_apply_eq_self] at h
    | @move i p y hy hi =>
      obtain ⟨s, z, w, hz, hw, hn, he⟩ := hy.walk ho hi
      rw [he]
      exact Center.separate ho hx hz hw (.inr hn)
  | @move i p x hx hi ih =>
    cases hy with
    | @center t y hy =>
      obtain ⟨s, z, w, hz, hw, hn, he⟩ := hx.walk ho hi
      rw [real_inner_comm, he]
      exact Center.separate ho hy hz hw (.inr hn)
    | @move j q y hy hj =>
      rw [step_symm]
      refine ih (.move (.move hy hj) (fun e => hpq (congrArg Sum.inr e))) ?_
      intro he
      subst p
      exact hi rfl

theorem AtPos.next {p : Position} {x : Space ho} (hx : AtPos ho p x)
    (i : Color) : ∃ q, AtPos ho q (step ho i x) := by
  by_cases hi : Outward p i
  · exact ⟨_, .move hx hi⟩
  cases hx with
  | center h =>
    cases h with
    | vertex _ => exact (hi id).elim
    | finite _ => exact (hi id).elim
    | @line a x h =>
      have hc := axisQ_commutes ho (a := a) (i := i) (not_not.mp hi)
      refine ⟨_, .center (.line (a := a) ?_)⟩
      rw [← mul_apply_eq_comp, hc.eq, mul_apply_eq_comp, h]
  | @move j p y hy hj =>
    have e : i = j := not_not.mp hi
    rw [e, step_twice]
    exact ⟨p, hy⟩

theorem AtPos.prefixWalk {p : Position} {x : Space ho} (hx : AtPos ho p x)
    (w : List Color) : ∃ q, AtPos ho q (travel ho w x) := by
  induction w with
  | nil => rw [travel_nil, one_apply_eq_self]; exact ⟨p, hx⟩
  | cons i v ih =>
    obtain ⟨q, hq⟩ := ih
    rw [travel_cons, mul_apply_eq_comp]
    exact hq.next ho i

theorem frame_first {g : List DetLetter} (hg : inMaskPermGap g)
    {x : Space ho} (hx : lineStart ho x = x) :
    ∃ a, axisQ ho a (shiftBy ho g x) = shiftBy ho g x := by
  obtain ⟨a, ha⟩ := frame_cover g hg
  have he : Commute (lineStart ho) (shiftBy ho (detPathAdj (frame a) ++ g)) :=
    commute_lineStart ho ha
  refine ⟨a, ?_⟩
  rw [axisQ, reindex_apply, act_mul, ← mul_apply_eq_comp (lineStart ho) _, he.eq,
    mul_apply_eq_comp, hx, act_append, mul_apply_eq_comp, act_forward]

theorem prefix_position (w : Script) (g : List DetLetter) (ha : adm none g w) :
    ∃ p, AtPos ho p (ket ho (dets g ++ w)) := by
  induction w generalizing g with
  | nil =>
    obtain ⟨u, f, hf, he⟩ := act_decompose ho g
    rw [List.append_nil]
    change ∃ p, AtPos ho p (shiftBy ho g (vacuum ho))
    rw [he, mul_apply_eq_comp]
    exact AtPos.prefixWalk ho (.center (.finite hf)) _
  | cons l w ih =>
    cases l with
    | det k => simpa [dets] using ih (g ++ [k]) ha
    | ordinary d =>
      obtain ⟨u, f, hf, he⟩ := act_decompose ho g
      rw [← act_ket, he, mul_apply_eq_comp, act_ket]
      exact AtPos.prefixWalk ho (.center (.vertex (head_fixed ho hf ha.1 ha.2.2))) _
    | mellin a b c d =>
      obtain ⟨u, f, hf, he⟩ := act_decompose ho g
      rw [← act_ket, he, mul_apply_eq_comp]
      obtain ⟨s, hs⟩ := frame_first ho hf (lineStart_fixed ho (g := []) (by
        exact ⟨rfl, .inl rfl, rfl⟩) ha.1 ha.2.2)
      exact AtPos.prefixWalk ho (.center (.line hs)) _

theorem position_ext {A B : Op ho}
    (h : ∀ p x, AtPos ho p x → A x = B x) : A = B := by
  rw [← sub_eq_zero]
  ext x
  rw [_root_.zero_apply]
  apply ket_span
  intro w hw
  obtain ⟨p, hp⟩ := prefix_position ho w [] hw
  exact sub_eq_zero.mpr (h p _ hp)

def fiber (p : Position) : Submodule ℝ (Space ho) :=
  (Submodule.span ℝ {x | AtPos ho p x}).topologicalClosure

instance (p : Position) : CompleteSpace (fiber ho p) :=
  (Submodule.isClosed_topologicalClosure _).completeSpace_coe

def proj (p : Position) : Op ho := (fiber ho p).starProjection

theorem proj_ortho (p : Position) : OrthoProj (proj ho p) :=
  ⟨(fiber ho p).inner_starProjection_left_eq_right, fun x =>
    (fiber ho p).starProjection_eq_self_iff.mpr ((fiber ho p).starProjection_apply_mem x)⟩

theorem AtPos.fixed {p : Position} {x : Space ho} (hx : AtPos ho p x) :
    proj ho p x = x := (fiber ho p).starProjection_eq_self_iff.mpr
  (Submodule.le_topologicalClosure _ (Submodule.subset_span hx))

theorem AtPos.other {p q : Position} {x : Space ho} (hx : AtPos ho p x)
    (hne : p ≠ q) : proj ho q x = 0 := by
  have hl : fiber ho q ≤ LinearMap.ker (innerₗ (Space ho) x) := by
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_)
      (isClosed_eq (continuous_const.inner continuous_id) continuous_const)
    intro y hy
    exact hx.distinct ho hy hne
  apply ext_inner_right ℝ
  intro y
  rw [(proj_ortho ho q).symm, inner_zero_left]
  exact hl ((fiber ho q).starProjection_apply_mem y)

theorem AtPos.project {p : Position} {x : Space ho} (hx : AtPos ho p x) (q : Position) :
    proj ho q x = if p = q then x else 0 := by
  split
  · subst p; exact hx.fixed ho
  · exact hx.other ho (by assumption)

theorem proj_total : ∑ p, proj ho p = 1 := by
  apply position_ext
  intro p x hx
  simp only [_root_.sum_apply, hx.project ho, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true, one_apply_eq_self]

theorem proj_axis (a : Axis) : proj ho (.inl (some a)) = axisQ ho a := by
  apply position_ext
  intro p x hx
  by_cases e : p = .inl (some a)
  · subst p
    rw [hx.fixed ho]
    cases hx with
    | center h => cases h with | line h => exact h.symm
  rw [hx.other ho e]
  symm
  apply ext_inner_right ℝ
  intro y
  rw [(axisQ_proj ho a).symm, inner_zero_left]
  exact hx.distinct ho (.center (.line ((axisQ_proj ho a).idem y))) e

theorem proj_vertex (x : Space ho) : proj ho (.inl none) (starts ho x) = starts ho x :=
  AtPos.fixed ho (.center (.vertex ((starts_proj ho).idem x)))

def outwardQ (i : Color) : Op ho := ∑ p, if Outward p i then proj ho p else 0

theorem AtPos.outward {p : Position} {x : Space ho} (hx : AtPos ho p x) (i : Color) :
    outwardQ ho i x = if Outward p i then x else 0 := by
  rw [outwardQ, _root_.sum_apply, Finset.sum_eq_single p]
  · split <;> simp [hx.fixed ho]
  · intro q _ hq
    split <;> simp [hx.other ho hq.symm]
  · simp

/-- The step exchanges a branch with all the positions from which it points outward. -/
theorem step_branch (i : Color) :
    proj ho (.inr i) * step ho i = step ho i * outwardQ ho i := by
  apply position_ext
  intro p x hx
  rw [mul_apply_eq_comp, mul_apply_eq_comp, hx.outward ho]
  split
  · exact AtPos.fixed ho (.move hx (by assumption))
  rename_i hi
  rw [map_zero]
  cases hx with
  | center h =>
    cases h with
    | vertex _ => exact (hi id).elim
    | finite _ => exact (hi id).elim
    | @line a x h =>
      have hc := axisQ_commutes ho (a := a) (i := i) (not_not.mp hi)
      have he : axisQ ho a (step ho i x) = step ho i x := by
        rw [← mul_apply_eq_comp, hc.eq, mul_apply_eq_comp, h]
      exact AtPos.other ho (.center (.line he)) (by simp)
  | @move j p y hy hj =>
    have e : i = j := not_not.mp hi
    rw [e, step_twice]
    apply hy.other
    rintro rfl
    exact hj rfl

end

end Paley.Higher.FourAxis
