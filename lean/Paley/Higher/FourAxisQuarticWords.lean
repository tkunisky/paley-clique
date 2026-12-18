/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.FourAxisCubicWords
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
Compress the alternating cubic and the two quartic forms.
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
open SignedLines (pairOf pairMask pairWord six_pairs)
open RadialTree (cubic alternatingThree nearFour endFour)
open ResidualTree (quarticWord third mask_table fieldAlt field4)

noncomputable section

attribute [local instance] instPrime
open UniformSpace

variable (ho : Rate)

theorem four_walk (x : Space ho) (hx : chart ho x = x) (i j k l : Color)
    (h : i ≠ j) (g : j ≠ k) (e : k ≠ l) :
    ⟪x, travel ho [i,j,k,l] x⟫ =
      ⟪x, shiftBy ho (quarticWord (pairOf i j) (pairOf j k) (pairOf k l)) x⟫ := by
  have hleft (y : Space ho) : ⟪x, shiftBy ho (maskLetters i) y⟫ = ⟪x,y⟫ := by
    conv_lhs => lhs; rw [← mask_fixed ho i x hx]
    rw [act_inner]
  have he (c : Color) :
      step ho c =
        shiftBy ho (maskLetters c) * shiftBy ho [.confStep] * shiftBy ho (maskLetters c) := by
    rw [step, SignedLines.edge, act_append, act_append]
  rw [travel_cons, travel_cons, travel_cons, travel_cons, travel_nil, mul_one, he, he, he, he,
    quarticWord, act_append, act_append, act_append, act_append, act_append, act_append,
    ← combine_masks ho i j h, ← combine_masks ho j k g, ← combine_masks ho k l e]
  simp only [mul_apply_eq_comp, hleft, mask_fixed ho l x hx]

theorem four_reverse (x : Space ho) (i j k l : Color) :
    ⟪x, travel ho [i,j,k,l] x⟫ = ⟪x, travel ho [l,k,j,i] x⟫ := by
  simp only [travel_cons, travel_nil, mul_one, mul_apply_eq_comp]
  rw [← step_symm, ← step_symm, ← step_symm, ← step_symm, real_inner_comm]

theorem alt_form (x : Space ho) (hx : chart ho x = x) :
    alternatingThree ho x x =
      1/3 * ∑ a : Fin 3, ⟪x, shiftBy ho (pairWord a a) x⟫ := by
  have e (i j : Color) : (if i = j then 0 else ⟪x,travel ho [i,j,i] x⟫) =
      if i = j then 0 else ⟪x,shiftBy ho (pairWord (pairOf i j) (pairOf j i)) x⟫ := by
    split
    · rfl
    · rename_i h
      exact three_walk ho x hx i j i h (Ne.symm h)
  simp only [alternatingThree, e, mask_table]
  simp [Fin.sum_univ_four, Fin.sum_univ_three]
  ring

def path4 (x : Space ho) (a d b : Fin 3) :=
  ⟪x,shiftBy ho (quarticWord a d b) x⟫

theorem near_form (x : Space ho) (hx : chart ho x = x) :
    nearFour ho x x =
      1/6 * ∑ a : Fin 3, ∑ b : Fin 3, if a = b then 0 else path4 ho x a a b := by
  have e (i j k : Color) (h : i ≠ j) :
      (if i = k ∨ j = k then 0 else ⟪x,travel ho [i,j,i,k] x⟫) =
      if i = k ∨ j = k then 0 else path4 ho x (pairOf i j) (pairOf j i) (pairOf i k) := by
    split
    · rfl
    · rename_i g
      exact four_walk ho x hx i j i k h (Ne.symm h) (not_or.mp g).1
  have r (i j k : Color) (h : i ≠ j) :
      (if i = k ∨ j = k then 0 else ⟪x,travel ho [i,j,k,j] x⟫) =
      if i = k ∨ j = k then 0 else path4 ho x (pairOf j k) (pairOf k j) (pairOf j i) := by
    split
    · rfl
    · rename_i g
      rw [four_reverse]
      exact four_walk ho x hx j k j i (not_or.mp g).2 (Ne.symm (not_or.mp g).2) h.symm
  unfold RadialTree.nearFour
  simp only [Fin.sum_univ_four]
  simp (disch := decide) only [e, r]
  simp [Fin.sum_univ_three, mask_table]
  ring

theorem end_form (x : Space ho) (hx : chart ho x = x) :
    endFour ho x x =
      1/6 * ∑ a : Fin 3, ∑ b : Fin 3, if a = b then 0 else path4 ho x a (third a b) b := by
  have e (i j k : Color) (h : i ≠ j) :
      (if i = k ∨ j = k then 0 else ⟪x,travel ho [i,j,k,i] x⟫) =
      if i = k ∨ j = k then 0 else path4 ho x (pairOf i j) (pairOf j k) (pairOf k i) := by
    split
    · rfl
    · rename_i g
      exact four_walk ho x hx i j k i h (not_or.mp g).2 (Ne.symm (not_or.mp g).1)
  unfold RadialTree.endFour
  simp only [Fin.sum_univ_four]
  simp (disch := decide) only [e]
  simp [Fin.sum_univ_three, mask_table, third]
  ring

theorem alt_link :
    Link ho fieldAlt (fun x => alternatingThree ho (chart ho x) (chart ho x)) := by
  simp_rw [alt_form ho _ ((chart_projection ho).idem _)]
  exact (Link.sum univ (fun a => symmetricDet_link ho (pairWord a a))).scale _

theorem four_link (d : Fin 3 → Fin 3 → Fin 3) :
    Link ho (field4 d) (fun x => 1/6 * ∑ a : Fin 3, ∑ b : Fin 3,
      if a = b then 0 else path4 ho (chart ho x) a (d a b) b) := by
  let E (a b : Fin 3) : Family := fun p =>
    if a = b then 0 else symmetricDet (quarticWord a (d a b) b) p
  let f (a b : Fin 3) (x : Space ho) :=
    if a = b then 0 else path4 ho (chart ho x) a (d a b) b
  have h (i j : Fin 3) : Link ho (E i j) (f i j) := by
    unfold E f
    split
    · exact Link.zero
    · exact symmetricDet_link ho _
  exact (Link.sum univ (B := fun i p => ∑ j, E i j p)
    (f := fun i x => ∑ j, f i j x) fun i => Link.sum univ (h i)).scale _

end

end Paley.Higher.FourAxis
