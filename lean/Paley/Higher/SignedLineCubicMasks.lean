/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.SignedLineDeterministicCharts
import all Paley.FreeProb.Rows7To12UnconditionalComparison
import Mathlib.Tactic

/-!
The cubic contrast as six signed paths

The two masks name distinct pairs from the three anchors.
Mask number i is the product for the pair omitting i.
Repeating the second sign twice in mask two kills the missing point one.
This is an identity in the model and makes both intermediate vertices avoid the anchors.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Higher.SignedLines

open Paley.FreeProb Rows7To12ModelComparisonsPush
open Paley.Tree
open scoped RealInnerProductSpace

noncomputable section

variable (ho : Rows6To23.OpenWordCancellationStmt)

open Paley.Arithmetic AppendixAAdmissible Row5PunctureAndRuleCombinatorics
open Row5DetAndAltOpenPaths Row5SineDiagonalization AmalgamatedCentering
open Rows7To12FromOpenWordCascadePush ChartToOpenPathComparison
open Rows9And11And12OutlierSectorBridge Row12SpectralTailAndAnchorBridge
open FiveFaceCliqueBridge Paley.Quartet Paley.Spectral QuartetFreeMoments
open Filter Topology Matrix

variable {A C : Family} {L N : OpenCombo}

open CliqueFrameArithmeticBridge Row12TwoCopyOperatorBridge
open Row12AndRows911BulkMomentsPush Row10AndRow7OpenWordBridge
open scoped BigOperators

open Rows7To12UnconditionalComparisonPush (dets)
open Finset

open Rows7To12UnconditionalComparisonPush (maskOp mask_chart)

def pairMask : Fin 3 → List DetLetter :=
  ![maskLetters 3,maskLetters 1,maskLetters 2 ++ maskLetters 1 ++ maskLetters 1]

def pairWord (a b : Fin 3) : List DetLetter :=
  [.confStep] ++ pairMask a ++ [.confStep] ++ pairMask b ++ [.confStep]

def pairOf (i j : Color) : Fin 3 := ![0,1,2,0] (xorFin4 i j)

theorem mask_fixed (i : Color) (x : Space ho) (hx : chart ho x = x) :
    act ho (maskLetters i) x = x := by
  change maskOp ho i x = x
  conv_lhs => rw [← hx, ← mul_apply_eq_comp, mask_chart, hx]

theorem combine_masks (i j : Color) (h : i ≠ j) :
    act ho (maskLetters i) * act ho (maskLetters j) = act ho (pairMask (pairOf i j)) := by
  rw [← act_append]
  apply act_normal
  fin_cases i <;> fin_cases j <;> first | rfl | exact (h rfl).elim

theorem three_walk (x : Space ho) (hx : chart ho x = x) (i j k : Color)
    (h : i ≠ j) (g : j ≠ k) :
    ⟪x, travel ho [i,j,k] x⟫ = ⟪x, act ho (pairWord (pairOf i j) (pairOf j k)) x⟫ := by
  have hleft (y : Space ho) : ⟪x, act ho (maskLetters i) y⟫ = ⟪x,y⟫ := by
    conv_lhs => lhs; rw [← mask_fixed ho i x hx]
    rw [act_inner]
  have he (c : Color) :
      step ho c = act ho (maskLetters c) * act ho [.confStep] * act ho (maskLetters c) := by
    rw [step, edge, act_append, act_append]
  rw [travel_cons, travel_cons, travel_cons, travel_nil, mul_one, he, he, he,
    pairWord, act_append, act_append, act_append, act_append, ← combine_masks ho i j h,
    ← combine_masks ho j k g]
  simp only [mul_apply_eq_comp, hleft, mask_fixed ho k x hx]

theorem six_pairs (f : Fin 3 → Fin 3 → ℝ) :
    (∑ i : Color, ∑ j : Color, if i = j then 0 else
      ∑ k : Color, if i = k ∨ j = k then 0 else f (pairOf i j) (pairOf j k)) / 4 =
      ∑ a : Fin 3, ∑ b : Fin 3, if a = b then 0 else f a b := by
  have h (i j : Color) : pairOf i j =
      ![![0,1,2,0],![1,0,0,2],![2,0,0,1],![0,2,1,0]] i j := by
    fin_cases i <;> fin_cases j <;> rfl
  simp [Fin.sum_univ_four, Fin.sum_univ_three, h]
  ring

theorem cubic_form (x : Space ho) (hx : chart ho x = x) :
    cubic ho x x =
      ∑ a : Fin 3, ∑ b : Fin 3, if a = b then 0 else ⟪x, act ho (pairWord a b) x⟫ := by
  rw [← six_pairs (fun i j => ⟪x, act ho (pairWord i j) x⟫), cubic]
  apply congrArg (· / (4 : ℝ))
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  split
  · rfl
  · rename_i h
    refine sum_congr rfl fun k _ => ?_
    split
    · rfl
    · rename_i g
      exact three_walk ho x hx i j k h (not_or.mp g).2

def fieldCubic : Family := fun p =>
  ∑ a : Fin 3, ∑ b : Fin 3, if a = b then 0 else symmetricDet (pairWord a b) p

theorem cubic_link :
    Link ho fieldCubic (fun x => cubic ho (chart ho x) (chart ho x)) := by
  let C (a b : Fin 3) : Family := fun p =>
    if a = b then 0 else symmetricDet (pairWord a b) p
  let f (a b : Fin 3) (x : Space ho) :=
    if a = b then 0 else ⟪chart ho x, act ho (pairWord a b) (chart ho x)⟫
  have h (i j : Fin 3) : Link ho (C i j) (f i j) := by
    unfold C f
    split
    · exact Link.zero
    · exact symmetricDet_link ho _
  simp_rw [cubic_form ho _ ((chart_projection ho).idem _)]
  exact Link.sum univ (B := fun i p => ∑ j, C i j p)
    (f := fun i x => ∑ j, f i j x) fun i => Link.sum univ (h i)

def row13Field : Family :=
  fun p => Row12AndRows911BulkMomentsPush.combo (ZMod p) 1 terms + row13Theta • fieldCubic p

include ho in
theorem row13_upper : OnCliques row13Field 0 := by
  obtain ⟨hs,L,hr,h⟩ := (cubic_link ho).scale row13Theta
  refine combo_upper ho 1 terms hr hs ?_
  intro x
  rw [h]
  exact chart_upper ho x

end

end Paley.Higher.SignedLines
