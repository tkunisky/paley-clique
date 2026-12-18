/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.Row15QuarticForm
public import Paley.Higher.SignedLineCubicMasks
import Mathlib.Tactic

/-!
Fourth-order paths as three masks in the chart
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Higher.ResidualTree

open Paley.FreeProb Rows7To12ModelComparisonsPush
open Paley.Tree Paley.Tree.Cholesky SignedLines
open Row13Tree (embed)
open scoped RealInnerProductSpace

noncomputable section

variable (ho : Rows6To23.OpenWordCancellationStmt)

open PairCert.Row15 Finset

open Paley.Arithmetic AppendixAAdmissible Row5PunctureAndRuleCombinatorics
open Row5DetAndAltOpenPaths Row5SineDiagonalization AmalgamatedCentering
open Rows7To12FromOpenWordCascadePush ChartToOpenPathComparison
open Rows9And11And12OutlierSectorBridge Row12SpectralTailAndAnchorBridge
open FiveFaceCliqueBridge Paley.Quartet Paley.Spectral QuartetFreeMoments
open Row12AndRows911BulkMomentsPush Row10AndRow7OpenWordBridge

def quarticWord (a d b : Fin 3) : List DetLetter :=
  [.confStep] ++ pairMask a ++ [.confStep] ++ pairMask d ++ [.confStep] ++
    pairMask b ++ [.confStep]

def third (a b : Fin 3) : Fin 3 := ![![0,2,1],![2,0,0],![1,0,0]] a b

theorem mask_table (i j : Color) : pairOf i j =
    ![![0,1,2,0],![1,0,0,2],![2,0,0,1],![0,2,1,0]] i j := by
  fin_cases i <;> fin_cases j <;> rfl

theorem four_walk (x : Space ho) (hx : chart ho x = x) (i j k l : Color)
    (h : i ≠ j) (g : j ≠ k) (e : k ≠ l) :
    ⟪x, travel ho [i,j,k,l] x⟫ =
      ⟪x, act ho (quarticWord (pairOf i j) (pairOf j k) (pairOf k l)) x⟫ := by
  have hleft (y : Space ho) : ⟪x, act ho (maskLetters i) y⟫ = ⟪x,y⟫ := by
    conv_lhs => lhs; rw [← mask_fixed ho i x hx]
    rw [act_inner]
  have he (c : Color) :
      SignedLines.step ho c =
        act ho (maskLetters c) * act ho [.confStep] * act ho (maskLetters c) := by
    rw [SignedLines.step, edge, act_append, act_append]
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
      1/3 * ∑ a : Fin 3, ⟪x, act ho (pairWord a a) x⟫ := by
  have e (i j : Color) : (if i = j then 0 else ⟪x,travel ho [i,j,i] x⟫) =
      if i = j then 0 else ⟪x,act ho (pairWord (pairOf i j) (pairOf j i)) x⟫ := by
    split
    · rfl
    · rename_i h
      exact three_walk ho x hx i j i h (Ne.symm h)
  simp only [alternatingThree, e, mask_table]
  simp [Fin.sum_univ_four, Fin.sum_univ_three]
  ring

def path4 (x : Space ho) (a d b : Fin 3) :=
  ⟪x,act ho (quarticWord a d b) x⟫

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
  unfold nearFour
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
  unfold endFour
  simp only [Fin.sum_univ_four]
  simp (disch := decide) only [e]
  simp [Fin.sum_univ_three, mask_table, third]
  ring

end

end Paley.Higher.ResidualTree
