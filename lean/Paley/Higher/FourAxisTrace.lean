/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.FourAxisCentering
import all Paley.Arithmetic.Row5MellinCommutationCollapse
import all Paley.Arithmetic.Toolkit.AdmissiblePaths
import all Paley.FreeProb.Rows7To12FromOpenWordCascade
import Mathlib.Tactic

/-!
The normalized trace differs from the limiting trace by an exponential in the word cost
divided by the square root of the field size. This also gives uniqueness of the reduction.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Higher.FourAxis

open Paley.Arithmetic AppendixAAdmissible AppendixAL2 AppendixAMellinStep
open MellinByConference.Curve.Convolution MellinBlocks
open MellinByConference.Curve.Convolution.Vertex
open SquareAxis (Token Script project extent)
open Paley.FreeProb Row5PureCovariantMarginalClosure
open Row5MellinCommutationCollapsePush Row5CycleWitnessAndBalancedCovClosure
open Row5PunctureAndRuleCombinatorics Row5DetRuleAndCenterComplete
open Row5RuleAndCenterClosing Row5DetAndAltOpenPaths Row5SineDiagonalization
open AmalgamatedCentering NonRetainedDetSheafPush TwistedNonRetainedClosing
open Finset Polynomial.Chebyshev
open scoped Matrix

noncomputable section

open Rows7To12FromOpenWordCascadePush (detMean unique_limit)

def modelTrace (w : Script) : ℝ := (exists_centering w).choose

theorem path_bound :
    ∃ C B : ℝ, 1 ≤ C ∧ 1 ≤ B ∧
    ∀ (p : ℕ) [Fact p.Prime] (hp : p % 4 = 1), 13 ≤ p →
      ∀ w : Script, |traceWord (ZMod p) (card_zmod_mod_four p hp) w - modelTrace w| ≤
          C * B ^ size w / Real.sqrt p := by
  obtain ⟨C, B, hC, hB, h⟩ := comparison
  refine ⟨C, B * 2, hC, by linarith, fun p _ hp hn w => ?_⟩
  have hw : Centering w (modelTrace w) := (exists_centering w).choose_spec
  refine (h p hp hn w _ hw).trans ?_
  rw [mul_pow, ← mul_assoc]
  have hle := (wt_pow w).trans (pow_le_pow_right₀ (by norm_num) (size_bound w))
  have hc : 0 ≤ C := by linarith
  have hb : 0 ≤ B := by linarith
  gcongr

/-- Any valid order of contractions gives the same scalar. -/
theorem modelTrace_eq_of_centering
    {w : Script} {m : ℝ} (h : Centering w m) : modelTrace w = m := by
  obtain ⟨C, B, _, _, hc⟩ := comparison
  obtain ⟨D, A, _, _, hd⟩ := path_bound
  apply unique_limit (D * A ^ size w + C * B ^ size w * weight w)
  intro p _ hp hn
  have h₁ := hd p hp hn w
  rw [abs_sub_comm] at h₁
  rw [add_div]
  exact (abs_sub_le _ _ _).trans (add_le_add h₁ (hc p hp hn w m h))

theorem modelTrace_det (g : List DetLetter) :
    modelTrace (g.map .det) = detMean g :=
  modelTrace_eq_of_centering (.det g)

theorem modelTrace_admissible
    {w : Script} (h : SquareAxis.Valid w) : modelTrace w = 0 :=
  modelTrace_eq_of_centering (.reduced h)

theorem modelTrace_branch
    {w : Script} {S : Finset Sextet} {u : Sextet → Script} (h : Branch w S u) :
    modelTrace w = ∑ i ∈ S, modelTrace (u i) := by
  apply modelTrace_eq_of_centering
  apply Centering.sum (m := fun i => modelTrace (u i)) h
  intro i _
  obtain ⟨m, hm⟩ := exists_centering (u i)
  rw [modelTrace_eq_of_centering hm]
  exact hm

theorem modelTrace_append_comm (x y : Script) :
    modelTrace (x ++ y) = modelTrace (y ++ x) := by
  obtain ⟨C, B, _, _, h⟩ := path_bound
  apply unique_limit (C * B ^ size (x ++ y) + C * B ^ size (y ++ x))
  intro p _ hp hn
  have h₁ := h p hp hn (x ++ y)
  rw [abs_sub_comm, traceWord, eval_append, Matrix.trace_mul_comm,
    ← eval_append] at h₁
  rw [add_div]
  exact (abs_sub_le _ _ _).trans (add_le_add h₁ (h p hp hn (y ++ x)))

end

end Paley.Higher.FourAxis
