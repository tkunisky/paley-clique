/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.FourAxisReduction
import all Paley.Arithmetic.Row5MellinCommutationCollapse
import all Paley.Arithmetic.Toolkit.AdmissiblePaths
import all Paley.FreeProb.Rows7To12FromOpenWordCascade
import Mathlib.Tactic

/-!
Induction on the cost of a word.
Each terminal contribution uses either the deterministic group trace or uniform cancellation.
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

open Rows7To12FromOpenWordCascadePush (detMean)

/-- The scalar trace obtained by contraction. Each branch is an operator identity
modulo bounded trace norm, uniformly in the field. The two terminal rules are
the group trace and vanishing on reduced words. -/
inductive Centering : Script → ℝ → Prop
  | det (g : List DetLetter) : Centering (g.map .det) (detMean g)
  | reduced {w : Script} (h : SquareAxis.Valid w) : Centering w 0
  | sum {w : Script} {S : Finset Sextet} {u : Sextet → Script} {m : Sextet → ℝ}
      (h : Branch w S u) (hm : ∀ i ∈ S, Centering (u i) (m i)) :
      Centering w (∑ i ∈ S, m i)

theorem exists_centering (w : Script) : ∃ m, Centering w m := by
  induction w using (measure size).wf.induction with
  | h w ih =>
    rcases classify w with ⟨g, rfl⟩ | h | ⟨S, u, h⟩
    · exact ⟨_, .det g⟩
    · exact ⟨_, .reduced h⟩
    · have aux : ∀ i ∈ S, ∃ m, Centering (u i) m := fun i hi => ih _ (h.1 i hi)
      choose! m hm using aux
      exact ⟨_, .sum h hm⟩

open Rows7To12FromOpenWordCascadePush (detC detC_large det_bound)

private theorem branch_trace (p : ℕ) [Fact p.Prime] (hp : p % 4 = 1) (hn : 13 ≤ p)
    {w : Script} {S : Finset Sextet} {u : Sextet → Script} (h : Branch w S u) :
    let τ := traceWord (ZMod p) (card_zmod_mod_four p hp)
    |τ w - ∑ i ∈ S, τ (u i)| ≤ 48 * 3 ^ size w * weight w / Real.sqrt p := by
  have he := abs_trace_sub_le_of_near (h.2.2 _ (card_zmod_mod_four p hp))
  have hu := wt_nonneg w
  simp only [traceWord, ← sum_div, ← sub_div, ← Matrix.trace_sum]
  simpa only [mul_zero, zero_add] using
    abs_div_card_units_le hn (A := 0) (B := 48 * 3 ^ size w * weight w) le_rfl
      (by positivity) (by simpa only [zero_mul, zero_add] using he)

theorem comparison :
    ∃ C B : ℝ, 1 ≤ C ∧ 1 ≤ B ∧
    ∀ (p : ℕ) [Fact p.Prime] (hp : p % 4 = 1), 13 ≤ p →
      ∀ (w : Script) (m : ℝ), Centering w m →
        |traceWord (ZMod p) (card_zmod_mod_four p hp) w - m| ≤
          C * B ^ size w * weight w / Real.sqrt p := by
  obtain ⟨c, b, hc, hb, ho⟩ := QuartetSquare.uniform
  let C := detC + c
  let B := 6 + b
  have hC : detC ≤ C := le_add_of_nonneg_right hc.le
  have hD := detC_large
  have hB : 6 ≤ B := by unfold B; linarith
  have hC0 : 0 ≤ C := by linarith
  have hB0 : 1 ≤ B := by linarith
  refine ⟨C, B, by linarith, hB0, fun p _ hp hn w m hm => ?_⟩
  let τ := traceWord (ZMod p) (card_zmod_mod_four p hp)
  induction hm with
  | det g =>
    change |τ (ds g) - detMean g| ≤ C * B ^ size (ds g) * weight (ds g) / Real.sqrt p
    rw [size_ds, wt_ds, mul_one]
    unfold τ
    rw [traceWord, eval_ds]
    refine (det_bound g p hp hn).trans ?_
    gcongr
    linarith
  | @reduced w h =>
    rw [sub_zero, traceWord]
    have ha := ho w h _ (card_zmod_mod_four p hp) (by rw [ZMod.ringChar_zmod_n]; omega)
    rw [ZMod.card] at ha
    refine ha.trans (div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _))
    refine le_trans ?_ (le_mul_of_one_le_right (by positivity) (wt_one w))
    have hcb : c ≤ C := by unfold C; linarith
    have hbB : b ≤ B := by unfold B; linarith
    exact mul_le_mul hcb ((pow_le_pow_left₀ (by linarith) hbB _).trans
      (pow_le_pow_right₀ hB0 (size_bound w))) (by positivity) hC0
  | @sum w S u m h _ ih =>
    let n := size w - 1
    have hw := wt_one w
    have hz : 0 < size w := by
      by_contra! hx
      have he : S = ∅ := eq_empty_iff_forall_notMem.mpr fun i hi => by
        have := h.1 i hi
        omega
      have hs := h.2.1
      rw [he, sum_empty] at hs
      linarith
    have hsum : |(∑ i ∈ S, τ (u i)) - ∑ i ∈ S, m i| ≤
        C * B ^ n * weight w / Real.sqrt p := by
      rw [← sum_sub_distrib, ← h.2.1, mul_sum, sum_div]
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i hi => (ih i hi).trans ?_)
      have hi' := h.1 i hi
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hB0 (by unfold n; omega)) hC0)
        (wt_nonneg _)) (Real.sqrt_nonneg _)
    refine (abs_sub_le _ (∑ i ∈ S, τ (u i)) _).trans
      ((add_le_add (branch_trace p hp hn h) hsum).trans ?_)
    rw [← add_div, ← add_mul]
    apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
    apply mul_le_mul_of_nonneg_right _ (by linarith)
    rw [show size w = n + 1 by unfold n; omega, pow_succ, pow_succ]
    have h3 : (3 : ℝ) ^ n ≤ B ^ n := pow_le_pow_left₀ (by norm_num) (by linarith) _
    have hmul := mul_le_mul_of_nonneg_left hB (show 0 ≤ C * B ^ n by positivity)
    nlinarith [mul_le_mul_of_nonneg_right (show 48 ≤ C by linarith)
      (show 0 ≤ B ^ n by positivity)]

end

end Paley.Higher.FourAxis
