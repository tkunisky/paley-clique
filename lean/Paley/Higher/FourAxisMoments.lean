/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.FourAxisPowers
import all Paley.Arithmetic.Row5MellinCommutationCollapse
import all Paley.Arithmetic.Toolkit.AdmissiblePaths
import all Paley.FreeProb.Rows7To12FromOpenWordCascade
import Mathlib.Tactic

/-!
Moment comparison for the four axes.
The exponential base depends only on the linear combination and the lift bounds.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Higher.FourAxis

open Paley.Arithmetic AppendixAAdmissible AppendixAL2 AppendixAMellinStep
open MellinByConference.Curve.Convolution MellinBlocks
open MellinByConference.Curve.Convolution.Vertex
open Radial (Token Script project extent)
open Paley.FreeProb Row5PureCovariantMarginalClosure
open Row5MellinCommutationCollapsePush Row5CycleWitnessAndBalancedCovClosure
open Row5PunctureAndRuleCombinatorics Row5DetRuleAndCenterComplete
open Row5RuleAndCenterClosing Row5DetAndAltOpenPaths Row5SineDiagonalization
open AmalgamatedCentering NonRetainedDetSheafPush TwistedNonRetainedClosing
open Finset Polynomial.Chebyshev
open scoped Matrix
open Row10AndRow7OpenWordBridge ChartToOpenPathComparison CliqueFrameArithmeticBridge
open Rows6And8And10ChartBridge Rows9And11And12OutlierSectorBridge

noncomputable section

open Rows7To12FromOpenWordCascadePush (scale_bound exp_bound rem_exp)

/-- The factor four converts the full torus trace to the chart normalization. -/
def moment (L : Combo) (k : ℕ) : ℝ := 4 * evalLin modelTrace (power L k)

private theorem combo_estimate :
    ∃ C B : ℝ, 1 ≤ C ∧ 1 ≤ B ∧
    ∀ (p : ℕ) [Fact p.Prime] (hp : p % 4 = 1), 40 ≤ p →
      ∀ (L : Combo) (W : ℝ) (l : ℕ), CostBound (fun _ => True) L W l →
        |torusFactor p * evalLin (traceWord (ZMod p) (card_zmod_mod_four p hp)) L -
          4 * evalLin modelTrace L| ≤ W * (C * B ^ l) / Real.sqrt p := by
  obtain ⟨C, B, hc, hb, h⟩ := path_bound
  refine ⟨16 + 4 * C, 2 + B, by linarith, by linarith, fun p _ hp hn L W l hl => ?_⟩
  let τ := traceWord (ZMod p) (card_zmod_mod_four p hp)
  have hq := card_zmod_mod_four p hp
  have ha : |evalLin τ L| ≤ W * (2 : ℝ) ^ l := by
    refine (abs_evalLin_le _ _ _ ?_).trans (mul_le_mul_of_nonneg_right hl.1 (by positivity))
    intro t ht
    exact (trace_bound hq _).trans
        (((wt_pow _).trans (pow_le_pow_right₀ (by norm_num) (size_bound _))).trans
          (pow_le_pow_right₀ (by norm_num) (hl.2 t ht).2))
  have he : |evalLin τ L - evalLin modelTrace L| ≤ W * (C * B ^ l / Real.sqrt p) := by
    rw [← evalLin_sub]
    refine (abs_evalLin_le _ _ _ ?_).trans (mul_le_mul_of_nonneg_right hl.1 (by positivity))
    intro t ht
    exact (h p hp (by omega) _).trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hb (hl.2 t ht).2) (by linarith))
      (Real.sqrt_nonneg _))
  have hw := (l1Weight_nonneg L).trans hl.1
  refine (abs_sub_le _ (4 * evalLin τ L) _).trans ?_
  rw [← sub_mul, ← mul_sub, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
  refine (add_le_add (mul_le_mul (scale_bound hp hn) ha (abs_nonneg _) (by positivity))
    (mul_le_mul_of_nonneg_left he (by norm_num))).trans ?_
  calc
    _ ≤ 16 / Real.sqrt p * (W * (2 + B) ^ l) +
        4 * (W * (C * (2 + B) ^ l / Real.sqrt p)) := by gcongr <;> linarith
    _ = _ := by ring

open Rows9And11And12OutlierSectorBridge

/-- One formal combination works for every field, including its coefficients.
The three real constants bound the remainder and the two operator norms. -/
def Realizes (A : Family) (L : Combo) : Prop :=
  ∃ R a c : ℝ, 0 ≤ R ∧ 1 ≤ c ∧ a ≤ c ∧
    ∀ (p : ℕ) [Fact p.Prime] (hp : p % 4 = 1),
      Lift (card_zmod_mod_four p hp) (A p) L R a ∧ Quartet.matOpNormLe (A p) c

private theorem combo_max (L : Combo) :
    ∃ l : ℕ, CostBound (fun _ => True) L (l1Weight L) l := by
  refine ⟨(L.map fun t => size t.2).sum, le_rfl, fun t ht => ⟨trivial, ?_⟩⟩
  exact List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem ht)

/-- All positive orders, with a single base for the error, before choosing the
logarithmic growth rate. -/
theorem moment_comparison
    {A : Family} {L : Combo} (h : Realizes A L) :
    ∃ D : ℝ, 0 < D ∧ ∀ (p : ℕ) [Fact p.Prime], 40 ≤ p → p % 4 = 1 →
      ∀ k : ℕ, k ≠ 0 → |normTrace (A p ^ k) - moment L k| ≤ D ^ k / Real.sqrt p := by
  obtain ⟨R, a, c, hr, hc, hac, h⟩ := h
  obtain ⟨C, B, hC, hB, he⟩ := combo_estimate
  obtain ⟨l, hl⟩ := combo_max L
  let X := 2 * (1 + R) * c
  let Y := l1Weight L * ((C * B) * B ^ l)
  have hw := l1Weight_nonneg L
  have hx : 0 < X := by unfold X; positivity
  have hy : 0 ≤ Y := by unfold Y; positivity
  refine ⟨X + Y, by positivity, fun p _ hn hp k hk => ?_⟩
  obtain ⟨hm, hb⟩ := h p hp
  have ht := lift_power hm hb hc le_rfl hac k
  have hs := six_mul_sqrt_le_sub_one hn
  have hsp : 0 < Real.sqrt (p : ℝ) := by positivity
  have hp1 : (0 : ℝ) < p - 1 := by linarith
  have hrem : torusFactor p * ((1 / 2 + k * R) * c ^ k / ((p : ℝ) - 1)) ≤
      X ^ k / Real.sqrt p := by
    rw [← mul_div_assoc, div_le_div_iff₀ hp1 hsp]
    have hf : torusFactor p * Real.sqrt p ≤ (p : ℝ) - 1 :=
      (mul_le_mul_of_nonneg_right (torusFactor_le_six hp (by omega)) hsp.le).trans hs
    have hb' : (1 / 2 + k * R) * c ^ k ≤ X ^ k := by
      unfold X
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (rem_exp hr hk) (by positivity)
    rw [mul_right_comm, mul_comm (torusFactor p * _)]
    exact mul_le_mul hb' hf (mul_nonneg torusFactor_nonneg hsp.le) (by positivity)
  have he' := he p hp hn _ _ _ (bounds_power hl k)
  have hc' : l1Weight L ^ k * (C * B ^ (1 + k * l)) ≤ Y ^ k := by
    unfold Y
    rw [pow_add, pow_one, ← mul_assoc C, Nat.mul_comm k l, pow_mul, mul_pow, mul_pow]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (exp_bound (one_le_mul_of_one_le_of_one_le hC hB) hk) (by positivity)) (by positivity)
  refine (abs_sub_le _ _ _).trans ((add_le_add
    ((abs_normTrace hp ht).trans hrem)
    (he'.trans (div_le_div_of_nonneg_right hc' hsp.le))).trans ?_)
  rw [← add_div]
  exact div_le_div_of_nonneg_right (pow_add_pow_le hx.le hy hk) hsp.le

end

end Paley.Higher.FourAxis
