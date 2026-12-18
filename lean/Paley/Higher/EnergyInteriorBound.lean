/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.EnergyRows

import Mathlib.Tactic

/-!
Keeping the finite correction to the conditional mean
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Higher.EnergyPlan

open Paley.FreeProb Paley.Quartet Paley.Spectral Paley.Tree
open CliqueFrameArithmeticBridge Row12TwoCopyOperatorBridge Row12FromOpenWordBridge
open Row12AndRows911BulkMomentsPush FiveFaceCliqueBridge
open Paley.Arithmetic Row5SineDiagonalization ChartToOpenPathComparison
open Filter Topology Matrix Finset
open scoped BigOperators

noncomputable section

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
variable {S : Finset (Option K)} {T : Option K × Option K × Option K}

open Row12IndependentMarkBridge Row12SpectralTailAndAnchorBridge AppendixAAdmissible

local notation "C" => projConfR K
local notation "U" => projU K

variable (hq : Fintype.card K % 4 = 1)
variable (hc : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → projConfR K x y = 1)
variable (ht : T ∈ orderedTriples S)

open TwoCopiesRowLimitBridge Row12DistinctTripleRepair

local notation "n" => (S.card : ℝ)
local notation "yq" => ((1 : ℝ) / Real.sqrt (Fintype.card K : ℝ))

open SignedLines

variable (P : EnergyPlan)

def restShift (S : Finset (Option K)) (T : Option K × Option K × Option K) :=
  𝔼 a ∈ rest S T, P.shift (anchorV T a)

include ht in
theorem rest_sum :
    (∑ a ∈ rest S T, P.shift (anchorV T a)) = (n - 3) * P.restShift S T := by
  rw [restShift, ← card_mul_expect, card_rest ht, Nat.cast_sub (three_le_card ht)]
  norm_num

include hq hc ht in
theorem mean_correct :
    P.meanCorrect (TwoCopies.scale S) yq n⁻¹ (P.restShift S T) = markMean S T := by
  have hn : n ≠ 0 := Nat.cast_ne_zero.mpr (by have := three_le_card ht; omega)
  have h := P.rest_sum ht
  simp only [VertexTest.shift, sum_sub_distrib, sum_const, nsmul_eq_mul, card_rest ht,
    Nat.cast_sub (three_le_card ht), Nat.cast_ofNat] at h
  rw [meanCorrect, markMean, Row12IndependentMarkBridge.mean_eq hq hc ht, TwoCopies.scale]
  rw [eq_div_iff hn]
  field_simp
  linear_combination -Real.sqrt (Fintype.card K) * h

include hq hc ht in
theorem inner_energy_formula (hn : 4 ≤ S.card) :
    P.innerEnergy S T =
      𝔼 a ∈ rest S T, P.energyAt (anchorV T a)
        (P.insideVector (TwoCopies.scale S) yq (anchorV T a) (P.restShift S T)) := by
  rw [innerEnergy, chart_internal hq hc ht hn, expect_eq_sum_div_card,
    chartLevel_sq, card_rest ht, div_eq_inv_mul _ (((S.card - 3 : ℕ) : ℝ))]
  congr 1
  refine sum_congr rfl fun a _ => ?_
  congr 1
  ext i
  fin_cases i <;> simp [insideVector, P.rest_sum ht, TwoCopies.scale, Nat.cast_sub hn] <;> ring

theorem shift_bound {t : ℝ} (h : |t| ≤ 2) : |P.shift t| ≤ 3 := by
  have hl := P.low
  have hu := P.high
  obtain ⟨ha, hb⟩ := abs_le.mp h
  unfold VertexTest.shift
  rw [abs_le]; constructor <;> linarith

theorem rest_bound (h : HasseRest S T) : P.restShift S T ∈ Set.Icc (-3 : ℝ) 3 :=
  abs_le.mp (abs_expect_le (fun a ha => P.shift_bound (h a ha)) (by norm_num))

def StableInside (S : Finset (Option K)) (ε : ℝ) : Prop :=
  ∀ t ∈ Set.Icc (-2 : ℝ) 2, ∀ m ∈ Set.Icc (-3 : ℝ) 3,
    ε ≤ P.insideGap (TwoCopies.scale S) yq (S.card : ℝ)⁻¹ t m

include hq hc ht in
theorem inner_lower (hn : 4 ≤ S.card) (h : HasseRest S T) {ε : ℝ} (he : P.StableInside S ε) :
    ε ≤ P.innerEnergy S T + (P.innerPay (markMean S T) ((markMean S T) ^ 2) (restSquare S T) -
      P.ma * (P.restShift S T)^2) := by
  have hs := rest_nonempty ht hn
  have h0 := expect_le_expect (s := rest S T)
    (fun a ha => he _ (abs_le.mp (h a ha)) _ (P.rest_bound h))
  rw [expect_const hs, P.expect_balance hs (anchorV T) (m := P.restShift S T) rfl,
    P.mean_correct hq hc ht, ← P.inner_energy_formula hq hc ht hn] at h0
  exact h0

include ht in
theorem square_lower (hn : 4 ≤ S.card) :
    P.c ^ 2 + 2 * P.c * P.restShift S T ≤ restSquare S T := by
  have ht' (a : Option K) : P.c ^ 2 + 2 * P.c * P.shift (anchorV T a) ≤
      anchorV T a ^ 2 := by
    unfold VertexTest.shift
    nlinarith only [sq_nonneg (anchorV T a - P.c)]
  have h := expect_le_expect (s := rest S T) (fun a _ => ht' a)
  rw [expect_add_distrib, expect_const (rest_nonempty ht hn), ← mul_expect] at h
  exact h

def shiftUnique (S : Finset (Option K)) := 𝔼 t ∈ orderedTriples S, P.restShift S t

def innerMean (S : Finset (Option K)) := 𝔼 t ∈ orderedTriples S, P.innerEnergy S t

include hq hc in
theorem d_unique_eq (hn : 3 ≤ S.card) :
    dUnique S = P.meanCorrect (TwoCopies.scale S) yq n⁻¹ (P.shiftUnique S) := by
  rw [dUnique, expect_congr rfl fun t ht => (P.mean_correct hq hc ht).symm]
  simp only [meanCorrect, ← mul_expect, expect_sub_distrib, expect_add_distrib,
    expect_const (anchors_ne hn), shiftUnique]

theorem q_unique_lower (hn : 4 ≤ S.card) :
    P.c ^ 2 + 2 * P.c * P.shiftUnique S ≤ quartetMeanSq S := by
  have h := expect_le_expect (s := orderedTriples S) fun _ ht => P.square_lower ht hn
  rw [expect_add_distrib, expect_const (anchors_ne (by omega)), ← mul_expect, q_unique] at h
  exact h

include hq hc in
theorem inner_average (hn : 4 ≤ S.card) (hv : ∀ t ∈ orderedTriples S, HasseRest S t)
    {ε : ℝ} (he : P.StableInside S ε) :
    ε ≤ P.innerMean S + (P.innerPay (dUnique S) (jUnique S) (quartetMeanSq S) -
      P.ma * pairJ P.c S) := by
  have hs := anchors_ne (S := S) (by omega)
  have h := expect_le_expect (s := orderedTriples S) fun t ht =>
    P.inner_lower hq hc ht hn (hv t ht) he
  rw [expect_const hs, expect_add_distrib, expect_sub_distrib, P.expect_pay hs, q_unique,
    ← mul_expect] at h
  have he : pairJ P.c S = 𝔼 i ∈ orderedTriples S, P.restShift S i ^ 2 := by
    refine expect_congr rfl fun t ht => ?_
    simp only [restShift, VertexTest.shift, expect_sub_distrib, expect_const (rest_nonempty ht hn),
      pairShift]
  rw [he]
  exact h

end

end Paley.Higher.EnergyPlan
