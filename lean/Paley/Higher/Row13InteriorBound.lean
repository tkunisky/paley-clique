/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.ChartEnergyCoordinates
public import Paley.FreeProb.Row12DistinctTripleRepair
public import Paley.FreeProb.TwoCopiesRowLimitBridge
import Mathlib.Tactic

/-!
Finite interior bound with the conditional mean over all marks.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Higher.SignedLines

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

def restShift (S : Finset (Option K)) (T : Option K × Option K × Option K) :=
  𝔼 a ∈ rest S T, shift (anchorV T a)

def restSquare (S : Finset (Option K)) (T : Option K × Option K × Option K) :=
  𝔼 a ∈ rest S T, anchorV T a ^ 2

def markMean (S : Finset (Option K)) (T : Option K × Option K × Option K) :=
  TwoCopies.mean S T.1 T.2.1 T.2.2

omit [Field K] [Fintype K] in
include ht in
theorem rest_nonempty (hn : 4 ≤ S.card) : (rest S T).Nonempty := by
  rw [← card_pos, card_rest ht]
  omega

include ht in
theorem rest_sum :
    (∑ a ∈ rest S T, shift (anchorV T a)) = (n - 3) * restShift S T := by
  rw [restShift, ← card_mul_expect, card_rest ht, Nat.cast_sub (three_le_card ht)]
  norm_num

include hq hc ht in
theorem mean_correct :
    meanCorrect (TwoCopies.scale S) yq n⁻¹ (restShift S T) = markMean S T := by
  have hn : n ≠ 0 := Nat.cast_ne_zero.mpr (by have := three_le_card ht; omega)
  have h := rest_sum ht
  simp only [shift, sum_sub_distrib, sum_const, nsmul_eq_mul, card_rest ht,
    Nat.cast_sub (three_le_card ht), Nat.cast_ofNat] at h
  rw [meanCorrect, markMean, Row12IndependentMarkBridge.mean_eq hq hc ht, TwoCopies.scale]
  rw [eq_div_iff hn]
  field_simp
  linear_combination -Real.sqrt (Fintype.card K) * h

include hq hc ht in
theorem inner_energy_formula (hn : 4 ≤ S.card) :
    innerEnergy S T =
      𝔼 a ∈ rest S T, row13Energy (anchorV T a)
        (insideVector (TwoCopies.scale S) yq (anchorV T a) (restShift S T)) := by
  rw [innerEnergy, chart_internal hq hc ht hn, expect_eq_sum_div_card,
    chartLevel_sq, card_rest ht, div_eq_inv_mul _ (((S.card - 3 : ℕ) : ℝ))]
  congr 1
  refine sum_congr rfl fun a _ => ?_
  congr 1
  ext i
  fin_cases i <;> simp [insideVector, rest_sum ht, TwoCopies.scale, Nat.cast_sub hn] <;> ring

theorem rest_hasse {p : ℕ} [Fact p.Prime] (hp : p % 4 = 1)
    {A : Finset (Option (ZMod p))} {t : Option (ZMod p) × Option (ZMod p) × Option (ZMod p)}
    (h : t ∈ orderedTriples A) : HasseRest A t := by
  intro a ha
  obtain ⟨_, h01, h02, h12⟩ := anchors_mem h
  obtain ⟨_, e, f, g⟩ := mem_rest.mp ha
  exact abs_quartetV_le_two_of_distinct hp h01 h02 h12 e.symm f.symm g.symm

theorem shift_bound {t : ℝ} (h : |t| ≤ 2) : |shift t| ≤ 3 := by
  obtain ⟨hl, hu, _⟩ := row13_params_valid
  obtain ⟨ha, hb⟩ := abs_le.mp h
  unfold shift
  rw [abs_le]; constructor <;> linarith

theorem rest_bound (h : HasseRest S T) : restShift S T ∈ Set.Icc (-3 : ℝ) 3 :=
  abs_le.mp (abs_expect_le (fun a ha => shift_bound (h a ha)) (by norm_num))

def StableInside (S : Finset (Option K)) (ε : ℝ) : Prop :=
  ∀ t ∈ Set.Icc (-2 : ℝ) 2, ∀ m ∈ Set.Icc (-3 : ℝ) 3,
    ε ≤ insideGap (TwoCopies.scale S) yq (S.card : ℝ)⁻¹ t m

include hq hc ht in
theorem inner_lower (hn : 4 ≤ S.card) (h : HasseRest S T) {ε : ℝ} (he : StableInside S ε) :
    ε ≤ innerEnergy S T + innerPay (markMean S T) ((markMean S T) ^ 2) (restSquare S T) := by
  have hs := rest_nonempty ht hn
  have h0 := expect_le_expect (s := rest S T)
    (fun a ha => he _ (abs_le.mp (h a ha)) _ (rest_bound h))
  rw [expect_const hs, expect_balance hs (anchorV T) (m := restShift S T) rfl,
    mean_correct hq hc ht, ← inner_energy_formula hq hc ht hn] at h0
  exact h0

include ht in
theorem square_lower (hn : 4 ≤ S.card) :
    row13C ^ 2 + 2 * row13C * restShift S T ≤ restSquare S T := by
  have ht' (a : Option K) : row13C ^ 2 + 2 * row13C * shift (anchorV T a) ≤
      anchorV T a ^ 2 := by
    unfold shift
    nlinarith only [sq_nonneg (anchorV T a - row13C)]
  have h := expect_le_expect (s := rest S T) (fun a _ => ht' a)
  rw [expect_add_distrib, expect_const (rest_nonempty ht hn), ← mul_expect] at h
  exact h

end

end Paley.Higher.SignedLines
