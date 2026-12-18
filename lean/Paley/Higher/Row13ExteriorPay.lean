/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.Row13ExteriorColumns

import Mathlib.Tactic

/-!
Comparing the exterior payment on a distinct triple with the independent columns.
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

def vertexPrice (t : ℝ) := row13A + row13Beta * t

def outerPay (s a b : ℝ) :=
  vertexPrice s * (a*a) + (2 * row13X) * (a*b)

def repairedRow (S : Finset (Option K)) (T : Option K × Option K × Option K) :=
  ∑ z ∈ Sᶜ, outerPay (TwoCopies.outside T.1 T.2.1 T.2.2 z)
    (TwoCopies.weight S T.1 T.2.1 T.2.2 z) (cleanWeight' S T.1 T.2.1 T.2.2 z)

theorem price_bound {t : ℝ} (ht : |t| ≤ 2) : |vertexPrice t| ≤ 2 := by
  obtain ⟨hl, hu⟩ := abs_le.mp ht
  unfold vertexPrice row13A row13Beta
  rw [abs_le]
  constructor <;> linarith

theorem cross_bound : |2 * row13X| ≤ 2 := by norm_num [row13X]

theorem outer_pay_le {s : ℝ} (hs : |s| ≤ 2) (a b : ℝ) :
    outerPay s a b ≤ row13Energy s ![0, 0, a, b] := by
  refine le_trans (le_of_eq ?_) (row13_exterior_energy (abs_le.mp hs) a b)
  unfold outerPay vertexPrice
  ring

include hq ht in
theorem repaired_formula :
    repairedRow S T = ∑ z ∈ Sᶜ.filter (SignsAgree T),
      outerPay (C z T.1 * anchorV T z)
        (cliqueSum S (weightA S) z) (cliqueSum S (weightB S T) z) := by
  rw [repairedRow, sum_filter]
  refine sum_congr rfl fun z hz => ?_
  have hx := mem_compl.mp hz
  rw [cleanWeight'_of_distinct (anchors_mem ht).2, TwoCopies.weight, TwoCopies.weight']
  split_ifs with h
  · rw [mask_of_signsAgree hq hx ht h, one_mul, one_mul, extW_of_notMem hx,
      projU_mulVec_input, outside_of_signsAgree hq hx ht h]
    rfl
  · rw [mask_of_not_signsAgree hq hx ht h]
    simp [outerPay]

namespace Regular

variable (h : Regular S)

include h ht in
theorem agreed_vertex : ∀ z ∈ Sᶜ.filter (SignsAgree T), |C z T.1 * anchorV T z| ≤ 2 := by
  intro z hz
  obtain ⟨hz, ha⟩ := mem_filter.mp hz
  rw [← outside_of_signsAgree h.modfour (mem_compl.mp hz) ht ha]
  exact h.outside T (orderedTriples_subset ht) z hz

include h ht in
theorem exterior_triple :
    repairedRow S T ≤ outerEnergy S T + 24 * Real.sqrt (cost S) := by
  let s := Sᶜ.filter (SignsAgree T)
  have ha : ∑ i ∈ S, weightA S i ^ 2 ≤ 9 := by rw [sum_sq_weightA h.nonempty.card_pos]; norm_num
  have ha' : ∑ i ∈ S, weightA' S T i ^ 2 ≤ 9 := by rw [sum_sq_weightA' ht h.size]; norm_num
  have hb := sum_sq_weightB h.modfour h.clique ht h.size h.small (h.face T ht)
  have hm := (abs_le.mp (clique_product_gap h.modfour s
    (w := fun z => vertexPrice (C z T.1 * anchorV T z))
    (h.weight_first_cost ht) (h.weight_first_cost ht) ha' ha fun z hz =>
      price_bound (h.agreed_vertex ht z hz))).2
  have hx := (abs_le.mp (clique_product_gap h.modfour s (w := fun _ => 2 * row13X)
    (h.weight_first_cost ht) (h.weight_second_cost ht) ha' hb fun _ _ => cross_bound)).2
  rw [repaired_formula h.modfour ht, outerEnergy]
  refine le_trans (b := (∑ z ∈ s, outerPay (C z T.1 * anchorV T z)
    (cliqueSum S (weightA' S T) z) (cliqueSum S (shiftedWeight S T) z)) +
    24 * Real.sqrt (cost S)) ?_
      (add_le_add_left (sum_le_sum fun z hz => outer_pay_le (h.agreed_vertex ht z hz) _ _) _)
  simp only [outerPay, sum_add_distrib, s] at hm hx ⊢
  linarith only [hm, hx]

include h in
theorem repaired_norm (ha : T ∈ S ×ˢ S ×ˢ S) :
    ∑ z ∈ Sᶜ, cleanWeight' S T.1 T.2.1 T.2.2 z ^ 2 ≤ 9 := by
  by_cases he : T.1 ≠ T.2.1 ∧ T.1 ≠ T.2.2 ∧ T.2.1 ≠ T.2.2
  · have hu : T ∈ orderedTriples S := mem_filter.mpr ⟨ha, he⟩
    simp only [mem_product] at ha
    refine le_trans (b := ∑ z ∈ Sᶜ, cliqueSum S (weightB S T) z ^ 2)
      (sum_le_sum fun z hz => ?_) ((sum_sq_cliqueSum_le h.modfour _ _).trans
        (sum_sq_weightB h.modfour h.clique hu h.size h.small (h.face T hu)))
    rw [cleanWeight'_of_distinct he, TwoCopies.weight', mul_pow, projU_mulVec_input]
    exact mul_le_of_le_one_left (sq_nonneg _)
      (sq_mask_le_one h.modfour ha.1 ha.2.1 ha.2.2 (mem_compl.mp hz))
  · simp [cleanWeight'_of_not_distinct he]

theorem price_estimate {s : ℝ} (hs : |s| ≤ 2) (a b : ℝ) :
    |outerPay s a b| ≤ 3 * a ^ 2 + b ^ 2 := by
  rw [outerPay]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul (2 * row13X)]
  refine (add_le_add (mul_le_mul_of_nonneg_right (price_bound hs) (abs_nonneg _))
    (mul_le_mul_of_nonneg_right cross_bound (abs_nonneg _))).trans ?_
  rw [abs_mul a a, abs_mul a b]
  nlinarith only [sq_abs a, sq_abs b, sq_nonneg (|a| - |b|)]

include h in
theorem repaired_bound (ha : T ∈ S ×ˢ S ×ˢ S) :
    |repairedRow S T| ≤ 12 := by
  have hb := h.repaired_norm ha
  have he := h.outside T ha
  simp only [mem_product] at ha
  have hw := sum_sq_weight_le_one h.modfour ha.1 ha.2.1 ha.2.2
  rw [repairedRow]
  refine (abs_sum_le_sum_abs _ _).trans
    ((sum_le_sum fun z hz => price_estimate (he z hz) _ _).trans ?_)
  rw [sum_add_distrib, ← mul_sum]
  linarith only [hw, hb]

end Regular

def outerMean (S : Finset (Option K)) := 𝔼 t ∈ orderedTriples S, outerEnergy S t

theorem Regular.repaired_le (h : Regular S) :
    cleanOuterRows S outerPay ≤ outerMean S + 24 * Real.sqrt (cost S) + 3 / n * (12 + 12) := by
  have hr := (abs_le.mp (repeat_cost h.three (repairedRow S) (by norm_num)
    fun _ ht => h.repaired_bound ht)).2
  have hm := expect_le_expect (s := orderedTriples S) fun _ ht => h.exterior_triple ht
  rw [expect_add_distrib, expect_const (anchors_ne h.three)] at hm
  rw [cleanOuterRows, TwoCopies.marks, marks_eq_expect]
  change (𝔼 t ∈ S ×ˢ S ×ˢ S, repairedRow S t) ≤ _
  rw [outerMean]
  linarith only [hr, hm]

end

end Paley.Higher.SignedLines
