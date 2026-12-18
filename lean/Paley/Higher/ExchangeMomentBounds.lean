/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.ExchangeGramInterpretation

import Mathlib.Tactic

/-!
Scalar inequalities and uniform bounds on the moments in the finite correction
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Higher.ExchangeTree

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

local notation "yq" => ((1 : ℝ) / Real.sqrt (Fintype.card K : ℝ))

open SignedLines

open PairCert.Row17 Rows7To12ModelComparisonsPush

open Rows9And11And12OutlierSectorBridge

open WideCert.Row17

open ResidualTree
open Row5FiniteFieldChart

variable {i j k : Option K}
variable (hi : i ∈ S) (hj : j ∈ S) (hk : k ∈ S)

local notation "n" => (S.card : ℝ)
local notation "bS" => cliqueVec S
local notation "ws" => (U *ᵥ cliqueVec S)

theorem avg_norm (hs : S.Nonempty) (a : Fin 5) :
    Vfull S a a ≤ gram S a a := by
  simp only [Vfull, ResidualTree.gram, avgGram, of_apply, dotProduct, expect_sum_comm]
  refine sum_le_sum fun z _ => ?_
  let t := avgColumn S a z
  have h := expect_nonneg (s := S) fun i _ => sq_nonneg (columns S i a z - t)
  simp only [sub_sq] at h
  simp only [expect_add_distrib, expect_sub_distrib, expect_const hs, ← expect_mul,
    ← mul_expect, sq, t, avgColumn] at h
  unfold avgColumn
  linarith only [h]

include hq hc in
theorem H₆_le (hs : S.Nonempty) : H₆ S ≤ fourthBias S := by
  have h := avg_norm hs 2
  rw [gram_full hq hc hs] at h
  exact h

include hq hc in
theorem H₆_ge (hs : S.Nonempty) : TwoCopies.scale S ^ 2 * M₁ S ≤ H₆ S := by
  have ha : 0 ≤ Dex S 3 3 := sum_nonneg fun z _ => mul_self_nonneg _
  rw [Dex_eq hq hc hs, Matrix.sub_apply, avg_full hq hc hs] at ha
  apply sub_nonneg.mp at ha
  convert ha using 1
  · norm_num [inGram, base, delta]
  · rfl

theorem H₆_nonneg (S : Finset (Option K)) : 0 ≤ H₆ S := Quartet.dotProduct_self_nonneg _

theorem M₁_nonneg (S : Finset (Option K)) : 0 ≤ M₁ S :=
  expect_nonneg fun _ _ => sq_nonneg _

theorem M₂_nonneg (S : Finset (Option K)) : 0 ≤ M₂ S :=
  expect_nonneg fun _ _ => expect_nonneg fun _ _ => sq_nonneg _

theorem M₂_le (hs : S.Nonempty) : M₂ S ≤ TwoCopies.second S := by
  linarith only [second_ge hs, square_difference hs]

theorem second_le (hv : SmallMeans S) : TwoCopies.second S ≤ 49 := by
  have h : |TwoCopies.second S| ≤ 49 := by
    refine abs_expect_le (fun i hi => abs_expect_le (fun j hj =>
      abs_expect_le (fun x hx => ?_) (by norm_num)) (by norm_num)) (by norm_num)
    rw [abs_of_nonneg (sq_nonneg _)]
    exact (sq_le_sq.mpr ((hv.2 i hi j hj x hx).trans (le_abs_self _))).trans (by norm_num)
  exact le_trans (le_abs_self _) h

include hq hc in
theorem fourth_le (hs : S.Nonempty) (hv : SmallMeans S) : fourthBias S ≤ 7 := by
  have h : |TwoCopies.first S| ≤ 7 :=
    abs_expect_le (fun i hi => abs_expect_le (fun j hj =>
      abs_expect_le (hv.2 i hi j hj) (by norm_num)) (by norm_num)) (by norm_num)
  rw [bias_exact hq hc hs]
  refine (le_abs_self _).trans ?_
  rw [abs_mul, abs_of_nonneg (show 0 ≤ TwoCopies.scale S by unfold TwoCopies.scale; positivity)]
  exact (mul_le_mul hv.1 h (abs_nonneg _) zero_le_one).trans (by norm_num)

omit [Field K] [DecidableEq K] in
theorem cross_bound {u v : Option K → ℝ} (hu : u ⬝ᵥ u ≤ 7) (hv : v ⬝ᵥ v ≤ 7) :
    |u ⬝ᵥ v| ≤ 7 := by
  have h₁ := Quartet.dotProduct_self_nonneg (u - v)
  have h₂ := Quartet.dotProduct_self_nonneg (u + v)
  simp only [sub_dotProduct, dotProduct_sub, add_dotProduct, dotProduct_add,
    dotProduct_comm v u] at h₁ h₂
  rw [abs_le]
  constructor <;> linarith

include hq hc in
theorem V32_bound (hs : S.Nonempty) (hv : SmallMeans S) : |Vfull S 3 2| ≤ 7 := by
  have h := (H₆_le hq hc hs).trans (fourth_le hq hc hs hv)
  apply cross_bound _ h
  rw [avg_fourth_U, dotProduct_projU_mulVec hq]
  exact h

include hq hc in
theorem V42_bound (hs : S.Nonempty) (hv : SmallMeans S) : |Vfull S 4 2| ≤ 7 := by
  have h := avg_norm hs 4
  rw [gram_full hq hc hs] at h
  have he : |fourMean S third| ≤ 1 :=
    abs_expect_le (fun _ hi => four_bound hq hc hs hi third) zero_le_one
  exact cross_bound (h.trans ((le_abs_self _).trans (he.trans (by norm_num))))
    ((H₆_le hq hc hs).trans (fourth_le hq hc hs hv))

def tailFee := (ExchangeDual.prizes 4 : ℝ)

theorem tailFee_pos : 0 < tailFee := by
  unfold tailFee
  exact_mod_cast ExchangeDual.prizes_pos 4

include hq hc in
theorem prize_lower (hs : S.Nonempty) :
    tailFee * (fourthBias S / 2 - rr S) ≤ (observedData S).prize (TwoCopies.scale S) := by
  have hn (a : Fin 5) : 0 ≤ (ExchangeDual.prizes a : ℝ) := by
    exact_mod_cast (ExchangeDual.prizes_pos a).le
  have h₀ := mul_nonneg (hn 0) (square_difference hs)
  have h₁ := mul_nonneg (hn 1) (second_ge hs)
  have h₂ := mul_nonneg (hn 2) (sub_nonneg.mpr (H₆_ge hq hc hs))
  have h₃ := mul_nonneg (hn 3) (sub_nonneg.mpr (H₆_le hq hc hs))
  exact le_add_of_nonneg_left (add_nonneg (add_nonneg (add_nonneg h₀ h₁) h₂) h₃)

include hq hc in
theorem expense_le (hs : S.Nonempty) :
    expense S + tailFee * (fourthBias S / 2 - rr S) ≤
      (observedData S).weighted (cliqueCp S) (TwoCopies.scale S) :=
  (add_le_add_right (prize_lower hq hc hs) _).trans (observed_matrices hq hc hs)

end

end Paley.Higher.ExchangeTree
