/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.ExchangeCenteredVertex

import Mathlib.Tactic

/-!
The centering offset and its limit at an arbitrary prescribed ratio.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Higher.PairSampling

open Paley.FreeProb Paley.Quartet Paley.Spectral Paley.Tree
open CliqueFrameArithmeticBridge Row12TwoCopyOperatorBridge Row12FromOpenWordBridge
open Row12AndRows911BulkMomentsPush FiveFaceCliqueBridge
open Paley.Arithmetic Row5SineDiagonalization ChartToOpenPathComparison
open Filter Topology Matrix Finset
open scoped BigOperators

noncomputable section

variable (c : ℝ)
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

open Rows7To12ModelComparisonsPush Rows9And11And12OutlierSectorBridge
open ExchangeTree
open ResidualTree Row5FiniteFieldChart
variable {i j k : Option K}
variable (hi : i ∈ S) (hj : j ∈ S) (hk : k ∈ S)
local notation "n" => (S.card : ℝ)

def offsetD (S : Finset (Option K)) :=
  shiftAmount c (TwoCopies.scale S) yq (S.card : ℝ)⁻¹

include hq hc ht in
theorem mean_shift :
    (𝔼 x ∈ S, pairWeight c S T x) =
      TwoCopies.mean S T.1 T.2.1 T.2.2 + offsetD c S := by
  have hn : 0 < n := Nat.cast_pos.mpr (card_pos.mpr ⟨_, (anchors_mem ht).1.1⟩)
  rw [expect_eq_sum_div_card, ← sum_subset (rest_subset (S := S) (T := T))
    (fun x _ hx => by simp [pairWeight,hx]),
    sum_congr rfl (fun x hx => show pairWeight c S T x = anchorV T x - c from
      ite_eq_left ⟨ht,hx⟩), sum_sub_distrib, sum_const, nsmul_eq_mul, card_rest ht,
    Nat.cast_sub (three_le_card ht), Row12IndependentMarkBridge.mean_eq hq hc ht,
    offsetD, shiftAmount, TwoCopies.scale]
  push_cast
  field_simp
  ring

include hq hc hi hj in
theorem conditional_picked (hn : 3 ≤ S.card) (p : PairExpr) :
    pairImage S i j p ⬝ᵥ conditionalD c S i j =
      pairImage S i j p ⬝ᵥ bMean S i j + offsetD c S * (pairImage S i j p ⬝ᵥ cliqueVec S) := by
  simp only [dotProduct, Finset.mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun z _ => ?_
  by_cases he : pairImage S i j p z = 0
  · simp [he]
  rw [conditionalD_entry, bMean, Pi.mul_apply]
  by_cases hz : z ∈ S
  · have hs := picked hq hc hi hj hn p z he
    have hg : i ≠ j ∧ C i z * C j z = 1 := by
      by_contra e
      exact hs (ite_eq_right e)
    have h₀ : i ≠ z := by
      rintro rfl
      simp [projConfR_diag hq] at hg
    have h₁ : j ≠ z := by
      rintro rfl
      simp [projConfR_diag hq] at hg
    have ht : (i,j,z) ∈ orderedTriples S := mem_filter.mpr
      ⟨mem_product.mpr ⟨hi, mem_product.mpr ⟨hj,hz⟩⟩, hg.1,h₀,h₁⟩
    rw [mean_shift c hq hc ht]
    ring
  simp [cliqueVec, hz]

theorem offset_limit {ι : Type*} {l : Filter ι} {L : ι → Type}
    [∀ a, Field (L a)] [∀ a, Fintype (L a)]
    {A : ∀ a, Finset (Option (L a))}
    (hr : Tendsto (fun a => TwoCopies.scale (A a)) l (𝓝 c))
    (hy : Tendsto (fun a => 1 / Real.sqrt (Fintype.card (L a) : ℝ)) l (𝓝 0))
    (hd : Tendsto (fun a => ((A a).card : ℝ)⁻¹) l (𝓝 0)) :
    Tendsto (fun a => offsetD c (A a)) l (𝓝 0) := by
  have h := (((hd.const_mul 3).const_sub 1).mul
    ((hr.sub (hy.const_mul 4)).sub_const c)).add
    ((hd.const_mul 3).mul (hr.sub (hy.const_mul 2)))
  simpa only [mul_zero, sub_zero, zero_mul, sub_self, add_zero] using! h

end

end Paley.Higher.PairSampling
