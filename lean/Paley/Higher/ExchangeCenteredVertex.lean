/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.ExchangeConditionalSquare

import Mathlib.Tactic

/-!
The exact shift between the centered vertex and the conditional mean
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

def bMean (S : Finset (Option K)) (i j : Option K) :=
  TwoCopies.mean S i j * cliqueVec S

def shiftAmount (c r y d : ℝ) :=
  (1 - 3*d) * (r - 4*y - c) + 3*d*(r - 2*y)

def offsetD (S : Finset (Option K)) :=
  shiftAmount c17 (TwoCopies.scale S) yq (S.card : ℝ)⁻¹

include hq hc ht in
theorem mean_shift :
    (𝔼 x ∈ S, pairWeight c17 S T x) =
      TwoCopies.mean S T.1 T.2.1 T.2.2 + offsetD S := by
  have hn : 0 < n := Nat.cast_pos.mpr (card_pos.mpr ⟨_, (anchors_mem ht).1.1⟩)
  rw [expect_eq_sum_div_card, ← sum_subset (rest_subset (S := S) (T := T))
    (fun x _ hx => by simp [pairWeight,hx]),
    sum_congr rfl (fun x hx => show pairWeight c17 S T x = anchorV T x - c17 from
      ite_eq_left ⟨ht,hx⟩), sum_sub_distrib, sum_const, nsmul_eq_mul, card_rest ht,
    Nat.cast_sub (three_le_card ht), Row12IndependentMarkBridge.mean_eq hq hc ht,
    offsetD, shiftAmount, TwoCopies.scale]
  push_cast
  field_simp
  ring

include hq hc hi hj in
theorem conditional_picked (hn : 3 ≤ S.card) (p : PairExpr) :
    pairImage S i j p ⬝ᵥ conditionalD c17 S i j =
      pairImage S i j p ⬝ᵥ bMean S i j + offsetD S * (pairImage S i j p ⬝ᵥ cliqueVec S) := by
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
    rw [mean_shift hq hc ht]
    ring
  simp [cliqueVec, hz]

theorem offset_limit {ι : Type*} {l : Filter ι} {L : ι → Type}
    [∀ a, Field (L a)] [∀ a, Fintype (L a)]
    {A : ∀ a, Finset (Option (L a))}
    (hr : Tendsto (fun a => TwoCopies.scale (A a)) l (𝓝 c17))
    (hy : Tendsto (fun a => 1 / Real.sqrt (Fintype.card (L a) : ℝ)) l (𝓝 0))
    (hd : Tendsto (fun a => ((A a).card : ℝ)⁻¹) l (𝓝 0)) :
    Tendsto (fun a => offsetD (A a)) l (𝓝 0) := by
  have h := (((hd.const_mul 3).const_sub 1).mul
    ((hr.sub (hy.const_mul 4)).sub_const c17)).add
    ((hd.const_mul 3).mul (hr.sub (hy.const_mul 2)))
  simpa only [mul_zero, sub_zero, zero_mul, sub_self, add_zero] using! h

include hi hj in
theorem bMean_norm (hm : SmallMeans S) :
    bMean S i j ⬝ᵥ bMean S i j ≤ 7 ^ 2 := by
  have he : bMean S i j ⬝ᵥ bMean S i j = 𝔼 x ∈ S, TwoCopies.mean S i j x ^ 2 := by
    rw [dotProduct, ← sum_subset (subset_univ S), expect_eq_sum_div_card, Finset.sum_div]
    · refine sum_congr rfl fun x hx => ?_
      rw [← sq, bMean, Pi.mul_apply, mul_pow, cliqueVec, ite_eq_left hx, div_pow,
        Real.sq_sqrt (by positivity), one_pow, mul_one_div]
    · intro x _ hx
      simp [bMean, cliqueVec, hx]
  rw [he]
  exact expect_le (show S.Nonempty from ⟨i,hi⟩) fun x hx => by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hm.2 i hi j hj x hx) 2

end

end Paley.Higher.ExchangeTree
