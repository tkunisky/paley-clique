/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.ExchangeMoments

import Mathlib.Tactic

/-!
Exact restrictions of the columns to the clique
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

def base (b : ℝ) : Fin 5 → ℝ := ![1,b,0,0,b^2]
def delta : Fin 5 → ℝ := ![0,0,0,1,1]

def avgColumn (S : Finset (Option K)) (a : Fin 5) (z : Option K) :=
  𝔼 i ∈ S, columns S i a z

def mid (S : Finset (Option K)) (i j x : Option K) := (two S i x + two S j x) / 2

theorem avg_residual (S : Finset (Option K)) (i z : Option K) :
    (𝔼 j ∈ S, residual S i j z) = (U *ᵥ residualSign S i) z := by
  simp only [residual, mulVec, dotProduct, expect_sum_comm, ← mul_expect, ← expect_mul,
    residualSign, bias]

theorem avg_fourth (S : Finset (Option K)) (z : Option K) :
    avgColumn S 2 z = bias S z ^ 2 * extW S z := by
  change (𝔼 i ∈ S, residualSign S i z) = _
  simp only [residualSign, bias, ← expect_mul, sq]

theorem avg_fourth_U (S : Finset (Option K)) : avgColumn S 3 = U *ᵥ avgColumn S 2 := by
  funext z
  change (𝔼 i ∈ S, (U *ᵥ residualSign S i) z) =
    (U *ᵥ (fun x => 𝔼 i ∈ S, residualSign S i x)) z
  simp only [mulVec, dotProduct, expect_sum_comm, ← mul_expect]

include hq hc hk in
theorem inside_third (i : Option K) :
    Real.sqrt n * (U *ᵥ residualSign S i) k = TwoCopies.scale S * two S i k := by
  rw [← avg_residual, mul_expect, two, mul_expect]
  exact expect_congr rfl fun j _ => inside_residual hq hc ⟨k,hk⟩ i j k

include hq hc hk in
theorem inside_back (i : Option K) :
    Real.sqrt n * ResidualTree.back S i k = cliqueCp S ^ 2 + TwoCopies.scale S * two S i k := by
  have hs : S.Nonempty := ⟨k,hk⟩
  rw [ResidualTree.back, mul_expect]
  simp only [returned, Pi.mul_apply, signPair, hk, ↓reduceIte, one_mul,
    show ∀ j, U *ᵥ twoSign S i j = image S i j from fun j => rfl,
    inside_image hq hc i _ hk, expect_add_distrib, expect_const hs, ← mul_expect]
  rfl

include hq hc hk in
theorem inside_column (i : Option K) (a : Fin 5) :
    Real.sqrt n * columns S i a k =
      base (cliqueCp S) a + TwoCopies.scale S * two S i k * delta a := by
  have hn : 0 < n := Nat.cast_pos.mpr (card_pos.mpr ⟨_,hk⟩)
  fin_cases a <;> norm_num [columns, base, delta, inside_third hq hc hk, inside_back hq hc hk,
    projU_cliqueVec_on_clique hq hc hk, residualSign, extW_eq_zero_on_clique hq hc hk,
    cliqueVec, hk] <;> field_simp

include hq hc hk in
theorem inside_avg (a : Fin 5) :
    Real.sqrt n * avgColumn S a k =
      base (cliqueCp S) a + TwoCopies.scale S * one S k * delta a := by
  have hs : S.Nonempty := ⟨k,hk⟩
  simp only [avgColumn, mul_expect, inside_column hq hc hk, expect_add_distrib,
    expect_const hs, one, expect_mul]

include hq hc hk in
theorem inside_project (i j : Option K) (a : Fin 5) :
    Real.sqrt n * project S i j a k =
      base (cliqueCp S) a + TwoCopies.scale S * mid S i j k * delta a := by
  simp only [project, hold, Pi.mul_apply, keep_on_clique i j hk, one_mul,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, mid]
  linear_combination (inside_column hq hc hk i a + inside_column hq hc hk j a) / 2

theorem inside_remainder (i j : Option K) {x : Option K} (hx : x ∈ S) :
    remainder S i j x = 0 := by
  simp [remainder, hold, exteriorTail, hx]

theorem mid_first (hs : S.Nonempty) :
    TwoCopies.marks S (mid S) = TwoCopies.first S := by
  simp only [TwoCopies.marks, mid, ← expect_div, expect_add_distrib, expect_const hs, first_two]
  ring

theorem mid_second (hs : S.Nonempty) :
    TwoCopies.marks S (fun i j x => mid S i j x ^ 2) = (M₂ S + M₁ S) / 2 := by
  have h (i j x : Option K) :
      mid S i j x ^ 2 = (two S i x ^ 2 + 2 * (two S i x * two S j x) + two S j x ^ 2) / 4 := by
    unfold mid
    ring
  simp only [TwoCopies.marks, h, ← expect_div, expect_add_distrib, expect_const hs,
    ← mul_expect, cross_two, M₂]
  ring

theorem mid_cross (S : Finset (Option K)) :
    TwoCopies.marks S (fun i j x => TwoCopies.mean S i j x * mid S i j x) = M₂ S := by
  have h : (𝔼 i ∈ S, 𝔼 j ∈ S, 𝔼 x ∈ S, TwoCopies.mean S i j x * two S j x) = M₂ S := by
    rw [expect_comm]
    simpa only [mean_flip S] using cross_three S
  simp only [TwoCopies.marks, mid, ← mul_div_assoc, mul_add, ← expect_div,
    expect_add_distrib, cross_three, h]
  ring

end

end Paley.Higher.ExchangeTree
