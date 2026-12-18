/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.ExchangeInteriorColumns

import Mathlib.Tactic

/-!
The three interior Gram matrices with their finite normalizations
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

def along {ι : Type} (A : Finset ι) (u v : ι → ℝ) := ∑ z ∈ A, u z * v z

theorem along_comm {ι : Type} (A : Finset ι) (u v : ι → ℝ) :
    along A u v = along A v u :=
  sum_congr rfl fun _ _ => mul_comm _ _

omit [Field K] in
theorem along_split (S : Finset (Option K)) (u v : Option K → ℝ) :
    u ⬝ᵥ v = along S u v + along Sᶜ u v := (sum_add_sum_compl S _).symm

omit [Field K] [Fintype K] [DecidableEq K] in
theorem along_scaled (hs : S.Nonempty) (u v : Option K → ℝ) :
    along S u v = 𝔼 x ∈ S, Real.sqrt n * u x * (Real.sqrt n * v x) := by
  have hn : 0 < n := Nat.cast_pos.mpr hs.card_pos
  simp only [expect_eq_sum_div_card, mul_mul_mul_comm (Real.sqrt n) _ (Real.sqrt n),
    Real.mul_self_sqrt hn.le, ← Finset.mul_sum, mul_div_cancel_left₀ _ hn.ne', along]

def inGram (b r H m : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of fun a d => base b a * base b d +
    H * (base b a * delta d + delta a * base b d) + r^2 * m * (delta a * delta d)

private theorem expand (b r x : ℝ) (a d : Fin 5) :
    (base b a + r * x * delta a) * (base b d + r * x * delta d) =
      base b a * base b d + r * x * (base b a * delta d + delta a * base b d) +
        r^2 * x^2 * (delta a * delta d) := by ring

omit [Field K] [DecidableEq K] in
private theorem in_formula (hs : S.Nonempty) (g : Fin 5 → Option K → ℝ) (f : Option K → ℝ)
    (h : ∀ x ∈ S, ∀ a, Real.sqrt n * g a x =
      base (cliqueCp S) a + TwoCopies.scale S * f x * delta a) (a d : Fin 5) :
    along S (g a) (g d) = 𝔼 x ∈ S, (base (cliqueCp S) a * base (cliqueCp S) d +
      TwoCopies.scale S * f x * (base (cliqueCp S) a * delta d + delta a * base (cliqueCp S) d) +
      TwoCopies.scale S ^ 2 * f x ^ 2 * (delta a * delta d)) := by
  rw [along_scaled hs]
  refine expect_congr rfl fun x hx => ?_
  rw [h x hx, h x hx, expand]

include hq hc in
theorem along_column (hs : S.Nonempty) (a d : Fin 5) :
    (𝔼 i ∈ S, along S (columns S i a) (columns S i d)) =
      inGram (cliqueCp S) (TwoCopies.scale S) (fourthBias S) (M₂ S) a d := by
  have e (i : Option K) := in_formula hs (columns S i) (two S i)
    (fun _ hx => inside_column hq hc hx i) a d
  simp only [e, expect_add_distrib,
    expect_const hs, ← expect_mul, ← mul_expect, first_two, inGram, of_apply,
    bias_exact hq hc hs, M₂]

include hq hc in
theorem along_avg (hs : S.Nonempty) (a d : Fin 5) :
    along S (avgColumn S a) (avgColumn S d) =
      inGram (cliqueCp S) (TwoCopies.scale S) (fourthBias S) (M₁ S) a d := by
  rw [in_formula hs (avgColumn S) (one S) (fun _ hx => inside_avg hq hc hx)]
  simp only [expect_add_distrib, expect_const hs, ← expect_mul, ← mul_expect, first_one,
    inGram, of_apply, bias_exact hq hc hs, M₁]

include hq hc in
theorem along_project (hs : S.Nonempty) (a d : Fin 5) :
    (𝔼 i ∈ S, 𝔼 j ∈ S, along S (project S i j a) (project S i j d)) =
      inGram (cliqueCp S) (TwoCopies.scale S) (fourthBias S) ((M₂ S + M₁ S) / 2) a d := by
  have h₁ := mid_first hs
  have h₂ := mid_second hs
  unfold TwoCopies.marks at h₁ h₂
  have e (i j : Option K) := in_formula hs (project S i j) (mid S i j)
    (fun _ hx => inside_project hq hc hx i j) a d
  simp only [e, expect_add_distrib,
    expect_const hs, ← expect_mul, ← mul_expect, h₁, h₂, inGram, of_apply, bias_exact hq hc hs]

theorem bMean_dot (hs : S.Nonempty) (i j : Option K) (u : Option K → ℝ) :
    bMean S i j ⬝ᵥ u = 𝔼 x ∈ S, TwoCopies.mean S i j x * (Real.sqrt n * u x) := by
  have hn : 0 < n := Nat.cast_pos.mpr hs.card_pos
  rw [dotProduct, ← sum_subset (subset_univ S) (fun x _ hx => by simp [bMean, cliqueVec, hx])]
  change along S _ _ = _
  rw [along_scaled hs]
  refine expect_congr rfl fun x hx => ?_
  simp only [bMean, Pi.mul_apply, cliqueVec, hx, ↓reduceIte]
  field_simp

theorem bMean_self (hs : S.Nonempty) :
    (𝔼 i ∈ S, 𝔼 j ∈ S, bMean S i j ⬝ᵥ bMean S i j) = TwoCopies.second S := by
  have hn : 0 < n := Nat.cast_pos.mpr hs.card_pos
  refine expect_congr rfl fun i _ => expect_congr rfl fun j _ => ?_
  rw [bMean_dot hs]
  refine expect_congr rfl fun x hx => ?_
  simp only [bMean, Pi.mul_apply, cliqueVec, hx, ↓reduceIte]
  field_simp

include hq hc in
theorem bMean_project (hs : S.Nonempty) (a : Fin 5) :
    (𝔼 i ∈ S, 𝔼 j ∈ S, bMean S i j ⬝ᵥ project S i j a) =
      fourthBias S / TwoCopies.scale S * base (cliqueCp S) a +
        TwoCopies.scale S * M₂ S * delta a := by
  have he (i j : Option K) :
      bMean S i j ⬝ᵥ project S i j a = 𝔼 x ∈ S, (TwoCopies.mean S i j x * base (cliqueCp S) a +
        TwoCopies.scale S * (TwoCopies.mean S i j x * mid S i j x) * delta a) := by
    rw [bMean_dot hs]
    refine expect_congr rfl fun x hx => ?_
    rw [inside_project hq hc hx]
    ring
  have h := mid_cross S
  unfold TwoCopies.marks at h
  rw [← first_eq hq hc hs]
  simp only [he, expect_add_distrib, ← expect_mul, ← mul_expect, h,
    TwoCopies.first, TwoCopies.marks]

theorem bMean_remainder (hs : S.Nonempty) (i j : Option K) :
    bMean S i j ⬝ᵥ remainder S i j = 0 := by
  rw [bMean_dot hs]
  exact expect_eq_zero fun x hx => by rw [inside_remainder i j hx, mul_zero, mul_zero]

end

end Paley.Higher.ExchangeTree
