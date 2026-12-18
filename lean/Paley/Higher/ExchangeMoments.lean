/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.Row17GramComparison

import Mathlib.Tactic

/-!
The two smaller conditional means and their exact second differences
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

def two (S : Finset (Option K)) (i x : Option K) :=
  𝔼 j ∈ S, TwoCopies.mean S i j x

def one (S : Finset (Option K)) (x : Option K) :=
  𝔼 i ∈ S, two S i x

def M₂ (S : Finset (Option K)) := 𝔼 i ∈ S, 𝔼 x ∈ S, two S i x ^ 2

def M₁ (S : Finset (Option K)) := 𝔼 x ∈ S, one S x ^ 2

theorem mean_flip (S : Finset (Option K)) (i j : Option K) :
    TwoCopies.mean S i j = TwoCopies.mean S j i := by
  funext x
  simp only [mean_expand, mul_comm (C _ i) (C _ j)]

theorem first_two (S : Finset (Option K)) :
    (𝔼 i ∈ S, 𝔼 x ∈ S, two S i x) = TwoCopies.first S :=
  expect_congr rfl fun _ _ => expect_comm _ _ _

theorem first_one (S : Finset (Option K)) :
    (𝔼 x ∈ S, one S x) = TwoCopies.first S :=
  (expect_comm _ _ _).trans (first_two S)

include hq hc in
theorem first_eq (hs : S.Nonempty) : TwoCopies.first S = fourthBias S / TwoCopies.scale S := by
  have hn : 0 < (S.card : ℝ) := Nat.cast_pos.mpr hs.card_pos
  have hp : 0 < TwoCopies.scale S := by unfold TwoCopies.scale; positivity
  rw [bias_exact hq hc hs, mul_div_cancel_left₀ _ hp.ne']

theorem second_ge (hs : S.Nonempty) : 0 ≤ M₂ S - M₁ S := by
  have h (x : Option K) := expect_nonneg (s := S) fun i _ => sq_nonneg (two S i x - one S x)
  simp only [sub_sq, expect_add_distrib, expect_sub_distrib, expect_const hs,
    ← expect_mul, ← mul_expect, one] at h
  rw [M₂, expect_comm, M₁, ← expect_sub_distrib]
  exact expect_nonneg fun x _ => by unfold one; linarith only [h x]

theorem cross_two (S : Finset (Option K)) :
    (𝔼 i ∈ S, 𝔼 j ∈ S, 𝔼 x ∈ S, two S i x * two S j x) = M₁ S := by
  simp only [expect_comm S S (fun j x => two S _ x * two S j x), ← mul_expect]
  rw [expect_comm]
  simp only [← expect_mul, one, M₁, sq]

theorem cross_three (S : Finset (Option K)) :
    (𝔼 i ∈ S, 𝔼 j ∈ S, 𝔼 x ∈ S, TwoCopies.mean S i j x * two S i x) = M₂ S := by
  refine expect_congr rfl fun i _ => ?_
  rw [expect_comm]
  simp only [← expect_mul, two, sq]

theorem square_difference (hs : S.Nonempty) :
    0 ≤ TwoCopies.second S - 2 * M₂ S + M₁ S := by
  let m := TwoCopies.mean S
  let t := two S
  let a := one S
  have h := expect_nonneg (s := S) fun i _ => expect_nonneg (s := S) fun j _ =>
    expect_nonneg (s := S) fun x _ => sq_nonneg (m i j x - t i x - t j x + a x)
  have he (i j x : Option K) :
      (m i j x - t i x - t j x + a x)^2 =
        m i j x ^ 2 + t i x ^ 2 + t j x ^ 2 + a x ^ 2 -
          2 * (m i j x * t i x + m j i x * t j x) + 2 * (t i x * t j x) +
          2 * (m i j x * a x - t i x * a x - t j x * a x) := by
    have e : m j i = m i j := mean_flip S j i
    rw [e]
    ring
  have h₁ : (𝔼 i ∈ S, 𝔼 x ∈ S, t i x * a x) = M₁ S := by
    rw [expect_comm]
    simp only [← expect_mul, M₁, sq, a, one, t]
  have h₂ : (𝔼 i ∈ S, 𝔼 j ∈ S, 𝔼 x ∈ S, m i j x * a x) = M₁ S := by
    simp only [expect_comm S S (fun j x => m _ j x * a x), ← expect_mul]
    exact h₁
  have h₃ : (𝔼 i ∈ S, 𝔼 j ∈ S, 𝔼 x ∈ S, m j i x * t j x) = M₂ S := by
    rw [expect_comm]
    exact cross_three S
  have h₄ : (𝔼 i ∈ S, 𝔼 j ∈ S, 𝔼 x ∈ S, m i j x * t i x) = M₂ S := cross_three S
  have h₅ : (𝔼 i ∈ S, 𝔼 j ∈ S, 𝔼 x ∈ S, t i x * t j x) = M₁ S := cross_two S
  simp only [he, expect_add_distrib, expect_sub_distrib, expect_const hs, ← mul_expect,
    h₁, h₂, h₃, h₄, h₅] at h
  change 0 ≤ TwoCopies.second S + M₂ S + M₂ S + M₁ S - 2 * (M₂ S + M₂ S) +
    2 * M₁ S + 2 * (M₁ S - M₁ S - M₁ S) at h
  linarith only [h]

end

end Paley.Higher.ExchangeTree
