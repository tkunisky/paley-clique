/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.ExchangeSignedKernel

import Mathlib.Tactic

/-!
The exact permutation cancellation on the full projective line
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

variable (hij : i ≠ j)
local notation "bS" => cliqueVec S
local notation "ws" => (U *ᵥ cliqueVec S)

def weightedEntry (v : Option K → Option K → Option K → ℝ) (i j x : Option K) :=
  (pairProj i j *ᵥ v i j) x

structure Exchangeable (S : Finset (Option K)) (v : Option K → Option K → Option K → ℝ) :
    Prop where
  vanish : ∀ i ∈ S, ∀ j ∈ S, ∀ x ∉ S, v i j x = 0
  bound : ∀ i ∈ S, ∀ j ∈ S, v i j ⬝ᵥ v i j ≤ 9
  swaps : ∀ i ∈ S, ∀ j ∈ S, ∀ x ∈ S,
    weightedEntry v i x j = weightedEntry v i j x ∧ weightedEntry v x j i = weightedEntry v i j x

def permTerm (S : Finset (Option K)) (v : Option K → Option K → Option K → ℝ)
    (i j x : Option K) :=
  ∑ z, (U *ᵥ cliqueVec S) z * (C i z * C j z * traceMat i j z x * weightedEntry v i j x)

omit [Field K] [Fintype K] [DecidableEq K] in
theorem swap_mean (S : Finset (Option K)) (f : Option K → Option K → Option K → ℝ) :
    (𝔼 i ∈ S, 𝔼 j ∈ S, ∑ x ∈ S, ((f i x j + f x j i) / 2 - f i j x)) = 0 := by
  have h₁ : (𝔼 i ∈ S, 𝔼 j ∈ S, 𝔼 x ∈ S, f i x j) =
      𝔼 i ∈ S, 𝔼 j ∈ S, 𝔼 x ∈ S, f i j x := by
    exact expect_congr rfl fun i _ => expect_comm S S (fun j x => f i x j)
  have h₂ : (𝔼 i ∈ S, 𝔼 j ∈ S, 𝔼 x ∈ S, f x j i) =
      𝔼 i ∈ S, 𝔼 j ∈ S, 𝔼 x ∈ S, f i j x := by
    rw [expect_comm S S (fun i j => 𝔼 x ∈ S, f x j i),
      expect_comm S S (fun i j => 𝔼 x ∈ S, f i j x)]
    exact expect_congr rfl fun j _ => expect_comm S S (fun i x => f x j i)
  have e (g : Option K → ℝ) : ∑ i ∈ S, g i = (S.card : ℝ) * 𝔼 i ∈ S, g i :=
    (card_mul_expect S g).symm
  simp only [e, expect_sub_distrib, expect_add_distrib, ← expect_div, ← mul_expect, h₁, h₂]
  ring

variable {v : Option K → Option K → Option K → ℝ}

include hq hi hj in
theorem perm_formula (hv : Exchangeable S v) :
    let f := permTerm S v
    rowDiff S i j (v i j) = ∑ x ∈ S, ((f i x j + f x j i) / 2 - f i j x) := by
  intro f
  have he (A : Matrix (Option K) (Option K) ℝ) (z : Option K) :
      (A *ᵥ pairProj i j *ᵥ v i j) z = ∑ x ∈ S, A z x * weightedEntry v i j x := by
    change (∑ x, A z x * weightedEntry v i j x) = _
    exact (sum_subset (subset_univ S) fun x _ hx =>
      by simp [weightedEntry, pairProj, mulVec_diagonal, hv.vanish i hi j hj x hx]).symm
  have ha (x z : Option K) : traceMat i x z j = traceMat i j z x := by
    rw [trace_entry hq, trace_entry hq, quartetV, quartetV]
    congr 2
    exact sum_congr rfl fun _ _ => by ring
  have hb (x z : Option K) : traceMat x j z i = traceMat i j z x := by
    rw [trace_entry hq, trace_entry hq, quartetV, quartetV]
    congr 2
    exact sum_congr rfl fun _ _ => by ring
  rw [rowDiff, dotProduct, dotProduct, ← sum_sub_distrib]
  simp only [raw, mulVec_diagonal, he, Finset.mul_sum, ← sum_sub_distrib]
  rw [sum_comm]
  refine sum_congr rfl fun x hx => ?_
  simp only [f, permTerm, ← sum_add_distrib, Finset.sum_div, ← sum_sub_distrib]
  refine sum_congr rfl fun z _ => ?_
  obtain ⟨h₁,h₂⟩ := hv.swaps i hi j hj x hx
  rw [symMat, of_apply, h₁, h₂, ha, hb, projConfR_symm hq z x]
  ring

include hq hc in
theorem exchangeable_bound (hn : 4 ≤ S.card) (hv : Exchangeable S v) :
    |𝔼 i ∈ S, 𝔼 j ∈ S, testDiff S i j (v i j)| ≤ 23 * Real.sqrt (deleteSize S.card) := by
  have e : (𝔼 i ∈ S, 𝔼 j ∈ S, rowDiff S i j (v i j)) = 0 := by
    refine Eq.trans ?_ (swap_mean S (permTerm S v))
    exact expect_congr rfl fun i hi => expect_congr rfl fun j hj => perm_formula hq hi hj hv
  rw [← sub_zero (𝔼 i ∈ S, _), ← e, ← expect_sub_distrib]
  refine abs_expect_le (fun i hi => ?_) (by positivity)
  rw [← expect_sub_distrib]
  exact abs_expect_le (fun j hj => exchange_bound hq hc hi hj hn
    (hv.bound i hi j hj) (hv.vanish i hi j hj)) (by positivity)

end

end Paley.Higher.ExchangeTree
