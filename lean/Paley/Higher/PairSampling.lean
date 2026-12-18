/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.ExchangeSampling

import Mathlib.Tactic

/-!
Sampling the four inputs at an arbitrary center in the unit interval.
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
open PairInput (sampleCost)

def basic : Fin 4 → PairExpr → Family :=
  ![PairInput.unit.test c, PairInput.weight.test c, PairInput.step.test c,
    ExchangeTree.basic 3]

def matrix (t : Tests) : Family := fun q =>
  ∑ r ∈ t.support, t r • basic c r.1 r.2 q

def observed (S : Finset (Option K)) (i j : Option K) (a : Fin 4) (p : PairExpr) : ℝ :=
  let v := pairImage S i j p
  ![cliqueVec S ⬝ᵥ v, conditionalD c S i j ⬝ᵥ v,
    𝔼 k ∈ S, v ⬝ᵥ fullX S (i,j,k), 𝔼 k ∈ S, v ⬝ᵥ twice S (i,j,k)] a

def observedMean (S : Finset (Option K)) (a : Fin 4) (p : PairExpr) :=
  𝔼 i ∈ S, 𝔼 j ∈ S, observed c S i j a p

def actual (S : Finset (Option K)) (t : Tests) :=
  𝔼 i ∈ S, 𝔼 j ∈ S, readAt (observed c S i j) t

theorem observed_first (S : Finset (Option K)) (i j : Option K) (p : PairExpr) :
    observed c S i j 2 p = 𝔼 k ∈ S, pairImage S i j p ⬝ᵥ fullX S (i,j,k) := rfl

theorem observed_last (S : Finset (Option K)) (i j : Option K) (p : PairExpr) :
    observed c S i j 3 p = 𝔼 k ∈ S, pairImage S i j p ⬝ᵥ twice S (i,j,k) := rfl

theorem square_restored (S : Finset (Option K)) (p : PairExpr) :
    restoredSquare S p = observedMean c S 3 p := by
  simp only [restoredSquare, expect_product, dotProduct_comm (twice _ _), observedMean,
    observed_last]

private theorem pick {α : Type*} (a b d e : α) :
    ![a,b,d,e] (⟨3, by decide⟩ : Fin 4) = e := rfl

variable (ha : |c| ≤ 1)

include ha in
theorem observed_bound {l : ℕ} [Fact l.Prime] (hp : l % 4 = 1)
    {A : Finset (Option (ZMod l))} (hA : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → projConfR (ZMod l) x y = 1)
    (hn : 4 ≤ A.card) (hm : SmallMeans A) (a : Fin 4) (p : PairExpr) :
    |observedMean c A a p - state A (basic c a p l)| ≤
      sampleCost p A.card + squareCost p A.card := by
  have hq := card_zmod_mod_four l hp
  have hv : FaceBound A := fun _ h => rest_hasse hp h
  have hs : A.Nonempty := card_pos.mp (by omega)
  have h (b : PairInput) :
      |b.restoredMean c A p - state A (b.test c p l)| ≤
        sampleCost p A.card + squareCost p A.card := by
    rw [b.test_state hp hA hn c]
    refine le_add_of_le_of_nonneg (b.sample_bound hq hA ha hv hn p) ?_
    have := p.bound_nonneg
    unfold squareCost
    positivity
  fin_cases a
  · simpa only [unit_restored hs] using! h .unit
  · simpa only [weight_restored] using! h .weight
  · simpa only [step_restored] using! h .step
  · have he := square_sample hq hA hm hn p
    rw [square_restored c, ← square_state hp hA hn] at he
    simp only [basic, pick]
    refine le_add_of_nonneg_of_le ?_ he
    have := p.bound_nonneg
    unfold sampleCost
    positivity

include ha in
theorem sampling_bound {l : ℕ} [Fact l.Prime] (hp : l % 4 = 1)
    {A : Finset (Option (ZMod l))} (hA : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → projConfR (ZMod l) x y = 1)
    (hn : 4 ≤ A.card) (hm : SmallMeans A) (t : Tests) :
    |actual c A t - state A (matrix c t l)| ≤ costOfSampling t A.card := by
  have he : actual c A t = ∑ a ∈ t.support, t a * observedMean c A a.1 a.2 := by
    simp only [actual, readAt, Finsupp.linearCombination_apply, Finsupp.sum, smul_eq_mul,
      expect_sum_comm, ← mul_expect, observedMean]
  rw [he, matrix, map_sum, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a _ => ?_)
  rw [map_smul, smul_eq_mul, ← mul_sub, abs_mul]
  exact mul_le_mul_of_nonneg_left (observed_bound c ha hp hA hn hm a.1 a.2) (abs_nonneg _)

end

end Paley.Higher.PairSampling
