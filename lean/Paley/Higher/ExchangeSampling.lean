/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.ExchangeSecondStepSampling
public import Paley.Higher.Row17JointUpper
import Mathlib.Tactic

/-!
Uniform sampling for finite linear combinations of the four pair inputs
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

open PairInput (sampleCost sampleCost_limit)

def observed (S : Finset (Option K)) (i j : Option K) (a : Fin 4) (p : PairExpr) : ℝ :=
  let v := pairImage S i j p
  ![cliqueVec S ⬝ᵥ v, conditionalD c17 S i j ⬝ᵥ v,
    𝔼 k ∈ S, v ⬝ᵥ fullX S (i,j,k), 𝔼 k ∈ S, v ⬝ᵥ twice S (i,j,k)] a

def observedMean (S : Finset (Option K)) (a : Fin 4) (p : PairExpr) :=
  𝔼 i ∈ S, 𝔼 j ∈ S, observed S i j a p

def actual (S : Finset (Option K)) (t : Tests) :=
  𝔼 i ∈ S, 𝔼 j ∈ S, readAt (observed S i j) t

theorem observed_first (S : Finset (Option K)) (i j : Option K) (p : PairExpr) :
    observed S i j 2 p = 𝔼 k ∈ S, pairImage S i j p ⬝ᵥ fullX S (i,j,k) := rfl

theorem observed_last (S : Finset (Option K)) (i j : Option K) (p : PairExpr) :
    observed S i j 3 p = 𝔼 k ∈ S, pairImage S i j p ⬝ᵥ twice S (i,j,k) := rfl

theorem square_restored (S : Finset (Option K)) (p : PairExpr) :
    restoredSquare S p = observedMean S 3 p := by
  simp only [restoredSquare, expect_product, dotProduct_comm (twice _ _), observedMean,
    observed_last]

theorem observed_bound {l : ℕ} [Fact l.Prime] (hp : l % 4 = 1)
    {A : Finset (Option (ZMod l))} (hA : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → projConfR (ZMod l) x y = 1)
    (hn : 4 ≤ A.card) (hm : SmallMeans A) (a : Fin 4) (p : PairExpr) :
    |observedMean A a p - state A (basic a p l)| ≤ sampleCost p A.card + squareCost p A.card := by
  have hq := card_zmod_mod_four l hp
  have hv : FaceBound A := fun _ h => rest_hasse hp h
  have ha : |c17| ≤ 1 := by norm_num [c17, centerC]
  have hs : A.Nonempty := card_pos.mp (by omega)
  have h (b : PairInput) :
      |b.restoredMean c17 A p - state A (b.test c17 p l)| ≤
        sampleCost p A.card + squareCost p A.card := by
    rw [b.test_state hp hA hn c17]
    refine le_add_of_le_of_nonneg (b.sample_bound hq hA ha hv hn p) ?_
    have := p.bound_nonneg
    unfold squareCost
    positivity
  fin_cases a
  · simpa only [unit_restored hs] using! h .unit
  · simpa only [weight_restored] using! h .weight
  · simpa only [step_restored] using! h .step
  · have he := square_sample hq hA hm hn p
    rw [square_restored, ← square_state hp hA hn] at he
    refine le_add_of_nonneg_of_le ?_ he
    have := p.bound_nonneg
    unfold sampleCost
    positivity

def costOfSampling (t : Tests) (r : ℝ) :=
  ∑ a ∈ t.support, |t a| * (sampleCost a.2 r + squareCost a.2 r)

theorem sampling_bound {l : ℕ} [Fact l.Prime] (hp : l % 4 = 1)
    {A : Finset (Option (ZMod l))} (hA : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → projConfR (ZMod l) x y = 1)
    (hn : 4 ≤ A.card) (hm : SmallMeans A) (t : Tests) :
    |actual A t - state A (matrix t l)| ≤ costOfSampling t A.card := by
  have he : actual A t = ∑ a ∈ t.support, t a * observedMean A a.1 a.2 := by
    simp only [actual, readAt, Finsupp.linearCombination_apply, Finsupp.sum, smul_eq_mul,
      expect_sum_comm, ← mul_expect, observedMean]
  rw [he, matrix, map_sum, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun a _ => ?_)
  rw [map_smul, smul_eq_mul, ← mul_sub, abs_mul]
  exact mul_le_mul_of_nonneg_left (observed_bound hp hA hn hm a.1 a.2) (abs_nonneg _)

theorem costOfSampling_limit (t : Tests) : Tendsto (costOfSampling t) atTop (𝓝 0) := by
  simpa using! tendsto_finsetSum t.support fun a _ =>
    ((sampleCost_limit a.2).add (squareCost_limit a.2)).const_mul |t a|

end

end Paley.Higher.ExchangeTree
