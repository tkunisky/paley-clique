/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.ExchangeSampling

import Mathlib.Tactic

/-!
The projection that keeps the whole clique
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

def keep (S : Finset (Option K)) (i j z : Option K) := (1 + signPair S i j z) / 2

def hold (S : Finset (Option K)) (i j : Option K) (v : Option K → ℝ) :=
  keep S i j * v

def avgSign (S : Finset (Option K)) (i z : Option K) :=
  if z ∈ S then 1 else C i z * bias S z

theorem sign_mean (hs : S.Nonempty) (i z : Option K) :
    (𝔼 k ∈ S, signPair S i k z) = avgSign S i z := by
  by_cases hz : z ∈ S
  · simp [signPair, hz, avgSign, expect_const hs]
  simp [signPair, hz, avgSign, bias, ← mul_expect]

include hq hi hj in
theorem keep_cases (z : Option K) : keep S i j z = 0 ∨ keep S i j z = 1 := by
  have h : signPair S i j z ^ 2 = 1 := by
    rw [signPair]
    split
    · simp
    · rename_i hz
      rw [mul_pow, projConfR_sq_eq_one_of_ne hq (ne_of_mem_of_not_mem hi hz),
        projConfR_sq_eq_one_of_ne hq (ne_of_mem_of_not_mem hj hz), one_mul]
  rcases sq_eq_one_iff.mp h with e|e <;> norm_num [keep, e]

include hq hi hj in
theorem keep_mul (z : Option K) : keep S i j z * keep S i j z = keep S i j z := by
  rcases keep_cases hq hi hj z with e|e <;> simp [e]

theorem keep_on_clique (i j : Option K) {z : Option K} (hz : z ∈ S) :
    keep S i j z = 1 := by norm_num [keep, signPair, hz]

include hq hi hj in
theorem keep_off {z : Option K} (hz : z ∉ S) (he : i ≠ j) :
    keep S i j z = qPair i j z := by
  by_cases e : C i z * C j z = 1
  · norm_num [keep, signPair, hz, e, qPair, he]
  rw [qPair, ite_eq_right (fun h => e h.2)]
  rcases keep_cases hq hi hj z with g|g
  · exact g
  rw [keep, signPair, ite_eq_right hz] at g
  exfalso
  apply e
  linarith

theorem keep_picked (S : Finset (Option K)) {z : Option K} (he : qPair i j z ≠ 0) :
    keep S i j z = 1 := by
  unfold qPair at he
  split at he
  · rename_i h
    by_cases hz : z ∈ S
    · exact keep_on_clique _ _ hz
    norm_num [keep, signPair, hz, h.2]
  · exact (he rfl).elim

include hq hc hi hj in
theorem picked (hn : 3 ≤ S.card) (p : PairExpr) (z : Option K)
    (he : pairImage S i j p z ≠ 0) : qPair i j z ≠ 0 := by
  have h : pairProj i j *ᵥ pairImage S i j p = pairImage S i j p := by
    rw [pairImage, mulVec_mulVec, (p.on_pair hq hc hi hj hn).2.1]
  intro hz
  apply he
  rw [← h, pairProj, mulVec_diagonal, hz, zero_mul]

include hq hc hi hj in
theorem read_hold (hn : 3 ≤ S.card) (p : PairExpr) (v : Option K → ℝ) :
    pairImage S i j p ⬝ᵥ hold S i j v = pairImage S i j p ⬝ᵥ v := by
  refine sum_congr rfl fun z _ => ?_
  by_cases hz : pairImage S i j p z = 0
  · rw [hz, zero_mul, zero_mul]
  rw [hold, Pi.mul_apply, keep_picked S (picked hq hc hi hj hn p z hz), one_mul]

include hq hi hj in
theorem keep_sign (k z : Option K) :
    keep S i j z * signPair S i k z = keep S i j z * signPair S j k z := by
  have e := signed_mul hq hi j k z
  have f := signed_mul hq hj i k z
  rw [signPair_swap S j i] at f
  unfold keep
  linear_combination e / 2 - f / 2

include hq hc hi in
theorem hold_eta (j : Option K) :
    hold S i j (residualSign S i) =
      (1 / 2 : ℝ) • (residualSign S i + residualSign S j) := by
  funext z
  by_cases hz : z ∈ S
  · have he : extW S z = 0 := extW_eq_zero_on_clique hq hc hz
    simp [hold, residualSign, he]
  have h := projConfR_sq_eq_one_of_ne hq (ne_of_mem_of_not_mem hi hz)
  simp only [hold, keep, signPair, ite_eq_right hz, Pi.mul_apply, residualSign,
    Pi.smul_apply, smul_eq_mul, Pi.add_apply]
  linear_combination (C j z * bias S z * extW S z / 2) * h

end

end Paley.Higher.ExchangeTree
