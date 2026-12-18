/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.ExchangeQuartetKernel

import Mathlib.Tactic

/-!
The signed side including the two marked rows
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

def crossTerm (S : Finset (Option K)) (i j : Option K) (v : Option K → ℝ) :=
  v ⬝ᵥ pairImage S i j (.cross .signed .adj)

def testDiff (S : Finset (Option K)) (i j : Option K) (v : Option K → ℝ) :=
  crossTerm S i j v - v ⬝ᵥ pairImage S i j (PairCert.harmonic 3)

def rowDiff (S : Finset (Option K)) (i j : Option K) (v : Option K → ℝ) :=
  (U *ᵥ cliqueVec S) ⬝ᵥ symMat i j *ᵥ pairProj i j *ᵥ v -
    (U *ᵥ cliqueVec S) ⬝ᵥ raw i j *ᵥ traceMat i j *ᵥ pairProj i j *ᵥ v

include hq hc hi hj in
theorem signed_dot (hn : 3 ≤ S.card) (v : Option K → ℝ) :
    crossTerm S i j v = ws ⬝ᵥ pairSigned i j *ᵥ v -
      (U *ᵥ lost S i j) ⬝ᵥ (pairSigned i j *ᵥ v) := by
  have h : pairProj i j * pairSigned i j = pairSigned i j :=
    (PairExpr.signed.on_pair hq hc hi hj hn).2.1
  rw [crossTerm, pairImage, PairExpr.cross_dot hq]
  change (pairSigned i j *ᵥ v) ⬝ᵥ (pairAdj i j *ᵥ cliqueVec S) = _
  have e : (pairProj i j)ᵀ = pairProj i j := diagonal_transpose _
  rw [pairAdj, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, e,
    mulVec_mulVec, h, dotProduct_comm, ← sub_dotProduct, lost, mulVec_sub, sub_sub_cancel]

include hq hc hi hj hij in
theorem signed_bound (hn : 4 ≤ S.card) {v : Option K → ℝ}
    (hv : v ⬝ᵥ v ≤ 9) (hs : ∀ z ∉ S, v z = 0) :
    |crossTerm S i j v - ws ⬝ᵥ symMat i j *ᵥ pairProj i j *ᵥ v| ≤
      8 * Real.sqrt (deleteSize S.card) := by
  have hn' : 3 ≤ S.card := by omega
  have h := lost_bound hc hi hj hij hn
  have ht : (traceMat i j *ᵥ pairProj i j *ᵥ v) ⬝ᵥ (traceMat i j *ᵥ pairProj i j *ᵥ v) ≤ 9 := by
    refine (trace_bound hq i j _).trans (((pairProj_contracts i j).2 _).trans ?_)
    simpa using hv
  have h₁ := cap_dot ht h
  rw [dotProduct_comm] at h₁
  have h₂ := signed_estimate (a := cliqueCp S) h₁
  have h₃ := h₂.trans (mul_le_of_le_one_left (by positivity) (cp_abs hq hc ⟨i,hi⟩))
  have hm : matOpNormLe (pairSigned i j) 2 := (PairExpr.signed.on_pair hq hc hi hj hn').1
  have h₄ : |(U *ᵥ lost S i j) ⬝ᵥ (pairSigned i j *ᵥ v)| ≤
      2 * Real.sqrt (deleteSize S.card) * 3 := by
    refine (hm.abs_dotProduct_mulVec_le _ _).trans ?_
    rw [dotProduct_projU_mulVec hq]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h) (by norm_num))
      (PairInput.sqrt_nine hv) (Real.sqrt_nonneg _) (by positivity)
  rw [signed_dot hq hc hi hj hn', sym_dot hq hc hi hj hij hs]
  rw [abs_le] at h₃ h₄ ⊢
  have h₅ := Real.sqrt_nonneg (deleteSize S.card)
  constructor <;> linarith only [h₃, h₄, h₅]

include hq hc hi hj in
theorem exchange_bound (hn : 4 ≤ S.card) {v : Option K → ℝ}
    (hv : v ⬝ᵥ v ≤ 9) (hs : ∀ z ∉ S, v z = 0) :
    |testDiff S i j v - rowDiff S i j v| ≤ 23 * Real.sqrt (deleteSize S.card) := by
  by_cases h : i = j
  · subst j
    have he : pairProj i i = 0 := PairExpr.one.proj_self i
    simp only [testDiff, crossTerm, pairImage, PairExpr.proj_self, zero_mulVec,
      dotProduct_zero, sub_self, rowDiff, he, mulVec_zero, abs_zero]
    positivity
  have h₁ := signed_bound hq hc hi hj h hn hv hs
  have h₂ := harmonic_bound hq hc hi hj h hn hv
  rw [rough_dot hq] at h₂
  rw [testDiff, rowDiff]
  rw [abs_le] at h₁ h₂ ⊢
  constructor <;> linarith only [h₁,h₂]

end

end Paley.Higher.ExchangeTree
