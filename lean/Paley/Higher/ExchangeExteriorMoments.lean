/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.ExchangeMomentBounds
public import Paley.Higher.CliqueFiniteFieldChartConstruction
import Mathlib.Tactic

/-!
Converting the exact column moments to the exterior trace coordinates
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

open Exterior FinalCliqueFiniteFieldChartConstruction FinalSlotIdentification
open FinalBoxBoundsAndExteriorReduction FinalExteriorDischarge FinalResidualBridge
open FinalChartCoreAndRoundingBridge

local notation "pK" => (Fintype.card K : ℝ)
local notation "Eₛ" => Sᶜ
local notation "fS" => cliqueBias K S
local notation "hS" => cliqueCorrH K S

include hq in
theorem bias_eq (S : Finset (Option K)) (z : Option K) :
    bias S z = cliqueBias K S z := by
  rw [bias_signSum hq, div_eq_inv_mul]
  rfl

include hq hc in
theorem moment_two (hs : S.Nonempty) : moment S 2 = fourthBias S := by
  rw [← extBiasMoment_eq_moment_two hs, TwoCopies.bias_eq hs, bias_exact hq hc hs]

theorem extW_bias (hs : S.Nonempty) {z : Option K} (hz : z ∈ Eₛ) :
    extW S z = Real.sqrt n / Real.sqrt pK * fS z := by
  have hn : 0 < n := Nat.cast_pos.mpr hs.card_pos
  rw [TwoCopies.residual hz, cliqueBias, cliqueSignSum]
  field_simp
  rw [Real.sq_sqrt hn.le]

include hq hc in
theorem moment_three (hs : S.Nonempty) : moment S 3 = H₆ S := by
  have hn : 0 < n := Nat.cast_pos.mpr hs.card_pos
  have hp : 0 < pK := by positivity
  rw [Exterior.moment, H₆, Vfull, of_apply, dotProduct, ← sum_subset (subset_univ Eₛ)
    (fun z _ hz => by rw [avg_fourth, extW_eq_zero_on_clique hq hc
      (not_not.mp (mt mem_compl.mpr hz)), mul_zero, mul_zero]), Finset.mul_sum]
  refine sum_congr rfl fun z hz => ?_
  rw [avg_fourth, bias_eq hq, extW_bias hs hz, biasSq, ← sq]
  simp only [mul_pow, div_pow, Real.sq_sqrt hp.le, Real.sq_sqrt hn.le]
  ring

include hq in
theorem two_eq (hs : S.Nonempty) (i x : Option K) : two S i x = sqRow S i x := by
  have hn : 0 < n := Nat.cast_pos.mpr hs.card_pos
  simp only [two, mean_expand, ← expect_div, expect_sum_comm, ← expect_mul, ← mul_expect]
  rw [sqRow, Finset.mul_sum, Finset.sum_div, Finset.sum_div]
  refine sum_congr rfl fun z hz => ?_
  rw [expect_eq_sum_div_card, projConfR_symm hq i z, projConfR_symm hq x z, cliqueBias,
    cliqueSignSum]
  field_simp

include hq in
theorem moment_BB (hs : S.Nonempty) : BB S = M₂ S := by
  rw [BB_eq_sqRow hq, M₂]
  simp only [expect_eq_sum_div_card, two_eq hq hs, ← Finset.sum_div]
  ring

include hq hc in
theorem trace_Z (hs : S.Nonempty) : traceBG S = Z S := by
  have hn : 0 < n := Nat.cast_pos.mpr hs.card_pos
  have hp : 0 < pK := by positivity
  let η := residualSign S
  have he (i : Option K) : η i ⬝ᵥ U *ᵥ η i =
      ∑ z ∈ Eₛ, ∑ u ∈ Eₛ, (U z u * (bias S z * extW S z) * (bias S u * extW S u)) *
        (C i z * C i u) := by
    have hv (z : Option K) (hz : z ∉ Eₛ) : η i z = 0 := by
      rw [show η i z = C i z * bias S z * extW S z from rfl,
        extW_eq_zero_on_clique hq hc (by simpa using hz), mul_zero]
    rw [dotProduct, ← sum_subset (subset_univ Eₛ) (fun z _ hz => by rw [hv z hz, zero_mul])]
    refine sum_congr rfl fun z _ => ?_
    rw [mulVec, dotProduct, ← sum_subset (subset_univ Eₛ) (fun u _ hu => by rw [hv u hu, mul_zero]),
      Finset.mul_sum]
    refine sum_congr rfl fun u _ => ?_
    simp only [η, residualSign]
    ring
  change _ = 𝔼 i ∈ S, η i ⬝ᵥ U *ᵥ η i
  simp only [he, expect_sum_comm, ← mul_expect, traceBG, sum_product, Finset.sum_div]
  refine sum_congr rfl fun z hz => sum_congr rfl fun u hu => ?_
  have hh : (𝔼 i ∈ S, C i z * C i u) = hS z u := by
    simp only [projConfR_symm hq _ z, projConfR_symm hq _ u, expect_eq_sum_div_card,
      cliqueCorrH, div_eq_inv_mul]
  rw [hh, bias_eq hq, bias_eq hq, extW_bias hs hz, extW_bias hs hu, pairB, pairG]
  simp only [projU, Matrix.smul_apply, smul_eq_mul]
  field_simp
  rw [Real.sq_sqrt hn.le, Real.sq_sqrt hp.le]
  ring

end

end Paley.Higher.ExchangeTree
