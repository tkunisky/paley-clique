/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.QuarticGram
public import Paley.Higher.Row15Plan
import Mathlib.Tactic

/-!
The correction required of the signed residual
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Higher.ResidualTree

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

open PairCert.Row15 Rows7To12ModelComparisonsPush

open Rows9And11And12OutlierSectorBridge

def independentContrast (S : Finset (Option K)) :=
  θ15 * independentCubic S + j15 * fourMean S (fun a _ => a) + l15 * fourMean S third -
    (cliqueCp S * j15 + q15) * altMean S

def idealResponse (S : Finset (Option K)) (w : ℝ) := 2 * w - cliqueCp S * fourthBias S - Z S

include hq hc in
theorem gram_eq (hs : S.Nonempty) (w : ℝ) :
    dual5 N (gram S) = independentContrast S + 2 * γ15 * idealResponse S w -
      lower (cliqueCp S) (fourthBias S) w := by
  have hη : (𝔼 i ∈ S, residualSign S i ⬝ᵥ residualSign S i) = fourthBias S := by
    conv_rhs => rw [← expect_const hs (fourthBias S)]
    exact expect_congr rfl fun i hi => residual_norm hq hc hi
  have hU (v u : Option K → ℝ) :
      (U *ᵥ v) ⬝ᵥ u = v ⬝ᵥ U *ᵥ u := by
    rw [dotProduct_comm, conf_swap hq]
  have hz : (𝔼 i ∈ S, (U *ᵥ residualSign S i) ⬝ᵥ residualSign S i) = Z S :=
    expect_congr rfl fun _ _ => dotProduct_comm _ _
  have h30 : (𝔼 i ∈ S, (U *ᵥ residualSign S i) ⬝ᵥ cliqueVec S) = fourthBias S := by
    simp only [hU, residual_adj hq hc]
  have h10 : (U *ᵥ cliqueVec S) ⬝ᵥ cliqueVec S = cliqueCp S :=
    (hU _ _).trans (base_adj hq hc hs)
  have he (i : Option K) : columns S i 0 = cliqueVec S := rfl
  have ha (i : Option K) : columns S i 1 = U *ᵥ cliqueVec S := rfl
  have hr (i : Option K) : columns S i 2 = residualSign S i := rfl
  have hv (i : Option K) : columns S i 3 = U *ᵥ residualSign S i := rfl
  have ht (i : Option K) : columns S i 4 = back S i := rfl
  simp only [dual5, gram, avgGram, of_apply, he, ha, hr, hv, ht,
    dotProduct_projU_mulVec hq, dotProduct_cliqueVec_self hs, hη, h10, hz, h30,
    residual_orthogonal hq hc, residual_adj hq hc, expect_const hs, back_self hq,
    back_base hq hc hs, back_adj hq hc hs, back_residual hq hc hs, back_residual_adj hq hc hs,
    independentContrast, idealResponse, lower, a₀, b₁, cubic_eq hq hc hs, j15_eq, l15_eq, q15_eq]
  linear_combination -2 * Z S * theta_eq

include hq hc in
theorem dual_lower (hs : S.Nonempty) (w : ℝ) :
    lower (cliqueCp S) (fourthBias S) w ≤
      independentContrast S + 2 * γ15 * idealResponse S w :=
  sub_nonneg.mp ((gram_eq hq hc hs w) ▸ gram_nonneg S)

end

end Paley.Higher.ResidualTree
