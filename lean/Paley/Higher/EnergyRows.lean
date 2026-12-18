/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.EnergyInteriorMargin

import Mathlib.Tactic

/-!
Transporting the energy through the chart coordinates
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Higher.EnergyPlan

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

local notation "n" => (S.card : ℝ)
local notation "yq" => ((1 : ℝ) / Real.sqrt (Fintype.card K : ℝ))

open SignedLines

variable (P : EnergyPlan)

theorem energy_homogeneous (t r : ℝ) (v : Fin 4 → ℝ) :
    P.energyAt t (r • v) = r ^ 2 * P.energyAt t v := by
  rw [VertexTest.energyAt, VertexTest.energyAt, mulVec_smul, smul_dotProduct, dotProduct_smul]
  simp only [smul_eq_mul]
  ring

def innerEnergy (S : Finset (Option K)) (T : Option K × Option K × Option K) :=
  chartLevel S ^ 2 * ∑ x ∈ chartSupp S T,
    P.energyAt (vertexV K x) (chartInteriorRow P.shift S T x)

def shiftedWeight (S : Finset (Option K)) (T : Option K × Option K × Option K)
    (u : Option K) : ℝ :=
  if u ∈ rest S T then chartLevel S * P.shift (anchorV T u) else 0

def outerEnergy (S : Finset (Option K)) (T : Option K × Option K × Option K) :=
  ∑ z ∈ Sᶜ.filter (SignsAgree T),
    P.energyAt (C z T.1 * anchorV T z)
      ![0, 0, cliqueSum S (weightA' S T) z, cliqueSum S (P.shiftedWeight S T) z]

include hq hc ht in
theorem row_split (hn : 4 ≤ S.card) :
    P.energyRow S T = P.innerEnergy S T + P.outerEnergy S T := by
  rw [VertexTest.energyRow, innerEnergy, chartSupp, ← sum_filter_add_sum_filter_not univ
    (fun x => cliqueChartVec S T x ≠ 0), Finset.mul_sum]
  congr 1
  · refine sum_congr rfl fun x hx => ?_
    rw [VertexTest.packed, stackVec_eq_interior hq hc P.shift (mem_filter.mp hx).2,
      P.energy_homogeneous]
  · simp only [not_not]
    refine Eq.trans (b := ∑ x ∈ univ.filter (fun x => cliqueChartVec S T x = 0),
      P.energyAt (vertexV K x) (chartExteriorRow P.shift S T x)) ?_ ?_
    · refine sum_congr rfl fun x hx => ?_
      rw [VertexTest.packed, stackVec_eq_exterior P.shift (mem_filter.mp hx).2]
    rw [chart_external hq hc ht hn P.shift P.energyAt P.energy_homogeneous, outerEnergy]
    refine sum_congr rfl fun z _ => ?_
    have h1 : cliqueSum S (weightA' S T) z =
        chartLevel S * ((∑ b ∈ rest S T, C z b) / Real.sqrt (Fintype.card K : ℝ)) := by
      unfold cliqueSum weightA'
      rw [sum_ite_rest, ← Finset.sum_mul]
      ring
    have h2 : cliqueSum S (P.shiftedWeight S T) z = chartLevel S *
        ((∑ b ∈ rest S T, C z b * P.shift (anchorV T b)) / Real.sqrt (Fintype.card K : ℝ)) := by
      unfold cliqueSum shiftedWeight
      rw [sum_ite_rest, Finset.sum_div, Finset.sum_div, Finset.mul_sum]
      exact sum_congr rfl fun b _ => by ring
    rw [h1, h2]

end

end Paley.Higher.EnergyPlan
