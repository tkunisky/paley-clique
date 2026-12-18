/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.Row13InteriorMargin

import Mathlib.Tactic

/-!
Transport of the two-input energies to clique coordinates.

Generalize the chart identities of Row12IndependentMarkBridge to arbitrary quadratic energies.
The change of sign in the exterior column disappears by homogeneity.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Higher.SignedLines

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

theorem chart_internal (hq : Fintype.card K % 4 = 1)
    (hS : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → C x y = 1) (hT : T ∈ Spectral.orderedTriples S)
    (hn : 4 ≤ S.card) (d : ℝ → ℝ) (f : ℝ → (Fin 4 → ℝ) → ℝ) :
    (∑ x ∈ chartSupp S T, f (vertexV K x) (chartInteriorRow d S T x)) = ∑ a ∈ rest S T,
      f (anchorV T a) ![1, d (anchorV T a),
        ((S.card - 4 : ℕ) : ℝ) / Real.sqrt (Fintype.card K : ℝ),
        (∑ b ∈ rest S T, d (anchorV T b) - d (anchorV T a)) /
          Real.sqrt (Fintype.card K : ℝ)] := by
  have hV : ∀ x, chartInv hT x ∈ rest S T →
      Quartet.vertexV K x = anchorV T (chartInv hT x) := fun x hx => by
    obtain ⟨haS, ha0, -, -⟩ := mem_rest.mp hx
    rw [vertexV_chart hq hS hT, hS _ (anchors_mem hT).1.1 _ haS (Ne.symm ha0), one_mul]
  have hsum : ∑ y ∈ chartSupp S T, d (Quartet.vertexV K y) =
      ∑ b ∈ rest S T, d (anchorV T b) :=
    sum_chartSupp_eq hq hS hT hn _ _ fun y hy => by rw [hV y hy]
  refine sum_chartSupp_eq hq hS hT hn _ _ fun x hx => ?_
  have hxs : x ∈ chartSupp S T := by
    rw [chartSupp_eq hT hn]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩
  have hx0 : Spectral.cliqueChartVec S T x ≠ 0 := (Finset.mem_filter.mp hxs).2
  have h2 := chartInteriorRow_two hq hS d hx0
  rw [hV x hx]
  congr 1
  ext i
  fin_cases i
  · simp [chartInteriorRow]
  · simp [chartInteriorRow, hV x hx]
  · simpa using h2
  · simp only [chartInteriorRow, Fin.reduceFinMk, Matrix.cons_val]
    rw [Finset.sum_erase_eq_sub hxs, hsum, hV x hx]

theorem chart_external (hq : Fintype.card K % 4 = 1)
    (hS : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → C x y = 1) (hT : T ∈ Spectral.orderedTriples S)
    (hn : 4 ≤ S.card) (d : ℝ → ℝ) (f : ℝ → (Fin 4 → ℝ) → ℝ)
    (hf : ∀ t r v, f t (r • v) = r ^ 2 * f t v) :
    (∑ x ∈ univ.filter (fun x => cliqueChartVec S T x = 0),
      f (vertexV K x) (chartExteriorRow d S T x)) = ∑ z ∈ Sᶜ.filter (SignsAgree T),
      f (C z T.1 * anchorV T z) ![0, 0,
        chartLevel S * ((∑ b ∈ rest S T, C z b) / Real.sqrt (Fintype.card K : ℝ)),
        chartLevel S * ((∑ b ∈ rest S T, C z b * d (anchorV T b)) /
          Real.sqrt (Fintype.card K : ℝ))] := by
  have hV : ∀ x, chartInv hT x ∈ rest S T →
      Quartet.vertexV K x = anchorV T (chartInv hT x) := fun x hx => by
    obtain ⟨haS, ha0, -, -⟩ := mem_rest.mp hx
    rw [vertexV_chart hq hS hT, hS _ (anchors_mem hT).1.1 _ haS (Ne.symm ha0), one_mul]
  refine sum_chartExterior_eq hq hS hT hn _ _ fun x hxS => ?_
  set z := chartInv hT x with hz
  have hz0 : z ≠ T.1 := (chartInv_ne_anchors hT x).1
  have hsq := projConfR_sq_of_ne hq (Ne.symm hz0)
  have hX : ∀ y, chartInv hT y ∈ rest S T → Spectral.localX K x y =
      C T.1 z * (C z (chartInv hT y) / Real.sqrt (Fintype.card K : ℝ)) := fun y hy => by
    obtain ⟨hbS, hb0, -, -⟩ := mem_rest.mp hy
    have hsw := Spectral.projConfR_chart_switching hq (chartMap_spec hT).1
      (chartMap_spec hT).2.1 (chartMap_spec hT).2.2
      (hS _ (anchors_mem hT).1.1 _ (anchors_mem hT).1.2.1 (anchors_mem hT).2.1)
      (hS _ (anchors_mem hT).1.1 _ (anchors_mem hT).1.2.2 (anchors_mem hT).2.2.1)
      (hS _ (anchors_mem hT).1.2.1 _ (anchors_mem hT).1.2.2 (anchors_mem hT).2.2.2) hz0 hb0
    rw [chartMap_chartInv, chartMap_chartInv, hS _ (anchors_mem hT).1.1 _ hbS (Ne.symm hb0),
      mul_one] at hsw
    simp only [Spectral.localX, Spectral.projU, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
      hsw]
    ring
  have h3 : (Spectral.localX K *ᵥ Spectral.cliqueChartVec S T) x = C T.1 z *
      (chartLevel S * ((∑ b ∈ rest S T, C z b) / Real.sqrt (Fintype.card K : ℝ))) := by
    rw [mulVec, dotProduct, sum_mul_cliqueChartVec,
      sum_chartSupp_eq hq hS hT hn _ (fun b => C T.1 z * (C z b /
        Real.sqrt (Fintype.card K : ℝ))) hX, ← Finset.mul_sum, ← Finset.sum_div]
    ring
  have h4 : (Spectral.localX K *ᵥ (diagF K d *ᵥ Spectral.cliqueChartVec S T)) x = C T.1 z *
      (chartLevel S * ((∑ b ∈ rest S T, C z b * d (anchorV T b)) /
        Real.sqrt (Fintype.card K : ℝ))) := by
    rw [mulVec, dotProduct]
    simp only [diagF_mulVec_apply, ← mul_assoc]
    rw [sum_mul_cliqueChartVec,
      sum_chartSupp_eq hq hS hT hn _ (fun b => C T.1 z * (C z b /
        Real.sqrt (Fintype.card K : ℝ)) * d (anchorV T b)) fun y hy => by
          rw [hX y hy, hV y hy]]
    simp only [Finset.sum_div, Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by ring
  have hrow : chartExteriorRow d S T x = C T.1 z • ![0, 0,
      chartLevel S * ((∑ b ∈ rest S T, C z b) / Real.sqrt (Fintype.card K : ℝ)),
      chartLevel S * ((∑ b ∈ rest S T, C z b * d (anchorV T b)) /
        Real.sqrt (Fintype.card K : ℝ))] := by
    ext i
    fin_cases i <;> simp [chartExteriorRow, h3, h4]
  have hsq' : C z T.1 ^ 2 = 1 := by
    rw [sq, ← Spectral.projConfR_symm hq T.1 z]
    exact hsq
  rw [hrow, hf, vertexV_chart hq hS hT x, ← hz,
    Spectral.projConfR_symm hq T.1 z, hsq', one_mul]

theorem energy_homogeneous (t r : ℝ) (v : Fin 4 → ℝ) :
    row13Energy t (r • v) = r ^ 2 * row13Energy t v := by
  rw [row13Energy, row13Energy, mulVec_smul, smul_dotProduct, dotProduct_smul]
  simp only [smul_eq_mul]
  ring

def innerEnergy (S : Finset (Option K)) (T : Option K × Option K × Option K) :=
  chartLevel S ^ 2 * ∑ x ∈ chartSupp S T,
    row13Energy (vertexV K x) (chartInteriorRow shift S T x)

def shiftedWeight (S : Finset (Option K)) (T : Option K × Option K × Option K)
    (u : Option K) : ℝ :=
  if u ∈ rest S T then chartLevel S * shift (anchorV T u) else 0

def outerEnergy (S : Finset (Option K)) (T : Option K × Option K × Option K) :=
  ∑ z ∈ Sᶜ.filter (SignsAgree T),
    row13Energy (C z T.1 * anchorV T z)
      ![0, 0, cliqueSum S (weightA' S T) z, cliqueSum S (shiftedWeight S T) z]

include hq hc ht in
theorem row_split (hn : 4 ≤ S.card) :
    energyRow S T = innerEnergy S T + outerEnergy S T := by
  rw [energyRow, innerEnergy, chartSupp, ← sum_filter_add_sum_filter_not univ
    (fun x => cliqueChartVec S T x ≠ 0), Finset.mul_sum]
  congr 1
  · refine sum_congr rfl fun x hx => ?_
    rw [packed, stackVec_eq_interior hq hc shift (mem_filter.mp hx).2, energy_homogeneous]
  · simp only [not_not]
    refine Eq.trans (b := ∑ x ∈ univ.filter (fun x => cliqueChartVec S T x = 0),
      row13Energy (vertexV K x) (chartExteriorRow shift S T x)) ?_ ?_
    · refine sum_congr rfl fun x hx => ?_
      rw [packed, stackVec_eq_exterior shift (mem_filter.mp hx).2]
    rw [chart_external hq hc ht hn shift row13Energy energy_homogeneous, outerEnergy]
    refine sum_congr rfl fun z _ => ?_
    have h1 : cliqueSum S (weightA' S T) z =
        chartLevel S * ((∑ b ∈ rest S T, C z b) / Real.sqrt (Fintype.card K : ℝ)) := by
      unfold cliqueSum weightA'
      rw [sum_ite_rest, ← Finset.sum_mul]
      ring
    have h2 : cliqueSum S (shiftedWeight S T) z = chartLevel S *
        ((∑ b ∈ rest S T, C z b * shift (anchorV T b)) / Real.sqrt (Fintype.card K : ℝ)) := by
      unfold cliqueSum shiftedWeight
      rw [sum_ite_rest, Finset.sum_div, Finset.sum_div, Finset.mul_sum]
      exact sum_congr rfl fun b _ => by ring
    rw [h1, h2]

end

end Paley.Higher.SignedLines
