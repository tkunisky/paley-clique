/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.SixAxisPairSquare
public import Paley.Arithmetic.Toolkit.SheafOperators
import all Paley.Spectral.ProjectiveChart

import Mathlib.Tactic

/-!
The quartet square on a clique, including its diagonal value.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Higher.ProductPairs

open Paley.FreeProb Paley.Quartet Paley.Spectral Paley.Tree
open CliqueFrameArithmeticBridge Row12TwoCopyOperatorBridge Row12FromOpenWordBridge
open Row12AndRows911BulkMomentsPush FiveFaceCliqueBridge
open Paley.Arithmetic Row5SineDiagonalization ChartToOpenPathComparison
open Filter Topology Matrix Finset
open SignedLines
open scoped BigOperators
open Paley.Arithmetic AppendixAAdmissible AppendixAL2 AppendixAMellinStep
open MellinByConference MellinByConference.Curve.Convolution
open MellinByConference.Curve.Convolution.Vertex
open Row5RuleAndCenterClosing
open scoped Matrix

noncomputable section

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
variable {S : Finset (Option K)} {T : Option K × Option K × Option K}

open Row12IndependentMarkBridge Row12SpectralTailAndAnchorBridge AppendixAAdmissible

local notation "C" => projConfR K
local notation "U" => projU K

variable (hq : Fintype.card K % 4 = 1)
variable (hc : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → projConfR K x y = 1)
variable (ht : T ∈ orderedTriples S)

open Row5DetAndAltOpenPaths Row5FiniteFieldChart

open LegendreSymPower LegendreSecondMoment
local notation "yq" => ((1 : ℝ) / Real.sqrt (Fintype.card K : ℝ))

theorem rawSquare_symm (i j : Option K) : (rawSquare i j)ᵀ = rawSquare i j := by
  have he (x : K) : squareValue x⁻¹ = squareValue x := by
    by_cases hx : x = 0
    · simp [hx]
    rw [squareValue, dite_eq_left (inv_ne_zero hx), squareValue, dite_eq_left hx,
      show Units.mk0 x⁻¹ (inv_ne_zero hx) = (Units.mk0 x hx)⁻¹ by ext; simp,
      QuartetSquare.entry_inv]
  ext z x
  have h : ratio i j x z = (ratio i j z x)⁻¹ := by
    rw [ratio, ratio, inv_div, mul_comm (wedge j z), mul_comm (wedge i z)]
  rw [transpose_apply, rawSquare, of_apply, of_apply, h, he, mul_comm (C i x)]

theorem as_vertex {x : K} (hx : x ≠ 0) :
    squareValue x = -yq * (legendreV K x ^ 2 - 1 + if x = 1 then 1 else 0) := by
  rw [squareValue, dite_eq_left hx, QuartetSquare.entry, QuartetSquare.signal,
    legendreV, legendreTraceSum, Int.cast_sum, Units.val_mk0, one_div,
    div_eq_inv_mul, mul_pow]

omit [Fintype K] in
theorem ratio_chart {x : K} (hx : pgl2Act (chartMap ht) (T.2.2) = some 1)
    {a : Option K} (ha : pgl2Act (chartMap ht) a = some x) :
    ratio T.1 T.2.1 T.2.2 a = x := by
  rw [← ratio_transform (chartMap ht), (chartMap_spec ht).1,
    (chartMap_spec ht).2.1, hx, ha]
  simp [ratio, wedge, optionRep]

include hq hc ht in
theorem squareValue_rest {a : Option K} (ha : a ∈ rest S T) :
    squareValue (ratio T.1 T.2.1 T.2.2 a) = -yq * (anchorV T a ^ 2 - 1) := by
  obtain ⟨haS,h₀,h₁,h₂⟩ := mem_rest.mp ha
  obtain ⟨⟨h0,h1,h2⟩,_⟩ := anchors_mem ht
  obtain ⟨x,rfl⟩ := (chart_signs hq hc ht h₀).mpr (by
    rw [hc _ haS _ h0 h₀, hc _ haS _ h1 h₁, hc _ haS _ h2 h₂]
    exact ⟨rfl,rfl⟩)
  obtain ⟨h₃,h₄⟩ := ne_zero_one_of_mem_localSet x.property
  rw [ratio_chart ht (chartMap_spec ht).2.2 (chartMap_chartInv ht x), as_vertex h₃,
    ite_eq_right h₄, add_zero, ← vertexV_eq_legendreV hq x, vertexV_chart hq hc ht x,
    hc _ h0 _ haS (Ne.symm h₀), one_mul]

include hq ht in
theorem squareValue_diag :
    squareValue (ratio T.1 T.2.1 T.2.2 T.2.2) = -yq * yq^2 := by
  let _ : Fact (ringChar K ≠ 2) := ⟨Basic.ringChar_ne_two_of_card_mod_four hq⟩
  rw [ratio_chart ht (chartMap_spec ht).2.2 (chartMap_spec ht).2.2,
    as_vertex one_ne_zero, AppendixASheaf.legendreV_one, ite_eq_left rfl]
  ring

end

end Paley.Higher.ProductPairs
