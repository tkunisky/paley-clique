/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.Row13FiniteEnergy
public import Paley.Higher.CubicContrast
import Mathlib.Tactic

/-!
The chart masks on the projective line

The inverse chart on the torus omits the first two anchors.
All three masks vanish at the third.
Their common factor is the product of all three projective signs.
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

def point (ht : T ∈ orderedTriples S) (x : Kˣ) :=
  pgl2Act (chartMap ht)⁻¹ (some (x : K))

theorem point_local (x : localSet K) : point ht (localToUnit x) = chartInv ht x := rfl

omit [Fintype K] in
theorem point_forward (x : Kˣ) : pgl2Act (chartMap ht) (point ht x) = some (x : K) := by
  rw [point, ← pgl2Act_mul, mul_inv_cancel, pgl2Act_one]

omit [Fintype K] in
theorem point_ne (x : Kˣ) : point ht x ≠ T.1 ∧ point ht x ≠ T.2.1 := by
  have h := point_forward ht x
  constructor
  · intro e; rw [e, (chartMap_spec ht).1] at h; contradiction
  · intro e; rw [e, (chartMap_spec ht).2.1] at h
    exact x.ne_zero (Option.some.inj h.symm)

theorem point_image :
    univ.image (point ht) = univ.filter fun z => z ≠ T.1 ∧ z ≠ T.2.1 := by
  ext z
  simp only [mem_image, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨x,rfl⟩; exact point_ne ht x
  · intro hz
    have hi := (pgl2Act_bijective (chartMap ht)).1
    cases he : pgl2Act (chartMap ht) z with
    | none => exact (hz.1 (hi (he.trans (chartMap_spec ht).1.symm))).elim
    | some x =>
      have hx : x ≠ 0 := by
        rintro rfl
        exact hz.2 (hi (he.trans (chartMap_spec ht).2.1.symm))
      refine ⟨Units.mk0 x hx, hi ?_⟩
      rw [point_forward, he]; rfl

omit [Fintype K] in
theorem point_injective : Function.Injective (point ht) := by
  intro x y h
  have he := congrArg (pgl2Act (chartMap ht)) h
  rw [point_forward, point_forward] at he
  exact Units.ext (Option.some.inj he)

include ht in
theorem point_sum (f : Option K → ℝ) (h0 : f T.1 = 0) (h1 : f T.2.1 = 0) :
    ∑ x, f (point ht x) = ∑ z, f z := by
  rw [← sum_image (point_injective ht).injOn, point_image]
  refine sum_subset (filter_subset _ _) fun z _ hz => ?_
  simp only [mem_filter, mem_univ, true_and, not_and, not_not] at hz
  by_cases e : z = T.1
  · rw [e,h0]
  · rw [hz e,h1]

def signAt (T : Option K × Option K × Option K) (i : Fin 3) (z : Option K) :=
  C (![T.1,T.2.1,T.2.2] i) z

def anchorMask (T : Option K × Option K × Option K) (i : Fin 3) (z : Option K) :=
  C T.1 z * C T.2.1 z * C T.2.2 z * signAt T i z

include hq in
theorem anchor_zero (T : Option K × Option K × Option K) (i : Fin 3) :
    anchorMask T i T.1 = 0 ∧ anchorMask T i T.2.1 = 0 ∧ anchorMask T i T.2.2 = 0 := by
  simp [anchorMask, projConfR_diag hq]

include hq hc in
theorem torus_conf (x y : Kˣ) :
    confTorusOp K x y = C T.1 (point ht x) * C T.1 (point ht y) * U (point ht x) (point ht y) := by
  obtain ⟨⟨h0,h1,h2⟩,e01,e02,e12⟩ := anchors_mem ht
  obtain ⟨g0,g1,g2⟩ := chartMap_spec ht
  have h := projConfR_chart_switching hq g0 g1 g2 (hc _ h0 _ h1 e01) (hc _ h0 _ h2 e02)
    (hc _ h1 _ h2 e12) (point_ne ht x).1 (point_ne ht y).1
  rw [point_forward, point_forward] at h
  simp only [confTorusOp, submatrix_apply, projU, Matrix.smul_apply, smul_eq_mul, h]
  ring

include hq hc in
theorem torus_signs (x : Kˣ) :
    (quadraticChar K (x : K) : ℝ) = C T.1 (point ht x) * C T.2.1 (point ht x) ∧
    (quadraticChar K (1 - (x : K)) : ℝ) = C T.1 (point ht x) * C T.2.2 (point ht x) := by
  obtain ⟨⟨h0,h1,h2⟩,e01,e02,e12⟩ := anchors_mem ht
  obtain ⟨g0,g1,g2⟩ := chartMap_spec ht
  have ha := projConfR_chart_switching hq g0 g1 g2 (hc _ h0 _ h1 e01) (hc _ h0 _ h2 e02)
    (hc _ h1 _ h2 e12) (point_ne ht x).1 (Ne.symm e01)
  have hb := projConfR_chart_switching hq g0 g1 g2 (hc _ h0 _ h1 e01) (hc _ h0 _ h2 e02)
    (hc _ h1 _ h2 e12) (Ne.symm e02) (point_ne ht x).1
  rw [g1, point_forward, projConfR_some_some hq, sub_zero, hc _ h0 _ h1 e01, mul_one,
    projConfR_symm hq (point ht x)] at ha
  rw [g2, point_forward, projConfR_some_some hq, hc _ h0 _ h2 e02, one_mul] at hb
  exact ⟨ha,hb⟩

include hq hc in
theorem torus_mask (i : Fin 3) :
    evalDet K (pairMask i) = diagonal (fun x => anchorMask T i (point ht x)) := by
  have h (x : Kˣ) := torus_signs hq hc ht x
  have he : evalDet K (pairMask i) = diagonal (fun x =>
      ![maskVal K true true x, maskVal K false true x,
        maskVal K true false x * (maskVal K false true x * maskVal K false true x)] i) := by
    fin_cases i <;> simp [pairMask, maskLetters, evalDet, evalDetLetter, maskMat,
      diagonal_mul_diagonal]
  rw [he]
  apply congrArg diagonal
  funext x
  fin_cases i <;>
    simp only [maskVal, (h x).1, (h x).2] <;>
    simp [anchorMask, signAt]
  · ring
  · have e := projConfR_sq_eq_one_of_ne hq (Ne.symm (point_ne ht x).2)
    linear_combination -(C T.1 (point ht x) * C T.2.2 (point ht x)) * e
  · have e := projConfR_sq_eq_one_of_ne hq (Ne.symm (point_ne ht x).1)
    linear_combination (C T.1 (point ht x) * C T.2.1 (point ht x) * C T.2.2 (point ht x)^2) * e

end

end Paley.Higher.SignedLines
