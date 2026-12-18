/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.PairRotation

import Mathlib.Tactic

/-!
Realize the triple chart in the common projective coordinates.

The three inputs are the unit indicator of the remaining clique, its
centered vertex multiple and the projection of its conference image.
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

open Row5DetAndAltOpenPaths Row5FiniteFieldChart

open Row5SineSpaceModel AmalgamatedCentering Row5PunctureAndRuleCombinatorics
open Rows7To12FromOpenWordCascadePush Rows9And11And12OutlierSectorBridge
open Rows7To12ModelComparisonsPush
open scoped RealInnerProductSpace

def inTriple (T : Option K × Option K × Option K) (z : Option K) :=
  z ≠ T.1 ∧ SignsAgree T z

instance (T : Option K × Option K × Option K) : DecidablePred (inTriple T) :=
  fun _ => by unfold inTriple; infer_instance

def selectTriple (T : Option K × Option K × Option K) (v : Option K → ℝ) (z : Option K) :=
  if inTriple T z then v z else 0

def tripleEmb (ht : T ∈ orderedTriples S) : Matrix (Option K) (localSet K) ℝ :=
  (pairEmb ht).submatrix id inclLocalToSquare

theorem tripleEmb_entry (z : Option K) (x : localSet K) :
    tripleEmb ht z x = if chartInv ht x = z then C T.1 z else 0 := rfl

include hq hc ht in
theorem inTriple_iff (z : Option K) :
    inTriple T z ↔ ∃ x, chartInv ht x = z := by
  refine ⟨fun hz => (chart_signs hq hc ht hz.1).mpr hz.2, ?_⟩
  rintro ⟨x,rfl⟩
  have h := (chartInv_ne_anchors ht x).1
  exact ⟨h,(chart_signs hq hc ht h).mp ⟨x,rfl⟩⟩

include hc ht in
theorem rest_inTriple {z : Option K} (hz : z ∈ rest S T) : inTriple T z := by
  obtain ⟨h,a,b,c⟩ := mem_rest.mp hz
  obtain ⟨⟨ha,hb,hd⟩,_⟩ := anchors_mem ht
  exact ⟨a,by simp [SignsAgree, hc z h _ ha a, hc z h _ hb b, hc z h _ hd c]⟩

theorem tripleEmb_apply (v : localSet K → ℝ) (x : localSet K) :
    (tripleEmb ht *ᵥ v) (chartInv ht x) = C T.1 (chartInv ht x) * v x := by
  simp [mulVec, dotProduct, tripleEmb_entry, (chartInv_injective ht).eq_iff]

include hq hc in
theorem tripleEmb_zero {z : Option K} (hz : ¬inTriple T z) (v : localSet K → ℝ) :
    (tripleEmb ht *ᵥ v) z = 0 := by
  rw [inTriple_iff hq hc ht] at hz
  simp [mulVec, dotProduct, tripleEmb_entry, show ∀ x, chartInv ht x ≠ z from not_exists.mp hz]

include hq hc in
theorem tripleEmb_clique :
    tripleEmb ht *ᵥ cliqueChartVec S T = cliqueVec (rest S T) := by
  funext z
  by_cases hz : inTriple T z
  · obtain ⟨x,rfl⟩ := (inTriple_iff hq hc ht z).mp hz
    rw [tripleEmb_apply, cliqueChartVec_eq_ite ht, cliqueVec, card_rest ht, chartLevel]
    split
    · next h =>
      rw [hc _ (anchors_mem ht).1.1 _ (rest_subset h) (Ne.symm (mem_rest.mp h).2.1),
        one_mul, one_div]
    · rw [mul_zero]
  rw [tripleEmb_zero hq hc ht hz, cliqueVec, ite_eq_right (mt (rest_inTriple hc ht) hz)]

include hq hc in
theorem tripleEmb_center (c : ℝ) :
    tripleEmb ht *ᵥ (centerV K c *ᵥ cliqueChartVec S T) =
      fun z => (anchorV T z - c) * cliqueVec (rest S T) z := by
  funext z
  rw [← tripleEmb_clique hq hc ht]
  by_cases hz : inTriple T z
  · obtain ⟨x,rfl⟩ := (inTriple_iff hq hc ht z).mp hz
    rw [tripleEmb_apply, tripleEmb_apply, centerV, Matrix.add_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec, opV, Pi.add_apply, mulVec_diagonal, Pi.smul_apply, smul_eq_mul,
      vertexV_chart hq hc ht, cliqueChartVec_eq_ite ht]
    split
    · next h =>
      rw [hc _ (anchors_mem ht).1.1 _ (rest_subset h) (Ne.symm (mem_rest.mp h).2.1)]
      ring
    · ring
  rw [tripleEmb_zero hq hc ht hz, tripleEmb_zero hq hc ht hz, mul_zero]

include hq hc in
theorem tripleEmb_adjacency (hn : 4 ≤ S.card) :
    tripleEmb ht *ᵥ (localX K *ᵥ cliqueChartVec S T) =
      selectTriple T (U *ᵥ cliqueVec (rest S T)) := by
  funext z
  unfold selectTriple
  split
  · next hz =>
    obtain ⟨x,rfl⟩ := (inTriple_iff hq hc ht z).mp hz
    have he : (localX K *ᵥ cliqueChartVec S T) x = endpoint S T (localToUnit x) := by
      rw [endpoint_eq, Matrix.mulVec, dotProduct, sum_mul_cliqueChartVec]
      rfl
    rw [tripleEmb_apply, he, endpoint_switch hq hc ht hn, point_local, ← mul_assoc,
      projConfR_sq_of_ne hq (Ne.symm (chartInv_ne_anchors ht x).1), one_mul]
  · next hz => exact tripleEmb_zero hq hc ht hz _

include hq hc in
theorem tripleEmb_kernel (p : PairExpr) :
    (tripleEmb ht)ᵀ * p.proj T.1 T.2.1 * tripleEmb ht = p.restrictToChart K := by
  have h : (pairEmb ht)ᵀ * p.proj T.1 T.2.1 * pairEmb ht = p.square K := by
    rw [← p.transport hq hc ht, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      pairEmb_isometry hq ht, Matrix.one_mul, Matrix.mul_assoc, pairEmb_isometry hq ht,
      Matrix.mul_one]
  rw [PairExpr.restrictToChart, ← h]
  ext x y
  rfl

include hq hc in
theorem tripleEmb_dot (p : PairExpr) (v w : localSet K → ℝ) :
    v ⬝ᵥ (p.restrictToChart K *ᵥ w) =
      (tripleEmb ht *ᵥ v) ⬝ᵥ (p.proj T.1 T.2.1 *ᵥ (tripleEmb ht *ᵥ w)) := by
  rw [← tripleEmb_kernel hq hc ht, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec v, ← Matrix.mulVec_transpose, transpose_transpose]

end

end Paley.Higher.SignedLines
