/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.SixAxisCliqueEntries

import Mathlib.Tactic

/-!
Exact sum of an ordered pair kernel over one row of the clique.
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

local notation "yq" => ((1 : ℝ) / Real.sqrt (Fintype.card K : ℝ))

theorem squarePair_apply (i j z x : Option K) :
    squarePair i j z x =
      qPair i j z * (C i z * C i x * squareValue (ratio i j z x)) * qPair i j x := by
  rw [squarePair, rawSquare_symm, ← two_smul ℝ, smul_smul, one_div, inv_mul_cancel₀
    (by norm_num : (2 : ℝ) ≠ 0), one_smul, pairProj, Matrix.mul_diagonal,
    Matrix.diagonal_mul, rawSquare, of_apply]

include hq hc in
theorem clique_mask {i j z : Option K} (hi : i ∈ S) (hj : j ∈ S) (hz : z ∈ S) :
    qPair i j z = if (i,j,z) ∈ orderedTriples S then 1 else 0 := by
  by_cases h : i = z
  · simp [qPair, orderedTriples, h, projConfR_diag hq]
  by_cases g : j = z
  · simp [qPair, orderedTriples, g, projConfR_diag hq]
  simp [qPair, orderedTriples, hc _ hi _ hz h, hc _ hj _ hz g, h, g, hi, hj, hz]

include hq hc ht in
theorem on_clique {a : Option K} (ha : (T.1, T.2.1, a) ∈ orderedTriples S) :
    squarePair T.1 T.2.1 T.2.2 a = squareValue (ratio T.1 T.2.1 T.2.2 a) := by
  obtain ⟨⟨h0,h1,h2⟩,_,h02,_⟩ := anchors_mem ht
  obtain ⟨⟨_,_,h3⟩,_,h03,_⟩ := anchors_mem ha
  rw [squarePair_apply, clique_mask hq hc h0 h1 h2, clique_mask hq hc h0 h1 h3,
    ite_eq_left ht, ite_eq_left ha, hc _ h0 _ h2 h02, hc _ h0 _ h3 h03,
    one_mul, one_mul, one_mul, mul_one]

def squareRow (S : Finset (Option K)) (T : Option K × Option K × Option K) :=
  ∑ a ∈ S, squarePair T.1 T.2.1 T.2.2 a

include hq hc in
theorem off_triples (hT : T ∈ S ×ˢ S ×ˢ S) (h : T ∉ orderedTriples S) :
    squareRow S T = 0 := by
  obtain ⟨hi,hj,hk⟩ := show T.1 ∈ S ∧ T.2.1 ∈ S ∧ T.2.2 ∈ S by
    simpa only [mem_product] using hT
  simp only [squareRow, squarePair_apply, clique_mask hq hc hi hj hk,
    ite_eq_right h, zero_mul, sum_const_zero]

include hq hc ht in
theorem squareRow_eq :
    squareRow S T = -yq * ((∑ a ∈ rest S T, (anchorV T a ^ 2 - 1)) + yq ^ 2) := by
  obtain ⟨⟨hi,hj,hk⟩,hij,_,_⟩ := anchors_mem ht
  have hr : insert T.2.2 (rest S T) ⊆ S := insert_subset hk rest_subset
  have hz (a : Option K) (ha : a ∈ S) (h : a ∉ insert T.2.2 (rest S T)) :
      squarePair T.1 T.2.1 T.2.2 a = 0 := by
    have hg : (T.1, T.2.1, a) ∉ orderedTriples S := by
      intro hb
      have hx := anchors_mem hb
      apply h
      by_cases he : a = T.2.2
      · exact mem_insert.mpr (.inl he)
      exact mem_insert.mpr (.inr (mem_rest.mpr ⟨ha,hx.2.2.1.symm,hx.2.2.2.symm,he⟩))
    rw [squarePair_apply, clique_mask hq hc hi hj ha, ite_eq_right hg, mul_zero]
  rw [squareRow, ← sum_subset hr hz, sum_insert (by simp [mem_rest]), on_clique hq hc ht ht,
    squareValue_diag hq ht, add_comm, mul_add, mul_sum]
  congr 1
  apply sum_congr rfl
  intro a ha
  obtain ⟨h,h1,h2,_⟩ := mem_rest.mp ha
  have hb : (T.1, T.2.1, a) ∈ orderedTriples S := by
    simp [orderedTriples, hi, hj, h, hij, Ne.symm h1, Ne.symm h2]
  rw [on_clique hq hc ht hb, squareValue_rest hq hc ht ha]

end

end Paley.Higher.ProductPairs
