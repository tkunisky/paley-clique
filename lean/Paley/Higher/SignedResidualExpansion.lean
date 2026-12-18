/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.QuarticDual
public import Paley.Higher.PairLinearResponse
import Mathlib.Tactic

/-!
Expansion of the signed pair response on a clique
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

def signedRow (z i j k : Option K) :=
  (1 + C z i * C z j) / 2 * C z k * quartetV K i j z k

def cutRow (z i j k : Option K) :=
  if i ≠ j ∧ i ≠ k ∧ j ≠ k then signedRow z i j k else 0

def fromRows (S : Finset (Option K)) (f : Option K → Option K → Option K → Option K → ℝ) :=
  ∑ z ∈ Sᶜ, extW S z ^ 2 * (𝔼 i ∈ S, 𝔼 j ∈ S, 𝔼 k ∈ S, f z i j k)

variable {i j k z : Option K}
variable (hi : i ∈ S) (hj : j ∈ S) (hk : k ∈ S) (hz : z ∈ Sᶜ)

include hq hi hj hz in
theorem pair_indicator (h : i ≠ j) :
    qPair i j z * qPair i j z * C i z * C i z = (1 + C z i * C z j) / 2 := by
  have hi' := projConfR_sq_eq_one_of_ne hq (ne_of_mem_of_not_mem hi (mem_compl.mp hz))
  have hj' := projConfR_sq_eq_one_of_ne hq (ne_of_mem_of_not_mem hj (mem_compl.mp hz))
  rw [projConfR_symm hq z i, projConfR_symm hq z j, qPair]
  simp only [and_iff_right h]
  split
  · rename_i e
    rw [e]
    linarith
  · rename_i e
    have g : C i z * C j z = -1 :=
      (sq_eq_one_iff.mp (by rw [mul_pow, hi', hj', one_mul])).resolve_left e
    rw [g]
    norm_num

include hq hc hi hj hk hz in
theorem signed_entry :
    pairSigned i j z k * (qPair i j z * C i z) = yq * cutRow z i j k := by
  rw [pairSigned, of_apply, cutRow]
  split
  · rename_i h
    obtain ⟨e,f,g⟩ := h
    have hqk : qPair i j k = 1 := by
      apply ite_eq_left
      exact ⟨e, by rw [hc _ hi _ hk f, hc _ hj _ hk g, one_mul]⟩
    rw [hqk, hc _ hi _ hk f, signedRow, ← pair_indicator hq hi hj hz e,
      projU, Matrix.smul_apply, smul_eq_mul]
    ring
  · rename_i h
    have hqk : qPair i j k = 0 := by
      apply ite_eq_right
      rintro ⟨e,g⟩
      apply h
      refine ⟨e, ?_, ?_⟩
      · rintro rfl
        simp [projConfR_diag hq] at g
      · rintro rfl
        simp [projConfR_diag hq] at g
    rw [hqk]
    ring

include hq hc hi hj hz in
theorem image_entry :
    pairImage S i j .signed z * pairResid S i j z =
      extW S z ^ 2 * (𝔼 k ∈ S, cutRow z i j k) := by
  have hn : (0 : ℝ) < S.card := Nat.cast_pos.mpr (card_pos.mpr ⟨i,hi⟩)
  change (pairSigned i j *ᵥ cliqueVec S) z * (diagonal (qPair i j) *ᵥ residualSign S i) z = _
  rw [mulVec_diagonal, residualSign, mulVec, dotProduct, ← sum_subset (subset_univ S)
    (fun k _ h => by simp [cliqueVec, h]), sum_mul, expect_eq_sum_div_card, sum_div,
    Finset.mul_sum]
  refine sum_congr rfl fun k hk => ?_
  rw [cliqueVec, ite_eq_left hk, bias_signSum hq, TwoCopies.residual hz]
  have he := signed_entry hq hc hi hj hk hz
  field_simp at he ⊢
  linear_combination cliqueSignSum K S z ^ 2 * he

include hq hc in
theorem response_expansion :
    PairExpr.signed.responseMean S = fromRows S cutRow := by
  rw [PairExpr.responseMean]
  have h (i j : Option K) :
      pairImage S i j .signed ⬝ᵥ pairResid S i j =
        ∑ z ∈ Sᶜ, pairImage S i j .signed z * pairResid S i j z := by
    refine (sum_subset (subset_univ Sᶜ) ?_).symm
    intro z _ hz
    have he : z ∈ S := by simpa using hz
    simp [pairResid, pairProj, mulVec_diagonal, residualSign, extW_eq_zero_on_clique hq hc he]
  simp only [h, expect_sum_comm, fromRows, mul_expect]
  exact sum_congr rfl fun _ hz => expect_congr rfl fun _ hi => expect_congr rfl fun _ hj =>
    (image_entry hq hc hi hj hz).trans (mul_expect _ _ _)

end

end Paley.Higher.ResidualTree
