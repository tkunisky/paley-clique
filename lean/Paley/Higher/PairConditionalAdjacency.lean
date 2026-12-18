/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.PairAdjacencyColumns

import Mathlib.Tactic

/-!
Conditional expectation of adjacency over the last anchor.

Allow independent choices of all three anchors. Equal first and second
anchors contribute zero to every pair multiplier.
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

variable {i j : Option K} (hi : i ∈ S) (hj : j ∈ S)

include hi hj in
omit [Fintype K] [Field K] in
theorem choose_third (hn : 3 ≤ S.card) (hij : i ≠ j) :
    ∃ k, (i,j,k) ∈ orderedTriples S := by
  have h : 0 < ((S.erase i).erase j).card := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨hij.symm,hj⟩), card_erase_of_mem hi]
    omega
  obtain ⟨k,hk⟩ := card_pos.mp h
  obtain ⟨e₂,e₁,hk⟩ := show k ≠ j ∧ k ≠ i ∧ k ∈ S by simpa using hk
  exact ⟨k, mem_filter.mpr ⟨mem_product.mpr ⟨hi,mem_product.mpr ⟨hj,hk⟩⟩,
    hij, e₁.symm,e₂.symm⟩⟩

theorem PairExpr.proj_self (p : PairExpr) (i : Option K) : p.proj i i = 0 := by
  have hp : pairProj i i = 0 := by ext; simp [pairProj, diagonal_apply, qPair]
  have hs : pairSigned i i = 0 := by ext; simp [pairSigned, qPair]
  unfold proj pairAdj
  induction p <;> simp_all only [eval, Matrix.zero_mul, smul_zero, add_zero]

include hq hc hi hj in
theorem PairExpr.on_pair (hn : 3 ≤ S.card) (p : PairExpr) :
    matOpNormLe (p.proj i j) p.bound ∧
      pairProj i j * p.proj i j = p.proj i j ∧ p.proj i j * pairProj i j = p.proj i j := by
  by_cases hij : i = j
  · subst j
    rw [proj_self, Matrix.mul_zero, Matrix.zero_mul]
    refine ⟨⟨p.bound_nonneg,fun v => ?_⟩,rfl,rfl⟩
    rw [Matrix.zero_mulVec, zero_dotProduct]
    exact mul_nonneg (sq_nonneg _) (Quartet.dotProduct_self_nonneg v)
  obtain ⟨k,hk⟩ := choose_third hi hj hn hij
  exact ⟨p.norm_proj hq hc hk, p.supported hq hc hk⟩

def pairResid (S : Finset (Option K)) (i j : Option K) :=
  pairProj i j *ᵥ residualSign S i

include hq hc hi in
theorem pairResid_bound (j : Option K) :
    pairResid S i j ⬝ᵥ pairResid S i j ≤ fourthBias S := by
  simpa only [pairResid, one_pow, one_mul, residual_norm hq hc hi] using
    (pairProj_contracts i j).2 (residualSign S i)

theorem fullX_point (S : Finset (Option K)) (i j k z : Option K) :
    2 * fullX S (i,j,k) z =
      qPair i j z * ((U *ᵥ cliqueVec S) z + twoSign S i k z) := by
  simp only [fullX, pairHalf, pairProj, Pi.smul_apply, smul_eq_mul, mulVec_diagonal,
    Pi.add_apply, fullColumn, pairSign, Matrix.cons_val]
  unfold qPair
  split
  · next h =>
    rw [h.2]
    simp only [extW, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, twoSign]
    ring
  · ring

theorem mean_X (hs : S.Nonempty) (i j z : Option K) :
    2 * (𝔼 k ∈ S, fullX S (i,j,k) z) =
      (pairProj i j *ᵥ (U *ᵥ cliqueVec S)) z +
        cliqueCp S * (pairProj i j *ᵥ cliqueVec S) z + pairResid S i j z := by
  rw [mul_expect]
  simp_rw [fullX_point, ← mul_expect, expect_add_distrib, expect_const hs,
    conditional_column hs]
  simp only [meanColumn, Pi.add_apply, Pi.smul_apply, smul_eq_mul, pairResid, pairProj,
    mulVec_diagonal]
  ring

include hc ht in
theorem pairProj_clique_gap (hn : 4 ≤ S.card) :
    let d := cliqueVec S - pairProj T.1 T.2.1 *ᵥ cliqueVec S
    d ⬝ᵥ d ≤ deleteSize S.card := by
  refine le_trans ?_ (clique_gap ht hn)
  refine sum_le_sum fun z _ => ?_
  simp only [Pi.sub_apply, pairProj, mulVec_diagonal]
  by_cases hz : z ∈ rest S T
  · obtain ⟨hs,h0,h1,_⟩ := mem_rest.mp hz
    have h : qPair T.1 T.2.1 z = 1 := by
      refine ite_eq_left ⟨(anchors_mem ht).2.1,?_⟩
      rw [hc _ (anchors_mem ht).1.1 _ hs h0.symm, hc _ (anchors_mem ht).1.2.1 _ hs h1.symm,
        one_mul]
    rw [h, one_mul, sub_self, zero_mul]
    exact mul_self_nonneg _
  have he : cliqueVec (rest S T) z = 0 := by simp [cliqueVec,hz]
  rw [he, sub_zero]
  unfold qPair
  split <;> simp [mul_self_nonneg]

include hq hc ht in
theorem pairAdj_gap (hn : 4 ≤ S.card) :
    let d := pairProj T.1 T.2.1 *ᵥ (U *ᵥ cliqueVec S) - pairAdj T.1 T.2.1 *ᵥ cliqueVec S
    d ⬝ᵥ d ≤ deleteSize S.card := by
  dsimp only
  rw [pairAdj, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_sub,
    ← Matrix.mulVec_sub]
  refine le_trans ((pairProj_contracts _ _).2 _) ?_
  rw [one_pow, one_mul, dotProduct_projU_mulVec hq]
  exact pairProj_clique_gap hc ht hn

def pairImage (S : Finset (Option K)) (i j : Option K) (p : PairExpr) :=
  p.proj i j *ᵥ cliqueVec S

include hq hc hi hj in
theorem pairImage_bound (hn : 3 ≤ S.card) (p : PairExpr) :
    Real.sqrt (pairImage S i j p ⬝ᵥ pairImage S i j p) ≤ p.bound := by
  have h := (p.on_pair hq hc hi hj hn).1.2 (cliqueVec S)
  rw [dotProduct_cliqueVec_self ⟨i,hi⟩, mul_one] at h
  exact (Real.sqrt_le_sqrt h).trans_eq (Real.sqrt_sq p.bound_nonneg)

include hq hc hi hj in
theorem pairImage_project (hn : 3 ≤ S.card) (p : PairExpr) (v : Option K → ℝ) :
    pairImage S i j p ⬝ᵥ (pairProj i j *ᵥ v) = pairImage S i j p ⬝ᵥ v := by
  have he : (pairProj i j)ᵀ = pairProj i j := diagonal_transpose _
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, he, pairImage, Matrix.mulVec_mulVec,
    (p.on_pair hq hc hi hj hn).2.1]

theorem mean_X_dot (hs : S.Nonempty) (i j : Option K) (u : Option K → ℝ) :
    2 * (𝔼 k ∈ S, u ⬝ᵥ fullX S (i,j,k)) =
      u ⬝ᵥ (pairProj i j *ᵥ (U *ᵥ cliqueVec S)) +
        cliqueCp S * (u ⬝ᵥ (pairProj i j *ᵥ cliqueVec S)) + u ⬝ᵥ pairResid S i j := by
  unfold dotProduct
  rw [expect_sum_comm, Finset.mul_sum, Finset.mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun z _ => ?_
  rw [← mul_expect, mul_left_comm, mean_X hs]
  ring

include hq hc hi hj in
theorem pairAdj_gap_all (hn : 4 ≤ S.card) :
    let d := pairProj i j *ᵥ (U *ᵥ cliqueVec S) - pairAdj i j *ᵥ cliqueVec S
    d ⬝ᵥ d ≤ deleteSize S.card := by
  by_cases hij : i = j
  · subst j
    have hz : pairProj i i = 0 := by ext; simp [pairProj, diagonal_apply, qPair]
    dsimp only
    rw [pairAdj, hz, Matrix.zero_mul, Matrix.zero_mul, Matrix.zero_mulVec, Matrix.zero_mulVec,
      sub_self, zero_dotProduct]
    unfold deleteSize
    positivity
  obtain ⟨k,hk⟩ := choose_third hi hj (by omega) hij
  have h := pairAdj_gap hq hc hk hn
  dsimp only at h ⊢
  exact h

include hq hc hi hj in
theorem adjacency_linear (hn : 4 ≤ S.card) (p : PairExpr) :
    let u := pairImage S i j p
    |2 * (𝔼 k ∈ S, u ⬝ᵥ fullX S (i,j,k)) -
      (u ⬝ᵥ pairImage S i j .adj + cliqueCp S * (u ⬝ᵥ cliqueVec S) +
        u ⬝ᵥ pairResid S i j)| ≤ p.bound * Real.sqrt (deleteSize S.card) := by
  dsimp only
  have hn' : 3 ≤ S.card := by omega
  have hs : S.Nonempty := ⟨i,hi⟩
  rw [mean_X_dot hs, pairImage_project hq hc hi hj hn' p (cliqueVec S),
    add_sub_add_right_eq_sub, add_sub_add_right_eq_sub, ← dotProduct_sub]
  let u := pairImage S i j p
  let d := pairProj i j *ᵥ (U *ᵥ cliqueVec S) - pairAdj i j *ᵥ cliqueVec S
  have he : d ⬝ᵥ d ≤ deleteSize S.card := pairAdj_gap_all hq hc hi hj hn
  exact (abs_dotProduct_le_sqrt u d).trans (mul_le_mul
    (pairImage_bound hq hc hi hj hn' p) (Real.sqrt_le_sqrt he) (Real.sqrt_nonneg _) p.bound_nonneg)

end

end Paley.Higher.SignedLines
