/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.CubicChartColumns

import Mathlib.Tactic

/-!
Restoring the clique points removed in a chart

The comparison uses the full clique vector, with no masks on the clique itself.
Away from the three anchors the mask is unchanged.
At the anchors the squared cost is bounded by the missing clique mass.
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

def pairSign (T : Option K × Option K × Option K) (i : Fin 3) (z : Option K) :=
  ![C T.2.1 z * C T.2.2 z, C T.1 z * C T.2.2 z, C T.1 z * C T.2.1 z] i

def fullColumn (S : Finset (Option K)) (T : Option K × Option K × Option K)
    (i : Fin 3) (z : Option K) :=
  cliqueCp S * cliqueVec S z + pairSign T i z * extW S z

def deleteSize (n : ℝ) := 9 / n^2 + 3 / n

theorem deleteSize_limit : Tendsto deleteSize atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℝ => 9 / n^2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by decide))
  have g : Tendsto (fun n : ℝ => 3 / n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  unfold deleteSize
  simpa using h.add g

omit [Field K] in
theorem clique_gap (ht : T ∈ orderedTriples S) (hn : 4 ≤ S.card) :
    (cliqueVec S - cliqueVec (rest S T)) ⬝ᵥ (cliqueVec S - cliqueVec (rest S T)) ≤
      deleteSize S.card := by
  rw [dotProduct, ← sum_subset (subset_univ S)]
  · refine le_trans (le_of_eq ?_) (sum_sq_weightA_sub ht hn)
    refine sum_congr rfl fun z hz => ?_
    simp only [Pi.sub_apply, cliqueVec, hz, ite_true, card_rest ht, weightA, weightA',
      chartLevel, one_div, sq]
  · intro z _ hz
    simp [cliqueVec, hz, show z ∉ rest S T from fun h => hz (rest_subset h)]

include hq in
theorem mask_away {z : Option K} (h₀ : z ≠ T.1) (h₁ : z ≠ T.2.1) (h₂ : z ≠ T.2.2)
    (i : Fin 3) : anchorMask T i z = pairSign T i z ∧ (pairSign T i z)^2 = 1 := by
  have e0 := projConfR_sq_eq_one_of_ne hq (Ne.symm h₀)
  have e1 := projConfR_sq_eq_one_of_ne hq (Ne.symm h₁)
  have e2 := projConfR_sq_eq_one_of_ne hq (Ne.symm h₂)
  constructor
  · fin_cases i <;> simp [anchorMask, signAt, pairSign]
    · linear_combination C T.2.1 z * C T.2.2 z * e0
    · linear_combination C T.1 z * C T.2.2 z * e1
    · linear_combination C T.1 z * C T.2.1 z * e2
  · fin_cases i <;> simp [pairSign, mul_pow, e0, e1, e2]

include hq in
theorem column_small (hn : 4 ≤ S.card) (ht : T ∈ orderedTriples S) (i : Fin 3) :
    outsideColumn S T i ⬝ᵥ outsideColumn S T i ≤ 1 := by
  have hr : (rest S T).Nonempty := card_pos.mp (by rw [card_rest ht]; omega)
  conv_rhs => rw [← dotProduct_cliqueVec_self hr, ← dotProduct_projU_mulVec hq]
  refine sum_le_sum fun z _ => ?_
  by_cases h : z ≠ T.1 ∧ z ≠ T.2.1 ∧ z ≠ T.2.2
  · rw [← sq, outsideColumn, mul_pow, (mask_away hq h.1 h.2.1 h.2.2 i).1,
      (mask_away hq h.1 h.2.1 h.2.2 i).2, one_mul, sq]
  · have e : anchorMask T i z = 0 := by
      push Not at h
      by_cases e : z = T.1
      · rw [e, (anchor_zero hq T i).1]
      by_cases f : z = T.2.1
      · rw [f, (anchor_zero hq T i).2.1]
      rw [h e f, (anchor_zero hq T i).2.2]
    rw [outsideColumn, e, zero_mul, zero_mul]
    exact mul_self_nonneg _

include hq hc in
theorem full_on_clique {z : Option K} (hz : z ∈ S) (T : Option K × Option K × Option K)
    (i : Fin 3) : fullColumn S T i z = (U *ᵥ cliqueVec S) z := by
  rw [fullColumn, extW_eq_zero_on_clique hq hc hz, mul_zero, add_zero,
    projU_cliqueVec_on_clique hq hc hz]

include hq hc in
theorem full_away (ha : T ∈ S ×ˢ S ×ˢ S) (z : Option K)
    (h₀ : z ≠ T.1) (h₁ : z ≠ T.2.1) (h₂ : z ≠ T.2.2) (i : Fin 3) :
    fullColumn S T i z = anchorMask T i z * (U *ᵥ cliqueVec S) z := by
  by_cases hz : z ∈ S
  · obtain ⟨a,b,c⟩ : T.1 ∈ S ∧ T.2.1 ∈ S ∧ T.2.2 ∈ S := by simpa only [mem_product] using ha
    rw [full_on_clique hq hc hz, (mask_away hq h₀ h₁ h₂ i).1]
    fin_cases i <;> simp [pairSign, hc _ a _ hz h₀.symm, hc _ b _ hz h₁.symm,
      hc _ c _ hz h₂.symm]
  · rw [fullColumn, (mask_away hq h₀ h₁ h₂ i).1]
    simp [extW, cliqueVec, hz]

include hq hc in
theorem full_norm (hs : S.Nonempty) (ha : T ∈ S ×ˢ S ×ˢ S) (i : Fin 3) :
    fullColumn S T i ⬝ᵥ fullColumn S T i = 1 := by
  conv_rhs => rw [← dotProduct_cliqueVec_self hs, ← dotProduct_projU_mulVec hq]
  refine sum_congr rfl fun z _ => ?_
  by_cases hz : z ∈ S
  · rw [full_on_clique hq hc hz]
  obtain ⟨a,b,c⟩ : T.1 ∈ S ∧ T.2.1 ∈ S ∧ T.2.2 ∈ S := by simpa only [mem_product] using ha
  have h₀ := ne_of_mem_of_not_mem a hz |>.symm
  have h₁ := ne_of_mem_of_not_mem b hz |>.symm
  have h₂ := ne_of_mem_of_not_mem c hz |>.symm
  obtain ⟨h,e⟩ := mask_away hq h₀ h₁ h₂ i
  rw [← sq, full_away hq hc ha z h₀ h₁ h₂ i, h, mul_pow, e, one_mul, sq]

include hq hc ht in
theorem column_gap (hn : 4 ≤ S.card) (i : Fin 3) :
    let v := fullColumn S T i - outsideColumn S T i
    v ⬝ᵥ v ≤ 2 * deleteSize S.card := by
  intro v
  let d := cliqueVec S - cliqueVec (rest S T)
  have he : (U *ᵥ d) ⬝ᵥ (U *ᵥ d) + d ⬝ᵥ d ≤ 2 * deleteSize S.card := by
    rw [dotProduct_projU_mulVec hq, ← two_mul]
    exact mul_le_mul_of_nonneg_left (clique_gap ht hn) (by norm_num)
  refine le_trans ?_ he
  rw [dotProduct, dotProduct, dotProduct, ← sum_add_distrib]
  refine sum_le_sum fun z _ => ?_
  have miss (hz : z ∈ S) (ha : z ∉ rest S T) (hm : anchorMask T i z = 0) :
      v z * v z ≤ (U *ᵥ d) z * (U *ᵥ d) z + d z * d z := by
    have hcp : cliqueCp S ^ 2 ≤ 1 := sub_nonneg.mp (by
      rw [← dotProduct_extW_self hq hc ⟨z,hz⟩]
      exact Quartet.dotProduct_self_nonneg _)
    refine le_add_of_nonneg_of_le (mul_self_nonneg _) ?_
    dsimp only [v, d, Pi.sub_apply]
    rw [outsideColumn, hm, zero_mul, sub_zero, full_on_clique hq hc hz,
      projU_cliqueVec_on_clique hq hc hz, show cliqueVec (rest S T) z = 0 by simp [cliqueVec, ha],
      sub_zero, ← sq, mul_pow, ← sq]
    exact mul_le_of_le_one_left (sq_nonneg _) hcp
  obtain ⟨⟨a,b,c⟩,_⟩ := anchors_mem ht
  obtain ⟨h0,h1,h2⟩ := anchor_zero hq T i
  by_cases h₀ : z = T.1
  · subst z; exact miss a (by simp [mem_rest]) h0
  by_cases h₁ : z = T.2.1
  · subst z; exact miss b (by simp [mem_rest]) h1
  by_cases h₂ : z = T.2.2
  · subst z; exact miss c (by simp [mem_rest]) h2
  refine le_add_of_le_of_nonneg ?_ (mul_self_nonneg _)
  have hv : v z = pairSign T i z * (U *ᵥ d) z := by
    simp only [v, d, Pi.sub_apply, full_away hq hc (orderedTriples_subset ht) z h₀ h₁ h₂,
      outsideColumn, (mask_away hq h₀ h₁ h₂ i).1, mulVec_sub, mul_sub]
  rw [hv, ← sq, mul_pow, (mask_away hq h₀ h₁ h₂ i).2, one_mul, sq]

end

end Paley.Higher.SignedLines
