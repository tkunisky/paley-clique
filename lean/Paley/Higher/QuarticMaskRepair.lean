/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.QuarticEndpoints

import Mathlib.Tactic

/-!
Restoring the middle mask costs at most three times the clique level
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

local notation "n" => (S.card : ℝ)
local notation "yq" => ((1 : ℝ) / Real.sqrt (Fintype.card K : ℝ))

open SignedLines

open PairCert.Row15 Rows7To12ModelComparisonsPush

open Rows9And11And12OutlierSectorBridge

include hq in
theorem middle_le (m x y : Option K → ℝ) (hm : ∀ z, m z ^ 2 ≤ 1) :
    |middle m x y| ≤ Real.sqrt (x ⬝ᵥ x) * Real.sqrt (y ⬝ᵥ y) := by
  refine (abs_dotProduct_le_sqrt _ _).trans ?_
  rw [dotProduct_projU_mulVec hq]
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  apply Real.sqrt_le_sqrt
  conv_rhs => rw [← dotProduct_projU_mulVec hq]
  refine sum_le_sum fun z _ => ?_
  rw [← sq, Pi.mul_apply, mul_pow, ← sq]
  exact mul_le_of_le_one_left (sq_nonneg _) (hm z)

include hq in
theorem anchor_small (t : Option K × Option K × Option K) (d : Fin 3) (z : Option K) :
    anchorMask t d z ^ 2 ≤ 1 := by
  by_cases h : z ≠ t.1 ∧ z ≠ t.2.1 ∧ z ≠ t.2.2
  · rw [(mask_away hq h.1 h.2.1 h.2.2 d).1, (mask_away hq h.1 h.2.1 h.2.2 d).2]
  have e : anchorMask t d z = 0 := by
    push Not at h
    by_cases e : z = t.1
    · rw [e, (anchor_zero hq t d).1]
    by_cases f : z = t.2.1
    · rw [f, (anchor_zero hq t d).2.1]
    rw [h e f, (anchor_zero hq t d).2.2]
  rw [e]
  norm_num

include hq hc ht in
theorem entry_bound (a : Fin 3) (z : Option K) :
    |(U *ᵥ fullColumn S T a) z| ≤ 1 := by
  let v := U *ᵥ fullColumn S T a
  have hs : S.Nonempty := ⟨_,(anchors_mem ht).1.1⟩
  have h : v z * v z ≤ v ⬝ᵥ v :=
    single_le_sum (f := fun t => v t * v t) (fun _ _ => mul_self_nonneg _) (mem_univ z)
  have e : v ⬝ᵥ v = 1 := by
    unfold v
    rw [dotProduct_projU_mulVec hq, full_norm hq hc hs
      (orderedTriples_subset ht)]
  rw [e, ← sq] at h
  simpa using h

include hq hc ht in
theorem mark_cost (a b : Fin 3) (hab : a ≠ b) (k : Fin 3) :
    |(U *ᵥ fullColumn S T a) (marked T k) * (U *ᵥ fullColumn S T b) (marked T k)| ≤
      1 / Real.sqrt S.card := by
  rw [abs_mul]
  by_cases h : a = k
  · subst k
    rw [own_mark hq hc ht b a hab.symm, abs_of_nonneg (by positivity : 0 ≤ 1 / Real.sqrt n)]
    exact mul_le_of_le_one_left (by positivity) (entry_bound hq hc ht a _)
  · rw [own_mark hq hc ht a k h, abs_of_nonneg (by positivity : 0 ≤ 1 / Real.sqrt n)]
    exact mul_le_of_le_one_right (by positivity) (entry_bound hq hc ht b _)

include hq hc ht in
theorem middle_change (a b d : Fin 3) (hab : a ≠ b) :
    |middle (filled S T d) (fullColumn S T a) (fullColumn S T b) -
      middle (anchorMask T d) (fullColumn S T a) (fullColumn S T b)| ≤
      3 * (1 / Real.sqrt S.card) := by
  let s := univ.image (marked T)
  let x := U *ᵥ fullColumn S T a
  let y := U *ᵥ fullColumn S T b
  let f (z : Option K) := x z * (filled S T d z * y z) - x z * (anchorMask T d z * y z)
  have h0 (z : Option K) (_ : z ∈ univ) (hz : z ∉ s) : f z = 0 := by
    have h (k : Fin 3) : z ≠ marked T k := fun he => hz (mem_image.mpr ⟨k,mem_univ _,he.symm⟩)
    unfold f
    rw [filled_away hq hc ht d z (h 0) (h 1) (h 2), sub_self]
  have hb (z : Option K) (hz : z ∈ s) : |f z| ≤ 1 / Real.sqrt S.card := by
    obtain ⟨k,_,rfl⟩ := mem_image.mp hz
    have h : marked T k ∈ S ∧ anchorMask T d (marked T k) = 0 := by
      obtain ⟨⟨x,y,z⟩,_⟩ := anchors_mem ht
      obtain ⟨h0,h1,h2⟩ := anchor_zero hq T d
      fin_cases k
      · exact ⟨x,h0⟩
      · exact ⟨y,h1⟩
      · exact ⟨z,h2⟩
    simp only [f, filled, ite_eq_left h.1, one_mul, h.2, zero_mul, mul_zero, sub_zero]
    exact mark_cost hq hc ht a b hab k
  have hc₃ : (s.card : ℝ) ≤ 3 := by
    exact_mod_cast (card_image_le.trans (by simp : (univ : Finset (Fin 3)).card ≤ 3) :
      s.card ≤ 3)
  rw [middle, middle, dotProduct, dotProduct, ← sum_sub_distrib]
  change |∑ z, f z| ≤ _
  rw [← sum_subset (subset_univ s) h0]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ _ hb).trans ?_)
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right hc₃ (by positivity)

end

end Paley.Higher.ResidualTree
