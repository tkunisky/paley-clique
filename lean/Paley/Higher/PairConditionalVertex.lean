/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.PairConditionalAdjacency

import Mathlib.Tactic

/-!
The interior residual for a pair of marked vertices.

Set the centered quartet weight to zero on collisions. Swapping the last
two points then identifies the conditional mean without any division by a
probability of distinctness.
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

def pairWeight (c : ℝ) (S : Finset (Option K)) (T : Option K × Option K × Option K)
    (x : Option K) :=
  if T ∈ orderedTriples S ∧ x ∈ rest S T then anchorV T x - c else 0

def cutD (c : ℝ) (S : Finset (Option K)) (T : Option K × Option K × Option K) (x : Option K) :=
  (anchorV T x - c) * cliqueVec (rest S T) x

def fullD (c : ℝ) (S : Finset (Option K)) (T : Option K × Option K × Option K) (x : Option K) :=
  pairWeight c S T x * cliqueVec S x

def conditionalD (c : ℝ) (S : Finset (Option K)) (i j x : Option K) :=
  𝔼 k ∈ S, fullD c S (i,j,k) x

def pairShift (c : ℝ) (S : Finset (Option K)) (T : Option K × Option K × Option K) :=
  𝔼 x ∈ rest S T, anchorV T x - c

def pairJ (c : ℝ) (S : Finset (Option K)) :=
  𝔼 t ∈ orderedTriples S, pairShift c S t ^ 2

def FaceBound (S : Finset (Option K)) :=
  ∀ t ∈ orderedTriples S, HasseRest S t

variable {c : ℝ} (habs : |c| ≤ 1) (hv : FaceBound S)

include habs hv in
theorem pairWeight_bound (T : Option K × Option K × Option K) (x : Option K) :
    |pairWeight c S T x| ≤ 3 := by
  unfold pairWeight
  split
  · next h =>
    refine (abs_sub _ _).trans ?_
    linarith [hv T h.1 x h.2]
  norm_num

include ht in
theorem cutD_eq (c : ℝ) (x : Option K) :
    cutD c S T x = pairWeight c S T x * cliqueVec (rest S T) x := by
  by_cases hx : x ∈ rest S T
  · rw [cutD, pairWeight, ite_eq_left ⟨ht,hx⟩]
  · simp [cutD, cliqueVec, hx]

include habs hv in
theorem pairWeight_norm (T : Option K × Option K × Option K) (v : Option K → ℝ) :
    (fun x => pairWeight c S T x * v x) ⬝ᵥ (fun x => pairWeight c S T x * v x) ≤
      9 * (v ⬝ᵥ v) := by
  unfold dotProduct
  rw [Finset.mul_sum]
  refine sum_le_sum fun x _ => ?_
  have h : pairWeight c S T x ^ 2 ≤ 9 := by
    have he := pairWeight_bound habs hv T x
    nlinarith [sq_abs (pairWeight c S T x), abs_nonneg (pairWeight c S T x)]
  rw [← sq, mul_pow, ← sq]
  exact mul_le_mul_of_nonneg_right h (sq_nonneg _)

include habs hv in
theorem fullD_bound (hs : S.Nonempty) (T : Option K × Option K × Option K) :
    fullD c S T ⬝ᵥ fullD c S T ≤ 9 := by
  refine (pairWeight_norm habs hv T (cliqueVec S)).trans ?_
  rw [dotProduct_cliqueVec_self hs, mul_one]

include ht habs hv in
theorem cutD_bound (hn : 4 ≤ S.card) : cutD c S T ⬝ᵥ cutD c S T ≤ 9 := by
  have h : (rest S T).Nonempty := card_pos.mp (by rw [card_rest ht]; omega)
  have he : cutD c S T = fun x => pairWeight c S T x * cliqueVec (rest S T) x :=
    funext (cutD_eq ht c)
  rw [he]
  refine (pairWeight_norm habs hv T _).trans ?_
  rw [dotProduct_cliqueVec_self h, mul_one]

include ht habs hv in
theorem cutD_gap (hn : 4 ≤ S.card) :
    (fullD c S T - cutD c S T) ⬝ᵥ (fullD c S T - cutD c S T) ≤ 9 * deleteSize S.card := by
  have he : fullD c S T - cutD c S T =
      fun x => pairWeight c S T x * (cliqueVec S - cliqueVec (rest S T)) x := by
    funext x
    rw [Pi.sub_apply, fullD, cutD_eq ht, Pi.sub_apply, mul_sub]
  rw [he]
  exact (pairWeight_norm habs hv T _).trans
    (mul_le_mul_of_nonneg_left (clique_gap ht hn) (by norm_num))

theorem pairWeight_swap (c : ℝ) (S : Finset (Option K)) (i j k x : Option K) :
    pairWeight c S (i,j,k) x = pairWeight c S (i,j,x) k := by
  have he : (i,j,k) ∈ orderedTriples S ∧ x ∈ rest S (i,j,k) ↔
      (i,j,x) ∈ orderedTriples S ∧ k ∈ rest S (i,j,x) := by
    simp only [orderedTriples, mem_filter, mem_product, mem_rest]
    grind
  have ha : anchorV (i,j,k) x = anchorV (i,j,x) k := by
    unfold anchorV quartetV
    congr 1
    exact sum_congr rfl fun z _ => mul_right_comm _ _ _
  simp only [pairWeight, he, ha]

theorem conditionalD_entry (c : ℝ) (S : Finset (Option K)) (i j x : Option K) :
    conditionalD c S i j x =
      (𝔼 k ∈ S, pairWeight c S (i,j,x) k) * cliqueVec S x := by
  simp only [conditionalD, fullD, pairWeight_swap c S i j _ x, ← expect_mul]

theorem conditionalD_form (c : ℝ) (S : Finset (Option K)) (i j : Option K)
    (v : Option K → ℝ) :
    (𝔼 k ∈ S, v ⬝ᵥ fullD c S (i,j,k)) = v ⬝ᵥ conditionalD c S i j := by
  simp only [dotProduct, expect_sum_comm, ← mul_expect, conditionalD]

include hq hc in
theorem conditionalD_orthogonal (c : ℝ) (i j : Option K) :
    conditionalD c S i j ⬝ᵥ pairResid S i j = 0 := by
  refine sum_eq_zero fun x _ => ?_
  by_cases hx : x ∈ S
  · simp [pairResid, pairProj, mulVec_diagonal, residualSign, extW_eq_zero_on_clique hq hc hx]
  · simp [conditionalD_entry, cliqueVec, hx]

theorem conditionalD_norm (c : ℝ) (S : Finset (Option K)) (i j : Option K) :
    conditionalD c S i j ⬝ᵥ conditionalD c S i j =
      𝔼 x ∈ S, (𝔼 k ∈ S, pairWeight c S (i,j,x) k)^2 := by
  rw [dotProduct, ← sum_subset (subset_univ S), expect_eq_sum_div_card, Finset.sum_div]
  · refine sum_congr rfl fun x hx => ?_
    rw [← sq, conditionalD_entry, mul_pow, cliqueVec, ite_eq_left hx, div_pow,
      Real.sq_sqrt (by positivity), one_pow, mul_one_div]
  · intro x _ hx
    simp [conditionalD_entry, cliqueVec, hx]

theorem pad_norm_le {α : Type*} {s t : Finset α} {f g : α → ℝ}
    (h : s ⊆ t) (hs : s.Nonempty) (hf : ∀ i ∈ t, i ∉ s → f i = 0)
    (he : ∀ i ∈ s, f i ^ 2 ≤ g i ^ 2) :
    (𝔼 i ∈ t, f i ^ 2) ≤ 𝔼 i ∈ s, g i ^ 2 := by
  rw [expect_eq_sum_div_card, expect_eq_sum_div_card, ← sum_subset h
    (fun i hi hn => by rw [hf i hi hn]; norm_num)]
  refine (div_le_div_of_nonneg_left (by positivity) (Nat.cast_pos.mpr hs.card_pos)
    (Nat.cast_le.mpr (card_le_card h))).trans ?_
  exact div_le_div_of_nonneg_right (sum_le_sum he) (by positivity)

include ht in
theorem pairWeight_average (c : ℝ) (hn : 4 ≤ S.card) :
    (𝔼 k ∈ S, pairWeight c S T k) =
      ((rest S T).card : ℝ) / S.card * pairShift c S T := by
  have hr : 0 < ((rest S T).card : ℝ) := Nat.cast_pos.mpr (rest_nonempty ht hn).card_pos
  rw [pairShift, expect_eq_sum_div_card, expect_eq_sum_div_card,
    ← sum_subset (rest_subset (S := S) (T := T)) (fun i _ hi => by simp [pairWeight,hi]),
    sum_congr rfl (fun i hi => show pairWeight c S T i = anchorV T i - c from
      ite_eq_left ⟨ht,hi⟩)]
  field_simp
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul]
  ring

theorem conditionalD_bound (c : ℝ) (hn : 4 ≤ S.card) :
    (𝔼 i ∈ S, 𝔼 j ∈ S, conditionalD c S i j ⬝ᵥ conditionalD c S i j) ≤ pairJ c S := by
  have hs : 0 < (S.card : ℝ) := Nat.cast_pos.mpr (by omega)
  simp_rw [conditionalD_norm]
  rw [marks_eq_expect S (fun i j x => (𝔼 k ∈ S, pairWeight c S (i,j,x) k)^2), pairJ]
  refine pad_norm_le orderedTriples_subset (anchors_ne (by omega)) ?_ ?_
  · intro t _ h
    simp [pairWeight, h]
  · intro t ht
    rw [pairWeight_average ht c hn, mul_pow]
    have h : ((rest S t).card : ℝ) / S.card ≤ 1 :=
      (div_le_one hs).mpr (Nat.cast_le.mpr (card_le_card rest_subset))
    exact mul_le_of_le_one_left (sq_nonneg _)
      (pow_le_one₀ (by positivity) h)

end

end Paley.Higher.SignedLines
