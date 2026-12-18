/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Tree.ExteriorMean
public import Paley.Quartet.Operators
public import Mathlib.Data.Finset.Powerset

import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Rank subtraction and the cubic term in the exterior mean

Finite-field identities for Lemmas 14.2 and 15.3 and Appendix C.1.
The fourth moment retains the actual sum of squared quartet values.
-/

public section

namespace Paley.Tree

open Finset Spectral Quartet
open scoped Matrix

section Gram

variable {α β : Type*}

private lemma sq_trace {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ) :
    ∑ i, ∑ j, (M i j) ^ 2 = (M * Mᵀ).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, sq]

private lemma gram_sq_flip [Fintype α] [Fintype β] (V : Matrix α β ℝ) :
    ∑ i, ∑ j, ((Vᵀ * V) i j) ^ 2 = ∑ i, ∑ j, ((V * Vᵀ) i j) ^ 2 := by
  rw [sq_trace, sq_trace, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.mul_assoc Vᵀ V, Matrix.trace_mul_comm Vᵀ]
  simp only [Matrix.mul_assoc]

/-- Move the trace to the smaller factor and keep just its diagonal in the squared norm. -/
theorem gram_frobenius_ge_trace_sq_div_rank [Fintype α] [Fintype β]
    (V : Matrix α β ℝ) (hr : 0 < Fintype.card α) :
    (∑ j, (Vᵀ * V) j j) ^ 2 / (Fintype.card α : ℝ) ≤
      ∑ i, ∑ j, ((Vᵀ * V) i j) ^ 2 := by
  have ht : ∑ j, (Vᵀ * V) j j = ∑ i, (V * Vᵀ) i i := Matrix.trace_mul_comm _ _
  rw [ht, gram_sq_flip, div_le_iff₀ (by positivity), mul_comm]
  have h := sum_mul_sq_le_sq_mul_sq univ (fun _ : α => (1 : ℝ))
    (fun i => (V * Vᵀ) i i)
  simp only [one_mul, one_pow, sum_const, card_univ, nsmul_eq_mul, mul_one] at h
  refine h.trans (mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => ?_) (by positivity))
  exact single_le_sum (f := fun j => ((V * Vᵀ) i j) ^ 2) (fun _ _ => sq_nonneg _) (mem_univ i)

private lemma sum_offDiag_pairs [DecidableEq α] (S : Finset α) (f : Finset α → ℝ) :
    ∑ p ∈ S.offDiag, f {p.1, p.2} = 2 * ∑ t ∈ S.powersetCard 2, f t := by
  have hm : ∀ p ∈ S.offDiag, ({p.1, p.2} : Finset α) ∈ S.powersetCard 2 := by
    intro p hp
    obtain ⟨ha, hb, hab⟩ := mem_offDiag.mp hp
    exact mem_powersetCard.mpr ⟨insert_subset ha (singleton_subset_iff.mpr hb), card_pair hab⟩
  rw [← sum_fiberwise_of_maps_to (g := fun p => {p.1, p.2}) hm, mul_sum]
  refine sum_congr rfl fun t ht => ?_
  obtain ⟨hs, hc⟩ := mem_powersetCard.mp ht
  obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp hc
  have ha := hs (mem_insert_self a {b})
  have hb := hs (mem_insert_of_mem (mem_singleton_self b))
  have hf : S.offDiag.filter (fun p => ({p.1, p.2} : Finset α) = {a, b}) =
      {(a, b), (b, a)} := by
    ext ⟨x, y⟩
    simp only [mem_filter, mem_offDiag, mem_insert, mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨_, _, hxy⟩, he⟩
      have hx : x ∈ ({a, b} : Finset α) := he ▸ mem_insert_self x {y}
      have hy : y ∈ ({a, b} : Finset α) := he ▸ mem_insert_of_mem (mem_singleton_self y)
      simp only [mem_insert, mem_singleton] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp_all
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨⟨ha, hb, hab⟩, rfl⟩
      · exact ⟨⟨hb, ha, hab.symm⟩, pair_comm _ _⟩
  rw [hf, sum_pair (by simp [hab] : (a, b) ≠ (b, a))]
  simp only [pair_comm b a, two_mul]

end Gram

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]
variable {S E : Finset (Option K)} {z u : Option K}

private lemma sq_sum_pairs {α : Type*} (A : Finset α) (f : α → ℝ) :
    (∑ a ∈ A, f a) ^ 2 = ∑ p ∈ A ×ˢ A, f p.1 * f p.2 := by
  rw [sq, sum_mul_sum, sum_product]

/-- The diagonal of the ordered pair sum cancels the centering on exterior rows. -/
theorem cliqueCorrH_sq_sub_inv_eq_offDiag (hq : Fintype.card K % 4 = 1)
    (hz : z ∉ S) (hu : u ∉ S) :
    cliqueCorrH K S z u ^ 2 - (S.card : ℝ)⁻¹ =
      ((S.card : ℝ)⁻¹) ^ 2 * ∑ p ∈ S.offDiag,
        (projConfR K z p.1 * projConfR K z p.2) * (projConfR K u p.1 * projConfR K u p.2) := by
  rw [cliqueCorrH, mul_pow, sq_sum_pairs, ← diag_union_offDiag,
    sum_union (disjoint_diag_offDiag _), sum_diag]
  have hd (a) (ha : a ∈ S) :
      projConfR K z a * projConfR K u a * (projConfR K z a * projConfR K u a) = 1 := by
    rw [← sq, mul_pow, projConfR_sq_eq_one_of_ne hq (ne_of_mem_of_not_mem ha hz).symm,
      projConfR_sq_eq_one_of_ne hq (ne_of_mem_of_not_mem ha hu).symm, one_mul]
  rw [sum_congr rfl hd, sum_const, nsmul_eq_mul, mul_one, mul_add, sq]
  have hc (x : ℝ) : x⁻¹ * x⁻¹ * x = x⁻¹ := by
    by_cases h : x = 0
    · simp [h]
    exact inv_mul_cancel_right₀ h _
  rw [hc, add_sub_cancel_left]
  congr 1
  exact sum_congr rfl fun _ _ => mul_mul_mul_comm _ _ _ _

/-- An exterior row has squared length one after normalization. -/
theorem cliqueCorrH_diag_ext (hq : Fintype.card K % 4 = 1) (hS : S.Nonempty)
    (hz : z ∉ S) : cliqueCorrH K S z z = 1 := by
  have h (a) (ha : a ∈ S) : projConfR K z a * projConfR K z a = 1 := by
    rw [← sq, projConfR_sq_eq_one_of_ne hq (ne_of_mem_of_not_mem ha hz).symm]
  rw [cliqueCorrH, sum_congr rfl h, sum_const, nsmul_eq_mul, mul_one,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hS.card_pos.ne')]

/-- The coordinates of the exterior Gram representation are indexed by unordered pairs. -/
@[expose] noncomputable def extPairMatrix (K : Type*) [Field K] [Fintype K] [DecidableEq K]
    (S E : Finset (Option K)) : Matrix ↥(S.powersetCard 2) ↥E ℝ :=
  Matrix.of fun t z => Real.sqrt 2 * (S.card : ℝ)⁻¹ * ∏ a ∈ t.val, projConfR K z.val a

theorem extPairMatrix_gram (hq : Fintype.card K % 4 = 1) (hE : Disjoint E S) (x y : E) :
    ((extPairMatrix K S E)ᵀ * extPairMatrix K S E) x y =
      cliqueCorrH K S x.val y.val ^ 2 - (S.card : ℝ)⁻¹ := by
  have he (v : E) : v.val ∉ S := disjoint_left.mp hE v.property
  rw [cliqueCorrH_sq_sub_inv_eq_offDiag hq (he x) (he y), Matrix.mul_apply]
  let f (t : Finset (Option K)) :=
    (∏ a ∈ t, projConfR K x.val a) * ∏ a ∈ t, projConfR K y.val a
  calc
    _ = ((S.card : ℝ)⁻¹) ^ 2 * (2 * ∑ t ∈ S.powersetCard 2, f t) := by
      rw [← sum_coe_sort _ f, mul_sum, mul_sum]
      refine sum_congr rfl fun t _ => ?_
      simp only [extPairMatrix, Matrix.transpose_apply, Matrix.of_apply, f]
      have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
      ring_nf
      rw [hs]
      ring
    _ = _ := by
      rw [← sum_offDiag_pairs]
      congr 1
      refine sum_congr rfl fun p hp => ?_
      have h := (mem_offDiag.mp hp).2.2
      simp only [f, prod_pair h]

/-- Rank subtraction on any exterior square, including the empty square. -/
theorem ext_h_centered_gram_lower_bound (hq : Fintype.card K % 4 = 1)
    (hn : 2 ≤ S.card) (hE : Disjoint E S) :
    2 * ((S.card : ℝ) - 1) * (E.card : ℝ) ^ 2 / (S.card : ℝ) ^ 3 ≤
      ∑ z ∈ E, ∑ u ∈ E, (cliqueCorrH K S z u ^ 2 - (S.card : ℝ)⁻¹) ^ 2 := by
  have hr : 0 < Fintype.card ↥(S.powersetCard 2) := by
    rw [Fintype.card_coe, card_powersetCard]
    exact Nat.choose_pos hn
  have h := gram_frobenius_ge_trace_sq_div_rank (extPairMatrix K S E) hr
  have hS : S.Nonempty := card_pos.mp (by omega)
  have hd (x : E) : cliqueCorrH K S x.val x.val = 1 :=
    cliqueCorrH_diag_ext hq hS (disjoint_left.mp hE x.property)
  simp_rw [extPairMatrix_gram hq hE, hd, one_pow, sum_const, card_univ, nsmul_eq_mul,
    Fintype.card_coe] at h
  simp_rw [← sum_coe_sort E]
  have hr' := sum_offDiag_pairs S (fun _ => 1)
  simp only [sum_const, nsmul_eq_mul, mul_one, offDiag_card, ← Nat.mul_sub_one,
    Nat.cast_mul, Nat.cast_sub (show 1 ≤ S.card by omega), Nat.cast_one] at hr'
  have hn' : 1 < (S.card : ℝ) := by exact_mod_cast (show 1 < S.card by omega)
  have hn0 : (0 : ℝ) < S.card := by linarith
  have hnm : (S.card : ℝ) - 1 ≠ 0 := by linarith
  rw [show ((S.powersetCard 2).card : ℝ) = S.card * ((S.card : ℝ) - 1) / 2 by
    linarith only [hr']] at h
  refine le_trans (le_of_eq ?_) h
  field_simp

private lemma sum_one_exception {α : Type*} {A : Finset α} {a : α}
    (ha : a ∈ A) (f : α → ℝ) (v : ℝ) (hf : ∀ x ∈ A, x ≠ a → f x = v) :
    ∑ x ∈ A, f x = f a + ((A.card : ℝ) - 1) * v := by
  classical
  rw [← add_sum_erase _ _ ha, sum_congr rfl (show ∀ x ∈ A.erase a, f x = v from
    fun x hx => hf x (mem_erase.mp hx).2 (mem_erase.mp hx).1), sum_const, nsmul_eq_mul,
    card_erase_of_mem ha, Nat.cast_sub (card_pos.mpr ⟨a, ha⟩), Nat.cast_one]

private lemma sum_two_exceptions {α : Type*} {A : Finset α} {a b : α}
    (ha : a ∈ A) (hb : b ∈ A) (hab : a ≠ b) (f : α → ℝ) (v : ℝ)
    (hf : ∀ x ∈ A, x ≠ a → x ≠ b → f x = v) :
    ∑ x ∈ A, f x = f a + f b + ((A.card : ℝ) - 2) * v := by
  classical
  rw [← add_sum_erase _ _ ha, sum_one_exception (mem_erase.mpr ⟨hab.symm, hb⟩) f v
    (fun x hx => hf x (mem_erase.mp hx).2 (mem_erase.mp hx).1), card_erase_of_mem ha,
    Nat.cast_sub (card_pos.mpr ⟨a, ha⟩), Nat.cast_one]
  ring

/-- The missing diagonal entry costs one unit on a clique row. -/
theorem cliqueCorrH_diag_mem (hq : Fintype.card K % 4 = 1) (hz : z ∈ S) :
    cliqueCorrH K S z z = ((S.card : ℝ) - 1) / S.card := by
  rw [cliqueCorrH, sum_one_exception hz _ 1, projConfR_diag hq]
  · ring
  · intro a _ ha
    rw [← sq, projConfR_sq_eq_one_of_ne hq ha.symm]

theorem cliqueCorrH_offDiag_mem (hq : Fintype.card K % 4 = 1)
    (hc : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → projConfR K a b = 1)
    (hz : z ∈ S) (hu : u ∈ S) (hzu : z ≠ u) :
    cliqueCorrH K S z u = ((S.card : ℝ) - 2) / S.card := by
  rw [cliqueCorrH, sum_two_exceptions hz hu hzu _ 1, projConfR_diag hq, projConfR_diag hq]
  · ring
  · intro a ha haz hau
    rw [hc z hz a ha haz.symm, hc u hu a ha hau.symm, one_mul]

/-- Exact contribution of the clique square, including its diagonal. -/
theorem clique_h_centered_sum_eq (hq : Fintype.card K % 4 = 1)
    (hc : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → projConfR K a b = 1) :
    let n := (S.card : ℝ)
    ∑ z ∈ S, ∑ u ∈ S, (cliqueCorrH K S z u ^ 2 - n⁻¹) ^ 2 =
      n * (((n - 1) / n) ^ 2 - n⁻¹) ^ 2 + n * (n - 1) * (((n - 2) / n) ^ 2 - n⁻¹) ^ 2 := by
  intro n
  rw [mul_assoc n (n - 1), ← mul_add]
  change _ = (S.card : ℝ) * _
  rw [← nsmul_eq_mul, ← sum_const]
  refine sum_congr rfl fun x hx => ?_
  rw [sum_one_exception hx _ ((((n - 2) / n) ^ 2 - n⁻¹) ^ 2), cliqueCorrH_diag_mem hq hx]
  · intro y hy hyx
    rw [cliqueCorrH_offDiag_mem hq hc hx hy hyx.symm]

section Moments

private lemma correlation_squares {α β : Type*} [Fintype β] (A : Finset α)
    (f : α → β → ℝ) :
    ∑ z, ∑ u, (∑ a ∈ A, f a z * f a u) ^ 2 =
      ∑ a ∈ A, ∑ b ∈ A, (∑ z, f a z * f b z) ^ 2 := by
  have h := gram_sq_flip (Matrix.of fun (a : A) (z : β) => f a.val z)
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply] at h
  simp_rw [← sum_coe_sort A]
  exact h

/-- The full second moment is exactly `q²/n`. -/
theorem sum_all_h_sq (hq : Fintype.card K % 4 = 1) (S : Finset (Option K)) :
    ∑ z, ∑ u, cliqueCorrH K S z u ^ 2 = (Fintype.card K : ℝ) ^ 2 / S.card := by
  have h (z u : Option K) : cliqueCorrH K S z u = (S.card : ℝ)⁻¹ *
      ∑ a ∈ S, projConfR K a z * projConfR K a u := by
    simp only [cliqueCorrH, projConfR_symm hq z, projConfR_symm hq u]
  simp_rw [h, mul_pow, ← mul_sum]
  rw [correlation_squares S (fun a z => projConfR K a z)]
  have hr (a) (ha : a ∈ S) :
      ∑ b ∈ S, (∑ z, projConfR K a z * projConfR K b z) ^ 2 =
        (Fintype.card K : ℝ) ^ 2 := by
    simp_rw [sum_projConfR_mul hq, ite_pow, zero_pow (by decide : (2 : ℕ) ≠ 0)]
    exact sum_ite_eq_of_mem _ _ _ ha
  rw [sum_congr rfl hr, sum_const, nsmul_eq_mul]
  by_cases hn : (S.card : ℝ) = 0
  · simp [hn]
  field_simp

private noncomputable def rawQuartetSq (a b c d : Option K) : ℝ :=
  (∑ z, projConfR K a z * projConfR K b z * projConfR K c z * projConfR K d z) ^ 2

private lemma raw_fourth (hq : Fintype.card K % 4 = 1) (S : Finset (Option K)) :
    ∑ z, ∑ u, cliqueCorrH K S z u ^ 4 =
      ((S.card : ℝ)⁻¹) ^ 4 *
        ∑ a ∈ S, ∑ b ∈ S, ∑ c ∈ S, ∑ d ∈ S, rawQuartetSq a b c d := by
  let f (p : Option K × Option K) (z : Option K) := projConfR K p.1 z * projConfR K p.2 z
  have h (z u : Option K) :
      cliqueCorrH K S z u ^ 4 = ((S.card : ℝ)⁻¹) ^ 4 *
        (∑ p ∈ S ×ˢ S, f p z * f p u) ^ 2 := by
    rw [cliqueCorrH, mul_pow, show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_sum_pairs]
    congr 2
    refine sum_congr rfl fun p _ => ?_
    simp only [f, projConfR_symm hq z, projConfR_symm hq u]
    ring
  simp_rw [h, ← mul_sum]
  rw [correlation_squares _ f]
  simp only [sum_product, f, rawQuartetSq, mul_assoc]

private lemma raw_pair (hq : Fintype.card K % 4 = 1) (a b c : Option K) :
    rawQuartetSq a a b c =
      ((if b = c then (Fintype.card K : ℝ) else 0) - projConfR K b a * projConfR K c a) ^ 2 := by
  rw [rawQuartetSq, ← sum_projConfR_mul hq b c, ← sum_erase_eq_sub (mem_univ a),
    ← add_sum_erase _ _ (mem_univ a), projConfR_diag hq, zero_mul, zero_mul, zero_mul, zero_add]
  congr 1
  refine sum_congr rfl fun z hz => ?_
  rw [← sq, projConfR_sq_eq_one_of_ne hq (mem_erase.mp hz).1.symm, one_mul]

private lemma raw_one_pair (hq : Fintype.card K % 4 = 1) {a b c : Option K}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : rawQuartetSq a a b c = 1 := by
  rw [raw_pair hq, ite_eq_right hbc, zero_sub, neg_sq, mul_pow,
    projConfR_sq_eq_one_of_ne hq hab.symm, projConfR_sq_eq_one_of_ne hq hac.symm, one_mul]

private lemma raw_swap (a b c d : Option K) :
    rawQuartetSq a b c d = rawQuartetSq a c b d := by
  simp only [rawQuartetSq, mul_right_comm (projConfR K a _) (projConfR K b _) (projConfR K c _)]

private lemma raw_swap_first (a b c d : Option K) :
    rawQuartetSq a b c d = rawQuartetSq b a c d := by
  simp only [rawQuartetSq, mul_comm (projConfR K a _) (projConfR K b _)]

private lemma raw_swap_last (a b c d : Option K) :
    rawQuartetSq a b c d = rawQuartetSq a b d c := by
  unfold rawQuartetSq
  congr 1
  exact sum_congr rfl fun _ _ => mul_right_comm _ _ _

private noncomputable def repeats (a b c d : Option K) : ℝ :=
  if a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d then 0 else rawQuartetSq a b c d

private lemma repeats_triple (hq : Fintype.card K % 4 = 1) {a : Option K} (ha : a ∈ S) :
    ∑ d ∈ S, repeats a a a d = (Fintype.card K : ℝ) ^ 2 := by
  rw [sum_one_exception ha _ 0]
  · simp [repeats, raw_pair hq, projConfR_diag hq]
  · intro d _ hd
    simp [repeats, raw_pair hq, projConfR_diag hq, hd.symm]

private lemma repeats_pair (hq : Fintype.card K % 4 = 1) {a b : Option K}
    (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b) :
    ∑ d ∈ S, repeats a a b d = ((Fintype.card K : ℝ) - 1) ^ 2 + ((S.card : ℝ) - 2) := by
  rw [sum_two_exceptions ha hb hab _ 1]
  · simp only [repeats, ne_eq, not_true_eq_false, false_and, ↓reduceIte, raw_pair hq,
      ite_eq_right hab.symm, projConfR_diag hq, mul_zero, sub_zero, zero_pow (by decide : 2 ≠ 0),
      zero_add, ← sq, projConfR_sq_eq_one_of_ne hq hab.symm, mul_one]
  · intro d _ hda hdb
    simpa [repeats] using raw_one_pair hq hab hda.symm hdb.symm

-- When the first three columns are distinct there are exactly three collisions, each worth one.
private lemma repeats_distinct (hq : Fintype.card K % 4 = 1) {a b c : Option K}
    (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∑ d ∈ S, repeats a b c d = 3 := by
  have h (d : Option K) : repeats a b c d =
      (if a = d then 1 else 0) + (if b = d then 1 else 0) + (if c = d then 1 else 0) := by
    by_cases hda : a = d
    · subst d
      simp only [repeats, ne_eq, not_true_eq_false, false_and, and_false, ↓reduceIte,
        ite_eq_right hab.symm, ite_eq_right hac.symm, add_zero]
      rw [raw_swap_last, raw_swap, raw_one_pair hq hab hac hbc]
    by_cases hdb : b = d
    · subst d
      simp only [repeats, ne_eq, not_true_eq_false, false_and, and_false, ↓reduceIte,
        ite_eq_right hab, ite_eq_right hbc.symm, zero_add, add_zero]
      rw [raw_swap_last, raw_swap_first, raw_swap, raw_one_pair hq hab.symm hbc hac]
    by_cases hdc : c = d
    · subst d
      simp only [repeats, ne_eq, not_true_eq_false, and_false, ↓reduceIte,
        ite_eq_right hac, ite_eq_right hbc, zero_add]
      rw [raw_swap, raw_swap_first, raw_swap_last, raw_swap, raw_one_pair hq hac.symm hbc.symm hab]
    simp [repeats, hab, hac, hda, hbc, hdb, hdc]
  simp_rw [h, sum_add_distrib]
  rw [sum_ite_eq_of_mem _ _ _ ha, sum_ite_eq_of_mem _ _ _ hb, sum_ite_eq_of_mem _ _ _ hc]
  norm_num

private lemma sum_repeats (hq : Fintype.card K % 4 = 1) (S : Finset (Option K)) :
    let n := (S.card : ℝ)
    let q := (Fintype.card K : ℝ)
    ∑ a ∈ S, ∑ b ∈ S, ∑ c ∈ S, ∑ d ∈ S, repeats a b c d =
      3 * n * (n - 1) * (q - 1) ^ 2 + n * q ^ 2 + 6 * n * (n - 1) * (n - 2) := by
  intro n q
  let v := (q - 1) ^ 2 + (n - 2)
  have hne (a b) (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b) :
      ∑ c ∈ S, ∑ d ∈ S, repeats a b c d = v + v + (n - 2) * 3 := by
    rw [sum_two_exceptions ha hb hab _ 3 (fun c hc hca hcb =>
      repeats_distinct hq ha hb hc hab hca.symm hcb.symm)]
    have h₁ : ∑ d ∈ S, repeats a b a d = v := by
      simpa [repeats, raw_swap a b a] using repeats_pair hq ha hb hab
    have h₂ : ∑ d ∈ S, repeats a b b d = v := by
      simpa [repeats, raw_swap_first a b, raw_swap b a b] using repeats_pair hq hb ha hab.symm
    rw [h₁, h₂]
  have row (a) (ha : a ∈ S) :
      ∑ b ∈ S, ∑ c ∈ S, ∑ d ∈ S, repeats a b c d =
        q ^ 2 + (n - 1) * v + (n - 1) * (v + v + (n - 2) * 3) := by
    rw [sum_one_exception ha _ _ (fun b hb hba => hne a b ha hb hba.symm),
      sum_one_exception ha _ v (fun c hc hca => repeats_pair hq ha hc hca.symm),
      repeats_triple hq ha]
  rw [sum_congr rfl row, sum_const, nsmul_eq_mul]
  dsimp only [v, n]
  ring

private lemma raw_split (S : Finset (Option K)) :
    ∑ a ∈ S, ∑ b ∈ S, ∑ c ∈ S, ∑ d ∈ S, rawQuartetSq a b c d =
      (Fintype.card K : ℝ) *
        (∑ t ∈ orderedQuadruples S, quartetV K t.1 t.2.1 t.2.2.1 t.2.2.2 ^ 2) +
      ∑ a ∈ S, ∑ b ∈ S, ∑ c ∈ S, ∑ d ∈ S, repeats a b c d := by
  rw [orderedQuadruples, sum_filter, mul_sum]
  simp only [sum_product, ← sum_add_distrib]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun c _ =>
    sum_congr rfl fun d _ => ?_
  unfold repeats
  split
  · have hq0 : (0 : ℝ) < Fintype.card K := by positivity
    rw [add_zero, quartetV, mul_pow, div_pow, Real.sq_sqrt hq0.le, rawQuartetSq]
    field_simp
  · rw [mul_zero, zero_add]

/-- Exact fourth moment, with the three pairings and six single-pair patterns separated. -/
theorem sum_all_h_pow_four (hq : Fintype.card K % 4 = 1) (S : Finset (Option K)) :
    let n := (S.card : ℝ)
    let q := (Fintype.card K : ℝ)
    ∑ z, ∑ u, cliqueCorrH K S z u ^ 4 =
      1 / n ^ 4 * (q * (∑ t ∈ orderedQuadruples S, quartetV K t.1 t.2.1 t.2.2.1 t.2.2.2 ^ 2) +
        3 * n * (n - 1) * (q - 1) ^ 2 + n * q ^ 2 + 6 * n * (n - 1) * (n - 2)) := by
  dsimp only
  rw [raw_fourth hq, raw_split, sum_repeats hq, inv_pow, one_div]
  simp only [add_assoc]

/-- The exact centered fourth moment as a function of the distinct quartet values. -/
@[expose] noncomputable def centeredFourthTotal (K : Type*) [Field K] [Fintype K] [DecidableEq K]
    (S : Finset (Option K)) : ℝ :=
  let n := (S.card : ℝ)
  let q := (Fintype.card K : ℝ)
  1 / n ^ 4 * (q * (∑ t ∈ orderedQuadruples S, quartetV K t.1 t.2.1 t.2.2.1 t.2.2.2 ^ 2) +
    3 * n * (n - 1) * (q - 1) ^ 2 + n * q ^ 2 + 6 * n * (n - 1) * (n - 2)) -
    2 * q ^ 2 / n ^ 2 + (q + 1) ^ 2 / n ^ 2

/-- Centering subtracts twice the second moment divided by `n` and adds `(q+1)²/n²`. -/
theorem sum_all_h_centered_sq_eq (hq : Fintype.card K % 4 = 1) (S : Finset (Option K)) :
    ∑ z, ∑ u, (cliqueCorrH K S z u ^ 2 - (S.card : ℝ)⁻¹) ^ 2 = centeredFourthTotal K S := by
  have h (x y : ℝ) : (x ^ 2 - y) ^ 2 = x ^ 4 - 2 * y * x ^ 2 + y ^ 2 := by ring
  simp_rw [h, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, card_univ,
    Fintype.card_option, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  rw [sum_all_h_pow_four hq, sum_all_h_sq hq, centeredFourthTotal]
  ring

end Moments

section Subtraction

/-- Finite remainder after subtracting the clique square and the Gram lower bound on `E²`. -/
@[expose] noncomputable def extCubicRemainder (K : Type*) [Field K] [Fintype K] [DecidableEq K]
    (S E : Finset (Option K)) : ℝ :=
  let n := (S.card : ℝ)
  centeredFourthTotal K S -
    (n * (((n - 1) / n) ^ 2 - n⁻¹) ^ 2 + n * (n - 1) * (((n - 2) / n) ^ 2 - n⁻¹) ^ 2) -
    2 * (n - 1) * (E.card : ℝ) ^ 2 / n ^ 3

/-- Subtract both disjoint squares. The remaining pairs include both mixed blocks. -/
theorem ext_cubic_remainder_bound (hq : Fintype.card K % 4 = 1) (hn : 2 ≤ S.card)
    (hc : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → projConfR K a b = 1) (hE : Disjoint E S) :
    ∑ p ∈ ((E ×ˢ E) ∪ (S ×ˢ S))ᶜ,
      (cliqueCorrH K S p.1 p.2 ^ 2 - (S.card : ℝ)⁻¹) ^ 2 ≤ extCubicRemainder K S E := by
  have hd : Disjoint (E ×ˢ E) (S ×ˢ S) := disjoint_left.mpr fun _ he hs =>
    disjoint_left.mp hE (mem_product.mp he).1 (mem_product.mp hs).1
  let f (p : Option K × Option K) := (cliqueCorrH K S p.1 p.2 ^ 2 - (S.card : ℝ)⁻¹) ^ 2
  have h := sum_add_sum_compl ((E ×ˢ E) ∪ (S ×ˢ S)) f
  rw [sum_union hd, sum_product, sum_product, ← univ_product_univ, sum_product] at h
  dsimp only [f] at h
  rw [sum_all_h_centered_sq_eq hq, clique_h_centered_sum_eq hq hc] at h
  unfold extCubicRemainder
  linarith only [h, ext_h_centered_gram_lower_bound hq hn hE]

/-- A clique column omits precisely its own sign from the row sum. -/
theorem cliqueCorrH_mixed (hq : Fintype.card K % 4 = 1)
    (hc : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → projConfR K a b = 1) (hu : u ∈ S) (z : Option K) :
    cliqueCorrH K S z u = (cliqueSignSum K S z - projConfR K z u) / S.card := by
  rw [cliqueCorrH, ← add_sum_erase _ _ hu, projConfR_diag hq, mul_zero, zero_add,
    cliqueSignSum, ← sum_erase_eq_sub hu, div_eq_inv_mul]
  congr 1
  refine sum_congr rfl fun a ha => ?_
  rw [hc u hu a (mem_erase.mp ha).2 (mem_erase.mp ha).1.symm, mul_one]

/-- One mixed block, expressed entirely in terms of the signs and row sums. -/
@[expose] noncomputable def mixedCenteredSum (K : Type*) [Field K] [Fintype K] [DecidableEq K]
    (S : Finset (Option K)) : ℝ :=
  ∑ z ∈ Sᶜ, ∑ u ∈ S,
    (((cliqueSignSum K S z - projConfR K z u) / S.card) ^ 2 - (S.card : ℝ)⁻¹) ^ 2

/-- Exact exterior square in Appendix C.1, retaining the contributions of both mixed blocks. -/
theorem ext_h_centered_sum_eq (hq : Fintype.card K % 4 = 1)
    (hc : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → projConfR K a b = 1) :
    ∑ z ∈ Sᶜ, ∑ u ∈ Sᶜ, (cliqueCorrH K S z u ^ 2 - (S.card : ℝ)⁻¹) ^ 2 =
      extCubicRemainder K S ∅ - 2 * mixedCenteredSum K S := by
  let f (z u : Option K) := (cliqueCorrH K S z u ^ 2 - (S.card : ℝ)⁻¹) ^ 2
  have hm : ∑ z ∈ Sᶜ, ∑ u ∈ S, f z u = mixedCenteredSum K S := by
    refine sum_congr rfl fun z _ => sum_congr rfl fun u hu => ?_
    dsimp only [f]
    rw [cliqueCorrH_mixed hq hc hu]
  have hm' : ∑ z ∈ S, ∑ u ∈ Sᶜ, f z u = mixedCenteredSum K S := by
    rw [sum_comm, ← hm]
    refine sum_congr rfl fun z _ => sum_congr rfl fun u _ => ?_
    simp only [f, cliqueCorrH, mul_comm (projConfR K u _) (projConfR K z _)]
  have h := sum_add_sum_compl S (fun z => ∑ u, f z u)
  have row (z) : ∑ u, f z u = (∑ u ∈ S, f z u) + ∑ u ∈ Sᶜ, f z u :=
    (sum_add_sum_compl S (f z)).symm
  conv_lhs at h => simp only [row, sum_add_distrib, hm, hm']
  dsimp only [f] at h
  rw [sum_all_h_centered_sq_eq hq, clique_h_centered_sum_eq hq hc] at h
  simp only [extCubicRemainder, card_empty, Nat.cast_zero, zero_pow (by decide : 2 ≠ 0),
    mul_zero, zero_div, sub_zero]
  linarith only [h]

/-- Appendix C.1 for the part of the exterior square outside any chosen small-bias square. -/
theorem ext_h_subtraction (hq : Fintype.card K % 4 = 1) (hn : 2 ≤ S.card)
    (hc : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → projConfR K a b = 1) (hE : Disjoint E S) :
    ∑ p ∈ (Sᶜ ×ˢ Sᶜ) \ (E ×ˢ E), (cliqueCorrH K S p.1 p.2 ^ 2 - (S.card : ℝ)⁻¹) ^ 2 ≤
      extCubicRemainder K S E - 2 * mixedCenteredSum K S := by
  have he : E ⊆ Sᶜ := fun _ hx => mem_compl.mpr (disjoint_left.mp hE hx)
  have h := sum_sdiff (f := fun p : Option K × Option K =>
    (cliqueCorrH K S p.1 p.2 ^ 2 - (S.card : ℝ)⁻¹) ^ 2) (product_subset_product he he)
  rw [sum_product, sum_product, ext_h_centered_sum_eq hq hc] at h
  simp only [extCubicRemainder, card_empty, Nat.cast_zero, zero_pow (by decide : 2 ≠ 0),
    mul_zero, zero_div, sub_zero] at h ⊢
  linarith only [h, ext_h_centered_gram_lower_bound hq hn hE]

end Subtraction

section Cubic

variable {R : Finset (Option K)}

/-- Contribution of the rows in `R` to the normalized cubic term in the exterior mean. -/
@[expose] noncomputable def extCubicTerm (K : Type*) [Field K] [Fintype K] [DecidableEq K]
    (S R : Finset (Option K)) : ℝ :=
  (∑ z ∈ R, cliqueSignSum K S z ^ 2 *
    ∑ u, projConfR K z u * cliqueCorrH K S z u ^ 3) /
      (4 * (Fintype.card K : ℝ) * S.card * Real.sqrt (Fintype.card K : ℝ))

/-- Normalized fourth moment of the biases on a set of rows. -/
@[expose] noncomputable def extBiasMoment (K : Type*) [Field K] [Fintype K] [DecidableEq K]
    (S R : Finset (Option K)) : ℝ :=
  (∑ z ∈ R, cliqueSignSum K S z ^ 4) / ((Fintype.card K : ℝ) * (S.card : ℝ) ^ 3)

private lemma cubic_normalize {x w b q n : ℝ} (hq : 0 < q) (hn : 0 < n)
    (h : x ^ 2 ≤ w * (q / n * b)) :
    |x / (4 * q * n * Real.sqrt q)| ≤ Real.sqrt (w / (q * n ^ 3) * (b / q)) / 4 := by
  rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 4)]
  apply Real.le_sqrt_of_sq_le
  rw [mul_pow, sq_abs, div_pow, mul_pow, Real.sq_sqrt hq.le]
  calc
    _ ≤ w * (q / n * b) / ((4 * q * n) ^ 2 * q) * 4 ^ 2 := by gcongr
    _ = _ := by field_simp

/-- The row estimate in the proof of Lemma 15.3, with no restriction on the row biases. -/
theorem ext_cubic_bound (hq : Fintype.card K % 4 = 1) (hS : S.Nonempty) (hR : Disjoint R S) :
    |extCubicTerm K S R| ≤ Real.sqrt (extBiasMoment K S R *
      ((∑ z ∈ R, ∑ u, (cliqueCorrH K S z u ^ 2 - (S.card : ℝ)⁻¹) ^ 2) /
        (Fintype.card K : ℝ))) / 4 := by
  apply cubic_normalize (by positivity) (by exact_mod_cast hS.card_pos)
  have h := sum_mul_sq_le_sq_mul_sq R (fun z => cliqueSignSum K S z ^ 2)
    (fun z => ∑ u, projConfR K z u * cliqueCorrH K S z u ^ 3)
  simp only [← pow_mul, show 2 * 2 = 4 by rfl] at h
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (sum_nonneg fun _ _ => by positivity))
  rw [mul_sum]
  refine sum_le_sum fun z hz => (cliqueCorrH_cubic_cauchy_schwarz hq hS
    (disjoint_left.mp hR hz)).trans ?_
  simp only [one_div]
  exact mul_le_mul_of_nonneg_left (sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _)
    (by positivity)

private lemma bias_nonneg (S R : Finset (Option K)) : 0 ≤ extBiasMoment K S R := by
  unfold extBiasMoment
  positivity

/-- For large-bias rows one may subtract both the small-bias square and the clique square. -/
theorem ext_cubic_subtraction (hq : Fintype.card K % 4 = 1) (hn : 2 ≤ S.card)
    (hc : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → projConfR K a b = 1) (hE : Disjoint E S)
    (hR : Disjoint R S) (hRE : Disjoint R E) :
    |extCubicTerm K S R| ≤ Real.sqrt (extBiasMoment K S R *
      (extCubicRemainder K S E / (Fintype.card K : ℝ))) / 4 := by
  have hs : R ×ˢ univ ⊆ ((E ×ˢ E) ∪ (S ×ˢ S))ᶜ := by
    intro p hp
    have hz := (mem_product.mp hp).1
    refine mem_compl.mpr fun h => ?_
    rcases mem_union.mp h with he | hs
    · exact disjoint_left.mp hRE hz (mem_product.mp he).1
    · exact disjoint_left.mp hR hz (mem_product.mp hs).1
  have ht := (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => sq_nonneg _)).trans
    (ext_cubic_remainder_bound hq hn hc hE)
  rw [sum_product] at ht
  refine (ext_cubic_bound hq (card_pos.mp (by omega)) hR).trans ?_
  have := bias_nonneg S R
  gcongr

/-- The rows with `|g| ≤ δn` contribute at most `δ²` to the normalized bias moment. -/
theorem ext_bias_moment_small (hq : Fintype.card K % 4 = 1) {δ : ℝ}
    (he : ∀ z ∈ E, |cliqueSignSum K S z| ≤ δ * S.card) : extBiasMoment K S E ≤ δ ^ 2 := by
  have h : ∑ z ∈ E, cliqueSignSum K S z ^ 4 ≤
      δ ^ 2 * ((Fintype.card K : ℝ) * (S.card : ℝ) ^ 3) := by
    calc
      _ ≤ ∑ z ∈ E, (δ * S.card) ^ 2 * cliqueSignSum K S z ^ 2 := by
        refine sum_le_sum fun z hz => ?_
        have hb := pow_le_pow_left₀ (abs_nonneg _) (he z hz) 2
        rw [sq_abs] at hb
        rw [show (4 : ℕ) = 2 + 2 by rfl, pow_add]
        exact mul_le_mul_of_nonneg_right hb (sq_nonneg _)
      _ ≤ (δ * S.card) ^ 2 * ∑ z, cliqueSignSum K S z ^ 2 := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _)
          (sq_nonneg _)
      _ = _ := by
        unfold cliqueSignSum
        rw [projConfR_indicator_energy hq]
        ring
  unfold extBiasMoment
  by_cases hS : S.card = 0
  · simpa [hS] using sq_nonneg δ
  exact (div_le_iff₀ (by positivity)).mpr h

private lemma mixed_row (hq : Fintype.card K % 4 = 1) (hS : S.Nonempty) (hz : z ∉ S) :
    let g := cliqueSignSum K S z
    let n := (S.card : ℝ)
    ∑ u ∈ S, (((g - projConfR K z u) / n) ^ 2 - n⁻¹) ^ 2 =
      ((n - 4) * g ^ 4 + (10 * n - 2 * n ^ 2 - 4) * g ^ 2 + n * (n - 1) ^ 2) / n ^ 4 := by
  intro g n
  have hn : 0 < n := Nat.cast_pos.mpr hS.card_pos
  have h (u) (hu : u ∈ S) :
      (((g - projConfR K z u) / n) ^ 2 - n⁻¹) ^ 2 =
        ((g ^ 2 + 1 - n) ^ 2 + 4 * g ^ 2 -
          4 * g * (g ^ 2 + 1 - n) * projConfR K z u) / n ^ 4 := by
    have hu' := projConfR_sq_eq_one_of_ne hq (ne_of_mem_of_not_mem hu hz).symm
    rw [div_pow, sub_sq g, hu']
    field_simp
    ring_nf
    rw [hu']
    ring
  rw [sum_congr rfl h, ← sum_div, sum_sub_distrib, sum_const, nsmul_eq_mul, ← mul_sum]
  dsimp only [g, n, cliqueSignSum]
  ring

/-- Closed form for a mixed block. Its leading term is `q` times the exterior bias moment. -/
theorem mixedCenteredSum_eq (hq : Fintype.card K % 4 = 1) (hS : S.Nonempty)
    (hc : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → projConfR K a b = 1) :
    let n := (S.card : ℝ)
    let q := (Fintype.card K : ℝ)
    mixedCenteredSum K S =
      (1 - 4 / n) * q * extBiasMoment K S Sᶜ +
        ((10 * n - 2 * n ^ 2 - 4) * (q * n - n * (n - 1) ^ 2) +
          (q + 1 - n) * n * (n - 1) ^ 2) / n ^ 4 := by
  intro n q
  have hn : 0 < n := Nat.cast_pos.mpr hS.card_pos
  have hq' : 0 < q := by unfold q; positivity
  have hg (x) (hx : x ∈ S) : cliqueSignSum K S x = n - 1 := by
    rw [cliqueSignSum, sum_one_exception hx _ 1 (fun a ha hax => hc x hx a ha hax.symm),
      projConfR_diag hq, zero_add, mul_one]
  have h₂ : ∑ z ∈ Sᶜ, cliqueSignSum K S z ^ 2 = q * n - n * (n - 1) ^ 2 := by
    have h := sum_add_sum_compl S (fun z => cliqueSignSum K S z ^ 2)
    rw [sum_congr rfl (show ∀ x ∈ S, cliqueSignSum K S x ^ 2 = (n - 1) ^ 2 from
      fun x hx => by rw [hg x hx]), sum_const, nsmul_eq_mul] at h
    rw [eq_sub_iff_add_eq, add_comm, h]
    exact projConfR_indicator_energy hq S
  have hcard : ((Sᶜ).card : ℝ) = q + 1 - n := by
    rw [card_compl, Nat.cast_sub (card_le_univ S), Fintype.card_option, Nat.cast_add, Nat.cast_one]
  unfold mixedCenteredSum
  rw [sum_congr rfl (fun z hz => mixed_row hq hS (mem_compl.mp hz))]
  rw [← sum_div, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, h₂, sum_const,
    nsmul_eq_mul, hcard, extBiasMoment]
  dsimp only [n, q] at *
  field_simp
  ring

/-- At most `q/(n δ²)` rows have absolute bias at least `δ`. -/
theorem ext_large_bias_card (hq : Fintype.card K % 4 = 1) (hS : S.Nonempty) {δ : ℝ}
    (hδ : 0 < δ) (hR : ∀ z ∈ R, δ * S.card ≤ |cliqueSignSum K S z|) :
    (R.card : ℝ) ≤ (Fintype.card K : ℝ) / (S.card * δ ^ 2) := by
  have hn : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
  rw [le_div_iff₀ (by positivity), ← mul_le_mul_iff_left₀ hn]
  calc
    _ = ∑ _z ∈ R, (δ * S.card) ^ 2 := by rw [sum_const, nsmul_eq_mul]; ring
    _ ≤ ∑ z ∈ R, cliqueSignSum K S z ^ 2 := by
      refine sum_le_sum fun z hz => ?_
      simpa only [sq_abs] using pow_le_pow_left₀ (by positivity) (hR z hz) 2
    _ ≤ ∑ z, cliqueSignSum K S z ^ 2 := sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
    _ = _ := by
      unfold cliqueSignSum
      rw [projConfR_indicator_energy hq]

/-- Finite cubic estimate for Lemma 15.3. The small rows use the whole fourth moment.
The other rows use only the remainder. -/
theorem ext_cubic_split (hq : Fintype.card K % 4 = 1) (hn : 2 ≤ S.card)
    (hc : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → projConfR K a b = 1) (hE : Disjoint E S)
    {δ : ℝ} (hδ : 0 ≤ δ) (he : ∀ z ∈ E, |cliqueSignSum K S z| ≤ δ * S.card) :
    |extCubicTerm K S Sᶜ| ≤ δ * Real.sqrt (centeredFourthTotal K S / (Fintype.card K : ℝ)) / 4 +
      Real.sqrt (extBiasMoment K S Sᶜ *
        (extCubicRemainder K S E / (Fintype.card K : ℝ))) / 4 := by
  have hs : E ⊆ Sᶜ := fun _ hx => mem_compl.mpr (disjoint_left.mp hE hx)
  have hsplit : extCubicTerm K S Sᶜ = extCubicTerm K S E + extCubicTerm K S (Sᶜ \ E) := by
    unfold extCubicTerm
    rw [← add_div, add_comm, sum_sdiff hs]
  rw [hsplit]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (ext_cubic_bound hq (card_pos.mp (by omega)) hE).trans ?_
    rw [← Real.sqrt_sq hδ, ← Real.sqrt_mul (sq_nonneg _), ← sum_all_h_centered_sq_eq hq]
    have ht := ext_bias_moment_small hq he
    have hsum : ∑ z ∈ E, ∑ u, (cliqueCorrH K S z u ^ 2 - (S.card : ℝ)⁻¹) ^ 2 ≤
        ∑ z, ∑ u, (cliqueCorrH K S z u ^ 2 - (S.card : ℝ)⁻¹) ^ 2 :=
      sum_le_univ_sum_of_nonneg fun _ => sum_nonneg fun _ _ => sq_nonneg _
    have := bias_nonneg S E
    gcongr
  · have hr : Disjoint (Sᶜ \ E) S :=
      disjoint_left.mpr fun _ hz => mem_compl.mp (mem_sdiff.mp hz).1
    have hd : Disjoint (Sᶜ \ E) E := disjoint_left.mpr fun _ hz => (mem_sdiff.mp hz).2
    refine (ext_cubic_subtraction hq hn hc hE hr hd).trans ?_
    have hb : 0 ≤ extCubicRemainder K S E :=
      (sum_nonneg fun _ _ => sq_nonneg _).trans (ext_cubic_remainder_bound hq hn hc hE)
    unfold extBiasMoment
    gcongr
    exact sdiff_subset

private lemma cubic_constant (H B : ℝ) (hH : 0 ≤ H) :
    let c : ℝ := 5 / 8
    Real.sqrt (H * B) / 4 ≤ 38 / 100 * Real.sqrt (H / c) +
      Real.sqrt (H * max (B - (4 - c ^ 2)) 0) / 4 := by
  intro c
  let b := 4 - c ^ 2
  let e := max (B - b) 0
  have hb : 0 ≤ b := by norm_num [b, c]
  have he : 0 ≤ e := le_max_right _ _
  have h : Real.sqrt (H * B) ≤ Real.sqrt (H * b) + Real.sqrt (H * e) := by
    apply (Real.sqrt_le_iff).mpr
    refine ⟨by positivity, ?_⟩
    have hbe : B ≤ b + e := by linarith only [show B - b ≤ e from le_max_left _ _]
    refine (mul_le_mul_of_nonneg_left hbe hH).trans ?_
    rw [add_sq, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), mul_add]
    linarith only [show 0 ≤ 2 * Real.sqrt (H * b) * Real.sqrt (H * e) by positivity]
  refine (div_le_div_of_nonneg_right h (by norm_num : (0 : ℝ) ≤ 4)).trans ?_
  rw [add_div]
  refine add_le_add_left ?_ _
  rw [show H * b = (c * b) * (H / c) by dsimp [c]; ring,
    Real.sqrt_mul (by dsimp [c]; positivity), mul_div_right_comm]
  exact mul_le_mul_of_nonneg_right exmean_const_lt_038.le (Real.sqrt_nonneg _)

/-- Cubic term of Lemma 14.2 at `c = 5/8`, with explicit finite errors.
The last term vanishes whenever the normalized remainder is at most `4 - c²`.
Here `H/c` is the finite bias ratio. -/
theorem ext_cubic_split_038 (hq : Fintype.card K % 4 = 1) (hn : 2 ≤ S.card)
    (hc : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → projConfR K a b = 1) (hE : Disjoint E S)
    {δ : ℝ} (hδ : 0 ≤ δ) (he : ∀ z ∈ E, |cliqueSignSum K S z| ≤ δ * S.card) :
    let c : ℝ := 5 / 8
    let q := (Fintype.card K : ℝ)
    let H := extBiasMoment K S Sᶜ
    |extCubicTerm K S Sᶜ| ≤ δ * Real.sqrt (centeredFourthTotal K S / q) / 4 +
      (38 / 100 * Real.sqrt (H / c) +
        Real.sqrt (H * max (extCubicRemainder K S E / q - (4 - c ^ 2)) 0) / 4) := by
  exact (ext_cubic_split hq hn hc hE hδ he).trans
    (add_le_add le_rfl (cubic_constant _ _ (bias_nonneg S Sᶜ)))

end Cubic

end Paley.Tree

end
