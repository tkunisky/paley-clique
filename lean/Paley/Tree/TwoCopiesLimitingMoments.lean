/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Tree.TwoCopiesState
public import Paley.Higher.ExteriorLastCross
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Two weights on a finite clique and their limiting moments

We use the independent marks of the exterior mean calculation in Section 14 throughout.
We keep all columns of the clique indicator and center the quartet by removing its clique
rows. On four distinct clique points this changes the centered vertex by exactly 3/√q.
All finite averages below include coincidences. The limiting law is specified by convergence
of row statistics in this convention, with no prescribed values for their limits.

Lemma 14.2 uses a lower bound for the linear term.
The exact expansion retains the clique contribution and the slack in the exterior contraction.
The second column only needs a lower semicontinuity inequality in the limit. Its uniform
bound follows by expanding the squared input norm as a fourth moment of row correlations.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

noncomputable section

namespace Paley.Tree

open Finset Matrix Filter MeasureTheory Spectral Higher Quartet
open scoped Topology BigOperators

namespace TwoCopies

section Rows

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] (S : Finset (Option K))

local notation "C" => projConfR K
local notation "q" => (Fintype.card K : ℝ)
local notation "n" => (S.card : ℝ)

/-- The coefficient before deleting the diagonal. -/
def scale := n / Real.sqrt q

/-- The centered face, extended symmetrically to repeated points. -/
def face (i j k a : Option K) : ℝ :=
  (∑ z ∈ Sᶜ, C z i * C z j * C z k * C z a) / Real.sqrt q

/-- The interior vertex. -/
def vertex (i j k a : Option K) := cliqueCp S + face S i j k a

/-- Conditional mean of the centered vertex given the three marks. -/
def mean (i j k : Option K) := 𝔼 a ∈ S, face S i j k a

/-- Independent uniform marks. -/
def marks (f : Option K → Option K → Option K → ℝ) :=
  𝔼 i ∈ S, 𝔼 j ∈ S, 𝔼 k ∈ S, f i j k

/-- First moment. -/
def first := marks S (mean S)

/-- Second moment of the conditional mean. -/
def second := marks S fun i j k => mean S i j k ^ 2

/-- Agreement of the three exterior signs. -/
def mask (i j k z : Option K) :=
  (1 + C z i * C z j + C z i * C z k + C z j * C z k) / 4

/-- Vertex after undoing the switch at an exterior row. -/
def outside (i j k z : Option K) :=
  C z i * C z j * C z k *
    ((∑ u, C z u * (C u i * C u j * C u k)) / Real.sqrt q)

/-- First exterior column, using the original signs for both columns. -/
def weight (i j k z : Option K) := mask i j k z * extW S z

/-- The second input column is the centered vertex times the clique indicator. -/
def input (i j k : Option K) := face S i j k * cliqueVec S

/-- Second exterior column. -/
def weight' (i j k z : Option K) :=
  mask i j k z * (projU K *ᵥ input S i j k) z

/-- Interior row statistic. -/
def innerRows (f : ℝ → ℝ → ℝ) :=
  marks S fun i j k => 𝔼 a ∈ S, f (vertex S i j k a) (mean S i j k)

/-- Exterior row statistic. The sum over rows has no probability normalization. -/
def outerRows (f : ℝ → ℝ → ℝ → ℝ) :=
  marks S fun i j k => ∑ z ∈ Sᶜ, f (outside i j k z) (weight S i j k z) (weight' S i j k z)

variable {S} (hq : Fintype.card K % 4 = 1)
  (hc : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → projConfR K a b = 1)

include hq in
theorem outside_eq (i j k z : Option K) :
    outside i j k z = C z i * C z j * C z k * quartetV K i j k z := by
  unfold outside quartetV
  rw [div_eq_inv_mul, one_div]
  congr 2
  refine sum_congr rfl fun u _ => ?_
  rw [projConfR_symm hq i u, projConfR_symm hq j u, projConfR_symm hq k u]
  ring

include hq hc in
theorem vertex_eq {i j k a : Option K}
    (hi : i ∈ S) (hj : j ∈ S.erase i) (hk : k ∈ (S.erase i).erase j)
    (ha : a ∈ ((S.erase i).erase j).erase k) :
    vertex S i j k a = quartetV K i j k a + 3 / Real.sqrt q := by
  let f := fun z => C z i * C z j * C z k * C z a
  have h : ∑ z ∈ S, f z = n - 4 := by
    have h₁ := mem_of_mem_erase hj
    have h₂ := mem_of_mem_erase (mem_of_mem_erase hk)
    have h₃ := mem_of_mem_erase (mem_of_mem_erase (mem_of_mem_erase ha))
    rw [← add_sum_erase _ _ hi, ← add_sum_erase _ _ hj, ← add_sum_erase _ _ hk,
      ← add_sum_erase _ _ ha]
    have he : ∀ z ∈ (((S.erase i).erase j).erase k).erase a, f z = 1 := by
      intro z hz
      obtain ⟨hza, hz⟩ := mem_erase.mp hz
      obtain ⟨hzk, hz⟩ := mem_erase.mp hz
      obtain ⟨hzj, hz⟩ := mem_erase.mp hz
      obtain ⟨hzi, hz⟩ := mem_erase.mp hz
      simp only [f, hc z hz i hi hzi, hc z hz j h₁ hzj, hc z hz k h₂ hzk,
        hc z hz a h₃ hza, one_mul]
    rw [sum_congr rfl he, sum_const, nsmul_eq_mul, card_erase_of_mem ha,
      card_erase_of_mem hk, card_erase_of_mem hj, card_erase_of_mem hi]
    have hn := card_pos.mpr (show (((S.erase i).erase j).erase k).Nonempty from ⟨a, ha⟩)
    rw [card_erase_of_mem hk, card_erase_of_mem hj, card_erase_of_mem hi] at hn
    simp only [f, projConfR_diag hq, zero_mul, mul_zero, zero_add, mul_one,
      Nat.cast_sub (by omega : 1 ≤ S.card - 1 - 1 - 1),
      Nat.cast_sub (by omega : 1 ≤ S.card - 1 - 1),
      Nat.cast_sub (by omega : 1 ≤ S.card - 1), Nat.cast_sub (by omega : 1 ≤ S.card),
      Nat.cast_one]
    ring
  have hv : quartetV K i j k a = (∑ z, f z) / Real.sqrt q := by
    rw [quartetV, one_div, div_eq_inv_mul]
    congr 1
    refine sum_congr rfl fun z _ => ?_
    simp only [f, projConfR_symm hq i z, projConfR_symm hq j z, projConfR_symm hq k z,
      projConfR_symm hq a z]
  rw [hv, ← sum_add_sum_compl S, h, vertex, face, cliqueCp]
  dsimp only [f]
  ring

include hq in
private lemma sign_sq {i z : Option K} (hi : i ∈ S) (hz : z ∈ Sᶜ) : C z i ^ 2 = 1 :=
  projConfR_sq_eq_one_of_ne hq (ne_of_mem_of_not_mem hi (mem_compl.mp hz)).symm

include hq in
theorem mask_sq {i j k z : Option K} (hi : i ∈ S) (hj : j ∈ S)
    (hk : k ∈ S) (hz : z ∈ Sᶜ) : mask i j k z ^ 2 = mask i j k z := by
  unfold mask
  ring_nf
  rw [sign_sq hq hi hz, sign_sq hq hj hz, sign_sq hq hk hz]
  ring

theorem interior_first :
    innerRows S (fun t _ => t - cliqueCp S) = first S := by
  simp only [innerRows, vertex, add_sub_cancel_left, first]
  rfl

theorem interior_mean (hS : S.Nonempty) :
    innerRows S (fun _ m => m) = first S := by
  simp only [innerRows, expect_const hS, first]

theorem interior_second :
    innerRows S (fun t m => m * (t - cliqueCp S)) = second S := by
  simp only [innerRows, vertex, add_sub_cancel_left, ← mul_expect, second, mean, sq]

theorem interior_square (hS : S.Nonempty) :
    innerRows S (fun _ m => m ^ 2) = second S := by
  simp only [innerRows, expect_const hS, second]

end Rows

section Columns

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] {S : Finset (Option K)}
  (hq : Fintype.card K % 4 = 1)
  (hc : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → projConfR K a b = 1)

local notation "C" => projConfR K
local notation "q" => (Fintype.card K : ℝ)
local notation "n" => (S.card : ℝ)

omit [Field K] [DecidableEq K] in
theorem scale_eq : scale S = cliqueCp S + 1 / Real.sqrt q := by
  unfold scale cliqueCp
  ring

private lemma action (x : Option K → ℝ) (z : Option K) :
    (projU K *ᵥ (x * cliqueVec S)) z =
      (∑ a ∈ S, C z a * x a) / (Real.sqrt q * Real.sqrt n) := by
  rw [Matrix.mulVec, dotProduct, ← sum_subset (subset_univ S)
    (by intro a _ ha; simp [cliqueVec, ha]), sum_div]
  refine sum_congr rfl fun a ha => ?_
  simp only [projU, Matrix.smul_apply, smul_eq_mul, Pi.mul_apply, cliqueVec, ite_eq_left ha]
  ring

theorem residual {z : Option K} (hz : z ∈ Sᶜ) :
    extW S z = cliqueSignSum K S z / (Real.sqrt q * Real.sqrt n) := by
  have h := action (S := S) 1 z
  simp only [one_mul, Pi.one_apply, mul_one] at h
  simp only [extW, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, h, cliqueVec,
    ite_eq_right (mem_compl.mp hz), mul_zero, sub_zero, cliqueSignSum]

include hq hc in
/-- Exact interior action on both columns, including the missing diagonal. -/
theorem interior_action {a : Option K} (ha : a ∈ S) (i j k : Option K) :
    cliqueVec S a = 1 / Real.sqrt n ∧ extW S a = 0 ∧
    (projU K *ᵥ cliqueVec S) a = cliqueCp S * cliqueVec S a ∧
    (projU K *ᵥ input S i j k) a =
      (scale S * mean S i j k - face S i j k a / Real.sqrt q) * cliqueVec S a := by
  refine ⟨ite_eq_left ha, extW_eq_zero_on_clique hq hc ha, projU_cliqueVec_on_clique hq hc ha, ?_⟩
  have hn : 0 < n := Nat.cast_pos.mpr (card_pos.mpr ⟨a, ha⟩)
  have hp : 0 < q := by positivity
  rw [input, action, ← add_sum_erase _ _ ha, projConfR_diag hq, zero_mul, zero_add]
  have e : ∀ b ∈ S.erase a, C a b * face S i j k b = face S i j k b :=
    fun b hb => by rw [hc a ha b (mem_erase.mp hb).2 (mem_erase.mp hb).1.symm, one_mul]
  rw [sum_congr rfl e, sum_erase_eq_sub ha, scale, mean, expect_eq_sum_div_card, cliqueVec,
    ite_eq_left ha]
  field_simp

/-- Off the clique both inputs vanish and the last two columns are masked images. -/
theorem exterior_action {z : Option K} (hz : z ∈ Sᶜ) (i j k : Option K) :
    cliqueVec S z = 0 ∧ input S i j k z = 0 ∧
    extW S z = (projU K *ᵥ cliqueVec S) z ∧
    weight S i j k z = mask i j k z * cliqueSignSum K S z / (Real.sqrt q * Real.sqrt n) ∧
    weight' S i j k z = mask i j k z * (∑ a ∈ S, C z a * face S i j k a) /
      (Real.sqrt q * Real.sqrt n) := by
  have h : cliqueVec S z = 0 := ite_eq_right (mem_compl.mp hz)
  refine ⟨h, by rw [input, Pi.mul_apply, h, mul_zero], ?_, ?_, ?_⟩
  · rw [extW, Pi.sub_apply, Pi.smul_apply, h, smul_zero, sub_zero]
  · rw [weight, residual hz, mul_div_assoc]
  · rw [weight', input, action, mul_div_assoc]

private def row (S : Finset (Option K)) (a z : Option K) :=
  Real.sqrt S.card * extW S z * projU K z a

include hq hc in
private lemma row_sum {a : Option K} (ha : a ∈ S) :
    ∑ z ∈ Sᶜ, row S a z = 1 - cliqueCp S ^ 2 := by
  have hn : 0 < n := Nat.cast_pos.mpr (card_pos.mpr ⟨a, ha⟩)
  calc
    _ = Real.sqrt n * (projU K *ᵥ extW S) a := by
      rw [Matrix.mulVec, dotProduct, ← sum_subset (subset_univ Sᶜ) (by
        intro z _ hz
        rw [extW_eq_zero_on_clique hq hc (by simpa using hz), mul_zero]), mul_sum]
      refine sum_congr rfl fun z _ => ?_
      rw [row, projU, Matrix.smul_apply, Matrix.smul_apply, projConfR_symm hq z a]
      simp only [smul_eq_mul]
      ring
    _ = _ := by
      rw [projU_mulVec_extW hq, Pi.sub_apply, Pi.smul_apply, Pi.smul_apply,
        extW_eq_zero_on_clique hq hc ha, smul_zero, sub_zero, smul_eq_mul, cliqueVec,
        ite_eq_left ha]
      field_simp

private lemma face_mean (S : Finset (Option K)) (i j k : Option K) :
    mean S i j k = (∑ z ∈ Sᶜ, C z i * C z j * C z k * cliqueSignSum K S z) /
      Real.sqrt q / S.card := by
  rw [mean, expect_eq_sum_div_card]
  simp only [face, ← sum_div, cliqueSignSum, mul_sum]
  rw [sum_comm]

private lemma row_pair (hS : S.Nonempty) (i j a : Option K) :
    ∑ z ∈ Sᶜ, C z i * C z j * row S a z = scale S * mean S i j a := by
  have hn : 0 < n := Nat.cast_pos.mpr hS.card_pos
  have hp : 0 < q := by positivity
  rw [face_mean, scale, sum_div, sum_div, mul_sum]
  refine sum_congr rfl fun z hz => ?_
  rw [row, residual hz, projU, Matrix.smul_apply, smul_eq_mul]
  field_simp

include hq hc in
private lemma row_mask (hS : S.Nonempty) (i j k : Option K) {a : Option K} (ha : a ∈ S) :
    ∑ z ∈ Sᶜ, mask i j k z * row S a z =
      (1 - cliqueCp S ^ 2 + scale S * mean S i j a + scale S * mean S i k a +
        scale S * mean S j k a) / 4 := by
  simp only [mask, div_mul_eq_mul_div, add_mul, one_mul, ← sum_div, sum_add_distrib,
    row_sum hq hc ha, row_pair hS]

private lemma pair_action (hS : S.Nonempty) (i j k : Option K) (x : Option K → ℝ)
    (hi : i ∈ S) (hj : j ∈ S) (hk : k ∈ S) (hp : Fintype.card K % 4 = 1) :
    (∑ z ∈ Sᶜ, weight S i j k z * (mask i j k z * (projU K *ᵥ (x * cliqueVec S)) z)) =
      𝔼 a ∈ S, (∑ z ∈ Sᶜ, mask i j k z * row S a z) * x a := by
  have hn : 0 < n := Nat.cast_pos.mpr hS.card_pos
  have hq' : 0 < q := by positivity
  simp only [expect_eq_sum_div_card, sum_mul]
  rw [sum_comm (s := S), sum_div]
  refine sum_congr rfl fun z hz => ?_
  rw [weight, mul_mul_mul_comm, ← sq, mask_sq hp hi hj hk hz, action, sum_div,
    mul_sum, mul_sum, sum_div]
  refine sum_congr rfl fun a _ => ?_
  rw [row, projU, Matrix.smul_apply, smul_eq_mul]
  field_simp
  rw [Real.sq_sqrt hn.le]

theorem bias_eq (hS : S.Nonempty) :
    extBiasMoment K S Sᶜ = scale S * first S := by
  unfold first marks
  simp only [face_mean, ← expect_div, expect_sum_comm, ← expect_mul, ← mul_expect]
  simp only [expect_eq_sum_div_card, extBiasMoment, scale, cliqueSignSum]
  rw [sum_div, sum_div, sum_div, mul_sum]
  refine sum_congr rfl fun z _ => ?_
  have hp : 0 < q := by positivity
  have hn : 0 < n := Nat.cast_pos.mpr hS.card_pos
  field_simp
  rw [Real.sq_sqrt hp.le]

private lemma face_swap (i j k a : Option K) :
    face S i j k a = face S i j a k := by
  unfold face
  congr 1
  exact sum_congr rfl fun z _ => by ring

private lemma face_rotate (i j k a : Option K) :
    face S i j k a = face S j k i a := by
  unfold face
  congr 1
  exact sum_congr rfl fun z _ => by ring

private lemma face_middle (i j k a : Option K) :
    face S i j k a = face S i k j a := by
  unfold face
  congr 1
  exact sum_congr rfl fun z _ => by ring

private lemma average_pairs (f : ℝ → ℝ) :
    (marks S fun i j k => 𝔼 a ∈ S,
      ((1 - cliqueCp S ^ 2 + scale S * mean S i j a + scale S * mean S i k a +
        scale S * mean S j k a) / 4) * f (face S i j k a)) =
    (1 - cliqueCp S ^ 2) / 4 * (marks S fun i j k => 𝔼 a ∈ S, f (face S i j k a)) +
      3 * scale S / 4 *
        (marks S fun i j k => mean S i j k * 𝔼 a ∈ S, f (face S i j k a)) := by
  let g := fun i j k => 𝔼 a ∈ S, mean S i j a * f (face S i j k a)
  have h₁ : marks S g =
      marks S fun i j k => mean S i j k * 𝔼 a ∈ S, f (face S i j k a) := by
    unfold marks g
    refine expect_congr rfl fun i _ => expect_congr rfl fun j _ => ?_
    rw [expect_comm]
    refine expect_congr rfl fun a _ => ?_
    dsimp only
    rw [mul_expect]
    exact expect_congr rfl fun k _ => by rw [face_swap]
  have h₂ : (marks S fun i j k => 𝔼 a ∈ S, mean S i k a * f (face S i j k a)) = marks S g := by
    unfold marks g
    refine expect_congr rfl fun i _ => ?_
    rw [expect_comm]
    exact expect_congr rfl fun k _ => expect_congr rfl fun j _ =>
      expect_congr rfl fun a _ => by rw [face_middle]
  have h₃ : (marks S fun i j k => 𝔼 a ∈ S, mean S j k a * f (face S i j k a)) = marks S g := by
    unfold marks g
    rw [expect_comm]
    refine expect_congr rfl fun j _ => ?_
    rw [expect_comm]
    exact expect_congr rfl fun k _ => expect_congr rfl fun i _ =>
      expect_congr rfl fun a _ => by rw [face_rotate]
  unfold marks g at *
  simp only [div_mul_eq_mul_div, add_mul, mul_assoc, ← expect_div, expect_add_distrib,
    ← mul_expect]
  rw [h₂, h₃, h₁]
  ring

include hq hc in
private lemma masked (hS : S.Nonempty) (f : ℝ → ℝ) :
    (marks S fun i j k => ∑ z ∈ Sᶜ, weight S i j k z *
      (mask i j k z * (projU K *ᵥ ((fun a => f (face S i j k a)) * cliqueVec S)) z)) =
    (1 - cliqueCp S ^ 2) / 4 * (marks S fun i j k => 𝔼 a ∈ S, f (face S i j k a)) +
      3 * scale S / 4 *
        (marks S fun i j k => mean S i j k * 𝔼 a ∈ S, f (face S i j k a)) := by
  rw [← average_pairs]
  refine expect_congr rfl fun i hi => expect_congr rfl fun j hj => expect_congr rfl fun k hk => ?_
  dsimp only
  rw [pair_action hS i j k _ hi hj hk hq]
  exact expect_congr rfl fun a ha => by rw [row_mask hq hc hS i j k ha]

include hq hc in
/-- Exact mass. Replacing the scale by the clique row sum costs 3d/(4√q). -/
theorem exterior_mass (hS : S.Nonempty) :
    outerRows S (fun _ w _ => w ^ 2) = (1 - cliqueCp S ^ 2 + 3 * scale S * first S) / 4 := by
  have h := masked hq hc hS (fun _ => 1)
  have e : (fun _ : Option K => (1 : ℝ)) = 1 := rfl
  simp only [expect_const hS, mul_one] at h
  simp only [e, one_mul] at h
  have h₁ : marks S (fun _ _ _ => 1) = 1 := by simp only [marks, expect_const hS]
  rw [h₁, mul_one] at h
  unfold outerRows first
  refine Eq.trans ?_ (h.trans (by ring))
  refine expect_congr rfl fun i _ => expect_congr rfl fun j _ => expect_congr rfl fun k _ =>
    sum_congr rfl fun z hz => ?_
  dsimp only
  rw [sq, weight, (exterior_action hz i j k).2.2.1]

include hq hc in
/-- Exact cross moment. Each pair of marks leaves a square of a conditional mean. -/
theorem exterior_cross (hS : S.Nonempty) :
    outerRows S (fun _ w w' => w * w') =
      (1 - cliqueCp S ^ 2) * first S / 4 + 3 * scale S * second S / 4 := by
  have h := masked hq hc hS id
  simp only [id_eq] at h
  refine h.trans ?_
  simp only [second, sq]
  change (1 - cliqueCp S * cliqueCp S) / 4 * first S +
    3 * scale S / 4 * (marks S fun i j k => mean S i j k * mean S i j k) = _
  ring

end Columns

section Cubic

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] {S : Finset (Option K)}
  (hq : Fintype.card K % 4 = 1)

local notation "C" => projConfR K
local notation "q" => (Fintype.card K : ℝ)
local notation "n" => (S.card : ℝ)

include hq in
private lemma expand_mask {z i j k : Option K} (hz : z ∈ Sᶜ)
    (hi : i ∈ S) (hj : j ∈ S) (hk : k ∈ S) (u : Option K) :
    mask i j k z * (C z i * C z j * C z k) * (C u i * C u j * C u k) =
      ((C z i * C u i) * (C z j * C u j) * (C z k * C u k) +
        (C z i * C u i) * C u j * C u k + C u i * (C z j * C u j) * C u k +
        C u i * C u j * (C z k * C u k)) / 4 := by
  unfold mask
  ring_nf
  rw [sign_sq hq hi hz, sign_sq hq hj hz, sign_sq hq hk hz]
  ring

include hq in
private lemma average_mask {z : Option K} (hz : z ∈ Sᶜ) (u : Option K) :
    (marks S fun i j k =>
      mask i j k z * (C z i * C z j * C z k) * (C u i * C u j * C u k)) =
    (cliqueCorrH K S z u ^ 3 + 3 * cliqueCorrH K S z u * (cliqueSignSum K S u / n) ^ 2) / 4 := by
  refine Eq.trans (b := marks S fun i j k =>
      ((C z i * C u i) * (C z j * C u j) * (C z k * C u k) +
        (C z i * C u i) * C u j * C u k + C u i * (C z j * C u j) * C u k +
        C u i * C u j * (C z k * C u k)) / 4) ?_ ?_
  · exact expect_congr rfl fun i hi => expect_congr rfl fun j hj =>
      expect_congr rfl fun k hk => expand_mask hq hz hi hj hk u
  simp only [marks, ← expect_div, expect_add_distrib, ← mul_expect, ← expect_mul]
  simp only [expect_eq_sum_div_card, cliqueCorrH, cliqueSignSum]
  ring

include hq in
private lemma average_vertex {z : Option K} (hz : z ∈ Sᶜ) :
    (marks S fun i j k => outside i j k z * weight S i j k z ^ 2) =
      (∑ u, C z u * ((cliqueCorrH K S z u ^ 3 +
        3 * cliqueCorrH K S z u * (cliqueSignSum K S u / n) ^ 2) / 4)) /
          Real.sqrt q * (cliqueSignSum K S z / (Real.sqrt q * Real.sqrt n)) ^ 2 := by
  have e (i j k : Option K) (hi : i ∈ S) (hj : j ∈ S) (hk : k ∈ S) :
      outside i j k z * weight S i j k z ^ 2 =
        (∑ u, C z u * (mask i j k z * (C z i * C z j * C z k) *
          (C u i * C u j * C u k))) / Real.sqrt q *
            (cliqueSignSum K S z / (Real.sqrt q * Real.sqrt n)) ^ 2 := by
    rw [outside, weight, mul_pow, mask_sq hq hi hj hk hz, residual hz]
    simp only [sum_div, mul_sum, sum_mul]
    exact sum_congr rfl fun u _ => by ring
  refine Eq.trans (expect_congr rfl fun i hi => expect_congr rfl fun j hj =>
    expect_congr rfl fun k hk => e i j k hi hj hk) ?_
  simp only [← expect_mul, ← expect_div, expect_sum_comm, ← mul_expect]
  simp only [← average_mask hq hz, marks]

include hq in
/-- The independent-mark expansion of the actual exterior row statistic. -/
theorem exterior_cubic (S : Finset (Option K)) :
    outerRows S (fun s w _ => s * w ^ 2) =
      extLinearTerm S univ + extCubicTerm K S Sᶜ := by
  simp only [outerRows, marks, expect_sum_comm, extLinearTerm, extCubicTerm,
    mul_sum, sum_div, ← sum_add_distrib]
  refine sum_congr rfl fun z hz => ?_
  refine (average_vertex hq hz).trans ?_
  simp only [sum_div, sum_mul, div_pow, mul_pow,
    Real.sq_sqrt (Nat.cast_nonneg _), projU, Matrix.smul_apply, smul_eq_mul]
  exact sum_congr rfl fun u _ => by ring

include hq in
/-- The exterior contraction pays at most 3H/4. Keep the entire clique correction. -/
theorem linear_lower (hc : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → C a b = 1) (hS : S.Nonempty) :
    -3 * scale S * first S / 4 +
      3 / 4 * cliqueCp S * (1 - n⁻¹) * (scale S * first S - (1 - cliqueCp S ^ 2) * n⁻¹) +
      extCubicTerm K S Sᶜ ≤ outerRows S (fun s w _ => s * w ^ 2) := by
  have h : extLinearTerm S univ = extLinearTerm S S + extLinearTerm S Sᶜ := by
    simp only [extLinearTerm, ← mul_add, ← sum_add_distrib, sum_add_sum_compl]
  rw [exterior_cubic hq, h, extLinearTerm_clique_eq hq hc hS, bias_eq hS]
  have he := extLinearTerm_exterior_lower hq hS
  rw [bias_eq hS] at he
  linarith only [he]

include hq in
/-- Explicit one-sided error relative to the clique row sum. The slack includes the
nonnegative part of the clique contribution and the slack of the signed contraction. -/
theorem exterior_decomposition
    (hc : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → C a b = 1) (hS : S.Nonempty) :
    ∃ slack : ℝ, 0 ≤ slack ∧ outerRows S (fun s w _ => s * w ^ 2) =
      -3 * cliqueCp S * first S / 4 + extCubicTerm K S Sᶜ -
        3 * (first S + 1) / (4 * Real.sqrt q) + slack := by
  have hn : 0 < n := Nat.cast_pos.mpr hS.card_pos
  have hn₁ : 1 ≤ n := by exact_mod_cast hS.card_pos
  have hp : 0 < q := by positivity
  have hcp : 0 ≤ cliqueCp S := div_nonneg (sub_nonneg.mpr hn₁) (by positivity)
  have hi : 0 ≤ 1 - n⁻¹ := sub_nonneg.mpr (inv_le_one_of_one_le₀ hn₁)
  have hd : 0 ≤ scale S * first S := by
    rw [← bias_eq hS, extBiasMoment]
    exact div_nonneg (sum_nonneg fun _ _ => by positivity) (by positivity)
  have hb : cliqueCp S * (1 - n⁻¹) * ((1 - cliqueCp S ^ 2) * n⁻¹) ≤ 1 / Real.sqrt q := by
    calc
      _ ≤ cliqueCp S * 1 * (1 * n⁻¹) := by
        refine (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (sub_le_self 1 (sq_nonneg (cliqueCp S)))
            (inv_nonneg.mpr hn.le)) (mul_nonneg hcp hi)).trans ?_
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (sub_le_self _ (by positivity)) hcp) (by positivity)
      _ = (1 - n⁻¹) / Real.sqrt q := by rw [cliqueCp]; field_simp
      _ ≤ _ := div_le_div_of_nonneg_right (sub_le_self _ (by positivity)) (by positivity)
  have hl := linear_lower hq hc hS
  have ha := mul_nonneg (mul_nonneg hcp hi) hd
  rw [scale_eq] at hl ha
  let b := -3 * cliqueCp S * first S / 4 + extCubicTerm K S Sᶜ -
    3 * (first S + 1) / (4 * Real.sqrt q)
  refine ⟨outerRows S (fun s w _ => s * w ^ 2) - b, sub_nonneg.mpr ?_, ?_⟩
  · unfold b
    rw [show 3 * (first S + 1) / (4 * Real.sqrt q) =
      3 * (first S + 1) * (1 / Real.sqrt q) / 4 by ring]
    linarith only [ha, hb, hl]
  · unfold b
    ring

end Cubic

section SecondColumn

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] {S : Finset (Option K)}
  (hq : Fintype.card K % 4 = 1)

local notation "C" => projConfR K
local notation "n" => (S.card : ℝ)
local notation "q" => (Fintype.card K : ℝ)

include hq in
private lemma column_contraction {i j k : Option K} (hi : i ∈ S) (hj : j ∈ S) (hk : k ∈ S) :
    ∑ z ∈ Sᶜ, weight' S i j k z ^ 2 ≤ 𝔼 a ∈ S, face S i j k a ^ 2 := by
  let v := input S i j k
  calc
    _ ≤ ∑ z ∈ Sᶜ, (projU K *ᵥ v) z ^ 2 := by
      refine sum_le_sum fun z hz => ?_
      have h := mask_sq hq hi hj hk hz
      have he : mask i j k z = 0 ∨ mask i j k z = 1 := by
        apply or_iff_not_imp_left.mpr
        intro hn
        apply mul_left_cancel₀ hn
        rw [mul_one, ← sq, h]
      rw [weight', mul_pow, h]
      rcases he with he | he
      · rw [he, zero_mul]
        exact sq_nonneg _
      · rw [he, one_mul]
    _ ≤ ∑ z, (projU K *ᵥ v) z ^ 2 := sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
    _ = ∑ z, v z ^ 2 := by
      simpa only [dotProduct, sq] using dotProduct_projU_mulVec hq v v
    _ = _ := by
      rw [← sum_subset (subset_univ S) (by intro z _ hz; simp [v, input, cliqueVec, hz]),
        expect_eq_sum_div_card, sum_div]
      refine sum_congr rfl fun a ha => ?_
      simp only [v, input, Pi.mul_apply, cliqueVec, ite_eq_left ha, div_pow,
        Real.sq_sqrt (Nat.cast_nonneg _), mul_one_div]

private lemma face_square (i j k a : Option K) :
    face S i j k a ^ 2 = (∑ z ∈ Sᶜ, ∑ u ∈ Sᶜ,
      (C z i * C u i) * (C z j * C u j) * (C z k * C u k) * (C z a * C u a)) / q := by
  rw [face, div_pow, Real.sq_sqrt (Nat.cast_nonneg _), sq, sum_mul_sum]
  congr 1
  exact sum_congr rfl fun z _ => sum_congr rfl fun u _ => by ring

/-- Repeated marks are allowed even in this second moment.
The fourth power on the exterior square accounts for all coincidences. -/
theorem face_energy :
    (marks S fun i j k => 𝔼 a ∈ S, face S i j k a ^ 2) =
      (∑ z ∈ Sᶜ, ∑ u ∈ Sᶜ, cliqueCorrH K S z u ^ 4) / q := by
  simp only [marks, face_square, ← expect_div, expect_sum_comm, ← mul_expect, ← expect_mul]
  congr 1
  refine sum_congr rfl fun z _ => sum_congr rfl fun u _ => ?_
  simp only [expect_eq_sum_div_card, cliqueCorrH]
  ring

include hq in
/-- Masking can only decrease the squared norm. The full centered fourth moment
bounds the resulting exterior square after adding back the linear correction. -/
theorem column_bound :
    outerRows S (fun _ _ w' => w' ^ 2) ≤ centeredFourthTotal K S / q + 2 * q / n ^ 2 := by
  have hp : 0 < q := by positivity
  refine le_trans (b := marks S fun i j k => 𝔼 a ∈ S, face S i j k a ^ 2)
    (expect_le_expect fun i hi => expect_le_expect fun j hj => expect_le_expect fun k hk =>
      column_contraction hq hi hj hk) ?_
  rw [face_energy]
  have ha : (∑ z ∈ Sᶜ, ∑ u ∈ Sᶜ, cliqueCorrH K S z u ^ 4) ≤
      ∑ z, ∑ u, cliqueCorrH K S z u ^ 4 := by
    refine le_trans (sum_le_univ_sum_of_nonneg fun _ => sum_nonneg fun _ _ => by positivity) ?_
    exact sum_le_sum fun _ _ => sum_le_univ_sum_of_nonneg fun _ => by positivity
  refine (div_le_div_of_nonneg_right ha hp.le).trans ?_
  have he := sum_all_h_centered_sq_eq hq S
  have h (x y : ℝ) : (x ^ 2 - y) ^ 2 = x ^ 4 - 2 * y * x ^ 2 + y ^ 2 := by ring
  simp only [h, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_all_h_sq hq] at he
  rw [← he, add_div, sub_div]
  have e : 2 * n⁻¹ * (q ^ 2 / n) / q = 2 * q / n ^ 2 := by
    by_cases hn : n = 0
    · simp [hn]
    field_simp
  rw [e]
  linarith only [show 0 ≤ (∑ _z : Option K, ∑ _u : Option K, (n⁻¹) ^ 2) / q by positivity]

end SecondColumn

section Cutoff

open Higher.Exterior

variable {ι : Type*} {l : Filter ι} {K : ι → Type*} [∀ i, Field (K i)]
  [∀ i, Fintype (K i)] [∀ i, DecidableEq (K i)] {S : ∀ i, Finset (Option (K i))}

local notation "c" => (5 / 8 : ℝ)

/-- The fourth root of the reciprocal clique size. -/
def cutoff {α : Type*} (A : Finset α) := Real.sqrt (Real.sqrt (A.card : ℝ)⁻¹)

/-- Small exterior rows for the cubic split. -/
def small {L : Type*} [Field L] [Fintype L] [DecidableEq L] (A : Finset (Option L)) :=
  lowRows A (cutoff A)

variable (hq : ∀ i, Fintype.card (K i) % 4 = 1) (hn : ∀ i, 2 ≤ (S i).card)
  (hinf : Tendsto (fun i => (Fintype.card (K i) : ℝ)) l atTop)
  (hr : Tendsto (fun i => scale (S i)) l (𝓝 c))
  (hquart : Tendsto (fun i => max (quartetMeanSq (S i) - 4) 0) l (𝓝 0))

omit [∀ i, DecidableEq (K i)] in
include hinf hr in
theorem scales :
    Tendsto (fun i => ((S i).card : ℝ)⁻¹) l (𝓝 0) ∧
    Tendsto (fun i => cliqueCp (S i)) l (𝓝 c) := by
  have ht := Real.tendsto_sqrt_atTop.comp hinf
  have hi : Tendsto (fun i => (Real.sqrt (Fintype.card (K i)))⁻¹) l (𝓝 0) :=
    tendsto_inv_atTop_zero.comp ht
  have h := hi.div hr (by norm_num)
  rw [zero_div] at h
  have h' := hr.sub hi
  rw [sub_zero] at h'
  constructor
  · refine h.congr fun i => ?_
    simp only [Pi.div_apply, scale]
    have hp : 0 < (Fintype.card (K i) : ℝ) := by positivity
    rw [div_div_eq_mul_div, inv_mul_cancel₀ (by positivity), one_div]
  · refine h'.congr fun i => ?_
    rw [scale_eq, one_div, add_sub_cancel_right]

include hn hinf hr in
theorem cutoff_limits :
    (∀ i, Disjoint (small (S i)) (S i)) ∧ (∀ i, 0 ≤ cutoff (S i)) ∧
    (∀ i, ∀ z ∈ small (S i), |cliqueSignSum (K i) (S i) z| ≤ cutoff (S i) * (S i).card) ∧
    Tendsto (fun i => cutoff (S i)) l (𝓝 0) := by
  refine ⟨fun i => disjoint_left.mpr fun z hz => mem_compl.mp (mem_filter.mp hz).1,
    fun i => Real.sqrt_nonneg _, ?_, ?_⟩
  · intro i z hz
    have hn' : 0 < ((S i).card : ℝ) := Nat.cast_pos.mpr (by have := hn i; omega)
    have h := (mem_filter.mp hz).2
    rw [cliqueBias, abs_mul, abs_of_nonneg (by positivity : 0 ≤ ((S i).card : ℝ)⁻¹),
      inv_mul_le_iff₀ hn', mul_comm] at h
    exact h
  · simpa only [cutoff, Real.sqrt_zero] using (scales hinf hr).1.sqrt.sqrt

include hq hn hinf hr in
theorem cutoff_density :
    Tendsto (fun i => ((small (S i)).card : ℝ) / Fintype.card (K i)) l (𝓝 1) := by
  have hx := (scales hinf hr).1
  have hn' (i) : 0 < ((S i).card : ℝ) := Nat.cast_pos.mpr (by have := hn i; omega)
  have hd (i) : 0 < cutoff (S i) := by unfold cutoff; have := hn' i; positivity
  have ht : Tendsto (fun i => (((S i).card : ℝ) * cutoff (S i) ^ 2)⁻¹) l (𝓝 0) := by
    have h := hx.sqrt
    rw [Real.sqrt_zero] at h
    refine h.congr fun i => ?_
    have := hn' i
    unfold cutoff
    rw [Real.sq_sqrt (by positivity)]
    field_simp
    rw [Real.sq_sqrt (by positivity)]
    field_simp
  exact (ExteriorLimit.density hq hn hx hr hd ht).2

private lemma caps {x y r m e : ι → ℝ}
    (hx : Tendsto x l (𝓝 0)) (hy : Tendsto y l (𝓝 0))
    (hr : Tendsto r l (𝓝 (c ^ 2))) (hm : Tendsto m l (𝓝 4)) (he : Tendsto e l (𝓝 1)) :
    Tendsto (fun i => normalizedFourth (x i) (y i) (r i) (m i)) l (𝓝 (4 + 2 / c ^ 2)) ∧
    Tendsto (fun i => normalizedRemainder (x i) (y i) (r i) (m i) (e i)) l (𝓝 (4 - c ^ 2)) := by
  have ha : c ^ 2 ≠ 0 := by norm_num
  have h₁ := (((hx.const_sub 1).mul ((hx.const_mul 2).const_sub 1)).mul
    ((hx.const_mul 3).const_sub 1)).mul hm
  have h₂ := ((((((hx.const_sub 1).const_mul 3).mul ((hy.const_sub 1).pow 2)).add hx).sub_const
    2).add ((hy.const_add 1).pow 2)).div hr ha
  have h₃ := (((hx.const_mul 6).mul hy).mul (hx.const_sub 1)).mul ((hx.const_mul 2).const_sub 1)
  have h₄ := hx.mul ((((hx.const_sub 1).pow 2).sub hx).pow 2)
  have h₅ := (hx.const_sub 1).mul (((((hx.const_mul 2).const_sub 1).pow 2).sub hx).pow 2)
  have h₆ := (((hx.const_sub 1).const_mul 2).mul (he.pow 2)).div hr ha
  have h := (h₁.add h₂).add h₃
  have h' := (h.sub (hr.mul (h₄.add h₅))).sub h₆
  norm_num at h h' ⊢
  exact ⟨h, h'⟩

include hq hn hinf hr hquart in
/-- Only the positive excess of the distinct-quartet statistic matters.
In particular the fourth moment is eventually bounded by ten. -/
theorem fourth_limits :
    (∀ᶠ i in l, centeredFourthTotal (K i) (S i) / Fintype.card (K i) ≤ 10) ∧
    Tendsto (fun i => max (extCubicRemainder (K i) (S i) (small (S i)) /
      Fintype.card (K i) - (4 - c ^ 2)) 0) l (𝓝 0) := by
  have hx := (scales hinf hr).1
  have hy : Tendsto (fun i => (Fintype.card (K i) : ℝ)⁻¹) l (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hinf
  have hsq := hr.pow 2
  simp only [scale, div_pow, Real.sq_sqrt (Nat.cast_nonneg _)] at hsq
  rw [← div_pow (5 : ℝ) 8] at hsq
  have hm := hquart.const_add 4
  rw [add_zero] at hm
  obtain ⟨hf, hb⟩ := caps hx hy hsq hm (cutoff_density hq hn hinf hr)
  have hS (i) : (S i).Nonempty := card_pos.mp (by have := hn i; omega)
  have hu : ∀ᶠ i in l, ((S i).card : ℝ)⁻¹ < 1 / 3 := hx.eventually (gt_mem_nhds (by norm_num))
  have mono (x y r m : ℝ) (h : x < 1 / 3) :
      normalizedFourth x y r m ≤ normalizedFourth x y r (4 + max (m - 4) 0) := by
    unfold normalizedFourth
    have hp : 0 ≤ (1 - x) * (1 - 2 * x) * (1 - 3 * x) :=
      mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
    exact add_le_add_left (add_le_add_left (mul_le_mul_of_nonneg_left
      (by linarith only [le_max_left (m - 4) 0]) hp) _) _
  constructor
  · filter_upwards [hu, hf.eventually (gt_mem_nhds (show 4 + 2 / c ^ 2 < 10 by norm_num))]
      with i hi hi'
    rw [normalizedFourth_eq (hS i)]
    exact (mono _ _ _ _ hi).trans hi'.le
  · have h := (hb.sub_const (4 - c ^ 2)).max (tendsto_const_nhds (x := 0))
    rw [sub_self, max_self] at h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
      (Eventually.of_forall fun _ => le_max_right _ _) ?_
    filter_upwards [hu] with i hi
    rw [normalizedRemainder_eq (hS i)]
    exact max_le_max (sub_le_sub (sub_le_sub (sub_le_sub (mono _ _ _ _ hi) le_rfl)
      le_rfl) le_rfl) le_rfl

end Cutoff

section Integrals

private lemma cheb_continuous (k : ℕ) : Continuous (chebHalf k) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    match k with
    | 0 =>
      rw [show chebHalf 0 = fun _ => 1 from funext fun _ => by rw [chebHalf]]
      exact continuous_const
    | 1 =>
      rw [show chebHalf 1 = fun t => t / 2 from funext fun _ => by rw [chebHalf]]
      exact continuous_id.div_const 2
    | k + 2 =>
      rw [show chebHalf (k + 2) = fun t => t * chebHalf (k + 1) t - chebHalf k t
        from funext fun _ => by rw [chebHalf]]
      exact (continuous_id.mul (ih _ (by omega))).sub (ih _ (by omega))

private def coeff (x : ℝ) := twoCopiesG fiveCertR (fiveCertQ x)⁻¹ - fiveCertH

private lemma coeff_continuous :
    Continuous (fun x : Set.Icc (-2 : ℝ) 2 => coeff x) := by
  have h : Continuous fiveCertQ := by
    unfold fiveCertQ chebMatrix
    exact continuous_finsetSum _ fun k _ => (cheb_continuous k).smul continuous_const
  have hi : Continuous (fun x : Set.Icc (-2 : ℝ) 2 => (fiveCertQ x)⁻¹) := by
    refine continuous_iff_continuousAt.mpr fun x => ?_
    exact (continuousAt_matrix_inv (fiveCertQ x) (by
      rw [Ring.inverse_eq_inv']
      exact continuousAt_inv₀ (fiveCertQ_posDef x.property.1 x.property.2).det_pos.ne')).comp
        (f := fun z : Set.Icc (-2 : ℝ) 2 => fiveCertQ z) (x := x)
        (h.comp continuous_subtypeVal).continuousAt
  exact (continuous_const.sub
    ((continuous_const.matrix_mul hi).matrix_mul continuous_const)).sub continuous_const

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {t : Ω → ℝ}

/-- Bounded coefficients on the spectral interval suffice for any four L² columns.
There is no finiteness condition on the underlying measure. -/
theorem energy_integrable (mt : Measurable t) (ht : ∀ᵐ x ∂μ, t x ∈ Set.Icc (-2 : ℝ) 2)
    (v : Ω → Fin 4 → ℝ) (hv : ∀ j, MemLp (fun x => v x j) 2 μ) :
    Integrable (fun x => fiveCertEnergy (t x) (v x)) μ := by
  change Integrable (fun x => v x ⬝ᵥ coeff (t x) *ᵥ v x) μ
  simp only [dotProduct, Matrix.mulVec, mul_sum]
  refine integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => ?_
  let p := Set.projIcc (-2 : ℝ) 2 (by norm_num)
  have hp : Continuous p := continuous_projIcc
  have hc := coeff_continuous.matrix_elem i j
  obtain ⟨b, hb⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  have hm : AEStronglyMeasurable (fun x => coeff (t x) i j) μ := by
    refine ((hc.comp hp).measurable.comp mt).aestronglyMeasurable.congr ?_
    filter_upwards [ht] with x hx
    simp only [Function.comp_apply, p, Set.projIcc_of_mem _ hx]
  have h := ((hv i).integrable_mul (hv j)).mul_bdd (c := b) hm (by
    filter_upwards [ht] with x hx
    exact hb ⟨t x, hx⟩ (Set.mem_univ _))
  exact h.congr (Eventually.of_forall fun x => by simp only [Pi.mul_apply]; ring)

private lemma norm_le_two {a : ℝ} (ha : a ∈ Set.Icc (-2 : ℝ) 2) : ‖a‖ ≤ 2 :=
  (Real.norm_eq_abs a).trans_le (abs_le.mpr ha)

local notation "c" => (5 / 8 : ℝ)

theorem interior_integrable [IsProbabilityMeasure μ] {m : Ω → ℝ}
    (mt : Measurable t) (mm : Measurable m) (ht : ∀ᵐ x ∂μ, t x ∈ Set.Icc (-2 : ℝ) 2)
    (h : 1 ≤ ∫ x, 1 + m x ^ 2 ∂μ) :
    Integrable t μ ∧ Integrable m μ ∧ Integrable (fun x => m x ^ 2) μ ∧
      Integrable (fun x => fiveCertEnergy (t x) ![1, t x - c, c, c * m x]) μ := by
  have it : MemLp t 2 μ := MemLp.of_bound mt.aestronglyMeasurable 2
    (ht.mono fun _ hx => norm_le_two hx)
  have hi := Integrable.of_integral_ne_zero (zero_lt_one.trans_le h).ne'
  have im : MemLp m 2 μ := by
    apply (memLp_two_iff_integrable_sq mm.aestronglyMeasurable).mpr
    simpa only [add_sub_cancel_left] using hi.sub' (integrable_const (1 : ℝ))
  refine ⟨it.integrable (by norm_num), im.integrable (by norm_num), im.integrable_sq,
    energy_integrable mt ht _ ?_⟩
  intro j
  fin_cases j
  · exact memLp_const _
  · exact it.sub (memLp_const c)
  · exact memLp_const _
  · exact im.const_mul c

theorem exterior_integrable {w w' : Ω → ℝ}
    (mt : Measurable t) (mw : Measurable w) (mw' : Measurable w')
    (ht : ∀ᵐ x ∂μ, t x ∈ Set.Icc (-2 : ℝ) 2)
    (h : 0 < ∫ x, w x ^ 2 ∂μ) (h' : Integrable (fun x => w' x ^ 2) μ) :
    Integrable (fun x => w x ^ 2) μ ∧ Integrable (fun x => w x * w' x) μ ∧
      Integrable (fun x => t x * w x ^ 2) μ ∧
      Integrable (fun x => fiveCertEnergy (t x) ![0, 0, w x, w' x]) μ := by
  have iw := (memLp_two_iff_integrable_sq mw.aestronglyMeasurable).mpr
    (Integrable.of_integral_ne_zero h.ne')
  have iw' := (memLp_two_iff_integrable_sq mw'.aestronglyMeasurable).mpr h'
  refine ⟨iw.integrable_sq, iw.integrable_mul iw', ?_, energy_integrable mt ht _ ?_⟩
  · exact (iw.integrable_sq.mul_bdd («c» := 2) mt.aestronglyMeasurable
      (ht.mono fun _ hx => norm_le_two hx)).congr (Eventually.of_forall fun _ => mul_comm _ _)
  · intro j
    fin_cases j
    · exact MemLp.zero
    · exact MemLp.zero
    · exact iw
    · exact iw'

end Integrals

section Limits

variable {ι : Type*} {l : Filter ι} [l.NeBot] {K : ι → Type*} [∀ i, Field (K i)]
  [∀ i, Fintype (K i)] [∀ i, DecidableEq (K i)] {S : ∀ i, Finset (Option (K i))}
  {d J R W : ℝ}

local notation "c" => (5 / 8 : ℝ)

variable (hq : ∀ i, Fintype.card (K i) % 4 = 1) (hn : ∀ i, 2 ≤ (S i).card)
  (hc : ∀ i, ∀ a ∈ S i, ∀ b ∈ S i, a ≠ b → projConfR (K i) a b = 1)
  (hinf : Tendsto (fun i => (Fintype.card (K i) : ℝ)) l atTop)
  (hr : Tendsto (fun i => scale (S i)) l (𝓝 c))
  (hquart : Tendsto (fun i => max (quartetMeanSq (S i) - 4) 0) l (𝓝 0))
  (hd : Tendsto (fun i => first (S i)) l (𝓝 d))
  (hJ : Tendsto (fun i => second (S i)) l (𝓝 J))
  (hR : Tendsto (fun i => extCubicTerm (K i) (S i) (S i)ᶜ) l (𝓝 R))

omit [l.NeBot] in
include hn hr hd in
theorem bias_limit :
    Tendsto (fun i => extBiasMoment (K i) (S i) (S i)ᶜ) l (𝓝 (c * d)) :=
  (hr.mul hd).congr fun i => (bias_eq (card_pos.mp (by have := hn i; omega))).symm

include hn hr hd in
theorem first_nonneg : 0 ≤ d := by
  have h : 0 ≤ c * d := ge_of_tendsto (bias_limit hn hr hd)
    (Eventually.of_forall fun i => by
      unfold extBiasMoment
      exact div_nonneg (sum_nonneg fun _ _ => by positivity) (by positivity))
  linarith

include hq hn hc hinf hr hd hJ in
omit [l.NeBot] in
theorem exterior_limits :
    Tendsto (fun i => outerRows (S i) (fun _ w _ => w ^ 2)) l
      (𝓝 ((1 - c ^ 2 + 3 * c * d) / 4)) ∧
    Tendsto (fun i => outerRows (S i) (fun _ w w' => w * w')) l
      (𝓝 ((1 - c ^ 2) * d / 4 + 3 * c * J / 4)) := by
  have hS (i) : (S i).Nonempty := card_pos.mp (by have := hn i; omega)
  have ha := ((scales hinf hr).2.pow 2).const_sub 1
  have hb := hr.const_mul 3
  constructor
  · exact ((ha.add (hb.mul hd)).div_const 4).congr
      fun i => (exterior_mass (hq i) (hc i) (hS i)).symm
  · exact (((ha.mul hd).div_const 4).add ((hb.mul hJ).div_const 4)).congr
      fun i => (exterior_cross (hq i) (hc i) (hS i)).symm

include hq hn hc hinf hr hd hR in
/-- In the limit the clique correction improves the linear lower bound by 3c²d/4. -/
theorem exterior_lower_limit
    (hw : Tendsto (fun i => outerRows (S i) (fun s w _ => s * w ^ 2)) l (𝓝 W)) :
    -3 * c * d / 4 + 3 / 4 * c * (c * d) + R ≤ W := by
  obtain ⟨hx, hp⟩ := scales hinf hr
  have h₁ := (((hr.const_mul (-3)).mul hd).div_const 4)
  have h₂ := ((hp.const_mul (3 / 4)).mul (hx.const_sub 1)).mul
    ((hr.mul hd).sub (((hp.pow 2).const_sub 1).mul hx))
  have h := (h₁.add h₂).add hR
  rw [sub_zero, mul_one, mul_zero, sub_zero] at h
  exact le_of_tendsto_of_tendsto h hw (Eventually.of_forall fun i =>
    linear_lower (hq i) (hc i) (card_pos.mp (by have := hn i; omega)))

include hq hn hc hinf hr hquart hd in
include hR in
/-- Cubic estimate with the cutoff, density, fourth moment and bias supplied. -/
theorem cubic_limit : |R| ≤ 38 / 100 * Real.sqrt d := by
  obtain ⟨hE, hδ, he, hcut⟩ := cutoff_limits hn hinf hr
  obtain ⟨hf, hex⟩ := fourth_limits hq hn hinf hr hquart
  exact fiveEighths_cubic_limit hq hn hc hE hδ he hcut hf hex (bias_limit hn hr hd) hR

include hq hn hc hinf hr hquart hd in
/-- An arbitrary convergent family of row moments can be refined to one on which
the cubic contribution converges too. -/
theorem cubic_cluster :
    ∃ (L : Filter ι) (_ : L.NeBot) (r : ℝ), L ≤ l ∧
      Tendsto (fun i => extCubicTerm (K i) (S i) (S i)ᶜ) L (𝓝 r) := by
  obtain ⟨hE, hδ, he, hcut⟩ := cutoff_limits hn hinf hr
  obtain ⟨hf, hex⟩ := fourth_limits hq hn hinf hr hquart
  have hH := bias_limit hn hr hd
  have hsmall := (hcut.mul_const (Real.sqrt 10)).div_const 4
  have hmain := (hH.div_const c).sqrt.const_mul (38 / 100)
  have hlarge := (hH.mul hex).sqrt.div_const 4
  have hbound := hsmall.add (hmain.add hlarge)
  rw [zero_mul, zero_div, zero_add, mul_zero, Real.sqrt_zero, zero_div, add_zero,
    show c * d / c = d by ring] at hbound
  let b := 38 / 100 * Real.sqrt d + 1
  let f := fun i => extCubicTerm (K i) (S i) (S i)ᶜ
  have hb : ∀ᶠ i in l, f i ∈ Set.Icc (-b) b := by
    filter_upwards [hf, hbound.eventually (gt_mem_nhds (show 38 / 100 * Real.sqrt d < b
      from lt_add_one _))] with i hi h
    apply abs_le.mp
    refine (ext_cubic_split_038 (hq i) (hn i) (hc i) (hE i) (hδ i) (he i)).trans ?_
    exact le_trans (add_le_add (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hi) (hδ i)) (by norm_num)) le_rfl) h.le
  obtain ⟨r, _, hu⟩ := isCompact_Icc.exists_mapClusterPt
    (show map f l ≤ 𝓟 (Set.Icc (-b) b) from le_principal_iff.mpr hb)
  obtain ⟨U, hU, ht⟩ := mapClusterPt_iff_ultrafilter.mp hu
  exact ⟨U, inferInstance, r, hU, ht⟩

end Limits

section Laws

variable {ι : Type*} {K : ι → Type*} [∀ i, Field (K i)] [∀ i, Fintype (K i)]
  [∀ i, DecidableEq (K i)] {Ω Γ : Type*} [MeasurableSpace Ω] [MeasurableSpace Γ]

local notation "c" => (5 / 8 : ℝ)

/-- Convergence to a measurable row law, with no identities imposed on the limiting moments.
The interior norm includes the constant column. For the unused exterior square we
only need lower semicontinuity, allowing loss of mass from exceptional rows. -/
structure RowLimit (l : Filter ι) (S : ∀ i, Finset (Option (K i)))
    (μ : Measure Ω) (ν : Measure Γ) (t m : Ω → ℝ) (s w w' : Γ → ℝ) : Prop where
  mt : Measurable t
  mm : Measurable m
  ms : Measurable s
  mw : Measurable w
  mw' : Measurable w'
  centered : Tendsto (fun i => innerRows (S i) (fun x _ => x - cliqueCp (S i))) l
    (𝓝 (∫ a, t a - c ∂μ))
  average : Tendsto (fun i => innerRows (S i) (fun _ y => y)) l (𝓝 (∫ a, m a ∂μ))
  mixed : Tendsto (fun i => innerRows (S i) (fun x y => y * (x - cliqueCp (S i)))) l
    (𝓝 (∫ a, m a * (t a - c) ∂μ))
  innerNorm : Tendsto (fun i => innerRows (S i) (fun _ y => 1 + y ^ 2)) l
    (𝓝 (∫ a, 1 + m a ^ 2 ∂μ))
  mass : Tendsto (fun i => outerRows (S i) (fun _ y _ => y ^ 2)) l
    (𝓝 (∫ z, w z ^ 2 ∂ν))
  cross : Tendsto (fun i => outerRows (S i) (fun _ y y' => y * y')) l
    (𝓝 (∫ z, w z * w' z ∂ν))
  cubic : Tendsto (fun i => outerRows (S i) (fun x y _ => x * y ^ 2)) l
    (𝓝 (∫ z, s z * w z ^ 2 ∂ν))
  lower : (∫⁻ z, ENNReal.ofReal (w' z ^ 2) ∂ν) ≤
    liminf (fun i => ENNReal.ofReal (outerRows (S i) (fun _ _ y' => y' ^ 2))) l

variable {l : Filter ι} [l.NeBot] {S : ∀ i, Finset (Option (K i))}
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ν : Measure Γ}
  {t m : Ω → ℝ} {s w w' : Γ → ℝ}
  (law : RowLimit l S μ ν t m s w w')
  (hq : ∀ i, Fintype.card (K i) % 4 = 1) (hn : ∀ i, 2 ≤ (S i).card)
  (hc : ∀ i, ∀ a ∈ S i, ∀ b ∈ S i, a ≠ b → projConfR (K i) a b = 1)
  (hinf : Tendsto (fun i => (Fintype.card (K i) : ℝ)) l atTop)
  (hr : Tendsto (fun i => scale (S i)) l (𝓝 c))

include law hn in
omit [IsProbabilityMeasure μ] in
theorem RowLimit.interior :
    Tendsto (fun i => first (S i)) l (𝓝 (∫ a, m a ∂μ)) ∧
    Tendsto (fun i => second (S i)) l (𝓝 (∫ a, m a * (t a - c) ∂μ)) ∧
    (∫ a, t a - c ∂μ) = ∫ a, m a ∂μ ∧
    (∫ a, 1 + m a ^ 2 ∂μ) = 1 + (∫ a, m a * (t a - c) ∂μ) ∧
    1 ≤ ∫ a, 1 + m a ^ 2 ∂μ := by
  have hS (i) : (S i).Nonempty := card_pos.mp (by have := hn i; omega)
  have hd := law.average.congr (fun i => interior_mean (hS i))
  have hJ := law.mixed.congr (fun i => interior_second (S := S i))
  have e := tendsto_nhds_unique law.innerNorm ((hJ.const_add 1).congr (fun i => by
    simp only [innerRows, marks, expect_add_distrib, expect_const (hS i), second]))
  refine ⟨hd, hJ, tendsto_nhds_unique (law.centered.congr
    (fun i => interior_first (S := S i))) hd, e, ?_⟩
  rw [e]
  exact le_add_of_nonneg_right (ge_of_tendsto hJ (Eventually.of_forall fun i =>
    expect_nonneg fun _ _ => expect_nonneg fun _ _ => expect_nonneg fun _ _ => sq_nonneg _))

include law hq hn hc hinf hr in
omit [IsProbabilityMeasure μ] in
theorem RowLimit.exterior :
    let d := ∫ a, m a ∂μ
    let J := ∫ a, m a * (t a - c) ∂μ
    (∫ z, w z ^ 2 ∂ν) = (1 - c ^ 2 + 3 * c * d) / 4 ∧
    (∫ z, w z * w' z ∂ν) = (1 - c ^ 2) * d / 4 + 3 * c * J / 4 ∧
    0 < ∫ z, w z ^ 2 ∂ν := by
  obtain ⟨hd, hJ, _⟩ := law.interior hn
  obtain ⟨ha, hb⟩ := exterior_limits hq hn hc hinf hr hd hJ
  have h := tendsto_nhds_unique law.mass ha
  refine ⟨h, tendsto_nhds_unique law.cross hb, ?_⟩
  rw [h]
  linarith only [first_nonneg hn hr hd]

include law hq hn hinf hr in
omit [IsProbabilityMeasure μ] in
/-- Any mass lost in the second column under passage to the limit only helps.
The bound 18 uses the eventual estimates n/√q ≥ 1/2 and centered fourth moment ≤ 10. -/
theorem RowLimit.second_column
    (hquart : Tendsto (fun i => max (quartetMeanSq (S i) - 4) 0) l (𝓝 0)) :
    Integrable (fun z => w' z ^ 2) ν := by
  have hf := (fourth_limits hq hn hinf hr hquart).1
  have hu := hr.eventually (lt_mem_nhds (show (1 : ℝ) / 2 < c by norm_num))
  have hb : ∀ᶠ i in l, outerRows (S i) (fun _ _ y => y ^ 2) ≤ 18 := by
    filter_upwards [hf, hu] with i hi hi'
    refine (column_bound (S := S i) (hq i)).trans ?_
    have hp : 0 < (Fintype.card (K i) : ℝ) := by positivity
    have hn' : 0 < ((S i).card : ℝ) := Nat.cast_pos.mpr (by have := hn i; omega)
    have h : 2 * (Fintype.card (K i) : ℝ) / ((S i).card : ℝ) ^ 2 ≤ 8 := by
      rw [div_le_iff₀ (by positivity)]
      have e := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (show 1 / 2 ≤ scale (S i) from hi'.le) 2
      rw [scale, div_pow, div_pow, Real.sq_sqrt hp.le, le_div_iff₀ hp] at e
      linarith only [e]
    linarith only [hi, h]
  refine ⟨(law.mw'.pow_const 2).aestronglyMeasurable, ?_⟩
  apply (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun z => sq_nonneg (w' z))).mpr
  exact lt_of_le_of_lt (law.lower.trans (liminf_le_of_frequently_le'
    (hb.mono fun _ h => ENNReal.ofReal_le_ofReal h).frequently)) ENNReal.ofReal_lt_top

end Laws

end TwoCopies

open TwoCopies in
/-- At five eighths a limiting law of the independent-mark clique rows cannot satisfy
the Mellin support and the two-column free-product inequality. The only quartet input
is vanishing positive excess of the mean square on distinct ordered quadruples. -/
theorem fiveEighths_clique_family_contradiction
    {ι : Type*} {l : Filter ι} [l.NeBot] {K : ι → Type*} [∀ i, Field (K i)]
    [∀ i, Fintype (K i)] [∀ i, DecidableEq (K i)] {S : ∀ i, Finset (Option (K i))}
    (hq : ∀ i, Fintype.card (K i) % 4 = 1) (hn : ∀ i, 2 ≤ (S i).card)
    (hc : ∀ i, ∀ a ∈ S i, ∀ b ∈ S i, a ≠ b → projConfR (K i) a b = 1)
    (hinf : Tendsto (fun i => (Fintype.card (K i) : ℝ)) l atTop)
    (hr : Tendsto (fun i => scale (S i)) l (𝓝 (5 / 8)))
    (hquart : Tendsto (fun i => max (quartetMeanSq (S i) - 4) 0) l (𝓝 0))
    {Ω Γ : Type*} [MeasurableSpace Ω] [MeasurableSpace Γ]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ν : Measure Γ}
    {t m : Ω → ℝ} {s w w' : Γ → ℝ}
    (law : RowLimit l S μ ν t m s w w')
    (ht : ∀ᵐ a ∂μ, t a ∈ Set.Icc (-2 : ℝ) 2)
    (hs : ∀ᵐ z ∂ν, s z ∈ Set.Icc (-2 : ℝ) 2)
    (htotal : (∫ a, fiveCertEnergy (t a) ![1, t a - 5 / 8, 5 / 8, 5 / 8 * m a] ∂μ) +
      (∫ z, fiveCertEnergy (s z) ![0, 0, w z, w' z] ∂ν) ≤ 0) : False := by
  obtain ⟨hd, _, hD, hJ, hnorm⟩ := law.interior hn
  obtain ⟨hww, hww', hext⟩ := law.exterior hq hn hc hinf hr
  obtain ⟨it, im, imm, iint⟩ := interior_integrable law.mt law.mm ht hnorm
  obtain ⟨iww, iww', isww, iext⟩ :=
    exterior_integrable law.ms law.mw law.mw' hs hext (law.second_column hq hn hinf hr hquart)
  rw [integral_add (integrable_const _) imm, integral_const, probReal_univ, one_smul] at hJ
  have hd₀ := first_nonneg hn hr hd
  obtain ⟨L, hL, r, hle, hR⟩ := cubic_cluster hq hn hc hinf hr hquart hd
  have hqL := hinf.mono_left hle
  have hrL := hr.mono_left hle
  obtain ⟨hE, hδ, he, hcut⟩ := cutoff_limits hn hqL hrL
  obtain ⟨hf, hex⟩ := fourth_limits hq hn hqL hrL (hquart.mono_left hle)
  have hH := bias_limit hn hrL (hd.mono_left hle)
  have hw := exterior_lower_limit hq hn hc hqL hrL (hd.mono_left hle) hR
    (law.cubic.mono_left hle)
  refine fiveEighths_state_contradiction hq hn hc hE hδ he hcut hf hex hH hR ht
    it im imm iint hD rfl rfl (add_left_cancel hJ) hd₀ hs iww iww' isww iext hww hww' ?_ htotal
  linarith only [hw, hd₀]

end Paley.Tree

end
