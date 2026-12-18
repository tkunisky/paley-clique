/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.Row5TwoUShiftedLegendre
public import Paley.Arithmetic.Row5PureCovariantMarginalClosure
import all Paley.Arithmetic.Row5OddInversionCovarianceClosure
import all Paley.Arithmetic.Row5EvenInversionAndPureCovariantClosure
import Mathlib.Tactic

/-!
# Translated conference kernels and the unified Row 5 reduction

For the trace estimate, scale the intermediate variable by the column index.
The two conference characters then lose their common scale. A remaining product
of two affine characters has distinct roots unless the conference factor vanishes.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

noncomputable section

namespace Paley.Arithmetic.Row5UnifiedClosureAndResidualPush

open Paley.FreeProb Row5ExactFrozen Row5ResidualSingleMellin Row5AllSingleUClosed
open Row5TwoUCollapse AppendixAAdmissible AppendixAMellinStep AppendixAMellinMulti
open Paley.FreeProb.Row5PunctureAndRuleCombinatorics
open MellinOnlyPathClassification Paley.FreeProb.Row5FromMellinOnlyOpenWord
open Row5TwoUShiftedLegendre Row5OddInversionCovarianceClosure
open Row5EvenInversionAndPureCovariantClosure Row5PureCovariantMarginalClosure
open Row5FiniteFieldChart (abs_quadraticChar_le_one)

section Field

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

local notation "χ" => fun z : K => (quadraticChar K z : ℝ)
local notation "q" => (Fintype.card K : ℝ)
local notation "U" => confTorusOp K
local notation "D" => maskMat K false true
local notation "R" => permTorusMat K permRr

theorem U_d1_U_sum (hq : Fintype.card K % 4 = 1) (x y : Kˣ) :
    (U * D * U) x y = q⁻¹ * ∑ z : Kˣ, χ ((x : K) - z) * χ (1 - z) * χ ((z : K) - y) := by
  rw [Finset.mul_sum, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [maskMat, Matrix.mul_diagonal, confTorusOp_apply hq, confTorusOp_apply hq]
  simp only [maskVal, ite_true, Bool.false_eq_true, ite_false, one_mul, one_div]
  rw [show q⁻¹ = (Real.sqrt q)⁻¹ ^ 2 by rw [inv_pow, Real.sq_sqrt (by positivity)]]
  ring

private theorem complete (hq : Fintype.card K % 4 = 1) (x y : Kˣ) :
    (U * D * U) x y = q⁻¹ * ((∑ z : K, χ ((x : K) - z) * χ (1 - z) * χ (z - y)) -
      χ x * χ y) := by
  rw [U_d1_U_sum hq, sum_units_eq_sub
    (fun z : K => χ ((x : K) - z) * χ (1 - z) * χ (z - y))]
  dsimp only
  rw [Basic.quadraticChar_sub_comm hq 0 (y : K)]
  simp

theorem U_d1_U_apply (hq : Fintype.card K % 4 = 1) (x y : Kˣ) (hy : y ≠ 1) :
    (U * D * U) x y =
      χ (1 - y) / q * cubic ((1 - (x : K)) / (1 - y)) - χ x * χ y / q := by
  have hn : 1 - (y : K) ≠ 0 := sub_ne_zero.mpr fun h => hy (Units.ext h.symm)
  rw [complete hq]
  have he : ∑ z : K, χ ((x : K) - z) * χ (1 - z) * χ (z - y) =
      χ (1 - y) * cubic ((1 - (x : K)) / (1 - y)) := by
    rw [cubic, Finset.mul_sum]
    let e := (Equiv.mulLeft₀ (1 - (y : K)) hn).trans (Equiv.subLeft (1 : K))
    apply Fintype.sum_equiv e.symm
    intro z
    obtain ⟨u, rfl⟩ := e.surjective z
    rw [Equiv.symm_apply_apply]
    change χ ((x : K) - (1 - (1 - y) * u)) * χ (1 - (1 - (1 - (y : K)) * u)) *
      χ (1 - (1 - (y : K)) * u - y) = _
    dsimp only
    rw [Basic.quadraticChar_sub_comm hq (1 - (1 - (y : K)) * u) (y : K),
      show (x : K) - (1 - (1 - y) * u) =
        (1 - y) * (u - (1 - x) / (1 - y)) by field_simp; ring,
      sub_sub_cancel, show (y : K) - (1 - (1 - y) * u) = (1 - y) * (u - 1) by ring]
    simp only [map_mul, Int.cast_mul]
    linear_combination χ (1 - y) * χ u * χ (u - 1) * χ (u - (1 - x) / (1 - y)) *
      quadraticChar_mul_self_unit _ hn
  rw [he]
  ring

theorem U_d1_U_one (hq : Fintype.card K % 4 = 1) (x : Kˣ) :
    (U * D * U) x 1 = -χ ((x : K) - 1) / q - χ x / q := by
  have he : ∑ z : K, χ ((x : K) - z) * χ (1 - z) * χ (z - 1) =
      ∑ z : K, (χ ((x : K) - z) - if z = 1 then χ ((x : K) - 1) else 0) := by
    refine Finset.sum_congr rfl fun z _ => ?_
    by_cases hz : z = 1
    · simp [hz]
    dsimp only
    rw [ite_eq_right hz, sub_zero, Basic.quadraticChar_sub_comm hq z 1, mul_assoc,
      quadraticChar_mul_self_unit _ (sub_ne_zero.mpr (Ne.symm hz)), mul_one]
  have hs := sum_quadraticChar_affine hq (neg_ne_zero.mpr (one_ne_zero : (1 : K) ≠ 0)) x
  simp only [neg_one_mul, neg_add_eq_sub] at hs
  rw [complete hq, Units.val_one, he, Finset.sum_sub_distrib, hs]
  simp
  ring

theorem abs_U_d1_U_one_le (hq : Fintype.card K % 4 = 1) (x : Kˣ) :
    |(U * D * U) x 1| ≤ 2 / q := by
  rw [U_d1_U_one hq, ← sub_div, abs_div, abs_of_pos (by positivity : 0 < q)]
  refine div_le_div_of_nonneg_right ((abs_sub _ _).trans ?_) (by positivity)
  rw [abs_neg]
  linarith [abs_quadraticChar_le_one ((x : K) - 1), abs_quadraticChar_le_one (x : K)]

theorem abs_U_d1_U_le (hq : Fintype.card K % 4 = 1) (x y : Kˣ) :
    |(U * D * U) x y| ≤ 2 / Real.sqrt q + 1 / q ∧
      2 / Real.sqrt q + 1 / q ≤ 3 / Real.sqrt q := by
  have hp : 0 < Real.sqrt q := by positivity
  have hs := sqrt_card_le_card_units hq
  rw [card_units_real hq] at hs
  have hi := one_div_le_one_div_of_le hp (show Real.sqrt q ≤ q by linarith)
  simp only [one_div] at hi
  constructor
  · by_cases hy : y = 1
    · subst y
      refine (abs_U_d1_U_one_le hq x).trans ?_
      rw [div_eq_mul_inv, div_eq_mul_inv, one_div]
      linarith [inv_pos.mpr hp]
    by_cases hx : x = 1
    · subst x
      have ht : Matrix.transpose (U) = U := by
        ext a b
        rw [Matrix.transpose_apply, confTorusOp_apply hq, confTorusOp_apply hq,
          Basic.quadraticChar_sub_comm hq]
      have he : Matrix.transpose (U * D * U) = U * D * U := by
        rw [Matrix.transpose_mul, Matrix.transpose_mul, ht, maskMat, Matrix.diagonal_transpose,
          Matrix.mul_assoc]
      rw [← he, Matrix.transpose_apply]
      refine (abs_U_d1_U_one_le hq y).trans ?_
      rw [div_eq_mul_inv, div_eq_mul_inv, one_div]
      linarith [inv_pos.mpr hp]
    have hn : (1 - (x : K)) / (1 - y) ≠ 0 :=
      div_ne_zero (sub_ne_zero.mpr fun h => hx (Units.ext h.symm))
        (sub_ne_zero.mpr fun h => hy (Units.ext h.symm))
    have h := AppendixAL2.abs_torusVertexV_le_two hq (Units.mk0 _ hn)
    rw [AppendixASheaf.torusVertexV_eq_legendreV hq] at h
    change |cubic ((1 - (x : K)) / (1 - y)) / Real.sqrt q| ≤ 2 at h
    rw [abs_div, abs_of_pos hp, div_le_iff₀ hp] at h
    rw [U_d1_U_apply hq x y hy, div_mul_eq_mul_div]
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · rw [abs_div, abs_mul, abs_of_pos (by positivity : 0 < q)]
      have hb := mul_le_mul (abs_quadraticChar_le_one (1 - (y : K))) h
        (abs_nonneg _) zero_le_one
      rw [one_mul] at hb
      refine (div_le_div_of_nonneg_right hb (by positivity : 0 ≤ q)).trans_eq ?_
      field_simp
      rw [Real.sq_sqrt (by positivity)]
    · rw [abs_div, abs_of_pos (by positivity : 0 < q)]
      exact div_le_div_of_nonneg_right (AppendixAMellinMulti.abs_mul_le_one
        (abs_quadraticChar_le_one _)
        (abs_quadraticChar_le_one _)) (by positivity)
  · simp only [div_eq_mul_inv] at *
    linarith

private theorem reflectSteps :
    CollapseSteps 5 [.perm permRr, .confStep, .mask true false, .confStep, .perm permRr]
      [.confStep, .mask false true, .confStep] :=
  .step' [] [.mask true false, .confStep, .perm permRr] .rConf rfl rfl <|
  .step' [.confStep] [.confStep, .perm permRr] (.rMask true false) rfl rfl <|
  .step' [.confStep, .mask false true] [.perm permRr] .rConf rfl rfl <|
  .step' [.confStep, .mask false true, .confStep] [] (.base (.perm permRr permRr)) rfl rfl <|
  .step' [.confStep, .mask false true, .confStep] [] (.base .permOne)
    (by simp [permRr]) rfl <| .refl' rfl

theorem normFrob_U_d1_U_sub_le (hq : Fintype.card K % 4 = 1) :
    AppendixAL2.normFrob (U * D * U - R * (U * maskMat K true false * U) * R) ≤
      15 / Real.sqrt (q - 1) := by
  have h := (remBound_of_collapseSteps hq reflectSteps).neg
  have hn := normFrob_le_of_remBound h
  rw [card_units_eq_sub_one] at hn
  norm_num [evalOpenPath, evalOpenLetter, evalDetLetter, Matrix.mul_assoc] at hn ⊢
  exact hn

private theorem correlation (hq : Fintype.card K % 4 = 1) (u : Kˣ) (s : K)
    (hne : (u : K) ≠ s) :
    |∑ x : Kˣ, χ (1 - s * x) * χ (1 - (u : K) * x)| ≤ 2 := by
  have h := abs_sum_quadraticChar_linear_mul_le hq (a := -(u : K)) (b := 1)
    (c := -s) (d := 1) (neg_ne_zero.mpr u.ne_zero) (by
      intro h; apply hne; linear_combination -h)
  simp only [neg_mul, neg_add_eq_sub, map_mul, Int.cast_mul] at h
  rw [sum_units_eq_sub (fun x : K => χ (1 - s * x) * χ (1 - (u : K) * x))]
  refine (abs_sub _ _).trans ?_
  simp only [mul_zero, sub_zero, map_one, Int.cast_one, one_mul, abs_one]
  simp_rw [mul_comm (χ (1 - s * _))]
  linarith

private theorem scale_entry (hq : Fintype.card K % 4 = 1) (t x : Kˣ) :
    (U * D * U) (t * x) x = q⁻¹ * ∑ u : Kˣ,
      χ ((t : K) - u) * χ ((u : K) - 1) * χ (1 - (u : K) * x) := by
  rw [U_d1_U_sum hq]
  congr 1
  refine (Fintype.sum_equiv (Equiv.mulRight x) _ _ ?_).symm
  intro u
  simp only [Equiv.coe_mulRight, Units.val_mul, ← sub_mul,
    show (u : K) * x - x = (u - 1) * (x : K) by ring, map_mul, Int.cast_mul]
  linear_combination -χ ((t : K) - u) * χ ((u : K) - 1) * χ (1 - (u : K) * x) *
    quadraticChar_mul_self_unit _ x.ne_zero

theorem abs_diagSum_translated_le (hq : Fintype.card K % 4 = 1) (t : Kˣ)
    (s : K) (hs : s = 0 ∨ s = 1 ∨ s = t) :
    |∑ x : Kˣ, χ (1 - s * x) * (U * D * U) (t * x) x| ≤ 2 := by
  have hb (u : Kˣ) :
      |χ ((t : K) - u) * χ ((u : K) - 1) *
        ∑ x : Kˣ, χ (1 - s * x) * χ (1 - (u : K) * x)| ≤ 2 := by
    by_cases he : (u : K) = s
    · rcases hs with rfl | rfl | rfl
      · exact (u.ne_zero he).elim
      all_goals simp [he]
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _)
      (AppendixAMellinMulti.abs_mul_le_one (abs_quadraticChar_le_one _)
        (abs_quadraticChar_le_one _))).trans (correlation hq u s he)
  have he : ∑ x : Kˣ, χ (1 - s * x) * (U * D * U) (t * x) x =
      q⁻¹ * ∑ u : Kˣ, χ ((t : K) - u) * χ ((u : K) - 1) *
        ∑ x : Kˣ, χ (1 - s * x) * χ (1 - (u : K) * x) := by
    simp only [scale_entry hq, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [he, abs_mul, abs_of_pos (by positivity : 0 < q⁻¹), inv_mul_le_iff₀ (by positivity)]
  refine (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum fun u _ => hb u).trans ?_)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_units_real hq]
  linarith

end Field

/-- The outer character can be absent, on the left, or on the right. -/
def IsTranslatedGap (g : OpenPath) : Prop :=
  g = [.det .confStep, .det (.mask false true), .det .confStep] ∨
  g = [.det (.mask false true), .det .confStep, .det (.mask false true), .det .confStep] ∨
  g = [.det .confStep, .det (.mask false true), .det .confStep, .det (.mask false true)]

theorem translated_exceptional : ExceptionalDiagGap 2 0 IsTranslatedGap := by
  intro g hg F _ _ _ hq
  have hb (t : Fˣ) : |diagSum (evalOpenPath F hq g) t| ≤ 2 := by
    rcases hg with rfl | rfl | rfl
    · simpa [diagSum, evalOpenPath, evalOpenLetter, evalDetLetter, Matrix.mul_assoc] using
        abs_diagSum_translated_le hq t 0 (.inl rfl)
    · simpa [diagSum, evalOpenPath, evalOpenLetter, evalDetLetter, Matrix.mul_assoc,
        maskMat, Matrix.diagonal_mul, maskVal] using
        abs_diagSum_translated_le hq t t (.inr (.inr rfl))
    · simpa [diagSum, evalOpenPath, evalOpenLetter, evalDetLetter, ← Matrix.mul_assoc,
        maskMat, Matrix.mul_diagonal, maskVal, mul_comm] using
        abs_diagSum_translated_le hq t 1 (.inr (.inl rfl))
  refine ⟨∅, by simp, fun t _ => hb t, fun t => (hb t).trans ?_⟩
  exact Real.le_sqrt_of_sq_le (by linarith [five_le_card hq])

theorem openWordCancellationOn_translated :
    OpenWordCancellationOn (RotClosure (MellinGapShape IsTranslatedGap)) :=
  (bounded_mellinGapShape translated_exceptional).rot.openWordCancellationOn (by positivity)

open Paley.FreeProb.Row5DetRuleAndCenterComplete AppendixACofactor

private def packed (l : List DetLetter) : List DetLetter :=
  [.mask (splitMasks l).1.1 (splitMasks l).1.2]

private theorem pack_nf (l : List DetLetter) (hl : (splitMasks l).2 = []) :
    detNormalForm l = detNormalForm (packed l) := by
  induction l with
  | nil => rfl
  | cons s l ih =>
    cases s with
    | perm | confStep => simp [splitMasks] at hl
    | mask a b =>
      change detNormalForm ([.mask a b] ++ l) = _
      rw [detNormalForm_append, ih hl, ← detNormalForm_append]
      exact detNormalForm_eq_of_collapseRel (.base (.mask a b _ _))

private theorem pack_bits (l : List DetLetter) : (splitMasks (packed l)).1 = (splitMasks l).1 := by
  simp [packed, splitMasks]

private theorem pack_shifted {g : List DetLetter} (hg : IsTwoUShiftedGap (g.map .det)) :
    ∃ u : List DetLetter, detNormalForm g = detNormalForm u ∧ u.length ≤ 6 ∧
      IsTwoUShiftedGap (u.map .det) := by
  have inj : Function.Injective OpenLetter.det := fun _ _ h => OpenLetter.det.inj h
  rcases hg with ⟨l, r, hl, hr, hb, h | h⟩ | ⟨l, r, hl, hr, hb, h | h⟩ |
    ⟨l, r, i, e, hl, hr, hb, h⟩ <;>
    have he := List.map_injective_iff.mpr inj h <;> subst g
  · refine ⟨_, ?_, ?_, .inl ⟨packed l, packed r, rfl, rfl, ?_, .inl rfl⟩⟩
    · simp only [detNormalForm_append, pack_nf l hl, pack_nf r hr]
    · simp [packed]
    · simpa only [pack_bits] using hb
  · refine ⟨_, ?_, ?_, .inl ⟨packed l, packed r, rfl, rfl, ?_, .inr rfl⟩⟩
    · simp only [detNormalForm_append, pack_nf l hl, pack_nf r hr]
    · simp [packed]
    · simpa only [pack_bits] using hb
  · refine ⟨_, ?_, ?_, .inr (.inl ⟨packed l, packed r, rfl, rfl, ?_, .inl rfl⟩)⟩
    · simp only [detNormalForm_append, pack_nf l hl, pack_nf r hr]
    · simp [packed]
    · simpa only [pack_bits] using hb
  · refine ⟨_, ?_, ?_, .inr (.inl ⟨packed l, packed r, rfl, rfl, ?_, .inr rfl⟩)⟩
    · simp only [detNormalForm_append, pack_nf l hl, pack_nf r hr]
    · simp [packed]
    · simpa only [pack_bits] using hb
  · refine ⟨_, ?_, ?_, .inr (.inr ⟨packed l, packed r, i, e, rfl, rfl, ?_, rfl⟩)⟩
    · simp only [detNormalForm_append, pack_nf l hl, pack_nf r hr]
    · simp [packed]
    · simpa only [pack_bits] using hb

/-- Normal forms permit arbitrarily long reflection pushes, including extra mask factors. -/
def IsPushedGap (w : OpenPath) : Prop :=
  ∃ g u : List DetLetter, w = g.map .det ∧ detNormalForm g = detNormalForm u ∧
    (IsTwoUShiftedGap (u.map .det) ∨ IsTranslatedGap (u.map .det))

theorem pushed_of_steps {g u : List DetLetter} {n : ℕ} (h : CollapseSteps n g u)
    (hu : IsTwoUShiftedGap (u.map .det)) : IsPushedGap (g.map .det) :=
  ⟨g, u, rfl, detNormalForm_eq_of_collapseSteps h, .inl hu⟩

/-- Reflect just the deterministic kernel. Neither Mellin endpoint crosses a reflection. -/
theorem pushed_of_reflection (l r u : List DetLetter) {n : ℕ}
    (h : CollapseSteps n (l ++ [.perm permRr, .confStep, .mask true false, .confStep,
      .perm permRr] ++ r) u) (hu : IsTwoUShiftedGap (u.map .det)) :
    IsPushedGap ((l ++ [DetLetter.confStep, .mask false true, .confStep] ++ r).map .det) := by
  refine ⟨_, u, rfl, ?_, .inl hu⟩
  rw [← detNormalForm_eq_of_collapseSteps h]
  simp only [detNormalForm_append, detNormalForm_eq_of_collapseSteps reflectSteps]

private theorem short_gap {w : OpenPath} (hw : IsPushedGap w) :
    ∃ g u : List DetLetter, w = g.map .det ∧ detNormalForm g = detNormalForm u ∧
      u.length ≤ 6 ∧ (IsTwoUShiftedGap (u.map .det) ∨ IsTranslatedGap (u.map .det)) := by
  obtain ⟨g, v, rfl, he, hv | hv⟩ := hw
  · obtain ⟨u, hu, hl, hs⟩ := pack_shifted hv
    exact ⟨g, u, rfl, he.trans hu, hl, .inl hs⟩
  · refine ⟨g, v, rfl, he, ?_, .inr hv⟩
    rw [← List.length_map (f := OpenLetter.det)]
    rcases hv with h | h | h <;> rw [h] <;> decide


private theorem transfer {P : OpenPath → Prop} (hp : OpenWordCancellationOn P) :
    OpenWordCancellationOn fun w => ∃ (x y : OpenPath) (g u : List DetLetter),
      w = x ++ g.map .det ++ y ∧ detNormalForm g = detNormalForm u ∧ u.length ≤ 6 ∧
        P (x ++ u.map .det ++ y) := by
  obtain ⟨C, B, hc, hb, h⟩ := hp
  refine ⟨C * B ^ 6 + 12696, max B 64, by positivity, hb.trans (le_max_left _ _), ?_⟩
  rintro _ ⟨x, y, g, u, rfl, he, hl, hw⟩ F _ _ _ hq hchar
  let L := wordComplexity (x ++ g.map .det ++ y)
  let M := max B 64
  have hd := Row5OddInversionCovarianceClosure.trace_diff hq x y he
  have ht := h _ hw F hq hchar
  have hs := sqrt_card_le_card_units hq
  rw [card_units_real hq] at hs
  have hx := (openPathNormBound_le x).1
  have hy := (openPathNormBound_le y).1
  have hn := Row5OddInversionCovarianceClosure.budget x y
    (g := g) (u := u) (by omega)
  have hm : (64 : ℝ) ^ L ≤ M ^ L := pow_le_pow_left₀ (by norm_num) (le_max_right _ _) _
  have hd' := hd.trans ((div_le_div_of_nonneg_left (by positivity)
    (by positivity : 0 < Real.sqrt (Fintype.card F)) hs).trans
    (div_le_div_of_nonneg_right ((show _ ≤ _ from
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2)) hx) hy).trans
      (hn.trans (mul_le_mul_of_nonneg_left hm (by norm_num)))) (Real.sqrt_nonneg _)))
  have hL : wordComplexity (x ++ u.map .det ++ y) ≤ 6 + L := by
    simp only [L, wordComplexity_append, wordComplexity_map_det]
    omega
  have hpow : B ^ wordComplexity (x ++ u.map .det ++ y) ≤ B ^ 6 * M ^ L := by
    refine (pow_le_pow_right₀ hb hL).trans ?_
    rw [pow_add]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) (le_max_left _ _) _)
      (by positivity)
  have ht' := ht.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hpow hc.le) (Real.sqrt_nonneg _))
  have ha := abs_sub_abs_le_abs_sub (openPathNormTrace F hq (x ++ g.map .det ++ y))
    (openPathNormTrace F hq (x ++ u.map .det ++ y))
  refine (sub_le_iff_le_add.mp (ha.trans hd')).trans ((add_le_add le_rfl ht').trans_eq ?_)
  dsimp only [M, L]
  ring

theorem openWordCancellationOn_pushed :
    OpenWordCancellationOn (RotClosure (MellinGapShape IsPushedGap)) := by
  apply openWordCancellationOn_rotClosure
  refine (transfer (openWordCancellationOn_or openWordCancellationOn_shiftedLegendre
    openWordCancellationOn_translated)).mono ?_
  rintro _ ⟨w, hw, h⟩
  obtain ⟨g, u, rfl, he, hl, hu⟩ := short_gap hw
  rcases h with ⟨a, b, rfl⟩ | ⟨a, b, c, d, rfl⟩
  · refine ⟨[.mellin a b], [], g, u, by simp, he, hl, ?_⟩
    simp only [List.append_nil, List.cons_append, List.nil_append]
    rcases hu with h | h
    · exact .inl (RotClosure.self ⟨_, h, .inl ⟨a, b, rfl⟩⟩)
    · exact .inr (RotClosure.self ⟨_, h, .inl ⟨a, b, rfl⟩⟩)
  · refine ⟨[.mellin a b], [.mellin c d], g, u, rfl, he, hl, ?_⟩
    rcases hu with h | h
    · exact .inl (RotClosure.self ⟨_, h, .inr ⟨a, b, c, d, rfl⟩⟩)
    · exact .inr (RotClosure.self ⟨_, h, .inr ⟨a, b, c, d, rfl⟩⟩)

theorem pushed_of_translated {g : OpenPath} (hg : IsTranslatedGap g) : IsPushedGap g := by
  rcases hg with rfl | rfl | rfl
  · exact ⟨[.confStep, .mask false true, .confStep], _, rfl, rfl, .inr (.inl rfl)⟩
  · exact ⟨[.mask false true, .confStep, .mask false true, .confStep], _, rfl, rfl,
      .inr (.inr (.inl rfl))⟩
  · exact ⟨[.confStep, .mask false true, .confStep, .mask false true], _, rfl, rfl,
      .inr (.inr (.inr rfl))⟩

theorem translated_examples :
    (AdmissibleOpenPath [.mellin 1 0, .det .confStep, .det (.mask false true), .det .confStep] ∧
      IsTranslatedGap [.det .confStep, .det (.mask false true), .det .confStep]) ∧
    (AdmissibleOpenPath [.mellin 1 0, .det (.mask false true), .det .confStep,
      .det (.mask false true), .det .confStep] ∧
      IsTranslatedGap [.det (.mask false true), .det .confStep,
        .det (.mask false true), .det .confStep]) := by
  refine ⟨⟨⟨⟨_, List.mem_cons_self, rfl⟩, ?_⟩, .inl rfl⟩,
    ⟨⟨⟨_, List.mem_cons_self, rfl⟩, ?_⟩, .inr (.inl rfl)⟩⟩ <;> simp [AdmissibleFrom]

/-- Only the balanced, centered branch uses the marginal hypothesis. -/
def IsWave55ClosedPath (w : OpenPath) : Prop :=
  IsShiftedLegendreShape w ∨ IsOddInversionCovPath w ∨ IsEvenInversionCovPath w ∨
    (Row5PureCovariantMarginalClosure.Balanced w ∧ Centered w) ∨
      RotClosure (MellinGapShape IsPushedGap) w

theorem translated_paths_closed {g : OpenPath} (hg : IsTranslatedGap g) (a b c d : ℕ) :
    IsWave55ClosedPath (.mellin a b :: g) ∧
      IsWave55ClosedPath (.mellin a b :: (g ++ [.mellin c d])) := by
  have h := pushed_of_translated hg
  constructor
  · exact .inr (.inr (.inr (.inr (RotClosure.self ⟨g, h, .inl ⟨a, b, rfl⟩⟩))))
  · exact .inr (.inr (.inr (.inr (RotClosure.self ⟨g, h, .inr ⟨a, b, c, d, rfl⟩⟩))))

theorem openWordCancellationOn_wave55 (hm : Mellin.MellinMarginalStmt) :
    OpenWordCancellationOn IsWave55ClosedPath :=
  openWordCancellationOn_or openWordCancellationOn_shiftedLegendre
    (openWordCancellationOn_or openWordCancellationOn_oddInversionCov
      (openWordCancellationOn_or openWordCancellationOn_evenInversionCov
        (openWordCancellationOn_or (cancellation_of_marginal hm) openWordCancellationOn_pushed)))

def IsPostWave55ResidualMellinOnlyPath (w : OpenPath) : Prop :=
  IsPostTwoUCollapseResidualMellinOnlyPath w ∧ ¬ IsWave55ClosedPath w

theorem openWordCancellationOn_postTwoU_of_postWave55 (hm : Mellin.MellinMarginalStmt)
    (hr : OpenWordCancellationOn IsPostWave55ResidualMellinOnlyPath) :
    OpenWordCancellationOn IsPostTwoUCollapseResidualMellinOnlyPath := by
  refine (openWordCancellationOn_or (openWordCancellationOn_wave55 hm) hr).mono fun w hw => ?_
  by_cases h : IsWave55ClosedPath w
  · exact .inl h
  · exact .inr ⟨hw, h⟩

theorem cliqueBound_c68634297_of_marginal_and_postWave55Residual
    (hmarg : Mellin.MellinMarginalStmt)
    (hres : OpenWordCancellationOn IsPostWave55ResidualMellinOnlyPath) :
    paleyCliqueConst ≤ ((Real.sqrt (4 * (35330 / 100000 : ℝ) / 3) : ℝ) : EReal) ∧
      Real.sqrt (4 * (35330 / 100000 : ℝ) / 3) < (68634297 / 100000000 : ℝ) :=
  cliqueBound_c68634297_of_marginal_and_postTwoUCollapseResidual hmarg
    (openWordCancellationOn_postTwoU_of_postWave55 hmarg hres)

theorem cliqueBound_c68634297_of_marginal_and_postWave55Residual_decimal
    (hmarg : Mellin.MellinMarginalStmt)
    (hres : OpenWordCancellationOn IsPostWave55ResidualMellinOnlyPath) :
    paleyCliqueConst ≤ ((Real.sqrt (4 * (0.35330 : ℝ) / 3) : ℝ) : EReal) ∧
      Real.sqrt (4 * (0.35330 : ℝ) / 3) < 0.68634297 :=
  frozen_decimal_iff.mpr
    (cliqueBound_c68634297_of_marginal_and_postWave55Residual hmarg hres)

theorem residualTwoUPath_removed :
    IsPostTwoUCollapseResidualMellinOnlyPath residualTwoUPath ∧
      ¬ IsPostWave55ResidualMellinOnlyPath residualTwoUPath :=
  ⟨isPostTwoUResidual_residualTwoUPath, fun h =>
    Row5TwoUShiftedLegendre.residualTwoUPath_closed.2 ⟨h.1, fun hs => h.2 (.inl hs)⟩⟩

theorem postWitnessPath_removed : ¬ IsPostWave55ResidualMellinOnlyPath postWitnessPath :=
  fun h => h.2 (.inr (.inl postWitnessPath_closed.2.1))

theorem evenWitnessPath_removed : ¬ IsPostWave55ResidualMellinOnlyPath evenWitnessPath :=
  fun h => h.2 (.inr (.inr (.inl evenWitnessPath_closed)))

private theorem interior {r : OpenPath} (h : OpenLetter.mellin 1 0 ∈ r.tail.dropLast) :
    ¬ MellinGapShape IsTwoUShiftedGap r ∧ ¬ MellinGapShape IsPushedGap r := by
  have aux (G : OpenPath → Prop) (hg : ∀ g, G g → ∃ l : List DetLetter, g = l.map .det) :
      ¬ MellinGapShape G r := by
    rintro ⟨g, he, hw⟩
    obtain ⟨l, rfl⟩ := hg g he
    rcases hw with ⟨a, b, rfl⟩ | ⟨a, b, c, d, rfl⟩
    · have ht := List.mem_of_mem_dropLast h
      simp at ht
    · simp at h
  constructor
  · apply aux
    intro g hg
    rcases hg with ⟨l, s, _, _, _, he | he⟩ | ⟨l, s, _, _, _, he | he⟩ |
      ⟨l, s, i, e, _, _, _, he⟩ <;> exact ⟨_, he⟩
  · exact aux _ fun _ ⟨g, _, he, _⟩ => ⟨g, he⟩

theorem cycleWitnessPath_postWave55 :
    IsMellinOnlyPath cycleWitnessPath ∧ AdmissibleOpenPath cycleWitnessPath ∧
      IsPostWave55ResidualMellinOnlyPath cycleWitnessPath := by
  obtain ⟨hm, ha, ⟨hp, ho⟩, he⟩ := cycleWitnessPath_residual
  refine ⟨hm, ha, hp, ?_⟩
  rintro (hs | h | h | h | hs)
  · rcases rotClosure_seven hs with h | h | h | h | h | h | h <;>
      exact (interior (by simp)).1 h
  · exact ho h
  · exact he h
  · exact h.1.1 (.det (.mask false true)) (by simp)
  · rcases rotClosure_seven hs with h | h | h | h | h | h | h <;>
      exact (interior (by simp)).2 h

open MellinOpenWord

abbrev shortCycle : OpenPath :=
  [.mellin 1 0, .det (.perm permRr), .mellin 1 0, .det (.perm permRj)]

private theorem exclude_four {r : OpenPath} (hj : .det (.perm permRj) ∈ r)
    (hc : countMellin r ≠ 1) (hi : OpenLetter.mellin 1 0 ∈ r.tail.dropLast)
    (hm : ∃ s ∈ r.dropLast.dropLast, ¬ dilationLetter s)
    (h₁ : r.tail ∉ collapsingGaps) (h₂ : r.tail.dropLast ∉ collapsingGaps)
    (hl : r.length = 4) : Excluded r := by
  obtain ⟨s, hs, hn⟩ := hm
  have ht := List.mem_of_mem_dropLast hi
  refine excluded_of_core (not_closed_marginal_of hj (not_singleGapShape_of_countMellin hc)
    (not_singleGapShape_of_countMellin hc) (not_dilationPermShape_of_mem hn hs) ?_ ?_)
    h₁ h₂ (.inl ht) (.inl (.inl hi))
  · rintro ⟨a, b, c, d, g, _, _, rfl⟩
    simp at hi
  · rintro ⟨a, b, c, d, e, rfl⟩
    simp at hl

theorem shortCycle_residual :
    IsMellinOnlyPath shortCycle ∧ AdmissibleOpenPath shortCycle ∧
      IsPostWave55ResidualMellinOnlyPath shortCycle := by
  have hm : IsMellinOnlyPath shortCycle := fun s hs d h => by subst h; simp at hs
  have ha : AdmissibleOpenPath shortCycle := by
    refine ⟨⟨_, List.mem_cons_self, rfl⟩, ?_⟩
    simp only [AdmissibleFrom, isOutsidePairStabGap, inPairStabGap, List.nil_append]
    decide
  have hx : ∀ x y : OpenPath, shortCycle = x ++ y → Excluded (y ++ x) := by
    intro x y e
    by_contra hn
    rcases rotClosure_four (P := fun r => ¬ Excluded r) ⟨x, y, e, hn⟩ with h | h | h | h <;>
      apply h <;> refine exclude_four (by simp) (by decide) (by simp) ?_
        (by simp [collapsingGaps, witnessGap, gapPath])
        (by simp [collapsingGaps, witnessGap, gapPath]) rfl <;>
      simp [dilationLetter]
  have hn : net shortCycle ^ 2 ≠ 1 := by decide
  refine ⟨hm, ha, ⟨isPostSingleUResidual_of hm ha (.inr (by decide)) hx, ?_⟩, ?_⟩
  · intro h
    rcases rotClosure_four h with h | h | h | h <;>
      exact not_twoUCollapseShape_of_blocks (by decide) h
  rintro (hs | h | h | h | hs)
  · rcases rotClosure_four hs with h | h | h | h <;> exact (interior (by simp)).1 h
  · exact hn (net_square (.inl h))
  · exact hn (net_square (.inr h))
  · have h' := h.1.1 (.det (.perm permRr)) (by simp)
    exact absurd h' (by change ¬ (permRr = 1 ∨ permRr = permRj); decide)
  · rcases rotClosure_four hs with h | h | h | h <;> exact (interior (by simp)).2 h

private theorem short_single {w : OpenPath} {a b : ℕ} (ha : 0 < a + b) (l r : DetLetter)
    (cut : ∀ P : OpenPath → Prop, P [.mellin a b, .det l, .det r] → RotClosure P w)
    (last : ∀ P : OpenPath → Prop, P [.det r, .mellin a b, .det l] → RotClosure P w)
    (hc : ¬ IsClosedMellinOnlyPath w) (hm : ¬ IsMarginalMellinOnlyPath w)
    (hu : ¬ IsSingleUClosedShape w) : False := by
  have hn : ¬ EvenLabels (detNormalForm [l, r]) := fun h =>
    hm (cut MarginalShape (.inl ⟨[], [l, r], a, b, ha, h, rfl⟩))
  cases l <;> cases r
  all_goals try solve
    | apply hn
      simp [EvenLabels, detNormalForm, detNormalFormMul, detNormalFormOfLetter,
        detNormalFormOne, reduceWord, reduceStep]
  · rename_i x y
    cases y
    · cases x <;> exact hn (by unfold EvenLabels; decide)
    · apply hu
      apply cut
      refine ⟨_, ⟨[.mask x true, .confStep], rfl, (x, true), (false, false), 1,
        ⟨[], ?_, .inl ⟨rfl, rfl⟩⟩, ?_⟩, .inl ⟨a, b, rfl⟩⟩
      · cases x <;> rfl
      · cases x <;> decide
  · rename_i π
    by_cases he : π = 1
    · subst π
      exact hn (by unfold EvenLabels; decide)
    apply hc
    apply last
    exact .inr (.inr (.inr (.inr (.inl ⟨[.det .confStep, .mellin a b], π,
      by simp [dilationLetter], he, .inr rfl⟩))))
  · exact hn (by unfold EvenLabels; decide)

private theorem short_pair {a b c d : ℕ} (l : DetLetter) (ho : isOutsidePairStabGap [l])
    (hc : ¬ IsClosedMellinOnlyPath [.mellin a b, .det l, .mellin c d]) : False := by
  cases l with
  | confStep => exact ho (by unfold inPairStabGap; decide)
  | mask x y =>
    cases y
    · cases x <;> exact ho (by unfold inPairStabGap; decide)
    · exact hc (RotClosure.self (.inr (.inr (.inr (.inr (.inr (.inr ⟨a, b, c, d, x, rfl⟩)))))))
  | perm π =>
    have hn : π ≠ 1 := by
      rintro rfl
      exact ho (by unfold inPairStabGap; decide)
    apply hc
    exact RotClosure.self (.inr (.inr (.inr (.inr (.inr (.inl
      ⟨a, b, c, d, [.perm π], by simp [IsMaskPermList], by simpa [gapPerm], rfl⟩))))))

private theorem one_label (l : DetLetter) : EvenLabels (detNormalForm [l]) := by
  cases l <;> simp [EvenLabels, detNormalForm, detNormalFormMul, detNormalFormOfLetter,
    detNormalFormOne, reduceWord, reduceStep]

/-- Minimality is by number of letters, with arbitrary Mellin indices and permutations. -/
theorem shortCycle_minimal {w : OpenPath} (hw : IsPostWave55ResidualMellinOnlyPath w) :
    shortCycle.length ≤ w.length := by
  have hr : IsResidualMellinOnlyPath w := by
    rcases hw.1.1.1 with h | h <;> exact h.1.1
  obtain ⟨hm, ⟨hi, ha⟩, hc, hn⟩ := hr
  have hu := hw.1.1.2
  have hem : ¬ isOutsidePairStabGap [] := fun h => h (by unfold inPairStabGap; decide)
  change 4 ≤ w.length
  by_contra hs
  rcases w with _ | ⟨s, _ | ⟨t, _ | ⟨u, _ | ⟨v, w⟩⟩⟩⟩
  · simp [HasOpenInsertion] at hi
  · cases s
    · simp [HasOpenInsertion, OpenLetter.isInsertion] at hi
    · exact hm _ List.mem_cons_self _ rfl
    · rename_i a b
      exact hn (RotClosure.self (.inl ⟨[], [], a, b, ha.1,
        by simp [EvenLabels, detNormalForm, detNormalFormOne], rfl⟩))
  · cases s <;> cases t
    all_goals try solve | simp [HasOpenInsertion, OpenLetter.isInsertion] at hi
    all_goals try solve | simp [IsMellinOnlyPath] at hm
    all_goals simp only [AdmissibleFrom, List.nil_append] at ha
    · rename_i l a b
      exact hn (RotClosure.self (.inl ⟨[l], [], a, b, ha.1, one_label l, rfl⟩))
    · rename_i a b l
      exact hn (RotClosure.self (.inl ⟨[], [l], a, b, ha.1, one_label l, rfl⟩))
    · exact hem (ha.2.2.2.1 trivial)
  · cases s <;> cases t <;> cases u
    all_goals try solve | simp [HasOpenInsertion, OpenLetter.isInsertion] at hi
    all_goals try solve | simp [IsMellinOnlyPath] at hm
    all_goals simp only [AdmissibleFrom, List.nil_append] at ha
    · rename_i l r a b
      exact short_single ha.1 l r
        (fun _ h => ⟨[.det l, .det r], [.mellin a b], rfl, h⟩)
        (fun _ h => ⟨[.det l], [.det r, .mellin a b], rfl, h⟩) hc hn hu
    · rename_i r a b l
      exact short_single ha.1 l r
        (fun _ h => ⟨[.det r], [.mellin a b, .det l], rfl, h⟩)
        (fun _ h => RotClosure.self h) hc hn hu
    · exact hem (ha.2.2.2.1 trivial)
    · rename_i a b l r
      exact short_single ha.1 l r (fun _ h => RotClosure.self h)
        (fun _ h => ⟨[.mellin a b, .det l], [.det r], rfl, h⟩) hc hn hu
    · exact short_pair _ (ha.2.2.2.1 trivial) hc
    · exact hem (ha.2.2.2.1 trivial)
    · exact hem (ha.2.2.2.1 trivial)
  · simp at hs

end Paley.Arithmetic.Row5UnifiedClosureAndResidualPush
