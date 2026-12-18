/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.Row5MellinCommutationCollapse
import all Paley.Arithmetic.Row5MellinCommutationCollapse
import all Paley.Arithmetic.Row5UnifiedClosureAndResidual
import all Paley.Arithmetic.Row5EvenInversionAndPureCovariantClosure
import all Paley.Arithmetic.Row5TwoUShiftedLegendre
import all Paley.Arithmetic.Row5PureCovariantMarginalClosure
import Mathlib.Tactic

/-!
# Balanced cuts and sliding Mellin operators across conference steps

The inversion bit determines which reflection preserves the cubic sum.
The square in the weight removes the missing point of the permutation matrix.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

noncomputable section

namespace Paley.Arithmetic.Row5CycleWitnessAndBalancedCovClosure

open Paley.FreeProb Row5ExactFrozen Row5ResidualSingleMellin Row5AllSingleUClosed
open Row5TwoUCollapse AppendixAAdmissible AppendixAMellinStep AppendixAMellinMulti
open Paley.FreeProb.Row5PunctureAndRuleCombinatorics AppendixAColumnL2 AppendixAL2
open MellinOnlyPathClassification Paley.FreeProb.Row5FromMellinOnlyOpenWord
open Row5EvenInversionAndPureCovariantClosure Row5PureCovariantMarginalClosure
open Row5UnifiedClosureAndResidualPush

open Row5MellinCommutationCollapsePush Row5TwoUShiftedLegendre
open Row5OddInversionCovarianceClosure MellinOpenWord

section Field

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
variable (hq : Fintype.card K % 4 = 1)

local notation "χ" => fun z : K => (quadraticChar K z : ℝ)
local notation "q" => (Fintype.card K : ℝ)
local notation "J" => permTorusMat K permRj
section Entries
local notation "R" => permTorusMat K permRr
local notation "D" => maskMat K false true

open Polynomial

def axis (b : Bool) : Pair := if b then (0, 1) else (1, 0)

def cycleBlock (i b : Bool) :=
  (if i then J else 1) * (R * (mellinOp K hq (axis b).1 (axis b).2 * D))

def missing (i : Bool) (t : K) : K[X] :=
  if i then 1 - C t⁻¹ * X else X - C t

def parameter (i : Bool) (t : K) : K[X] :=
  (if i then X else 1) * missing i t

def cycleWeight (i b : Bool) (t : K) : K[X] :=
  (X - C 1) * (X * (1 - parameter i t) * missing i t ^ 2 *
    (if b then parameter i t else 1))

private theorem entry (b : Bool) (y x : Kˣ) :
    (mellinOp K hq (axis b).1 (axis b).2 * D) y x⁻¹ =
      q⁻¹ * χ (((x : K) - 1) * x * (1 - y * (x : K)) *
        (if b then y * (x : K) else 1)) * cubic (y * (x : K)) := by
  have hd : χ (1 - (x : K)⁻¹) = χ ((x : K) - 1) * χ x := by
    dsimp only
    rw [show 1 - (x : K)⁻¹ = ((x : K) - 1) * (x : K)⁻¹ by field_simp,
      map_mul, Int.cast_mul, quadraticChar_inv_real _ x.ne_zero]
  rw [maskMat, Matrix.mul_diagonal, ← Matrix.transpose_apply (mellinOp K hq (axis b).1 (axis b).2),
    mellinOp_transpose, maskVal]
  cases b <;>
    simp only [axis, Bool.false_eq_true, ite_false, ite_true, mellinOp_one_zero_eq hq,
      mellinOp_zero_one_eq hq, convMat_apply, quadKer, legendreKer, inv_inv, Units.val_mul,
      Units.val_inv_eq_inv_val, hd, LegendreSecondMoment.legendreTraceSum, Int.cast_sum,
      cubic, map_mul, Int.cast_mul, map_one, Int.cast_one] <;> ring

private theorem block_entry (i b : Bool) (t x : Kˣ) :
    cycleBlock hq i b (t * x⁻¹) x⁻¹ =
      q⁻¹ * (χ ((cycleWeight i b (t : K)).eval (x : K)) *
        cubic ((parameter i (t : K)).eval (x : K))) := by
  let u := if i then (t * x⁻¹)⁻¹ else t * x⁻¹
  let A := parameter i (t : K)
  let B := missing i (t : K)
  have ha : A.eval (x : K) = (1 - (u : K)) * x := by
    cases i <;> simp [A, parameter, missing, u, Units.val_inv_eq_inv_val] <;>
      field_simp
  have hb : B.eval (x : K) = 0 ↔ 1 - (u : K) = 0 := by
    rw [iff_comm, ← mul_eq_zero_iff_right x.ne_zero, ← ha]
    cases i <;> simp [A, B, parameter, x.ne_zero]
  have he : cycleBlock hq i b (t * x⁻¹) x⁻¹ =
      (R * (mellinOp K hq (axis b).1 (axis b).2 * D)) u x⁻¹ := by
    cases i <;> simp [cycleBlock, u, permRj_mul_apply]
  rw [he, Matrix.mul_apply]
  simp only [AppendixASheaf.permTorusMat_permRr_apply, ite_mul, one_mul, zero_mul]
  change _ = q⁻¹ * (χ (eval (x : K) ((X - C 1) * (X * (1 - A) * B ^ 2 *
    (if b then A else 1)))) * cubic (A.eval (x : K)))
  by_cases hu : 1 - (u : K) = 0
  · cases b <;> simp [hu, hb.mpr hu, Units.ne_zero]
  let y := Units.mk0 _ hu
  rw [Finset.sum_eq_single y (fun z _ hz =>
    ite_eq_right fun h : (z : K) = 1 - u => hz (Units.ext h)) (by simp),
    ite_eq_left (show (y : K) = 1 - u from rfl), entry]
  change A.eval (x : K) = (y : K) * x at ha
  have hs : χ (B.eval (x : K) ^ 2) = 1 := by
    dsimp only
    rw [sq, map_mul, Int.cast_mul, quadraticChar_mul_self_unit _ (mt hb.mp hu)]
  cases b <;> simp only [ite_true, Bool.false_eq_true, ite_false, eval_mul, eval_sub,
    eval_C, eval_X, eval_one, ha, eval_pow, map_mul, Int.cast_mul, hs] <;> ring

theorem diagSum_cycleBlock (i b : Bool) (t : Kˣ) :
    diagSum (cycleBlock hq i b) t = q⁻¹ *
      ∑ z : K, χ ((cycleWeight i b (t : K)).eval z) * cubic ((parameter i (t : K)).eval z) := by
  have h := sum_units_eq_sub (fun z : K =>
    χ ((cycleWeight i b (t : K)).eval z) * cubic ((parameter i (t : K)).eval z))
  rw [show (cycleWeight i b (t : K)).eval 0 = 0 by cases b <;> simp [cycleWeight],
    show χ 0 = 0 by simp, zero_mul, sub_zero] at h
  rw [diagSum, ← h, Finset.mul_sum]
  exact (Fintype.sum_equiv (Equiv.inv _) _ _ (fun x => (block_entry hq i b t x).symm)).symm

end Entries

open Polynomial

omit [Fintype K] [DecidableEq K] in
private theorem degree_cycle (i b : Bool) (t : K) :
    (cycleWeight i b t).natDegree ≤ (if b then 8 else 6) := by
  have hx := natDegree_X_le (R := K)
  have hm : (missing i t).natDegree ≤ 1 := by
    cases i
    · exact (natDegree_X_sub_C t).le
    · exact natDegree_sub_le_of_le (natDegree_one (R := K)).le
        ((natDegree_C_mul_le _ _).trans hx)
  have ha : (parameter i t).natDegree ≤ 2 :=
    natDegree_mul_le_of_le (show (if i then (X : K[X]) else 1).natDegree ≤ 1 by
      split <;> simp) hm
  have h := natDegree_mul_le_of_le (natDegree_mul_le_of_le hx
    (natDegree_sub_le_of_le (natDegree_one (R := K)).le ha)) (natDegree_pow_le_of_le 2 hm)
  cases b
  · exact natDegree_mul_le_of_le (natDegree_X_sub_C (1 : K)).le
      (natDegree_mul_le_of_le h (natDegree_one (R := K)).le)
  · exact natDegree_mul_le_of_le (natDegree_X_sub_C (1 : K)).le (natDegree_mul_le_of_le h ha)

include hq in
private theorem reflection (i b : Bool) {t : K} (ht : t ≠ 0) (hn : t ≠ 1)
    (he : if i then t ≠ 2 else 2 * t ≠ 1) (hbig : 32 < Real.sqrt q) :
    |∑ z : K, χ ((cycleWeight i b t).eval z) * cubic ((parameter i t).eval z)| ≤
      2 * ((cycleWeight i b t).natDegree : ℝ) * q := by
  let A := parameter i t
  let B := missing i t
  let S := cycleWeight i b t
  let T := C (if i then t else 1 + 2 * t) - X
  let P := X * (1 - A) * B ^ 2 * (if b then A else 1)
  have h₀ : A ∣ S := by
    cases i
    · refine ⟨(X - C 1) * X * (1 - A) * B * (if b then A else 1), ?_⟩
      change (X - C 1) * P = (1 * B) * _
      unfold P
      ring
    · refine ⟨(X - C 1) * (1 - A) * B * (if b then A else 1), ?_⟩
      change (X - C 1) * P = (X * B) * _
      unfold P
      ring
  have h₁ : A - 1 ∣ S := by
    refine ⟨-(X - C 1) * X * B ^ 2 * (if b then A else 1), ?_⟩
    change (X - C 1) * P = _
    unfold P
    ring
  have hp (x : K) (hx : x ≠ 0) (ha : A.eval x ≠ 0) (ha' : A.eval x ≠ 1) :
      P.eval x ≠ 0 := by
    have hb : B.eval x ≠ 0 := by
      intro h
      exact ha (by simp only [A, parameter, eval_mul, show (missing i t).eval x = 0 from h,
        mul_zero])
    have hf : eval x (if b then A else 1) ≠ 0 := by split <;> simp [ha]
    unfold P
    rw [eval_mul, eval_mul, eval_mul, eval_X, eval_sub, eval_one, eval_pow]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hx (sub_ne_zero.mpr ha'.symm))
      (pow_ne_zero _ hb)) hf
  have hr (x : K) : A.eval (T.eval x) = if i then A.eval x else 1 - A.eval x := by
    cases i <;> simp [A, T, parameter, missing] <;> field_simp <;> ring
  have ha : A.eval 1 ≠ 0 ∧ A.eval 1 ≠ 1 := by
    cases i <;> simp [A, parameter, missing, sub_ne_zero.mpr hn.symm, ht,
      sub_ne_zero.mpr (show (1 : K) ≠ t⁻¹ by simpa using hn)]
  have hm : S.eval (T.eval 1) ≠ 0 := by
    have hx : T.eval 1 ≠ 0 ∧ T.eval 1 ≠ 1 := by
      cases i
      · simpa [T, ht, two_ne_zero_of_card hq] using
          (show 2 * t ≠ 1 from he)
      · simp only [T, ite_true, eval_sub, eval_C, eval_X]
        exact ⟨sub_ne_zero.mpr hn, fun h => (show t ≠ 2 from he) (by linear_combination h)⟩
    change eval _ ((X - C 1) * P) ≠ 0
    rw [eval_mul, eval_sub, eval_X, eval_C]
    apply mul_ne_zero (sub_ne_zero.mpr hx.2)
    apply hp _ hx.1 <;> rw [hr] <;> split <;> simp [ha, sub_ne_zero.mpr ha.2.symm]
  have hd : S.natDegree ≤ 14 :=
    (degree_cycle i b t).trans (by split <;> decide)
  obtain ⟨x, hx, hy, hs⟩ := sign_pair_map hq hbig T
    (by unfold T; rw [← natDegree_neg, neg_sub, natDegree_X_sub_C]) hd
    (show S = (X - C 1) * P from rfl) (hp 1 one_ne_zero ha.1 ha.2) hm
  refine abs_sum_shifted_cubic_le (Basic.ringChar_ne_two_of_card_mod_four hq) h₀ h₁
    ⟨x, _, hx, hy, ?_, hs⟩
  rw [hr]
  split
  · rfl
  have h := AppendixAS3.legendreV_one_sub hq (A.eval x)
  unfold LegendreSymPower.legendreV at h
  exact ((div_left_inj₀ (by positivity : Real.sqrt q ≠ 0)).mp h).symm

theorem abs_diagSum_cycleBlock_large (i b : Bool) (t : Kˣ) (hn : (t : K) ≠ 1)
    (he : if i then (t : K) ≠ 2 else 2 * (t : K) ≠ 1) (hbig : 32 < Real.sqrt q) :
    |diagSum (cycleBlock hq i b) t| ≤ if b then 16 else 12 := by
  rw [diagSum_cycleBlock, abs_mul, abs_of_pos (by positivity : 0 < q⁻¹)]
  refine (mul_le_mul_of_nonneg_left (reflection hq i b t.ne_zero hn he hbig)
    (by positivity : 0 ≤ q⁻¹)).trans ?_
  rw [mul_left_comm, inv_mul_cancel₀ (by positivity : q ≠ 0), mul_one]
  have hd := degree_cycle i b (t : K)
  refine (mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ) |>.mpr hd)
    (by norm_num : (0 : ℝ) ≤ 2)).trans ?_
  cases b <;> norm_num

theorem abs_diagSum_cycleBlock (i b : Bool) (t : Kˣ) :
    |diagSum (cycleBlock hq i b) t| ≤ 2 * Real.sqrt q := by
  rw [diagSum_cycleBlock, abs_mul, abs_of_pos (by positivity : 0 < q⁻¹),
    inv_mul_le_iff₀ (by positivity : 0 < q)]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
  refine Finset.sum_le_sum fun x _ => ?_
  by_cases hx : (parameter i (t : K)).eval x = 0
  · have hz : (cycleWeight i b (t : K)).eval x = 0 := by
      simp only [parameter, eval_mul, mul_eq_zero] at hx
      rw [cycleWeight, eval_mul, eval_mul, eval_mul, eval_mul, eval_X, eval_pow]
      rcases hx with hx | hx
      · cases i <;> simp at hx
        simp [hx]
      · simp [hx]
    rw [hz, show χ 0 = 0 by simp, zero_mul, abs_zero]
    positivity
  rw [abs_mul]
  exact (mul_le_mul (abs_quadraticChar_le_one _) (abs_cubic hq hx)
    (abs_nonneg _) zero_le_one).trans_eq (one_mul _)

theorem abs_diagSum_cycleBlock_good (i b : Bool) (t : Kˣ) (hn : (t : K) ≠ 1)
    (he : if i then (t : K) ≠ 2 else 2 * (t : K) ≠ 1) :
    |diagSum (cycleBlock hq i b) t| ≤ 64 := by
  rcases le_or_gt (Real.sqrt q) 32 with h | h
  · linarith [abs_diagSum_cycleBlock hq i b t]
  exact (abs_diagSum_cycleBlock_large hq i b t hn he h).trans (by split <;> norm_num)

theorem cycle_energy (i b : Bool) :
    ∑ t, diagSum (cycleBlock hq i b) t ^ 2 ≤ 65 ^ 2 * q := by
  let u := Units.mk0 (2 : K) (two_ne_zero_of_card hq)
  let bad : Finset Kˣ := {1, if i then u else u⁻¹}
  have hcard : bad.card ≤ 2 :=
    (Finset.card_insert_le _ _).trans (by simp)
  let D := diagSum (cycleBlock hq i b)
  have hgood (t : Kˣ) (ht : t ∉ bad) : |D t| ≤ 64 := by
    simp only [bad, Finset.mem_insert, Finset.mem_singleton, not_or] at ht
    apply abs_diagSum_cycleBlock_good hq i b t (fun h => ht.1 (Units.ext h))
    cases i
    · change 2 * (t : K) ≠ 1
      intro h
      apply ht.2
      change t = u⁻¹
      exact Units.ext (show (t : K) = (2 : K)⁻¹ from
        eq_inv_of_mul_eq_one_right h)
    · exact fun h => ht.2 (Units.ext h)
  have hall := abs_diagSum_cycleBlock hq i b
  have h := sum_sq_le_of_exceptional hq (D := fun t => D t / 2) (B := 32) bad
    (fun t ht => by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith only [show |D t| ≤ 64 from hgood t ht])
    (fun t => by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith only [show |D t| ≤ 2 * Real.sqrt q from hall t])
  have hc : (bad.card : ℝ) ≤ 2 := by exact_mod_cast hcard
  simp only [div_pow, ← Finset.sum_div] at h
  change ∑ t, D t ^ 2 ≤ _
  nlinarith [mul_le_mul_of_nonneg_right hc (show 0 ≤ q by positivity)]

private theorem cycle_estimate (i b : Bool)
    {h : Kˣ → ℝ} {β : ℝ}
    (hop : Quartet.matOpNormLe (convMat h) β) :
    |(convMat h * cycleBlock hq i b).trace| / (Fintype.card Kˣ : ℝ) ≤
      163 / 2 * β / Real.sqrt q := by
  have hβ := hop.1
  have hs := Real.sqrt_le_sqrt (cycle_energy hq i b)
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 65 ^ 2), Real.sqrt_sq (by norm_num)] at hs
  refine (div_le_div_of_nonneg_right ((abs_trace_convMat_mul_le_l2 _ _ hop).trans
    (mul_le_mul_of_nonneg_left hs hβ)) card_units_real_pos.le).trans ?_
  rw [card_units_real hq]
  calc β * (65 * Real.sqrt q) / (q - 1) = (65 * β) * (Real.sqrt q / (q - 1)) := by ring
    _ ≤ (65 * β) * ((5 / 4) / Real.sqrt q) :=
      mul_le_mul_of_nonneg_left (sqrt_div_card_sub_one_le hq) (by positivity)
    _ ≤ _ := by
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)

theorem convolution_of_balanced {A : Matrix Kˣ Kˣ ℝ} (ha : Cov false false A) :
    A = convMat (fun t => A 1 t) := by
  ext x y
  simpa [scale, twist, mul_comm] using (ha x y x⁻¹).symm

/-- A balanced prefix can be paired directly with either block, including the one
beginning with inversion. -/
theorem abs_trace_balanced_cycleBlock (i b : Bool) (w : OpenPath)
    (hw : Cov false false (evalOpenPath K hq w)) :
    |(evalOpenPath K hq w * cycleBlock hq i b).trace| / (Fintype.card Kˣ : ℝ) ≤
      163 / 2 * openPathNormBound w / Real.sqrt q := by
  have hop := matOpNormLe_evalOpenPath_uncond hq w
  rw [convolution_of_balanced hw] at hop ⊢
  exact cycle_estimate hq i b hop

private theorem estimate (i b : Bool) {A : Matrix Kˣ Kˣ ℝ} {β : ℝ}
    (ha : Cov i false A) (hop : Quartet.matOpNormLe A β) :
    |(A * cycleBlock hq false b).trace| / (Fintype.card Kˣ : ℝ) ≤
      163 / 2 * β / Real.sqrt q := by
  cases i
  · rw [convolution_of_balanced ha] at hop ⊢
    exact cycle_estimate hq false b hop
  have hj : Cov true false (J) := cov_letter hq
    (s := .det (.perm permRj)) (.inr rfl)
  have hc : Cov false false (A * J) := ha.mul hj
  have he : A * cycleBlock hq false b = A * J * cycleBlock hq true b := by
    simp only [cycleBlock, ite_true, Bool.false_eq_true, ite_false, Matrix.one_mul,
      Matrix.mul_assoc]
    congr 1
    ext x y
    rw [permRj_mul_apply, permRj_mul_apply, inv_inv]
  have hb := Quartet.matOpNormLe_mul hop (matOpNormLe_permTorusMat' permRj)
  rw [mul_one, convolution_of_balanced hc] at hb
  rw [he, convolution_of_balanced hc]
  exact cycle_estimate hq true b hb

def tailBlock (rev b : Bool) : OpenPath :=
  let m := letter (axis b)
  if rev then [.det (.mask false true), m, .det (.perm permRr)]
  else [.det (.perm permRr), m, .det (.mask false true)]

theorem abs_balanced_cut (i rev b : Bool) (w : OpenPath)
    (hw : Cov i false (evalOpenPath K hq w)) :
    |openPathNormTrace K hq (w ++ tailBlock rev b)| ≤
      163 / 2 * openPathNormBound w / Real.sqrt q := by
  rw [openPathNormTrace, abs_div, abs_of_pos card_units_real_pos, evalOpenPath_append]
  have hop := matOpNormLe_evalOpenPath_uncond hq w
  cases rev
  · have he : evalOpenPath K hq (tailBlock false b) = cycleBlock hq false b := by
      simp [tailBlock, cycleBlock, letter, evalOpenPath, evalOpenLetter, evalDetLetter]
    rw [he]
    exact estimate hq i b hw hop
  have he : (evalOpenPath K hq (tailBlock true b)).transpose = cycleBlock hq false b := by
    simp [tailBlock, cycleBlock, letter, evalOpenPath, evalOpenLetter, evalDetLetter,
      Matrix.transpose_mul, mellinOp_transpose, maskMat, Matrix.diagonal_transpose,
      permTorusMat_transpose, show permRr⁻¹ = permRr by decide, Matrix.mul_assoc]
  have ht : Cov i false (evalOpenPath K hq w).transpose := by
    intro x y t
    have h := hw y x (scale i t)
    cases i <;> simpa [scale, twist] using h
  rw [← Matrix.trace_transpose, Matrix.transpose_mul, he, Matrix.trace_mul_comm]
  exact estimate hq i b ht (matOpNormLe_transpose hop)

theorem abs_openPathNormTrace_balanced (w : OpenPath)
    (hw : Cov false false (evalOpenPath K hq w)) :
    |openPathNormTrace K hq (w ++ [.det (.perm permRr), .mellin 1 0,
      .det (.mask false true)])| ≤ 163 / 2 * openPathNormBound w / Real.sqrt q :=
  abs_balanced_cut hq false false false w hw

private abbrev witnessPrefix : OpenPath :=
  [.det .confStep, .det (.perm permRj), .mellin 1 0, .det .confStep]

private theorem witness_cov : Cov true false (evalOpenPath K hq witnessPrefix) := by
  apply cov_path hq (w := witnessPrefix)
  simp [witnessPrefix, IsOddInvDilationLetter]

theorem abs_openPathNormTrace_cycleWitnessPath :
    |openPathNormTrace K hq cycleWitnessPath| ≤ 163 / Real.sqrt q := by
  rw [show cycleWitnessPath = [OpenLetter.mellin 1 0, .det (.mask false true)] ++
    (witnessPrefix ++ [.det (.perm permRr)]) from rfl, openPathNormTrace_append_comm]
  have h := abs_balanced_cut hq true false false witnessPrefix (witness_cov hq)
  rw [show openPathNormBound witnessPrefix = 2 by
    norm_num [witnessPrefix, openPathNormBound, openLetterNormBound],
    div_mul_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)] at h
  exact h

local notation "V" => confTorusOp K

theorem conf_mul_mellinOp (a b : ℕ) :
    V * mellinOp K hq a b = mellinOp K hq b a * V := by
  have he : V = maskMat K true false * convMat (fun t ↦ V 1 t) := by
    ext x y
    rw [maskMat, Matrix.diagonal_mul, convMat_apply, confTorusOp_apply hq,
      confTorusOp_apply hq, Units.val_one, Units.val_mul, Units.val_inv_eq_inv_val]
    simp only [maskVal, ite_true, Bool.false_eq_true, ite_false, mul_one]
    rw [mul_left_comm, ← Int.cast_mul, ← map_mul,
      show (x : K) * (1 - y * (x : K)⁻¹) = x - y by field_simp]
  have hc (f : Kˣ → ℝ) : convMat f * mellinOp K hq a b = mellinOp K hq a b * convMat f := by
    rw [mellinOp_eq_convMat_mellinKernel, convMat_mul, convMat_mul, mconv_comm]
  rw [he, Matrix.mul_assoc, hc, ← Matrix.mul_assoc, mask_d0_mul_mellinMat, Matrix.mul_assoc]

end Field

/-- The prefix may have either inversion parity. In the odd case we insert two
inversions at the cut. The two orientations and both Mellin axes are allowed. -/
def BalancedCycleCore (w : OpenPath) : Prop :=
  ∃ (p : OpenPath) (i rev b : Bool), w = p ++ tailBlock rev b ∧
    ∀ (K : Type) [Field K] [Fintype K] [DecidableEq K] (hq : Fintype.card K % 4 = 1),
      Cov i false (evalOpenPath K hq p)

def IsBalancedCycleCutPath := RotClosure BalancedCycleCore

/-- Conjugating the tail by the quadratic mask moves both masks onto the prefix
after rotation. The two character bits cancel. -/
theorem balancedCycleCut_d0 (p : OpenPath) (i rev b : Bool)
    (hp : ∀ (K : Type) [Field K] [Fintype K] [DecidableEq K] (hq : Fintype.card K % 4 = 1),
      Cov i false (evalOpenPath K hq p)) :
    IsBalancedCycleCutPath
      ((p ++ [.det (.mask true false)]) ++ tailBlock rev b ++ [.det (.mask true false)]) := by
  let d := OpenLetter.det (.mask true false)
  refine ⟨(p ++ [d]) ++ tailBlock rev b, [d], rfl, [d] ++ (p ++ [d]), i, rev, b,
    by simp [List.append_assoc], ?_⟩
  intro K _ _ _ hq
  have hd : Cov false true (evalOpenPath K hq [d]) :=
    cov_path hq (w := [d]) (by simp [d, IsOddInvDilationLetter])
  rw [evalOpenPath_append, evalOpenPath_append]
  cases i <;> exact hd.mul ((hp K hq).mul hd)

theorem cycleWitnessPath_closed : IsBalancedCycleCutPath cycleWitnessPath :=
  ⟨[.mellin 1 0, .det (.mask false true)], witnessPrefix ++ [.det (.perm permRr)],
    rfl, witnessPrefix, true, false, false, rfl, fun _ _ _ _ hq => witness_cov hq⟩

theorem openWordCancellationOn_balancedCycleCut :
    OpenWordCancellationOn IsBalancedCycleCutPath := by
  apply openWordCancellationOn_rotClosure
  refine ⟨163 / 2, 64, by norm_num, by norm_num, ?_⟩
  rintro w ⟨p, i, rev, b, rfl, hp⟩ K _ _ _ hq _
  refine (abs_balanced_cut hq i rev b p (hp K hq)).trans ?_
  rw [wordComplexity_append]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    ((openPathNormBound_le p).2.trans (pow_le_pow_right₀ (by norm_num)
      (Nat.le_add_right _ _))) (by norm_num)) (by positivity)

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
variable (hq : Fintype.card K % 4 = 1)

def SlideLetter (s : OpenLetter) : Prop := s = .det .confStep ∨ BridgeLetter s

def slide : OpenPath → Pair → Pair
  | [], r => r
  | .det .confStep :: g, r => (slide g r).swap
  | .det (.mask true false) :: g, r => (slide g r).swap
  | _ :: g, r => slide g r

theorem slide_mul (g : OpenPath) (hg : ∀ s ∈ g, SlideLetter s) (r : Pair) :
    evalOpenPath K hq g * mellinOp K hq r.1 r.2 =
      mellinOp K hq (slide g r).1 (slide g r).2 * evalOpenPath K hq g := by
  induction g with
  | nil => simp [evalOpenPath, slide]
  | cons s g ih =>
    obtain ⟨hs, ht⟩ := List.forall_mem_cons.mp hg
    rw [evalOpenPath, Matrix.mul_assoc, ih ht, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
    rcases hs with rfl | (rfl | rfl | rfl | rfl)
    · exact congrArg (· * _) (conf_mul_mellinOp hq _ _)
    · exact congrArg (· * _) (mask_d0_mul_mellinMat hq _ _)
    · exact congrArg (· * _) (mellinMat_mul_invPerm hq _ _).symm
    · simp [evalOpenLetter, evalDetLetter, Row5RuleAndCenterClosing.maskMat_false_false,
        slide]
    · simp [evalOpenLetter, evalDetLetter, AppendixAS3.permTorusMat_one_eq, slide]

theorem trace_slide_merge (p r : Pair) (g u : OpenPath) (hg : ∀ s ∈ g, SlideLetter s) :
    openPathNormTrace K hq (letter p :: (g ++ letter r :: u)) =
      ∑ s ∈ degrees p (slide g r), openPathNormTrace K hq (merged s (g ++ u)) := by
  simp only [openPathNormTrace, eval_merged, evalOpenPath_append, evalOpenPath, letter,
    evalOpenLetter]
  rw [← Matrix.mul_assoc (evalOpenPath K hq g), slide_mul hq g hg, Matrix.mul_assoc,
    ← Matrix.mul_assoc, product_sum, Finset.sum_mul, Matrix.trace_sum, Finset.sum_div]

private theorem slide_complexity (p r : Pair) (g u : OpenPath) :
    wordComplexity (letter p :: (letter (slide g r) :: (g ++ u))) =
      wordComplexity (letter p :: (g ++ letter r :: u)) := by
  have hs : (letter (slide g r)).complexity = (letter r).complexity := by
    induction g with
    | nil => rfl
    | cons s g ih =>
      rw [← ih]
      by_cases h : s = .det (.mask true false)
      · subst s
        exact Nat.add_comm _ _
      by_cases h' : s = .det .confStep
      · subst s
        exact Nat.add_comm _ _
      simp [slide]
  simp only [wordComplexity_cons, wordComplexity_append, hs]
  omega

def SlideShape (P : OpenPath → Prop) (w : OpenPath) : Prop :=
  ∃ (p r : Pair) (g u : OpenPath), w = letter p :: (g ++ letter r :: u) ∧
    g ≠ [] ∧ (∀ s ∈ g, SlideLetter s) ∧
      ∀ s ∈ degrees p (slide g r), P (merged s (g ++ u))

/-- A family with constants C and B gives a merged family with constants C and 2B. -/
theorem cancellation_slide_merge {P : OpenPath → Prop} (h : OpenWordCancellationOn P) :
    OpenWordCancellationOn (RotClosure (SlideShape P)) := by
  apply openWordCancellationOn_rotClosure
  obtain ⟨C, B, hc, hb, hall⟩ := h
  refine ⟨C, 2 * B, hc, by linarith, ?_⟩
  rintro w ⟨p, r, g, u, rfl, -, hg, ht⟩ F _ _ _ hq hchar
  let L := wordComplexity (letter p :: (g ++ letter r :: u))
  rw [trace_slide_merge hq p r g u hg]
  have hB : 0 ≤ B := by linarith
  have hbnd (s) (hs : s ∈ degrees p (slide g r)) :
      |openPathNormTrace F hq (merged s (g ++ u))| ≤
        C * B ^ L / Real.sqrt (Fintype.card F) :=
    (hall _ (ht s hs) F hq hchar).trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hb
        ((complexity_bound p (slide g r) [] (g ++ u) hs).trans_eq
          (slide_complexity p r g u))) hc.le) (by positivity))
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hbnd).trans ?_)
  rw [Finset.sum_const, nsmul_eq_mul]
  have hn : ((degrees p (slide g r)).card : ℝ) ≤ 2 ^ L := by
    have he := degree_count p (slide g r) [] (g ++ u)
    rw [show L = _ from (slide_complexity p r g u).symm]
    exact_mod_cast he
  refine (mul_le_mul_of_nonneg_right hn (by positivity)).trans (le_of_eq ?_)
  rw [mul_pow]
  dsimp only [L]
  ring

def IsFullMellinMergeClosedPath :=
  RotClosure (SlideShape (fun w => MergeTarget w ∨ IsBalancedCycleCutPath w))

theorem openWordCancellationOn_fullMellinMerge (hm : Mellin.MellinMarginalStmt) :
    OpenWordCancellationOn IsFullMellinMergeClosedPath :=
  cancellation_slide_merge
    (openWordCancellationOn_or (target_bound hm) openWordCancellationOn_balancedCycleCut)

def IsPostWave57ResidualMellinOnlyPath (w : OpenPath) : Prop :=
  IsPostWave55GResidualMellinOnlyPath w ∧ ¬ IsBalancedCycleCutPath w ∧
    ¬ IsFullMellinMergeClosedPath w

theorem cycleWitnessPath_removed : ¬ IsPostWave57ResidualMellinOnlyPath cycleWitnessPath :=
  fun h => h.2.1 cycleWitnessPath_closed

theorem cliqueBound_c68634297_of_marginal_and_postWave57Residual
    (hmarg : Mellin.MellinMarginalStmt)
    (hres : OpenWordCancellationOn IsPostWave57ResidualMellinOnlyPath) :
    paleyCliqueConst ≤ ((Real.sqrt (4 * (35330 / 100000 : ℝ) / 3) : ℝ) : EReal) ∧
      Real.sqrt (4 * (35330 / 100000 : ℝ) / 3) < (68634297 / 100000000 : ℝ) := by
  apply cliqueBound_c68634297_of_marginal_and_postWave55GResidual hmarg
  refine (openWordCancellationOn_or openWordCancellationOn_balancedCycleCut
    (openWordCancellationOn_or (openWordCancellationOn_fullMellinMerge hmarg)
      hres)).mono fun w hw => ?_
  by_cases h : IsBalancedCycleCutPath w
  · exact .inl h
  by_cases hm : IsFullMellinMergeClosedPath w
  · exact .inr (.inl hm)
  exact .inr (.inr ⟨hw, h, hm⟩)

theorem cliqueBound_c68634297_of_marginal_and_postWave57Residual_decimal
    (hmarg : Mellin.MellinMarginalStmt)
    (hres : OpenWordCancellationOn IsPostWave57ResidualMellinOnlyPath) :
    paleyCliqueConst ≤ ((Real.sqrt (4 * (0.35330 : ℝ) / 3) : ℝ) : EReal) ∧
      Real.sqrt (4 * (0.35330 : ℝ) / 3) < 0.68634297 :=
  frozen_decimal_iff.mpr
    (cliqueBound_c68634297_of_marginal_and_postWave57Residual hmarg hres)

/-- Both intervening transpositions move the marked point. Their product has order three. -/
abbrev harderWitnessPath : OpenPath :=
  [.mellin 1 0, .det (.perm permRr), .mellin 1 0, .det (.perm (Equiv.swap 0 2))]

private theorem exclude_transpositions {r : OpenPath} (hj : .det (.perm permRr) ∈ r)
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

private theorem harderWitnessPath_prior :
    IsMellinOnlyPath harderWitnessPath ∧ AdmissibleOpenPath harderWitnessPath ∧
      IsPostWave55ResidualMellinOnlyPath harderWitnessPath := by
  have hm : IsMellinOnlyPath harderWitnessPath := fun s hs d h => by subst h; simp at hs
  have ha : AdmissibleOpenPath harderWitnessPath := by
    refine ⟨⟨_, List.mem_cons_self, rfl⟩, ?_⟩
    simp only [AdmissibleFrom, isOutsidePairStabGap, inPairStabGap, List.nil_append]
    decide
  have hx : ∀ x y : OpenPath, harderWitnessPath = x ++ y → Excluded (y ++ x) := by
    intro x y e
    by_contra hn
    rcases rotClosure_four (P := fun r => ¬ Excluded r) ⟨x, y, e, hn⟩ with h | h | h | h <;>
      apply h <;> refine exclude_transpositions (by simp) (by decide) (by simp) ?_
        (by simp [collapsingGaps, witnessGap, gapPath])
        (by simp [collapsingGaps, witnessGap, gapPath]) rfl <;>
      simp [dilationLetter]
  have hn : net harderWitnessPath ^ 2 ≠ 1 := by decide
  refine ⟨hm, ha, ⟨isPostSingleUResidual_of hm ha (.inr (by decide)) hx, ?_⟩, ?_⟩
  · intro h
    rcases rotClosure_four h with h | h | h | h <;>
      exact not_twoUCollapseShape_of_blocks (by decide) h
  rintro (hs | h | h | h | hs)
  · rcases rotClosure_four hs with h | h | h | h <;>
      exact (Row5UnifiedClosureAndResidualPush.interior (by simp)).1 h
  · exact hn (net_square (.inl h))
  · exact hn (net_square (.inr h))
  · have h' := h.1.1 (.det (.perm permRr)) (by simp)
    exact absurd h' (by change ¬ (permRr = 1 ∨ permRr = permRj); decide)
  · rcases rotClosure_four hs with h | h | h | h <;>
      exact (Row5UnifiedClosureAndResidualPush.interior (by simp)).2 h

private theorem no_slide {x y : OpenPath} (e : harderWitnessPath = x ++ y)
    {s : OpenLetter} (hs : s ∈ y ++ x) : ¬ SlideLetter s := by
  have hm : s ∈ harderWitnessPath := by
    rw [e, List.mem_append, or_comm]
    exact List.mem_append.mp hs
  simp only [harderWitnessPath, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl <;>
    simp [SlideLetter, BridgeLetter, show permRr ≠ permRj by decide,
      show permRr ≠ 1 by decide, show Equiv.swap (0 : Fin 3) 2 ≠ permRj by decide,
      show Equiv.swap (0 : Fin 3) 2 ≠ 1 by decide]

theorem harderWitnessPath_postWave57 :
    IsMellinOnlyPath harderWitnessPath ∧ AdmissibleOpenPath harderWitnessPath ∧
      IsPostWave57ResidualMellinOnlyPath harderWitnessPath := by
  obtain ⟨hm, ha, hr⟩ := harderWitnessPath_prior
  refine ⟨hm, ha, ⟨hr, ?_⟩, ?_, ?_⟩
  · rintro ⟨x, y, e, h⟩
    obtain ⟨p, s, v, he, hs⟩ := first_two h
    exact no_slide e (by rw [he]; simp : s ∈ y ++ x) (.inr hs)
  · rintro ⟨x, y, e, p, i, rev, b, he, _⟩
    have hd : OpenLetter.det (.mask false true) ∈ harderWitnessPath := by
      rw [e, List.mem_append, or_comm, ← List.mem_append, he]
      cases rev <;> simp [tailBlock]
    simp [harderWitnessPath] at hd
  · rintro ⟨x, y, e, p, r, g, u, he, hn, hg, _⟩
    obtain ⟨s, hs⟩ := List.exists_mem_of_ne_nil g hn
    exact no_slide e (by rw [he]; simp [hs] : s ∈ y ++ x) (hg s hs)

end Paley.Arithmetic.Row5CycleWitnessAndBalancedCovClosure
