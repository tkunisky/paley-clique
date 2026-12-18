/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.Row13DeterministicComparison
import all Paley.FreeProb.Rows7To12UnconditionalComparison
import all Paley.FreeProb.Rows7To12ModelComparisons
import all Paley.Arithmetic.Toolkit.AdmissiblePaths
import all Paley.FreeProb.Rows7To12FromOpenWordCascade
import all Paley.Arithmetic.Row5MellinCommutationCollapse
import Mathlib.Tactic

/-!
# The mean of the two Mellin variables on a line

The Clebsch–Gordan rule makes multiplication by the sum of the two variables
a nearest-neighbor walk on pairs of nonnegative integers.
The compressed moments count returns to the origin.
The first eighteen agree with the ten-point rule used in the tree test.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Higher.SignedLines

open Paley.FreeProb Rows7To12ModelComparisonsPush Rows7To12UnconditionalComparisonPush
open Rows7To12FromOpenWordCascadePush
open Paley.Arithmetic hiding Tail
open AppendixAAdmissible Row5PunctureAndRuleCombinatorics Row5DetAndAltOpenPaths
open AmalgamatedCentering Paley.Tree
open scoped RealInnerProductSpace

noncomputable section

variable (ho : Rows6To23.OpenWordCancellationStmt)

open Row5PureCovariantMarginalClosure Row5MellinCommutationCollapsePush
open ChartToOpenPathComparison Row5SineDiagonalization

attribute [local instance] Rows7To12ModelComparisonsPush.instPrime

def signedMean : Op ho := (1 / 2 : ℝ) • (signedCheb ho 1 0 + signedCheb ho 0 1)

theorem signedMean_symm : SymOp (signedMean ho) := by
  intro x y
  simp only [signedMean, _root_.smul_apply, _root_.add_apply, real_inner_smul_left,
    real_inner_smul_right, inner_add_left, inner_add_right, signedCheb_symm ho _ _ x y]

theorem signedCheb_bound (a b : ℕ) : ‖signedCheb ho a b‖ ≤ ((a : ℝ) + 1) * (b + 1) := by
  apply rep_bound
  intro n
  change Quartet.matOpNormLe (ev (single [.mellin a b]) n) _
  rw [ev_single, evalOpenPath_singleton]
  exact AppendixAMellinStep.matOpNormLe_mellinOp_uncond (card_zmod_mod_four _ (good n)) _ _

theorem signedMean_bound : ‖signedMean ho‖ ≤ 2 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro x
  rw [signedMean, _root_.smul_apply, _root_.add_apply, norm_smul, Real.norm_eq_abs,
    abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have aux (a b : ℕ) := ((signedCheb ho a b).le_opNorm x).trans
    (mul_le_mul_of_nonneg_right (signedCheb_bound ho a b) (norm_nonneg x))
  have h := (norm_add_le _ _).trans (add_le_add (aux 1 0) (aux 0 1))
  norm_num at h
  linarith only [h]

theorem signedCheb_zero : signedCheb ho 0 0 = 1 := trivial_mel ho

theorem multiply_fst (a b : ℕ) : signedCheb ho 1 0 * signedCheb ho a b =
    signedCheb ho (a+1) b + if a = 0 then 0 else signedCheb ho (a-1) b := by
  have h := mel_fuse ho (1,0) (a,b)
  change _ = ∑ i ∈ degrees (1,0) (a,b), signedCheb ho i.1 i.2 at h
  refine h.trans ?_
  cases a with
  | zero =>
    have he : degrees (1,0) (0,b) = {(1,b)} := by simp [degrees, couple]
    rw [he, Finset.sum_singleton]
    simp
  | succ a =>
    have he : degrees (1,0) (a+1,b) = {(a+2,b), (a,b)} := by
      simp [degrees, couple, List.range_succ,
        show 1 + (a+1) = a+2 by omega]
    rw [he, Finset.sum_insert (by simp), Finset.sum_singleton]
    simp

theorem multiply_snd (a b : ℕ) : signedCheb ho 0 1 * signedCheb ho a b =
    signedCheb ho a (b+1) + if b = 0 then 0 else signedCheb ho a (b-1) := by
  have h := mel_fuse ho (0,1) (a,b)
  change _ = ∑ i ∈ degrees (0,1) (a,b), signedCheb ho i.1 i.2 at h
  refine h.trans ?_
  cases b with
  | zero =>
    have he : degrees (0,1) (a,0) = {(a,1)} := by simp [degrees, couple]
    rw [he, Finset.sum_singleton]
    simp
  | succ b =>
    have he : degrees (0,1) (a,b+1) = {(a,b+2), (a,b)} := by
      simp [degrees, couple, List.range_succ,
        show 1 + (b+1) = b+2 by omega]
    rw [he, Finset.sum_insert (by simp), Finset.sum_singleton]
    simp

def visits : ℕ → ℕ → ℕ → ℕ
  | 0, a, b => if a + b = 0 then 1 else 0
  | n+1, a, b => visits n (a+1) b + (if a = 0 then 0 else visits n (a-1) b) +
     (visits n a (b+1) + (if b = 0 then 0 else visits n a (b-1)))

theorem mean_return (x y : Space ho) (n a b : ℕ) :
    ⟪lineAway ho x, (signedMean ho ^ n * signedCheb ho a b) (lineAway ho y)⟫ =
      (visits n a b : ℝ) / 2^n * ⟪lineAway ho x, lineAway ho y⟫ := by
  induction n generalizing a b with
  | zero =>
    rw [pow_zero, one_mul, visits]
    by_cases h : a + b = 0
    · obtain ⟨rfl,rfl⟩ := Nat.add_eq_zero_iff.mp h
      simp [signedCheb_zero]
    · rw [line_compression ho (by omega : 0 < a+b)]
      simp only [h, ite_false, Nat.cast_zero, zero_div, zero_mul]
  | succ n ih =>
    have hs : signedMean ho * signedCheb ho a b =
        (1 / 2 : ℝ) • ((signedCheb ho 1 0 + signedCheb ho 0 1) * signedCheb ho a b) := by
      rw [signedMean, smul_mul_assoc]
    rw [pow_succ, mul_assoc, hs, add_mul, multiply_fst, multiply_snd,
      mul_smul_comm, visits, pow_succ]
    split_ifs <;> simp only [mul_add, _root_.smul_apply, _root_.add_apply, inner_add_right,
      real_inner_smul_right, mul_zero, _root_.zero_apply, inner_zero_right, Nat.cast_add,
      Nat.cast_zero, ih] <;> ring

/- Pack an 18 by 18 table in base 2^40. The two masks suppress the
spurious horizontal steps crossing between successive rows.
Only the recurrence check below is needed to trust the table. -/
private def maskCells (start len : ℕ) : ℕ :=
  ((1 <<< (40 * len)) - 1) * (((1 <<< (40 * 18 * 18)) - 1) / ((1 <<< (40 * 18)) - 1))
    <<< (40 * start)

private def visitTable (n : ℕ) : ℕ :=
  Nat.rec 1 (fun _ v => ((v <<< 40) &&& maskCells 1 17) + ((v >>> 40) &&& maskCells 0 17) +
    (v <<< (40 * 18)) + (v >>> (40 * 18))) n

private def countAt (n a b : ℕ) :=
  ((visitTable n >>> (40 * (a + 18 * b))) &&& ((1 <<< 40) - 1))

private theorem table_base : ∀ a b : Fin 18,
    countAt 0 a b = if a.val + b.val = 0 then 1 else 0 := by decide +kernel

set_option maxHeartbeats 2000000 in
-- Check each reachable entry and its four possible predecessors.
private theorem table_step : ∀ n a b : Fin 18, n.val + a.val + b.val < 17 →
    countAt (n.val+1) a b = countAt n (a.val+1) b +
      (if a.val = 0 then 0 else countAt n (a.val-1) b) +
      (countAt n a (b.val+1) + (if b.val = 0 then 0 else countAt n a (b.val-1))) := by
  decide +kernel

private theorem table_exact (n a b : ℕ) (h : n + a + b ≤ 17) :
    visits n a b = countAt n a b := by
  induction n generalizing a b with
  | zero => exact (table_base ⟨a, by omega⟩ ⟨b, by omega⟩).symm
  | succ n ih =>
    have e := table_step ⟨n, by omega⟩ ⟨a, by omega⟩ ⟨b, by omega⟩ (by dsimp; omega)
    rw [visits, ih _ _ (by omega), ih _ _ (by omega), ih _ _ (by omega), ih _ _ (by omega)]
    exact e.symm

private theorem check_visits :
    ∀ n : Fin 18, (visits n 0 0 : ℚ) / 2^n.val = semicircleAvgMoment n := by
  have h : ∀ n : Fin 18, (countAt n 0 0 : ℚ) / 2^n.val = semicircleAvgMoment n := by
    decide +kernel
  intro n
  rw [table_exact _ _ _ (by omega)]
  exact h n

theorem mean_moment (x y : Space ho) (n : ℕ) (hn : n ≤ 17) :
    ⟪lineAway ho x, (signedMean ho ^ n) (lineAway ho y)⟫ =
      (lobattoOperator 10 ^ n) 0 0 * ⟪lineAway ho x, lineAway ho y⟫ := by
  have h := mean_return ho x y n 0 0
  rw [signedCheb_zero, mul_one] at h
  rw [h, lobatto_moments n hn]
  have e : (visits n 0 0 : ℚ) / 2^n = semicircleAvgMoment n :=
    check_visits ⟨n, by omega⟩
  rw [← e, Rat.cast_div, Rat.cast_pow, Rat.cast_natCast, Rat.cast_ofNat]

open Polynomial in
theorem mean_polynomial (x y : Space ho) (p : ℝ[X]) (h : p.natDegree ≤ 17) :
    ⟪lineAway ho x, aeval (signedMean ho) p (lineAway ho y)⟫ =
      (aeval (lobattoOperator 10) p) 0 0 * ⟪lineAway ho x, lineAway ho y⟫ := by
  simp only [aeval_eq_sum_range, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    _root_.sum_apply, _root_.smul_apply, inner_sum, real_inner_smul_right, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k hk
  rw [mean_moment ho x y k ((Nat.le_of_lt_succ (Finset.mem_range.mp hk)).trans h),
    mul_assoc]

end

end Paley.Higher.SignedLines
