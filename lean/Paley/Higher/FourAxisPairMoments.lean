/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.FourAxisPairProducts
import all Paley.FreeProb.Rows7To12FromOpenWordCascade
import all Paley.Arithmetic.Toolkit.AdmissiblePaths
import all Paley.Tree.FreeProductRealization
import all Paley.Tree.FreeProductProjection
import all Paley.Tree.CliqueStateFaces
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
import all Paley.FreeProb.Rows7To12ModelComparisons
import all Paley.FreeProb.Rows7To12UnconditionalComparison
import all Paley.Higher.SignedLineMoments
import all Paley.Arithmetic.Row5MellinCommutationCollapse
import Mathlib.Tactic

/-!
Both signed means have the same compressed moments on any space annihilating all
nonconstant polynomials in their respective Chebyshev bases.
The integer return counts and Lobatto comparison are from SignedLineMoments.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Higher.FourAxis

open Paley.Arithmetic AppendixAAdmissible AppendixAL2
open MellinByConference.Curve.Convolution.Vertex
open MellinBlocks.Radial (Token Script project extent)
open Paley.FreeProb Row5PunctureAndRuleCombinatorics Row5DetAndAltOpenPaths Row5SineDiagonalization
open AmalgamatedCentering Row10AndRow7OpenWordBridge ChartToOpenPathComparison
open Rows6And8And10ChartBridge QuartetFreeMoments
open Rows9And11And12OutlierSectorBridge CliqueFrameArithmeticBridge
open Paley.Tree Paley.Quartet Filter Topology Matrix
open scoped RealInnerProductSpace Matrix
open AppendixACofactor MonodromyRecord Row5PureCovariantMarginalClosure
open Row5DetRuleAndCenterComplete
open scoped Matrix.Norms.Elementwise
open Row5MellinCommutationCollapsePush
open SignedLines (visits check_visits)

noncomputable section

attribute [local instance] instPrime
open UniformSpace

variable (ho : Rate)

variable (j : Bool)

def axisMean : Op ho := (1 / 2 : ℝ) • (pairOp ho j 1 0 + pairOp ho j 0 1)

theorem axisMean_symm : SymOp (axisMean ho j) := by
  intro x y
  simp only [axisMean, _root_.smul_apply, _root_.add_apply, real_inner_smul_left,
    real_inner_smul_right, inner_add_left, inner_add_right, pair_symm ho j _ _ x y]

theorem axisMean_bound : ‖axisMean ho j‖ ≤ 2 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro x
  rw [axisMean, _root_.smul_apply, _root_.add_apply, norm_smul, Real.norm_eq_abs,
    abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have aux (a b : ℕ) := ((pairOp ho j a b).le_opNorm x).trans
    (mul_le_mul_of_nonneg_right (pair_bound ho j a b) (norm_nonneg x))
  have h := (norm_add_le _ _).trans (add_le_add (aux 1 0) (aux 0 1))
  norm_num at h
  linarith only [h]

theorem multiply_fst (a b : ℕ) : pairOp ho j 1 0 * pairOp ho j a b =
    pairOp ho j (a+1) b + if a = 0 then 0 else pairOp ho j (a-1) b := by
  have h := pair_fuse ho j (1,0) (a,b)
  change _ = ∑ i ∈ degrees (1,0) (a,b), pairOp ho j i.1 i.2 at h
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

theorem multiply_snd (a b : ℕ) : pairOp ho j 0 1 * pairOp ho j a b =
    pairOp ho j a (b+1) + if b = 0 then 0 else pairOp ho j a (b-1) := by
  have h := pair_fuse ho j (0,1) (a,b)
  change _ = ∑ i ∈ degrees (0,1) (a,b), pairOp ho j i.1 i.2 at h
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

def Compresses (P : Op ho) : Prop :=
  ∀ {a b : ℕ}, 0 < a + b → ∀ x y, ⟪P x, pairOp ho j a b (P y)⟫ = 0

variable {P : Op ho} (hc : Compresses ho j P)

include hc

theorem mean_return (x y : Space ho) (n a b : ℕ) :
    ⟪P x, (axisMean ho j ^ n * pairOp ho j a b) (P y)⟫ =
      (visits n a b : ℝ) / 2^n * ⟪P x, P y⟫ := by
  induction n generalizing a b with
  | zero =>
    rw [pow_zero, one_mul, visits]
    by_cases h : a + b = 0
    · obtain ⟨rfl,rfl⟩ := Nat.add_eq_zero_iff.mp h
      simp [pair_zero]
    · rw [hc (by omega : 0 < a+b)]
      simp only [h, ite_false, Nat.cast_zero, zero_div, zero_mul]
  | succ n ih =>
    have hs : axisMean ho j * pairOp ho j a b =
        (1 / 2 : ℝ) • ((pairOp ho j 1 0 + pairOp ho j 0 1) * pairOp ho j a b) := by
      rw [axisMean, smul_mul_assoc]
    rw [pow_succ, mul_assoc, hs, add_mul, multiply_fst, multiply_snd,
      mul_smul_comm, visits, pow_succ]
    split_ifs <;> simp only [mul_add, _root_.smul_apply, _root_.add_apply, inner_add_right,
      real_inner_smul_right, mul_zero, _root_.zero_apply, inner_zero_right, Nat.cast_add,
      Nat.cast_zero, ih] <;> ring

theorem mean_moment (x y : Space ho) (n : ℕ) (hn : n ≤ 17) :
    ⟪P x, (axisMean ho j ^ n) (P y)⟫ =
      (lobattoOperator 10 ^ n) 0 0 * ⟪P x, P y⟫ := by
  have h := mean_return ho j hc x y n 0 0
  rw [pair_zero, mul_one] at h
  rw [h, lobatto_moments n hn]
  have e : (visits n 0 0 : ℚ) / 2^n = semicircleAvgMoment n :=
    check_visits ⟨n, by omega⟩
  rw [← e, Rat.cast_div, Rat.cast_pow, Rat.cast_natCast, Rat.cast_ofNat]

open Polynomial in
theorem mean_polynomial (x y : Space ho) (p : ℝ[X]) (h : p.natDegree ≤ 17) :
    ⟪P x, aeval (axisMean ho j) p (P y)⟫ =
      (aeval (lobattoOperator 10) p) 0 0 * ⟪P x, P y⟫ := by
  simp only [aeval_eq_sum_range, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    _root_.sum_apply, _root_.smul_apply, inner_sum, real_inner_smul_right, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k hk
  rw [mean_moment ho j hc x y k ((Nat.le_of_lt_succ (Finset.mem_range.mp hk)).trans h),
    mul_assoc]

end

end Paley.Higher.FourAxis
