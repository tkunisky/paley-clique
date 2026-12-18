/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.ProductRootGather
public import Paley.Higher.ProductOuterCert

import Mathlib.Tactic

/-!
The semicircle mean and the two strict matrix inequalities at the root.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Higher.ProductTree

open Paley.FreeProb Paley.Tree Paley.Tree.Cholesky PairCert.Product Finset
open SignedLines (quad)
open scoped RealInnerProductSpace

noncomputable section

open Quartet Polynomial MeasureTheory
open scoped Matrix.Norms.Elementwise

def V (s : ℝ) := chebEval 12 (fun k => scaled 4 (coeffNum k) den) s

def rWitness : Table := Degree8.readTable [
  [21278919, 0, 0, 0],
  [-14591432, 31669627, 0, 0],
  [3963458, -95351, 11790316, 0],
  [-877746, 1996779, -6184307, 15263932]]

theorem R_posDef : R.PosDef :=
  checkCongruencePD_sound (W := rWitness) (by decide +kernel) (by decide +kernel)

theorem semicircle_mean :
    (∫ t in (-2 : ℝ)..2, semicircleDensity t • V (t / 2)) =
      scaled 4 (coeffNum 0) den - (1 / 2 : ℝ) • scaled 4 (coeffNum 2) den := by
  let B := fun k => scaled 4 (coeffNum k) den
  have he (t : ℝ) : semicircleDensity t • V (t / 2) =
      ∑ k ∈ range 13, (semicircleDensity t * chebHalf k t) • B k := by
    rw [← Fin.sum_univ_eq_sum_range]
    simp only [V, chebEval, B, Finset.smul_sum, smul_smul,
      mul_div_cancel₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)]
  simp_rw [he]
  rw [intervalIntegral.integral_finsetSum]
  · simp_rw [intervalIntegral.integral_smul_const, semicircle_chebHalf]
    norm_num [sum_range_succ, B, sub_eq_add_neg]
  · intro k _
    have hc : Continuous (chebHalf k) := by
      simp_rw [show chebHalf k = fun t => (Chebyshev.T ℝ k).eval (t / 2) from
        funext (chebHalf_eq_eval k)]
      exact (Chebyshev.T ℝ (k : ℤ)).continuous.comp (continuous_id.div_const 2)
    exact ((continuous_semicircleDensity.mul hc).smul continuous_const).intervalIntegrable _ _

def meanTable : Table := fun i j =>
  2 * (RNum i j - coeffNum 0 i j) + coeffNum 2 i j

theorem mean_positive :
    (R - ∫ t in (-2 : ℝ)..2, semicircleDensity t • V (t / 2)).PosDef := by
  rw [semicircle_mean]
  have he : R - (scaled 4 (coeffNum 0) den -
      (1 / 2 : ℝ) • scaled 4 (coeffNum 2) den) = scaled 4 meanTable (2 * den) := by
    ext i j
    simp only [R, scaled, Matrix.of_apply, meanTable, Matrix.sub_apply, Matrix.smul_apply,
      smul_eq_mul, Int.cast_mul, Int.cast_add, Int.cast_sub, Int.cast_ofNat]
    ring
  rw [he]
  exact checkCongruencePD_sound (W := FinalSigned.BlockCert.ident)
    (by decide +kernel) (by decide +kernel)

end

end Paley.Higher.ProductTree
