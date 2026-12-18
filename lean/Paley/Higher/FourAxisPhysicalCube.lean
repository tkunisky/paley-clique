/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.FourAxisSymmetry

import Mathlib.Tactic

/-!
The exact physical kernel of the third alternating word on the square chart.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Higher.FourAxis

open Paley.Arithmetic AppendixAAdmissible AppendixAL2 AppendixAMellinStep
open MellinByConference MellinByConference.Curve.Convolution
open MellinByConference.Curve.Convolution.Vertex
open Paley.FreeProb Row5PunctureAndRuleCombinatorics Row5DetAndAltOpenPaths
open ChartToOpenPathComparison Row5SineDiagonalization
open Paley.Spectral Paley.Quartet Matrix Finset
open scoped Matrix

noncomputable section

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
variable (hq : Fintype.card K % 4 = 1)

local notation "b" => (Real.sqrt (Fintype.card K : ℝ))⁻¹
local notation "C" => confTorusOp K
local notation "D" => maskMat K true false
local notation "M" => Matrix Kˣ Kˣ ℝ

def chainThree (K : Type) [Field K] [Fintype K] [DecidableEq K] : Matrix Kˣ Kˣ ℝ :=
  confTorusOp K * maskMat K true false * confTorusOp K * maskMat K true false * confTorusOp K

def gapMatrix (K : Type) [Field K] [Fintype K] [DecidableEq K] : Matrix Kˣ Kˣ ℝ :=
  chainThree K + Third.op K 1

def lost (K : Type) [Field K] [Fintype K] [DecidableEq K] : ℝ :=
  (Real.sqrt (Fintype.card K : ℝ))⁻¹ ^ 3 * cubeSum ℝ (1 : K) -
    (Real.sqrt (Fintype.card K : ℝ))⁻¹

include hq in
theorem jacobi_row (F : K → ℝ) (y : Kˣ) :
    J b F y.val = - ∑ u : Kˣ, F u.val * maskVal K true false u * C u y := by
  rw [J, H, ← add_sum_erase _ _ (mem_univ (0 : K)), mask_self, mul_zero, zero_add,
    ← units_sum, mul_sum, ← Finset.sum_neg_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [mask_zero, sub_zero, chi_sub hq y.val x.val, confTorusOp_apply hq]
  simp only [chi, maskVal, ite_true, Bool.false_eq_true, ite_false, one_div]
  ring

include hq in
theorem jacobi_row_step (N : M) (x : Kˣ) (F : K → ℝ) (r : ℝ)
    (he : ∀ y : Kˣ, F y.val = r * N x y) (y : Kˣ) :
    J b F y.val = -r * (N * D * C) x y := by
  rw [jacobi_row hq, Matrix.mul_apply, mul_sum, ← Finset.sum_neg_distrib]
  refine sum_congr rfl fun z _ => ?_
  rw [he, maskMat, Matrix.mul_diagonal]
  ring

theorem local_square (x : localSet K) : chi ℝ x.val = 1 := by
  rw [chi, (mem_filter.mp x.property).2.1, Int.cast_one]

include hq in
theorem chain_entry (x y : Kˣ) (hx : chi ℝ x.val = 1) :
    chainThree K x y = b ^ 3 * cubeSum ℝ (y * x⁻¹).val := by
  let F : K → ℝ := fun u => if u = x.val then 1 else 0
  have he (z : Kˣ) : F z.val = if z = x then 1 else 0 := by
    simp [F, Units.ext_iff]
  have h1 (z : Kˣ) : J b F z.val = (-1 : ℝ) * C x z := by
    rw [jacobi_row hq]
    have hm : maskVal K true false x = 1 := by
      simp only [maskVal, ite_true, Bool.false_eq_true, ite_false, mul_one]
      exact hx
    simp [he, hm]
  have h2 := jacobi_row_step hq _ _ _ _ h1
  have h3 := jacobi_row_step hq _ _ _ _ h2 y
  rw [J_three hq, convolve] at h3
  simpa [he, chainThree] using h3.symm

end

end Paley.Higher.FourAxis
