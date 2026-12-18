/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.Toolkit.ColumnL2MellinBridge
import Mathlib.Tactic

/-!
The concrete Mellin operators obey the two-axis Chebyshev recurrence.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Arithmetic.MellinBlocks

open MonodromyRecord Finset

noncomputable section

open AppendixAAdmissible AppendixAMellinStep AppendixAL2 AppendixAColumnL2
open Paley.FreeProb.Row5PunctureAndRuleCombinatorics
  (vecNorm vecNorm_nonneg vecNorm_neg vecNorm_mulVec_le)
open scoped Matrix

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
local notation "δ" => Real.sqrt (Fintype.card K : ℝ)

theorem uniform_error {v : Kˣ → ℝ} {r : ℝ} (hr : 0 ≤ r) (he : ∀ t, |v t| ≤ r / δ) :
    vecNorm v ≤ r := by
  have h := vecNorm_le_of_supported (u := v) univ (div_nonneg hr (Real.sqrt_nonneg _))
    (by simp) (fun t _ ↦ he t)
  rw [card_univ] at h
  refine h.trans ?_
  rw [← mul_div_assoc, div_le_iff₀ (by positivity : 0 < δ), mul_comm r]
  exact mul_le_mul_of_nonneg_right sqrt_card_units_le hr

theorem point_error {v : Kˣ → ℝ} {r : ℝ} (hr : 0 ≤ r) (a : Kˣ)
    (he : ∀ t, t ≠ a → v t = 0) (ha : |v a| ≤ r) : vecNorm v ≤ r := by
  simpa using vecNorm_le_of_supported (u := v) {a} hr
    (by simpa) (by simpa)

theorem vecNorm_sub {α : Type} [Fintype α] (x y : α → ℝ) :
    vecNorm (x - y) ≤ vecNorm x + vecNorm y := by
  simpa only [vecNorm_neg, sub_eq_add_neg] using vecNorm_add_le x (-y)

variable (hq : Fintype.card K % 4 = 1)

theorem zero_axis : mellinOp K hq 0 0 = 1 := by
  rw [← convMat_unitDelta]
  apply mellinOp_eq_convMat_of
  intro η
  rw [sum_mulChar_unitDelta]
  simp [mellinMult]

theorem both_axes (a b : ℕ) :
    mellinOp K hq a b = maskMat K true false * mellinOp K hq b 0 * maskMat K true false *
      mellinOp K hq a 0 := by
  rw [d0_mellinOp_d0]
  have h := mellinOp_eq_mul_sub hq (a := a) (b := b) (c := 0) (d := b) (e := a) (f := 0) 0
    (fun η ↦ (sum_mulChar_mellinKernel hq _ _ η).symm)
    (fun η ↦ (sum_mulChar_mellinKernel hq _ _ η).symm)
    (by intro η; simp [mellinMult, mul_comm])
  simpa using h

open Polynomial Polynomial.Chebyshev

theorem axis_step (n : ℕ) :
    mellinOp K hq (n + 2) 0 =
      mellinOp K hq 1 0 * mellinOp K hq (n + 1) 0 - mellinOp K hq n 0 := by
  simp only [mellinOp_eq_convMat_mellinKernel hq 1 0, mellinOp_eq_convMat_mellinKernel hq n 0,
    mellinOp_eq_convMat_mellinKernel hq (n + 1) 0, convMat_mul, ← convMat_sub]
  apply mellinOp_eq_convMat_of
  intro η
  simp only [Pi.sub_apply, Complex.ofReal_sub, mul_sub, sum_sub_distrib,
    sum_mulChar_mconv, sum_mulChar_mellinKernel]
  simp only [mellinMult, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero, U_zero,
    eval_one, mul_one, U_add_two, U_one, eval_mul, eval_ofNat, eval_X, eval_sub]
  push_cast
  ring

theorem axis_bound : Quartet.matOpNormLe (mellinOp K hq 1 0) 2 := by
  simpa using matOpNormLe_mellinOp hq (MellinMultConv.norm_mellinSignedSum_le_two hq) 1 0

end

end Paley.Arithmetic.MellinBlocks
