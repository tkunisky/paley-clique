/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.FourAxisPhysicalCube
public import Paley.Arithmetic.JacobiCubeDiagonal

import Mathlib.Tactic

/-!
The signed and unsigned kernels cancel off the diagonal on adjacent chart vertices.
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

open Row5RuleAndCenterClosing

include hq

theorem gap_diagonal (x : localSet K) :
    gapMatrix K (localToUnit x) (localToUnit x) = lost K := by
  rw [gapMatrix, Matrix.add_apply, chain_entry hq _ _ (local_square x),
    Third.op_one, convMat_apply, mul_inv_cancel, Cube.entry]
  simp [cubeSign, lost, sub_eq_add_neg]

theorem gap_off (x y : localSet K) (h : projConfR K (some x.val) (some y.val) = 1) :
    gapMatrix K (localToUnit x) (localToUnit y) = 0 := by
  have hu : localToUnit y * (localToUnit x)⁻¹ ≠ 1 := by
    intro he
    have he' := localToUnit_injective (mul_inv_eq_one.mp he)
    rw [he', projConfR_diag hq] at h
    exact zero_ne_one h
  rw [projConfR_some_some hq] at h
  have ec : chi ℝ (1 - (localToUnit y * (localToUnit x)⁻¹).val) = 1 := by
    rw [Units.val_mul, Units.val_inv_eq_inv_val, coe_localToUnit, coe_localToUnit]
    have hx : x.val ≠ 0 := (localToUnit x).ne_zero
    rw [show 1 - y.val * x.val⁻¹ = (x.val - y.val) * x.val⁻¹ by
          rw [sub_mul, mul_inv_cancel₀ hx],
      chi_mul, Curve.chi_inv hx, local_square, mul_one]
    exact h
  rw [gapMatrix, Matrix.add_apply, chain_entry hq _ _ (local_square x), Third.op_one,
    convMat_apply, Cube.entry, cubeSign, ec, ite_eq_right hu]
  ring

theorem gap_bound : Quartet.matOpNormLe (gapMatrix K) 3 := by
  have hc := matOpNormLe_confTorusOp hq
  have hd := matOpNormLe_maskMat K true false
  have hm : Quartet.matOpNormLe (chainThree K) 1 := by
    simpa only [chainThree, one_mul] using Quartet.matOpNormLe_mul
      (Quartet.matOpNormLe_mul (Quartet.matOpNormLe_mul (Quartet.matOpNormLe_mul hc hd) hc) hd) hc
  have h := Quartet.matOpNormLe_add hm (cube_bound hq 1)
  norm_num at h
  exact h

theorem gap_symmetric : (gapMatrix K)ᵀ = gapMatrix K := by
  simp only [gapMatrix, chainThree, Matrix.transpose_add, Matrix.transpose_mul,
    transpose_confTorusOp hq, show Dᵀ = D by simp [maskMat], cube_symm hq, Matrix.mul_assoc]

theorem lost_bound : |lost K| ≤ 3 / Real.sqrt (Fintype.card K : ℝ) := by
  let : Fact (ringChar K ≠ 2) := ⟨Basic.ringChar_ne_two_of_card_mod_four hq⟩
  rw [div_eq_mul_inv]
  exact Cube.diagonal_bound hq

end

end Paley.Higher.FourAxis
