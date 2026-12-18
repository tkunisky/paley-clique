/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.FourAxisProductRead
import all Paley.FreeProb.Rows7To12FromOpenWordCascade
import all Paley.Arithmetic.Toolkit.AdmissiblePaths
import all Paley.Tree.FreeProductRealization
import all Paley.Tree.FreeProductProjection
import all Paley.Tree.CliqueStateFaces
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric

import Mathlib.Tactic

/-!
Positivity and commutation for the endpoint factors.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Higher.FourAxis.ProductRule

open Paley.Arithmetic AppendixAAdmissible AppendixAL2
open MellinByConference.Curve.Convolution.Vertex
open MellinBlocks.Radial (Token Script project extent)
open Paley.FreeProb Row5PunctureAndRuleCombinatorics Row5DetAndAltOpenPaths Row5SineDiagonalization
open AmalgamatedCentering Row10AndRow7OpenWordBridge ChartToOpenPathComparison
open Rows6And8And10ChartBridge QuartetFreeMoments
open Rows9And11And12OutlierSectorBridge CliqueFrameArithmeticBridge
open Paley.Tree Paley.Quartet Filter Topology Matrix
open scoped RealInnerProductSpace Matrix
open Cholesky Row13Tree Finset
open Polynomial hiding degree
open scoped Kronecker Matrix.Norms.Elementwise

noncomputable section

namespace Rule

open UniformSpace

variable {n : ℕ} (r : Rule n) (ho : Rate)

local notation "P" => oldProjection ho
local notation "Y" => r.operator ho
local notation "S" => signedMean ho
local notation "J" => aeval (r.operator ho)
local notation "V" => Space ho

theorem commute_means : Commute (cubicMean ho) S := by
  have h (a b c d : ℕ) : Commute (otherCheb ho c d) (signedCheb ho a b) :=
    (joint_right ho a b c d).trans (joint_left ho a b c d).symm
  exact ((((h 1 0 1 0).add_right (h 0 1 1 0)).add_left
    ((h 1 0 0 1).add_right (h 0 1 0 1))).smul_left _).smul_right _

theorem old_comm (t : ℝ) : Commute P (linePencil ho false t) :=
  (Commute.one_right _).sub_right ((oldProjection_mean ho).smul_right _)

theorem polynomial_comm (t : ℝ) (p : ℝ[X]) :
    Commute (J p) (linePencil ho false t) := by
  have h : Commute Y (linePencil ho false t) :=
    (Commute.one_right _).sub_right ((r.commutes ho).smul_right _)
  rw [aeval_eq_sum_range]
  exact Commute.sum_left _ _ _ fun k _ => (h.pow_left k).smul_left _

theorem functional_symmetric (p : ℝ[X]) : SymOp (aeval (r.operator ho) p) := by
  have e (n : ℕ) : SymOp ((r.operator ho)^n) := by
    induction n with
    | zero => intro x y; rw [pow_zero, one_apply_eq_self, one_apply_eq_self]
    | succ n ih =>
      intro x y
      conv_lhs => rw [pow_succ, mul_apply_eq_comp, ih, r.symmetric ho]
      rw [pow_succ', mul_apply_eq_comp]
  intro x y
  simp only [aeval_eq_sum_range, _root_.sum_apply, _root_.smul_apply, sum_inner,
    inner_sum, real_inner_smul_left, real_inner_smul_right, e _ x y]

def factor (b : ℝ) : Op ho := 1 - b • Y

theorem poly_factor (b : ℝ) : J (1 - C b * Polynomial.X) = factor r ho b := by
  rw [map_sub, map_one, map_mul, aeval_C, aeval_X, Algebra.algebraMap_eq_smul_one,
    smul_mul_assoc, one_mul]
  rfl

theorem factor_symm (b : ℝ) : SymOp (factor r ho b) := by
  rw [← poly_factor]
  exact r.functional_symmetric ho _

def energy (b t : ℝ) : Op ho := factor r ho b * linePencil ho false t

theorem energy_positive {b t : ℝ} (hb : |b| * r.radius ≤ 1) (ht : |t| ≤ 1 / 2) :
    PosOp (energy r ho b t) := by
  have hs : SymOp (b • Y : Op ho) := by
    intro x y
    rw [_root_.smul_apply, _root_.smul_apply, real_inner_smul_left, real_inner_smul_right,
      r.symmetric ho]
  have hn : ‖b • Y‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
    intro x
    rw [_root_.smul_apply, norm_smul, Real.norm_eq_abs]
    have h := ((r.operator ho).le_opNorm x).trans
      (mul_le_mul_of_nonneg_right (r.bound ho) (norm_nonneg _))
    refine (mul_le_mul_of_nonneg_left h (abs_nonneg b)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hb (norm_nonneg x)
  have h : Commute Y (linePencil ho false t) :=
    (Commute.one_right _).sub_right ((r.commutes ho).smul_right _)
  exact positive_factor hs hn (linePencil_positive ho false ht) (h.smul_left b)

theorem energy_symm (b t : ℝ) : SymOp (energy r ho b t) := by
  have h := (polynomial_comm r ho t (1 - C b * Polynomial.X)).eq
  rw [poly_factor] at h
  intro x y
  rw [energy, h, mul_apply_eq_comp, linePencil_symmetric ho false t,
    factor_symm r ho b, ← mul_apply_eq_comp, h]

theorem energy_edged {k i : Fin n} {b : ℝ} (hb : b * r.z k = 1) (hi : i ≠ k)
    (t : ℝ) (y : V) :
    energy r ho b t (J (r.edged k i) y) =
      (1 - b * r.z i) • J (r.basis i) (linePencil ho false t y) := by
  have e := congrArg (aeval (r.operator ho)) (r.eliminate hb hi)
  rw [map_mul, poly_factor, map_mul, aeval_C, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
    one_mul] at e
  change factor r ho b * J (r.edged k i) = (1 - b * r.z i) • J (r.basis i) at e
  rw [energy, mul_apply_eq_comp, ← mul_apply_eq_comp (linePencil ho false t),
    ← (polynomial_comm r ho t _).eq, mul_apply_eq_comp, ← mul_apply_eq_comp,
    e, _root_.smul_apply]

end Rule

end

end Paley.Higher.FourAxis.ProductRule
