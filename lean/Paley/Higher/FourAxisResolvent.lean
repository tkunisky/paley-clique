/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.FourAxisMixedMoments
public import Paley.Higher.SignedLineResolvent
import all Paley.FreeProb.Rows7To12FromOpenWordCascade
import all Paley.Arithmetic.Toolkit.AdmissiblePaths
import all Paley.Tree.FreeProductRealization
import all Paley.Tree.FreeProductProjection
import all Paley.Tree.CliqueStateFaces
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric

import Mathlib.Tactic

/-!
Apply the scalar Lobatto majorant to either mean, with any projection satisfying
the return law. The polynomial argument is the one in SignedLineResolvent.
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
open SignedLines (discreteValue)

noncomputable section

attribute [local instance] instPrime
open UniformSpace

variable (ho : Rate)

variable (j : Bool)

open Polynomial hiding degree

def linePencil (t : ℝ) : Op ho := 1 - t • axisMean ho j

theorem linePencil_symmetric (t : ℝ) : SymOp (linePencil ho j t) := by
  intro x y
  simp only [linePencil, _root_.sub_apply, one_apply_eq_self, _root_.smul_apply,
    inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
    axisMean_symm ho j x y]

theorem linePencil_coercive (t : ℝ) : OpCoercive (linePencil ho j t) (1 - 2 * |t|) := by
  intro x
  have h := (axisMean ho j).le_opNorm x |>.trans
    (mul_le_mul_of_nonneg_right (axisMean_bound ho j) (norm_nonneg x))
  have e := (abs_real_inner_le_norm x (axisMean ho j x)).trans
    (mul_le_mul_of_nonneg_left h (norm_nonneg x))
  have g := (le_abs_self (t * ⟪x,axisMean ho j x⟫)).trans
    ((abs_mul _ _).trans_le (mul_le_mul_of_nonneg_left e (abs_nonneg t)))
  rw [linePencil, _root_.sub_apply, one_apply_eq_self, _root_.smul_apply,
    inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
  linarith only [g]

theorem linePencil_positive {t : ℝ} (ht : |t| ≤ 1 / 2) : PosOp (linePencil ho j t) :=
  (linePencil_coercive ho j t).posOp (by linarith)

theorem linePencil_sign {t : ℝ} (ht : |t| < 1 / 2) (x : Space ho) :
    ⟪linePencil ho j t x, ((axisMean ho j)^2 - (4 : ℝ) • (1 : Op ho)) x⟫ ≤ 0 := by
  have ep := linePencil_positive ho j (t := 1/2) (by norm_num) ((2 : ℝ) • x + axisMean ho j x)
  have em := linePencil_positive ho j (t := -(1/2)) (by norm_num) ((2 : ℝ) • x - axisMean ho j x)
  have ht' := abs_lt.mp ht
  simp only [linePencil, sq, _root_.sub_apply, one_apply_eq_self, _root_.smul_apply,
    mul_apply_eq_comp, map_add, map_sub, map_smul, inner_add_left, inner_add_right,
    inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right] at ep em ⊢
  linarith only [mul_nonneg (sub_nonneg.mpr ht'.2.le) ep,
    mul_nonneg (sub_nonneg.mpr ht'.1.le) em]

theorem poly_symmetric (p : ℝ[X]) : SymOp (aeval (axisMean ho j) p) := by
  have e (n : ℕ) : SymOp ((axisMean ho j)^n) := by
    induction n with
    | zero => intro x y; rw [pow_zero, one_apply_eq_self, one_apply_eq_self]
    | succ n ih =>
      intro x y
      conv_lhs => rw [pow_succ, mul_apply_eq_comp, ih, axisMean_symm ho j]
      rw [pow_succ', mul_apply_eq_comp]
  intro x y
  simp only [aeval_eq_sum_range, _root_.sum_apply, _root_.smul_apply, sum_inner,
    inner_sum, real_inner_smul_left, real_inner_smul_right, e _ x y]

theorem poly_commute (p q : ℝ[X]) :
    Commute (aeval (axisMean ho j) p) (aeval (axisMean ho j) q) :=
  (Commute.all p q).map _

theorem poly_pencil (t : ℝ) :
    aeval (axisMean ho j) (1 - C t * Polynomial.X) = linePencil ho j t := by
  rw [map_sub, map_one, map_mul, aeval_C, aeval_X, Algebra.algebraMap_eq_smul_one,
    smul_mul_assoc, one_mul]
  rfl

theorem residual_sign {m : ℕ} (u : Fin m → ℝ) {t : ℝ} (ht : |t| < 1 / 2) (x : Space ho) :
    ⟪linePencil ho j t x, aeval (axisMean ho j) (lobattoPoly u) x⟫ ≤ 0 := by
  let p : ℝ[X] := ∏ i, (Polynomial.X - C (u i))
  let q : ℝ[X] := Polynomial.X ^ 2 - C 4
  have h : lobattoPoly u = p * (q * p) := by
    rw [lobattoPoly, Finset.prod_pow]
    change q * p^2 = _
    ring
  have he := (poly_commute ho j p (1 - C t * Polynomial.X)).eq
  rw [poly_pencil] at he
  have hq : aeval (axisMean ho j) q = (axisMean ho j)^2 - (4 : ℝ) • (1 : Op ho) := by
    rw [show q = Polynomial.X ^ 2 - C 4 from rfl, map_sub, map_pow, aeval_X, aeval_C,
      Algebra.algebraMap_eq_smul_one]
  rw [h, map_mul, map_mul, mul_apply_eq_comp, ← poly_symmetric ho j,
    ← mul_apply_eq_comp, he, mul_apply_eq_comp, mul_apply_eq_comp, hq]
  exact linePencil_sign ho j ht _

theorem inverse_majorized {m : ℕ} (u : Fin m → ℝ)
    (hu : ∀ j, u j ∈ Set.Icc (-2 : ℝ) 2) {t : ℝ} (ht : |t| < 1 / 2) (z : Space ho) :
    ⟪linePencil ho j t z, z⟫ ≤
      ⟪linePencil ho j t z, aeval (axisMean ho j) (lobattoMajorant u t) (linePencil ho j t z)⟫ := by
  by_cases ht' : t = 0
  · simp [ht', linePencil]
  have e := congrArg (aeval (axisMean ho j)) (lobattoMajorant_mul u hu ht ht')
  rw [mul_comm (1 - C t * Polynomial.X)] at e
  rw [map_mul, poly_pencil, map_sub, map_one, map_mul, aeval_C, Algebra.algebraMap_eq_smul_one,
    smul_mul_assoc, one_mul] at e
  rw [← mul_apply_eq_comp (aeval (axisMean ho j) _), e, _root_.sub_apply, one_apply_eq_self,
    _root_.smul_apply, inner_sub_right, real_inner_smul_right]
  have h := mul_nonpos_of_nonneg_of_nonpos
    (inv_nonneg.mpr (lobattoPoly_pos_at_pole u hu ht ht').le) (residual_sign ho j u ht z)
  linarith only [h]

/-- The scalar dual bound, uniform in the vectors.
Only the test vector is projected onto the subspace of tails. -/
theorem signed_scalar {P : Op ho} (hc : Compresses ho j P) {t : ℝ}
    (ht : |t| < 1 / 2) (x y : Space ho) :
    2 * ⟪x, P y⟫ ≤ ⟪x, linePencil ho j t x⟫ +
      discreteValue t * ⟪P y, P y⟫ := by
  have hu := (linePencil_coercive ho j t).isUnit (by linarith)
  let z := Ring.inverse (linePencil ho j t) (P y)
  have hz : linePencil ho j t z = P y := op_inverse_apply hu _
  obtain ⟨u, hh, he⟩ := exists_lobatto_nodes (lobattoOperator_isHermitian 10)
    lobatto_eigenvalues_mem lobatto_endpoints.1 lobatto_endpoints.2
  have hp := inverse_majorized ho j u hh ht z
  rw [hz, mean_polynomial ho j hc y y _ (lobattoMajorant_natDegree (n := 10) (by decide) u t),
    aeval_lobattoMajorant (lobattoOperator_isHermitian 10) u hh he ht] at hp
  have h := linePencil_positive ho j ht.le (x - z)
  rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right,
    ← linePencil_symmetric ho j t z, hz, real_inner_comm (P y) z,
    real_inner_comm x (P y)] at h
  unfold discreteValue
  linarith only [h, hp]

end

end Paley.Higher.FourAxis
