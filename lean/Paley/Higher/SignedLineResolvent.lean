/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.SignedLineMoments

import Mathlib.Tactic

/-!
# A scalar resolvent bound for the signed factor

The Lobatto polynomial leaves a residual with the factors $4-h^2$
and a square. Multiplication by the positive pencil preserves the sign
of this residual, as one sees by testing the two endpoints.
The resulting quadratic estimate needs moments only through degree 17.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Higher.SignedLines

open Paley.FreeProb Rows7To12ModelComparisonsPush
open Paley.Tree
open scoped RealInnerProductSpace

noncomputable section

variable (ho : Rows6To23.OpenWordCancellationStmt)

open Polynomial hiding degree

def linePencil (t : ℝ) : Op ho := 1 - t • signedMean ho

theorem linePencil_symmetric (t : ℝ) : SymOp (linePencil ho t) := by
  intro x y
  simp only [linePencil, _root_.sub_apply, one_apply_eq_self, _root_.smul_apply,
    inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
    signedMean_symm ho x y]

theorem linePencil_coercive (t : ℝ) : OpCoercive (linePencil ho t) (1 - 2 * |t|) := by
  intro x
  have h := (signedMean ho).le_opNorm x |>.trans
    (mul_le_mul_of_nonneg_right (signedMean_bound ho) (norm_nonneg x))
  have e := (abs_real_inner_le_norm x (signedMean ho x)).trans
    (mul_le_mul_of_nonneg_left h (norm_nonneg x))
  have g := (le_abs_self (t * ⟪x,signedMean ho x⟫)).trans
    ((abs_mul _ _).trans_le (mul_le_mul_of_nonneg_left e (abs_nonneg t)))
  rw [linePencil, _root_.sub_apply, one_apply_eq_self, _root_.smul_apply,
    inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
  linarith only [g]

theorem linePencil_positive {t : ℝ} (ht : |t| ≤ 1 / 2) : PosOp (linePencil ho t) :=
  (linePencil_coercive ho t).posOp (by linarith)

theorem linePencil_sign {t : ℝ} (ht : |t| < 1 / 2) (x : Space ho) :
    ⟪linePencil ho t x, ((signedMean ho)^2 - (4 : ℝ) • (1 : Op ho)) x⟫ ≤ 0 := by
  have ep := linePencil_positive ho (t := 1/2) (by norm_num) ((2 : ℝ) • x + signedMean ho x)
  have em := linePencil_positive ho (t := -(1/2)) (by norm_num) ((2 : ℝ) • x - signedMean ho x)
  have ht' := abs_lt.mp ht
  simp only [linePencil, sq, _root_.sub_apply, one_apply_eq_self, _root_.smul_apply,
    mul_apply_eq_comp, map_add, map_sub, map_smul, inner_add_left, inner_add_right,
    inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right] at ep em ⊢
  linarith only [mul_nonneg (sub_nonneg.mpr ht'.2.le) ep,
    mul_nonneg (sub_nonneg.mpr ht'.1.le) em]

theorem poly_symmetric (p : ℝ[X]) : SymOp (aeval (signedMean ho) p) := by
  have e (n : ℕ) : SymOp ((signedMean ho)^n) := by
    induction n with
    | zero => intro x y; rw [pow_zero, one_apply_eq_self, one_apply_eq_self]
    | succ n ih =>
      intro x y
      conv_lhs => rw [pow_succ, mul_apply_eq_comp, ih, signedMean_symm ho]
      rw [pow_succ', mul_apply_eq_comp]
  intro x y
  simp only [aeval_eq_sum_range, _root_.sum_apply, _root_.smul_apply, sum_inner,
    inner_sum, real_inner_smul_left, real_inner_smul_right, e _ x y]

theorem poly_commute (p q : ℝ[X]) :
    Commute (aeval (signedMean ho) p) (aeval (signedMean ho) q) :=
  (Commute.all p q).map _

theorem poly_pencil (t : ℝ) :
    aeval (signedMean ho) (1 - C t * Polynomial.X) = linePencil ho t := by
  rw [map_sub, map_one, map_mul, aeval_C, aeval_X, Algebra.algebraMap_eq_smul_one,
    smul_mul_assoc, one_mul]
  rfl

theorem residual_sign {m : ℕ} (u : Fin m → ℝ) {t : ℝ} (ht : |t| < 1 / 2) (x : Space ho) :
    ⟪linePencil ho t x, aeval (signedMean ho) (lobattoPoly u) x⟫ ≤ 0 := by
  let p : ℝ[X] := ∏ i, (Polynomial.X - C (u i))
  let q : ℝ[X] := Polynomial.X ^ 2 - C 4
  have h : lobattoPoly u = p * (q * p) := by
    rw [lobattoPoly, Finset.prod_pow]
    change q * p^2 = _
    ring
  have he := (poly_commute ho p (1 - C t * Polynomial.X)).eq
  rw [poly_pencil] at he
  have hq : aeval (signedMean ho) q = (signedMean ho)^2 - (4 : ℝ) • (1 : Op ho) := by
    rw [show q = Polynomial.X ^ 2 - C 4 from rfl, map_sub, map_pow, aeval_X, aeval_C,
      Algebra.algebraMap_eq_smul_one]
  rw [h, map_mul, map_mul, mul_apply_eq_comp, ← poly_symmetric ho,
    ← mul_apply_eq_comp, he, mul_apply_eq_comp, mul_apply_eq_comp, hq]
  exact linePencil_sign ho ht _

theorem inverse_majorized {m : ℕ} (u : Fin m → ℝ)
    (hu : ∀ j, u j ∈ Set.Icc (-2 : ℝ) 2) {t : ℝ} (ht : |t| < 1 / 2) (z : Space ho) :
    ⟪linePencil ho t z, z⟫ ≤
      ⟪linePencil ho t z, aeval (signedMean ho) (lobattoMajorant u t) (linePencil ho t z)⟫ := by
  by_cases ht' : t = 0
  · simp [ht', linePencil]
  have e := congrArg (aeval (signedMean ho)) (lobattoMajorant_mul u hu ht ht')
  rw [mul_comm (1 - C t * Polynomial.X)] at e
  rw [map_mul, poly_pencil, map_sub, map_one, map_mul, aeval_C, Algebra.algebraMap_eq_smul_one,
    smul_mul_assoc, one_mul] at e
  rw [← mul_apply_eq_comp (aeval (signedMean ho) _), e, _root_.sub_apply, one_apply_eq_self,
    _root_.smul_apply, inner_sub_right, real_inner_smul_right]
  have h := mul_nonpos_of_nonneg_of_nonpos
    (inv_nonneg.mpr (lobattoPoly_pos_at_pole u hu ht ht').le) (residual_sign ho u ht z)
  linarith only [h]

def discreteValue (t : ℝ) := ((1 - t • lobattoOperator 10)⁻¹) 0 0

/-- The scalar dual bound, uniform in the vectors.
Only the test vector is projected onto the subspace of tails. -/
theorem signed_scalar {t : ℝ} (ht : |t| < 1 / 2) (x y : Space ho) :
    2 * ⟪x, lineAway ho y⟫ ≤ ⟪x, linePencil ho t x⟫ +
      discreteValue t * ⟪lineAway ho y, lineAway ho y⟫ := by
  have hu := (linePencil_coercive ho t).isUnit (by linarith)
  let z := Ring.inverse (linePencil ho t) (lineAway ho y)
  have hz : linePencil ho t z = lineAway ho y := op_inverse_apply hu _
  obtain ⟨u, hh, he⟩ := exists_lobatto_nodes (lobattoOperator_isHermitian 10)
    lobatto_eigenvalues_mem lobatto_endpoints.1 lobatto_endpoints.2
  have hp := inverse_majorized ho u hh ht z
  rw [hz, mean_polynomial ho y y _ (lobattoMajorant_natDegree (n := 10) (by decide) u t),
    aeval_lobattoMajorant (lobattoOperator_isHermitian 10) u hh he ht] at hp
  have h := linePencil_positive ho ht.le (x - z)
  rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right,
    ← linePencil_symmetric ho t z, hz, real_inner_comm (lineAway ho y) z,
    real_inner_comm x (lineAway ho y)] at h
  unfold discreteValue
  linarith only [h, hp]

end

end Paley.Higher.SignedLines
