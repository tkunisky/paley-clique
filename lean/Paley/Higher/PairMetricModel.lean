/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.PairPencilEntries

import Mathlib.Tactic

/-!
# Completing the pair penalty in the model

The inverse acts on the two multiplier images before either image is compressed.
The projection on the two discarded inputs carries a nonnegative charge.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Higher.PairCert

open Paley.FreeProb Rows7To12ModelComparisonsPush
open Paley.Tree Paley.Tree.Cholesky SignedLines Finset
open scoped RealInnerProductSpace

noncomputable section

variable (ho : Rows6To23.OpenWordCancellationStmt)

def metric (m : PairMetric) : Square 2 := !![m.a, m.b; m.b, m.d]

def response (c : ℝ) (a : Axis) (g : PairExpr) (x : Vec ho 3) :=
  2 * ⟪x 2, g.lineOp ho a (x 0)⟫ - ⟪x 0, (g.subtractor c).lineOp ho a (x 0)⟫

def price (c : ℝ) (a : Axis) (w : PairTest) (x : Vec ho 3) :=
  ⟪x 0, (w.m.cost w.f w.g).lineOp ho a (x 0)⟫ +
  2 * ⟪x 1, w.f.lineOp ho a (x 0)⟫ + 2 * response ho c a w.g x

theorem response_eq (c : ℝ) (a : Axis) (g : PairExpr) (x : Vec ho 3) :
    response ho c a g x =
      2 * ⟪x 2, g.lineOp ho a (x 0)⟫ -
        (⟪lineAdj ho a (x 0), g.lineOp ho a (x 0)⟫ + c * ⟪x 0, g.lineOp ho a (x 0)⟫) := by
  change _ - ⟪x 0, ((PairExpr.adj.cross g).lineOp ho a + c • g.lineOp ho a) (x 0)⟫ = _
  rw [_root_.add_apply, _root_.smul_apply, inner_add_right, real_inner_smul_right,
    PairExpr.line_cross]
  rfl

def optimizer (a : Axis) (w : PairTest) (x : Space ho) : Vec ho 2 :=
  ![-(w.m.first w.f w.g).lineOp ho a x, -(w.m.second w.f w.g).lineOp ho a x]

theorem minimize (a : Axis) {w : PairTest} (h : w.m.Positive) (x : Space ho) :
    let y := optimizer ho a w x
    evalForm ho (metric w.m) 1 y + 2 * ⟪y 0, w.f.lineOp ho a x⟫ +
      2 * ⟪y 1, w.g.lineOp ho a x⟫ = -⟪x, (w.m.cost w.f w.g).lineOp ho a x⟫ := by
  let u := (w.m.first w.f w.g).lineOp ho a x
  let v := (w.m.second w.f w.g).lineOp ho a x
  have hu : w.m.a • u + w.m.b • v = w.f.lineOp ho a x ∧
      w.m.b • u + w.m.d • v = w.g.lineOp ho a x := by
    simpa only [u, v, PairMetric.first, PairMetric.second, PairExpr.lineOp, PairExpr.eval,
      _root_.add_apply, _root_.smul_apply] using
      PairMetric.solve h (w.f.lineOp ho a x) (w.g.lineOp ho a x)
  have he : ⟪x,(w.m.cost w.f w.g).lineOp ho a x⟫ =
      ⟪w.f.lineOp ho a x, u⟫ + ⟪w.g.lineOp ho a x, v⟫ := by
    change ⟪x, ((w.f.cross (w.m.first w.f w.g)).lineOp ho a +
      (w.g.cross (w.m.second w.f w.g)).lineOp ho a) x⟫ = _
    rw [_root_.add_apply, inner_add_right, PairExpr.line_cross, PairExpr.line_cross]
  change evalForm ho (metric w.m) 1 ![-u,-v] + 2 * ⟪-u, w.f.lineOp ho a x⟫ +
    2 * ⟪-v, w.g.lineOp ho a x⟫ = _
  rw [he, ← hu.1, ← hu.2]
  simp only [evalForm, metric, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, one_apply_eq_self, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, inner_neg_left, inner_neg_right]
  rw [real_inner_comm u v]
  ring

theorem off_nonneg (a : Axis) (x : Space ho) : 0 ≤ ⟪x, offLine ho a x⟫ := by
  rw [offLine_eq, reindex_inner]
  let y := act ho (Paley.Arithmetic.AppendixAAdmissible.detPathAdj (frame a)) x
  have e := (lineAway_proj ho).symm y (lineAway ho y)
  rw [(lineAway_proj ho).idem] at e
  exact e ▸ real_inner_self_nonneg

theorem discard (a : Axis) {r : ℝ} (hr : 0 ≤ r) (y : Vec ho 2) :
    0 ≤ evalForm ho (r • (1 : Square 2)) (offLine ho a) y := by
  simp only [evalForm, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one,
    mul_zero, ite_mul, zero_mul, sum_ite_eq, mem_univ, ite_true]
  exact sum_nonneg fun i _ => mul_nonneg hr (off_nonneg ho a _)

end

end Paley.Higher.PairCert
