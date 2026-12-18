/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.ExchangeFourInputs

import Mathlib.Tactic

/-!
The linear and quadratic prices as tests of clique charts
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Higher.ExchangeTree

open Paley.FreeProb Rows7To12ModelComparisonsPush
open Paley.Tree Paley.Tree.Cholesky SignedLines
open Row13Tree (embed)
open scoped RealInnerProductSpace

noncomputable section

variable (ho : Rows6To23.OpenWordCancellationStmt)

open PairCert.Row17 Finset

open WideCert.Row17

open Row12AndRows911BulkMomentsPush Rows9And11And12OutlierSectorBridge
open Row12IndependentMarkBridge PairInput

def first (c : ℝ) (p : PairExpr) :=
  (2 : ℝ) • term 2 p - term 0 (.cross .adj p) - c • term 0 p

def last (c : ℝ) (p : PairExpr) :=
  (4 : ℝ) • term 3 p - (2 : ℝ) • term 2 (.cross .adj p) - c • term 2 p -
    (1/2 : ℝ) • term 0 p + (c/2) • term 0 (.cross .adj p) - (c/2) • term 1 p

def signals (c : ℝ) (p : Fin 7 → PairExpr) :=
  term 1 (p 0) + first c (p 1) + term 0 (p 2) + term 0 (.cross .adj (p 3)) +
    first c (p 4) + first c (.cross .adj (p 5)) + last c (p 6)

def cost (M : Square 8) (p : Fin 7 → PairExpr) :=
  ∑ i, ∑ j, M⁻¹ i j • term 0 ((p (WideCert.slot i)).cross (p (WideCert.slot j)))

def price (M : Square 8) (c : ℝ) (p : Fin 7 → PairExpr) :=
  cost M p + (2 : ℝ) • signals c p

def adjusted (c γ u v : ℝ) :=
  (2 * γ) • first c .signed + u • term 0 (.cross .adj .signed) +
    (2 * v) • term 1 (.cross .adj .signed)

variable (x : Space ho) (a : Axis)

theorem read_cross (i : Fin 4) (p q : PairExpr) :
    inspect ho x a i (p.cross q) = ⟪p.lineOp ho a (aug ho x i),q.lineOp ho a (chart ho x)⟫ :=
  p.line_cross ho a q _ _

theorem read_adj (i : Fin 4) (p : PairExpr) :
    inspect ho x a i (.cross .adj p) =
      ⟪lineAdj ho a (aug ho x i), p.lineOp ho a (chart ho x)⟫ := read_cross ho x a i .adj p

theorem read_first (c : ℝ) (p : PairExpr) :
    readAt (inspect ho x a) (first c p) =
      WideCert.firstResponse ho a c (aug ho x) (p.lineOp ho a (chart ho x)) := by
  simp only [first, map_sub, map_smul, read_term, smul_eq_mul, inspect,
    PairExpr.line_cross, show PairExpr.adj.lineOp ho a = lineAdj ho a from rfl,
    WideCert.firstResponse]

theorem read_last (c : ℝ) (p : PairExpr) :
    readAt (inspect ho x a) (last c p) =
      WideCert.lastResponse ho a c (aug ho x) (p.lineOp ho a (chart ho x)) := by
  simp only [last, map_sub, map_add, map_smul, read_term, smul_eq_mul, inspect,
    PairExpr.line_cross, show PairExpr.adj.lineOp ho a = lineAdj ho a from rfl,
    WideCert.lastResponse]

theorem read_second (c : ℝ) (p : PairExpr) :
    readAt (inspect ho x a) (first c (.cross .adj p)) =
      WideCert.secondResponse ho a c (aug ho x) (p.lineOp ho a (chart ho x)) := by
  rw [read_first, WideCert.firstResponse, WideCert.secondResponse]
  simp only [PairExpr.line_cross, show PairExpr.adj.lineOp ho a = lineAdj ho a from rfl]

theorem read_adjusted (c γ u v : ℝ) :
    readAt (inspect ho x a) (adjusted c γ u v) =
      WideCert.adjustment ho a c γ u v (aug ho x) (lineMean ho a (chart ho x)) := by
  simp only [adjusted, map_add, map_smul, read_first, read_term, smul_eq_mul, read_adj,
    WideCert.adjustment]
  rfl

theorem read_price (w : WideCert.Spec ℝ) (m : ℕ) :
    readAt (inspect ho x a) (price w.M w.c (w.test m)) =
      w.price ho m a (aug ho x) := by
  simp only [price, map_add, map_smul, smul_eq_mul, cost, map_sum, signals, read_second]
  simp only [read_first, read_last, read_term, inspect, PairExpr.line_cross, base_input,
    show PairExpr.adj.lineOp ho a = lineAdj ho a from rfl,
    WideCert.Spec.price, WideCert.invCost, WideCert.Spec.model, WideCert.signals]

end

end Paley.Higher.ExchangeTree
