/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.Row23FourInputs
public import Paley.Higher.ExchangePairTests

import Mathlib.Tactic

/-!
Express the certified payment as a combination of pair tests.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Higher.RadialTree

open Paley.FreeProb Paley.Tree Paley.Tree.Cholesky
open scoped RealInnerProductSpace
open SignedLines (Color Axis Marks maskLetters rot frame edge edges edge_nf edges_nf frame_gap
  frames_separate frame_cover pull Along axis_stabilizer edge_stabilizer frame_mask Tracks Position
  Outward first second pairAxis along_iff along_pair first_ne axis_ext Label relabel relabel_along
  relabel_pair relabel_mul onLines axis axis_along axis_mul axis_surjective labels_card
  label_sum scalar_sum sum_branch sum_axis site sum_positions)
open SignedLines (mass mass_nil mass_cons mass_append mass_map mass_flat mass_filter mass_congr
  mass_perm mass_fin mass_range mass_add mass_scale mass_sum mass_comm Walk Cut cuts forward
  incoming keep Item Entry shade paint IdentityUnderLabels localList local_permute zig zig_map
  fromPair sum_triple)
open SignedLines (alternate_fix zig_on_line zig_back)
open ResidualTree (moves moves_invariant moves_reduced cell axisWord axisCut diagList axisList
  distanceCode lineCharges root_paths branch_paths axis_paths charge_paths charge)
open SignedLines (copies visible visible_two visible_three visible_four)
open FourAxis Finset
open Row13Tree (embed)
open SignedLines (colors flip01 flip_fix squareList)
open Paley.Arithmetic AppendixAAdmissible Row5PunctureAndRuleCombinatorics
open ChartToOpenPathComparison Row5DetAndAltOpenPaths
open Row12AndRows911BulkMomentsPush Rows9And11And12OutlierSectorBridge Row12IndependentMarkBridge
open Rows7To12FromOpenWordCascadePush (Represents)
open SignedLines (PairInput PairExpr rep_x rep_mul)
open SignedLines.PairInput (unit)
open ExchangeTree (Tests readAt term read_term)
open PairCert.Row23 WideCert.Row23
open SignedLines.PairExpr

noncomputable section

variable (ho : Rate)

theorem line_rev (a : Axis) (p : PairExpr) (x y : Space ho) :
    ⟪x, p.rev.radialOp ho a y⟫ = ⟪p.radialOp ho a x,y⟫ := by
  unfold radialOp
  induction p generalizing x y with
  | one => rfl
  | adj => exact (lineAdj_symm ho a x y).symm
  | signed => exact (lineMean_symm ho a x y).symm
  | scale r p h =>
    rw [rev, eval, eval, _root_.smul_apply, _root_.smul_apply, real_inner_smul_left,
      real_inner_smul_right, h]
  | add p q h g =>
    rw [rev, eval, eval, _root_.add_apply, _root_.add_apply, inner_add_left,
      inner_add_right, h, g]
  | mul p q h g =>
    rw [rev, eval, eval, mul_apply_eq_comp, mul_apply_eq_comp, g, h]

theorem line_cross (a : Axis) (p q : PairExpr) (x y : Space ho) :
    ⟪x, (p.cross q).radialOp ho a y⟫ = ⟪p.radialOp ho a x, q.radialOp ho a y⟫ :=
  line_rev ho a p x _

variable (x : Space ho) (a : Axis)

theorem read_cross (i : Fin 4) (p q : PairExpr) :
    inspect ho x a i (p.cross q) = ⟪p.radialOp ho a (aug ho x i),q.radialOp ho a (chart ho x)⟫ :=
  line_cross ho a p q _ _

theorem read_adj (i : Fin 4) (p : PairExpr) :
    inspect ho x a i (.cross .adj p) =
      ⟪lineAdj ho a (aug ho x i),
    p.radialOp ho a (chart ho x)⟫ := read_cross ho x a i .adj p

theorem read_first (c : ℝ) (p : PairExpr) :
    readAt (inspect ho x a) (ExchangeTree.first c p) =
      FourAxis.firstResponse ho a c (aug ho x) (p.radialOp ho a (chart ho x)) := by
  simp only [ExchangeTree.first,
    map_sub, map_smul, read_term, smul_eq_mul, inspect,
    line_cross, show PairExpr.adj.radialOp ho a = lineAdj ho a from rfl,
    FourAxis.firstResponse]

theorem read_last (c : ℝ) (p : PairExpr) :
    readAt (inspect ho x a) (ExchangeTree.last c p) =
      FourAxis.lastResponse ho a c (aug ho x) (p.radialOp ho a (chart ho x)) := by
  simp only [ExchangeTree.last,
    map_sub, map_add, map_smul, read_term, smul_eq_mul, inspect,
    line_cross, show PairExpr.adj.radialOp ho a = lineAdj ho a from rfl,
    FourAxis.lastResponse]

theorem read_second (c : ℝ) (p : PairExpr) :
    readAt (inspect ho x a) (ExchangeTree.first c (.cross .adj p)) =
      FourAxis.secondResponse ho a c (aug ho x) (p.radialOp ho a (chart ho x)) := by
  rw [read_first,
    FourAxis.firstResponse, FourAxis.secondResponse]
  simp only [line_cross, show PairExpr.adj.radialOp ho a = lineAdj ho a from rfl]

theorem read_adjusted (c γ u v : ℝ) :
    readAt (inspect ho x a) (ExchangeTree.adjusted c γ u v) =
      FourAxis.adjustment ho a c γ u v (aug ho x) (lineMean ho a (chart ho x)) := by
  simp only [ExchangeTree.adjusted,
    map_add, map_smul, read_first, read_term, smul_eq_mul, read_adj,
    FourAxis.adjustment]
  rfl

theorem read_price (w : WideCert.Spec ℝ) (m : ℕ) :
    readAt (inspect ho x a) (ExchangeTree.price w.M w.c (w.test m)) =
      FourAxis.price ho w m a (aug ho x) := by
  simp only [ExchangeTree.price, map_add, map_smul, smul_eq_mul, ExchangeTree.cost,
    map_sum, ExchangeTree.signals, read_second]
  simp only [read_first, read_last, read_term, inspect, line_cross, base_input,
    show PairExpr.adj.radialOp ho a = lineAdj ho a from rfl,
    FourAxis.price, WideCert.invCost, FourAxis.model, FourAxis.signals]

end

end Paley.Higher.RadialTree
