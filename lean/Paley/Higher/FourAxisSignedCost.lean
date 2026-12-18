/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.FourAxisSignals
public import Paley.Higher.FourAxisQuadraticCost
import all Paley.FreeProb.Rows7To12FromOpenWordCascade
import all Paley.Arithmetic.Toolkit.AdmissiblePaths
import all Paley.Tree.FreeProductRealization
import all Paley.Tree.FreeProductProjection
import all Paley.Tree.CliqueStateFaces
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
import all Paley.FreeProb.Rows7To12ModelComparisons
import all Paley.FreeProb.Rows7To12UnconditionalComparison

import Mathlib.Tactic

/-!
The signed inequality on four inputs. The cubic term only acts on the first input.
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
open AppendixACofactor MonodromyRecord Row5PureCovariantMarginalClosure
open Row5DetRuleAndCenterComplete
open scoped Matrix.Norms.Elementwise
open SignedLines (Color Axis Marks maskLetters rot frame edge edges edge_nf edges_nf frame_gap
  frames_separate frame_cover pull Along axis_stabilizer edge_stabilizer frame_mask Tracks Position
  Outward first second pairAxis along_iff along_pair first_ne axis_ext Label relabel relabel_along
  relabel_pair relabel_mul onLines axis axis_along axis_mul axis_surjective labels_card
  label_sum scalar_sum sum_branch sum_axis site sum_positions)
open Cholesky Finset
open SignedLines (Walk zig zig_cons doubled_test phase_cheb sum_triple)
open SignedLines (PairExpr)
open PairCert (harmonic combo previous affine cut delta timesShift)
open WideCert (blocks slab split_sum constant shift twice shift_sum slot direction side
  mix invCost solve cost_eq Spec)
open WideCert.Spec (leading coupling charge)

noncomputable section

attribute [local instance] instPrime
open UniformSpace

variable (ho : Rate)

variable (w : Spec ℝ)

structure Feasible (m : ℕ) (p r l : ℝ) : Prop where
  count : 0 < m
  positive : w.M.PosDef
  aux : 0 ≤ w.ρ
  symm : ∀ k : Fin (m + 2), (w.leading m k).IsSymm ∧ (w.coupling m k).IsSymm ∧
    (w.charge m k).IsSymm
  pd : ∀ s ∈ Set.Icc (-1 : ℝ) 1,
    JointTest (chebEval (m + 1) (fun k => w.leading m k) s)
      (chebEval (m + 1) (fun k => w.coupling m k) s)
      (chebEval (m + 1) (fun k => w.charge m k) s) p r l

def model (m : ℕ) (a : Axis) (z : Space ho) : Vec ho 7 :=
  fun i => (w.test m i).radialOp ho a z

def price (m : ℕ) (a : Axis) (x : Vec ho 4) :=
  invCost w.M (fun i => model ho w m a (x 0) (slot i)) +
    2 * signals ho a w.c x (model ho w m a (x 0))

variable {w} {m : ℕ} {p r l : ℝ}

theorem leading_eval (h : Feasible w m p r l) (a : Axis) (x : Vec ho 4) (y : Vec ho 8) :
    lineSeries (d := m+1) ho a (fun k => w.leading m k) 1 (Fin.append x y) =
      weighted ho m a (fun k => w.D k + w.T k) 1 x + evalForm ho w.M 1 y -
      2 * signals ho a w.c x (images ho m a 1 w.f (x 0)) +
      2 * (∑ i, ⟪y i, images ho m a 1 w.f (x 0) (slot i)⟫) := by
  rw [leading, side_eval ho h.count a (Commute.one_left _) (fun _ _ => rfl)]
  simp only [adjustment, mul_zero, zero_mul, add_zero]

theorem coupling_eval (h : Feasible w m p r l) (a : Axis) (x : Vec ho 4) (y : Vec ho 8) :
    -lineSeries (d := m+1) ho a (fun k => w.coupling m k) (lineMean ho a) (Fin.append x y) =
      -evalForm ho w.U (lineMean ho a) x -
      (2 * signals ho a w.c x (images ho m a (lineMean ho a) w.l (x 0)) +
        adjustment ho a w.c w.γ w.u w.v x (lineMean ho a (x 0))) +
      2 * (∑ i, ⟪y i, images ho m a (lineMean ho a) w.l (x 0) (slot i)⟫) := by
  unfold coupling
  rw [neg_series, neg_neg, side_eval ho h.count a (lineAdj_commutes ho a)
      (lineMean_symm ho a), weighted_one ho h.count,
    show evalForm ho 0 (lineMean ho a) y = 0 by simp [evalForm], add_zero]

theorem charge_eval (h : Feasible w m p r l) (a : Axis) (x : Vec ho 4) (y : Vec ho 8) :
    lineSeries (d := m+1) ho a (fun k => w.charge m k) (offLine ho a) (Fin.append x y) =
      weighted ho m a w.T (offLine ho a) x +
        evalForm ho (w.ρ • (1 : Square 8)) (offLine ho a) y := by
  have hc : Commute (offLine ho a) (lineAdj ho a) := by
    unfold lineAdj
    exact ((offLine_commutes ho ((along_iff a _).mpr (.inl rfl))).add_right
      (offLine_commutes ho ((along_iff a _).mpr (.inr rfl)))).smul_right _
  rw [charge, side_eval ho h.count a hc (offLine_symm ho a)]
  simp only [signals, adjustment, images, firstResponse, secondResponse, lastResponse,
    Pi.zero_apply, zero_apply, inner_zero_right, sum_const_zero, zero_mul, mul_zero,
    add_zero, sub_zero]

theorem signed_comparison (h : Feasible w m p r l) (a : Axis) (x : Vec ho 4) :
    evalForm ho w.U (lineMean ho a) x + price ho w m a x +
      adjustment ho a w.c w.γ w.u w.v x (lineMean ho a (x 0)) -
      l * ⟪x 0,cubeLine ho a (x 0)⟫ ≤
    weighted ho m a w.D 1 x + weighted ho m a w.T (axisQ ho a) x := by
  let f := fun i => model ho w m a (x 0) (slot i)
  let y := -mix w.M⁻¹ f
  have hp := pencil_series (d := m+1) ho (fun k => w.leading m k)
    (fun k => w.coupling m k) (fun k => w.charge m k) h.symm h.pd a (Fin.append x y)
  rw [sub_eq_add_neg, sub_eq_add_neg, leading_eval ho h, coupling_eval ho h, charge_eval ho h]
    at hp
  rw [show Fin.append x y (0 : Fin 12) = x 0 from rfl] at hp
  have he : evalForm ho w.M 1 y + 2 * (∑ i, ⟪y i, f i⟫) = -invCost w.M f :=
    optimize ho h.positive f
  have hf : model ho w m a (x 0) =
      images ho m a 1 w.f (x 0) + images ho m a (lineMean ho a) w.l (x 0) := rfl
  simp only [f, hf, Pi.add_apply, inner_add_right, sum_add_distrib] at he
  rw [← weighted_split, price, hf, signals_add]
  simp only [Pi.add_apply]
  linarith only [hp, he, discard ho a h.aux y]

end

end Paley.Higher.FourAxis
