/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.FourAxisProductCost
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
Eliminate the eight auxiliary variables while retaining the signed cubic on both clique weights.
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
open WideCert (blocks slab split_sum constant shift twice shift_sum slot direction side
  mix invCost solve cost_eq Spec)
open WideCert.Spec (leading coupling charge)

noncomputable section

attribute [local instance] instPrime
open UniformSpace

variable (ho : Rate)

variable {w g : Spec ℝ} {m : ℕ}

theorem signals_sub (a : Axis) (c : ℝ) (x : Vec ho 4) (f u : Vec ho 7) :
    signals ho a c x (f - u) = signals ho a c x f - signals ho a c x u := by
  rw [eq_sub_iff_add_eq, ← signals_add, sub_add_cancel]

theorem comparison (R : Grid) (h : Valid R w g m) (a : Axis) (x : Vec ho 4) :
    evalForm ho w.U (lineMean ho a) x + price ho R w g m a x +
      adjustment ho a w.c w.γ w.u w.v x (lineMean ho a (x 0)) -
      evalForm ho g.U (R.line ho a) x ≤
    FourAxis.weighted ho m a w.D 1 x + FourAxis.weighted ho m a w.T (axisQ ho a) x := by
  let f := fun i => model ho R w g m a (x 0) (slot i)
  let y := -mix w.M⁻¹ f
  have hp := product_series (d := m+1) ho R (fun k => w.leading m k)
    (fun k => w.coupling m k) (fun k => g.coupling m k) (fun k => w.charge m k)
    h.symm h.pd a (Fin.append x y)
  rw [sub_eq_add_neg, sub_eq_add_neg, leading_eval ho R h, coupling_eval ho R h,
    charge_eval ho R h, cubic_eval ho R h] at hp
  have he : evalForm ho w.M 1 y + 2 * (∑ i, ⟪y i, f i⟫) = -invCost w.M f :=
    optimize ho h.positive f
  have hf : model ho R w g m a (x 0) =
      images ho m a 1 w.f (x 0) + images ho m a (lineMean ho a) w.l (x 0) -
        images ho m a (R.line ho a) g.l (x 0) := rfl
  simp only [f, hf, Pi.sub_apply, Pi.add_apply, inner_add_right, inner_sub_right,
    sum_add_distrib, sum_sub_distrib] at he
  rw [← weighted_split, price, hf, signals_sub, signals_add]
  simp only [Pi.sub_apply, Pi.add_apply]
  linarith only [hp, he, discard ho a h.aux y]

end

end Paley.Higher.FourAxis.ProductRule
