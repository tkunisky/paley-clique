/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.FourAxisLink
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
Lift transposes and cross terms from the two-axis combinations.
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
open Rows7To12FromOpenWordCascadePush (Represents)
open SignedLines (localDet localDet_rep localDet_transpose symmetricDet wordCombo
  adjCombo adj_eval selfPart rep_mul rep_adj fieldCubic PairExpr)
open Finset

noncomputable section

attribute [local instance] instPrime
open UniformSpace

variable (ho : Rate)

open SignedLines (centerCombo)
variable {A D : Family} {L N : OpenCombo}

theorem adj_pair (L : OpenCombo) (x y : Space ho) :
    ⟪old ho L x, y⟫ = ⟪x, old ho (adjCombo L) y⟫ := by
  refine (dense ho).induction_on x (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro a
  refine (dense ho).induction_on y (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro b
  rw [old, old, op_vec, op_vec]
  refine tendsto_nhds_unique (inner_limit ho _ _) ((inner_limit ho _ _).congr ?_)
  intro n
  simp only [Subalgebra.coe_mul, Pi.mul_apply, elt, ev, run_promote, adj_eval, transpose_mul,
    Matrix.mul_assoc]

theorem rep_link (h : Represents A L) :
    Link ho (fun p => selfPart (A p)) (fun x => ⟪x,old ho L x⟫) := by
  refine ⟨?_,_,rep_scale (1/2) (rep_add (realizes_promote h) (realizes_promote (rep_adj h))),?_⟩
  · intro p _ hp
    change (selfPart (A p)).IsHermitian
    rw [selfPart, isHermitian_iff_isSymm, IsSymm, transpose_smul, transpose_add,
      transpose_transpose, add_comm]
  · intro x
    rw [op_scale, op_append, _root_.smul_apply, _root_.add_apply, real_inner_smul_right,
      inner_add_right, ← old, ← old, ← adj_pair, real_inner_comm x (old ho L x)]
    ring

theorem rep_cross (h : Represents A L) (g : Represents D N) :
    Link ho (fun p => selfPart ((A p)ᵀ * D p)) (fun x => ⟪old ho L x, old ho N x⟫) := by
  have he := rep_link ho (rep_mul (rep_adj h) g)
  simp_rw [old_mul, mul_apply_eq_comp, ← adj_pair] at he
  exact he

theorem op_center (c : ℝ) (x : Space ho) :
    old ho (centerCombo c) x =
      chart ho (vertex ho (chart ho x)) - c • chart ho x := by
  rw [centerCombo, chartChebCombo, old_add, old_scale, old_mul, old_mul, _root_.add_apply,
    _root_.smul_apply, mul_apply_eq_comp, mul_apply_eq_comp, neg_smul, ← sub_eq_add_neg]
  rfl

end

end Paley.Higher.FourAxis
