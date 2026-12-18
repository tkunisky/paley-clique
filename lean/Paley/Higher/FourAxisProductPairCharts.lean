/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.FourAxisProductPairBase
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
Recover the sum over all six lines of a mixed pair test.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Higher.ProductPairs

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
open FourAxis Finset
open Rows7To12FromOpenWordCascadePush (Represents)
open SignedLines (PairInput PairExpr evenLine oddLine selfPart)

noncomputable section

attribute [local instance] instPrime
open UniformSpace

variable (ho : Rate)

namespace PairWord

theorem framed_form (a : PairWord) (i : Fin 3)
    (x y : Space ho) :
    ⟪x, op ho (a.framed (rot i)) y⟫ =
      ⟪shiftBy ho (detPathAdj (frame (evenLine i))) (chart ho x),
        op ho a.combo (shiftBy ho (detPathAdj (frame (evenLine i))) (chart ho y))⟫ := by
  have f : frame (evenLine i) = [.perm (rot i)⁻¹] := by fin_cases i <;> rfl
  have g : detPathAdj (frame (evenLine i)) = [.perm (rot i)] := by
    rw [f]
    change [DetLetter.perm ((rot i)⁻¹)⁻¹] = _
    rw [inv_inv]
  rw [framed, turned, op_mul, op_mul, op_mul, op_mul, mul_apply_eq_comp, mul_apply_eq_comp,
    ← chart, ← chart_symm, mul_apply_eq_comp, mul_apply_eq_comp,
    act_adjoint,
    detPathAdj_involutive, g, f]
  rfl
theorem line_inner (p : PairWord) (a : Axis) (x y : Space ho)
    (hy : chart ho y = y) :
    ⟪x,p.radialOp ho a y⟫ = ⟪shiftBy ho (detPathAdj (frame a)) x,
      op ho p.combo (shiftBy ho (detPathAdj (frame a)) y)⟫ := by
  rw [← line_frame, reindex_inner, (on_base ho p _ (pairMask_framed ho a y hy)).1]

theorem sum_lines (p : PairWord) (x y : Space ho) :
    (∑ i, ⟪x,op ho (p.framed (rot i)) y⟫) / 3 =
      (∑ a, ⟪chart ho x,p.radialOp ho a (chart ho y)⟫) / 6 := by
  have h (z : Space ho) : chart ho (chart ho z) = chart ho z := by
    exact (chart_projection ho).idem z
  have he (f : Axis → ℝ) : ∑ a, f a = ∑ i, (f (evenLine i) + f (oddLine i)) := by
    simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, sum_empty]
    simp [evenLine, oddLine, add_assoc]
  rw [he]
  simp_rw [line_inner ho p _ _ _ (h y), frame_on_chart ho _ _ (h x),
    frame_on_chart ho _ _ (h y), ← framed_form ho p, sum_add_distrib]
  ring

theorem mixed_link {A B : Family} {L N : OpenCombo} (ha : Represents A L)
    (hb : Represents B N) (p : PairWord) :
    Link ho (p.mixed A B) (fun x =>
      (∑ a, ⟪chart ho (old ho L x),p.radialOp ho a (chart ho (old ho N x))⟫) / 6) := by
  have h := (Link.sum univ (fun i =>
    link_cross ho (realizes_promote ha)
      (realizes_mul (p.represented (rot i)) (realizes_promote hb)))).scale (1/3)
  have he (x : Space ho) :
      (1/3 : ℝ) * ∑ i, ⟪op ho (promote L) x, op ho (times (p.framed (rot i)) (promote N)) x⟫ =
        (∑ a, ⟪chart ho (old ho L x),p.radialOp ho a (chart ho (old ho N x))⟫) / 6 := by
    simp_rw [op_mul, mul_apply_eq_comp]
    rw [← sum_lines]
    unfold old
    ring
  simp_rw [he] at h
  exact h

end PairWord

end

end Paley.Higher.ProductPairs
