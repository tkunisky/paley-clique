/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.FourAxisHarmonics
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
Eliminate eight auxiliary vectors by completing the square.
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

noncomputable section

attribute [local instance] instPrime
open UniformSpace

variable (ho : Rate)

theorem off_nonneg (a : Axis) (x : Space ho) : 0 ≤ ⟪x, offLine ho a x⟫ := by
  rw [offLine_eq, reindex_inner]
  let y := shiftBy ho (Paley.Arithmetic.AppendixAAdmissible.detPathAdj (frame a)) x
  have e := (lineAway_proj ho).symm y (lineAway ho y)
  rw [(lineAway_proj ho).idem] at e
  exact e ▸ real_inner_self_nonneg

theorem optimize {n : ℕ} {M : Square n} (h : M.PosDef) (v : Vec ho n) :
    let y := -mix M⁻¹ v
    evalForm ho M 1 y + 2 * (∑ i, ⟪y i, v i⟫) = -invCost M v := by
  have hm : evalForm ho M 1 (-mix M⁻¹ v) = invCost M v := by
    rw [cost_eq]
    conv_rhs => enter [2,i,3]; rw [← solve h v i]
    simp only [evalForm, Pi.neg_apply, inner_neg_left, one_apply_eq_self, inner_neg_right,
      neg_neg]
    simp only [mix, inner_sum, real_inner_smul_right]
  simp only [hm, Pi.neg_apply, inner_neg_left, sum_neg_distrib, cost_eq]
  ring

theorem discard (a : Axis) {r : ℝ} (hr : 0 ≤ r) (y : Vec ho 8) :
    0 ≤ evalForm ho (r • (1 : Square 8)) (offLine ho a) y := by
  simp only [evalForm, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one,
    mul_zero, ite_mul, zero_mul, sum_ite_eq, mem_univ, ite_true]
  exact sum_nonneg fun i _ => mul_nonneg hr (off_nonneg ho a _)

end

end Paley.Higher.FourAxis
