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
Multiplying a series by the adjacency operator once and twice.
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

variable {m n : ℕ} {a : Axis} {L : Op ho}

theorem adj_shift (hm : m < n) (hn : 2 ≤ n) (h : Commute L (lineAdj ho a))
    (x y : Space ho) (v : ℕ → ℝ) :
    ∑ k : Fin n, shift m v k * scalar ho a L x y k =
      ∑ k : Fin m, v k * scalar ho a L (lineAdj ho a x) y k := by
  rw [shift_sum hm hn, Finset.sum_div]
  refine sum_congr rfl fun k _ => ?_
  unfold scalar
  rw [← inner_add_right, ← _root_.add_apply, ← mul_add, mode_next, mul_smul_comm,
    ← mul_assoc, h.eq, mul_assoc, _root_.smul_apply, real_inner_smul_right,
    mul_apply_eq_comp (lineAdj ho a), ← lineAdj_symm ho a]
  ring

theorem once_eval (h : Commute L (lineAdj ho a)) (x y : Space ho) (v : ℕ → ℝ) :
    ∑ k : Fin (m+2), shift m v k * scalar ho a L x y k =
      ⟪lineAdj ho a x, sideValue ho m a L v y⟫ := by
  rw [adj_shift ho (by omega) (by omega) h, scalar_sum]
  rfl

theorem twice_eval (hm : 0 < m) (h : Commute L (lineAdj ho a))
    (x y : Space ho) (v : ℕ → ℝ) :
    ∑ k : Fin (m+2), twice m v k * scalar ho a L x y k =
      ⟪lineAdj ho a (lineAdj ho a x), sideValue ho m a L v y⟫ := by
  rw [twice, adj_shift ho (by omega) (by omega) h, adj_shift ho (by omega) (by omega) h,
    scalar_sum]
  rfl

theorem cut_eval (a : Axis) (L : Op ho) (x y : Space ho) (v : ℕ → ℝ) :
    ∑ k : Fin (m+2), cut m v k * scalar ho a L x y k = ⟪x, sideValue ho m a L v y⟫ := by
  rw [PairCert.cut_sum, scalar_sum]
  rfl

theorem delta_zero (a : Axis) (L : Op ho) (x y : Space ho) (c : ℝ) :
    ∑ k : Fin (m+2), delta 0 k c * scalar ho a L x y k = c * ⟪x, L y⟫ := by
  rw [PairCert.delta_sum _ _ _ (by omega), scalar, mode_zero, mul_one]

theorem delta_one (h : Commute L (lineAdj ho a)) (x y : Space ho) (c : ℝ) :
    ∑ k : Fin (m+2), delta 1 k c * scalar ho a L x y k = c * ⟪lineAdj ho a x, L y⟫ := by
  rw [PairCert.delta_sum _ _ _ (by omega), scalar, mode_one, h.eq, mul_apply_eq_comp,
    ← lineAdj_symm ho a]

end

end Paley.Higher.FourAxis
