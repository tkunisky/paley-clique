/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.FourAxisJointComparison
import all Paley.FreeProb.Rows7To12FromOpenWordCascade
import all Paley.Arithmetic.Toolkit.AdmissiblePaths
import all Paley.Tree.FreeProductRealization
import all Paley.Tree.FreeProductProjection
import all Paley.Tree.CliqueStateFaces
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric

import Mathlib.Tactic

/-!
A self-adjoint contraction commuting with a nonnegative quadratic form contracts that form.
The energy increments along its powers increase, and the energies stay bounded.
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
open Cholesky Row13Tree Finset
open Polynomial hiding degree
open scoped Kronecker Matrix.Norms.Elementwise

noncomputable section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {U D : H →L[ℝ] H}

theorem apply_eq (h : Commute U D) (x : H) : U (D x) = D (U x) :=
  DFunLike.congr_fun h.eq x

theorem decreases_aux (hu : SymOp U) (hp : PosOp D) (hc : Commute U D)
    (x : H) :
    ⟪U x, D (U x)⟫ - ⟪x,D x⟫ ≤
      ⟪U (U x), D (U (U x))⟫ - ⟪U x, D (U x)⟫ := by
  have e := hp (U (U x) - x)
  rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right, hu (U x) (D x),
    apply_eq hc, ← apply_eq hc (U x), ← hu x (D (U x)), apply_eq hc] at e
  linarith only [e]

theorem decreases (hu : SymOp U) (hn : ‖U‖ ≤ 1) (hp : PosOp D) (hc : Commute U D)
    (x : H) : ⟪U x,D (U x)⟫ ≤ ⟪x,D x⟫ := by
  let z (n : ℕ) := (U ^ n) x
  let f (n : ℕ) := ⟪z n, D (z n)⟫
  have he (n) : z (n+1) = U (z n) := by simp only [z, pow_succ', mul_apply_eq_comp]
  have hi : Monotone (fun n => f (n+1) - f n) := by
    apply monotone_nat_of_le_succ
    intro n
    simp only [f, he]
    exact decreases_aux hu hp hc _
  have hf (n : ℕ) : (n : ℝ) * (f 1 - f 0) ≤ f n := by
    induction n with
    | zero => simpa [f, z] using hp x
    | succ n ih =>
      rw [Nat.cast_succ, add_mul, one_mul]
      linarith only [ih, show f 1 - f 0 ≤ f (n+1) - f n from hi (Nat.zero_le n)]
  have hb (n : ℕ) : f n ≤ ‖x‖ * (‖D‖ * ‖x‖) := by
    have hz : ‖z n‖ ≤ ‖x‖ := by
      induction n with
      | zero => simp [z]
      | succ n ih =>
        rw [he]
        exact (U.le_opNorm _).trans ((mul_le_of_le_one_left (norm_nonneg _) hn).trans ih)
    exact (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans
      (mul_le_mul hz ((D.le_opNorm _).trans (mul_le_mul_of_nonneg_left hz (norm_nonneg _)))
        (norm_nonneg _) (norm_nonneg _)))
  by_contra! h
  have ha : 0 < f 1 - f 0 := by simpa [f, z, sub_pos] using h
  obtain ⟨n, hn'⟩ := exists_nat_gt (‖x‖ * (‖D‖ * ‖x‖) / (f 1 - f 0))
  exact ((div_lt_iff₀ ha).mp hn').not_ge ((hf n).trans (hb n))

theorem positive_factor (hu : SymOp U) (hn : ‖U‖ ≤ 1) (hp : PosOp D)
    (hc : Commute U D) : PosOp ((1 - U) * D : H →L[ℝ] H) := by
  intro x
  have h := hp (x - U x)
  rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right, hu x, apply_eq hc] at h
  rw [mul_apply_eq_comp, _root_.sub_apply, one_apply_eq_self, inner_sub_right, apply_eq hc]
  linarith only [h, decreases hu hn hp hc x]

end

end Paley.Higher.FourAxis.ProductRule
