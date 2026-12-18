/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.FourAxisCosineComparison
public import Paley.Higher.WideSignedComparison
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
Chebyshev modes and the line action of the existing pair expressions.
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

def lineAdj (a : Axis) : Op ho :=
  (1/2 : ℝ) • (step ho (first a) + step ho (second a))

theorem lineAdj_symm (a : Axis) : SymOp (lineAdj ho a) := by
  intro x y
  simp only [lineAdj, _root_.smul_apply, _root_.add_apply, real_inner_smul_left,
    real_inner_smul_right, inner_add_left, inner_add_right, step_symm ho _ _ _]

theorem lineAdj_commutes (a : Axis) : Commute (lineMean ho a) (lineAdj ho a) := by
  have he := (lineMean_commutes ho ((along_iff a _).mpr (.inl rfl))).eq
  have hf := (lineMean_commutes ho ((along_iff a _).mpr (.inr rfl))).eq
  unfold Commute SemiconjBy lineAdj
  rw [mul_smul_comm, smul_mul_assoc, mul_add, add_mul, he, hf]

def _root_.Paley.Higher.SignedLines.PairExpr.radialOp (a : Axis) (p : PairExpr) :
    Op ho := p.eval 1 (lineAdj ho a) (lineMean ho a)

def mode (a : Axis) (k : ℕ) : Op ho := wave ho (first a) (second a) k

theorem mode_zero (a : Axis) : mode ho a 0 = 1 := wave_zero ho _ _

theorem mode_one (a : Axis) : mode ho a 1 = lineAdj ho a := by
  simp only [mode, wave, zig_cons, show ∀ i j, zig i j 0 = [] from fun _ _ => rfl,
    travel_cons, travel_nil, mul_one, lineAdj]

theorem mode_rec (a : Axis) (n : ℕ) :
    mode ho a (n + 2) = (2 : ℝ) • (lineAdj ho a * mode ho a (n + 1)) - mode ho a n := by
  have h (i j : Color) :
      step ho i * travel ho (zig i j (n + 1)) = travel ho (zig j i n) := by
    rw [zig_cons, travel_cons, ← mul_assoc, step_sq, one_mul]
  have e (i j : Color) :
      travel ho (zig i j (n + 2)) = step ho i * travel ho (zig j i (n + 1)) := by
    rw [zig_cons, travel_cons]
  simp only [mode, wave, lineAdj, e, smul_mul_assoc, mul_smul_comm, add_mul, mul_add, h]
  module

theorem mode_commutes {a : Axis} {P : Op ho} (hp : Commute P (lineAdj ho a)) (n : ℕ) :
    Commute P (mode ho a n) := by
  induction n using Nat.twoStepInduction with
  | zero => rw [mode_zero]; exact Commute.one_right _
  | one => rw [mode_one]; exact hp
  | more n ih jh =>
    rw [mode_rec]
    exact ((hp.mul_right jh).smul_right _).sub_right ih

theorem mode_symm (a : Axis) (n : ℕ) : SymOp (mode ho a n) := by
  induction n using Nat.twoStepInduction with
  | zero => rw [mode_zero]; exact fun _ _ => rfl
  | one => rw [mode_one]; exact lineAdj_symm ho a
  | more n ih jh =>
    intro x y
    rw [mode_rec]
    simp only [_root_.sub_apply, _root_.smul_apply, mul_apply_eq_comp,
      inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right]
    rw [ih x y, lineAdj_symm ho a, jh, ← mul_apply_eq_comp, ← mul_apply_eq_comp,
      (mode_commutes ho (Commute.refl _) _).eq]

theorem mode_pair {a : Axis} {P : Op ho} (hp : Commute P (lineAdj ho a))
    (hs : SymOp P) (n : ℕ) (x y : Space ho) :
    ⟪x,(P * mode ho a n) y⟫ = ⟪y,(P * mode ho a n) x⟫ := by
  rw [mul_apply_eq_comp, ← hs, real_inner_comm, mode_symm ho a n,
    ← mul_apply_eq_comp, (mode_commutes ho hp n).eq]

theorem harmonic_op (a : Axis) (n : ℕ) : (harmonic n).radialOp ho a = mode ho a n := by
  induction n using Nat.twoStepInduction with
  | zero => exact (mode_zero ho a).symm
  | one => exact (mode_one ho a).symm
  | more n ih jh =>
    change (2 : ℝ) • (lineAdj ho a * (harmonic (n + 1)).radialOp ho a) +
      (-1 : ℝ) • (harmonic n).radialOp ho a = _
    rw [ih, jh, mode_rec, neg_one_smul, sub_eq_add_neg]

theorem combo_op (a : Axis) (v : ℕ → ℝ) (n : ℕ) :
    (combo v n).radialOp ho a = ∑ k : Fin n, v k • mode ho a k := by
  rw [Fin.sum_univ_eq_sum_range (f := fun k => v k • mode ho a k)]
  induction n with
  | zero =>
    change (0 : ℝ) • (1 : Op ho) = _
    simp
  | succ n ih =>
    change (combo v n).radialOp ho a + v n • (harmonic n).radialOp ho a = _
    rw [ih, harmonic_op, sum_range_succ]

variable {m : ℕ}

theorem mode_next (a : Axis) (k : ℕ) :
    mode ho a (k + 1) + mode ho a (previous k) =
      (2 : ℝ) • (lineAdj ho a * mode ho a k) := by
  cases k with
  | zero =>
    rw [show previous 0 = 1 from rfl, mode_one, mode_zero, mul_one, two_smul]
  | succ k =>
    rw [show previous (k + 1) = k by simp [previous], mode_rec, sub_add_cancel]

def scalar (a : Axis) (L : Op ho) (x y : Space ho) (k : ℕ) :=
  ⟪x,(L * mode ho a k) y⟫

theorem scalar_sum (a : Axis) (L : Op ho) (x y : Space ho) (v : ℕ → ℝ) :
    ∑ k : Fin m, v k * scalar ho a L x y k =
      ⟪x, L ((combo v m).radialOp ho a y)⟫ := by
  rw [combo_op]
  simp only [scalar, mul_apply_eq_comp, _root_.sum_apply, _root_.smul_apply, map_sum,
    map_smul, inner_sum, real_inner_smul_right]

def sideValue (m : ℕ) (a : Axis) (L : Op ho) (v : ℕ → ℝ) (x : Space ho) :=
  L ((combo v m).radialOp ho a x)

theorem zero_apply (m : ℕ) (a : Axis) (L : Op ho) (x : Space ho) :
    sideValue ho m a L 0 x = 0 := by simp [sideValue, combo_op]

end

end Paley.Higher.FourAxis
