/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.FourAxisPencilExpansion
public import Paley.Higher.FourAxisShiftedModes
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
The seven responses and the three coefficients used to exchange the anchors.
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

def firstResponse (a : Axis) (c : ℝ) (x : Vec ho 4) (z : Space ho) :=
  2 * ⟪x 2, z⟫ - ⟪lineAdj ho a (x 0), z⟫ - c * ⟪x 0, z⟫

def secondResponse (a : Axis) (c : ℝ) (x : Vec ho 4) (z : Space ho) :=
  2 * ⟪lineAdj ho a (x 2), z⟫ - ⟪lineAdj ho a (lineAdj ho a (x 0)), z⟫ -
    c * ⟪lineAdj ho a (x 0), z⟫

def lastResponse (a : Axis) (c : ℝ) (x : Vec ho 4) (z : Space ho) :=
  4 * ⟪x 3, z⟫ - 2 * ⟪lineAdj ho a (x 2), z⟫ - c * ⟪x 2, z⟫ -
    (1/2) * ⟪x 0, z⟫ + (c/2) * ⟪lineAdj ho a (x 0), z⟫ - (c/2) * ⟪x 1, z⟫

def signals (a : Axis) (c : ℝ) (x : Vec ho 4) (f : Vec ho 7) :=
  ⟪x 1, f 0⟫ + firstResponse ho a c x (f 1) + ⟪x 0, f 2⟫ +
  ⟪lineAdj ho a (x 0), f 3⟫ + firstResponse ho a c x (f 4) + secondResponse ho a c x (f 5) +
  lastResponse ho a c x (f 6)

def adjustment (a : Axis) (c γ u v : ℝ) (x : Vec ho 4) (z : Space ho) :=
  2 * γ * firstResponse ho a c x z + u * ⟪lineAdj ho a (x 0), z⟫ +
    2 * v * ⟪lineAdj ho a (x 1), z⟫

def images (m : ℕ) (a : Axis) (L : Op ho) (F : Fin 7 → ℕ → ℝ) (z : Space ho) :
    Vec ho 7 := fun i => sideValue ho m a L (F i) z

theorem signals_add (a : Axis) (c : ℝ) (x : Vec ho 4) (f g : Vec ho 7) :
    signals ho a c x (f+g) = signals ho a c x f + signals ho a c x g := by
  simp only [signals, firstResponse, secondResponse, lastResponse, Pi.add_apply,
    inner_add_right]
  ring

variable {m : ℕ}

theorem direction_eval (hm : 0 < m) (a : Axis) {L : Op ho} (h : Commute L (lineAdj ho a))
    (c γ u v : ℝ) (F : Fin 7 → ℕ → ℝ) (x : Vec ho 4) :
    2 * (∑ k : Fin (m+2), ∑ i, direction m c γ u v F k i *
      scalar ho a L (x i) (x 0) k) =
      -(2 * signals ho a c x (images ho m a L F (x 0)) +
        adjustment ho a c γ u v x (L (x 0))) := by
  rw [sum_comm, Fin.sum_univ_four]
  have h0 (a b c d : ℝ) : ![a,b,c,d] 0 = a := rfl
  have h1 (a b c d : ℝ) : ![a,b,c,d] 1 = b := rfl
  have h2 (a b c d : ℝ) : ![a,b,c,d] 2 = c := rfl
  have h3 (a b c d : ℝ) : ![a,b,c,d] 3 = d := rfl
  simp only [direction, h0, h1, h2, h3, add_mul, sub_mul, mul_assoc, sum_add_distrib,
    sum_sub_distrib,
    ← Finset.mul_sum, once_eval ho h, twice_eval ho hm h, cut_eval, delta_zero, delta_one ho h]
  simp only [signals, firstResponse, secondResponse, lastResponse, images, adjustment]
  ring

theorem side_eval (hm : 0 < m) (a : Axis) {L : Op ho} (h : Commute L (lineAdj ho a))
    (hs : SymOp L) (c γ u v : ℝ) (C : ℕ → Square 4) (M : Square 8)
    (F : Fin 7 → ℕ → ℝ) (x : Vec ho 4) (y : Vec ho 8) :
    lineSeries ho a (d := m+1) (fun k => side m c C M F γ u v k) L (Fin.append x y) =
      weighted ho m a C L x + evalForm ho M L y -
      (2 * signals ho a c x (images ho m a L F (x 0)) + adjustment ho a c γ u v x (L (x 0))) +
      2 * (∑ i, ⟪y i, images ho m a L F (x 0) (slot i)⟫) := by
  change (∑ k : Fin (m+2), evalForm ho (side m c C M F γ u v k)
    (L * mode ho a k) (Fin.append x y)) = _
  simp only [side, slab_eval _ _ _ _ (mode_pair ho h hs _), ← scalar.eq_def,
    sum_add_distrib, ← Finset.mul_sum]
  rw [weighted_pad, metric_sum, mul_add, direction_eval ho hm a h,
    sum_comm (s := univ (α := Fin (m+2))) (t := univ (α := Fin 8))]
  simp only [cut_eval, images, sub_eq_add_neg, add_assoc]

end

end Paley.Higher.FourAxis
