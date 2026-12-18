/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.FourAxisLineOperators
public import Paley.Higher.PairWaves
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
The cosine test for a vector of functions on a line.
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

noncomputable section

attribute [local instance] instPrime
open UniformSpace

variable (ho : Rate)

abbrev Vec (n : ℕ) := Fin n → Space ho

variable {ho} {m : ℕ}

def shiftVec (w : Walk) (x : Vec ho m) : Vec ho m := fun i => travel ho w (x i)

def stepVec (i : Color) (x : Vec ho m) : Vec ho m := fun a => step ho i (x a)

theorem shiftVec_cons (i : Color) (w : Walk) (x : Vec ho m) :
    shiftVec (i :: w) x = stepVec i (shiftVec w x) := by
  funext j
  rw [shiftVec, travel_cons, mul_apply_eq_comp]; rfl

theorem shiftVec_nil (x : Vec ho m) : shiftVec [] x = x := by
  funext i
  rw [shiftVec, travel_nil, one_apply_eq_self]

theorem oscillate {n : ℕ} (B : Fin n → LinearMap.BilinForm ℝ (Vec ho m))
    (hs : ∀ k x y, B k x y = B k y x)
    (hp : ∀ θ x, 0 ≤ ∑ k : Fin n, SignedLines.phase k θ * B k x x)
    (i j : Color)
    (hi : ∀ k x y, B k (stepVec i x) (stepVec i y) = B k x y)
    (hj : ∀ k x y, B k (stepVec j x) (stepVec j y) = B k x y)
    (x : Vec ho m) :
    0 ≤ ∑ k, (B k x (shiftVec (zig i j k) x) + B k x (shiftVec (zig j i k) x)) := by
  have h := doubled_test B hs hp (fun n => shiftVec (zig i j n) x) (fun n => shiftVec (zig j i n) x)
    (fun k a b => by simp only [zig_cons, shiftVec_cons, hi, hj, add_comm])
  have e (i j : Color) : zig i j 0 = [] := rfl
  simpa only [e, shiftVec_nil] using h

def pairing (M : Square m) (L : Op ho) : LinearMap.BilinForm ℝ (Vec ho m) :=
  LinearMap.mk₂ ℝ (fun (x y : Vec ho m) => ∑ a, ∑ b, M a b * ⟪x a,L (y b)⟫)
    (fun _ _ _ => by simp [inner_add_left, mul_add, sum_add_distrib])
    (fun c _ _ => by simp only [Pi.smul_apply, real_inner_smul_left, smul_eq_mul,
      Finset.mul_sum, mul_left_comm])
    (fun _ _ _ => by simp [inner_add_right, mul_add, sum_add_distrib])
    (fun c _ _ => by simp only [Pi.smul_apply, map_smul, real_inner_smul_right, smul_eq_mul,
      Finset.mul_sum, mul_left_comm])

theorem pairing_apply (M : Square m) (L : Op ho) (x y : Vec ho m) :
    pairing M L x y = ∑ a, ∑ b, M a b * ⟪x a,L (y b)⟫ := rfl

theorem pairing_symm {M : Square m} {L : Op ho} (h : M.IsSymm) (hl : SymOp L)
    (x y : Vec ho m) : pairing M L x y = pairing M L y x := by
  rw [pairing_apply, pairing_apply, sum_comm]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  rw [h.apply, real_inner_comm, hl]

theorem pairing_stepVec (M : Square m) {L : Op ho} {i : Color} (hl : Commute L (step ho i))
    (x y : Vec ho m) : pairing M L (stepVec i x) (stepVec i y) = pairing M L x y := by
  rw [pairing_apply, pairing_apply]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  rw [stepVec, stepVec, ← mul_apply_eq_comp L _, hl.eq, mul_apply_eq_comp, step_inner]

variable (ho)

def wave (i j : Color) (k : ℕ) : Op ho :=
  (1 / 2 : ℝ) • (travel ho (zig i j k) + travel ho (zig j i k))

theorem wave_zero (i j : Color) : wave ho i j 0 = 1 := by
  rw [wave, show zig i j 0 = [] from rfl, show zig j i 0 = [] from rfl, travel_nil]
  rw [← two_smul ℝ, smul_smul]
  norm_num

def series {d : ℕ} (i j : Color) (A : Fin (d + 1) → Square m) (L : Op ho)
    (x : Vec ho m) := ∑ k, evalForm ho (A k) (L * wave ho i j k) x

theorem series_eq {d : ℕ} (i j : Color) (A : Fin (d + 1) → Square m) (L : Op ho)
    (x : Vec ho m) :
    series ho i j A L x = (∑ k, (pairing (A k) L x (shiftVec (zig i j k) x) +
      pairing (A k) L x (shiftVec (zig j i k) x))) / 2 := by
  rw [series, Finset.sum_div]
  refine sum_congr rfl fun k _ => ?_
  simp only [pairing_apply, evalForm, wave, mul_apply_eq_comp,
    _root_.smul_apply, _root_.add_apply, map_smul, map_add, real_inner_smul_right,
    inner_add_right, shiftVec, ← sum_add_distrib, Finset.sum_div]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  ring

theorem eval_cheb {d : ℕ} (M : Fin (d + 1) → Square m) (T : Op ho) (θ : ℝ) (x : Vec ho m) :
    ∑ k : Fin (d + 1), SignedLines.phase k θ * pairing (M k) T x x =
      evalForm ho (chebEval d M (Real.cos θ)) T x := by
  rw [evalForm, chebEval]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, phase_cheb, sum_mul,
    pairing_apply, mul_sum, mul_assoc]
  rw [sum_triple]

def offLine (a : Axis) : Op ho := 1 - axisQ ho a

theorem offLine_eq (a : Axis) :
    offLine ho a = reindex ho (frame a) (lineAway ho) := by
  rw [offLine, axisQ, lineStart, reindex, mul_sub, sub_mul, mul_one, act_cancel,
    sub_sub_cancel, reindex]

theorem offLine_symm (a : Axis) : SymOp (offLine ho a) := by
  rw [offLine_eq]
  exact reindex_symm ho _ (lineAway_proj ho).symm

theorem offLine_commutes {a : Axis} {i : Color} (h : Along a i) :
    Commute (offLine ho a) (step ho i) :=
  (Commute.one_left _).sub_left (axisQ_commutes ho h)

end

end Paley.Higher.FourAxis
