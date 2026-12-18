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
Evaluation of the four input block and eight auxiliary coordinates.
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

variable {ho}

theorem block_eval (C : Square 4) (M : Square 8) (P : Op ho) (x : Vec ho 4) (y : Vec ho 8) :
    evalForm ho (blocks C M) P (Fin.append x y) = evalForm ho C P x + evalForm ho M P y := by
  simp only [evalForm, WideCert.blocks,
     Matrix.of_apply, split_sum, Fin.append_left, Fin.append_right,
    zero_mul, sum_const_zero, add_zero, zero_add]

theorem slab_eval (C : Square 4) (M : Square 8) (f : Fin 4 → ℝ) (g : Fin 8 → ℝ)
    {P : Op ho} (hs : ∀ x y, ⟪x, P y⟫ = ⟪y, P x⟫) (x : Vec ho 4) (y : Vec ho 8) :
    evalForm ho (slab C M f g) P (Fin.append x y) =
      evalForm ho C P x + evalForm ho M P y +
      2 * ((∑ i, f i * ⟪x i, P (x 0)⟫) + ∑ j, g j * ⟪y j, P (x 0)⟫) := by
  rw [← block_eval]
  let v := Fin.append f g
  let z := Fin.append x y
  have hv : (∑ i, v i * ⟪z i, P (z 0)⟫) =
      (∑ i, f i * ⟪x i, P (x 0)⟫) + ∑ j, g j * ⟪y j, P (x 0)⟫ := by
    rw [split_sum]
    rw [show z 0 = x 0 from rfl]
    simp only [v, z, Fin.append_left, Fin.append_right]
  have hh (j : Fin 12) : ⟪z 0, P (z j)⟫ = ⟪z j, P (z 0)⟫ := hs _ _
  change (∑ i, ∑ j, (blocks C M i j + (if i = 0 then v j else 0) +
    (if j = 0 then v i else 0)) * ⟪z i, P (z j)⟫) =
      (∑ i, ∑ j, blocks C M i j * ⟪z i, P (z j)⟫) + 2 * _
  rw [← hv]
  simp only [add_mul, ite_mul, zero_mul, sum_add_distrib, sum_ite_eq', mem_univ,
    ↓reduceIte, two_mul, add_assoc]
  congr 2
  rw [sum_comm]
  simp only [sum_ite_eq', mem_univ, ↓reduceIte, hh]

variable (ho)

def weighted (m : ℕ) (a : Axis) (C : ℕ → Square 4) (L : Op ho) (x : Vec ho 4) :=
  ∑ k : Fin m, evalForm ho (C k) (L * mode ho a k) x

theorem weighted_pad (m : ℕ) (a : Axis) (C : ℕ → Square 4) (L : Op ho) (x : Vec ho 4) :
    ∑ k : Fin (m + 2), evalForm ho (if k.val < m then C k else 0) (L * mode ho a k) x =
      weighted ho m a C L x := by
  let v := fun k => evalForm ho (C k) (L * mode ho a k) x
  change _ = ∑ k : Fin m, v k
  rw [Fin.sum_univ_eq_sum_range
      (f := fun k => evalForm ho (if k < m then C k else 0) (L * mode ho a k) x),
    Fin.sum_univ_eq_sum_range (f := v), sum_range_succ, sum_range_succ]
  have he (P : Op ho) : evalForm ho 0 P x = 0 := by simp [evalForm]
  simp only [Nat.lt_irrefl, Nat.not_succ_lt_self, ↓reduceIte, he, add_zero]
  exact sum_congr rfl fun k hk => by rw [ite_eq_left (mem_range.mp hk)]

theorem metric_sum (m : ℕ) (a : Axis) (M : Square 8) (L : Op ho) (y : Vec ho 8) :
    ∑ k : Fin (m + 2), evalForm ho (if k.val = 0 then M else 0) (L * mode ho a k) y =
      evalForm ho M L y := by
  rw [sum_eq_single_of_mem 0 (mem_univ _)]
  · simp only [Fin.val_zero, ↓reduceIte, mode_zero, mul_one]
  · intro k _ hk
    rw [ite_eq_right (show k.val ≠ 0 from fun e => hk (Fin.ext e))]
    simp [evalForm]

theorem weighted_split (m : ℕ) (a : Axis) (D T : ℕ → Square 4) (x : Vec ho 4) :
    weighted ho m a (fun k => D k + T k) 1 x - weighted ho m a T (offLine ho a) x =
      weighted ho m a D 1 x + weighted ho m a T (axisQ ho a) x := by
  simp only [weighted, evalForm, offLine, sub_mul, _root_.sub_apply, inner_sub_right,
    Matrix.add_apply, add_mul, mul_sub, sum_add_distrib, sum_sub_distrib]
  ring

theorem weighted_one {m : ℕ} (hm : 0 < m) (a : Axis) (U : Square 4) (x : Vec ho 4) :
    weighted ho m a (constant U) (lineMean ho a) x =
      -evalForm ho U (lineMean ho a) x := by
  rw [weighted, sum_eq_single_of_mem (⟨0,hm⟩ : Fin m) (mem_univ _)]
  · simp [constant, mode_zero, evalForm, neg_mul, sum_neg_distrib]
  · intro k _ hk
    rw [constant, ite_eq_right (show k.val ≠ 0 from fun e => hk (Fin.ext e))]
    simp [evalForm]

theorem neg_series {d : ℕ} (a : Axis) (A : ℕ → Square 12) (L : Op ho) (x : Vec ho 12) :
    lineSeries (d := d) ho a (fun k => -A k) L x =
      -lineSeries (d := d) ho a (fun k => A k) L x := by
  simp only [lineSeries, series, evalForm, Matrix.neg_apply, neg_mul, sum_neg_distrib]

end

end Paley.Higher.FourAxis
