/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.FourAxisConstantMode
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
The signed estimate for matrix Chebyshev series, with the new action at degree zero.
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

variable {d : ℕ}

def lineSeries (a : Axis) (A : Fin (d + 1) → Square 12) (L : Op ho) (x : Vec ho 12) :=
  series ho (first a) (second a) A L x

theorem pencil_series {p r l : ℝ} (A B T : Fin (d + 1) → Square 12)
    (hsym : ∀ k, (A k).IsSymm ∧ (B k).IsSymm ∧ (T k).IsSymm)
    (hp : ∀ s ∈ Set.Icc (-1 : ℝ) 1, JointTest
      (chebEval d A s) (chebEval d B s) (chebEval d T s) p r l)
    (a : Axis) (x : Vec ho 12) :
    0 ≤ lineSeries ho a A 1 x - lineSeries ho a B (lineMean ho a) x -
      lineSeries ho a T (offLine ho a) x + l * ⟪x 0,cubeLine ho a (x 0)⟫ := by
  let F := fun k => note (ho := ho) a (A k) (B k) (T k) l k
  have h (θ : ℝ) (y : Vec ho 12) :
      0 ≤ ∑ k : Fin (d + 1), SignedLines.phase k θ * F k y y := by
    simp only [F, note_apply, chord_apply, mul_add, mul_sub, sum_add_distrib,
      sum_sub_distrib, mul_ite, mul_zero, sum_ite_eq', mem_univ, ite_true]
    rw [eval_cheb, eval_cheb, eval_cheb,
      show SignedLines.phase (↑(0 : Fin (d + 1))) θ = 1 by simp [SignedLines.phase], one_mul]
    have ht := hp (Real.cos θ) ⟨Real.neg_one_le_cos θ, Real.cos_le_one θ⟩
    exact pencil_eval ho ht a y
  have hi := (along_iff a (first a)).mpr (.inl rfl)
  have hj := (along_iff a (second a)).mpr (.inr rfl)
  have e := oscillate F (fun k => note_symm a _ _ (hsym k)) h _ _
    (fun _ => note_step hi _ _ _ _ _) (fun _ => note_step hj _ _ _ _ _) x
  have ez (i j : Color) : zig i j (↑(0 : Fin (d + 1))) = [] := rfl
  simp only [F, note_apply, chord_apply, sum_add_distrib, sum_sub_distrib,
    sum_ite_eq', mem_univ, ite_true, ez, shiftVec_nil] at e
  simp only [lineSeries, series_eq, sum_add_distrib]
  linarith only [e]

end

end Paley.Higher.FourAxis
