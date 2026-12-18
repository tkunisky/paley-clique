/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.FourAxisProductReflection
public import Paley.Higher.FourAxisSignedCost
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
Lift the four-node rule to the pair chart and take the Fourier series on both rays.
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

variable (ho : Rate) (R : Grid)

def Grid.line (a : Axis) := reindex ho (frame a) (R.rule.operator ho)

theorem Grid.line_symm (a : Axis) : SymOp (R.line ho a) :=
  reindex_symm ho _ (R.rule.symmetric ho)

theorem Grid.line_commutes {a : Axis} {i : Color} (h : Along a i) :
    Commute (R.line ho a) (step ho i) := R.along ho h

theorem at_axis {A B C T : Square 12} {M : Fin 4 → Square 12}
    (h : Checks R A B (-C) T M)
    (a : Axis) (x : Vec ho 12) :
    0 ≤ evalForm ho A 1 x - evalForm ho B (lineMean ho a) x -
      evalForm ho T (offLine ho a) x + evalForm ho C (R.line ho a) x := by
  let y : Column 12 (Space ho) := WithLp.toLp 2 (fun i => shiftBy ho (detPathAdj (frame a)) (x i))
  have he : diagAct 1 y = y := by ext i; rfl
  have eq (M : Square 12) (L : Op ho) :
      evalForm ho M (reindex ho (frame a) L) x =
        ⟪y, matrixLift M (diagAct L y)⟫ := by
    rw [← evalForm_inner]
    simp only [evalForm, reindex_inner, y]
  have hu : reindex ho (frame a) 1 = 1 := by rw [reindex, mul_one, act_cancel]
  rw [lineMean, offLine_eq, Grid.line, eq, eq, eq, ← hu, eq, he]
  have e := joint_bound ho R (reflect R h) y
  rw [Rule.cubicScore, Rule.score] at e
  linarith only [e]

variable {ho}

def tones (a : Axis) (A B C T : Square 12) : LinearMap.BilinForm ℝ (Vec ho 12) :=
  chord a A B T + pairing C (R.line ho a)

theorem tones_apply (a : Axis) (A B C T : Square 12) (x y : Vec ho 12) :
    tones R a A B C T x y = chord a A B T x y + pairing C (R.line ho a) x y := rfl

theorem tones_symm (a : Axis) {A B C T : Square 12}
    (h : A.IsSymm ∧ B.IsSymm ∧ C.IsSymm ∧ T.IsSymm) (x y : Vec ho 12) :
    tones R a A B C T x y = tones R a A B C T y x := by
  rw [tones_apply, tones_apply R a A B C T y, chord_symm a ⟨h.1, h.2.1, h.2.2.2⟩,
    pairing_symm h.2.2.1 (R.line_symm ho a) x y]

theorem tones_step {a : Axis} {i : Color} (h : Along a i)
    (A B C T : Square 12) (x y : Vec ho 12) :
    tones R a A B C T (stepVec i x) (stepVec i y) = tones R a A B C T x y := by
  rw [tones_apply, tones_apply R a A B C T x, chord_step h,
    pairing_stepVec _ (R.line_commutes ho h)]

variable (ho) {d : ℕ}

theorem product_series (A B C T : Fin (d + 1) → Square 12)
    (hsym : ∀ k, (A k).IsSymm ∧ (B k).IsSymm ∧ (C k).IsSymm ∧ (T k).IsSymm)
    (hp : ∀ s ∈ Set.Icc (-1 : ℝ) 1, ∃ M, Checks R
      (chebEval d A s) (chebEval d B s) (-chebEval d C s) (chebEval d T s) M)
    (a : Axis) (x : Vec ho 12) :
    0 ≤ lineSeries ho a A 1 x - lineSeries ho a B (lineMean ho a) x -
      lineSeries ho a T (offLine ho a) x + lineSeries ho a C (R.line ho a) x := by
  let F := fun k => tones (ho := ho) R a (A k) (B k) (C k) (T k)
  have h (θ : ℝ) (y : Vec ho 12) :
      0 ≤ ∑ k : Fin (d + 1), SignedLines.phase k θ * F k y y := by
    simp only [F, tones_apply, chord_apply, mul_add, mul_sub, sum_add_distrib,
      sum_sub_distrib]
    rw [eval_cheb, eval_cheb, eval_cheb, eval_cheb]
    obtain ⟨M, ht⟩ := hp (Real.cos θ) ⟨Real.neg_one_le_cos θ, Real.cos_le_one θ⟩
    exact at_axis ho R ht a y
  have hi := (along_iff a (first a)).mpr (.inl rfl)
  have hj := (along_iff a (second a)).mpr (.inr rfl)
  have e := oscillate F (fun k => tones_symm R a (hsym k)) h _ _
    (fun _ => tones_step R hi _ _ _ _) (fun _ => tones_step R hj _ _ _ _) x
  simp only [F, tones_apply, chord_apply, sum_add_distrib, sum_sub_distrib] at e
  simp only [lineSeries, series_eq, sum_add_distrib]
  linarith only [e]

end

end Paley.Higher.FourAxis.ProductRule
