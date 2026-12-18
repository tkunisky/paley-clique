/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.FourAxisWaves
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
Add the cubic action to the constant term of the line test.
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

theorem pencil_eval {A B T : Square 12} {p s l : ℝ}
    (h : JointTest A B T p s l)
    (a : Axis) (x : Vec ho 12) :
    0 ≤ evalForm ho A 1 x - evalForm ho B (lineMean ho a) x -
      evalForm ho T (offLine ho a) x + l * ⟪x 0, cubeLine ho a (x 0)⟫ := by
  let y : Column 12 (Space ho) := WithLp.toLp 2 (fun i => shiftBy ho (detPathAdj (frame a)) (x i))
  have he : diagAct 1 y = y := by ext i; rfl
  have eq (M : Square 12) (L : Op ho) :
      evalForm ho M (reindex ho (frame a) L) x =
        ⟪y, matrixLift M (diagAct L y)⟫ := by
    rw [← evalForm_inner]
    simp only [evalForm, reindex_inner, y]
  have hu : reindex ho (frame a) 1 = 1 := by rw [reindex, mul_one, act_cancel]
  rw [lineMean, offLine_eq, eq, eq, ← hu, eq, he]
  rw [cubeLine, reindex_inner]
  have e := joint_bound_of_test ho h y
  change 0 ≤ _ - _ - _ + l * ⟪y 0, cubicMean ho (y 0)⟫
  linarith only [e]

variable {ho}

def chord (a : Axis) (A B T : Square 12) : LinearMap.BilinForm ℝ (Vec ho 12) :=
  pairing A 1 - pairing B (lineMean ho a) - pairing T (offLine ho a)

theorem chord_apply (a : Axis) (A B T : Square 12) (x y : Vec ho 12) :
    chord a A B T x y = pairing A 1 x y - pairing B (lineMean ho a) x y -
      pairing T (offLine ho a) x y := rfl

theorem chord_symm (a : Axis) {A B T : Square 12}
    (h : A.IsSymm ∧ B.IsSymm ∧ T.IsSymm) (x y : Vec ho 12) :
    chord a A B T x y = chord a A B T y x := by
  have h1 : SymOp (1 : Op ho) := fun _ _ => rfl
  rw [chord_apply, chord_apply a A B T y, pairing_symm h.1 h1 x y,
    pairing_symm h.2.1 (lineMean_symm ho a) x y, pairing_symm h.2.2 (offLine_symm ho a) x y]

theorem chord_step {a : Axis} {i : Color} (h : Along a i) (A B T : Square 12) (x y : Vec ho 12) :
    chord a A B T (stepVec i x) (stepVec i y) = chord a A B T x y := by
  rw [chord_apply, chord_apply a A B T x, pairing_stepVec _ (Commute.one_left _),
    pairing_stepVec _ (lineMean_commutes ho h), pairing_stepVec _ (offLine_commutes ho h)]

variable (ho)

theorem fee_pair (l : ℝ) (L : Op ho) (x y : Vec ho 12) :
    pairing (fee l) L x y = l * ⟪x 0,L (y 0)⟫ := by
  rw [pairing_apply, sum_eq_single (0 : Fin 12)]
  · simp [fee, ite_mul]
  · intro i _ hi; simp [fee, hi]
  · simp

variable {ho} {d : ℕ}

def note (a : Axis) (A B T : Square 12) (l : ℝ) (k : Fin (d + 1)) :
    LinearMap.BilinForm ℝ (Vec ho 12) :=
  chord a A B T + if k = 0 then pairing (fee l) (cubeLine ho a) else 0

theorem note_apply (a : Axis) (A B T : Square 12) (l : ℝ) (k : Fin (d + 1)) (x y : Vec ho 12) :
    note a A B T l k x y = chord a A B T x y +
      if k = 0 then l * ⟪x 0,cubeLine ho a (y 0)⟫ else 0 := by
  by_cases h : k = 0 <;> simp [note, h, fee_pair]

theorem note_symm (a : Axis) {A B T : Square 12} (l : ℝ) (k : Fin (d + 1))
    (h : A.IsSymm ∧ B.IsSymm ∧ T.IsSymm) (x y : Vec ho 12) :
    note a A B T l k x y = note a A B T l k y x := by
  rw [note_apply, note_apply, chord_symm a h, real_inner_comm, cubeLine_symm]

theorem note_step {a : Axis} {i : Color} (h : Along a i)
    (A B T : Square 12) (l : ℝ) (k : Fin (d + 1)) (x y : Vec ho 12) :
    note a A B T l k (stepVec i x) (stepVec i y) = note a A B T l k x y := by
  rw [note_apply, note_apply, chord_step h, stepVec, stepVec,
    ← mul_apply_eq_comp (cubeLine ho a) _, (cubeLine_commutes ho h).eq, mul_apply_eq_comp,
    step_inner]

end

end Paley.Higher.FourAxis
