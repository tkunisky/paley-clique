/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.FourAxisDiscrepancy
public import Paley.Higher.FourAxisCubeEntries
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
Compress the two cubic kernels onto the local chart.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Higher.FourAxis

open Paley.Arithmetic AppendixAAdmissible AppendixAL2
open MellinByConference.Curve.Convolution.Vertex
open MellinBlocks.SquareAxis (Token Script project extent)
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
open SignedLines (evenLine oddLine Color Axis Marks rot frame edge maskLetters zig)
open Finset
open PairCert (harmonic)
open RadialTree (discrepancy mode_three)

noncomputable section

attribute [local instance] instPrime
open UniformSpace

variable (ho : Rate)

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

theorem lift_localRestrict (hq : Fintype.card K % 4 = 1) {LX : Combo}
    {X : Matrix Kˣ Kˣ ℝ} {x : ℝ} (hX : runCombo K hq LX = X) (hx : Quartet.matOpNormLe X x) :
    Lift hq (localRestrict X) (times (times (promote dPlusCombo) LX) (promote dPlusCombo)) x x := by
  have hD := matOpNormLe_torusLocalProj hq
  have hP := matOpNormLe_localTorusExt_one (K := K)
  have hR := remBound_localTorusExt_one_sub hq
  rw [Lift, runCombo_times, runCombo_times, hX, run_promote,
    evalCombo_dPlusCombo_eq_torusLocalProj hq, localTorusExt_localRestrict]
  set P := localTorusExt (1 : ChartMat K)
  set D := torusLocalProj K
  refine ⟨?_, ?_⟩
  · have heq : P * X * P - D * X * D = (P - D) * X * P + D * X * (P - D) := by
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]; abel
    rw [heq]
    have h1 := (hR.mul_right hx).mul_right hP
    have h2 := hR.mul_left (Quartet.matOpNormLe_mul hD hx)
    refine (h1.add h2).mono (le_of_eq ?_)
    ring
  · simpa using Quartet.matOpNormLe_mul (Quartet.matOpNormLe_mul hD hx) hD

def gapCombo : Combo :=
  single [.det .confStep, .det (.mask true false), .det .confStep,
    .det (.mask true false), .det .confStep] ++ single [.mellin 0 0 1 0 0 0]

theorem run_gap (hq : Fintype.card K % 4 = 1) :
    runCombo K hq gapCombo = gapMatrix K := by
  rw [gapCombo, runCombo_append, gapMatrix, chainThree]
  simp only [single, runCombo_cons, runCombo_nil, add_zero, one_smul, QuartetSquare.eval,
    QuartetSquare.matrix, evalDetLetter, Matrix.mul_one, Matrix.mul_assoc,
    six_old, four_new hq, both_left]

theorem op_gap : op ho gapCombo = rawGap ho := by
  rw [gapCombo, op_append, rawGap, unsignedThree, ← pairMask_adj]
  change path ho _ + otherCheb ho 1 0 =
    path ho [.det .confStep] * (path ho [.det (.mask true false)] *
      path ho [.det .confStep] * path ho [.det (.mask true false)]) *
        path ho [.det .confStep] + otherCheb ho 1 0
  simp only [← path_append]
  rfl

end

end Paley.Higher.FourAxis
