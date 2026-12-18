/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.FourAxisProductFour
public import Paley.Higher.SixAxisBlend
import all Paley.FreeProb.Rows7To12FromOpenWordCascade
import all Paley.Arithmetic.Toolkit.AdmissiblePaths
import all Paley.Tree.FreeProductRealization
import all Paley.Tree.FreeProductProjection
import all Paley.Tree.CliqueStateFaces
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric

import Mathlib.Tactic

/-!
Four nodes for the cubic path plus one quarter of the centered square.
The two inner nodes have squared radius 5323/11712.
The matrix tests use a slightly larger rational radius.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Higher.FourAxis.BlendRule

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

open SignedLines (visits)
open ProductRule (Rule perm)

def mass (𝕜 : Type) [Field 𝕜] : Fin 4 → 𝕜 :=
  ![899 / 135754, 33489 / 67877, 33489 / 67877, 899 / 135754]

def loc (𝕜 : Type) [Field 𝕜] : Fin 4 → 𝕜 :=
  ![-(5/2), -(8427 / 12500), 8427 / 12500, 5/2]

def r₀ : ℝ := Real.sqrt (5323 / 11712)

def exactNode : Fin 4 → ℝ := ![-(5/2), -r₀, r₀, 5/2]

theorem radius_pos : 0 < r₀ := by unfold r₀; positivity

theorem radius_sq : r₀ ^ 2 = 5323 / 11712 := Real.sq_sqrt (by norm_num)

theorem radius_upper : r₀ < 8427 / 12500 := by
  nlinarith only [radius_sq, radius_pos]

theorem four_moments (k : ℕ) (hk : k ≤ 5) :
    weightedMoment (1/4) k = ∑ i, mass ℝ i * (exactNode i)^k := by
  rw [Fin.sum_univ_four]
  interval_cases k <;>
    norm_num [weightedMoment, pairMoment, sum_range_succ, Nat.choose, visits, mass, exactNode,
      show r₀ ^ 4 = (5323 / 11712 : ℝ)^2 by
      rw [← radius_sq]; ring, radius_sq] <;> ring

def four : Rule 4 where
  radius := 5/2
  rad_pos := by norm_num
  operator := fun ho => weightedMean ho (1/4)
  symmetric := fun ho => weightedMean_symm ho _
  bound := by
    intro ho
    apply (weightedMean_bound ho (1/4)).trans
    norm_num
  commutes := fun ho => (ProductRule.Rule.commute_means ho).add_left
    ((squareMean_signed ho).smul_left _)
  z := exactNode
  w := mass ℝ
  different := by
    suffices StrictMono exactNode from this.injective
    apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    fin_cases i <;> norm_num [exactNode] <;> linarith [radius_pos, radius_upper]
  weight := by intro i; fin_cases i <;> norm_num [mass]
  support := by
    intro i
    fin_cases i <;> norm_num [exactNode, Set.mem_Icc] <;>
      constructor <;> linarith [radius_pos, radius_upper]
  left := ⟨0, rfl⟩
  right := ⟨3, rfl⟩
  moment := by
    intro ho x y k hk
    rw [weighted_moments, four_moments k hk]

def fraction : ℝ := (1 + r₀ * (12500 / 8427)) / 2

theorem fractions : 0 ≤ fraction ∧ 0 ≤ 1 - fraction := by
  unfold fraction
  constructor <;> linarith [radius_pos, radius_upper]

theorem combination (i : Fin 4) :
    four.z i = fraction * loc ℝ i + (1 - fraction) * loc ℝ (perm i) := by
  fin_cases i <;> norm_num [four, exactNode, loc, perm, Equiv.swap_apply_def, fraction] <;> ring

theorem swapped (i : Fin 4) : four.w (perm i) = four.w i := by
  fin_cases i <;> rfl

end

end Paley.Higher.FourAxis.BlendRule
