/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.FourAxisProductCharge
import all Paley.FreeProb.Rows7To12FromOpenWordCascade
import all Paley.Arithmetic.Toolkit.AdmissiblePaths
import all Paley.Tree.FreeProductRealization
import all Paley.Tree.FreeProductProjection
import all Paley.Tree.CliqueStateFaces
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric

import Mathlib.Tactic

/-!
Four cubic nodes. The exact interior pair has squared radius 11/28.
The matrix tests use a slightly larger rational radius.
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

open SignedLines (visits)

def mass (𝕜 : Type) [Field 𝕜] : Fin 4 → 𝕜 :=
  ![3 / 202, 98 / 202, 98 / 202, 3 / 202]

def scale (𝕜 : Type) [Field 𝕜] : Fin 4 → 𝕜 := ![1 / 8, 1, 1, 1 / 8]

def loc (𝕜 : Type) [Field 𝕜] : Fin 4 → 𝕜 :=
  ![-2, -(1567 / 2500), 1567 / 2500, 2]

def r₀ : ℝ := Real.sqrt (11 / 28)

def exactNode : Fin 4 → ℝ := ![-2, -r₀, r₀, 2]

theorem radius_pos : 0 < r₀ := by unfold r₀; positivity

theorem radius_sq : r₀ ^ 2 = 11 / 28 := Real.sq_sqrt (by norm_num)

theorem radius_upper : r₀ < 1567 / 2500 := by
  nlinarith only [radius_sq, radius_pos]

theorem four_moments (k : ℕ) (hk : k ≤ 5) :
    (visits k 0 0 : ℝ) / 2 ^ k = ∑ i, mass ℝ i * (exactNode i)^k := by
  rw [Fin.sum_univ_four]
  interval_cases k <;>
    norm_num [visits, mass, exactNode, show r₀ ^ 4 = (11 / 28 : ℝ)^2 by
      rw [← radius_sq]; ring, radius_sq] <;> ring

def four : Rule 4 where
  radius := 2
  rad_pos := by norm_num
  operator := cubicMean
  symmetric := cubicMean_symm
  bound := cubicMean_bound
  commutes := Rule.commute_means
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
    rw [cubic_moments, four_moments k hk]

def perm : Equiv.Perm (Fin 4) := Equiv.swap 1 2

def fraction : ℝ := (1 + r₀ * (2500 / 1567)) / 2

theorem fractions : 0 ≤ fraction ∧ 0 ≤ 1 - fraction := by
  unfold fraction
  constructor <;> linarith [radius_pos, radius_upper]

theorem combination (i : Fin 4) :
    four.z i = fraction * loc ℝ i + (1 - fraction) * loc ℝ (perm i) := by
  fin_cases i <;> norm_num [four, exactNode, loc, perm, Equiv.swap_apply_def, fraction] <;> ring

theorem swapped (i : Fin 4) : four.w (perm i) = four.w i := by
  fin_cases i <;> rfl

end

end Paley.Higher.FourAxis.ProductRule
