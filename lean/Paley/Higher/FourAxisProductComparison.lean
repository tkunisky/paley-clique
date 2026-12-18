/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.FourAxisProductFour
public import Paley.Higher.FourAxisLineOperators
import all Paley.FreeProb.Rows7To12FromOpenWordCascade
import all Paley.Arithmetic.Toolkit.AdmissiblePaths
import all Paley.Tree.FreeProductRealization
import all Paley.Tree.FreeProductProjection
import all Paley.Tree.CliqueStateFaces
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric

import Mathlib.Tactic

/-!
The four-node test. Symmetry permits moving the two inner nodes outwards.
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

open Rule

open SignedLines (Axis frame Along Color)

/-- A four-node rule paired with enclosing test nodes. Swapping the inner nodes
and averaging the two tests recovers the exact nodes. -/
structure Grid where
  rule : Rule 4
  node : Fin 4 → ℝ
  frac : ℝ
  fractions : 0 ≤ frac ∧ 0 ≤ 1 - frac
  combination : ∀ i, rule.z i = frac * node i + (1 - frac) * node (perm i)
  swapped : ∀ i, rule.w (perm i) = rule.w i
  mass_rev : ∀ i, rule.w i.rev = rule.w i
  loc_rev : ∀ i, node i.rev = -node i
  lo : node 0 = -rule.radius
  hi : node 3 = rule.radius
  along : ∀ (ho : Rate) {a : Axis} {i : Color}, Along a i →
    Commute (FourAxis.reindex ho (frame a) (rule.operator ho)) (FourAxis.step ho i)

def cubicGrid : Grid where
  rule := four
  node := loc ℝ
  frac := fraction
  fractions := fractions
  combination := combination
  swapped := swapped
  mass_rev := by intro i; fin_cases i <;> rfl
  loc_rev := by intro i; fin_cases i <;> norm_num [loc, Fin.rev]
  lo := rfl
  hi := rfl
  along := fun ho _ _ => cubeLine_commutes ho

variable (ho : Rate) (R : Grid)
local notation "L" => diagAct (k := 12) (lineAway ho)
local notation "W" => Column 12 (Space ho)
local notation "sampled" => (fun i : Fin 4 => diagAct (k := 12) (R.rule.sample ho i))

abbrev Checks (A B C T : Square 12) (M : Fin 4 → Square 12) :=
  Test R.rule.w R.node (scale ℝ) A B C T M

variable {A B C T : Square 12} {M : Fin 4 → Square 12}

theorem weighted {b : ℝ} (e : b = -R.rule.radius ∨ b = R.rule.radius)
    (h : Checks R A B C T M) :
    (A + b • C - (2 : ℝ) • B).PosDef ∧
      (A + b • C + (2 : ℝ) • B).PosDef := by
  rcases e with rfl | rfl
  · simpa only [R.lo] using h.endpoint 0
  simpa only [R.hi] using h.endpoint 3

theorem swap_sum (x : W) :
    blend R.rule.w (fun i => L (sampled (perm i) x)) = L x := by
  refine Eq.trans ?_ (R.rule.nodal_sum ho x)
  ext j
  simp only [blend, WithLp.ofLp_toLp]
  conv_rhs => rw [← Equiv.sum_comp perm]
  simp_rw [R.swapped]

theorem swapped_bound (h : Checks R A B C T M) (x : W) :
    ⟪x,matrixLift T (L x)⟫ ≤
      ∑ i, R.rule.w i * score ho (A + R.node (perm i) • C) B (sampled i x) := by
  have he := amplify R.rule.w (scale ℝ) (fun i => (R.rule.weight i).ne') h.nonzero h.common
    (fun i => L (sampled (perm i) x))
  rw [swap_sum ho R, nodal] at he
  apply he.trans
  conv_lhs => rw [← Equiv.sum_comp perm]
  refine sum_le_sum fun i _ => ?_
  have hp : perm (perm i) = i := Equiv.swap_apply_self _ _ _
  rw [R.swapped, hp, nodal]
  exact mul_le_mul_of_nonneg_left (chain_bound ho (h.toll _) (h.chain _) _) (R.rule.weight i).le

theorem joint_bound (h : Checks R A B C T M) (x : W) :
    ⟪x,matrixLift T (L x)⟫ ≤ Rule.cubicScore R.rule ho A B C x := by
  have he : ∀ b ∈ ({-R.rule.radius, R.rule.radius} : Set ℝ), (A + b • C - (2 : ℝ) • B).PosDef ∧
      (A + b • C + (2 : ℝ) • B).PosDef :=
    fun _ e => weighted R e h
  apply le_trans _ (R.rule.pencil ho (fun _ e => (he _ e).1) (fun _ e => (he _ e).2) x)
  have hp := add_le_add
    (mul_le_mul_of_nonneg_left (R.rule.test_bound ho h x) R.fractions.1)
    (mul_le_mul_of_nonneg_left (swapped_bound ho R h x) R.fractions.2)
  rw [← add_mul, add_sub_cancel, one_mul, mul_sum, mul_sum, ← sum_add_distrib] at hp
  refine hp.trans (le_of_eq (sum_congr rfl fun i _ => ?_))
  rw [R.combination]
  simp only [add_at]
  ring

end

end Paley.Higher.FourAxis.ProductRule
