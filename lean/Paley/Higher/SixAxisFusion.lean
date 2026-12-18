/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.SixAxisSymmetry
import all Paley.Arithmetic.Row5MellinCommutationCollapse
import all Paley.Arithmetic.Toolkit.AdmissiblePaths
import all Paley.FreeProb.Rows7To12FromOpenWordCascade
import Mathlib.Tactic

/-!
Chebyshev product rule and conservation of dimension in six coordinates.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Higher.FourAxis

open Paley.Arithmetic AppendixAAdmissible AppendixAL2 AppendixAMellinStep
open MellinByConference.Curve.Convolution MellinBlocks
open MellinByConference.Curve.Convolution.Vertex
open SquareAxis (Token Script project extent)
open Paley.FreeProb Row5PureCovariantMarginalClosure
open Row5MellinCommutationCollapsePush Row5CycleWitnessAndBalancedCovClosure
open Row5PunctureAndRuleCombinatorics Row5DetRuleAndCenterComplete
open Row5RuleAndCenterClosing Row5DetAndAltOpenPaths Row5SineDiagonalization
open AmalgamatedCentering NonRetainedDetSheafPush TwistedNonRetainedClosing
open Finset Polynomial.Chebyshev
open scoped Matrix

noncomputable section

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
variable (hq : Fintype.card K % 4 = 1)
local notation "M" => Matrix Kˣ Kˣ ℝ
local notation "D" => maskMat K true false

theorem sqLevel_product (p r : Pair) (η : MulChar K ℂ) :
    sqLevel p η * sqLevel r η = ∑ s ∈ degrees p r, sqLevel s η := by
  rw [sum_pair, sqLevel, sqLevel, mul_mul_mul_comm, chebUHalf_mul_eq_sum, chebUHalf_mul_eq_sum,
    Finset.sum_mul]
  simp only [sqLevel, Finset.mul_sum]

theorem sqpair_product (p r : Pair) :
    QuartetSquare.both K p.1 p.2 * QuartetSquare.both K r.1 r.2 =
      ∑ s ∈ degrees p r, QuartetSquare.both K s.1 s.2 := by
  apply Action.ext
  intro η
  refine ⟨_, _, (sqpair_action p η).mul (sqpair_action r η), ?_⟩
  intro x
  simp only [← Complex.ofReal_mul, sqLevel_product, Matrix.sum_apply, Complex.ofReal_sum,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  exact sum_congr rfl fun s _ => sqpair_action s η x

abbrev Sextet := Quad × Pair

def sixMel (p : Sextet) :=
  QuartetSquare.six hq p.1.1.1 p.1.1.2 p.1.2.1 p.1.2.2 p.2.1 p.2.2

def dimSix (p : Sextet) := dim p.1 * dimPair p.2

def restSix (p : Sextet) := p.1.1.2 + (p.1.2.1 + p.1.2.2) + (p.2.1 + p.2.2)

def degreeSix (p : Sextet) := degree p.1 + (p.2.1 + p.2.2)

def fuseSix (p r : Sextet) := fuseSet p.1 r.1 ×ˢ degrees p.2 r.2

theorem conserve_six (p r : Sextet) :
    ∑ s ∈ fuseSix p r, dimSix s = dimSix p * dimSix r := by
  simp only [fuseSix, sum_product, dimSix, ← Finset.mul_sum, ← Finset.sum_mul,
    conserve_pair, conserve]
  ring

theorem degree_six_le {p r s : Sextet} (h : s ∈ fuseSix p r) :
    degreeSix s ≤ degreeSix p + degreeSix r ∧ restSix s ≤ restSix p + restSix r := by
  obtain ⟨h₁,h₂⟩ := mem_product.mp h
  have := degree_le h₁
  have := pair_le h₂
  unfold degreeSix restSix
  omega

theorem six_product (p r : Sextet) :
    sixMel hq p * sixMel hq r = ∑ s ∈ fuseSix p r, sixMel hq s := by
  have hi (u : Sextet) : sixMel hq u = QuartetSquare.both K u.2.1 u.2.2 * mel hq u.1 := rfl
  simp only [hi]
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc (mel _ _), ← (sqpair_four hq r.2 p.1).eq,
    Matrix.mul_assoc _ (mel _ _), ← Matrix.mul_assoc, mel_product, sqpair_product,
    fuseSix, sum_product, Finset.mul_sum]
  simp only [Finset.sum_mul]

end

end Paley.Higher.FourAxis
