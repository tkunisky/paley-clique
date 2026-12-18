/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.FourAxisSymmetry
import all Paley.Arithmetic.Row5MellinCommutationCollapse
import all Paley.Arithmetic.Toolkit.AdmissiblePaths
import all Paley.FreeProb.Rows7To12FromOpenWordCascade
import Mathlib.Tactic

/-!
Clebsch–Gordan decomposition for all four axes, with exact conservation of the sum of dimensions.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Higher.FourAxis

open Paley.Arithmetic AppendixAAdmissible AppendixAL2 AppendixAMellinStep
open MellinByConference.Curve.Convolution MellinBlocks
open MellinByConference.Curve.Convolution.Vertex
open Radial (Token Script project extent)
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

def dimPair (p : Pair) : ℝ := (p.1 + 1 : ℝ) * (p.2 + 1 : ℝ)

theorem sum_dim (a b : ℕ) :
    ∑ i ∈ range (min a b + 1), (((a + b - 2 * i : ℕ) : ℝ) + 1) =
      (a + 1 : ℝ) * (b + 1 : ℝ) := by
  have h := congrArg (Polynomial.eval (1 : ℝ)) (chebyshevU_mul_eq_sum a b)
  simpa [Polynomial.eval_finsetSum] using h.symm

theorem sum_pair (p r : Pair) {A : Type} [AddCommMonoid A] (f : Pair → A) :
    ∑ s ∈ degrees p r, f s =
      ∑ i ∈ range (min p.1 r.1 + 1), ∑ j ∈ range (min p.2 r.2 + 1),
        f (p.1 + r.1 - 2 * i, p.2 + r.2 - 2 * j) := by
  classical
  rw [degrees, List.sum_toFinset f (couple_nodup p r)]
  have flat {α : Type} (l : List α) (g : α → List Pair) :
      ((l.flatMap g).map f).sum = (l.map fun a => ((g a).map f).sum).sum := by
    induction l <;> simp_all
  have ran (n : ℕ) (h : ℕ → A) : ((List.range n).map h).sum = ∑ i ∈ range n, h i := by
    induction n <;> simp_all [List.range_succ, sum_range_succ]
  simp only [couple, flat, ran, List.map_map, Function.comp_def]

theorem conserve_pair (p r : Pair) : ∑ s ∈ degrees p r, dimPair s = dimPair p * dimPair r := by
  rw [sum_pair]
  simp only [dimPair, ← mul_sum, sum_dim, ← sum_mul]
  ring

theorem pair_le {p r s : Pair} (h : s ∈ degrees p r) :
    s.1 ≤ p.1 + r.1 ∧ s.2 ≤ p.2 + r.2 := by
  simp only [degrees, List.mem_toFinset, couple, List.mem_flatMap, List.mem_map] at h
  obtain ⟨i, _, j, _, rfl⟩ := h
  exact ⟨Nat.sub_le .., Nat.sub_le ..⟩
theorem level_product (p r : Pair) (η : MulChar K ℂ) :
    level p η * level r η = ∑ s ∈ degrees p r, level s η := by
  rw [sum_pair, level, level, mul_mul_mul_comm, chebUHalf_mul_eq_sum, chebUHalf_mul_eq_sum,
    Finset.sum_mul]
  simp only [level, Finset.mul_sum]

include hq in
theorem both_product (p r : Pair) :
    Third.both K p.1 p.2 * Third.both K r.1 r.2 =
      ∑ s ∈ degrees p r, Third.both K s.1 s.2 := by
  apply Action.ext
  intro η
  refine ⟨_, _, (both_action hq p η).mul (both_action hq r η), ?_⟩
  intro x
  simp only [← Complex.ofReal_mul, level_product, Matrix.sum_apply, Complex.ofReal_sum,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  exact sum_congr rfl fun s _ => both_action hq s η x

abbrev Quad := Pair × Pair

def mel (p : Quad) := Third.four hq p.1.1 p.1.2 p.2.1 p.2.2

def dim (p : Quad) := dimPair p.1 * dimPair p.2
def degree (p : Quad) := p.1.1 + p.1.2 + (p.2.1 + p.2.2)

def fuseSet (p r : Quad) := degrees p.1 r.1 ×ˢ degrees p.2 r.2

theorem conserve (p r : Quad) : ∑ s ∈ fuseSet p r, dim s = dim p * dim r := by
  simp only [fuseSet, sum_product, dim, ← Finset.mul_sum, ← Finset.sum_mul, conserve_pair]
  ring

theorem degree_le {p r s : Quad} (h : s ∈ fuseSet p r) :
    degree s ≤ degree p + degree r ∧
      s.1.2 + (s.2.1 + s.2.2) ≤ p.1.2 + (p.2.1 + p.2.2) + (r.1.2 + (r.2.1 + r.2.2)) := by
  obtain ⟨h₁,h₂⟩ := mem_product.mp h
  have := pair_le h₁
  have := pair_le h₂
  unfold degree
  omega

theorem mel_product (p r : Quad) : mel hq p * mel hq r = ∑ s ∈ fuseSet p r, mel hq s := by
  simp only [mel, Third.four]
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc (mellinOp _ _ _ _),
    ← both_mellin hq r.2 p.1, Matrix.mul_assoc _ (mellinOp _ _ _ _), ← Matrix.mul_assoc,
    product_sum hq p.1 r.1, both_product hq p.2 r.2, fuseSet, sum_product, Finset.mul_sum]
  simp only [Finset.sum_mul]

end

end Paley.Higher.FourAxis
