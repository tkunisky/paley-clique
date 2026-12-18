/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.JacobiCubeComparison
public import Paley.Arithmetic.MellinConferenceAveraging
import all Paley.Arithmetic.MellinPhaseAndMixed
import all Paley.Arithmetic.NecklaceLocalFourier
import all Paley.Arithmetic.NecklaceTwistedOrigin
import all Paley.Arithmetic.NecklaceKatzSealing
import all Paley.Arithmetic.MellinModTwoEuler
import all Paley.Arithmetic.FourierGeometricIrred
import WeilConjectures.WeilSheaf.ExtensionByZeroAdjunction
import WeilConjectures.WeilSheaf.StalkExtensionByZero
import all Paley.Arithmetic.MellinConferenceFourier
import all Paley.Arithmetic.MellinParityAndKatzMonodromy
import WeilConjectures.EtaleCohomology.Purity.RealSheaves.BoundaryStalkInvariantsUnconditional
import WeilConjectures.RepresentationTheory.WeilGroupBoundedExtension
import WeilConjectures.WeilSheaf.RealPurity
import WeilConjectures.WeilSheaf.BaseChangeField.Stalk
import WeilConjectures.WeilSheaf.BaseChangeField.Comparison
import WeilConjectures.WeilSheaf.FrobeniusTwistSubobject
import WeilConjectures.WeilSheaf.GeometricConstituentMono
import WeilConjectures.WeilSheaf.LisseFiltration
import WeilConjectures.WeilSheaf.CondensedModelWeil
import all Paley.Arithmetic.MellinConferenceGerms
import all Paley.Arithmetic.MellinConferenceSplitting
import all Paley.Arithmetic.MellinMixedMiddle
import all Paley.Arithmetic.MellinUniformRankBounds
import all Paley.Arithmetic.MellinRawCurvePerversity
import all Paley.Arithmetic.MellinMultConv
import all Paley.Arithmetic.LegendreIrreducibility
import WeilConjectures.DeligneLaumon.Reduction.QuasiFiniteMixed
import WeilConjectures.DeligneLaumon.AffineLine.CurvePunctualPart
import WeilConjectures.DeligneLaumon.Reduction.MixedLisseOpen
import Mathlib.Tactic
import all Paley.Arithmetic.LegendreSymPower
import all Paley.Arithmetic.MellinConferenceSpectrum

/-!
Real torus operators for the enlarged words, with the chronological convention for the walk.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Arithmetic.MellinByConference.Curve.Convolution

open AlgebraicGeometry CategoryTheory WeilSheaf FiniteField
open QuadraticKummer NecklaceMC NecklaceSealing FourierGeom MellinMultConv
open NecklaceTwistedOrigin MellinModTwoEuler

noncomputable section

variable {K : Type} [Field K] [Fintype K] [Fact (ringChar K ≠ 2)]
attribute [local instance] extensionFintype extensionDecidableEq

local notation "E" => PadicAlgCl 2
local notation "L" n:max => galoisExtension K n
local notation "W" => LisseOnDenseOpen K 2
local notation "pt" => Spec (CommRingCat.of K)
local notation "Y" => affineLine K
local notation "i∞" => ProjectiveLine.infinityChart pt

open Limits LegendreSymPower MellinSheaf
local notation "T" => gmScheme K
local notation "π₀" => T ↘ pt
attribute [local instance 1100] CategoryTheory.instOverClass

variable {ι : E →+* ℂ}

open Splitting

local notation "q" => Fintype.card K
variable {D : LisseOnDenseOpen K 2}

open Recurrence Filter Topology Scheme.Hom Extension TameCurveBound

variable {u : Eˣ}

local notation "Q" => (Nat.card K : ℝ)
local notation "ρ" => (Q ^ ((1 : ℝ) / 2))
open scoped ComplexConjugate

variable {G : LisseOnDenseOpen K 2}

namespace Vertex

local notation "V" => Vertex K ι
variable (hq : Fintype.card K % 4 = 1)

open MellinConstituents

namespace Third

open MellinBlocks AppendixAAdmissible AppendixAMellinStep AppendixAL2 AppendixAColumnL2
open Radial (Token Script project mark amplification extent)
open Paley.FreeProb.Row5PunctureAndRuleCombinatorics
  (vecNorm vecNorm_nonneg vecNorm_neg vecNorm_mulVec_le)
open scoped Matrix

variable [DecidableEq K]
local notation "δ" => Real.sqrt (q : ℝ)
local notation "M" => Matrix Kˣ Kˣ ℝ
local notation "nK" => (Fintype.card Kˣ : ℝ)
variable {x y z : Vertex K ι} {w : Script}

def both (K : Type) [Field K] [Fintype K] [DecidableEq K] (c d : ℕ) :=
  maskMat K true false * op K d * maskMat K true false * op K c

def four (a b c d : ℕ) := both K c d * mellinOp K hq a b

def matrix : Token → M
  | .det l => evalDetLetter K l
  | .ordinary d => ordinaryOp K d
  | .mellin a b c d => four hq a b c d

def eval : Script → M
  | [] => 1
  | l :: w => matrix hq l * eval w

def signed : Token → M
  | .det l => detMatrix K l
  | .ordinary d => ordMatrix K d
  | .mellin a b c d => four hq a b c d

def product : Script → M
  | [] => 1
  | l :: w => product w * signed hq l

section
omit [Fact (ringChar K ≠ 2)]

theorem eval_append (w v : Script) : eval hq (w ++ v) = eval hq w * eval hq v := by
  induction w with
  | nil => simp [eval]
  | cons l w ih => rw [List.cons_append, eval, ih, eval, Matrix.mul_assoc]

theorem matrix_sign (l : Token) : signed hq l = matrix hq l ∨ signed hq l = -matrix hq l := by
  cases l with
  | det l => exact letter_sign hq (.det l)
  | ordinary d => exact letter_sign hq (.ordinary d)
  | mellin => exact .inl rfl

theorem product_sign (w : Script) : product hq w = eval hq w.reverse ∨
    product hq w = -eval hq w.reverse := by
  induction w with
  | nil => exact .inl rfl
  | cons l w ih =>
    rw [product, List.reverse_cons, eval_append, eval, eval, mul_one]
    rcases ih with ih | ih <;> rcases matrix_sign hq l with hs | hs <;>
      simp only [ih, hs, neg_mul, mul_neg, neg_neg] <;> tauto

theorem product_trace (w : Script) :
    |(product hq w).trace / nK| = |(eval hq w.reverse).trace / nK| := by
  rcases product_sign hq w with e | e
  · rw [e]
  rw [e, Matrix.trace_neg, neg_div, abs_neg]

theorem enlarge {A : M} {a b : ℝ} (ha : Quartet.matOpNormLe A a) (h : a ≤ b) :
    Quartet.matOpNormLe A b :=
  ⟨ha.1.trans h, fun v ↦ (ha.2 v).trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ ha.1 h _) (Quartet.dotProduct_self_nonneg v))⟩

end

include hq in
theorem many_bound (n : ℕ) : Quartet.matOpNormLe (op K n) (100 ^ n) := by
  induction n using Nat.twoStepInduction with
  | zero => rw [op_zero, pow_zero]; exact Quartet.matOpNormLe_one
  | one => exact enlarge (op_bound hq) (by norm_num)
  | more n h₀ h₁ =>
    rw [op_rec]
    refine enlarge (Quartet.matOpNormLe_sub (Quartet.matOpNormLe_mul (op_bound hq) h₁) h₀) ?_
    rw [pow_succ, pow_succ, pow_succ]
    linarith [show 0 ≤ (100 : ℝ) ^ n by positivity]

include hq in
theorem both_bound (c d : ℕ) : Quartet.matOpNormLe (both K c d) (100 ^ (c + d)) := by
  have h := matOpNormLe_maskMat K true false
  simpa only [both, one_mul, mul_one, ← pow_add, add_comm d c] using
    Quartet.matOpNormLe_mul (Quartet.matOpNormLe_mul
      (Quartet.matOpNormLe_mul h (many_bound hq d)) h) (many_bound hq c)

theorem four_bound (a b c d : ℕ) :
    Quartet.matOpNormLe (four hq a b c d) (100 ^ (a + b + (c + d))) := by
  have h (m : ℕ) : (m : ℝ) + 1 ≤ 100 ^ m := by
    exact_mod_cast (Nat.lt_two_pow_self (n := m)).trans_le
      (Nat.pow_le_pow_left (by decide : 2 ≤ 100) m)
  rw [four, add_comm (a + b), pow_add]
  refine Quartet.matOpNormLe_mul (both_bound hq c d)
    (enlarge (matOpNormLe_mellinOp_uncond hq a b) ?_)
  rw [pow_add]
  exact mul_le_mul (h a) (h b) (by positivity) (by positivity)

theorem signed_norm (l : Token) :
    Quartet.matOpNormLe (signed hq l) (100 ^ Radial.length l) := by
  have he (s : OpenLetter) : Quartet.matOpNormLe (letter hq s) (100 ^ s.complexity) := by
    have h := word_norm hq [s]
    rw [word, word, one_mul, wordComplexity_cons, wordComplexity_nil, add_zero] at h
    exact enlarge h (pow_le_pow_left₀ (by norm_num) (by norm_num) _)
  cases l with
  | det d => exact he (.det d)
  | ordinary d => exact he (.ordinary d)
  | mellin a b c d => exact four_bound hq a b c d

theorem product_norm (w : Script) :
    Quartet.matOpNormLe (product hq w) (100 ^ extent w) := by
  induction w with
  | nil => change Quartet.matOpNormLe (1 : M) (100 ^ (0 : ℕ))
           rw [pow_zero]; exact Quartet.matOpNormLe_one
  | cons l w ih =>
    rw [product, Radial.extent_cons, add_comm, pow_add]
    exact Quartet.matOpNormLe_mul ih (signed_norm hq l)

end Third

end Vertex

end

end Paley.Arithmetic.MellinByConference.Curve.Convolution
