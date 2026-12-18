/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.MellinConferenceOrdinaryError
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

/-!
Propagate vector errors through the entire word and through either preparation.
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

open MellinBlocks
open AppendixAAdmissible AppendixACofactor AppendixAPermTransport StabilizerStripping

local notation "δ" => Real.sqrt (q : ℝ)
local notation "A₁" => algebraMap K (L 1)

open AppendixAAdmissible AppendixAMellinStep AppendixAL2 AppendixAColumnL2
open Paley.FreeProb.Row5PunctureAndRuleCombinatorics
  (vecNorm vecNorm_nonneg vecNorm_neg vecNorm_mulVec_le)
open scoped Matrix

variable [DecidableEq K]
local notation "β" => (halfTwist K 2 ι : E)
local notation "M" => Matrix Kˣ Kˣ ℝ
variable {x y : Vertex K ι}

def Op.matrix : Op K → M
  | .det d => detMatrix K d
  | .root a => rootMatrix a

def program : List (Op K) → M
  | [] => 1
  | d :: l => program l * d.matrix

def letter (hq : Fintype.card K % 4 = 1) : OpenLetter → M
  | .det d => detMatrix K d
  | .mellin a b => mellinOp K hq a b
  | .ordinary d => ordMatrix K d

def word (hq : Fintype.card K % 4 = 1) : OpenPath → M
  | [] => 1
  | s :: w => word hq w * letter hq s

section Algebra

omit [Fact (ringChar K ≠ 2)]

include hq in
theorem Op.transpose (d : Op K) : d.adjoint.matrix = d.matrixᵀ := by
  cases d with
  | root => rw [Op.adjoint, Op.matrix, rootMatrix, Matrix.diagonal_transpose]
  | det d =>
    cases d with
    | mask => simp [Op.adjoint, Op.matrix, DetLetter.adj, detMatrix, maskMat]
    | perm => simp [Op.adjoint, Op.matrix, DetLetter.adj, detMatrix, permTorusMat_transpose]
    | confStep =>
      simp [Op.adjoint, Op.matrix, DetLetter.adj, detMatrix, confTorusOp_transpose hq]

theorem program_append (l r : List (Op K)) :
    program (l ++ r) = program r * program l := by
  induction l with
  | nil => simp [program]
  | cons _ _ ih => rw [List.cons_append, program, ih, program, Matrix.mul_assoc]

include hq in
theorem program_adjoint (l : List (Op K)) : program (backwards l) = (program l)ᵀ := by
  induction l with
  | nil => simp [program, backwards]
  | cons d l ih =>
    rw [show backwards (d :: l) = backwards l ++ [d.adjoint] by simp [backwards],
      program_append, ih, program, program, one_mul, Op.transpose hq, program, Matrix.transpose_mul]

theorem gram_root_any (a : K) : GramDefect (rootMatrix a) 1 := by
  by_cases ha : a = 0
  · subst a
    have he : rootMatrix (0 : K) = maskMat K true false := by
      simp [rootMatrix, maskMat, maskVal, chi]
    rw [he]
    exact gramDefect_maskMat _ _
  exact gram_root a ha

include hq in
theorem gram_op (d : Op K) : GramDefect d.matrix 2 := by
  cases d with
  | det d => exact gram_det hq d
  | root t => exact (gram_root_any t).mono (by norm_num)

include hq in
theorem gram_program (l : List (Op K)) : GramDefect (program l) (2 * l.length) := by
  induction l with
  | nil => simpa only [program, List.length_nil, Nat.cast_zero, mul_zero] using
      (GramDefect.one (α := Kˣ))
  | cons d l ih =>
    rw [program, List.length_cons, Nat.cast_add, Nat.cast_one, mul_add, mul_one]
    exact ih.mul (gram_op hq _)

theorem letter_sign (s : OpenLetter) :
    letter hq s = evalOpenLetter K hq s ∨ letter hq s = -evalOpenLetter K hq s := by
  cases s with
  | det d => cases d <;> first | exact .inl rfl | exact .inr rfl
  | ordinary d => exact ordinary_sign d
  | mellin => exact .inl rfl

theorem word_sign (w : OpenPath) : word hq w = evalOpenPath K hq w.reverse ∨
    word hq w = -evalOpenPath K hq w.reverse := by
  induction w with
  | nil => exact .inl rfl
  | cons s w ih =>
    rw [word, List.reverse_cons, evalOpenPath_append, evalOpenPath, evalOpenPath_nil, mul_one]
    rcases ih with ih | ih <;> rcases letter_sign hq s with hs | hs <;>
      simp only [ih, hs, neg_mul, mul_neg, neg_neg] <;> tauto

theorem word_norm (w : OpenPath) :
    Quartet.matOpNormLe (word hq w) (2 ^ wordComplexity w) := by
  have hl := openPathNormBound_le_two_pow_complexity w.reverse
  rw [wordComplexity_reverse] at hl
  have hn := matOpNormLe_evalOpenPath_uncond hq w.reverse
  have hm : Quartet.matOpNormLe (evalOpenPath K hq w.reverse) (2 ^ wordComplexity w) :=
    ⟨hn.1.trans hl, fun v ↦ (hn.2 v).trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ hn.1 hl _) (Quartet.dotProduct_self_nonneg v))⟩
  rcases word_sign hq w with e | e
  · rwa [e]
  rw [e]
  refine ⟨hm.1, fun v ↦ ?_⟩
  rw [Matrix.neg_mulVec, neg_dotProduct, dotProduct_neg, neg_neg]
  exact hm.2 v

theorem word_trace (w : OpenPath) : |(word hq w).trace / Fintype.card Kˣ| =
    |openPathNormTrace K hq w.reverse| := by
  rcases word_sign hq w with e | e
  · rw [e]; rfl
  rw [e, Matrix.trace_neg, neg_div, abs_neg]
  rfl

end Algebra

variable {hq : Fintype.card K % 4 = 1} {l : List (Op K)} {w : OpenPath}

theorem Perform.loss {d : Op K} (h : Perform hq x d y) (v : Kˣ → ℝ) :
    y.loss (d.matrix *ᵥ v) ≤ 32 * x.loss v := by
  cases h with
  | det h d => exact h.loss_det hq d v
  | root ha h =>
    refine loss_general (gram_root _ ha.1).1 ((h.error ha).trans ?_)
      ((h.weight_le ha).trans ?_) v <;> linarith [x.weight_pos]

theorem Sequence.loss (h : Sequence hq x l y) (v : Kˣ → ℝ) :
    y.loss (program l *ᵥ v) ≤ 32 ^ l.length * x.loss v := by
  induction h generalizing v with
  | nil => rw [program, Matrix.one_mulVec, List.length_nil, pow_zero, one_mul]
  | cons h _ ih =>
    rw [program, ← Matrix.mulVec_mulVec, List.length_cons, pow_succ, mul_assoc]
    exact (ih _).trans (mul_le_mul_of_nonneg_left (h.loss v) (by positivity))

theorem Journey.loss (h : Journey hq x w y) (v : Kˣ → ℝ) :
    y.loss (word hq w *ᵥ v) ≤ 32 ^ wordComplexity w * x.loss v := by
  induction h generalizing v with
  | nil => rw [word, Matrix.one_mulVec, wordComplexity_nil, pow_zero, one_mul]
  | @det x y d w h _ ih =>
    rw [word, ← Matrix.mulVec_mulVec, wordComplexity_cons, OpenLetter.complexity, add_comm,
      pow_succ, mul_assoc]
    exact (ih _).trans (mul_le_mul_of_nonneg_left (h.stable.loss_det hq d v) (by positivity))
  | @ord x y n w h hx _ ih =>
    rw [word, ← Matrix.mulVec_mulVec, wordComplexity_cons, add_comm _ (wordComplexity w),
      pow_add, mul_assoc, OpenLetter.complexity, letter]
    exact (ih _).trans (mul_le_mul_of_nonneg_left (loss_ordinary hq hx n v)
      (pow_nonneg (by norm_num : (0 : ℝ) ≤ 32) (wordComplexity w)))
  | @both x y a b w h hx _ ih =>
    rw [word, ← Matrix.mulVec_mulVec, wordComplexity_cons, add_comm, pow_add, mul_assoc]
    refine (ih _).trans (mul_le_mul_of_nonneg_left ((loss_both hq hx a b v).trans ?_)
      (by positivity))
    refine mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) ?_) (x.loss_pos v).le
    rw [OpenLetter.complexity]
    split_ifs <;> omega

end Vertex

end

end Paley.Arithmetic.MellinByConference.Curve.Convolution
