/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.QuartetSquareOrbits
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
The centered square modulo powers of two.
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
local notation "b" => (halfTwist K 2 ι : E)
variable (hq : Fintype.card K % 4 = 1)

open Ordinary

namespace QuartetSquare

open Finset LegendreSecondMoment

local notation "leg" => MellinByConference.signed E

def signal {R : Type*} [Field R] [DecidableEq K] (a : R) (t : K) : R :=
  a ^ 2 * (legendreTraceSum K t : R) ^ 2 - 1 + if t = 1 then 1 else 0

include hq in
theorem Datum.signal (h : Datum ι G) {n : ℕ} (hn : n ≠ 0) (z : (L n)ˣ) :
    values G n z.val = signal (b ^ n) z.val := by
  rw [h.value hq hn, QuartetSquare.signal, legTrace, mul_pow, neg_sq]
  simp only [Units.ne_zero, false_or, cubicSum, legendreTraceSum, Int.cast_sum, chi]
  split <;> ring

theorem signed_sq [DecidableEq K] (t : K) :
    (legendreTraceSum K t : E) ^ 2 = leg t ^ 2 + if t = 1 then 1 else 0 := by
  by_cases ht : t = 1
  · subst t
    have h : (legendreTraceSum K 1 : E) = -1 := by
      simpa only [legendreTraceSum, cubicSum, Int.cast_sum, chi] using (cubic_one (K := K))
    simp [MellinByConference.signed, h, chi]
  rw [MellinByConference.signed, mul_pow, chi_sq (sub_ne_zero.mpr (Ne.symm ht)),
    ite_eq_right ht, one_mul, add_zero]

theorem as_sum [DecidableEq K] (a : E) (F : Kˣ → E) :
    (∑ z : Kˣ, signal a z.val * F z) =
    a ^ 2 * ((∑ z : Kˣ, leg z.val ^ 2 * F z) + F 1) - (∑ z, F z) + F 1 := by
  simp only [signal, signed_sq, add_mul, sub_mul, mul_add, mul_ite, ite_mul, one_mul, mul_one,
    zero_mul, mul_zero, sum_add_distrib, sum_sub_distrib, mul_assoc, ← mul_sum]
  simp

variable (ι) in
theorem congruent {k m n : ℕ} (hk : k ≠ 0) (hn : n = 2 ^ (m + 1) * k)
    (F : (L n)ˣ → E) (hi : ∀ z, F (z ^ q) = F z) (hb : ∀ z, F z ∈ ball) :
    ((2 : E) ^ (m+1))⁻¹ * ((∑ z : (L n)ˣ, signal (b ^ n) z.val * F z) -
      (3 * (∑ z, F z) - 2 * F 1)) ∈ ball := by
  have hn' : n ≠ 0 := by rw [hn]; positivity
  have hs : (b ^ n) ^ 2 ∈ ball := by
    change ‖_‖ ≤ (1 : ℝ)
    simp only [norm_pow, norm_half K ι, one_pow, le_refl]
  have hf : 4 * (∑ z, F z) - 3 * F 1 ∈ ball :=
    ball.sub_mem (ball.mul_mem (show (4 : E) ∈ ball by simp) (ball.sum_mem fun z _ ↦ hb z))
      (ball.mul_mem (show (3 : E) ∈ ball by simp) (hb 1))
  have hw := ball.mul_mem hs (ball.sub_mem (second_congruent hk hn F hi hb)
    (ball.mul_mem (Cube.card_congruent (K := K) hk hn) hf))
  have : Fact (ringChar (L n) ≠ 2) := ⟨by rw [← Algebra.ringChar_eq K]; exact Fact.out⟩
  rw [as_sum]
  refine Eq.mpr (congrArg (fun a : E ↦ a ∈ ball) ?_) hw
  linear_combination ((2 : E) ^ (m + 1))⁻¹ * (4 * (∑ z, F z) - 3 * F 1) *
    half_pow_sq (K := K) ι hn'

end QuartetSquare

end Vertex

end

end Paley.Arithmetic.MellinByConference.Curve.Convolution
