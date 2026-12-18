/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.QuartetSquareMellin
public import Paley.Arithmetic.JacobiCubeBounds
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
Real, uniformly bounded multipliers for the centered square.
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

variable [DecidableEq K]
open Finset LegendreSecondMoment
local notation "δ" => Real.sqrt (q : ℝ)
local notation "β" => δ⁻¹
local notation "A₁" => algebraMap K (L 1)

omit [Fact (ringChar K ≠ 2)] in
theorem signal_inv {R : Type*} [Field R] (a : R) {t : K} (ht : t ≠ 0) :
    signal a t⁻¹ = signal a t := by
  have he : (legendreTraceSum K t⁻¹ : R) = chi R t * (legendreTraceSum K t : R) := by
    simp only [legendreTraceSum, Int.cast_sum, mul_sum]
    refine Fintype.sum_equiv (Equiv.mulRight₀ t ht) _ _ fun w ↦ ?_
    change chi R _ = chi R t * chi R (w * t * (w * t - 1) * (w * t - t))
    have hp : w * t * (w * t - 1) * (w * t - t) =
        t ^ 2 * t * (w * (w - 1) * (w - t⁻¹)) := by field_simp
    rw [hp, chi_mul (x := t ^ 2 * t), chi_mul (x := t ^ 2), sq, chi_mul (x := t) (y := t),
      ← sq, chi_sq ht, one_mul, ← mul_assoc, ← sq, chi_sq ht, one_mul]
  rw [signal, signal, he, mul_pow, chi_sq ht, one_mul]
  simp

def entry (t : Kˣ) : ℝ := -β * signal β t.val

def multiplier (η : MulChar K ℂ) := mellinTransform (fun t : Kˣ ↦ (entry t : ℂ)) η

omit [Fact (ringChar K ≠ 2)] in
theorem real (η : MulChar K ℂ) :
    conj (multiplier η) = multiplier η := by
  rw [multiplier, mellinTransform, map_sum]
  refine Fintype.sum_equiv (Equiv.inv _) _ _ fun t ↦ ?_
  rw [Equiv.inv_apply, map_mul, Complex.conj_ofReal, ← Complex.star_def,
    ← MulChar.star_apply, MulChar.star_eq_inv, MulChar.inv_apply', Units.val_inv_eq_inv_val]
  rw [entry, entry, Units.val_inv_eq_inv_val, signal_inv _ t.ne_zero]

theorem base_signal (ι : E →+* ℂ) (t : K) :
    ι (signal (halfTwist K 2 ι : E) (A₁ t)) = ((signal β t : ℝ) : ℂ) := by
  have e (y : K) : ι (legendreTraceSum (L 1) (A₁ y) : E) =
      ((legendreTraceSum K y : ℝ) : ℂ) := by
    simp only [legendreTraceSum, Int.cast_sum, map_sum, Complex.ofReal_sum]
    symm
    refine Fintype.sum_equiv (degreeOneEquiv K).toEquiv _ _ fun s ↦ ?_
    change (chi ℝ (s * (s - 1) * (s - y)) : ℂ) =
      ι (chi E (A₁ s * (A₁ s - 1) * (A₁ s - A₁ y)))
    rw [← Vertex.map_base_chi ι, map_mul, map_mul, map_sub, map_sub, map_one]
  rw [signal, signal, map_add, map_sub, map_mul, map_pow, map_pow, map_halfTwist, e, map_one,
    Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_pow,
    Complex.ofReal_pow, Complex.ofReal_inv, Complex.ofReal_one]
  by_cases ht : t = 1 <;> simp [map_eq_one_iff _ (A₁).injective, ht]

theorem sum_eq {η : MulChar K E} (hv : TwistTrace ι η D) :
    multiplier (η.ringHomComp ι) =
      -ι ((halfTwist K 2 ι : E) * ∑ z : (L 1)ˣ, values D 1 z.val) := by
  rw [multiplier, mellinTransform, mul_sum, map_sum, ← Finset.sum_neg_distrib]
  refine Fintype.sum_equiv (Units.mapEquiv (degreeOneEquiv K).toMulEquiv).toEquiv _ _ fun t ↦ ?_
  rw [hv 1 one_ne_zero]
  change _ = -ι (_ * (η (Algebra.norm K (A₁ t.val)) * signal (_ ^ 1) (A₁ t.val)))
  rw [Algebra.norm_algebraMap, finrank_galoisExtension _ _ one_ne_zero, pow_one, pow_one,
    map_mul, map_mul, base_signal, map_halfTwist, entry, Complex.ofReal_mul,
    Complex.ofReal_neg, Complex.ofReal_inv, MulChar.ringHomComp_apply]
  ring

theorem bound (hq : q % 4 = 1) (η : MulChar K ℂ) : ‖multiplier η‖ ≤ 2 := by
  obtain ⟨ι⟩ := PadicAlgCl.nonempty_ringHom_complex 2
  obtain ⟨ξ, rfl, -⟩ := exists_lift_mulChar K ι η
  obtain ⟨D, hd⟩ := exists_datum (K := K) ι
  rw [sum_eq (twisted_trace hq ξ hd), norm_neg]
  exact twisted_bound hq ξ hd

end QuartetSquare

end Vertex

end

end Paley.Arithmetic.MellinByConference.Curve.Convolution
