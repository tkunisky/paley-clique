/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.JacobiCubeRoots
public import Paley.Arithmetic.JacobiCubePowerSum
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
The two roots at the interior point are nonreal in characteristic one modulo four.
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

namespace Cube

open LegendreSheaf
attribute [local instance] parameter_open parameter_qc torus_smooth
variable (hq : Fintype.card K % 4 = 1)

open Finset LegendreSecondMoment

def integerSum (F : Type) [Field F] [Fintype F] [DecidableEq F] : ℤ :=
  ∑ x : F, quadraticChar F (1 - x) * quadraticChar F x * legendreTraceSum F x

theorem integer_cast (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (R : Type*) [Field R] : (integerSum F : R) = cubeSum R (1 : F) := by
  simp [integerSum, cubeSum, chi]

theorem integer_not_multiple (F : Type) [Field F] [Fintype F] [DecidableEq F]
    (hf : Fintype.card F % 4 = 1) (hp : ringChar F % 4 = 1) (z : ℤ) :
    integerSum F ≠ Fintype.card F * z := by
  intro he
  have h := Dixon.jacobi_nonzero hf hp
  rw [← integer_cast F F, he, Int.cast_mul, Int.cast_natCast, FiniteField.cast_card_eq_zero,
    zero_mul] at h
  exact h rfl

theorem unit_integer {x : ℂ} (hx : ‖x‖ = 1) (he : conj x = x) :
    ∃ m : ℤ, x = m := by
  have hs := Complex.mul_conj' x
  rw [he, ← sq, hx] at hs
  simp only [Complex.ofReal_one, one_pow] at hs
  rcases sq_eq_one_iff.mp hs with e | e
  · exact ⟨1, by simp [e]⟩
  exact ⟨-1, by simp [e]⟩

theorem pair_nonreal (hp : ringChar K % 4 = 1) {x : E} (hx : x ∈ pairRoots hq ι) :
    conj (ι x) ≠ ι x := by
  obtain ⟨s, hs⟩ := Multiset.exists_cons_of_mem hx
  have hcard : s.card = 1 := by
    have h := card_pair hq ι
    rw [hs, Multiset.card_cons] at h
    omega
  obtain ⟨y, rfl⟩ := Multiset.card_eq_one.mp hcard
  have hy : y ∈ pairRoots hq ι := by simp [hs]
  have hh := trace_pair hq ι one_ne_zero
  rw [hs, ← integer_cast (L 1) E] at hh
  simp only [psum, Multiset.map_cons, Multiset.map_singleton, Multiset.sum_cons,
    Multiset.sum_singleton, pow_one] at hh
  have he := half_pow_sq (K := K) ι one_ne_zero
  simp only [pow_one] at he
  have eq : ((Fintype.card (L 1) : ℕ) : ℂ) * (ι x + ι y) = integerSum (L 1) := by
    have h : (Fintype.card (L 1) : E) * (x + y) = integerSum (L 1) := by
      rw [hh, ← mul_assoc, mul_comm _ (_ ^ 2), he, one_mul]
    simpa only [map_mul, map_add, map_natCast, map_intCast] using congrArg ι h
  intro e
  have ey : conj (ι y) = ι y := by
    have hc := congrArg (starRingEnd ℂ) eq
    simp only [map_mul, map_add, map_natCast, map_intCast, e] at hc
    exact add_left_cancel (mul_left_cancel₀ (by positivity) (hc.trans eq.symm))
  obtain ⟨a, ha⟩ := unit_integer (unit_pair hq ι _ hx) e
  obtain ⟨d, hd⟩ := unit_integer (unit_pair hq ι _ hy) ey
  apply integer_not_multiple (L 1) (extension_card hq one_ne_zero)
    (by rw [← Algebra.ringChar_eq K]; exact hp) (a + d)
  rw [ha, hd] at eq
  exact_mod_cast eq.symm

end Cube

end

end Paley.Arithmetic.MellinByConference.Curve.Convolution
