/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.JacobiCubeRoots
public import Paley.Arithmetic.MellinConferenceAxis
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
Bound the exact error at the diagonal of the third convolution.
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

variable [DecidableEq K]
open Finset LegendreSecondMoment
local notation "δ" => Real.sqrt (q : ℝ)
local notation "β" => δ⁻¹
local notation "A₁" => algebraMap K (L 1)

theorem base_sum (ι : E →+* ℂ) (t : K) :
    ι (cubeSum E (A₁ t)) = (cubeSum ℝ t : ℂ) := by
  have e (y : K) : ι (legendreTraceSum (L 1) (A₁ y) : E) =
      ((legendreTraceSum K y : ℝ) : ℂ) := by
    simp only [legendreTraceSum, Int.cast_sum, map_sum, Complex.ofReal_sum]
    symm
    refine Fintype.sum_equiv (degreeOneEquiv K).toEquiv _ _ fun s ↦ ?_
    change (chi ℝ (s * (s - 1) * (s - y)) : ℂ) =
      ι (chi E (A₁ s * (A₁ s - 1) * (A₁ s - A₁ y)))
    rw [← Vertex.map_base_chi ι, map_mul, map_mul, map_sub, map_sub, map_one]
  simp only [cubeSum, map_sum, Complex.ofReal_sum]
  symm
  refine Fintype.sum_equiv (degreeOneEquiv K).toEquiv _ _ fun y ↦ ?_
  change ((chi ℝ _ * chi ℝ y * (legendreTraceSum K y : ℝ) : ℝ) : ℂ) =
    ι (chi E (A₁ t - A₁ y) * chi E (A₁ y) * (legendreTraceSum (L 1) (A₁ y) : E))
  rw [map_mul, map_mul, e, Complex.ofReal_mul, Complex.ofReal_mul,
    ← Vertex.map_base_chi ι, ← Vertex.map_base_chi ι, map_sub]

/-- The two boundary eigenvalues bound the diagonal error in the raw third convolution. -/
theorem diagonal_bound (hq : q % 4 = 1) :
    |β ^ 3 * cubeSum ℝ (1 : K) - β| ≤ 3 * β := by
  obtain ⟨ι⟩ := PadicAlgCl.nonempty_ringHom_complex 2
  obtain ⟨x, y, h⟩ := Multiset.card_eq_two.mp (card_pair hq ι)
  change pairRoots hq ι = x ::ₘ {y} at h
  have ht := trace_pair hq ι one_ne_zero
  rw [h] at ht
  simp only [psum, Multiset.map_cons, Multiset.map_singleton, Multiset.sum_cons,
    Multiset.sum_singleton, pow_one] at ht
  have he := congrArg ι ht
  rw [map_add, map_mul, map_pow, ← map_one A₁, base_sum] at he
  have hb : β ^ 2 * |cubeSum ℝ (1 : K)| ≤ 2 := by
    have hn := norm_add_le (ι x) (ι y)
    rw [he, norm_mul, norm_pow, half_norm, Complex.norm_real, Real.norm_eq_abs,
      unit_pair hq ι x (by simp [h]), unit_pair hq ι y (by simp [h])] at hn
    simpa only [one_add_one_eq_two] using hn
  have hp : 0 ≤ β := by positivity
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_pow, abs_of_nonneg hp]
  nlinarith only [mul_le_mul_of_nonneg_left hb hp]

end Cube

end

end Paley.Arithmetic.MellinByConference.Curve.Convolution
