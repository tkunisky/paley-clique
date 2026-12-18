/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.JacobiCubeMellin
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
# The Mellin multiplier of the signed cube
The diagonal term puts the corrected multiplier in $[-2,2]$.
The raw kernel, extended by zero at one, has multiplier at most three in modulus.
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

def entry (t : Kˣ) : ℝ :=
  -(β ^ 3) * cubeSign ℝ t.val - if t = 1 then β else 0

def multiplier (η : MulChar K ℂ) := mellinTransform (fun t : Kˣ ↦ (entry t : ℂ)) η

omit [Fact (ringChar K ≠ 2)] in
theorem real (hq : q % 4 = 1) (η : MulChar K ℂ) :
    conj (multiplier η) = multiplier η := by
  rw [multiplier, mellinTransform, map_sum]
  refine Fintype.sum_equiv (Equiv.inv _) _ _ fun t ↦ ?_
  rw [Equiv.inv_apply, map_mul, Complex.conj_ofReal, ← Complex.star_def,
    ← MulChar.star_apply, MulChar.star_eq_inv, MulChar.inv_apply', Units.val_inv_eq_inv_val]
  rw [entry, entry, cubeSign_inv hq]
  simp

theorem base_cube (ι : E →+* ℂ) (t : K) :
    ι (cubeSign E (A₁ t)) = (cubeSign ℝ t : ℂ) := by
  have e (y : K) : ι (legendreTraceSum (L 1) (A₁ y) : E) =
      ((legendreTraceSum K y : ℝ) : ℂ) := by
    simp only [legendreTraceSum, Int.cast_sum, map_sum, Complex.ofReal_sum]
    symm
    refine Fintype.sum_equiv (degreeOneEquiv K).toEquiv _ _ fun s ↦ ?_
    change (chi ℝ (s * (s - 1) * (s - y)) : ℂ) =
      ι (chi E (A₁ s * (A₁ s - 1) * (A₁ s - A₁ y)))
    rw [← Vertex.map_base_chi ι, map_mul, map_mul, map_sub, map_sub, map_one]
  rw [cubeSign, map_mul, cubeSign, Complex.ofReal_mul, ← Vertex.map_base_chi ι, map_sub, map_one]
  congr 1
  simp only [cubeSum, map_sum, Complex.ofReal_sum]
  symm
  refine Fintype.sum_equiv (degreeOneEquiv K).toEquiv _ _ fun y ↦ ?_
  change ((chi ℝ _ * chi ℝ y * (legendreTraceSum K y : ℝ) : ℝ) : ℂ) =
    ι (chi E (A₁ t - A₁ y) * chi E (A₁ y) * (legendreTraceSum (L 1) (A₁ y) : E))
  rw [map_mul, map_mul, e, Complex.ofReal_mul, Complex.ofReal_mul,
    ← Vertex.map_base_chi ι, ← Vertex.map_base_chi ι, map_sub]

theorem sum_eq {η : MulChar K E} (hv : TwistTrace ι η D) :
    multiplier (η.ringHomComp ι) =
      -ι ((halfTwist K 2 ι : E) * ∑ z : (L 1)ˣ, values D 1 z.val) := by
  rw [multiplier, mellinTransform, mul_sum, map_sum, ← Finset.sum_neg_distrib]
  refine Fintype.sum_equiv (Units.mapEquiv (degreeOneEquiv K).toMulEquiv).toEquiv _ _ fun t ↦ ?_
  rw [hv 1 one_ne_zero]
  change _ = -ι (_ * (η (Algebra.norm K (A₁ t.val)) * (_ * cubeSign E (A₁ t.val) +
    if A₁ t.val = 1 then 1 else 0)))
  rw [Algebra.norm_algebraMap, finrank_galoisExtension _ _ one_ne_zero, pow_one, pow_one,
    map_mul, map_mul, map_add, map_mul, map_pow, map_halfTwist, base_cube]
  have he : A₁ t.val = 1 ↔ t = 1 := by
    rw [map_eq_one_iff _ (A₁).injective]
    exact ⟨fun h ↦ Units.ext h, fun h ↦ by rw [h]; rfl⟩
  by_cases ht : t = 1 <;> simp [entry, he, ht, MulChar.ringHomComp_apply] <;> ring

theorem bound (hq : q % 4 = 1) (η : MulChar K ℂ) : ‖multiplier η‖ ≤ 2 := by
  obtain ⟨ι⟩ := PadicAlgCl.nonempty_ringHom_complex 2
  obtain ⟨ξ, rfl, -⟩ := exists_lift_mulChar K ι η
  obtain ⟨D, hd⟩ := Vertex.signed_cubic hq ι
  rw [sum_eq (twisted_trace ξ hd), norm_neg]
  exact twisted_bound ξ hd

theorem raw_bound (hq : q % 4 = 1) (η : MulChar K ℂ) :
    ‖mellinTransform (fun t : Kˣ ↦ (β ^ 3 * cubeSign ℝ t.val : ℝ)) η‖ ≤ 3 := by
  have he : mellinTransform (fun t : Kˣ ↦ (β ^ 3 * cubeSign ℝ t.val : ℝ)) η =
      -multiplier η - (β : ℂ) := by
    simp only [multiplier, mellinTransform, entry, neg_mul, Complex.ofReal_sub, Complex.ofReal_neg,
      Complex.ofReal_mul, apply_ite Complex.ofReal, Complex.ofReal_zero, mul_sub, mul_ite, mul_neg,
      mul_zero, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
    simp
  rw [he]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_neg, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  have hs : 1 ≤ δ := Real.one_le_sqrt.mpr (by exact_mod_cast Fintype.card_pos (α := K))
  linarith [bound hq η, inv_le_one_of_one_le₀ hs]

end Cube

end

end Paley.Arithmetic.MellinByConference.Curve.Convolution
