/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.MellinConferenceTranslation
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
The two exceptional modes of signed convolution on every extension.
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

open LegendreSheaf Finset LegendreSecondMoment

omit [Fact (ringChar K ≠ 2)] in
theorem sum_trivial [DecidableEq K] (hq : Fintype.card K % 4 = 1) :
    ∑ x : Kˣ, MellinByConference.signed E x.val = 2 := by
  obtain ⟨e⟩ := PadicAlgCl.nonempty_ringHom_complex 2
  apply e.injective
  have hv := mellinSignedSum_one_eq hq
  rw [mellinSignedSum, div_eq_inv_mul, mul_right_inj' (inv_ne_zero (by positivity))] at hv
  rw [units_sum, ← add_sum_erase _ _ (show (1 : K) ∈ univ.erase 0 by simp),
    MellinByConference.signed, sub_self, chi_zero, zero_mul, zero_add, map_sum, map_ofNat, ← hv]
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  have ht' := (mem_erase.mp (mem_erase.mp ht).2).1
  rw [MulChar.one_apply (isUnit_iff_ne_zero.mpr ht'), one_mul, MellinByConference.signed,
    chi, map_mul,
    map_intCast, map_intCast, legendreTraceSum, Int.cast_sum]

def phases (K : Type) [Field K] [Fintype K] [Fact (ringChar K ≠ 2)] (ι : E →+* ℂ) :=
  let p := parameterPoint (-1 : K) (neg_ne_zero.mpr one_ne_zero) (fun h ↦
    Ring.two_ne_zero (Fact.out : ringChar K ≠ 2)
      (by rw [← one_add_one_eq_two, ← neg_eq_iff_add_eq_zero]; exact h))
  (rootsOf ((legendreSheaf K 2).stalk p)).map fun x ↦ ((halfTwist K 2 ι : E) * x) ^ 2

theorem phases_card (K : Type) [Field K] [Fintype K] [Fact (ringChar K ≠ 2)] (ι : E →+* ℂ) :
    (phases K ι).card = 2 := by
  change ((rootsOf (fibre K)).map fun x ↦ ((halfTwist K 2 ι : E) * x) ^ 2).card = 2
  rw [Multiset.card_map, NecklaceTwistedOrigin.roots_card]
  exact finrank_stalk_legendreSheaf K 2 _

theorem phases_unit {u : E} (hu : u ∈ phases K ι) : ‖ι u‖ = 1 := by
  obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp hu
  have hp := isPunctuallyPureOfWeight_legendreSheaf K 2 ι (LegendreIrred.minusOne K)
  rw [Scheme.Hom.residueCard, LegendreIrred.minusOne, degree_parameterPoint, pow_one,
    Nat.card_eq_fintype_card] at hp
  have he : ‖ι x‖ = (q : ℝ) ^ ((1 : ℝ) / 2) :=
    hp x (NecklaceTwistedOrigin.eigen hx)
  rw [map_pow, norm_pow, map_mul, norm_mul, half_norm, he, ← Real.sqrt_eq_rpow,
    inv_mul_cancel₀ (by positivity), one_pow]

include hq

theorem phases_trace {n : ℕ} (hn : n ≠ 0) :
    (∑ x : (L n)ˣ, chi E x.val * ((b ^ n) ^ 2 * MellinByConference.signed E x.val)) =
      psum (phases K ι) n := by
  have ht := (fibre_traces hq hn).2
  have hs : (∑ x : (L n)ˣ, chi E x.val * MellinByConference.signed E x.val) =
      tr (fibre K) (2 * n) := by
    apply neg_injective
    rw [show -tr (fibre K) (2 * n) = _ from ht.symm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    change -(chi E t.val * (chi E (1 - t.val) * _)) =
      chi E t.val * (chi E (1 - t.val) * -_)
    rw [mul_neg, mul_neg]
    rfl
  rw [show psum (phases K ι) n = b ^ (2 * n) * psum (rootsOf (fibre K)) (2 * n) by
    change psum ((rootsOf (fibre K)).map fun x ↦ (b * x) ^ 2) n = _
    simp only [psum, Multiset.map_map, Function.comp_def, ← pow_mul,
      mul_pow, Multiset.sum_map_mul_left]]
  rw [psum_roots, ← hs, mul_comm 2, pow_mul, mul_sum]
  exact Finset.sum_congr rfl fun t _ ↦ mul_left_comm _ _ _

theorem shift {n : ℕ} (hn : n ≠ 0) (F G : L n → E) {a d : E}
    (he : ∀ x, x ≠ 0 → F x = G x + a + chi E x * d) {t : L n} (ht : t ≠ 0) :
    C (b ^ n) F t = C (b ^ n) G t + (b ^ n) ^ 2 * 2 * a +
      chi E t * (psum (phases K ι) n * d) := by
  let g (y : (L n)ˣ) := (b ^ n) ^ 2 * MellinByConference.signed E y.val
  have hz : (∑ y, g y) = (b ^ n) ^ 2 * 2 := by
    rw [← sum_trivial (extension_card hq hn), mul_sum]
  have hx := convolve_shift g F G he (Units.mk0 t ht)
  rw [hz, show (∑ y, chi E y.val * g y) = _ from phases_trace (ι := ι) hq hn] at hx
  have hF : C (b ^ n) F t = convolve g F (Units.mk0 t ht) :=
    C_units (b ^ n) F (Units.mk0 t ht)
  have hG : C (b ^ n) G t = convolve g G (Units.mk0 t ht) :=
    C_units (b ^ n) G (Units.mk0 t ht)
  rw [hF, hG]
  exact hx

end Vertex

end

end Paley.Arithmetic.MellinByConference.Curve.Convolution
