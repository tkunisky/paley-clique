/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.OrdinaryLegendreKernel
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
The two exceptional stalks of the normalized Legendre sheaf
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

open LegendreSheaf LegendreSecondMoment NecklaceLocalFourier

omit [Fact (ringChar K ≠ 2)] in
include hq in
theorem cubic_zero [DecidableEq K] : cubicSum K 0 = -1 := by
  have h₂ := ringChar_ne_two_of_card_mod_two (K := K) (by omega)
  have he : quadraticChar K (-1) = 1 :=
    (quadraticChar_one_iff_isSquare (neg_ne_zero.mpr one_ne_zero)).mpr
      (FiniteField.isSquare_neg_one_iff.mpr (by omega))
  unfold cubicSum
  simp only [sub_zero, show ∀ x : K, x * (x - 1) * x = x ^ 2 * (x - 1) by intro; ring, chi]
  rw [← Int.cast_sum, sum_quadraticChar_t_sq_mul_t_sub_one h₂, he, Int.cast_neg, Int.cast_one]

theorem cubic_one [DecidableEq K] : cubicSum K 1 = -1 := by
  unfold cubicSum
  simp only [mul_assoc, ← sq, chi]
  rw [← Int.cast_sum, sum_quadraticChar_t_mul_t_sub_one_sq Fact.out, Int.cast_neg, Int.cast_one]

include hq in
theorem Leg.mark (h : Leg ι D) {a : K} (ha : a = 0 ∨ a = 1) : rootsOf (stalkAt D a) = {b} := by
  apply roots_single _ (Units.ne_zero _)
  intro n hn
  change tr (D.directImage.stalk _) _ = _
  rw [← rational, h.val n hn, legTrace]
  have : Fact (ringChar (L n) ≠ 2) := ⟨by rw [← Algebra.ringChar_eq K]; exact Fact.out⟩
  rcases ha with rfl|rfl
  · rw [map_zero, cubic_zero (extension_card hq hn), mul_neg_one, neg_neg]
  rw [map_one, cubic_one, mul_neg_one, neg_neg]

theorem Leg.full_locus (h : Leg ι D) {d : ℕ} (hd : d ≠ 0) (t : L d)
    (ht : t ≠ 0) (hu : t ≠ 1) :
    Module.finrank E (D.directImage.stalk (locus t)).carrier = 2 := by
  have : Fact (ringChar (L d) ≠ 2) := ⟨by rw [← Algebra.ringChar_eq K]; exact Fact.out⟩
  let M := (legendreSheaf (L d) 2).stalk (parameterPoint t ht hu)
  let R := (rootsOf M).map (b ^ d * ·)
  have hn : 0 ∉ R := scaled_ne_zero (pow_ne_zero _ (Units.ne_zero _)) (roots_nonzero M)
  obtain ⟨s, hs, h₀, es⟩ := series_point (P := D) hd t
  have he : s 0 = psum R 0 := by
    apply hs.eq_zero (psum_series hn)
    intro n hn
    have hp := tower_lift hd t n hn
    rw [es n hn]
    change values D _ _ = psum ((rootsOf M).map _) _
    rw [h.val _ (mul_ne_zero hd hn), legTrace, psum_mul, psum_roots, pow_mul, neg_mul,
      ← mul_neg]
    congr 1
    unfold tr M
    rw [LegendreSymPower.trace_pow, traceFunction_legendreSheaf_extension t ht hu (by omega)]
    unfold cubicSum
    congr 1
    refine Fintype.sum_equiv (tower hd n hn).toEquiv _ _ fun y ↦ ?_
    have hχ (x : L (d * n)) : chi E (tower hd n hn x) = chi E x := sign_equiv (tower hd n hn) x
    rw [← hχ, map_mul, map_mul, map_sub, map_one, map_sub, hp]
    rfl
  rw [h₀, psum_zero, Multiset.card_map, show (rootsOf M).card = 2 from
    (roots_card _).trans (finrank_stalk_legendreSheaf _ _ _)] at he
  exact Nat.cast_injective (R := E) he

theorem Leg.regular (h : Leg ι D) (x : (Y).finitePoints)
    (hx : x ≠ linePoint 0) (hy : x ≠ linePoint 1) :
    Module.finrank E (D.directImage.stalk x).carrier = 2 := by
  obtain ⟨t, ht⟩ := coord_exists x (((Y) ↘ pt).degreeOver_ne_zero x.property) (dvd_refl _)
  rw [← ht] at hx hy ⊢
  apply h.full_locus (d := _) (((Y) ↘ pt).degreeOver_ne_zero x.property)
  · intro he
    exact hx (by rw [he, ← map_zero (algebraMap K _), locus_base])
  · intro he
    exact hy (by rw [he, ← map_one (algebraMap K _), locus_base])

end Vertex

end

end Paley.Arithmetic.MellinByConference.Curve.Convolution
