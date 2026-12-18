/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.OrdinaryLegendrePair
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
Two-adic divisibility of the normalized Legendre trace minus two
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
local notation "deg₀" => Scheme.Hom.degreeOver (Y ↘ pt)

open Finset

omit [Fact (ringChar K ≠ 2)] in
include hq in
theorem cubic_even [DecidableEq K] {t : K} (ht : t ≠ 0) (hu : t ≠ 1) :
    (2 : E)⁻¹ * cubicSum K t ∈ ball := by
  let s := ((Finset.univ.erase (0 : K)).erase 1).erase t
  let f (x : K) := chi E (x * (x - 1) * (x - t))
  have he : ∑ x ∈ s, f x = cubicSum K t := by
    unfold s cubicSum
    rw [sum_erase_eq_sub (mem_erase.mpr ⟨hu, mem_erase.mpr ⟨ht, mem_univ _⟩⟩),
      sum_erase_eq_sub (mem_erase.mpr ⟨one_ne_zero, mem_univ _⟩), sum_erase_eq_sub (mem_univ _)]
    simp [f]
  have hc : 2 ∣ s.card := by
    unfold s
    rw [card_erase_of_mem (mem_erase.mpr ⟨hu, mem_erase.mpr ⟨ht, mem_univ _⟩⟩),
      card_erase_of_mem (mem_erase.mpr ⟨one_ne_zero, mem_univ _⟩),
      card_erase_of_mem (mem_univ _), card_univ]
    omega
  have hs : (2 : E)⁻¹ * (∑ x ∈ s, (f x - 1)) ∈ ball := by
    rw [Finset.mul_sum]
    refine ball.sum_mem fun x hx ↦ ?_
    obtain ⟨hx, hy⟩ := mem_erase.mp hx
    obtain ⟨hy, hz⟩ := mem_erase.mp hy
    have hm : f x ^ 2 = 1 :=
      chi_sq (mul_ne_zero (mul_ne_zero (mem_erase.mp hz).1 (sub_ne_zero.mpr hy))
        (sub_ne_zero.mpr hx))
    rcases sq_eq_one_iff.mp hm with hm|hm
    · simpa only [hm, sub_self, mul_zero] using ball.zero_mem
    rw [hm, show (-1 - 1 : E) = -2 by ring, mul_neg, inv_mul_cancel₀ two_ne_zero]
    exact ball.neg_mem ball.one_mem
  obtain ⟨d, hd⟩ := hc
  rw [sum_sub_distrib, he, sum_const, nsmul_eq_mul, mul_one, hd, Nat.cast_mul, Nat.cast_ofNat,
    mul_sub, inv_mul_cancel_left₀ two_ne_zero] at hs
  simpa using ball.add_mem hs (natCast_mem ball d)

include hq in
theorem Leg.even_trace (h : Leg ι D) (z : (Y).finitePoints) (hz : z ≠ linePoint 0)
    (hy : z ≠ linePoint 1) {n : ℕ} (hn : n ≠ 0) :
    (2 : E)⁻¹ * psum (spectrumAt D z) n ∈ ball := by
  let d := deg₀ z.val
  have hd : d ≠ 0 := (Y ↘ pt).degreeOver_ne_zero z.property
  have hk := mul_ne_zero hd hn
  obtain ⟨t, ht, h₀, h₁⟩ := coord_marks z hz hy hk (dvd_mul_right _ _)
  have hv := spectrum_value D _ t
  rw [ht, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hd)] at hv
  rw [hv, h.val _ hk, legTrace, mul_left_comm]
  have hb : b ∈ ball := (norm_half K ι).le
  exact ball.mul_mem (ball.neg_mem (ball.pow_mem hb _)) (cubic_even (extension_card hq hk) h₀ h₁)

theorem Leg.double (h : Leg ι D) (z : (Y).finitePoints) (hz : z ≠ linePoint 0)
    (hy : z ≠ linePoint 1) (n : ℕ) :
    psum (spectrumAt D z) (2 * n) - 2 =
      (psum (spectrumAt D z) n - 2) * (psum (spectrumAt D z) n + 2) := by
  obtain ⟨a, c, he, hp⟩ := h.pair z hz hy
  have hc : a ^ n * c ^ n = 1 := by rw [← mul_pow, hp, one_pow]
  simp [he, psum, mul_comm 2 n, pow_mul]
  linear_combination -2 * hc

include hq in
theorem Leg.congruent (h : Leg ι D) (z : (Y).finitePoints) (hz : z ≠ linePoint 0)
    (hy : z ≠ linePoint 1) (m k : ℕ) (hk : k ≠ 0) :
    ((2 : E) ^ m)⁻¹ * (psum (spectrumAt D z) (2 ^ m * k) - 2) ∈ ball := by
  induction m with
  | zero =>
    simp only [pow_zero, inv_one, one_mul]
    have he := ball.mul_mem (natCast_mem ball 2) (h.even_trace hq z hz hy hk)
    rw [Nat.cast_ofNat, mul_inv_cancel_left₀ two_ne_zero] at he
    exact ball.sub_mem he (by simp)
  | succ m ih =>
    have he := ball.add_mem (h.even_trace hq z hz hy
      (show 2 ^ m * k ≠ 0 by positivity)) ball.one_mem
    rw [pow_succ, pow_succ' (2 : ℕ), mul_assoc, h.double z hz hy, mul_inv, mul_mul_mul_comm]
    apply ball.mul_mem ih
    rwa [mul_add, inv_mul_cancel₀ two_ne_zero]

end Vertex

end

end Paley.Arithmetic.MellinByConference.Curve.Convolution
