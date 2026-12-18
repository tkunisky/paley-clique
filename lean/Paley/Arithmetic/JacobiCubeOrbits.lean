/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.JacobiCubeTensor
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
# Orbits of triples with nonsquare product
The correction from replacing every nonzero quadratic character by one
is divisible by the full two-part of the extension degree.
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

open LegendreSecondMoment Equiv.Perm

def branch {K : Type} [Field K] (z y t : K) :=
  (1 - z) * ((z - y) * y * (t * (t - 1) * (t - y)))

abbrev Bad (K : Type) [Field K] :=
  {x : Kˣ × K × K // ¬IsSquare (branch (x.1 : K) x.2.1 x.2.2)}

omit [Fintype K] [Fact (ringChar K ≠ 2)] in
def move (e : K ≃+* K) : Equiv.Perm (Bad K) :=
  ((Units.mapEquiv e.toMulEquiv).toEquiv.prodCongr (e.toEquiv.prodCongr e.toEquiv)).subtypeEquiv
    fun x ↦ by
      change (¬IsSquare (branch (x.1 : K) x.2.1 x.2.2)) ↔
        ¬IsSquare (branch (e (x.1 : K)) (e x.2.1) (e x.2.2))
      rw [show branch (e (x.1 : K)) (e x.2.1) (e x.2.2) =
          e (branch (x.1 : K) x.2.1 x.2.2) by simp [branch]]
      exact not_congr ⟨IsSquare.map e, fun h ↦ by simpa using h.map e.symm⟩

omit [Fintype K] [Fact (ringChar K ≠ 2)] in
theorem move_pow (e : K ≃+* K) (x : Bad K) (m : ℕ) :
    (((move e ^ m) x).val.1 : K) = e^[m] (x.val.1 : K) ∧
      ((move e ^ m) x).val.2.1 = e^[m] x.val.2.1 ∧
      ((move e ^ m) x).val.2.2 = e^[m] x.val.2.2 := by
  induction m with
  | zero => exact ⟨rfl, rfl, rfl⟩
  | succ m ih =>
    rw [pow_succ', Function.iterate_succ']
    exact ⟨congrArg e ih.1, congrArg e ih.2.1, congrArg e ih.2.2⟩

open Classical in
theorem weighted_bad {K k : Type} [Field K] [Field k] [Fintype k] [Fintype K] [Algebra k K]
    (hk : ringChar k ≠ 2) (m b : ℕ)
    (h : Fintype.card K = Fintype.card k ^ (b * 2 ^ (m + 1)))
    (F : Bad K → E)
    (hi : ∀ x, F (move
      (frobeniusAlgEquivOfAlgebraic k K).toRingEquiv x) = F x)
    (hb : ∀ x, F x ∈ ball) :
    ((2 : E) ^ (m + 1))⁻¹ * ∑ x, F x ∈ ball := by
  let e := (frobeniusAlgEquivOfAlgebraic k K).toRingEquiv
  let σ := move e
  have hs (x : Bad K) (i : ℕ) :
      (((σ ^ i) x).val.1 : K) = (x.val.1 : K) ^ (Fintype.card k ^ i) ∧
        ((σ ^ i) x).val.2.1 = x.val.2.1 ^ (Fintype.card k ^ i) ∧
        ((σ ^ i) x).val.2.2 = x.val.2.2 ^ (Fintype.card k ^ i) := by
    simpa only [e, AlgEquiv.coe_toRingEquiv, coe_frobeniusAlgEquivOfAlgebraic_iterate]
      using move_pow e x i
  refine weighted_orbits σ m b ?_ ?_ F hi hb
  · ext x
    all_goals
      have hh := hs x (b * 2 ^ (m + 1))
      rw [← h, pow_card, pow_card, pow_card] at hh
      first | exact hh.1 | exact hh.2.1 | exact hh.2.2
  · intro x hx
    let d₀ := Fintype.card k ^ (b * 2 ^ m)
    have hq : Odd d₀ := (Nat.odd_iff.mpr (odd_card_of_char_ne_two hk)).pow
    have hc : Fintype.card K = d₀ ^ 2 := by rw [h, pow_succ, ← mul_assoc, pow_mul]
    have hK : ringChar K ≠ 2 := by rw [← Algebra.ringChar_eq k K]; exact hk
    apply x.property
    apply square_of_fixed hK d₀ hq hc
    let f := frobeniusAlgEquivOfAlgebraic k K ^ (b * 2 ^ m)
    have hf (a : K) : f a = a ^ d₀ := by
      have he (j : ℕ) : (frobeniusAlgEquivOfAlgebraic k K ^ j) a =
          a ^ (Fintype.card k ^ j) := by
        induction j with
        | zero => simp
        | succ j ih =>
          rw [pow_succ', AlgEquiv.mul_apply, ih, coe_frobeniusAlgEquivOfAlgebraic,
            pow_succ, pow_mul]
      exact he _
    have hh := hs x (b * 2 ^ m)
    rw [hx] at hh
    have h1 : f (x.val.1 : K) = (x.val.1 : K) := (hf _).trans hh.1.symm
    have h2 : f x.val.2.1 = x.val.2.1 := (hf _).trans hh.2.1.symm
    have h3 : f x.val.2.2 = x.val.2.2 := (hf _).trans hh.2.2.symm
    rw [← hf]
    simp [branch, h1, h2, h3]

section Count

variable [DecidableEq K]

open Classical in
omit [Fact (ringChar K ≠ 2)] in
private theorem nonzero (z : Kˣ) (y : K) :
    (∑ t, (if branch (z : K) y t = 0 then (0 : E) else 1)) =
      (1 - if z = 1 then (1 : E) else 0) *
        ((q - 3 : E) - (if y = 0 then (q - 3 : E) else 0) -
          (if y = z.val then (q - 3 : E) else 0) + if y = 1 then 1 else 0) := by
  by_cases he : z = 1
  · simp [he, branch]
  have hz : (z : K) ≠ 1 := fun h ↦ he (Units.ext h)
  by_cases hy : y = 0
  · simp [hy, branch, he, Ne.symm z.ne_zero]
  by_cases hw : y = (z : K)
  · simp [hw, branch, he, z.ne_zero, hz]
  have e (t : K) :
      (if branch (z : K) y t = 0 then (0 : E) else 1) =
        1 - (if t = 0 then 1 else 0) - (if t = 1 then 1 else 0) -
          (if t = y then (if y = 1 then 0 else 1) else 0) := by
    by_cases ht : t = 0
    · simp [ht, branch, Ne.symm hy]
    by_cases hu : t = 1
    · by_cases hv : y = 1 <;> simp [hu, branch, hv, Ne.symm]
    by_cases hv : t = y
    · simp [branch, ← hv, ht, hu]
    simp [branch, mul_eq_zero, sub_eq_zero, ht, hu, hv, Ne.symm hz, Ne.symm hw, hy]
  rw [Finset.sum_congr rfl fun t _ ↦ e t]
  by_cases hv : y = 1 <;>
    simp [Finset.sum_sub_distrib, he, hy, hw, hv, Ne.symm hz] <;> ring

open Classical in
omit [Fact (ringChar K ≠ 2)] in
private theorem indicator (z : Kˣ) :
    cubeSign E (z : K) + 2 * (∑ y : K, ∑ t : K,
        if ¬IsSquare (branch (z : K) y t) then (1 : E) else 0) =
      (1 - if z = 1 then (1 : E) else 0) * ((q : E) ^ 2 - 5 * q + 7) := by
  have h (x : K) :
      chi E x + 2 * (if ¬IsSquare x then (1 : E) else 0) =
        if x = 0 then 0 else 1 := by
    by_cases hx : x = 0
    · simp [hx, chi]
    by_cases hs : IsSquare x
    · simp [hx, hs, chi, (quadraticChar_one_iff_isSquare hx).mpr hs]
    · simp [hx, hs, chi, quadraticChar_neg_one_iff_not_isSquare.mpr hs]
      ring
  have he : cubeSign E (z : K) = ∑ y : K, ∑ t : K, chi E (branch (z : K) y t) := by
    simp only [cubeSign, cubeSum, legendreTraceSum, Int.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun t _ ↦ ?_
    rw [branch, chi_mul, chi_mul, chi_mul]
    rfl
  rw [he, Finset.mul_sum, ← Finset.sum_add_distrib]
  simp_rw [Finset.mul_sum (a := (2 : E)), ← Finset.sum_add_distrib, h, nonzero]
  rw [← Finset.mul_sum]
  congr 1
  simp [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  ring

open Classical in
omit [Fact (ringChar K ≠ 2)] in
theorem total (F : Kˣ → E) :
    (∑ z, cubeSign E (z : Kˣ).val * F z) +
      2 * ∑ x : Bad K, F x.val.1 =
    ((q : E) ^ 2 - 5 * q + 7) * ((∑ z, F z) - F 1) := by
  let p (x : Kˣ × K × K) := ¬IsSquare (branch (x.1 : K) x.2.1 x.2.2)
  have he := Finset.sum_subtype (Finset.univ.filter p) (p := p)
    (F := inferInstanceAs (Fintype (Bad K)))
    (fun x ↦ by simp) (fun x ↦ F x.1)
  rw [← he, Finset.sum_filter, Fintype.sum_prod_type, Finset.mul_sum, ← Finset.sum_add_distrib]
  have ha (z : Kˣ) : cubeSign E (z : K) * F z +
      2 * ∑ u : K × K, (if p (z,u) then F z else 0) =
      ((q : E) ^ 2 - 5 * q + 7) * (F z - if z = 1 then F z else 0) := by
    have h := congrArg (· * F z) (indicator z)
    rw [add_mul, mul_assoc (2 : E), Finset.sum_mul] at h
    simp_rw [Finset.sum_mul] at h
    rw [Fintype.sum_prod_type]
    simp only [p, ite_mul, one_mul, zero_mul] at h ⊢
    rw [h, mul_comm _ ((q : E) ^ 2 - 5 * q + 7), mul_assoc, sub_mul (1 : E),
      one_mul, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_congr rfl (fun z _ ↦ ha z), ← Finset.mul_sum, Finset.sum_sub_distrib]
  simp
end Count

end Cube

end

end Paley.Arithmetic.MellinByConference.Curve.Convolution
