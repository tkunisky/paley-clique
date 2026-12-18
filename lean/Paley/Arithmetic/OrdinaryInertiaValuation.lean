/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.RingTheory.DedekindDomain.AdicValuation.Valuation
public import Mathlib.RingTheory.DedekindDomain.IntegralClosure
public import Mathlib.FieldTheory.Galois.Infinite
public import Mathlib.RingTheory.IntegralClosure.IntegralRestrict
import Mathlib.Tactic

/-!
# A valuation test for quadratic characters of inertia

If inertia acts by signs on two nonzero elements, choose a monomial in them
with valuation zero and at least one odd exponent. Inertia fixes its residue,
so it cannot act on that monomial by minus one.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Arithmetic.Ordinary

noncomputable section

open IsDedekindDomain

variable {R F Ω : Type} [CommRing R] [IsDedekindDomain R] [Field F] [Field Ω]
  [Algebra R F] [IsFractionRing R F] [Algebra F Ω] [Algebra R Ω] [IsScalarTower R F Ω]

local notation "D" => integralClosure R Ω

theorem odd_relation (r s : ℤ) :
    ∃ a b : ℤ, (Odd a ∨ Odd b) ∧ a * r + b * s = 0 := by
  by_cases h : r.gcd s = 0
  · obtain ⟨rfl, rfl⟩ := Int.gcd_eq_zero_iff.mp h
    exact ⟨1, 0, .inl odd_one, by simp⟩
  let d : ℤ := r.gcd s
  have hd : d ≠ 0 := Nat.cast_ne_zero.mpr h
  refine ⟨s / d, -(r / d), ?_, ?_⟩
  · rcases Int.even_or_odd (s / d) with hs | hs
    · rcases Int.even_or_odd (r / d) with hr | hr
      · have ht := Int.dvd_gcd (c := 2) (even_iff_two_dvd.mp hr) (even_iff_two_dvd.mp hs)
        rw [Int.gcd_div_gcd_div_gcd (Nat.pos_of_ne_zero h)] at ht
        norm_num at ht
      exact .inr hr.neg
    exact .inl hs
  apply mul_left_cancel₀ hd
  rw [mul_zero, mul_add, ← mul_assoc, Int.mul_ediv_cancel' (Int.gcd_dvd_right r s),
    ← mul_assoc, mul_neg, Int.mul_ediv_cancel' (Int.gcd_dvd_left r s)]
  ring

theorem odd_unit {L : Type} [Field L] [Algebra R L] [IsFractionRing R L]
    (v : HeightOneSpectrum R) {x y : L} (hx : x ≠ 0) (hy : y ≠ 0) :
    ∃ a b : ℤ, (Odd a ∨ Odd b) ∧ ∃ n d : R, n ∉ v.asIdeal ∧ d ∉ v.asIdeal ∧
      (x ^ a * y ^ b) * algebraMap R L d = algebraMap R L n := by
  let w := v.valuation L
  obtain ⟨a, b, ha, hab⟩ := odd_relation (w x).log (w y).log
  have hu : w (x ^ a * y ^ b) = 1 := by
    rw [map_mul, map_zpow₀, map_zpow₀]
    have he := congrArg WithZero.exp hab
    simpa only [WithZero.exp_add, ← smul_eq_mul, WithZero.exp_zsmul, WithZero.exp_zero,
      WithZero.exp_log ((map_ne_zero w).mpr hx), WithZero.exp_log ((map_ne_zero w).mpr hy)] using he
  obtain ⟨n, d, h⟩ := v.exists_primeCompl_mul_eq_of_integer _ hu.le
  refine ⟨a, b, ha, n, d, ?_, d.prop, h⟩
  rw [← v.valuation_eq_one_iff_notMem (K := L), ← h, map_mul, hu, one_mul]
  exact v.valuation_eq_one_iff_notMem.mpr d.prop

omit [IsDedekindDomain R] [IsFractionRing R F] in
theorem inertia_sign {P : Ideal D} [P.IsPrime] (h₂ : (2 : D) ∉ P)
    {n d : D} (hn : n ∉ P) (hd : d ∉ P) {z : Ω} (he : z * d.val = n.val)
    {σ : Gal(Ω/F)} (hs : σ ∈ P.inertia Gal(Ω/F)) : σ z ≠ -z := by
  intro h
  have eq : (σ • n) * d = -(n * (σ • d)) := by
    apply Subtype.ext
    change σ n.val * d.val = -(n.val * σ d.val)
    rw [← he, map_mul, h]
    ring
  have e := Ideal.mem_inertia.mp hs
  have ht : (2 : D) * (n * d) ∈ P := by
    have hv : (2 : D) * (n * d) = -((σ • n - n) * d + n * (σ • d - d)) := by
      linear_combination eq
    rw [hv]
    exact P.neg_mem (P.add_mem (P.mul_mem_right _ (e n)) (P.mul_mem_left _ (e d)))
  exact h₂ ((‹P.IsPrime›.mem_or_mem ht).resolve_right (‹P.IsPrime›.mul_notMem hn hd))

/-- The two elements can belong to any common separable algebraic extension. -/
theorem inertia_relation [Algebra.IsSeparable F Ω] {P : Ideal D} [P.IsPrime]
    (hp : ∃ r : R, r ≠ 0 ∧ algebraMap R D r ∈ P) (h₂ : (2 : D) ∉ P)
    {x y : Ω} (hx : x ≠ 0) (hy : y ≠ 0) :
    ∃ a b : ℤ, (Odd a ∨ Odd b) ∧
      ∀ σ ∈ P.inertia Gal(Ω/F), σ (x ^ a * y ^ b) ≠ -(x ^ a * y ^ b) := by
  let L := IntermediateField.adjoin F ({x, y} : Set Ω)
  have : FiniteDimensional F L :=
    IntermediateField.finiteDimensional_adjoin (fun t _ ↦ Algebra.IsIntegral.isIntegral t)
  let S := integralClosure R L
  have : IsDedekindDomain S := integralClosure.isDedekindDomain R F L
  have : IsFractionRing S L := IsIntegralClosure.isFractionRing_of_finite_extension R F L S
  let f : S →+* D :=
    (L.val.toRingHom.comp S.val.toRingHom).codRestrict D fun z ↦
      (show IsIntegral R z.val from z.property).map L.val
  have hn : P.comap f ≠ ⊥ := by
    obtain ⟨r, hr, hrp⟩ := hp
    have hf : f (algebraMap R S r) = algebraMap R D r := by
      apply Subtype.ext
      change L.val (algebraMap R L r) = algebraMap R Ω r
      rw [IsScalarTower.algebraMap_apply R F L, AlgHom.commutes,
        ← IsScalarTower.algebraMap_apply]
    have he : algebraMap R S r ∈ P.comap f := (Ideal.mem_comap.mpr (hf.symm ▸ hrp))
    intro e
    rw [e, Ideal.mem_bot] at he
    have hi := congrArg (algebraMap S L) he
    rw [map_zero, ← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply R F L,
      map_eq_zero_iff _ (algebraMap F L).injective, map_eq_zero_iff _
        (IsFractionRing.injective R F)] at hi
    exact hr hi
  let v : HeightOneSpectrum S := ⟨P.comap f, inferInstance, hn⟩
  let t : L := ⟨x, IntermediateField.subset_adjoin F _ (by simp)⟩
  let u : L := ⟨y, IntermediateField.subset_adjoin F _ (by simp)⟩
  obtain ⟨a, b, ha, n, d, hn, hd, h⟩ := odd_unit v
    (show t ≠ 0 from fun e ↦ hx (congrArg L.val e |>.trans (map_zero _)))
    (show u ≠ 0 from fun e ↦ hy (congrArg L.val e |>.trans (map_zero _)))
  refine ⟨a, b, ha, fun σ hs ↦ inertia_sign h₂ (n := f n) (d := f d) hn hd ?_ hs⟩
  have he := congrArg L.val h
  rw [map_mul, map_mul, map_zpow₀, map_zpow₀] at he
  exact he

end

end Paley.Arithmetic.Ordinary
