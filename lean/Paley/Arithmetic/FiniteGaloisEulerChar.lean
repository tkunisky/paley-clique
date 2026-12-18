/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Data.Nat.Totient
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Algebraic and representation-theoretic core of tame Euler-Poincare formulas

This module provides the pure algebraic, character-theoretic, and combinatorial core behind tame
Grothendieck-Ogg-Shafarevich (Euler-Poincare) multiplicativity for finite Galois covers:

1. **Cyclic / Euler-totient induction (`CyclicInduction`)**: counting generators of a cyclic
 subgroup `Subgroup.zpowers g` by `Nat.totient (orderOf g)`, and showing by strong induction on
 element order that any coprime-power-invariant function `θ : G → K` with constant cyclic-subgroup
 sums is a multiple of the regular character (`θ 1 = |G| * c`, `θ g = 0` for `g ≠ 1`).
2. **Cyclic characters and discrete Fourier inversion (`CyclicCharacters`)**: explicit cyclic
 group characters `Subgroup.zpowers g →* Kˣ`, root-of-unity orthogonality, discrete Fourier
 inversion on `Fin m`, and the Galois-invariance criterion showing that invariance of cyclic
 Fourier coefficients under coprime frequency scaling implies coprime-power invariance of `θ`.
3. **Group-invariant dimensions and twisted Euler characteristics (`GroupInvariants`)**: the
 Reynolds projector onto `G`-invariants, the trace-equals-rank identity for idempotents,
 `dim V^G = |G|⁻¹ ∑_g tr(ρ g)`, multiplicativity of traces on tensor products, and the grand
 representation-theoretic tame GOS theorem computing `twistedEulerChar` from cyclic data.
4. **Tame Riemann-Hurwitz punctured-curve identity (`RiemannHurwitzArith`)**: the combinatorial
 bridge turning the tame Riemann-Hurwitz formula plus boundary fiber degree sums into
 multiplicativity of the punctured curve Euler characteristic `2 - 2 g - |B|`.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

noncomputable section

namespace Paley.Arithmetic.FiniteGaloisEulerChar

/-! ## Section 1: Cyclic / Euler-totient induction -/

section CyclicInduction

/-- Every element of `Subgroup.zpowers g` with the same order as `g` is a coprime power `g ^ k`
with `k < orderOf g`. -/
theorem exists_pow_coprime_of_mem_zpowers_orderOf_eq {G : Type*} [Group G] [Finite G] {g h : G}
    (hh : h ∈ Subgroup.zpowers g) (hord : orderOf h = orderOf g) :
    ∃ k : ℕ, k < orderOf g ∧ Nat.Coprime k (orderOf g) ∧ g ^ k = h := by
  classical
  have hmem := mem_zpowers_iff_mem_range_orderOf.mp hh
  rw [Finset.mem_image] at hmem
  obtain ⟨k, hk_range, hpow⟩ := hmem
  have hk_lt : k < orderOf g := Finset.mem_range.mp hk_range
  have hpos : 0 < orderOf g := orderOf_pos g
  have hdiv : orderOf g / Nat.gcd (orderOf g) k = orderOf g := by
    rw [← orderOf_pow g, hpow, hord]
  have hmul : Nat.gcd (orderOf g) k * orderOf g = 1 * orderOf g := by
    rw [one_mul]
    conv_lhs => rhs; rw [← hdiv]
    exact Nat.mul_div_cancel' (Nat.gcd_dvd_left (orderOf g) k)
  have hgcd : Nat.gcd (orderOf g) k = 1 := Nat.eq_of_mul_eq_mul_right hpos hmul
  have hcop : Nat.Coprime k (orderOf g) := by
    rw [Nat.Coprime, Nat.gcd_comm, hgcd]
  exact ⟨k, hk_lt, hcop, hpow⟩

open Classical in
/-- The number of elements of `Subgroup.zpowers g` having full order `orderOf g` equals
`Nat.totient (orderOf g)`. -/
theorem card_generators_zpowers {G : Type*} [Group G] [Fintype G] (g : G) :
    ({h ∈ (Subgroup.zpowers g : Set G).toFinset | orderOf h = orderOf g}).card =
      Nat.totient (orderOf g) := by
  symm
  rw [Nat.totient_eq_card_coprime]
  refine Finset.card_bij (fun k _ => g ^ k) ?_ ?_ ?_
  · intro k hk
    rw [Finset.mem_filter, Finset.mem_range] at hk
    rw [Finset.mem_filter, Set.mem_toFinset, SetLike.mem_coe]
    exact ⟨⟨(k : ℤ), zpow_natCast g k⟩, hk.2.orderOf_pow⟩
  · intro k₁ hk₁ k₂ hk₂ heq
    rw [Finset.mem_filter, Finset.mem_range] at hk₁ hk₂
    exact pow_injOn_Iio_orderOf hk₁.1 hk₂.1 heq
  · intro h hh
    rw [Finset.mem_filter, Set.mem_toFinset, SetLike.mem_coe] at hh
    obtain ⟨k, hk_lt, hcop, hpow⟩ := exists_pow_coprime_of_mem_zpowers_orderOf_eq hh.1 hh.2
    exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk_lt, hcop.symm⟩, hpow⟩

open Classical in
/-- There is at least one generator of `Subgroup.zpowers g` of full order `orderOf g`. -/
theorem card_generators_zpowers_pos {G : Type*} [Group G] [Fintype G] (g : G) :
    0 < ({h ∈ (Subgroup.zpowers g : Set G).toFinset | orderOf h = orderOf g}).card := by
  rw [card_generators_zpowers]
  exact Nat.totient_pos.mpr (orderOf_pos g)

open Classical in
/-- Möbius / Euler-totient induction on cyclic subgroups: if `θ : G → K` is invariant under
coprime powers and has constant sum `|G| * c` over every cyclic subgroup `Subgroup.zpowers g`,
then `θ 1 = |G| * c` and `θ g = 0` for every `g ≠ 1`. -/
theorem virtualChar_eq_regular_of_coprime_pow_and_cyclic_avg
    {G : Type*} [Group G] [Fintype G]
    {K : Type*} [Field K] [CharZero K] (θ : G → K) (c : K)
    (hpow : ∀ (g : G) (k : ℕ), Nat.Coprime k (orderOf g) → θ (g ^ k) = θ g)
    (havg : ∀ g : G, ∑ h ∈ (Subgroup.zpowers g : Set G).toFinset, θ h =
      (Fintype.card G : K) * c) :
    θ 1 = (Fintype.card G : K) * c ∧ ∀ g : G, g ≠ 1 → θ g = 0 := by
  have hz1 : (Subgroup.zpowers (1 : G) : Set G).toFinset = {1} := by
    ext h
    rw [Set.mem_toFinset, SetLike.mem_coe, Finset.mem_singleton, Subgroup.mem_zpowers_iff]
    constructor
    · rintro ⟨k, rfl⟩
      exact one_zpow k
    · rintro rfl
      exact ⟨0, by simp⟩
  have h1 : θ 1 = (Fintype.card G : K) * c := by
    have h := havg 1
    rwa [hz1, Finset.sum_singleton] at h
  refine ⟨h1, ?_⟩
  suffices hmain : ∀ m : ℕ, ∀ g : G, orderOf g = m → g ≠ 1 → θ g = 0 from
    fun g hg => hmain (orderOf g) g rfl hg
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro g hord hg1
    have hm_pos : 0 < m := hord ▸ orderOf_pos g
    have hm_ne_one : m ≠ 1 := by
      rwa [← hord, ne_eq, orderOf_eq_one_iff]
    set S : Finset G := (Subgroup.zpowers g : Set G).toFinset
    have hsplit :
        (∑ h ∈ S.filter (fun h => orderOf h = m), θ h) +
          (∑ h ∈ S.filter (fun h => ¬ orderOf h = m), θ h) =
          ∑ h ∈ S, θ h :=
      Finset.sum_filter_add_sum_filter_not S (fun h => orderOf h = m) θ
    have hnonmax : ∑ h ∈ S.filter (fun h => ¬ orderOf h = m), θ h = θ 1 := by
      have h1_mem : (1 : G) ∈ S.filter (fun h => ¬ orderOf h = m) := by
        rw [Finset.mem_filter, Set.mem_toFinset, SetLike.mem_coe, orderOf_one]
        exact ⟨(Subgroup.zpowers g).one_mem, hm_ne_one.symm⟩
      refine Finset.sum_eq_single_of_mem 1 h1_mem fun h hh hh1 => ?_
      rw [Finset.mem_filter, Set.mem_toFinset, SetLike.mem_coe] at hh
      have hdvd : orderOf h ∣ m := hord ▸ orderOf_dvd_of_mem_zpowers hh.1
      have hlt : orderOf h < m := lt_of_le_of_ne (Nat.le_of_dvd hm_pos hdvd) hh.2
      exact ih (orderOf h) hlt h rfl hh1
    have hmax : ∑ h ∈ S.filter (fun h => orderOf h = m), θ h = (Nat.totient m : K) * θ g := by
      have hconst : ∀ h ∈ S.filter (fun h => orderOf h = m), θ h = θ g := by
        intro h hh
        rw [Finset.mem_filter, Set.mem_toFinset, SetLike.mem_coe] at hh
        obtain ⟨k, _, hcop, rfl⟩ :=
          exists_pow_coprime_of_mem_zpowers_orderOf_eq hh.1 (hh.2.trans hord.symm)
        exact hpow g k hcop
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
      congr 1
      have hcard : (S.filter (fun h => orderOf h = m)).card = Nat.totient m := by
        rw [← hord]
        exact card_generators_zpowers g
      exact congrArg (Nat.cast : ℕ → K) hcard
    rw [hmax, hnonmax, h1, havg g] at hsplit
    have hmul : (Nat.totient m : K) * θ g = 0 :=
      add_right_cancel (hsplit.trans (zero_add _).symm)
    have htot_ne : (Nat.totient m : K) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr hm_pos).ne'
    exact (mul_eq_zero.mp hmul).resolve_left htot_ne

end CyclicInduction

/-! ## Section 2: Cyclic characters and discrete Fourier inversion -/

section CyclicCharacters

/-- Every algebraically closed field of characteristic `0` contains a primitive `m`-th root of
unity for every `m > 0`. -/
theorem exists_isPrimitiveRoot_of_isAlgClosed {K : Type*} [Field K] [CharZero K]
    [IsAlgClosed K] {m : ℕ} (hm : 0 < m) :
    ∃ ζ : K, IsPrimitiveRoot ζ m := by
  have hdeg : (Polynomial.cyclotomic m K).degree ≠ 0 :=
    (Polynomial.degree_cyclotomic_pos m K hm).ne'
  obtain ⟨ζ, hζ⟩ := IsAlgClosed.exists_root (Polynomial.cyclotomic m K) hdeg
  exact ⟨ζ, (Polynomial.isRoot_cyclotomic_iff_charZero hm).mp hζ⟩

/-- The `a`-th multiplicative character `g ^ j ↦ ζ ^ (a * j)` on `Subgroup.zpowers g`,
for a primitive `(orderOf g)`-th root of unity `ζ : K`. -/
def cyclicChar {K : Type*} [Field K] {G : Type*} [Group G] [Finite G] (g : G)
    {ζ : K} (hζ : IsPrimitiveRoot ζ (orderOf g)) (a : ℕ) :
    Subgroup.zpowers g →* Kˣ where
  toFun x :=
    Units.mk0 ζ (hζ.ne_zero (orderOf_pos g).ne') ^
      (a * ((finEquivZPowers (isOfFinOrder_of_finite g)).symm x).val)
  map_one' := by
    have h1 : (1 : Subgroup.zpowers g) = ⟨g ^ 0, ⟨0, by simp⟩⟩ := by
      ext
      simp
    rw [h1, finEquivZPowers_symm_apply]
    simp
  map_mul' x y := by
    let u : Kˣ := Units.mk0 ζ (hζ.ne_zero (orderOf_pos g).ne')
    have hu : u ^ orderOf g = 1 := by
      ext
      simp [u, hζ.pow_eq_one]
    set i := ((finEquivZPowers (isOfFinOrder_of_finite g)).symm x).val
    set j := ((finEquivZPowers (isOfFinOrder_of_finite g)).symm y).val
    have hx : x.val = g ^ i :=
      (pow_finEquivZPowers_symm_apply (isOfFinOrder_of_finite g) x).symm
    have hy : y.val = g ^ j :=
      (pow_finEquivZPowers_symm_apply (isOfFinOrder_of_finite g) y).symm
    have hxy : x * y = ⟨g ^ (i + j), ⟨(i + j : ℕ), zpow_natCast g (i + j)⟩⟩ := by
      ext
      change x.val * y.val = g ^ (i + j)
      rw [hx, hy, pow_add]
    change u ^ (a * ((finEquivZPowers (isOfFinOrder_of_finite g)).symm (x * y)).val) =
      u ^ (a * i) * u ^ (a * j)
    rw [hxy, finEquivZPowers_symm_apply]
    dsimp only
    rw [← pow_add, ← mul_add]
    have hrem : u ^ (a * (orderOf g * ((i + j) / orderOf g))) = 1 := by
      rw [← mul_assoc, mul_comm a (orderOf g), mul_assoc, pow_mul, hu, one_pow]
    conv_rhs =>
      rw [← Nat.mod_add_div (i + j) (orderOf g), mul_add, pow_add, hrem, mul_one]

/-- Evaluating `cyclicChar g hζ a` at `g ^ k` yields `ζ ^ (a * k)`. -/
@[simp]
theorem cyclicChar_pow {K : Type*} [Field K] {G : Type*} [Group G] [Finite G] (g : G)
    {ζ : K} (hζ : IsPrimitiveRoot ζ (orderOf g)) (a k : ℕ) :
    ((cyclicChar g hζ a ⟨g ^ k, k, zpow_natCast g k⟩ : Kˣ) : K) = ζ ^ (a * k) := by
  simp only [cyclicChar, MonoidHom.coe_mk, OneHom.coe_mk, finEquivZPowers_symm_apply,
    Units.val_pow_eq_pow_val, Units.val_mk0]
  have hrem : ζ ^ (a * (orderOf g * (k / orderOf g))) = 1 := by
    rw [← mul_assoc, mul_comm a (orderOf g), mul_assoc, pow_mul, hζ.pow_eq_one, one_pow]
  conv_rhs =>
    rw [← Nat.mod_add_div k (orderOf g), mul_add, pow_add, hrem, mul_one]

/-- Orthogonality of geometric sums for any `m`-th root of unity `w`. -/
theorem sum_pow_eq_ite_of_pow_eq_one {K : Type*} [Field K] [DecidableEq K]
    {m : ℕ} {w : K} (hw : w ^ m = 1) :
    ∑ j : Fin m, w ^ j.val = if w = 1 then (m : K) else 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun j => w ^ j) m]
  by_cases h : w = 1
  · simp [h]
  · simp only [h, ↓reduceIte]
    have hmul : (∑ j ∈ Finset.range m, w ^ j) * (w - 1) = 0 := by
      rw [geom_sum_mul, hw, sub_self]
    exact (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr h)

/-- Character orthogonality on `Fin m` for a primitive `m`-th root of unity `ζ`. -/
theorem sum_pow_isPrimitiveRoot {K : Type*} [Field K] {m : ℕ} {ζ : K}
    (hζ : IsPrimitiveRoot ζ m) (a : ℕ) :
    ∑ j : Fin m, (ζ ^ a) ^ j.val = if m ∣ a then (m : K) else 0 := by
  classical
  have hw : (ζ ^ a) ^ m = 1 := by
    rw [pow_right_comm, hζ.pow_eq_one, one_pow]
  rw [sum_pow_eq_ite_of_pow_eq_one hw]
  simp only [hζ.pow_eq_one_iff_dvd]

/-- Discrete Fourier coefficient of `f : Fin m → K` at frequency `a : ℕ` with respect to `ζ`. -/
def cyclicFourier {K : Type*} [Field K] {m : ℕ} (ζ : K) (f : Fin m → K) (a : ℕ) : K :=
  ∑ j : Fin m, ζ⁻¹ ^ (a * j.val) * f j

/-- Periodicity of `cyclicFourier` modulo `m` when `ζ` is a primitive `m`-th root of unity. -/
theorem cyclicFourier_mod {K : Type*} [Field K] {m : ℕ} {ζ : K}
    (hζ : IsPrimitiveRoot ζ m) (f : Fin m → K) (a : ℕ) :
    cyclicFourier ζ f (a % m) = cyclicFourier ζ f a := by
  unfold cyclicFourier
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  have hrem : ζ⁻¹ ^ (m * (a / m) * j.val) = 1 := by
    rw [mul_assoc, pow_mul, hζ.inv.pow_eq_one, one_pow]
  conv_rhs =>
    rw [← Nat.mod_add_div a m, add_mul, pow_add, hrem, mul_one]

/-- Inverse discrete Fourier reconstruction on `Fin m` over a field of characteristic `0`. -/
theorem cyclicFourier_inversion {K : Type*} [Field K] [CharZero K]
    {m : ℕ} (hm : 0 < m) {ζ : K} (hζ : IsPrimitiveRoot ζ m)
    (f : Fin m → K) (j : Fin m) :
    f j = (m : K)⁻¹ * ∑ a : Fin m, ζ ^ (a.val * j.val) * cyclicFourier ζ f a.val := by
  classical
  have hζne : ζ ≠ 0 := hζ.ne_zero hm.ne'
  have hmne : (m : K) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hsum : ∑ a : Fin m, ζ ^ (a.val * j.val) * cyclicFourier ζ f a.val = (m : K) * f j := by
    simp only [cyclicFourier, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hterm : ∀ l : Fin m,
        ∑ a : Fin m, ζ ^ (a.val * j.val) * (ζ⁻¹ ^ (a.val * l.val) * f l) =
          (∑ a : Fin m, (ζ ^ j.val * ζ⁻¹ ^ l.val) ^ a.val) * f l := fun l => by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      symm
      rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm j.val a.val, mul_comm l.val a.val, mul_assoc]
    simp_rw [hterm]
    rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ j)]
    · have h1 : ζ ^ j.val * ζ⁻¹ ^ j.val = 1 := by
        rw [inv_pow, mul_inv_cancel₀ (pow_ne_zero _ hζne)]
      simp only [h1, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_one]
    · intro l _ hlj
      have hw : (ζ ^ j.val * ζ⁻¹ ^ l.val) ^ m = 1 := by
        rw [mul_pow, pow_right_comm, hζ.pow_eq_one, one_pow, one_mul,
          pow_right_comm, hζ.inv.pow_eq_one, one_pow]
      have hne1 : ζ ^ j.val * ζ⁻¹ ^ l.val ≠ 1 := by
        intro h1
        have heq : ζ ^ j.val = ζ ^ l.val := by
          have hmul := congrArg (· * ζ ^ l.val) h1
          simpa [mul_assoc, inv_pow, inv_mul_cancel₀ (pow_ne_zero _ hζne)] using hmul
        exact hlj (Fin.ext (hζ.pow_inj j.isLt l.isLt heq).symm)
      rw [sum_pow_eq_ite_of_pow_eq_one hw]
      simp only [hne1, ↓reduceIte, zero_mul]
  rw [hsum, inv_mul_cancel_left₀ hmne]

/-- Pointwise Galois-invariance criterion: if the cyclic Fourier coefficients of `θ` along `⟨g⟩`
are invariant under multiplying frequencies by `k` coprime to `orderOf g`, then `θ (g ^ k) = θ g`.
-/
theorem coprime_pow_invariance_of_character_invariance_at {K : Type*} [Field K] [CharZero K]
    {G : Type*} [Group G] [Finite G] (θ : G → K) (g : G) {ζ : K}
    (hζ : IsPrimitiveRoot ζ (orderOf g)) {k : ℕ} (hk : Nat.Coprime k (orderOf g))
    (hinv : ∀ a : Fin (orderOf g),
      cyclicFourier ζ (fun j : Fin (orderOf g) => θ (g ^ j.val)) ((k * a.val) % orderOf g) =
        cyclicFourier ζ (fun j : Fin (orderOf g) => θ (g ^ j.val)) a.val) :
    θ (g ^ k) = θ g := by
  set m := orderOf g
  have hm : 0 < m := orderOf_pos g
  let f : Fin m → K := fun j => θ (g ^ j.val)
  let j₀ : Fin m := ⟨k % m, Nat.mod_lt k hm⟩
  let j₁ : Fin m := ⟨1 % m, Nat.mod_lt 1 hm⟩
  have hgk : θ (g ^ k) = f j₀ := by
    dsimp only [f, j₀]
    rw [pow_mod_orderOf]
  have hg1 : θ g = f j₁ := by
    dsimp only [f, j₁]
    rw [pow_mod_orderOf, pow_one]
  rw [hgk, hg1, cyclicFourier_inversion hm hζ f j₀, cyclicFourier_inversion hm hζ f j₁]
  congr 1
  let σ : Fin m → Fin m := fun a => ⟨(k * a.val) % m, Nat.mod_lt _ hm⟩
  have hσ_inj : Function.Injective σ := by
    intro a b hab
    have hmod : k * a.val ≡ k * b.val [MOD m] := congrArg Fin.val hab
    have hdvd : ∀ x y : ℕ, x ≤ y → k * x ≡ k * y [MOD m] → m ∣ y - x := by
      intro x y hxy h
      have hmul : m ∣ k * (y - x) := by
        have hEq : k * x + k * (y - x) = k * y := by
          rw [← Nat.mul_add, Nat.add_sub_of_le hxy]
        rw [← hEq] at h
        exact Nat.left_modEq_add_iff.mp h
      exact hk.symm.dvd_of_dvd_mul_left hmul
    rcases le_total a.val b.val with hle | hle
    · have h0 : b.val - a.val = 0 :=
        Nat.eq_zero_of_dvd_of_lt (hdvd a.val b.val hle hmod)
          (lt_of_le_of_lt (Nat.sub_le _ _) b.isLt)
      exact Fin.ext (by omega)
    · have h0 : a.val - b.val = 0 :=
        Nat.eq_zero_of_dvd_of_lt (hdvd b.val a.val hle hmod.symm)
          (lt_of_le_of_lt (Nat.sub_le _ _) a.isLt)
      exact Fin.ext (by omega)
  let e : Fin m ≃ Fin m := Equiv.ofBijective σ (Finite.injective_iff_bijective.mp hσ_inj)
  have hpow_mod : ∀ n : ℕ, ζ ^ (n % m) = ζ ^ n := fun n => by
    conv_rhs => rw [← Nat.mod_add_div n m, pow_add, pow_mul, hζ.pow_eq_one, one_pow, mul_one]
  have hterm : ∀ a : Fin m,
      ζ ^ (a.val * j₀.val) * cyclicFourier ζ f a.val =
        ζ ^ ((e a).val * j₁.val) * cyclicFourier ζ f (e a).val := fun a => by
    have hcoeff : cyclicFourier ζ f a.val = cyclicFourier ζ f (e a).val := (hinv a).symm
    have hζeq : ζ ^ (a.val * j₀.val) = ζ ^ ((e a).val * j₁.val) := by
      have h1 : ζ ^ (a.val * (k % m)) = ζ ^ (a.val * k) := by
        rw [← hpow_mod (a.val * (k % m)), ← hpow_mod (a.val * k),
          Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
      have h2 : ζ ^ (((k * a.val) % m) * (1 % m)) = ζ ^ (k * a.val) := by
        rw [← hpow_mod (((k * a.val) % m) * (1 % m)), ← hpow_mod (k * a.val),
          Nat.mul_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.mul_mod, mul_one]
      change ζ ^ (a.val * (k % m)) = ζ ^ (((k * a.val) % m) * (1 % m))
      rw [h1, h2, mul_comm a.val k]
    rw [hζeq, hcoeff]
  simp_rw [hterm]
  exact Equiv.sum_comp e (fun a : Fin m => ζ ^ (a.val * j₁.val) * cyclicFourier ζ f a.val)

/-- Global Galois-invariance criterion: if along every cyclic subgroup `⟨g⟩` there is a primitive
`(orderOf g)`-th root of unity for which the cyclic Fourier coefficients of `θ` are invariant
under coprime frequency scaling, then `θ` is coprime-power invariant on `G`. -/
theorem coprime_pow_invariance_of_character_invariance {K : Type*} [Field K] [CharZero K]
    {G : Type*} [Group G] [Finite G] (θ : G → K)
    (hchar : ∀ g : G, ∃ ζ : K, IsPrimitiveRoot ζ (orderOf g) ∧
      ∀ (a k : ℕ), Nat.Coprime k (orderOf g) →
        cyclicFourier ζ (fun j : Fin (orderOf g) => θ (g ^ j.val)) ((k * a) % orderOf g) =
          cyclicFourier ζ (fun j : Fin (orderOf g) => θ (g ^ j.val)) a) :
    ∀ (g : G) (k : ℕ), Nat.Coprime k (orderOf g) → θ (g ^ k) = θ g := by
  intro g k hk
  obtain ⟨ζ, hζ, hinv⟩ := hchar g
  exact coprime_pow_invariance_of_character_invariance_at θ g hζ hk (fun a => hinv a.val k hk)

open Classical in
/-- Combined regular-character theorem over an algebraically closed field of characteristic `0`:
cyclic Fourier Galois invariance together with constant cyclic-subgroup sums forces `θ` to be
supported at `1` with value `|G| * c`. -/
theorem virtualChar_eq_regular_of_cyclic_fourier_and_avg
    {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {G : Type*} [Group G] [Fintype G]
    (θ : G → K) (c : K)
    (hfourier : ∀ (g : G) (ζ : K), IsPrimitiveRoot ζ (orderOf g) →
      ∀ (a k : ℕ), Nat.Coprime k (orderOf g) →
        cyclicFourier ζ (fun j : Fin (orderOf g) => θ (g ^ j.val)) ((k * a) % orderOf g) =
          cyclicFourier ζ (fun j : Fin (orderOf g) => θ (g ^ j.val)) a)
    (havg : ∀ g : G, ∑ h ∈ (Subgroup.zpowers g : Set G).toFinset, θ h =
      (Fintype.card G : K) * c) :
    θ 1 = (Fintype.card G : K) * c ∧ ∀ g : G, g ≠ 1 → θ g = 0 := by
  refine virtualChar_eq_regular_of_coprime_pow_and_cyclic_avg θ c ?_ havg
  refine coprime_pow_invariance_of_character_invariance θ fun g => ?_
  obtain ⟨ζ, hζ⟩ := exists_isPrimitiveRoot_of_isAlgClosed (K := K) (orderOf_pos g)
  exact ⟨ζ, hζ, hfourier g ζ hζ⟩

end CyclicCharacters

/-! ## Section 3: Group-invariant subspaces and twisted Euler characteristics -/

section GroupInvariants

open scoped TensorProduct

/-- The `G`-invariant subspace `{v : V | ∀ g : G, ρ g v = v}` of a linear representation `ρ`. -/
def invariantsSubmodule {K : Type*} [Field K] {G : Type*} [Monoid G]
    {V : Type*} [AddCommGroup V] [Module K V]
    (ρ : G →* (V →ₗ[K] V)) : Submodule K V where
  carrier := {v : V | ∀ g : G, ρ g v = v}
  add_mem' {u v} hu hv g := by simp [map_add, hu g, hv g]
  zero_mem' g := map_zero (ρ g)
  smul_mem' c {v} hv g := by simp [map_smul, hv g]

@[simp]
theorem mem_invariantsSubmodule {K : Type*} [Field K] {G : Type*} [Monoid G]
    {V : Type*} [AddCommGroup V] [Module K V]
    (ρ : G →* (V →ₗ[K] V)) {v : V} :
    v ∈ invariantsSubmodule ρ ↔ ∀ g : G, ρ g v = v :=
  Iff.rfl

/-- The Reynolds averaging projector `|G|⁻¹ • ∑ g : G, ρ g` onto the `G`-invariant subspace. -/
def reynoldsProj {K : Type*} [Field K] {G : Type*} [Group G] [Fintype G]
    {V : Type*} [AddCommGroup V] [Module K V]
    (ρ : G →* (V →ₗ[K] V)) : V →ₗ[K] V :=
  (Fintype.card G : K)⁻¹ • ∑ g : G, ρ g

theorem reynoldsProj_apply {K : Type*} [Field K] {G : Type*} [Group G] [Fintype G]
    {V : Type*} [AddCommGroup V] [Module K V]
    (ρ : G →* (V →ₗ[K] V)) (v : V) :
    reynoldsProj ρ v = (Fintype.card G : K)⁻¹ • ∑ g : G, ρ g v := by
  simp [reynoldsProj, LinearMap.smul_apply, LinearMap.sum_apply]

theorem comp_reynoldsProj {K : Type*} [Field K] {G : Type*} [Group G] [Fintype G]
    {V : Type*} [AddCommGroup V] [Module K V]
    (ρ : G →* (V →ₗ[K] V)) (h : G) :
    ρ h ∘ₗ reynoldsProj ρ = reynoldsProj ρ := by
  ext v
  simp only [LinearMap.comp_apply, reynoldsProj_apply, map_smul, map_sum]
  congr 1
  have hmul : ∀ g : G, ρ h (ρ g v) = ρ (h * g) v := fun g => by
    rw [map_mul]
    rfl
  simp_rw [hmul]
  exact Equiv.sum_comp (Equiv.mulLeft h) (fun g => ρ g v)

theorem reynoldsProj_mem_invariants {K : Type*} [Field K] {G : Type*} [Group G] [Fintype G]
    {V : Type*} [AddCommGroup V] [Module K V]
    (ρ : G →* (V →ₗ[K] V)) (v : V) :
    reynoldsProj ρ v ∈ invariantsSubmodule ρ := by
  intro h
  exact congrArg (fun f : V →ₗ[K] V => f v) (comp_reynoldsProj ρ h)

theorem reynoldsProj_apply_of_mem_invariants {K : Type*} [Field K] [CharZero K]
    {G : Type*} [Group G] [Fintype G] {V : Type*} [AddCommGroup V] [Module K V]
    (ρ : G →* (V →ₗ[K] V)) {v : V} (hv : v ∈ invariantsSubmodule ρ) :
    reynoldsProj ρ v = v := by
  have hcard : (Fintype.card G : K) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr ⟨1⟩).ne'
  rw [reynoldsProj_apply]
  have hsum : ∑ g : G, ρ g v = (Fintype.card G : K) • v := by
    have hv' : ∀ g : G, ρ g v = v := hv
    simp_rw [hv']
    rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul K]
  rw [hsum, smul_smul, inv_mul_cancel₀ hcard, one_smul]

/-- The Reynolds averaging operator is idempotent. -/
theorem reynoldsProj_idempotent {K : Type*} [Field K] [CharZero K]
    {G : Type*} [Group G] [Fintype G] {V : Type*} [AddCommGroup V] [Module K V]
    (ρ : G →* (V →ₗ[K] V)) :
    reynoldsProj ρ ∘ₗ reynoldsProj ρ = reynoldsProj ρ := by
  ext v
  exact reynoldsProj_apply_of_mem_invariants ρ (reynoldsProj_mem_invariants ρ v)

/-- The range of the Reynolds projector is the `G`-invariant subspace. -/
theorem range_reynoldsProj_eq_invariants {K : Type*} [Field K] [CharZero K]
    {G : Type*} [Group G] [Fintype G] {V : Type*} [AddCommGroup V] [Module K V]
    (ρ : G →* (V →ₗ[K] V)) :
    LinearMap.range (reynoldsProj ρ) = invariantsSubmodule ρ := by
  ext v
  constructor
  · rintro ⟨w, rfl⟩
    exact reynoldsProj_mem_invariants ρ w
  · intro hv
    exact ⟨v, reynoldsProj_apply_of_mem_invariants ρ hv⟩

/-- Any idempotent linear endomorphism of a finite-dimensional vector space has trace equal to
the dimension of its range, proved via the direct-sum decomposition `V ≃ₗ[K] range P × ker P`. -/
theorem trace_eq_finrank_range_of_isIdempotent {K : Type*} [Field K]
    {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    {P : V →ₗ[K] V} (hP : P ∘ₗ P = P) :
    LinearMap.trace K V P = (Module.finrank K (LinearMap.range P) : K) := by
  have hPv : ∀ v : V, P (P v) = P v := fun v => congrArg (fun f : V →ₗ[K] V => f v) hP
  let e : V ≃ₗ[K] LinearMap.range P × LinearMap.ker P :=
    { toFun := fun v => (⟨P v, LinearMap.mem_range_self P v⟩,
        ⟨v - P v, by simp [LinearMap.mem_ker, map_sub, hPv v]⟩)
      invFun := fun p => p.1.val + p.2.val
      map_add' := fun u v => by
        apply Prod.ext <;> apply Subtype.ext
        · exact map_add P u v
        · change (u + v) - P (u + v) = (u - P u) + (v - P v)
          rw [map_add]
          abel
      map_smul' := fun c v => by
        apply Prod.ext <;> apply Subtype.ext
        · exact map_smul P c v
        · change c • v - P (c • v) = c • (v - P v)
          rw [map_smul, smul_sub]
      left_inv := fun v => add_sub_cancel (P v) v
      right_inv := fun ⟨⟨u, w, hw⟩, ⟨z, hz⟩⟩ => by
        rw [LinearMap.mem_ker] at hz
        have hPu : P u = u := by rw [← hw, hPv]
        apply Prod.ext <;> apply Subtype.ext <;> simp [map_add, hPu, hz] }
  have hconj : e.conj P = LinearMap.prodMap LinearMap.id 0 := by
    refine LinearMap.ext fun ⟨⟨u, w, hw⟩, ⟨z, hz⟩⟩ => ?_
    rw [LinearMap.mem_ker] at hz
    have hPu : P u = u := by rw [← hw, hPv]
    rw [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearMap.comp_apply]
    change e (P (u + z)) = (⟨u, w, hw⟩, 0)
    apply Prod.ext <;> apply Subtype.ext <;> simp [e, map_add, hPu, hz]
  rw [← LinearMap.trace_conj' P e, hconj, LinearMap.trace_prodMap', LinearMap.trace_id,
    map_zero, add_zero]

/-- The dimension of the `G`-invariant subspace equals the average character trace over `G`. -/
theorem finrank_invariants_eq_avg_trace {K : Type*} [Field K] [CharZero K]
    {G : Type*} [Group G] [Fintype G]
    {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (ρ : G →* (V →ₗ[K] V)) :
    (Module.finrank K (invariantsSubmodule ρ) : K) =
      (Fintype.card G : K)⁻¹ * ∑ g : G, LinearMap.trace K V (ρ g) := by
  rw [← range_reynoldsProj_eq_invariants ρ,
    ← trace_eq_finrank_range_of_isIdempotent (reynoldsProj_idempotent ρ)]
  simp [reynoldsProj, map_smul, map_sum, smul_eq_mul]

/-- The tensor-product representation `g ↦ ρW g ⊗ ρV g` on `W ⊗[K] V`. -/
def tensorRep {K : Type*} [Field K] {G : Type*} [Monoid G]
    {W V : Type*} [AddCommGroup W] [Module K W] [AddCommGroup V] [Module K V]
    (ρW : G →* (W →ₗ[K] W)) (ρV : G →* (V →ₗ[K] V)) :
    G →* ((W ⊗[K] V) →ₗ[K] (W ⊗[K] V)) where
  toFun g := TensorProduct.map (ρW g) (ρV g)
  map_one' := by simp only [map_one, TensorProduct.map_one]
  map_mul' g h := by simp only [map_mul, TensorProduct.map_mul]

/-- The trace of a tensor-product representation is the product of the traces. -/
theorem trace_tensorRep {K : Type*} [Field K] {G : Type*} [Monoid G]
    {W V : Type*} [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (ρW : G →* (W →ₗ[K] W)) (ρV : G →* (V →ₗ[K] V)) (g : G) :
    LinearMap.trace K (W ⊗[K] V) (tensorRep ρW ρV g) =
      LinearMap.trace K W (ρW g) * LinearMap.trace K V (ρV g) :=
  LinearMap.trace_tensorProduct' (ρW g) (ρV g)

/-- Alternating trace `g ↦ tr(ρ₀ g) - tr(ρ₁ g) + tr(ρ₂ g)` of a three-term representation. -/
def alternatingTrace {K : Type*} [Field K] {G : Type*} [Monoid G]
    {V₀ V₁ V₂ : Type*}
    [AddCommGroup V₀] [Module K V₀]
    [AddCommGroup V₁] [Module K V₁]
    [AddCommGroup V₂] [Module K V₂]
    (ρ₀ : G →* (V₀ →ₗ[K] V₀)) (ρ₁ : G →* (V₁ →ₗ[K] V₁)) (ρ₂ : G →* (V₂ →ₗ[K] V₂))
    (g : G) : K :=
  LinearMap.trace K V₀ (ρ₀ g) - LinearMap.trace K V₁ (ρ₁ g) + LinearMap.trace K V₂ (ρ₂ g)

/-- Alternating Euler characteristic of `(ρ₀, ρ₁, ρ₂)` twisted by a representation `ρW`,
evaluated on `G`-invariants. -/
def twistedEulerChar {K : Type*} [Field K] {G : Type*} [Monoid G]
    {W V₀ V₁ V₂ : Type*}
    [AddCommGroup W] [Module K W]
    [AddCommGroup V₀] [Module K V₀]
    [AddCommGroup V₁] [Module K V₁]
    [AddCommGroup V₂] [Module K V₂]
    (ρW : G →* (W →ₗ[K] W))
    (ρ₀ : G →* (V₀ →ₗ[K] V₀)) (ρ₁ : G →* (V₁ →ₗ[K] V₁)) (ρ₂ : G →* (V₂ →ₗ[K] V₂)) : ℤ :=
  (Module.finrank K (invariantsSubmodule (tensorRep ρW ρ₀)) : ℤ) -
    (Module.finrank K (invariantsSubmodule (tensorRep ρW ρ₁)) : ℤ) +
    (Module.finrank K (invariantsSubmodule (tensorRep ρW ρ₂)) : ℤ)

/-- Alternating Euler characteristic of the `H`-invariants of `(ρ₀, ρ₁, ρ₂)` for a subgroup `H`. -/
def subgroupInvariantsEulerChar {K : Type*} [Field K] {G : Type*} [Group G]
    {V₀ V₁ V₂ : Type*}
    [AddCommGroup V₀] [Module K V₀]
    [AddCommGroup V₁] [Module K V₁]
    [AddCommGroup V₂] [Module K V₂]
    (H : Subgroup G)
    (ρ₀ : G →* (V₀ →ₗ[K] V₀)) (ρ₁ : G →* (V₁ →ₗ[K] V₁)) (ρ₂ : G →* (V₂ →ₗ[K] V₂)) : ℤ :=
  (Module.finrank K (invariantsSubmodule (ρ₀.comp H.subtype)) : ℤ) -
    (Module.finrank K (invariantsSubmodule (ρ₁.comp H.subtype)) : ℤ) +
    (Module.finrank K (invariantsSubmodule (ρ₂.comp H.subtype)) : ℤ)

private lemma finiteDimensional_tensorProduct {K W V : Type*} [Field K]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] :
    FiniteDimensional K (W ⊗[K] V) :=
  Module.Finite.of_basis
    ((Module.Free.chooseBasis K W).tensorProduct (Module.Free.chooseBasis K V))

/-- If the alternating trace of `(ρ₀, ρ₁, ρ₂)` is `|G| * c` at `1` and `0` on `G \ {1}`, then
the `ρW`-twisted Euler characteristic equals `dim(W) * c` for every finite-dimensional
`G`-representation `W`. -/
theorem twistedEulerChar_eq_rank_mul {K : Type*} [Field K] [CharZero K]
    {G : Type*} [Group G] [Fintype G]
    {W V₀ V₁ V₂ : Type*}
    [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    [AddCommGroup V₀] [Module K V₀] [FiniteDimensional K V₀]
    [AddCommGroup V₁] [Module K V₁] [FiniteDimensional K V₁]
    [AddCommGroup V₂] [Module K V₂] [FiniteDimensional K V₂]
    (ρW : G →* (W →ₗ[K] W))
    (ρ₀ : G →* (V₀ →ₗ[K] V₀)) (ρ₁ : G →* (V₁ →ₗ[K] V₁)) (ρ₂ : G →* (V₂ →ₗ[K] V₂))
    (c : ℤ)
    (h1 : alternatingTrace ρ₀ ρ₁ ρ₂ 1 = (Fintype.card G : K) * (c : K))
    (h0 : ∀ g : G, g ≠ 1 → alternatingTrace ρ₀ ρ₁ ρ₂ g = 0) :
    twistedEulerChar ρW ρ₀ ρ₁ ρ₂ = (Module.finrank K W : ℤ) * c := by
  have : FiniteDimensional K (W ⊗[K] V₀) := finiteDimensional_tensorProduct
  have : FiniteDimensional K (W ⊗[K] V₁) := finiteDimensional_tensorProduct
  have : FiniteDimensional K (W ⊗[K] V₂) := finiteDimensional_tensorProduct
  have hcard : (Fintype.card G : K) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Fintype.card_pos_iff.mpr ⟨1⟩).ne'
  apply Int.cast_injective (α := K)
  unfold twistedEulerChar
  push_cast
  rw [finrank_invariants_eq_avg_trace (tensorRep ρW ρ₀),
    finrank_invariants_eq_avg_trace (tensorRep ρW ρ₁),
    finrank_invariants_eq_avg_trace (tensorRep ρW ρ₂)]
  simp_rw [trace_tensorRep]
  rw [← mul_sub, ← mul_add, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  have hcomb : ∀ g : G,
      LinearMap.trace K W (ρW g) * LinearMap.trace K V₀ (ρ₀ g) -
          LinearMap.trace K W (ρW g) * LinearMap.trace K V₁ (ρ₁ g) +
          LinearMap.trace K W (ρW g) * LinearMap.trace K V₂ (ρ₂ g) =
        LinearMap.trace K W (ρW g) * alternatingTrace ρ₀ ρ₁ ρ₂ g := fun g => by
    unfold alternatingTrace
    ring
  simp_rw [hcomb]
  rw [Finset.sum_eq_single_of_mem (1 : G) (Finset.mem_univ 1)
    (fun g _ hg1 => by rw [h0 g hg1, mul_zero])]
  rw [map_one, LinearMap.trace_one, h1]
  calc
    (Fintype.card G : K)⁻¹ * ((Module.finrank K W : K) * ((Fintype.card G : K) * (c : K)))
      = ((Fintype.card G : K)⁻¹ * (Fintype.card G : K)) * ((Module.finrank K W : K) * (c : K)) :=
        by ring
    _ = (Module.finrank K W : K) * (c : K) := by rw [inv_mul_cancel₀ hcard, one_mul]

open scoped Classical in
private theorem sum_zpowers_toFinset_eq_sum_subtype {K : Type*} [AddCommMonoid K]
    {G : Type*} [Group G] [Fintype G] (g : G) (f : G → K) :
    ∑ h ∈ (Subgroup.zpowers g : Set G).toFinset, f h =
      ∑ h : Subgroup.zpowers g, f h.val := by
  refine Finset.sum_bij (fun h hh => ⟨h, Set.mem_toFinset.mp hh⟩)
    (fun _ _ => Finset.mem_univ _)
    (fun _ _ _ _ h => congrArg Subtype.val h)
    (fun h _ => ⟨h.val, Set.mem_toFinset.mpr h.property, rfl⟩)
    (fun _ _ => rfl)

/-- Grand representation-theoretic tame Grothendieck-Ogg-Shafarevich theorem: over an algebraically
closed field of characteristic `0`, cyclic Fourier Galois invariance of the alternating trace
together with constant cyclic-subgroup invariant Euler characteristics
`χ(⟨g⟩) = (|G| / orderOf g) * c` forces `twistedEulerChar ρW ρ₀ ρ₁ ρ₂ = dim(W) * c` for every
finite-dimensional `G`-representation `W`. -/
theorem twistedEulerChar_eq_rank_mul_of_cyclic_data
    {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    {G : Type*} [Group G] [Fintype G]
    {W V₀ V₁ V₂ : Type*}
    [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    [AddCommGroup V₀] [Module K V₀] [FiniteDimensional K V₀]
    [AddCommGroup V₁] [Module K V₁] [FiniteDimensional K V₁]
    [AddCommGroup V₂] [Module K V₂] [FiniteDimensional K V₂]
    (ρW : G →* (W →ₗ[K] W))
    (ρ₀ : G →* (V₀ →ₗ[K] V₀)) (ρ₁ : G →* (V₁ →ₗ[K] V₁)) (ρ₂ : G →* (V₂ →ₗ[K] V₂))
    (c : ℤ)
    (hfourier : ∀ (g : G) (ζ : K), IsPrimitiveRoot ζ (orderOf g) →
      ∀ (a k : ℕ), Nat.Coprime k (orderOf g) →
        cyclicFourier ζ (fun j : Fin (orderOf g) => alternatingTrace ρ₀ ρ₁ ρ₂ (g ^ j.val))
          ((k * a) % orderOf g) =
          cyclicFourier ζ (fun j : Fin (orderOf g) => alternatingTrace ρ₀ ρ₁ ρ₂ (g ^ j.val)) a)
    (hcyc : ∀ g : G, subgroupInvariantsEulerChar (Subgroup.zpowers g) ρ₀ ρ₁ ρ₂ =
      ((Fintype.card G / orderOf g : ℕ) : ℤ) * c) :
    twistedEulerChar ρW ρ₀ ρ₁ ρ₂ = (Module.finrank K W : ℤ) * c := by
  classical
  have havg : ∀ g : G,
      ∑ h ∈ (Subgroup.zpowers g : Set G).toFinset, alternatingTrace ρ₀ ρ₁ ρ₂ h =
        (Fintype.card G : K) * (c : K) := by
    intro g
    let H : Subgroup G := Subgroup.zpowers g
    have hcardH : Fintype.card H = orderOf g :=
      (Fintype.card_congr (finEquivZPowers (isOfFinOrder_of_finite g)).symm).trans
        (Fintype.card_fin (orderOf g))
    have hord_ne : (orderOf g : K) ≠ 0 := Nat.cast_ne_zero.mpr (orderOf_pos g).ne'
    have hχ : (subgroupInvariantsEulerChar H ρ₀ ρ₁ ρ₂ : K) =
        (orderOf g : K)⁻¹ * ∑ h : H, alternatingTrace ρ₀ ρ₁ ρ₂ h.val := by
      unfold subgroupInvariantsEulerChar
      push_cast
      rw [finrank_invariants_eq_avg_trace (ρ₀.comp H.subtype),
        finrank_invariants_eq_avg_trace (ρ₁.comp H.subtype),
        finrank_invariants_eq_avg_trace (ρ₂.comp H.subtype),
        hcardH, ← mul_sub, ← mul_add, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      rfl
    have hsum : ∑ h : H, alternatingTrace ρ₀ ρ₁ ρ₂ h.val =
        (orderOf g : K) * (subgroupInvariantsEulerChar H ρ₀ ρ₁ ρ₂ : K) := by
      rw [hχ, ← mul_assoc, mul_inv_cancel₀ hord_ne, one_mul]
    rw [sum_zpowers_toFinset_eq_sum_subtype g, hsum]
    have hcycK : (subgroupInvariantsEulerChar H ρ₀ ρ₁ ρ₂ : K) =
        ((Fintype.card G / orderOf g : ℕ) : K) * (c : K) := by
      have hcast := congrArg (Int.cast : ℤ → K) (hcyc g)
      simpa only [Int.cast_mul, Int.cast_natCast] using hcast
    rw [hcycK, ← mul_assoc, ← Nat.cast_mul, Nat.mul_div_cancel' orderOf_dvd_card]
  obtain ⟨h1, h0⟩ :=
    virtualChar_eq_regular_of_cyclic_fourier_and_avg (alternatingTrace ρ₀ ρ₁ ρ₂) (c : K)
      hfourier havg
  exact twistedEulerChar_eq_rank_mul ρW ρ₀ ρ₁ ρ₂ c h1 h0

end GroupInvariants

/-! ## Section 4: Tame Riemann-Hurwitz punctured-curve arithmetic identity -/

section RiemannHurwitzArith

/-- Tame Riemann-Hurwitz punctured-curve arithmetic identity: given boundary sets `BX`, `BY`,
a boundary map `f : BX → BY` whose ramification indices sum to `d` on every fiber `f⁻¹(y)`,
and the tame Riemann-Hurwitz relation `2 gX - 2 = d (2 gY - 2) + ∑_{x ∈ BX} (e x - 1)`,
the punctured Euler characteristic satisfies `2 - 2 gX - |BX| = d (2 - 2 gY - |BY|)`. -/
theorem punctured_eulerChar_of_riemannHurwitz {α β : Type*} [DecidableEq β]
    (gX gY d : ℕ) (BX : Finset α) (BY : Finset β)
    (f : α → β) (e : α → ℕ)
    (hmaps : ∀ x ∈ BX, f x ∈ BY)
    (hdeg : ∀ y ∈ BY, ∑ x ∈ BX.filter (fun x => f x = y), e x = d)
    (hRH : 2 * (gX : ℤ) - 2 = (d : ℤ) * (2 * (gY : ℤ) - 2) + ∑ x ∈ BX, ((e x : ℤ) - 1)) :
    2 - 2 * (gX : ℤ) - (BX.card : ℤ) = (d : ℤ) * (2 - 2 * (gY : ℤ) - (BY.card : ℤ)) := by
  have hfib : ∑ y ∈ BY, ∑ x ∈ BX.filter (fun x => f x = y), e x = ∑ x ∈ BX, e x := by
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [Finset.sum_ite_eq BY (f x) (fun _ => e x), ite_eq_left (hmaps x hx)]
  have hsum_nat : ∑ x ∈ BX, e x = BY.card * d := by
    rw [← hfib, Finset.sum_congr rfl hdeg, Finset.sum_const, smul_eq_mul]
  have hsum_e : ∑ x ∈ BX, (e x : ℤ) = (BY.card : ℤ) * (d : ℤ) := by
    rw [← Nat.cast_sum, hsum_nat, Nat.cast_mul]
  have hram : ∑ x ∈ BX, ((e x : ℤ) - 1) = (BY.card : ℤ) * (d : ℤ) - (BX.card : ℤ) := by
    rw [Finset.sum_sub_distrib, hsum_e, Finset.sum_const, nsmul_one]
  rw [hram] at hRH
  linarith

/-- Punctured affine line specialization (`gY = 0`, `|BY| = S_card + 1`, corresponding to
`BY = S ∪ {∞}`): `2 - 2 gX - |BX| = d (1 - S_card)`. -/
theorem punctured_affineLine_eulerChar_of_riemannHurwitz {α β : Type*} [DecidableEq β]
    (gX d S_card : ℕ) (BX : Finset α) (BY : Finset β)
    (f : α → β) (e : α → ℕ)
    (hmaps : ∀ x ∈ BX, f x ∈ BY)
    (hdeg : ∀ y ∈ BY, ∑ x ∈ BX.filter (fun x => f x = y), e x = d)
    (hBY : BY.card = S_card + 1)
    (hRH : 2 * (gX : ℤ) - 2 = -2 * (d : ℤ) + ∑ x ∈ BX, ((e x : ℤ) - 1)) :
    2 - 2 * (gX : ℤ) - (BX.card : ℤ) = (d : ℤ) * (1 - (S_card : ℤ)) := by
  have h := punctured_eulerChar_of_riemannHurwitz gX 0 d BX BY f e hmaps hdeg (by
    have h0 : (d : ℤ) * (2 * ((0 : ℕ) : ℤ) - 2) = -2 * (d : ℤ) := by ring
    rw [h0]
    exact hRH)
  rw [hBY] at h
  push_cast at h
  linarith

/-- `Option`-puncture specialization (`BY = {∞} ∪ S` as `insert none (S.image some)`),
matching `TameEulerChar.eulerChar_cover_sub_degree_mul`. -/
theorem punctured_affineLine_option_eulerChar_of_riemannHurwitz {α γ : Type*} [DecidableEq γ]
    (gX d : ℕ) (BX : Finset α) (S : Finset γ)
    (f : α → Option γ) (e : α → ℕ)
    (hmaps : ∀ x ∈ BX, ∀ y : γ, f x = some y → y ∈ S)
    (hdeg : ∀ y ∈ insert (none : Option γ) (S.image some),
      ∑ x ∈ BX.filter (fun x => f x = y), e x = d)
    (hRH : 2 * (gX : ℤ) - 2 = -2 * (d : ℤ) + ∑ x ∈ BX, ((e x : ℤ) - 1)) :
    2 - 2 * (gX : ℤ) - (BX.card : ℤ) = (d : ℤ) * (1 - (S.card : ℤ)) := by
  have hBY : (insert (none : Option γ) (S.image some)).card = S.card + 1 := by
    rw [Finset.card_insert_of_notMem (by simp),
      Finset.card_image_of_injective S (Option.some_injective γ)]
  refine punctured_affineLine_eulerChar_of_riemannHurwitz gX d S.card BX
    (insert (none : Option γ) (S.image some)) f e ?_ hdeg hBY hRH
  intro x hx
  cases hfx : f x with
  | none => exact Finset.mem_insert_self _ _
  | some y => exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem some (hmaps x hx y hfx))

end RiemannHurwitzArith

end Paley.Arithmetic.FiniteGaloisEulerChar
