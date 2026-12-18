/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.Algebra.Module.Equiv.Basic
public import Mathlib.Algebra.Module.Submodule.Map
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Complex.BigOperators
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Defs.Filter

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.OrderClosed

/-!
# Exact second moment of Legendre sums and geometric irreducibility tools

This module establishes four unconditional algebraic and analytic ingredients behind the
second-moment proof of geometric irreducibility for the Legendre sheaf:

1. **Exact elementary second moment (`ElementarySecondMoment`)**: for any finite field `K` of odd
 characteristic, the punctured second moment of the Legendre character sum
 `S(l) = ∑ t : K, χ(t (t - 1) (t - l))` equals `|K|² - 2 |K| - 3`, yielding
 `|(∑_{l ≠ 0, 1} S(l)²) / |K|² - 1| ≤ 3 / |K|`.
2. **2-dimensional Frobenius-square stabilization (`TwoDimStabilization`)**: over an algebraically
 closed field, if a subgroup `G ≤ GL(V)` on a 2-dimensional space `V` has a `G`-invariant line
 and is normalized by `F ∈ GL(V)`, then `V` admits a line invariant under both `G` and `F²`.
3. **Dirichlet simultaneous approximation (`DirichletUnitCircle`)**: for any `m` unit complex
 numbers `μ₁, ..., μₘ`, arbitrarily large powers `n ≥ N` satisfy `∑ Re(μᵢⁿ) ≥ m - ε`.
4. **Rankin–Selberg second-moment contradiction (`SecondMomentContradiction`)**: rules out a
 pure-weight splitting `t₁ + t₂` whose second moment normalizes to `1` whenever either the
 cross-correlation has square-root cancellation `O(q^(3n/2))` or `t₁` is a scalar twist
 `ζⁿ t₂` with `‖ζ‖ = 1`.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

noncomputable section

namespace Paley.Arithmetic.LegendreSecondMoment

/-! ## Section 1: Exact elementary second moment of Legendre character sums -/

section ElementarySecondMoment

/-- A finite field of odd cardinality has characteristic different from `2`. -/
theorem ringChar_ne_two_of_card_mod_two {K : Type*} [Field K] [Fintype K]
    (hq : Fintype.card K % 2 = 1) : ringChar K ≠ 2 := by
  intro h2
  have heven := FiniteField.even_card_of_char_two h2
  omega

/-- A finite field of characteristic different from `2` has odd cardinality. -/
theorem card_mod_two_of_ringChar_ne_two {K : Type*} [Field K] [Fintype K]
    (h2 : ringChar K ≠ 2) : Fintype.card K % 2 = 1 :=
  FiniteField.odd_card_of_char_ne_two h2

/-- A finite field of odd characteristic has cardinality at least `3`. -/
theorem three_le_card_of_ringChar_ne_two {K : Type*} [Field K] [Fintype K]
    (h2 : ringChar K ≠ 2) : 3 ≤ Fintype.card K := by
  have hodd := FiniteField.odd_card_of_char_ne_two h2
  have hgt : 1 < Fintype.card K := Fintype.one_lt_card
  omega

/-- The Legendre character sum `∑ t : K, χ(t (t - 1) (t - l))` over a finite field `K`. -/
def legendreTraceSum (K : Type*) [Field K] [Fintype K] [DecidableEq K] (l : K) : ℤ :=
  ∑ t : K, quadraticChar K (t * (t - 1) * (t - l))

/-- Affine-line quadratic character sum identity over any finite field of odd characteristic:
`∑ x : K, χ((t - x) (s - x))` equals `|K| - 1` when `t = s` and `-1` when `t ≠ s`. -/
theorem sum_quadraticChar_mul_sub_eq {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (h2 : ringChar K ≠ 2) (t s : K) :
    ∑ x : K, quadraticChar K ((t - x) * (s - x)) =
      if t = s then (Fintype.card K : ℤ) - 1 else -1 := by
  split_ifs with hts
  · subst hts
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ t), sub_self, mul_zero, quadraticChar_zero,
      zero_add]
    have hterm : ∀ x ∈ Finset.univ.erase t, quadraticChar K ((t - x) * (t - x)) = 1 := by
      intro x hx
      have hne : t - x ≠ 0 := sub_ne_zero.mpr (Ne.symm (Finset.mem_erase.mp hx).1)
      rw [← pow_two]
      exact quadraticChar_sq_one' hne
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one,
      Finset.card_erase_of_mem (Finset.mem_univ t), Finset.card_univ,
      Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr Fintype.card_ne_zero), Nat.cast_one]
  · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ s), sub_self, mul_zero, quadraticChar_zero,
      zero_add]
    have hterm : ∀ x ∈ Finset.univ.erase s,
        quadraticChar K ((t - x) * (s - x)) = quadraticChar K ((t - x) / (s - x)) := by
      intro x hx
      have hsx : s - x ≠ 0 := sub_ne_zero.mpr (Ne.symm (Finset.mem_erase.mp hx).1)
      have hrew : (t - x) * (s - x) = ((t - x) / (s - x)) * (s - x) ^ 2 := by
        field_simp [hsx]
      rw [hrew, map_mul, quadraticChar_sq_one' hsx, mul_one]
    rw [Finset.sum_congr rfl hterm]
    have hbij : ∑ x ∈ Finset.univ.erase s, quadraticChar K ((t - x) / (s - x)) =
        ∑ y ∈ Finset.univ.erase (1 : K), quadraticChar K y := by
      refine Finset.sum_bij (fun x _ => (t - x) / (s - x)) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro x hx
        have hsx : s - x ≠ 0 := sub_ne_zero.mpr (Ne.symm (Finset.mem_erase.mp hx).1)
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
        intro h1
        have hEq : t - x = s - x := (div_eq_one_iff_eq hsx).mp h1
        exact hts (by linear_combination hEq)
      · intro x₁ hx₁ x₂ hx₂ heq
        have hsx₁ : s - x₁ ≠ 0 := sub_ne_zero.mpr (Ne.symm (Finset.mem_erase.mp hx₁).1)
        have hsx₂ : s - x₂ ≠ 0 := sub_ne_zero.mpr (Ne.symm (Finset.mem_erase.mp hx₂).1)
        have hcross : (t - x₁) * (s - x₂) = (t - x₂) * (s - x₁) :=
          (div_eq_div_iff hsx₁ hsx₂).mp heq
        have hprod : (x₁ - x₂) * (t - s) = 0 := by linear_combination hcross
        rcases mul_eq_zero.mp hprod with hx | hts'
        · exact sub_eq_zero.mp hx
        · exact absurd (sub_eq_zero.mp hts') hts
      · intro y hy
        have hy1 : y - 1 ≠ 0 := sub_ne_zero.mpr (Finset.mem_erase.mp hy).1
        have hts' : t - s ≠ 0 := sub_ne_zero.mpr hts
        refine ⟨(y * s - t) / (y - 1), Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩, ?_⟩
        · intro heq
          have hnum : y * s - t = s * (y - 1) := (div_eq_iff hy1).mp heq
          exact hts (by linear_combination -hnum)
        · have hden : s - (y * s - t) / (y - 1) = (t - s) / (y - 1) := by
            field_simp [hy1]
            ring
          have hnum : t - (y * s - t) / (y - 1) = y * (t - s) / (y - 1) := by
            field_simp [hy1]
            ring
          rw [hnum, hden]
          field_simp [hy1, hts']
    rw [hbij]
    have htot := quadraticChar_sum_zero h2
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : K)), map_one] at htot
    linarith

/-- Over any finite field of odd characteristic, `∑ t : K, χ(t (t - 1)) = -1`. -/
theorem sum_quadraticChar_t_mul_t_sub_one {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (h2 : ringChar K ≠ 2) :
    ∑ t : K, quadraticChar K (t * (t - 1)) = -1 := by
  have h := sum_quadraticChar_mul_sub_eq h2 (0 : K) 1
  rw [ite_eq_right zero_ne_one] at h
  have hrew : ∀ t : K, (0 - t) * (1 - t) = t * (t - 1) := fun t => by ring
  simpa only [hrew] using h

/-- Over any finite field of odd characteristic, `∑ t : K, χ(t² (t - 1)) = -χ(-1)`. -/
theorem sum_quadraticChar_t_sq_mul_t_sub_one {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (h2 : ringChar K ≠ 2) :
    ∑ t : K, quadraticChar K (t ^ 2 * (t - 1)) = -quadraticChar K (-1) := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : K))]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul,
    quadraticChar_zero, zero_add]
  have hterm : ∀ t ∈ Finset.univ.erase (0 : K),
      quadraticChar K (t ^ 2 * (t - 1)) = quadraticChar K (t - 1) := by
    intro t ht
    rw [map_mul, quadraticChar_sq_one' (Finset.mem_erase.mp ht).1, one_mul]
  rw [Finset.sum_congr rfl hterm]
  have htot : ∑ t : K, quadraticChar K (t - 1) = 0 := by
    have hshift : ∑ t : K, quadraticChar K (t - 1) = ∑ y : K, quadraticChar K y :=
      Equiv.sum_comp (Equiv.subRight (1 : K)) (fun y => quadraticChar K y)
    rw [hshift, quadraticChar_sum_zero h2]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : K)), zero_sub] at htot
  linarith

/-- Over any finite field of odd characteristic, `∑ t : K, χ(t (t - 1)²) = -1`. -/
theorem sum_quadraticChar_t_mul_t_sub_one_sq {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (h2 : ringChar K ≠ 2) :
    ∑ t : K, quadraticChar K (t * (t - 1) ^ 2) = -1 := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : K))]
  simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
    quadraticChar_zero, zero_add]
  have hterm : ∀ t ∈ Finset.univ.erase (1 : K),
      quadraticChar K (t * (t - 1) ^ 2) = quadraticChar K t := by
    intro t ht
    have ht1 : t - 1 ≠ 0 := sub_ne_zero.mpr (Finset.mem_erase.mp ht).1
    rw [map_mul, quadraticChar_sq_one' ht1, mul_one]
  rw [Finset.sum_congr rfl hterm]
  have htot := quadraticChar_sum_zero h2
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : K)), map_one] at htot
  linarith

private lemma filter_ne_zero_ne_one_eq_erase {K : Type*} [Field K] [Fintype K] [DecidableEq K] :
    Finset.univ.filter (fun x : K => x ≠ 0 ∧ x ≠ 1) =
      (Finset.univ.erase (0 : K)).erase 1 := by
  ext x
  simp [and_comm]

private lemma sum_sq_quadraticChar_t_mul_t_sub_one {K : Type*} [Field K] [Fintype K]
    [DecidableEq K] :
    ∑ t : K, quadraticChar K (t * (t - 1)) ^ 2 = (Fintype.card K : ℤ) - 2 := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : K)),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨one_ne_zero, Finset.mem_univ (1 : K)⟩)]
  simp only [zero_mul, quadraticChar_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    sub_self, mul_zero, zero_add]
  have hterm : ∀ t ∈ (Finset.univ.erase (0 : K)).erase 1,
      quadraticChar K (t * (t - 1)) ^ 2 = 1 := by
    intro t ht
    have ht1 : t ≠ 1 := (Finset.mem_erase.mp ht).1
    have ht0 : t ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp ht).2).1
    exact quadraticChar_sq_one (mul_ne_zero ht0 (sub_ne_zero.mpr ht1))
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul, mul_one,
    Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨one_ne_zero, Finset.mem_univ (1 : K)⟩),
    Finset.card_erase_of_mem (Finset.mem_univ (0 : K)), Finset.card_univ]
  have h2 : 2 ≤ Fintype.card K := Fintype.one_lt_card
  have hcard : Fintype.card K - 1 - 1 = Fintype.card K - 2 := by omega
  rw [hcard, Nat.cast_sub h2, Nat.cast_ofNat]

/-- Exact elementary second moment of the Legendre character sum over any finite field `K` of odd
characteristic: `∑_{l ≠ 0, 1} S(l)² = |K|² - 2 |K| - 3`. -/
theorem sum_sq_legendreTraceSum_punctured {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (h2 : ringChar K ≠ 2) :
    ∑ l ∈ Finset.univ.filter (fun x : K => x ≠ 0 ∧ x ≠ 1),
        legendreTraceSum K l ^ 2 =
      (Fintype.card K : ℤ) ^ 2 - 2 * (Fintype.card K : ℤ) - 3 := by
  let P : Finset K := Finset.univ.filter (fun x : K => x ≠ 0 ∧ x ≠ 1)
  let q : ℤ := (Fintype.card K : ℤ)
  change ∑ l ∈ P, legendreTraceSum K l ^ 2 = q ^ 2 - 2 * q - 3
  have hexpand : ∀ l : K, legendreTraceSum K l ^ 2 =
      ∑ t : K, ∑ s : K,
        quadraticChar K (t * (t - 1)) * quadraticChar K (s * (s - 1)) *
          quadraticChar K ((t - l) * (s - l)) := by
    intro l
    rw [legendreTraceSum, pow_two, Finset.sum_mul]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [map_mul (quadraticChar K) (t * (t - 1)) (t - l),
      map_mul (quadraticChar K) (s * (s - 1)) (s - l),
      map_mul (quadraticChar K) (t - l) (s - l)]
    ring
  have hswap : ∑ l ∈ P, legendreTraceSum K l ^ 2 =
      ∑ t : K, ∑ s : K,
        quadraticChar K (t * (t - 1)) * quadraticChar K (s * (s - 1)) *
          ∑ l ∈ P, quadraticChar K ((t - l) * (s - l)) := by
    simp_rw [hexpand]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← Finset.mul_sum]
  have hinner : ∀ t s : K,
      ∑ l ∈ P, quadraticChar K ((t - l) * (s - l)) =
        (if t = s then q else 0) - 1 - quadraticChar K (t * s) -
          quadraticChar K ((t - 1) * (s - 1)) := by
    intro t s
    have hfull := sum_quadraticChar_mul_sub_eq h2 t s
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : K)),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨one_ne_zero, Finset.mem_univ (1 : K)⟩),
      ← filter_ne_zero_ne_one_eq_erase] at hfull
    simp only [sub_zero] at hfull
    change quadraticChar K (t * s) +
      (quadraticChar K ((t - 1) * (s - 1)) +
        ∑ l ∈ P, quadraticChar K ((t - l) * (s - l))) =
      if t = s then q - 1 else -1 at hfull
    by_cases hts : t = s
    · rw [ite_eq_left hts] at hfull ⊢
      linarith
    · rw [ite_eq_right hts] at hfull ⊢
      linarith
  rw [hswap]
  have hsplit : ∀ t s : K,
      quadraticChar K (t * (t - 1)) * quadraticChar K (s * (s - 1)) *
          (∑ l ∈ P, quadraticChar K ((t - l) * (s - l))) =
        quadraticChar K (t * (t - 1)) * quadraticChar K (s * (s - 1)) * (if t = s then q else 0) -
          quadraticChar K (t * (t - 1)) * quadraticChar K (s * (s - 1)) -
          quadraticChar K (t * (t - 1)) * quadraticChar K (s * (s - 1)) * quadraticChar K (t * s) -
          quadraticChar K (t * (t - 1)) * quadraticChar K (s * (s - 1)) *
            quadraticChar K ((t - 1) * (s - 1)) := fun t s => by
    rw [hinner]
    ring
  simp_rw [hsplit, Finset.sum_sub_distrib]
  have hpiece1 : ∑ t : K, ∑ s : K,
      quadraticChar K (t * (t - 1)) * quadraticChar K (s * (s - 1)) *
        (if t = s then q else 0) = (q - 2) * q := by
    have hdiag : ∀ t : K,
        (∑ s : K, quadraticChar K (t * (t - 1)) * quadraticChar K (s * (s - 1)) *
          (if t = s then q else 0)) = quadraticChar K (t * (t - 1)) ^ 2 * q := by
      intro t
      rw [Finset.sum_eq_single t]
      · simp [pow_two]
      · intro s _ hst
        simp [Ne.symm hst]
      · intro ht
        exact absurd (Finset.mem_univ t) ht
    simp_rw [hdiag, ← Finset.sum_mul, sum_sq_quadraticChar_t_mul_t_sub_one]
    rfl
  have hpiece2 : ∑ t : K, ∑ s : K,
      quadraticChar K (t * (t - 1)) * quadraticChar K (s * (s - 1)) = 1 := by
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul, sum_quadraticChar_t_mul_t_sub_one h2]
    ring
  have hpiece3 : ∑ t : K, ∑ s : K,
      quadraticChar K (t * (t - 1)) * quadraticChar K (s * (s - 1)) *
        quadraticChar K (t * s) = 1 := by
    have hterm : ∀ t s : K,
        quadraticChar K (t * (t - 1)) * quadraticChar K (s * (s - 1)) *
          quadraticChar K (t * s) =
          quadraticChar K (t ^ 2 * (t - 1)) * quadraticChar K (s ^ 2 * (s - 1)) := by
      intro t s
      rw [map_mul (quadraticChar K) t s,
        show quadraticChar K (t * (t - 1)) * quadraticChar K (s * (s - 1)) *
            (quadraticChar K t * quadraticChar K s) =
          (quadraticChar K t * quadraticChar K (t * (t - 1))) *
            (quadraticChar K s * quadraticChar K (s * (s - 1))) by ring,
        ← map_mul, ← map_mul,
        show t * (t * (t - 1)) = t ^ 2 * (t - 1) by ring,
        show s * (s * (s - 1)) = s ^ 2 * (s - 1) by ring]
    simp_rw [hterm, ← Finset.mul_sum, ← Finset.sum_mul,
      sum_quadraticChar_t_sq_mul_t_sub_one h2]
    have hneg : quadraticChar K (-1) ^ 2 = 1 :=
      quadraticChar_sq_one (neg_ne_zero.mpr one_ne_zero)
    linarith [show (-quadraticChar K (-1)) * (-quadraticChar K (-1)) =
      quadraticChar K (-1) ^ 2 by ring]
  have hpiece4 : ∑ t : K, ∑ s : K,
      quadraticChar K (t * (t - 1)) * quadraticChar K (s * (s - 1)) *
        quadraticChar K ((t - 1) * (s - 1)) = 1 := by
    have hterm : ∀ t s : K,
        quadraticChar K (t * (t - 1)) * quadraticChar K (s * (s - 1)) *
          quadraticChar K ((t - 1) * (s - 1)) =
          quadraticChar K (t * (t - 1) ^ 2) * quadraticChar K (s * (s - 1) ^ 2) := by
      intro t s
      rw [map_mul (quadraticChar K) (t - 1) (s - 1),
        show quadraticChar K (t * (t - 1)) * quadraticChar K (s * (s - 1)) *
            (quadraticChar K (t - 1) * quadraticChar K (s - 1)) =
          (quadraticChar K (t * (t - 1)) * quadraticChar K (t - 1)) *
            (quadraticChar K (s * (s - 1)) * quadraticChar K (s - 1)) by ring,
        ← map_mul, ← map_mul,
        show t * (t - 1) * (t - 1) = t * (t - 1) ^ 2 by ring,
        show s * (s - 1) * (s - 1) = s * (s - 1) ^ 2 by ring]
    simp_rw [hterm, ← Finset.mul_sum, ← Finset.sum_mul,
      sum_quadraticChar_t_mul_t_sub_one_sq h2]
    ring
  rw [hpiece1, hpiece2, hpiece3, hpiece4]
  ring

/-- Odd-cardinality version of `sum_sq_legendreTraceSum_punctured`. -/
theorem sum_sq_legendreTraceSum_punctured_of_card_mod_two
    {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (hq : Fintype.card K % 2 = 1) :
    ∑ l ∈ Finset.univ.filter (fun x : K => x ≠ 0 ∧ x ≠ 1),
        legendreTraceSum K l ^ 2 =
      (Fintype.card K : ℤ) ^ 2 - 2 * (Fintype.card K : ℤ) - 3 :=
  sum_sq_legendreTraceSum_punctured (ringChar_ne_two_of_card_mod_two hq)

/-- Quantitative normalization of the Legendre second moment over any odd-characteristic finite
field `K`: `|(∑_{l ≠ 0, 1} S(l)²) / |K|² - 1| ≤ 3 / |K|`. -/
theorem abs_avg_sq_legendreTraceSum_sub_one_le {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (h2 : ringChar K ≠ 2) :
    |(∑ l ∈ Finset.univ.filter (fun x : K => x ≠ 0 ∧ x ≠ 1),
        (legendreTraceSum K l : ℝ) ^ 2) / (Fintype.card K : ℝ) ^ 2 - 1| ≤
      3 / (Fintype.card K : ℝ) := by
  have hq3_nat : 3 ≤ Fintype.card K := three_le_card_of_ringChar_ne_two h2
  have hq3 : (3 : ℝ) ≤ (Fintype.card K : ℝ) := by exact_mod_cast hq3_nat
  have hq_pos : (0 : ℝ) < (Fintype.card K : ℝ) := by linarith
  have hsumR := congrArg (Int.cast (R := ℝ)) (sum_sq_legendreTraceSum_punctured h2)
  push_cast at hsumR
  rw [hsumR]
  set q : ℝ := (Fintype.card K : ℝ)
  have hdiff : (q ^ 2 - 2 * q - 3) / q ^ 2 - 1 = -((2 * q + 3) / q ^ 2) := by
    field_simp [hq_pos.ne']
    ring
  rw [hdiff, abs_neg, abs_of_nonneg (by positivity), div_le_div_iff₀ (pow_pos hq_pos 2) hq_pos]
  nlinarith

/-- Odd-cardinality version of `abs_avg_sq_legendreTraceSum_sub_one_le`. -/
theorem abs_avg_sq_legendreTraceSum_sub_one_le_of_card_mod_two
    {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (hq : Fintype.card K % 2 = 1) :
    |(∑ l ∈ Finset.univ.filter (fun x : K => x ≠ 0 ∧ x ≠ 1),
        (legendreTraceSum K l : ℝ) ^ 2) / (Fintype.card K : ℝ) ^ 2 - 1| ≤
      3 / (Fintype.card K : ℝ) :=
  abs_avg_sq_legendreTraceSum_sub_one_le (ringChar_ne_two_of_card_mod_two hq)

end ElementarySecondMoment

/-! ## Section 2: 2-dimensional Frobenius-square line stabilization -/

section TwoDimStabilization

private lemma submodule_map_mul {E V : Type*} [Field E] [AddCommGroup V] [Module E V]
    (e₁ e₂ : V ≃ₗ[E] V) (L : Submodule E V) :
    L.map ((e₁ * e₂ : V ≃ₗ[E] V) : V →ₗ[E] V) =
      (L.map (e₂ : V →ₗ[E] V)).map (e₁ : V →ₗ[E] V) := by
  rw [LinearEquiv.coe_toLinearMap_mul, Module.End.mul_eq_comp, Submodule.map_comp]

private lemma submodule_map_inv_map {E V : Type*} [Field E] [AddCommGroup V] [Module E V]
    (e : V ≃ₗ[E] V) (L : Submodule E V) :
    (L.map (e : V →ₗ[E] V)).map ((e⁻¹ : V ≃ₗ[E] V) : V →ₗ[E] V) = L := by
  rw [← submodule_map_mul, inv_mul_cancel, LinearEquiv.coe_toLinearMap_one, Submodule.map_id]

private lemma exists_span_eq_of_finrank_eq_one {E V : Type*} [Field E] [AddCommGroup V]
    [Module E V] {L : Submodule E V} (hL : Module.finrank E L = 1) :
    ∃ v : V, v ≠ 0 ∧ Submodule.span E {v} = L := by
  have : FiniteDimensional E L :=
    Module.finite_of_rank_eq_one (Module.rank_eq_one_iff_finrank_eq_one.mpr hL)
  have hne : L ≠ ⊥ := by
    intro hbot
    rw [← Submodule.finrank_eq_zero] at hbot
    omega
  obtain ⟨v, hvL, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have hle : Submodule.span E {v} ≤ L := Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hvL)
  exact ⟨v, hv0, Submodule.eq_of_le_of_finrank_eq hle (by rw [finrank_span_singleton hv0, hL])⟩

/-- If an automorphism `g` of a 2-dimensional vector space `V` stabilizes three pairwise distinct
1-dimensional subspaces, then `g` acts as a scalar on `V`. -/
theorem linearEquiv_isScalar_of_three_invariant_lines
    {E V : Type*} [Field E] [AddCommGroup V] [Module E V]
    (hdim : Module.finrank E V = 2) (g : V ≃ₗ[E] V)
    {L₁ L₂ L₃ : Submodule E V}
    (hL₁ : Module.finrank E L₁ = 1)
    (hL₂ : Module.finrank E L₂ = 1)
    (hL₃ : Module.finrank E L₃ = 1)
    (h12 : L₁ ≠ L₂) (h13 : L₁ ≠ L₃) (h23 : L₂ ≠ L₃)
    (hinv₁ : L₁.map (g : V →ₗ[E] V) ≤ L₁)
    (hinv₂ : L₂.map (g : V →ₗ[E] V) ≤ L₂)
    (hinv₃ : L₃.map (g : V →ₗ[E] V) ≤ L₃) :
    ∃ c : E, ∀ v : V, g v = c • v := by
  have : FiniteDimensional E V := .of_finrank_pos (by omega)
  obtain ⟨v₁, hv₁, hspan₁⟩ := exists_span_eq_of_finrank_eq_one hL₁
  obtain ⟨v₂, hv₂, hspan₂⟩ := exists_span_eq_of_finrank_eq_one hL₂
  obtain ⟨v₃, _, hspan₃⟩ := exists_span_eq_of_finrank_eq_one hL₃
  have hv₁_mem : v₁ ∈ L₁ := hspan₁ ▸ Submodule.subset_span (Set.mem_singleton v₁)
  have hv₂_mem : v₂ ∈ L₂ := hspan₂ ▸ Submodule.subset_span (Set.mem_singleton v₂)
  have hv₃_mem : v₃ ∈ L₃ := hspan₃ ▸ Submodule.subset_span (Set.mem_singleton v₃)
  have hgv₁_mem : g v₁ ∈ Submodule.span E {v₁} :=
    hspan₁.symm ▸ hinv₁ (Submodule.mem_map_of_mem hv₁_mem)
  have hgv₂_mem : g v₂ ∈ Submodule.span E {v₂} :=
    hspan₂.symm ▸ hinv₂ (Submodule.mem_map_of_mem hv₂_mem)
  have hgv₃_mem : g v₃ ∈ Submodule.span E {v₃} :=
    hspan₃.symm ▸ hinv₃ (Submodule.mem_map_of_mem hv₃_mem)
  obtain ⟨c₁, hc₁⟩ := Submodule.mem_span_singleton.mp hgv₁_mem
  obtain ⟨c₂, hc₂⟩ := Submodule.mem_span_singleton.mp hgv₂_mem
  obtain ⟨c₃, hc₃⟩ := Submodule.mem_span_singleton.mp hgv₃_mem
  have hdisj : Disjoint L₁ L₂ := by
    rw [disjoint_iff, Submodule.eq_bot_iff]
    intro w hw
    by_contra hw0
    have hw₁ : Submodule.span E {w} = L₁ :=
      Submodule.eq_of_le_of_finrank_eq
        (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hw.1))
        (by rw [finrank_span_singleton hw0, hL₁])
    have hw₂ : Submodule.span E {w} = L₂ :=
      Submodule.eq_of_le_of_finrank_eq
        (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hw.2))
        (by rw [finrank_span_singleton hw0, hL₂])
    exact h12 (hw₁.symm.trans hw₂)
  have hsup : L₁ ⊔ L₂ = ⊤ := Submodule.eq_top_of_disjoint L₁ L₂ (by omega) hdisj
  have hdecomp : ∀ w : V, ∃ a b : E, a • v₁ + b • v₂ = w := by
    intro w
    have hw : w ∈ L₁ ⊔ L₂ := hsup.symm ▸ Submodule.mem_top
    obtain ⟨x, hx, y, hy, hxy⟩ := Submodule.mem_sup.mp hw
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp (hspan₁.symm ▸ hx)
    obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp (hspan₂.symm ▸ hy)
    exact ⟨a, b, hxy⟩
  have huniq : ∀ a b : E, a • v₁ + b • v₂ = 0 → a = 0 ∧ b = 0 := by
    intro a b hab
    have hmem1 : a • v₁ ∈ L₁ := L₁.smul_mem a hv₁_mem
    have hmem2 : a • v₁ ∈ L₂ := by
      have heq : a • v₁ = (-b) • v₂ := by
        rw [neg_smul]
        exact eq_neg_of_add_eq_zero_left hab
      rw [heq]
      exact L₂.smul_mem (-b) hv₂_mem
    have hbot : a • v₁ = 0 := by
      have hinf : a • v₁ ∈ L₁ ⊓ L₂ := ⟨hmem1, hmem2⟩
      rwa [hdisj.eq_bot, Submodule.mem_bot] at hinf
    have ha0 : a = 0 := (smul_eq_zero.mp hbot).resolve_right hv₁
    have hb_smul : b • v₂ = 0 := by simpa [ha0] using hab
    have hb0 : b = 0 := (smul_eq_zero.mp hb_smul).resolve_right hv₂
    exact ⟨ha0, hb0⟩
  obtain ⟨a, b, hab⟩ := hdecomp v₃
  have ha_ne : a ≠ 0 := by
    intro ha0
    have hv₃_in : v₃ ∈ L₂ := by
      rw [← hab, ha0, zero_smul, zero_add]
      exact L₂.smul_mem b hv₂_mem
    have hL₃_eq : L₃ = L₂ :=
      Submodule.eq_of_le_of_finrank_eq
        (hspan₃ ▸ Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hv₃_in)) (by rw [hL₃, hL₂])
    exact h23 hL₃_eq.symm
  have hb_ne : b ≠ 0 := by
    intro hb0
    have hv₃_in : v₃ ∈ L₁ := by
      rw [← hab, hb0, zero_smul, add_zero]
      exact L₁.smul_mem a hv₁_mem
    have hL₃_eq : L₃ = L₁ :=
      Submodule.eq_of_le_of_finrank_eq
        (hspan₃ ▸ Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hv₃_in)) (by rw [hL₃, hL₁])
    exact h13 hL₃_eq.symm
  have hrel : ((c₃ - c₁) * a) • v₁ + ((c₃ - c₂) * b) • v₂ = 0 := by
    have h1 : g v₃ = (a * c₁) • v₁ + (b * c₂) • v₂ := by
      rw [← hab, map_add, map_smul, map_smul, ← hc₁, ← hc₂, smul_smul, smul_smul]
    have h2 : g v₃ = (c₃ * a) • v₁ + (c₃ * b) • v₂ := by
      rw [← hc₃, ← hab, smul_add, smul_smul, smul_smul]
    have hdiff : ((c₃ * a) • v₁ + (c₃ * b) • v₂) - ((a * c₁) • v₁ + (b * c₂) • v₂) = 0 :=
      sub_eq_zero.mpr (h2.symm.trans h1)
    have hrew : ((c₃ * a) • v₁ + (c₃ * b) • v₂) - ((a * c₁) • v₁ + (b * c₂) • v₂) =
        ((c₃ - c₁) * a) • v₁ + ((c₃ - c₂) * b) • v₂ := by
      rw [sub_mul, sub_mul, sub_smul, sub_smul, mul_comm c₁ a, mul_comm c₂ b]
      abel
    rwa [← hrew]
  obtain ⟨hca, hcb⟩ := huniq _ _ hrel
  have hc₁_eq : c₁ = c₃ := (sub_eq_zero.mp ((mul_eq_zero.mp hca).resolve_right ha_ne)).symm
  have hc₂_eq : c₂ = c₃ := (sub_eq_zero.mp ((mul_eq_zero.mp hcb).resolve_right hb_ne)).symm
  refine ⟨c₃, fun w => ?_⟩
  obtain ⟨x, y, rfl⟩ := hdecomp w
  rw [map_add, map_smul, map_smul, ← hc₁, ← hc₂, hc₁_eq, hc₂_eq, smul_add, smul_smul, smul_smul,
    smul_smul, smul_smul, mul_comm x c₃, mul_comm y c₃]

/-- Over an algebraically closed field `E`, if a 2-dimensional space `V` has a `G`-invariant line
`L₀` and `F ∈ GL(V)` maps every `G`-invariant line to a `G`-invariant line, then `V` has a line
invariant under both `G` and `F²`. -/
theorem exists_frobSq_invariant_line_of_reducible_of_maps
    {E V : Type*} [Field E] [IsAlgClosed E] [AddCommGroup V] [Module E V]
    (hdim : Module.finrank E V = 2)
    (G : Subgroup (V ≃ₗ[E] V))
    (F : V ≃ₗ[E] V)
    (hF : ∀ L : Submodule E V, Module.finrank E L = 1 →
      (∀ g ∈ G, L.map (g : V →ₗ[E] V) = L) →
      ∀ g ∈ G, (L.map (F : V →ₗ[E] V)).map (g : V →ₗ[E] V) = L.map (F : V →ₗ[E] V))
    (L₀ : Submodule E V) (hL₀_dim : Module.finrank E L₀ = 1)
    (hL₀_inv : ∀ g ∈ G, L₀.map (g : V →ₗ[E] V) = L₀) :
    ∃ L : Submodule E V, Module.finrank E L = 1 ∧
      (∀ g ∈ G, L.map (g : V →ₗ[E] V) = L) ∧
      L.map ((F ^ 2 : V ≃ₗ[E] V) : V →ₗ[E] V) = L := by
  let L₁ : Submodule E V := L₀.map (F : V →ₗ[E] V)
  let L₂ : Submodule E V := L₁.map (F : V →ₗ[E] V)
  have hL₁_dim : Module.finrank E L₁ = 1 := by
    rw [LinearEquiv.finrank_map_eq, hL₀_dim]
  have hL₁_inv : ∀ g ∈ G, L₁.map (g : V →ₗ[E] V) = L₁ := hF L₀ hL₀_dim hL₀_inv
  have hL₂_dim : Module.finrank E L₂ = 1 := by
    rw [LinearEquiv.finrank_map_eq, hL₁_dim]
  have hL₂_inv : ∀ g ∈ G, L₂.map (g : V →ₗ[E] V) = L₂ := hF L₁ hL₁_dim hL₁_inv
  have hL₂_eq : L₀.map ((F ^ 2 : V ≃ₗ[E] V) : V →ₗ[E] V) = L₂ := by
    rw [pow_two, submodule_map_mul]
  by_cases h10 : L₁ = L₀
  · refine ⟨L₀, hL₀_dim, hL₀_inv, ?_⟩
    rw [hL₂_eq]
    change L₁.map (F : V →ₗ[E] V) = L₀
    rw [h10]
    exact h10
  · by_cases h20 : L₂ = L₀
    · exact ⟨L₀, hL₀_dim, hL₀_inv, hL₂_eq.trans h20⟩
    · have h21 : L₂ ≠ L₁ := by
        intro heq
        have hinj : L₁ = L₀ := by
          have h := congrArg
            (fun M : Submodule E V => M.map ((F⁻¹ : V ≃ₗ[E] V) : V →ₗ[E] V)) heq
          simpa only [L₁, L₂, submodule_map_inv_map] using h
        exact h10 hinj
      have hscalar : ∀ g ∈ G, ∃ c : E, ∀ v : V, g v = c • v := fun g hg =>
        linearEquiv_isScalar_of_three_invariant_lines hdim g hL₀_dim hL₁_dim hL₂_dim
          (Ne.symm h10) (Ne.symm h20) (Ne.symm h21)
          (hL₀_inv g hg).le (hL₁_inv g hg).le (hL₂_inv g hg).le
      have : FiniteDimensional E V := .of_finrank_pos (by omega)
      have : Nontrivial V := (Module.finrank_pos_iff (R := E)).mp (by omega)
      obtain ⟨μ, hμ⟩ := Module.End.exists_eigenvalue (F : V →ₗ[E] V)
      obtain ⟨v, hv_mem, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hμ
      have hFv : (F : V →ₗ[E] V) v = μ • v := Module.End.mem_eigenspace_iff.mp hv_mem
      let L : Submodule E V := Submodule.span E {v}
      have hL_dim : Module.finrank E L = 1 := finrank_span_singleton hv0
      have hL_inv : ∀ g ∈ G, L.map (g : V →ₗ[E] V) = L := by
        intro g hg
        obtain ⟨c, hc⟩ := hscalar g hg
        have hle : L.map (g : V →ₗ[E] V) ≤ L := by
          rw [Submodule.map_le_iff_le_comap, Submodule.span_le, Set.singleton_subset_iff,
            SetLike.mem_coe, Submodule.mem_comap]
          change g v ∈ L
          rw [hc v]
          exact Submodule.smul_mem L c (Submodule.subset_span (Set.mem_singleton v))
        exact Submodule.eq_of_le_of_finrank_eq hle (LinearEquiv.finrank_map_eq g L)
      have hL_F : L.map (F : V →ₗ[E] V) = L := by
        have hle : L.map (F : V →ₗ[E] V) ≤ L := by
          rw [Submodule.map_le_iff_le_comap, Submodule.span_le, Set.singleton_subset_iff,
            SetLike.mem_coe, Submodule.mem_comap, hFv]
          exact Submodule.smul_mem L μ (Submodule.subset_span (Set.mem_singleton v))
        exact Submodule.eq_of_le_of_finrank_eq hle (LinearEquiv.finrank_map_eq F L)
      refine ⟨L, hL_dim, hL_inv, ?_⟩
      rw [pow_two, submodule_map_mul, hL_F, hL_F]

/-- Over an algebraically closed field `E`, if a subgroup `G ≤ GL(V)` on a 2-dimensional space `V`
is normalized by `F ∈ GL(V)` (`∀ g ∈ G, F⁻¹ * g * F ∈ G`) and stabilizes a 1-dimensional subspace
`L₀`, then `V` admits a 1-dimensional subspace invariant under both `G` and `F²`. -/
theorem exists_frobSq_invariant_line_of_reducible
    {E V : Type*} [Field E] [IsAlgClosed E] [AddCommGroup V] [Module E V]
    (hdim : Module.finrank E V = 2)
    (G : Subgroup (V ≃ₗ[E] V))
    (F : V ≃ₗ[E] V)
    (hnorm : ∀ g ∈ G, F⁻¹ * g * F ∈ G)
    (L₀ : Submodule E V) (hL₀_dim : Module.finrank E L₀ = 1)
    (hL₀_inv : ∀ g ∈ G, L₀.map (g : V →ₗ[E] V) = L₀) :
    ∃ L : Submodule E V, Module.finrank E L = 1 ∧
      (∀ g ∈ G, L.map (g : V →ₗ[E] V) = L) ∧
      L.map ((F ^ 2 : V ≃ₗ[E] V) : V →ₗ[E] V) = L := by
  refine exists_frobSq_invariant_line_of_reducible_of_maps hdim G F ?_ L₀ hL₀_dim hL₀_inv
  intro L _ hL_inv g hg
  have hconj : g * F = F * (F⁻¹ * g * F) := by simp [mul_assoc]
  rw [← submodule_map_mul, hconj, submodule_map_mul, hL_inv (F⁻¹ * g * F) (hnorm g hg)]

end TwoDimStabilization

/-! ## Section 3: Dirichlet simultaneous approximation on the unit circle -/

section DirichletUnitCircle

/-- Elementary Dirichlet simultaneous approximation on `(S¹)^m`: given unit complex numbers
`μ : Fin m → ℂ`, any `ε > 0`, and any lower bound `N : ℕ`, there exists `n ≥ N` such that
`∑ i, Re(μ i ^ n) ≥ m - ε`. -/
theorem exists_large_pow_re_sum_ge (m : ℕ) (μ : Fin m → ℂ) (hμ : ∀ i, ‖μ i‖ = 1)
    {ε : ℝ} (hε : 0 < ε) (N : ℕ) :
    ∃ n : ℕ, N ≤ n ∧ (m : ℝ) - ε ≤ ∑ i : Fin m, (μ i ^ n).re := by
  rcases Nat.eq_zero_or_pos m with rfl | _
  · refine ⟨N, le_rfl, ?_⟩
    simp
    linarith
  let N' : ℕ := max N 1
  have hN'_le : N ≤ N' := le_max_left N 1
  have hθ_ex : ∀ i : Fin m, ∃ θ : ℝ, Complex.exp ((θ : ℂ) * Complex.I) = μ i := fun i =>
    (Complex.norm_eq_one_iff (μ i)).mp (hμ i)
  choose θ hθ using hθ_ex
  let α : Fin m → ℝ := fun i => (N' : ℝ) * θ i / (2 * Real.pi)
  have hre : ∀ (d : ℕ) (i : Fin m),
      (μ i ^ (d * N')).re = Real.cos ((d : ℝ) * α i * (2 * Real.pi)) := by
    intro d i
    rw [← hθ i, ← Complex.exp_natCast_mul]
    have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    have hr : ((d * N' : ℕ) : ℝ) * θ i = (d : ℝ) * α i * (2 * Real.pi) := by
      simp only [α, Nat.cast_mul]
      field_simp [h2pi]
    have harg : ((d * N' : ℕ) : ℂ) * ((θ i : ℂ) * Complex.I) =
        (((d : ℝ) * α i * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by
      rw [← mul_assoc, ← Complex.ofReal_natCast, ← Complex.ofReal_mul, hr]
    rw [harg, Complex.exp_ofReal_mul_I_re]
  obtain ⟨M₀, hM₀⟩ := exists_nat_gt ((m : ℝ) * (2 * Real.pi ^ 2) / ε)
  let M : ℕ := max M₀ 1
  have hM_ge : 1 ≤ M := le_max_right M₀ 1
  have hM_ne : M ≠ 0 := by omega
  have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  have hM_one : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_ge
  have hM_gt : (m : ℝ) * (2 * Real.pi ^ 2) / ε < (M : ℝ) :=
    lt_of_lt_of_le hM₀ (by exact_mod_cast le_max_left M₀ 1)
  have hM_err : (m : ℝ) * (2 * Real.pi ^ 2 / (M : ℝ) ^ 2) ≤ ε := by
    have h1 : (M : ℝ) ≤ (M : ℝ) ^ 2 := by nlinarith
    have h2 : 2 * Real.pi ^ 2 / (M : ℝ) ^ 2 ≤ 2 * Real.pi ^ 2 / (M : ℝ) :=
      div_le_div_of_nonneg_left (by positivity) hM_pos h1
    have h3 : (m : ℝ) * (2 * Real.pi ^ 2) < (M : ℝ) * ε := (div_lt_iff₀ hε).mp hM_gt
    have h4 : (m : ℝ) * (2 * Real.pi ^ 2 / (M : ℝ)) < ε := by
      rw [← mul_div_assoc, div_lt_iff₀ hM_pos]
      linarith
    have h5 : (m : ℝ) * (2 * Real.pi ^ 2 / (M : ℝ) ^ 2) ≤
        (m : ℝ) * (2 * Real.pi ^ 2 / (M : ℝ)) :=
      mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg m)
    linarith
  let box : Fin (M ^ m + 1) → (Fin m → Fin M) := fun k i =>
    ⟨Nat.floor ((M : ℝ) * Int.fract ((k.val : ℝ) * α i)),
      (Nat.floor_lt' hM_ne).mpr (by
        have hlt : Int.fract ((k.val : ℝ) * α i) < 1 := Int.fract_lt_one _
        nlinarith)⟩
  have hcard : Fintype.card (Fin m → Fin M) < Fintype.card (Fin (M ^ m + 1)) := by
    simp [Fintype.card_fin]
  obtain ⟨k₁, k₂, hne, hbox⟩ := Fintype.exists_ne_map_eq_of_card_lt box hcard
  have hpair : ∃ a b : ℕ, a < b ∧ ∀ i : Fin m,
      Nat.floor ((M : ℝ) * Int.fract ((a : ℝ) * α i)) =
        Nat.floor ((M : ℝ) * Int.fract ((b : ℝ) * α i)) := by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
    · exact ⟨k₁.val, k₂.val, hlt, fun i => congrArg Fin.val (congrFun hbox i)⟩
    · exact ⟨k₂.val, k₁.val, hlt, fun i => (congrArg Fin.val (congrFun hbox i)).symm⟩
  obtain ⟨a, b, hab, hfl⟩ := hpair
  let d : ℕ := b - a
  have hd_pos : 1 ≤ d := by omega
  refine ⟨d * N', le_trans hN'_le (Nat.le_mul_of_pos_left N' (by omega)), ?_⟩
  have hcoord : ∀ i : Fin m, 1 - 2 * Real.pi ^ 2 / (M : ℝ) ^ 2 ≤ (μ i ^ (d * N')).re := by
    intro i
    rw [hre d i]
    set xa : ℝ := (a : ℝ) * α i
    set xb : ℝ := (b : ℝ) * α i
    set z : ℤ := ⌊xb⌋ - ⌊xa⌋
    set δ : ℝ := (Int.fract xb - Int.fract xa) * (2 * Real.pi)
    have hdiff_d : (d : ℝ) * α i = xb - xa := by
      simp only [d, xb, xa, Nat.cast_sub (le_of_lt hab)]
      ring
    have harg_eq : (d : ℝ) * α i * (2 * Real.pi) = δ + (z : ℝ) * (2 * Real.pi) := by
      have hfr : (d : ℝ) * α i - (z : ℝ) = Int.fract xb - Int.fract xa := by
        rw [hdiff_d]
        simp only [z, Int.cast_sub, Int.fract]
        ring
      simp only [δ]
      linear_combination hfr * (2 * Real.pi)
    rw [harg_eq, Real.cos_add_int_mul_two_pi]
    have ha_lo : (Nat.floor ((M : ℝ) * Int.fract xa) : ℝ) ≤ (M : ℝ) * Int.fract xa :=
      Nat.floor_le (mul_nonneg hM_pos.le (Int.fract_nonneg xa))
    have ha_hi : (M : ℝ) * Int.fract xa < (Nat.floor ((M : ℝ) * Int.fract xa) : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    have hb_lo : (Nat.floor ((M : ℝ) * Int.fract xb) : ℝ) ≤ (M : ℝ) * Int.fract xb :=
      Nat.floor_le (mul_nonneg hM_pos.le (Int.fract_nonneg xb))
    have hb_hi : (M : ℝ) * Int.fract xb < (Nat.floor ((M : ℝ) * Int.fract xb) : ℝ) + 1 :=
      Nat.lt_floor_add_one _
    have hfl_r : (Nat.floor ((M : ℝ) * Int.fract xa) : ℝ) =
        (Nat.floor ((M : ℝ) * Int.fract xb) : ℝ) := by exact_mod_cast hfl i
    have hfr_abs : |Int.fract xb - Int.fract xa| ≤ 1 / (M : ℝ) := by
      rw [abs_le]
      constructor
      · rw [← neg_div, div_le_iff₀ hM_pos]
        nlinarith
      · rw [le_div_iff₀ hM_pos]
        nlinarith
    have hδ_abs : |δ| ≤ 2 * Real.pi / (M : ℝ) := by
      have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
      calc |δ| = |Int.fract xb - Int.fract xa| * (2 * Real.pi) := by
            simp only [δ, abs_mul, abs_of_pos h2pi_pos]
        _ ≤ (1 / (M : ℝ)) * (2 * Real.pi) :=
            mul_le_mul_of_nonneg_right hfr_abs h2pi_pos.le
        _ = 2 * Real.pi / (M : ℝ) := by ring
    have hδ_sq : δ ^ 2 ≤ (2 * Real.pi / (M : ℝ)) ^ 2 := by
      rw [← sq_abs δ]
      exact pow_le_pow_left₀ (abs_nonneg δ) hδ_abs 2
    have hcos := Real.one_sub_sq_div_two_le_cos (x := δ)
    have hsq_eq : (2 * Real.pi / (M : ℝ)) ^ 2 / 2 = 2 * Real.pi ^ 2 / (M : ℝ) ^ 2 := by ring
    linarith
  have hsum : ∑ _i : Fin m, (1 - 2 * Real.pi ^ 2 / (M : ℝ) ^ 2) ≤
      ∑ i : Fin m, (μ i ^ (d * N')).re :=
    Finset.sum_le_sum fun i _ => hcoord i
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_sub,
    mul_one] at hsum
  linarith

/-- One-dimensional specialization of `exists_large_pow_re_sum_ge`. -/
theorem exists_large_pow_re_ge (ζ : ℂ) (hζ : ‖ζ‖ = 1) {ε : ℝ} (hε : 0 < ε) (N : ℕ) :
    ∃ n : ℕ, N ≤ n ∧ 1 - ε ≤ (ζ ^ n).re := by
  obtain ⟨n, hn, hsum⟩ := exists_large_pow_re_sum_ge 1 (fun _ => ζ) (fun _ => hζ) hε N
  exact ⟨n, hn, by simpa using hsum⟩

end DirichletUnitCircle

/-! ## Section 4: Rankin–Selberg second-moment contradiction engine -/

section SecondMomentContradiction

open Filter
open scoped Topology

private lemma norm_add_sq_complex (a b : ℂ) :
    ‖a + b‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 + 2 * (a * star b).re := by
  rw [Complex.sq_norm, Complex.sq_norm, Complex.sq_norm, Complex.normSq_add]
  rfl

private lemma rpow_half_sq {q : ℝ} (hq : 0 < q) (n : ℕ) :
    (q ^ ((n : ℝ) / 2)) ^ 2 = q ^ n := by
  rw [← Real.rpow_natCast (q ^ ((n : ℝ) / 2)) 2, ← Real.rpow_mul hq.le]
  have hmul : (n : ℝ) / 2 * (2 : ℕ) = (n : ℝ) := by
    push_cast
    ring
  rw [hmul, Real.rpow_natCast]

private lemma rpow_three_halves_div_pow_two_mul {q : ℝ} (hq : 0 < q) (n : ℕ) :
    q ^ (3 * (n : ℝ) / 2) / q ^ (2 * n) = (q ^ (-(1 / 2 : ℝ))) ^ n := by
  rw [← Real.rpow_natCast q (2 * n), ← Real.rpow_sub hq]
  have hexp : 3 * (n : ℝ) / 2 - ((2 * n : ℕ) : ℝ) = (-(1 / 2 : ℝ)) * (n : ℝ) := by
    push_cast
    ring
  rw [hexp, Real.rpow_mul_natCast hq.le (-(1 / 2 : ℝ)) n]

private lemma rpow_neg_half_lt_one {q : ℝ} (hq : 1 < q) :
    q ^ (-(1 / 2 : ℝ)) < 1 := by
  have hq_pos : 0 < q := by linarith
  rw [Real.rpow_def_of_pos hq_pos, ← Real.exp_zero, Real.exp_lt_exp]
  exact mul_neg_of_pos_of_neg (Real.log_pos hq) (by norm_num)

/-- If `|I n| = qⁿ - 2` for all `n ≥ 1` and `1 < q`, then `|I n| / qⁿ → 1`. -/
theorem tendsto_card_sub_two_div_pow {q : ℝ} (hq : 1 < q)
    {I : ℕ → Type*} [∀ n, Fintype (I n)]
    (hcard : ∀ n ≥ 1, (Fintype.card (I n) : ℝ) = q ^ n - 2) :
    Tendsto (fun n : ℕ => (Fintype.card (I n) : ℝ) / q ^ n) atTop (𝓝 1) := by
  have hq_pos : 0 < q := by linarith
  have hinv_lt : q⁻¹ < 1 := inv_lt_one_of_one_lt₀ hq
  have hlim : Tendsto (fun n : ℕ => (1 : ℝ) - 2 * (q⁻¹) ^ n) atTop (𝓝 1) := by
    simpa only [mul_zero, sub_zero] using
      tendsto_const_nhds.sub
        ((tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr hq_pos.le) hinv_lt).const_mul 2)
  refine hlim.congr' (eventually_atTop.mpr ⟨1, fun n hn => ?_⟩)
  dsimp only
  rw [hcard n hn, sub_div, div_self (pow_ne_zero n hq_pos.ne'), div_eq_mul_inv, inv_pow]

/-- Non-isomorphic splitting contradiction: two pure-weight trace functions `t₁, t₂` whose
second moment normalizes to `1` cannot have `O(q^(3n/2))` cross-correlation. -/
theorem not_split_of_cross_bound
    {q : ℝ} (hq : 1 < q)
    {I : ℕ → Type*} [∀ n, Fintype (I n)]
    (t₁ t₂ : ∀ n, I n → ℂ)
    (hcard : Tendsto (fun n : ℕ => (Fintype.card (I n) : ℝ) / q ^ n) atTop (𝓝 1))
    (hnorm₁ : ∀ n ≥ 1, ∀ x : I n, ‖t₁ n x‖ = q ^ ((n : ℝ) / 2))
    (hnorm₂ : ∀ n ≥ 1, ∀ x : I n, ‖t₂ n x‖ = q ^ ((n : ℝ) / 2))
    (hsum : Tendsto (fun n : ℕ =>
      (∑ x : I n, ‖t₁ n x + t₂ n x‖ ^ 2) / q ^ (2 * n)) atTop (𝓝 1))
    (hcross : ∃ C : ℝ, ∀ n ≥ 1,
      ‖∑ x : I n, t₁ n x * star (t₂ n x)‖ ≤ C * q ^ (3 * (n : ℝ) / 2)) :
    False := by
  have hq_pos : 0 < q := by linarith
  obtain ⟨C, hC⟩ := hcross
  have hr_nonneg : 0 ≤ q ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hq_pos.le _
  have hr_lt : q ^ (-(1 / 2 : ℝ)) < 1 := rpow_neg_half_lt_one hq
  have hlim_err : Tendsto (fun n : ℕ => (2 * |C|) * (q ^ (-(1 / 2 : ℝ))) ^ n) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hr_nonneg hr_lt).const_mul (2 * |C|)
  obtain ⟨N₁, hN₁⟩ :=
    eventually_atTop.mp (hcard.eventually_const_lt (by norm_num : (3 / 4 : ℝ) < 1))
  obtain ⟨N₂, hN₂⟩ :=
    eventually_atTop.mp (hsum.eventually_lt_const (by norm_num : (1 : ℝ) < 5 / 4))
  obtain ⟨N₃, hN₃⟩ :=
    eventually_atTop.mp (hlim_err.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 4))
  let n : ℕ := max (max N₁ N₂) (max N₃ 1)
  have hn1 : 1 ≤ n := le_trans (le_max_right N₃ 1) (le_max_right _ _)
  have hnN₁ : N₁ ≤ n := le_trans (le_max_left N₁ N₂) (le_max_left _ _)
  have hnN₂ : N₂ ≤ n := le_trans (le_max_right N₁ N₂) (le_max_left _ _)
  have hnN₃ : N₃ ≤ n := le_trans (le_max_left N₃ 1) (le_max_right _ _)
  have hcard_gt : (3 / 4 : ℝ) < (Fintype.card (I n) : ℝ) / q ^ n := hN₁ n hnN₁
  have hsum_lt : (∑ x : I n, ‖t₁ n x + t₂ n x‖ ^ 2) / q ^ (2 * n) < 5 / 4 := hN₂ n hnN₂
  have herr_lt : (2 * |C|) * (q ^ (-(1 / 2 : ℝ))) ^ n < 1 / 4 := hN₃ n hnN₃
  have hterm : ∀ x : I n,
      ‖t₁ n x + t₂ n x‖ ^ 2 = 2 * q ^ n + 2 * (t₁ n x * star (t₂ n x)).re := by
    intro x
    rw [norm_add_sq_complex, hnorm₁ n hn1 x, hnorm₂ n hn1 x, rpow_half_sq hq_pos n]
    ring
  have hsum_eq : ∑ x : I n, ‖t₁ n x + t₂ n x‖ ^ 2 =
      2 * (Fintype.card (I n) : ℝ) * q ^ n + 2 * (∑ x : I n, t₁ n x * star (t₂ n x)).re := by
    simp_rw [hterm]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ← Finset.mul_sum, ← Complex.re_sum]
    ring
  have hqn_ne : q ^ n ≠ 0 := pow_ne_zero n hq_pos.ne'
  have hq2n_pos : 0 < q ^ (2 * n) := pow_pos hq_pos (2 * n)
  have hq2n_eq : q ^ (2 * n) = q ^ n * q ^ n := by rw [two_mul, pow_add]
  have hdiv_eq : (∑ x : I n, ‖t₁ n x + t₂ n x‖ ^ 2) / q ^ (2 * n) =
      2 * ((Fintype.card (I n) : ℝ) / q ^ n) +
        2 * (∑ x : I n, t₁ n x * star (t₂ n x)).re / q ^ (2 * n) := by
    rw [hsum_eq, add_div, hq2n_eq]
    congr 1
    field_simp [hqn_ne]
  have hre_bound : |(∑ x : I n, t₁ n x * star (t₂ n x)).re| ≤ |C| * q ^ (3 * (n : ℝ) / 2) := by
    calc |(∑ x : I n, t₁ n x * star (t₂ n x)).re|
        ≤ ‖∑ x : I n, t₁ n x * star (t₂ n x)‖ := Complex.abs_re_le_norm _
      _ ≤ C * q ^ (3 * (n : ℝ) / 2) := hC n hn1
      _ ≤ |C| * q ^ (3 * (n : ℝ) / 2) :=
          mul_le_mul_of_nonneg_right (le_abs_self C) (Real.rpow_nonneg hq_pos.le _)
  have herr_abs : |2 * (∑ x : I n, t₁ n x * star (t₂ n x)).re / q ^ (2 * n)| ≤
      (2 * |C|) * (q ^ (-(1 / 2 : ℝ))) ^ n := by
    rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hq2n_pos,
      ← rpow_three_halves_div_pow_two_mul hq_pos n, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right
      (by linarith [mul_le_mul_of_nonneg_left hre_bound (by norm_num : (0 : ℝ) ≤ 2)]) hq2n_pos.le
  have herr_ge : -(1 / 4 : ℝ) < 2 * (∑ x : I n, t₁ n x * star (t₂ n x)).re / q ^ (2 * n) := by
    linarith [(abs_le.mp herr_abs).1]
  linarith

/-- Isomorphic / scalar-twist splitting contradiction: two pure-weight trace functions `t₁, t₂`
with `t₁ n x = ζⁿ t₂ n x` (`‖ζ‖ = 1`) cannot have second moment normalizing to `1`. -/
theorem not_split_of_scalar_ratio
    {q : ℝ} (hq : 1 < q)
    {I : ℕ → Type*} [∀ n, Fintype (I n)]
    (t₁ t₂ : ∀ n, I n → ℂ)
    (hcard : Tendsto (fun n : ℕ => (Fintype.card (I n) : ℝ) / q ^ n) atTop (𝓝 1))
    (hnorm₂ : ∀ n ≥ 1, ∀ x : I n, ‖t₂ n x‖ = q ^ ((n : ℝ) / 2))
    (hsum : Tendsto (fun n : ℕ =>
      (∑ x : I n, ‖t₁ n x + t₂ n x‖ ^ 2) / q ^ (2 * n)) atTop (𝓝 1))
    (hratio : ∃ ζ : ℂ, ‖ζ‖ = 1 ∧ ∀ n ≥ 1, ∀ x : I n, t₁ n x = ζ ^ n * t₂ n x) :
    False := by
  have hq_pos : 0 < q := by linarith
  obtain ⟨ζ, hζ, hrel⟩ := hratio
  obtain ⟨N₁, hN₁⟩ :=
    eventually_atTop.mp (hcard.eventually_const_lt (by norm_num : (2 / 3 : ℝ) < 1))
  obtain ⟨N₂, hN₂⟩ :=
    eventually_atTop.mp (hsum.eventually_lt_const (by norm_num : (1 : ℝ) < 3 / 2))
  let N : ℕ := max (max N₁ N₂) 1
  obtain ⟨n, hn, hre⟩ := exists_large_pow_re_ge ζ hζ (by norm_num : (0 : ℝ) < 1 / 2) N
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  have hnN₁ : N₁ ≤ n := le_trans (le_trans (le_max_left N₁ N₂) (le_max_left _ _)) hn
  have hnN₂ : N₂ ≤ n := le_trans (le_trans (le_max_right N₁ N₂) (le_max_left _ _)) hn
  have hcard_gt : (2 / 3 : ℝ) < (Fintype.card (I n) : ℝ) / q ^ n := hN₁ n hnN₁
  have hsum_lt : (∑ x : I n, ‖t₁ n x + t₂ n x‖ ^ 2) / q ^ (2 * n) < 3 / 2 := hN₂ n hnN₂
  have hfactor : (3 : ℝ) ≤ ‖ζ ^ n + 1‖ ^ 2 := by
    rw [norm_add_sq_complex, norm_pow, hζ, one_pow, norm_one, star_one, mul_one]
    linarith
  have hterm : ∀ x : I n, ‖t₁ n x + t₂ n x‖ ^ 2 = ‖ζ ^ n + 1‖ ^ 2 * q ^ n := by
    intro x
    have hadd : t₁ n x + t₂ n x = (ζ ^ n + 1) * t₂ n x := by
      rw [hrel n hn1 x]
      ring
    rw [hadd, norm_mul, mul_pow, hnorm₂ n hn1 x, rpow_half_sq hq_pos n]
  have hqn_ne : q ^ n ≠ 0 := pow_ne_zero n hq_pos.ne'
  have hdiv_eq : (∑ x : I n, ‖t₁ n x + t₂ n x‖ ^ 2) / q ^ (2 * n) =
      ‖ζ ^ n + 1‖ ^ 2 * ((Fintype.card (I n) : ℝ) / q ^ n) := by
    simp_rw [hterm]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, two_mul, pow_add]
    field_simp [hqn_ne]
  have hge_two : (2 : ℝ) ≤ (∑ x : I n, ‖t₁ n x + t₂ n x‖ ^ 2) / q ^ (2 * n) := by
    rw [hdiv_eq]
    nlinarith
  linarith

/-- Unified Rankin–Selberg contradiction: rules out both the cross-correlation bound case and the
scalar-twist ratio case for a pure-weight trace splitting whose second moment tends to `1`. -/
theorem not_split_of_cross_or_scalar
    {q : ℝ} (hq : 1 < q)
    {I : ℕ → Type*} [∀ n, Fintype (I n)]
    (t₁ t₂ : ∀ n, I n → ℂ)
    (hcard : Tendsto (fun n : ℕ => (Fintype.card (I n) : ℝ) / q ^ n) atTop (𝓝 1))
    (hnorm₁ : ∀ n ≥ 1, ∀ x : I n, ‖t₁ n x‖ = q ^ ((n : ℝ) / 2))
    (hnorm₂ : ∀ n ≥ 1, ∀ x : I n, ‖t₂ n x‖ = q ^ ((n : ℝ) / 2))
    (hsum : Tendsto (fun n : ℕ =>
      (∑ x : I n, ‖t₁ n x + t₂ n x‖ ^ 2) / q ^ (2 * n)) atTop (𝓝 1))
    (hcase : (∃ C : ℝ, ∀ n ≥ 1,
        ‖∑ x : I n, t₁ n x * star (t₂ n x)‖ ≤ C * q ^ (3 * (n : ℝ) / 2)) ∨
      (∃ ζ : ℂ, ‖ζ‖ = 1 ∧ ∀ n ≥ 1, ∀ x : I n, t₁ n x = ζ ^ n * t₂ n x)) :
    False := by
  rcases hcase with hcross | hratio
  · exact not_split_of_cross_bound hq t₁ t₂ hcard hnorm₁ hnorm₂ hsum hcross
  · exact not_split_of_scalar_ratio hq t₁ t₂ hcard hnorm₂ hsum hratio

/-- Specialization of `not_split_of_cross_or_scalar` to index sets of size `qⁿ - 2` with `2 < q`
(the punctured affine line `Y(𝔽_{qⁿ})`). -/
theorem not_split_traces_of_secondMoment_tendsto_one
    {q : ℝ} (hq : 2 < q)
    {I : ℕ → Type*} [∀ n, Fintype (I n)]
    (t₁ t₂ : ∀ n, I n → ℂ)
    (hcard : ∀ n ≥ 1, (Fintype.card (I n) : ℝ) = q ^ n - 2)
    (hnorm₁ : ∀ n ≥ 1, ∀ x : I n, ‖t₁ n x‖ = q ^ ((n : ℝ) / 2))
    (hnorm₂ : ∀ n ≥ 1, ∀ x : I n, ‖t₂ n x‖ = q ^ ((n : ℝ) / 2))
    (hsum : Tendsto (fun n : ℕ =>
      (∑ x : I n, ‖t₁ n x + t₂ n x‖ ^ 2) / q ^ (2 * n)) atTop (𝓝 1))
    (hcase : (∃ C : ℝ, ∀ n ≥ 1,
        ‖∑ x : I n, t₁ n x * star (t₂ n x)‖ ≤ C * q ^ (3 * (n : ℝ) / 2)) ∨
      (∃ ζ : ℂ, ‖ζ‖ = 1 ∧ ∀ n ≥ 1, ∀ x : I n, t₁ n x = ζ ^ n * t₂ n x)) :
    False :=
  not_split_of_cross_or_scalar (by linarith) t₁ t₂
    (tendsto_card_sub_two_div_pow (by linarith) hcard) hnorm₁ hnorm₂ hsum hcase

end SecondMomentContradiction

end Paley.Arithmetic.LegendreSecondMoment
