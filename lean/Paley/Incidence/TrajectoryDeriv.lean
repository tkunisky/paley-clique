/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.FieldTheory.RatFunc.Basic
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.RingTheory.Length
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Paley.Incidence.Interpolation

import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.LocalRing.Basic
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.Order
import Mathlib.RingTheory.UniqueFactorizationDomain.Basic

/-!
# Trajectory Differentiation, Local Length Bounds, and Coordinate Descent

Implements the differential and coordinate-change machinery for Theorem 1.3 (`thm:rich`):
- `trajDeriv`: fraction-free recurrence `G_0 = F`,
 `G_{j+1} = (X - c)^2 ∂_X G_j - b ∂_Y G_j - 2j (X - c) G_j`, with `degY ≤ d` and `degBC ≤ e + 2j`.
- `trajHom`: formal trajectory homomorphism `K[X, Y, b, c] →ₐ[K] A[[t]]` and the identity
 `(τ(X) - τ(c))^(2j) * (d/dt)^j (τ F) = τ (trajDeriv F j)`.
- `trajOrder_le_two_mul_degXY`: any nonzero trajectory restriction of `F` has `t`-order `≤ 2 d`.
- `length_ge_succ_of_pow_ne_zero`: local-ring length bound `r + 1 ≤ length A A` from `f^r ≠ 0`
 (`f ∈ m_A`), yielding `j - 1 ≤ λ_p` (Case 1, `eq:rich6`) and `j ≤ λ_p` (Case 2).
- `surfaceLift` and `surface_degree_bounds` (`eq:rich3`): `1 ≤ s`, `δ ≤ 2 s`, `deg_Y H ≤ δ`.
- `coordIso` and `trajHom_eq_zero_iff_coeff_mem`: `(Y, b, c) ↔ (a, w, c)` isomorphism away from
 `X - c`, giving both surface characterization and constant-curve descent from minimality.
-/

public section

namespace Paley.Incidence

section TrajDeriv

variable {K : Type*} [Field K]

/-- `Y`-degree of a polynomial in `K[X, Y, b, c]`. -/
noncomputable def degY4 (P : MvPolynomial Var4 K) : ℕ :=
  MvPolynomial.degreeOf Var4.Y P

lemma degY4_le_degXY (P : MvPolynomial Var4 K) : degY4 P ≤ degXY P := by
  classical
  rw [degY4, MvPolynomial.degreeOf_eq_sup, degXY_eq_sup]
  exact Finset.sup_mono_fun (fun m _ => Nat.le_add_left (m .Y) (m .X))

lemma degY4_zero : degY4 (0 : MvPolynomial Var4 K) = 0 := by
  simp [degY4]

lemma degY4_add_le (P Q : MvPolynomial Var4 K) : degY4 (P + Q) ≤ max (degY4 P) (degY4 Q) := by
  classical
  simp only [degY4, MvPolynomial.degreeOf_eq_sup, Finset.sup_le_iff]
  intro m hm
  rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h | h
  · exact le_trans (Finset.le_sup (f := fun f : Var4 →₀ ℕ => f .Y) h) (le_max_left _ _)
  · exact le_trans (Finset.le_sup (f := fun f : Var4 →₀ ℕ => f .Y) h) (le_max_right _ _)

lemma degY4_neg (P : MvPolynomial Var4 K) : degY4 (-P) = degY4 P := by
  simp [degY4, MvPolynomial.degreeOf_eq_sup]

lemma degY4_sub_le (P Q : MvPolynomial Var4 K) : degY4 (P - Q) ≤ max (degY4 P) (degY4 Q) := by
  rw [sub_eq_add_neg]
  simpa [degY4_neg] using degY4_add_le P (-Q)

lemma degY4_mul_le (P Q : MvPolynomial Var4 K) : degY4 (P * Q) ≤ degY4 P + degY4 Q := by
  classical
  simp only [degY4, MvPolynomial.degreeOf_eq_sup, Finset.sup_le_iff]
  intro m hm
  rcases Finset.mem_add.mp (MvPolynomial.support_mul P Q hm) with ⟨a, ha, b, hb, rfl⟩
  simp only [Finsupp.coe_add, Pi.add_apply]
  exact add_le_add (Finset.le_sup (f := fun f : Var4 →₀ ℕ => f .Y) ha)
    (Finset.le_sup (f := fun f : Var4 →₀ ℕ => f .Y) hb)

lemma degY4_pderiv_le (v : Var4) (P : MvPolynomial Var4 K) :
    degY4 (MvPolynomial.pderiv v P) ≤ degY4 P := by
  classical
  simp only [degY4, MvPolynomial.degreeOf_eq_sup, Finset.sup_le_iff]
  intro m hm
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_pderiv] at hm
  have hne : P.coeff (m + Finsupp.single v 1) ≠ 0 := by
    intro h0; simp [h0] at hm
  have hmem : m + Finsupp.single v 1 ∈ P.support := MvPolynomial.mem_support_iff.mpr hne
  have hle := Finset.le_sup (f := fun f : Var4 →₀ ℕ => f .Y) hmem
  have hmono : m .Y ≤ (m + Finsupp.single v 1 : Var4 →₀ ℕ) .Y := by simp
  exact hmono.trans hle

lemma degBC_add_le (P Q : MvPolynomial Var4 K) : degBC (P + Q) ≤ max (degBC P) (degBC Q) := by
  classical
  simp only [degBC_eq_sup, Finset.sup_le_iff]
  intro m hm
  rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h | h
  · exact le_trans (Finset.le_sup (f := fun f : Var4 →₀ ℕ => f .b + f .c) h) (le_max_left _ _)
  · exact le_trans (Finset.le_sup (f := fun f : Var4 →₀ ℕ => f .b + f .c) h) (le_max_right _ _)

lemma degBC_neg (P : MvPolynomial Var4 K) : degBC (-P) = degBC P := by
  simp [degBC_eq_sup]

lemma degBC_sub_le (P Q : MvPolynomial Var4 K) : degBC (P - Q) ≤ max (degBC P) (degBC Q) := by
  rw [sub_eq_add_neg]
  simpa [degBC_neg] using degBC_add_le P (-Q)

lemma degBC_mul_le (P Q : MvPolynomial Var4 K) : degBC (P * Q) ≤ degBC P + degBC Q := by
  classical
  simp only [degBC_eq_sup, Finset.sup_le_iff]
  intro m hm
  rcases Finset.mem_add.mp (MvPolynomial.support_mul P Q hm) with ⟨a, ha, b, hb, rfl⟩
  simp only [Finsupp.coe_add, Pi.add_apply]
  have h1 := Finset.le_sup (f := fun f : Var4 →₀ ℕ => f .b + f .c) ha
  have h2 := Finset.le_sup (f := fun f : Var4 →₀ ℕ => f .b + f .c) hb
  omega

lemma degBC_pderiv_le (v : Var4) (P : MvPolynomial Var4 K) :
    degBC (MvPolynomial.pderiv v P) ≤ degBC P := by
  classical
  simp only [degBC_eq_sup, Finset.sup_le_iff]
  intro m hm
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_pderiv] at hm
  have hne : P.coeff (m + Finsupp.single v 1) ≠ 0 := by
    intro h0; simp [h0] at hm
  have hmem : m + Finsupp.single v 1 ∈ P.support := MvPolynomial.mem_support_iff.mpr hne
  have hle := Finset.le_sup (f := fun f : Var4 →₀ ℕ => f .b + f .c) hmem
  have hb : m .b ≤ (m + Finsupp.single v 1 : Var4 →₀ ℕ) .b := by simp
  have hc : m .c ≤ (m + Finsupp.single v 1 : Var4 →₀ ℕ) .c := by simp
  omega

lemma degY4_X (v : Var4) :
    degY4 (MvPolynomial.X v : MvPolynomial Var4 K) = if v = .Y then 1 else 0 := by
  rw [degY4, MvPolynomial.degreeOf_X]
  simp [eq_comm]

lemma degBC_X (v : Var4) :
    degBC (MvPolynomial.X v : MvPolynomial Var4 K) = (if v = .b then 1 else 0) +
      (if v = .c then 1 else 0) := by
  rw [degBC_eq_sup, MvPolynomial.support_X, Finset.sup_singleton]
  simp [Finsupp.single_apply]

lemma degBC_C (a : K) : degBC (MvPolynomial.C a : MvPolynomial Var4 K) = 0 := by
  rw [degBC_eq_sup]
  by_cases h0 : a = 0
  · simp [h0]
  · simp [h0]

lemma degBC_X_sub_c_le :
    degBC (MvPolynomial.X .X - MvPolynomial.X .c : MvPolynomial Var4 K) ≤ 1 := by
  refine (degBC_sub_le _ _).trans (max_le ?_ ?_)
  · simp [degBC_X]
  · simp [degBC_X]

lemma degY4_X_sub_c : degY4 (MvPolynomial.X .X - MvPolynomial.X .c : MvPolynomial Var4 K) = 0 := by
  refine Nat.eq_zero_of_le_zero ((degY4_sub_le _ _).trans (max_le ?_ ?_))
  · simp [degY4_X]
  · simp [degY4_X]

/-- Fraction-free trajectory derivatives `trajDeriv F j = (X - c)^(2j) * 𝒟^j F` in `K[X,Y,b,c]`,
where `𝒟 = ∂_X - b / (X - c)^2 ∂_Y`. -/
noncomputable def trajDeriv (F : MvPolynomial Var4 K) : ℕ → MvPolynomial Var4 K
  | 0 => F
  | j + 1 =>
      let G := trajDeriv F j
      (MvPolynomial.X .X - MvPolynomial.X .c) ^ 2 * MvPolynomial.pderiv .X G -
        MvPolynomial.X .b * MvPolynomial.pderiv .Y G -
        MvPolynomial.C (2 * (j : K)) * (MvPolynomial.X .X - MvPolynomial.X .c) * G

lemma degY4_trajDeriv_le (F : MvPolynomial Var4 K) (j : ℕ) :
    degY4 (trajDeriv F j) ≤ degY4 F := by
  induction j with
  | zero => exact le_rfl
  | succ j ih =>
    simp only [trajDeriv]
    have hsq : degY4 ((MvPolynomial.X .X - MvPolynomial.X .c : MvPolynomial Var4 K) ^ 2) = 0 := by
      rw [sq]
      exact Nat.eq_zero_of_le_zero ((degY4_mul_le _ _).trans (by simp [degY4_X_sub_c]))
    have h1 : degY4 ((MvPolynomial.X .X - MvPolynomial.X .c) ^ 2 *
        MvPolynomial.pderiv .X (trajDeriv F j)) ≤ degY4 F := by
      have ha := degY4_mul_le ((MvPolynomial.X .X - MvPolynomial.X .c : MvPolynomial Var4 K) ^ 2)
        (MvPolynomial.pderiv .X (trajDeriv F j))
      have hp := degY4_pderiv_le (K := K) .X (trajDeriv F j)
      omega
    have hb : degY4 (MvPolynomial.X .b : MvPolynomial Var4 K) = 0 := by simp [degY4_X]
    have h2 : degY4 (MvPolynomial.X .b * MvPolynomial.pderiv .Y (trajDeriv F j)) ≤ degY4 F := by
      have ha := degY4_mul_le (MvPolynomial.X .b : MvPolynomial Var4 K)
        (MvPolynomial.pderiv .Y (trajDeriv F j))
      have hp := degY4_pderiv_le (K := K) .Y (trajDeriv F j)
      omega
    have hC : degY4 (MvPolynomial.C (2 * (j : K)) : MvPolynomial Var4 K) = 0 := by
      rw [degY4, MvPolynomial.degreeOf_C]
    have h3 : degY4 (MvPolynomial.C (2 * (j : K)) *
        (MvPolynomial.X .X - MvPolynomial.X .c) * trajDeriv F j) ≤ degY4 F := by
      have h3a : degY4 (MvPolynomial.C (2 * (j : K)) *
          (MvPolynomial.X .X - MvPolynomial.X .c)) = 0 :=
        Nat.eq_zero_of_le_zero ((degY4_mul_le _ _).trans (by rw [hC, degY4_X_sub_c]))
      have ha := degY4_mul_le
        (MvPolynomial.C (2 * (j : K)) * (MvPolynomial.X .X - MvPolynomial.X .c)) (trajDeriv F j)
      omega
    exact (degY4_sub_le _ _).trans (max_le ((degY4_sub_le _ _).trans (max_le h1 h2)) h3)

lemma degBC_trajDeriv_le (F : MvPolynomial Var4 K) (j : ℕ) :
    degBC (trajDeriv F j) ≤ degBC F + 2 * j := by
  induction j with
  | zero => simp [trajDeriv]
  | succ j ih =>
    simp only [trajDeriv]
    have hsq : degBC ((MvPolynomial.X .X - MvPolynomial.X .c : MvPolynomial Var4 K) ^ 2) ≤ 2 := by
      rw [sq]
      exact (degBC_mul_le _ _).trans (by linarith [degBC_X_sub_c_le (K := K)])
    have h1 : degBC ((MvPolynomial.X .X - MvPolynomial.X .c) ^ 2 *
        MvPolynomial.pderiv .X (trajDeriv F j)) ≤ degBC F + 2 * (j + 1) := by
      have ha := degBC_mul_le ((MvPolynomial.X .X - MvPolynomial.X .c : MvPolynomial Var4 K) ^ 2)
        (MvPolynomial.pderiv .X (trajDeriv F j))
      have hb := degBC_pderiv_le (K := K) .X (trajDeriv F j)
      omega
    have hb0 : degBC (MvPolynomial.X .b : MvPolynomial Var4 K) ≤ 1 := by simp [degBC_X]
    have h2 : degBC (MvPolynomial.X .b * MvPolynomial.pderiv .Y (trajDeriv F j)) ≤
        degBC F + 2 * (j + 1) := by
      have ha := degBC_mul_le (MvPolynomial.X .b : MvPolynomial Var4 K)
        (MvPolynomial.pderiv .Y (trajDeriv F j))
      have hb := degBC_pderiv_le (K := K) .Y (trajDeriv F j)
      omega
    have hC0 : degBC (MvPolynomial.C (2 * (j : K)) : MvPolynomial Var4 K) = 0 := degBC_C _
    have h3 : degBC (MvPolynomial.C (2 * (j : K)) *
        (MvPolynomial.X .X - MvPolynomial.X .c) * trajDeriv F j) ≤ degBC F + 2 * (j + 1) := by
      have ha := degBC_mul_le
        (MvPolynomial.C (2 * (j : K)) * (MvPolynomial.X .X - MvPolynomial.X .c))
        (trajDeriv F j)
      have hb := degBC_mul_le (MvPolynomial.C (2 * (j : K)) : MvPolynomial Var4 K)
        (MvPolynomial.X .X - MvPolynomial.X .c)
      have hc := degBC_X_sub_c_le (K := K)
      omega
    exact (degBC_sub_le _ _).trans (max_le ((degBC_sub_le _ _).trans (max_le h1 h2)) h3)

end TrajDeriv

section TrajectoryHom

variable {K : Type*} [Field K]

/-- Formal trajectory `Y(t) = y₀ + ∑_{r ≥ 1} (-1)^r b₀ u⁻¹^(r+1) t^r ∈ A[[t]]`, where `u = x₀ - c₀`
is a unit in the `K`-algebra `A`. -/
noncomputable def trajSeriesY {A : Type*} [CommRing A] (y₀ b₀ : A) (u : Aˣ) : PowerSeries A :=
  PowerSeries.mk (fun r => if r = 0 then y₀ else (-1 : A) ^ r * b₀ * (↑u⁻¹ : A) ^ (r + 1))

/-- Formal trajectory homomorphism `τ : K[X, Y, b, c] →ₐ[K] A[[t]]` at `(x₀, y₀, b₀, c₀)` with
`x₀ - c₀ = u ∈ Aˣ`. -/
noncomputable def trajHom {A : Type*} [CommRing A] [Algebra K A]
    (x₀ y₀ b₀ c₀ : A) (u : Aˣ) : MvPolynomial Var4 K →ₐ[K] PowerSeries A :=
  MvPolynomial.aeval (fun
    | Var4.X => PowerSeries.C x₀ + PowerSeries.X
    | Var4.Y => trajSeriesY y₀ b₀ u
    | Var4.b => PowerSeries.C b₀
    | Var4.c => PowerSeries.C c₀)

lemma constantCoeff_trajHom {A : Type*} [CommRing A] [Algebra K A]
    (x₀ y₀ b₀ c₀ : A) (u : Aˣ) (P : MvPolynomial Var4 K) :
    PowerSeries.constantCoeff (trajHom (K := K) x₀ y₀ b₀ c₀ u P) =
      MvPolynomial.aeval (fun | Var4.X => x₀ | Var4.Y => y₀ | Var4.b => b₀ | Var4.c => c₀) P := by
  let lhs : MvPolynomial Var4 K →+* A :=
    (PowerSeries.constantCoeff (R := A)).comp (trajHom (K := K) x₀ y₀ b₀ c₀ u).toRingHom
  let rhs : MvPolynomial Var4 K →+* A :=
    (MvPolynomial.aeval (R := K) (fun
      | Var4.X => x₀ | Var4.Y => y₀ | Var4.b => b₀ | Var4.c => c₀)).toRingHom
  have h : lhs = rhs := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [lhs, rhs, trajHom, PowerSeries.algebraMap_apply]
    · intro v
      cases v <;> simp [lhs, rhs, trajHom, trajSeriesY]
  exact congrArg (fun f : MvPolynomial Var4 K →+* A => f P) h

/-- Linear relation `(u + t) * (trajSeriesY y₀ b₀ u - y₀) = -b₀ * t * u⁻¹`. -/
lemma trajSeriesY_linear_rel {A : Type*} [CommRing A] (y₀ b₀ : A) (u : Aˣ) :
    (PowerSeries.C (u : A) + PowerSeries.X) * (trajSeriesY y₀ b₀ u - PowerSeries.C y₀) =
      -(PowerSeries.C (b₀ * (↑u⁻¹ : A)) * PowerSeries.X) := by
  ext r
  rw [add_mul, map_add, PowerSeries.coeff_C_mul]
  rcases r with _ | r
  · rw [PowerSeries.coeff_zero_X_mul, add_zero, map_sub, map_neg, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_X]
    simp [trajSeriesY]
  · rw [PowerSeries.coeff_succ_X_mul, map_neg, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_X]
    rcases r with _ | r
    · simp only [trajSeriesY, map_sub, PowerSeries.coeff_mk, Nat.succ_ne_zero,
        PowerSeries.coeff_C, sub_zero, ↓reduceIte, sub_self, add_zero, mul_one]
      have hu : (u : A) * (↑u⁻¹ : A) = 1 := u.mul_inv
      calc (u : A) * ((-1 : A) ^ 1 * b₀ * (↑u⁻¹ : A) ^ 2)
          = -(((u : A) * (↑u⁻¹ : A)) * (b₀ * (↑u⁻¹ : A))) := by ring
        _ = -(b₀ * (↑u⁻¹ : A)) := by rw [hu, one_mul]
    · have hne1 : r + 1 + 1 ≠ 1 := by omega
      simp only [trajSeriesY, map_sub, PowerSeries.coeff_mk, Nat.succ_ne_zero,
        PowerSeries.coeff_C, sub_zero, hne1, ↓reduceIte, mul_zero, neg_zero]
      have hu : (u : A) * (↑u⁻¹ : A) = 1 := u.mul_inv
      have hpow : (u : A) * (↑u⁻¹ : A) ^ (r + 3) = (↑u⁻¹ : A) ^ (r + 2) := by
        rw [show r + 3 = (r + 2) + 1 from rfl, pow_succ', ← mul_assoc, hu, one_mul]
      calc (u : A) * ((-1 : A) ^ (r + 2) * b₀ * (↑u⁻¹ : A) ^ (r + 3)) +
            (-1 : A) ^ (r + 1) * b₀ * (↑u⁻¹ : A) ^ (r + 2)
          = (-1 : A) ^ (r + 2) * b₀ * ((u : A) * (↑u⁻¹ : A) ^ (r + 3)) +
              (-1 : A) ^ (r + 1) * b₀ * (↑u⁻¹ : A) ^ (r + 2) := by ring
        _ = (-1 : A) ^ (r + 2) * b₀ * (↑u⁻¹ : A) ^ (r + 2) +
              (-1 : A) ^ (r + 1) * b₀ * (↑u⁻¹ : A) ^ (r + 2) := by rw [hpow]
        _ = ((-1 : A) ^ (r + 1) * (-1 + 1)) * b₀ * (↑u⁻¹ : A) ^ (r + 2) := by
              rw [show r + 2 = (r + 1) + 1 from rfl, pow_succ]; ring
        _ = 0 := by simp

/-- Derivative of `trajSeriesY`: `(u + t)^2 * d/dt (trajSeriesY y₀ b₀ u) = -C b₀`. -/
lemma trajSeriesY_deriv_eq {A : Type*} [CommRing A] (y₀ b₀ : A) (u : Aˣ) :
    (PowerSeries.C (u : A) + PowerSeries.X) ^ 2 * PowerSeries.derivative (trajSeriesY y₀ b₀ u) =
      -PowerSeries.C b₀ := by
  have hrel := trajSeriesY_linear_rel y₀ b₀ u
  have hd := congrArg PowerSeries.derivative hrel
  simp only [Derivation.leibniz, smul_eq_mul, map_add, map_sub, map_neg,
    PowerSeries.derivative_C, PowerSeries.derivative_X,
    zero_add, sub_zero, mul_one, mul_zero, add_zero] at hd
  have hmul := congrArg ((PowerSeries.C (u : A) + PowerSeries.X) * ·) hd
  have h1 : (PowerSeries.C (u : A) + PowerSeries.X) *
        ((PowerSeries.C (u : A) + PowerSeries.X) *
            PowerSeries.derivative (trajSeriesY y₀ b₀ u) +
          (trajSeriesY y₀ b₀ u - PowerSeries.C y₀)) =
      (PowerSeries.C (u : A) + PowerSeries.X) * (trajSeriesY y₀ b₀ u - PowerSeries.C y₀) +
        (PowerSeries.C (u : A) + PowerSeries.X) ^ 2 *
          PowerSeries.derivative (trajSeriesY y₀ b₀ u) := by
    ring
  rw [h1, hrel] at hmul
  have hC : PowerSeries.C (u : A) * PowerSeries.C (b₀ * (↑u⁻¹ : A)) = PowerSeries.C b₀ := by
    rw [← map_mul]
    congr 1
    calc (u : A) * (b₀ * (↑u⁻¹ : A)) = ((u : A) * (↑u⁻¹ : A)) * b₀ := by ring
      _ = b₀ := by rw [u.mul_inv, one_mul]
  have hrhs : (PowerSeries.C (u : A) + PowerSeries.X) * (-PowerSeries.C (b₀ * (↑u⁻¹ : A))) =
      -PowerSeries.C b₀ - PowerSeries.C (b₀ * (↑u⁻¹ : A)) * PowerSeries.X := by
    calc (PowerSeries.C (u : A) + PowerSeries.X) * (-PowerSeries.C (b₀ * (↑u⁻¹ : A)))
        = -(PowerSeries.C (u : A) * PowerSeries.C (b₀ * (↑u⁻¹ : A))) -
            PowerSeries.C (b₀ * (↑u⁻¹ : A)) * PowerSeries.X := by ring
      _ = -PowerSeries.C b₀ - PowerSeries.C (b₀ * (↑u⁻¹ : A)) * PowerSeries.X := by rw [hC]
  rw [hrhs] at hmul
  linear_combination hmul

/-- Chain rule along a formal trajectory:
`(u + t)^2 * d/dt (τ P) = τ ((X - c)^2 ∂_X P - b ∂_Y P)`. -/
lemma trajHom_chain_rule {A : Type*} [CommRing A] [Algebra K A]
    (x₀ y₀ b₀ c₀ : A) (u : Aˣ) (hu : x₀ - c₀ = u) (P : MvPolynomial Var4 K) :
    (PowerSeries.C (u : A) + PowerSeries.X) ^ 2 *
        PowerSeries.derivative (trajHom (K := K) x₀ y₀ b₀ c₀ u P) =
      trajHom (K := K) x₀ y₀ b₀ c₀ u
        ((MvPolynomial.X .X - MvPolynomial.X .c) ^ 2 * MvPolynomial.pderiv .X P -
          MvPolynomial.X .b * MvPolynomial.pderiv .Y P) := by
  set τ := trajHom (K := K) x₀ y₀ b₀ c₀ u
  have hXc : τ (MvPolynomial.X .X - MvPolynomial.X .c) =
      PowerSeries.C (u : A) + PowerSeries.X := by
    simp only [τ, trajHom, map_sub, MvPolynomial.aeval_X]
    rw [← hu, map_sub]
    ring
  induction P using MvPolynomial.induction_on with
  | C a =>
    simp [τ, trajHom, PowerSeries.algebraMap_apply]
  | add p q hp hq =>
    simp only [map_add, map_sub, mul_add] at hp hq ⊢
    linear_combination hp + hq
  | mul_X p v hp =>
    rw [map_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul, mul_add,
      mul_left_comm ((PowerSeries.C (u : A) + PowerSeries.X) ^ 2) (τ p),
      mul_left_comm ((PowerSeries.C (u : A) + PowerSeries.X) ^ 2) (τ (MvPolynomial.X v)), hp]
    simp only [Derivation.leibniz, smul_eq_mul, MvPolynomial.pderiv_X, map_sub, map_add, map_mul,
      map_pow]
    cases v
    · -- `v = .X`
      have hdx : PowerSeries.derivative (τ (MvPolynomial.X .X)) = 1 := by
        simp [τ, trajHom]
      have hXc' : τ (MvPolynomial.X .X) - τ (MvPolynomial.X .c) =
          PowerSeries.C (u : A) + PowerSeries.X := by
        simpa [map_sub] using hXc
      simp only [Pi.single_eq_same, ne_eq, reduceCtorEq, not_false_eq_true, Pi.single_eq_of_ne,
        mul_one, mul_zero, hdx, map_one, map_zero, hXc']
      ring
    · -- `v = .Y`
      have hdy : (PowerSeries.C (u : A) + PowerSeries.X) ^ 2 *
          PowerSeries.derivative (τ (MvPolynomial.X .Y)) = -PowerSeries.C b₀ := by
        simpa [τ, trajHom] using trajSeriesY_deriv_eq y₀ b₀ u
      have hb : τ (MvPolynomial.X .b) = PowerSeries.C b₀ := by simp [τ, trajHom]
      simp only [Pi.single_eq_same, ne_eq, reduceCtorEq, not_false_eq_true, Pi.single_eq_of_ne,
        mul_zero, zero_add, map_one, map_zero, hb, hdy]
      ring
    · -- `v = .b`
      have hdb : PowerSeries.derivative (τ (MvPolynomial.X .b)) = 0 := by simp [τ, trajHom]
      simp only [ne_eq, reduceCtorEq, not_false_eq_true, Pi.single_eq_of_ne,
        mul_zero, hdb, map_zero]
      ring
    · -- `v = .c`
      have hdc : PowerSeries.derivative (τ (MvPolynomial.X .c)) = 0 := by simp [τ, trajHom]
      simp only [ne_eq, reduceCtorEq, not_false_eq_true, Pi.single_eq_of_ne,
        mul_zero, hdc, map_zero]
      ring

/-- Iterated trajectory-derivative identity in `PowerSeries A`:
`(u + t)^(2j) * (d/dt)^j (τ F) = τ (trajDeriv F j)`. -/
theorem trajHom_trajDeriv {A : Type*} [CommRing A] [Algebra K A]
    (x₀ y₀ b₀ c₀ : A) (u : Aˣ) (hu : x₀ - c₀ = u) (F : MvPolynomial Var4 K) (j : ℕ) :
    (PowerSeries.C (u : A) + PowerSeries.X) ^ (2 * j) *
        ((PowerSeries.derivative (R := A))^[j] (trajHom (K := K) x₀ y₀ b₀ c₀ u F)) =
      trajHom (K := K) x₀ y₀ b₀ c₀ u (trajDeriv F j) := by
  set τ := trajHom (K := K) x₀ y₀ b₀ c₀ u
  set U : PowerSeries A := PowerSeries.C (u : A) + PowerSeries.X
  have hXc : τ (MvPolynomial.X .X - MvPolynomial.X .c) = U := by
    simp only [τ, trajHom, U, map_sub, MvPolynomial.aeval_X]
    rw [← hu, map_sub]
    ring
  have hU_deriv : PowerSeries.derivative U = 1 := by simp [U]
  induction j with
  | zero => simp [trajDeriv]
  | succ j ih =>
    have hch := trajHom_chain_rule (K := K) x₀ y₀ b₀ c₀ u hu (trajDeriv F j)
    have hstep : U ^ 2 * PowerSeries.derivative (U ^ (2 * j) *
          ((PowerSeries.derivative (R := A))^[j] (τ F))) =
        PowerSeries.C (2 * (j : A)) * U *
            (U ^ (2 * j) * ((PowerSeries.derivative (R := A))^[j] (τ F))) +
          U ^ (2 * (j + 1)) * ((PowerSeries.derivative (R := A))^[j + 1] (τ F)) := by
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, PowerSeries.derivative_pow, hU_deriv,
        mul_one, Function.iterate_succ_apply']
      rcases j with _ | j
      · simp [U]
      · have hcast : ((2 * (j + 1) : ℕ) : PowerSeries A) =
            PowerSeries.C (2 * ((j + 1 : ℕ) : A)) := by
          push_cast; simp [map_mul, map_ofNat]
        rw [hcast]
        have hpow1 : U ^ 2 * U ^ (2 * (j + 1) - 1) = U * U ^ (2 * (j + 1)) := by
          rw [← pow_add, ← pow_succ']
          congr 1; omega
        have hpow2 : U ^ 2 * U ^ (2 * (j + 1)) = U ^ (2 * (j + 1 + 1)) := by
          rw [← pow_add]; congr 1; omega
        calc U ^ 2 * (U ^ (2 * (j + 1)) *
                PowerSeries.derivative ((PowerSeries.derivative (R := A))^[j + 1] (τ F)) +
              (PowerSeries.derivative (R := A))^[j + 1] (τ F) *
                (PowerSeries.C (2 * ((j + 1 : ℕ) : A)) * U ^ (2 * (j + 1) - 1)))
            = PowerSeries.C (2 * ((j + 1 : ℕ) : A)) * (U ^ 2 * U ^ (2 * (j + 1) - 1)) *
                (PowerSeries.derivative (R := A))^[j + 1] (τ F) +
              (U ^ 2 * U ^ (2 * (j + 1))) *
                PowerSeries.derivative ((PowerSeries.derivative (R := A))^[j + 1] (τ F)) := by
                ring
          _ = PowerSeries.C (2 * ((j + 1 : ℕ) : A)) * (U * U ^ (2 * (j + 1))) *
                (PowerSeries.derivative (R := A))^[j + 1] (τ F) +
              U ^ (2 * (j + 1 + 1)) *
                PowerSeries.derivative ((PowerSeries.derivative (R := A))^[j + 1] (τ F)) := by
                rw [hpow1, hpow2]
          _ = PowerSeries.C (2 * ((j + 1 : ℕ) : A)) * U *
                (U ^ (2 * (j + 1)) * (PowerSeries.derivative (R := A))^[j + 1] (τ F)) +
              U ^ (2 * (j + 1 + 1)) *
                PowerSeries.derivative ((PowerSeries.derivative (R := A))^[j + 1] (τ F)) := by
                ring
    rw [ih] at hstep
    have hC2j : τ (MvPolynomial.C (2 * (j : K))) = PowerSeries.C (2 * (j : A)) := by
      simp [τ, trajHom, map_ofNat]
    rw [trajDeriv, map_sub, map_mul, map_mul, hXc, hC2j]
    linear_combination hch - hstep

/-- Constant coefficient of `τ (trajDeriv F j)` equals `u^(2j) * j! * coeff j (τ F)`. -/
lemma constantCoeff_trajHom_trajDeriv {A : Type*} [CommRing A] [Algebra K A]
    (x₀ y₀ b₀ c₀ : A) (u : Aˣ) (hu : x₀ - c₀ = u) (F : MvPolynomial Var4 K) (j : ℕ) :
    MvPolynomial.aeval (fun | Var4.X => x₀ | Var4.Y => y₀ | Var4.b => b₀ | Var4.c => c₀)
        (trajDeriv F j) =
      (u : A) ^ (2 * j) * ((j.factorial : A) *
        PowerSeries.coeff j (trajHom (K := K) x₀ y₀ b₀ c₀ u F)) := by
  have h := congrArg PowerSeries.constantCoeff (trajHom_trajDeriv x₀ y₀ b₀ c₀ u hu F j)
  rw [constantCoeff_trajHom, map_mul, map_pow, map_add, PowerSeries.constantCoeff_C,
    PowerSeries.constantCoeff_X, add_zero] at h
  rw [← h]
  congr 1
  -- `constantCoeff (derivative^[j] f) = j! * coeff j f`
  have hiter : ∀ (n : ℕ) (f : PowerSeries A) (m : ℕ),
      PowerSeries.coeff m ((PowerSeries.derivative (R := A))^[n] f) =
        ((Nat.descFactorial (m + n) n : ℕ) : A) * PowerSeries.coeff (m + n) f := by
    intro n
    induction n with
    | zero => intro f m; simp
    | succ n ih =>
      intro f m
      rw [Function.iterate_succ_apply', PowerSeries.coeff_derivative, ih]
      rw [show m + 1 + n = m + (n + 1) by omega]
      rw [mul_right_comm]
      congr 1
      have hdf : Nat.descFactorial (m + (n + 1)) (n + 1) =
          (m + 1) * Nat.descFactorial (m + (n + 1)) n := by
        have := Nat.descFactorial_succ (m + (n + 1)) n
        rw [show m + (n + 1) - n = m + 1 by omega] at this
        omega
      push_cast [hdf]
      ring
  have h0 := hiter j (trajHom (K := K) x₀ y₀ b₀ c₀ u F) 0
  rw [zero_add, Nat.descFactorial_self] at h0
  simpa [PowerSeries.coeff_zero_eq_constantCoeff] using h0

/-- Denominator-cleared trajectory bound: `(u + t)^d * τ F` is a polynomial in `t` of degree `≤ 2d`,
so if `τ F ≠ 0` then `PowerSeries.coeff r (τ F) ≠ 0` for some `r ≤ 2 d`. -/
theorem exists_coeff_trajHom_ne_zero_le {A : Type*} [Field A] [Algebra K A]
    (x₀ y₀ b₀ c₀ : A) (u : Aˣ) (_hu : x₀ - c₀ = u)
    {F : MvPolynomial Var4 K} {d : ℕ} (hF : degXY F ≤ d)
    (hne : trajHom (K := K) x₀ y₀ b₀ c₀ u F ≠ 0) :
    ∃ r ≤ 2 * d, PowerSeries.coeff r (trajHom (K := K) x₀ y₀ b₀ c₀ u F) ≠ 0 := by
  classical
  let U : PowerSeries A := PowerSeries.C (u : A) + PowerSeries.X
  let a₀ : A := y₀ - b₀ * (↑u⁻¹ : A)
  have hUY : U * trajSeriesY y₀ b₀ u =
      PowerSeries.C (a₀ * (u : A) + b₀) + PowerSeries.C a₀ * PowerSeries.X := by
    have hrel := trajSeriesY_linear_rel y₀ b₀ u
    have ha : a₀ * (u : A) + b₀ = y₀ * (u : A) := by
      simp only [a₀]
      calc (y₀ - b₀ * (↑u⁻¹ : A)) * (u : A) + b₀
          = y₀ * (u : A) - b₀ * ((↑u⁻¹ : A) * (u : A)) + b₀ := by ring
        _ = y₀ * (u : A) := by rw [u.inv_mul]; ring
    have hlin : U * PowerSeries.C y₀ = PowerSeries.C (y₀ * (u : A)) +
        PowerSeries.C y₀ * PowerSeries.X := by
      simp only [U, add_mul, ← map_mul]; ring_nf
    have hdiff : U * (trajSeriesY y₀ b₀ u - PowerSeries.C y₀) =
        U * trajSeriesY y₀ b₀ u - U * PowerSeries.C y₀ := mul_sub _ _ _
    rw [hdiff] at hrel
    have hCsub : PowerSeries.C y₀ - PowerSeries.C (b₀ * (↑u⁻¹ : A)) = PowerSeries.C a₀ :=
      (map_sub _ _ _).symm
    calc U * trajSeriesY y₀ b₀ u
        = U * PowerSeries.C y₀ - PowerSeries.C (b₀ * (↑u⁻¹ : A)) * PowerSeries.X := by
            linear_combination hrel
      _ = PowerSeries.C (y₀ * (u : A)) +
            (PowerSeries.C y₀ - PowerSeries.C (b₀ * (↑u⁻¹ : A))) * PowerSeries.X := by
            rw [hlin]; ring
      _ = PowerSeries.C (a₀ * (u : A) + b₀) + PowerSeries.C a₀ * PowerSeries.X := by
            rw [ha, hCsub]
  -- Every power series term of `U^d * τ F` has coefficients vanishing above `2 * d`.
  have hvan : ∀ n > 2 * d, PowerSeries.coeff n (U ^ d * trajHom (K := K) x₀ y₀ b₀ c₀ u F) = 0 := by
    have hlin_van : ∀ (α β : A) (k n : ℕ), k < n →
        PowerSeries.coeff n ((PowerSeries.C α + PowerSeries.C β * PowerSeries.X) ^ k) = 0 := by
      intro α β k
      induction k with
      | zero =>
        intro n hn
        simp [PowerSeries.coeff_one, Nat.ne_of_gt hn]
      | succ k ih =>
        intro n hn
        rw [pow_succ, mul_add, map_add, mul_comm _ (PowerSeries.C α), PowerSeries.coeff_C_mul,
          ih n (by omega), mul_zero, zero_add]
        rcases n with _ | n
        · omega
        · rw [show (PowerSeries.C α + PowerSeries.C β * PowerSeries.X) ^ k *
                (PowerSeries.C β * PowerSeries.X) =
              PowerSeries.C β * (PowerSeries.X *
                (PowerSeries.C α + PowerSeries.C β * PowerSeries.X) ^ k) by ring,
            PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, ih n (by omega), mul_zero]
    have hprod_van : ∀ (f g : PowerSeries A) (k₁ k₂ : ℕ),
        (∀ n > k₁, PowerSeries.coeff n f = 0) →
        (∀ n > k₂, PowerSeries.coeff n g = 0) →
        ∀ n > k₁ + k₂, PowerSeries.coeff n (f * g) = 0 := by
      intro f g k₁ k₂ hf hg n hn
      rw [PowerSeries.coeff_mul]
      refine Finset.sum_eq_zero (fun p hp => ?_)
      rw [Finset.mem_antidiagonal] at hp
      by_cases h1 : k₁ < p.1
      · rw [hf p.1 h1, zero_mul]
      · rw [hg p.2 (by omega), mul_zero]
    intro n hn
    conv_lhs => rw [F.as_sum, map_sum, Finset.mul_sum]
    rw [map_sum]
    refine Finset.sum_eq_zero (fun m hm => ?_)
    have hmXY : m .X + m .Y ≤ d :=
      (Finset.le_sup (f := fun s : Var4 →₀ ℕ => s .X + s .Y) hm).trans hF
    have hmon : U ^ d * trajHom (K := K) x₀ y₀ b₀ c₀ u (MvPolynomial.monomial m (F.coeff m)) =
        PowerSeries.C (algebraMap K A (F.coeff m) * b₀ ^ m .b * c₀ ^ m .c) *
          ((PowerSeries.C x₀ + PowerSeries.C (1 : A) * PowerSeries.X) ^ m .X *
            ((PowerSeries.C (a₀ * (u : A) + b₀) + PowerSeries.C a₀ * PowerSeries.X) ^ m .Y *
              (PowerSeries.C (u : A) + PowerSeries.C (1 : A) * PowerSeries.X) ^ (d - m .Y))) := by
      have huniv : (Finset.univ : Finset Var4) = {.X, .Y, .b, .c} := rfl
      rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
        map_mul, map_prod, huniv]
      simp only [Finset.mem_insert, Finset.mem_singleton, Finset.prod_insert,
        Finset.prod_singleton, reduceCtorEq, or_self, not_false_eq_true, map_pow, trajHom,
        MvPolynomial.aeval_C, MvPolynomial.aeval_X, PowerSeries.algebraMap_apply,
        map_mul, map_one, one_mul]
      have hUd : U ^ d = U ^ m .Y * U ^ (d - m .Y) := by
        rw [← pow_add, Nat.add_sub_of_le (by omega)]
      rw [hUd]
      have hUYp : U ^ m .Y * trajSeriesY y₀ b₀ u ^ m .Y =
          (PowerSeries.C (a₀ * (u : A) + b₀) + PowerSeries.C a₀ * PowerSeries.X) ^ m .Y := by
        rw [← mul_pow, hUY]
      calc U ^ m .Y * U ^ (d - m .Y) *
            (PowerSeries.C (algebraMap K A (F.coeff m)) *
              ((PowerSeries.C x₀ + PowerSeries.X) ^ m .X *
                (trajSeriesY y₀ b₀ u ^ m .Y *
                  (PowerSeries.C b₀ ^ m .b * PowerSeries.C c₀ ^ m .c))))
          = PowerSeries.C (algebraMap K A (F.coeff m)) * PowerSeries.C b₀ ^ m .b *
              PowerSeries.C c₀ ^ m .c *
              ((PowerSeries.C x₀ + PowerSeries.X) ^ m .X *
                ((U ^ m .Y * trajSeriesY y₀ b₀ u ^ m .Y) * U ^ (d - m .Y))) := by ring
        _ = _ := by simp [hUYp, U]
    rw [hmon, PowerSeries.coeff_C_mul]
    have hvan1 := hprod_van _ _ (m .Y) (d - m .Y)
      (hlin_van (a₀ * (u : A) + b₀) a₀ (m .Y))
      (hlin_van (u : A) 1 (d - m .Y))
    have hvan2 := hprod_van _ _ (m .X) (m .Y + (d - m .Y))
      (hlin_van x₀ 1 (m .X)) hvan1
    rw [hvan2 n (by omega), mul_zero]
  -- `U^d` is a unit in `PowerSeries A`, so `U^d * τ F ≠ 0`, giving a nonzero coeff at `r ≤ 2d`.
  have hU_unit : IsUnit (U ^ d) := by
    refine IsUnit.pow d ?_
    rw [PowerSeries.isUnit_iff_constantCoeff]
    simp [U]
  have hprod_ne : U ^ d * trajHom (K := K) x₀ y₀ b₀ c₀ u F ≠ 0 := by
    intro h0
    rcases hU_unit with ⟨w, hw⟩
    apply hne
    have h1 : (↑w⁻¹ : PowerSeries A) * (U ^ d * trajHom (K := K) x₀ y₀ b₀ c₀ u F) = 0 := by
      rw [h0, mul_zero]
    rw [← mul_assoc, ← hw, w.inv_mul, one_mul] at h1
    exact h1
  -- Find the least `r` with `coeff r (τ F) ≠ 0`; then `coeff r (U^d * τ F) = u^d * coeff r (τ F)`
  have hex : ∃ n, PowerSeries.coeff n (trajHom (K := K) x₀ y₀ b₀ c₀ u F) ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hne (PowerSeries.ext hall)
  let r := Nat.find hex
  have hr_ne : PowerSeries.coeff r (trajHom (K := K) x₀ y₀ b₀ c₀ u F) ≠ 0 := Nat.find_spec hex
  have hr_min : ∀ k < r, PowerSeries.coeff k (trajHom (K := K) x₀ y₀ b₀ c₀ u F) = 0 := fun k hk =>
    Classical.not_not.mp (Nat.find_min hex hk)
  have hr_prod : PowerSeries.coeff r (U ^ d * trajHom (K := K) x₀ y₀ b₀ c₀ u F) ≠ 0 := by
    rw [PowerSeries.coeff_mul]
    have hsum : ∑ p ∈ Finset.antidiagonal r,
        PowerSeries.coeff p.1 (U ^ d) *
          PowerSeries.coeff p.2 (trajHom (K := K) x₀ y₀ b₀ c₀ u F) =
        PowerSeries.coeff 0 (U ^ d) *
          PowerSeries.coeff r (trajHom (K := K) x₀ y₀ b₀ c₀ u F) := by
      rw [Finset.sum_eq_single (0, r)]
      · intro p hp hne'
        rw [Finset.mem_antidiagonal] at hp
        have hp2 : p.2 < r := by
          rcases p with ⟨p1, p2⟩
          by_contra hge
          have h1 : p2 = r := by omega
          have h2 : p1 = 0 := by omega
          exact hne' (Prod.ext h2 h1)
        rw [hr_min p.2 hp2, mul_zero]
      · intro hnot
        exfalso; apply hnot; simp [Finset.mem_antidiagonal]
    rw [hsum, PowerSeries.coeff_zero_eq_constantCoeff, map_pow]
    have hU0 : PowerSeries.constantCoeff U = (u : A) := by simp [U]
    rw [hU0]
    exact mul_ne_zero (pow_ne_zero d u.ne_zero) hr_ne
  refine ⟨r, ?_, hr_ne⟩
  by_contra hgt
  exact hr_prod (hvan r (by omega))

end TrajectoryHom

section LocalLengthNakayama

/-- Elementary local-ring length bound: if `(A, m)` is a commutative local ring and `f ∈ m`
satisfies `f ^ r ≠ 0`, then `r + 1 ≤ Module.length A A`. Used for `eq:rich6` (`j - 1 ≤ λ_p`
in Case 1 and `j ≤ λ_p` in Case 2). -/
theorem length_ge_succ_of_pow_ne_zero {A : Type*} [CommRing A] [IsLocalRing A]
    {f : A} (hf_mem : f ∈ IsLocalRing.maximalIdeal A) {r : ℕ} (hfr : f ^ r ≠ 0) :
    ((r + 1 : ℕ) : ℕ∞) ≤ Module.length A A := by
  have hstrict : ∀ k : ℕ, k < r →
      Ideal.span ({f ^ (k + 1)} : Set A) < Ideal.span ({f ^ k} : Set A) := by
    intro k hk
    refine lt_of_le_of_ne ?_ ?_
    · rw [Ideal.span_singleton_le_span_singleton]
      exact ⟨f, by rw [pow_succ]⟩
    · intro heq
      have hmem : f ^ k ∈ Ideal.span ({f ^ (k + 1)} : Set A) := by
        rw [heq]; exact Ideal.subset_span (Set.mem_singleton _)
      rw [Ideal.mem_span_singleton] at hmem
      rcases hmem with ⟨a, ha⟩
      have hmul : (1 - f * a) * f ^ k = 0 := by
        calc (1 - f * a) * f ^ k = f ^ k - f ^ (k + 1) * a := by rw [pow_succ]; ring
          _ = 0 := by rw [← ha, sub_self]
      have hfa : f * a ∈ IsLocalRing.maximalIdeal A :=
        (IsLocalRing.maximalIdeal A).mul_mem_right a hf_mem
      have hunit : IsUnit (1 - f * a) := by
        by_contra hnu
        have h1m : 1 - f * a ∈ IsLocalRing.maximalIdeal A :=
          IsLocalRing.mem_maximalIdeal _ |>.mpr hnu
        have h1 : (1 : A) ∈ IsLocalRing.maximalIdeal A := by
          simpa using (IsLocalRing.maximalIdeal A).add_mem h1m hfa
        exact (IsLocalRing.maximalIdeal.isMaximal A).ne_top
          (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one)
      rcases hunit with ⟨u, hu⟩
      have hfk : f ^ k = 0 := by
        have h1 : (↑u⁻¹ : A) * ((1 - f * a) * f ^ k) = 0 := by rw [hmul, mul_zero]
        rw [← mul_assoc, ← hu, u.inv_mul, one_mul] at h1
        exact h1
      have hfr0 : f ^ r = 0 := by
        have : f ^ r = f ^ k * f ^ (r - k) := by rw [← pow_add, Nat.add_sub_of_le (by omega)]
        rw [this, hfk, zero_mul]
      exact hfr hfr0
  have hbot : (⊥ : Ideal A) < Ideal.span ({f ^ r} : Set A) := by
    rw [bot_lt_iff_ne_bot]
    intro h0
    have hmem : f ^ r ∈ (⊥ : Ideal A) := by rw [← h0]; exact Ideal.subset_span (Set.mem_singleton _)
    exact hfr (Ideal.mem_bot.mp hmem)
  -- Build a strictly ascending `LTSeries` of length `r + 1` in `Submodule A A`.
  let s : LTSeries (Submodule A A) :=
    { length := r + 1
      toFun := fun i =>
        if h : i.val = 0 then (⊥ : Ideal A)
        else Ideal.span ({f ^ (r + 1 - i.val)} : Set A)
      step := fun i => by
        dsimp only
        by_cases hi : i.val = 0
        · have h1 : (i.castSucc : Fin (r + 2)).val = 0 := hi
          have h2 : (i.succ : Fin (r + 2)).val ≠ 0 := by simp [hi]
          rw [dite_eq_left h1, dite_eq_right h2]
          simpa [hi] using hbot
        · have h1 : (i.castSucc : Fin (r + 2)).val ≠ 0 := hi
          have h2 : (i.succ : Fin (r + 2)).val ≠ 0 := by simp
          rw [dite_eq_right h1, dite_eq_right h2]
          have hidx : r + 1 - (i.castSucc : Fin (r + 2)).val =
              (r + 1 - (i.succ : Fin (r + 2)).val) + 1 := by
            simp only [Fin.val_castSucc, Fin.val_succ]; omega
          rw [hidx]
          exact hstrict (r + 1 - (i.succ : Fin (r + 2)).val) (by simp only [Fin.val_succ]; omega) }
  have hkrull : (s.length : WithBot ℕ∞) ≤ Order.krullDim (Submodule A A) :=
    Order.LTSeries.length_le_krullDim s
  rw [← Module.coe_length] at hkrull
  exact WithBot.coe_le_coe.mp (by simpa [s] using hkrull)

end LocalLengthNakayama

section SurfaceDegreeBounds

variable {K : Type*} [Field K]

/-- Substitution `K[a, w, c] →ₐ[K] K[X, Y, b, c]` (with `0 = a, 1 = w, 2 = c` in `Fin 3`) cleared
by `(X - c)^δ`, representing `(X - c)^δ * Q(Y - b/(X-c), b - c(Y - b/(X-c)), c)`. -/
noncomputable def clearedSurfacePullback (Q : MvPolynomial (Fin 3) K) (δ : ℕ) :
    MvPolynomial Var4 K :=
  ∑ m ∈ Q.support,
    MvPolynomial.C (Q.coeff m) *
      ((MvPolynomial.X .X - MvPolynomial.X .c) * MvPolynomial.X .Y - MvPolynomial.X .b) ^ m 0 *
      (MvPolynomial.X .b * MvPolynomial.X .X -
        MvPolynomial.X .c * (MvPolynomial.X .X - MvPolynomial.X .c) * MvPolynomial.X .Y) ^ m 1 *
      MvPolynomial.X .c ^ m 2 *
      (MvPolynomial.X .X - MvPolynomial.X .c) ^ (δ - (m 0 + m 1))

lemma degY4_clearedSurfacePullback_le {Q : MvPolynomial (Fin 3) K} {δ : ℕ}
    (hQ : Q.totalDegree ≤ δ) :
    degY4 (clearedSurfacePullback Q δ) ≤ δ := by
  classical
  have hsum_le : ∀ (s : Finset (Fin 3 →₀ ℕ)) (f : (Fin 3 →₀ ℕ) → MvPolynomial Var4 K),
      (∀ m ∈ s, degY4 (f m) ≤ δ) → degY4 (∑ m ∈ s, f m) ≤ δ := by
    intro s f hf
    induction s using Finset.induction with
    | empty => simp [degY4_zero]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact (degY4_add_le _ _).trans
        (max_le (hf a (Finset.mem_insert_self a s))
          (ih (fun m hm => hf m (Finset.mem_insert_of_mem hm))))
  rw [clearedSurfacePullback]
  refine hsum_le _ _ (fun m hm => ?_)
  have hmaw : m 0 + m 1 ≤ δ := by
    have h1 := (Finset.le_sup (f := fun s : Fin 3 →₀ ℕ => s.sum (fun _ e => e)) hm).trans hQ
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_three] at h1
    omega
  have hY1 : degY4 ((MvPolynomial.X .X - MvPolynomial.X .c) * MvPolynomial.X .Y -
      (MvPolynomial.X .b : MvPolynomial Var4 K)) ≤ 1 := by
    refine (degY4_sub_le _ _).trans (max_le ?_ ?_)
    · exact (degY4_mul_le _ _).trans (by simp [degY4_X_sub_c, degY4_X])
    · simp [degY4_X]
  have hY2 : degY4 (MvPolynomial.X .b * MvPolynomial.X .X -
      MvPolynomial.X .c * (MvPolynomial.X .X - MvPolynomial.X .c) *
        (MvPolynomial.X .Y : MvPolynomial Var4 K)) ≤ 1 := by
    refine (degY4_sub_le _ _).trans (max_le ?_ ?_)
    · exact (degY4_mul_le _ _).trans (by simp [degY4_X])
    · refine (degY4_mul_le _ _).trans ?_
      have hcx : degY4 (MvPolynomial.X .c *
          (MvPolynomial.X .X - MvPolynomial.X .c : MvPolynomial Var4 K)) = 0 :=
        Nat.eq_zero_of_le_zero ((degY4_mul_le _ _).trans (by simp [degY4_X_sub_c, degY4_X]))
      rw [hcx, degY4_X]; simp
  have hpow : ∀ (P : MvPolynomial Var4 K) (k : ℕ), degY4 (P ^ k) ≤ k * degY4 P := by
    intro P k
    induction k with
    | zero => simp [degY4]
    | succ k ih =>
      rw [pow_succ]
      have := degY4_mul_le (P ^ k) P
      linarith [show (k + 1) * degY4 P = k * degY4 P + degY4 P by ring]
  have hC0 : degY4 (MvPolynomial.C (Q.coeff m) : MvPolynomial Var4 K) = 0 := by
    simp [degY4, MvPolynomial.degreeOf_C]
  have hc0 : degY4 ((MvPolynomial.X .c : MvPolynomial Var4 K) ^ m 2) = 0 :=
    Nat.eq_zero_of_le_zero ((hpow _ _).trans (by simp [degY4_X]))
  have hXc0 : degY4 ((MvPolynomial.X .X - MvPolynomial.X .c : MvPolynomial Var4 K) ^
      (δ - (m 0 + m 1))) = 0 :=
    Nat.eq_zero_of_le_zero ((hpow _ _).trans (by simp [degY4_X_sub_c]))
  have hpa : degY4 (((MvPolynomial.X .X - MvPolynomial.X .c) * MvPolynomial.X .Y -
      MvPolynomial.X .b : MvPolynomial Var4 K) ^ m 0) ≤ m 0 :=
    (hpow _ _).trans (by nlinarith)
  have hpw : degY4 ((MvPolynomial.X .b * MvPolynomial.X .X -
      MvPolynomial.X .c * (MvPolynomial.X .X - MvPolynomial.X .c) *
        MvPolynomial.X .Y : MvPolynomial Var4 K) ^ m 1) ≤ m 1 :=
    (hpow _ _).trans (by nlinarith)
  have hd1 := degY4_mul_le (MvPolynomial.C (Q.coeff m) : MvPolynomial Var4 K)
    (((MvPolynomial.X .X - MvPolynomial.X .c) * MvPolynomial.X .Y - MvPolynomial.X .b) ^ m 0)
  have hd2 := degY4_mul_le
    (MvPolynomial.C (Q.coeff m) *
      ((MvPolynomial.X .X - MvPolynomial.X .c) * MvPolynomial.X .Y - MvPolynomial.X .b) ^ m 0)
    ((MvPolynomial.X .b * MvPolynomial.X .X -
      MvPolynomial.X .c * (MvPolynomial.X .X - MvPolynomial.X .c) *
        MvPolynomial.X .Y : MvPolynomial Var4 K) ^ m 1)
  have hd3 := degY4_mul_le
    (MvPolynomial.C (Q.coeff m) *
      ((MvPolynomial.X .X - MvPolynomial.X .c) * MvPolynomial.X .Y - MvPolynomial.X .b) ^ m 0 *
      (MvPolynomial.X .b * MvPolynomial.X .X -
        MvPolynomial.X .c * (MvPolynomial.X .X - MvPolynomial.X .c) * MvPolynomial.X .Y) ^ m 1)
    ((MvPolynomial.X .c : MvPolynomial Var4 K) ^ m 2)
  have hd4 := degY4_mul_le
    (MvPolynomial.C (Q.coeff m) *
      ((MvPolynomial.X .X - MvPolynomial.X .c) * MvPolynomial.X .Y - MvPolynomial.X .b) ^ m 0 *
      (MvPolynomial.X .b * MvPolynomial.X .X -
        MvPolynomial.X .c * (MvPolynomial.X .X - MvPolynomial.X .c) * MvPolynomial.X .Y) ^ m 1 *
      MvPolynomial.X .c ^ m 2)
    ((MvPolynomial.X .X - MvPolynomial.X .c : MvPolynomial Var4 K) ^ (δ - (m 0 + m 1)))
  omega

private lemma clearedSurfacePullback_eval_eq {A : Type*} [CommRing A] [Algebra K A]
    (ξ η a c : A) (Q : MvPolynomial (Fin 3) K) {δ : ℕ} (hQ : Q.totalDegree ≤ δ) :
    MvPolynomial.aeval (R := K) (fun
        | Var4.X => ξ | .Y => η | .b => (η - a) * (ξ - c) | .c => c)
        (clearedSurfacePullback Q δ) =
      (ξ - c) ^ δ * MvPolynomial.aeval (R := K) (fun i : Fin 3 =>
        match i with
        | ⟨0, _⟩ => a
        | ⟨1, _⟩ => η * (ξ - c) - a * ξ
        | ⟨2, _⟩ => c) Q := by
  let ev4 : MvPolynomial Var4 K →ₐ[K] A := MvPolynomial.aeval (fun
    | .X => ξ | .Y => η | .b => (η - a) * (ξ - c) | .c => c)
  let ev3 : MvPolynomial (Fin 3) K →ₐ[K] A := MvPolynomial.aeval (fun i : Fin 3 =>
    match i with
    | ⟨0, _⟩ => a
    | ⟨1, _⟩ => η * (ξ - c) - a * ξ
    | ⟨2, _⟩ => c)
  change ev4 (clearedSurfacePullback Q δ) = (ξ - c) ^ δ * ev3 Q
  rw [clearedSurfacePullback, map_sum]
  conv_rhs => rw [Q.as_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun m hm => ?_)
  have hmaw : m 0 + m 1 ≤ δ := by
    have h1 := (Finset.le_sup (f := fun s : Fin 3 →₀ ℕ => s.sum (fun _ e => e)) hm).trans hQ
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_three] at h1
    omega
  have h1 : ev4 ((MvPolynomial.X .X - MvPolynomial.X .c) * MvPolynomial.X .Y -
      MvPolynomial.X .b) = (ξ - c) * a := by
    simp [ev4]; ring
  have h2 : ev4 (MvPolynomial.X .b * MvPolynomial.X .X -
      MvPolynomial.X .c * (MvPolynomial.X .X - MvPolynomial.X .c) * MvPolynomial.X .Y) =
      (ξ - c) * (η * (ξ - c) - a * ξ) := by
    simp [ev4]; ring
  have h3 : ev3 (MvPolynomial.monomial m (Q.coeff m)) =
      algebraMap K A (Q.coeff m) * a ^ m 0 * (η * (ξ - c) - a * ξ) ^ m 1 * c ^ m 2 := by
    rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
      map_mul, map_prod, Fin.prod_univ_three]
    simp only [map_pow, ev3, MvPolynomial.aeval_C, MvPolynomial.aeval_X]
    ring
  rw [map_mul, map_mul, map_mul, map_mul, map_pow, map_pow, map_pow, map_pow, h1, h2, h3]
  have hC : ev4 (MvPolynomial.C (Q.coeff m)) = algebraMap K A (Q.coeff m) := by simp [ev4]
  have hXc : ev4 (MvPolynomial.X .X - MvPolynomial.X .c) = ξ - c := by simp [ev4]
  have hc : ev4 (MvPolynomial.X .c) = c := by simp [ev4]
  rw [hC, hXc, hc, mul_pow, mul_pow]
  have hpow : (ξ - c) ^ m 0 * (ξ - c) ^ m 1 * (ξ - c) ^ (δ - (m 0 + m 1)) = (ξ - c) ^ δ := by
    rw [← pow_add, ← pow_add, Nat.add_sub_of_le hmaw]
  calc algebraMap K A (Q.coeff m) * ((ξ - c) ^ m 0 * a ^ m 0) *
          ((ξ - c) ^ m 1 * (η * (ξ - c) - a * ξ) ^ m 1) * c ^ m 2 *
          (ξ - c) ^ (δ - (m 0 + m 1))
      = ((ξ - c) ^ m 0 * (ξ - c) ^ m 1 * (ξ - c) ^ (δ - (m 0 + m 1))) *
          (algebraMap K A (Q.coeff m) * a ^ m 0 * (η * (ξ - c) - a * ξ) ^ m 1 * c ^ m 2) := by
            ring
    _ = _ := by rw [hpow]

private lemma degY4_mul_X_sub_c_pow {H : MvPolynomial Var4 K} (hH : H ≠ 0) (r : ℕ) :
    degY4 ((MvPolynomial.X .X - MvPolynomial.X .c) ^ r * H) = degY4 H := by
  let σ : Var4 ≃ Fin 4 := Equiv.mk
    (fun | .Y => (0 : Fin 4) | .X => 1 | .b => 2 | .c => 3)
    (fun | ⟨0, _⟩ => .Y | ⟨1, _⟩ => .X | ⟨2, _⟩ => .b | ⟨3, _⟩ => .c)
    (fun v => by cases v <;> rfl)
    (fun i => by fin_cases i <;> rfl)
  let eY : MvPolynomial Var4 K ≃ₐ[K] Polynomial (MvPolynomial (Fin 3) K) :=
    (MvPolynomial.renameEquiv K σ).trans (MvPolynomial.finSuccEquiv K 3)
  have hdeg_eY : ∀ P : MvPolynomial Var4 K, (eY P).natDegree = degY4 P := by
    intro P
    have hren : MvPolynomial.degreeOf (0 : Fin 4) (MvPolynomial.rename σ P) = degY4 P := by
      simp only [degY4, MvPolynomial.degreeOf_eq_sup]
      rw [MvPolynomial.support_rename_of_injective σ.injective, Finset.sup_image]
      refine Finset.sup_congr rfl (fun m _ => ?_)
      have : Finsupp.mapDomain σ m (σ Var4.Y) = m Var4.Y := by
        rw [Finsupp.mapDomain_apply]
        rw [Finsupp.sum_fintype _ _ (fun _ => by simp)]
        rw [Finset.sum_eq_single Var4.Y]
        · simp
        · intro v _ hv
          simp [σ.injective.ne hv]
        · intro h; exact absurd (Finset.mem_univ _) h
      simpa [σ] using this
    rw [← hren]
    apply le_antisymm
    · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro n hn
      ext m
      change ((MvPolynomial.finSuccEquiv K 3 (MvPolynomial.rename σ P)).coeff n).coeff m = 0
      rw [MvPolynomial.finSuccEquiv_coeff_coeff]
      by_contra hne
      have hmem : Finsupp.cons n m ∈ (MvPolynomial.rename σ P).support :=
        MvPolynomial.mem_support_iff.mpr hne
      have hle : n ≤ MvPolynomial.degreeOf (0 : Fin 4) (MvPolynomial.rename σ P) := by
        rw [MvPolynomial.degreeOf_eq_sup]
        exact Finset.le_sup (f := fun f : Fin 4 →₀ ℕ => f 0) hmem
      omega
    · rw [MvPolynomial.degreeOf_eq_sup]
      refine Finset.sup_le (fun d hd => ?_)
      have hcoeff : ((eY P).coeff (d 0)).coeff (Finsupp.tail d) ≠ 0 := by
        change ((MvPolynomial.finSuccEquiv K 3 (MvPolynomial.rename σ P)).coeff (d 0)).coeff
            (Finsupp.tail d) ≠ 0
        rw [MvPolynomial.finSuccEquiv_coeff_coeff, Finsupp.cons_tail]
        exact MvPolynomial.mem_support_iff.mp hd
      have hne : (eY P).coeff (d 0) ≠ 0 := fun h0 => hcoeff (by rw [h0]; simp)
      exact Polynomial.le_natDegree_of_ne_zero hne
  have hXc_ne : (MvPolynomial.X .X - MvPolynomial.X .c : MvPolynomial Var4 K) ^ r ≠ 0 := by
    refine pow_ne_zero r ?_
    intro h
    have hc := congrArg (MvPolynomial.eval (fun | Var4.X => (1 : K) | _ => 0)) h
    simp at hc
  rw [← hdeg_eY, ← hdeg_eY, map_mul, Polynomial.natDegree_mul
    ((map_ne_zero_iff eY eY.injective).mpr hXc_ne) ((map_ne_zero_iff eY eY.injective).mpr hH)]
  have h0 : (eY ((MvPolynomial.X .X - MvPolynomial.X .c : MvPolynomial Var4 K) ^ r)).natDegree =
      0 := by
    rw [hdeg_eY]
    have hpow0 : ∀ k, degY4 ((MvPolynomial.X .X - MvPolynomial.X .c :
        MvPolynomial Var4 K) ^ k) = 0 := by
      intro k
      induction k with
      | zero => simp [degY4]
      | succ k ih =>
        rw [pow_succ]
        exact Nat.eq_zero_of_le_zero ((degY4_mul_le _ _).trans (by simp [ih, degY4_X_sub_c]))
    exact hpow0 r
  omega

private lemma surface_not_dvd_xi_sub_c {Q : MvPolynomial (Fin 3) K}
    (hnot_det : ¬ (MvPolynomial.X 1 + MvPolynomial.X 0 * MvPolynomial.X 2 ∣ Q)) :
    let B := MvPolynomial (Fin 2) K
    let E2 := MvPolynomial (Fin 2) B
    let ξ2 : E2 := MvPolynomial.C (MvPolynomial.X 0)
    let η2 : E2 := MvPolynomial.C (MvPolynomial.X 1)
    let a2 : E2 := MvPolynomial.X 0
    let c2 : E2 := MvPolynomial.X 1
    let ev3 : MvPolynomial (Fin 3) K →ₐ[K] E2 := MvPolynomial.aeval (fun i : Fin 3 =>
      match i with | ⟨0, _⟩ => a2 | ⟨1, _⟩ => η2 * (ξ2 - c2) - a2 * ξ2 | ⟨2, _⟩ => c2)
    ¬ ((ξ2 - c2) ∣ ev3 Q) := by
  intro B E2 ξ2 η2 a2 c2 ev3
  rintro ⟨R, hR⟩
  let projB : B →ₐ[K] MvPolynomial (Fin 3) K := MvPolynomial.aeval (fun i : Fin 2 =>
    match i with | ⟨0, _⟩ => MvPolynomial.X 2 | ⟨1, _⟩ => (0 : MvPolynomial (Fin 3) K))
  let ev_diag : E2 →+* MvPolynomial (Fin 3) K :=
    MvPolynomial.eval₂Hom projB.toRingHom (fun i : Fin 2 =>
      match i with | ⟨0, _⟩ => MvPolynomial.X 0 | ⟨1, _⟩ => MvPolynomial.X 2)
  have hev_C : ∀ p : B, ev_diag (MvPolynomial.C p) = projB p := fun p =>
    MvPolynomial.eval₂Hom_C _ _ p
  have hev_X : ∀ i : Fin 2, ev_diag (MvPolynomial.X i) =
      match i with | ⟨0, _⟩ => MvPolynomial.X 0 | ⟨1, _⟩ => MvPolynomial.X 2 := fun i =>
    MvPolynomial.eval₂Hom_X' _ _ i
  have hproj_C : ∀ k : K, projB (MvPolynomial.C k) = MvPolynomial.C k := fun k => by
    exact MvPolynomial.aeval_C _ k
  have hproj_X0 : projB (MvPolynomial.X 0) = MvPolynomial.X 2 := MvPolynomial.aeval_X _ 0
  have hproj_X1 : projB (MvPolynomial.X 1) = 0 := MvPolynomial.aeval_X _ 1
  have hdiag0 : ev_diag (ev3 Q) = 0 := by
    rw [hR, map_mul]
    have hxc : ev_diag (ξ2 - c2) = 0 := by
      simp [ξ2, c2, hev_C, hev_X, hproj_X0]
    rw [hxc, zero_mul]
  let substW : MvPolynomial (Fin 3) K →ₐ[K] MvPolynomial (Fin 3) K :=
    MvPolynomial.aeval (fun i : Fin 3 =>
      match i with
      | ⟨0, _⟩ => MvPolynomial.X 0
      | ⟨1, _⟩ => -(MvPolynomial.X 0 * MvPolynomial.X 2)
      | ⟨2, _⟩ => MvPolynomial.X 2)
  have hsubst_eq : ev_diag.comp ev3.toRingHom = substW.toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro k
      have hk : algebraMap K E2 k = MvPolynomial.C (MvPolynomial.C k) := rfl
      simp [ev3, substW, hk, hev_C, hproj_C]
    · intro i
      fin_cases i <;> simp [ev3, substW, ξ2, η2, a2, c2, hev_C, hev_X, hproj_X0, hproj_X1]
  have hQsub : substW Q = 0 := by
    change (ev_diag.comp ev3.toRingHom) Q = 0 at hdiag0
    rw [hsubst_eq] at hdiag0
    exact hdiag0
  let σW : Fin 3 ≃ Fin 3 := Equiv.mk
    (fun | ⟨0, _⟩ => (1 : Fin 3) | ⟨1, _⟩ => 0 | ⟨2, _⟩ => 2)
    (fun | ⟨0, _⟩ => (1 : Fin 3) | ⟨1, _⟩ => 0 | ⟨2, _⟩ => 2)
    (fun i => by fin_cases i <;> rfl)
    (fun i => by fin_cases i <;> rfl)
  let eW : MvPolynomial (Fin 3) K ≃ₐ[K] Polynomial (MvPolynomial (Fin 2) K) :=
    (MvPolynomial.renameEquiv K σW).trans (MvPolynomial.finSuccEquiv K 2)
  let r0 : MvPolynomial (Fin 2) K := -(MvPolynomial.X 0 * MvPolynomial.X 1)
  let emb : MvPolynomial (Fin 2) K →ₐ[K] MvPolynomial (Fin 3) K :=
    MvPolynomial.aeval (fun i : Fin 2 =>
      match i with | ⟨0, _⟩ => MvPolynomial.X 0 | ⟨1, _⟩ => MvPolynomial.X 2)
  have hfs1 : MvPolynomial.finSuccEquiv K 2 (MvPolynomial.X (1 : Fin 3)) =
      Polynomial.C (MvPolynomial.X (0 : Fin 2)) :=
    MvPolynomial.finSuccEquiv_X_succ (j := (0 : Fin 2))
  have hfs2 : MvPolynomial.finSuccEquiv K 2 (MvPolynomial.X (2 : Fin 3)) =
      Polynomial.C (MvPolynomial.X (1 : Fin 2)) :=
    MvPolynomial.finSuccEquiv_X_succ (j := (1 : Fin 2))
  have hfsC : ∀ k : K, MvPolynomial.finSuccEquiv K 2 (MvPolynomial.C k) =
      Polynomial.C (MvPolynomial.C k) := fun k => by
    have h := (MvPolynomial.finSuccEquiv K 2).commutes k
    simpa [MvPolynomial.algebraMap_eq, Polynomial.algebraMap_eq] using h
  have heval_root : emb (Polynomial.eval r0 (eW Q)) = substW Q := by
    let lhs : MvPolynomial (Fin 3) K →+* MvPolynomial (Fin 3) K :=
      emb.toRingHom.comp ((Polynomial.evalRingHom r0).comp eW.toRingHom)
    have hlhs : lhs = substW.toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro k
        simp [lhs, emb, substW, eW, MvPolynomial.algebraMap_eq, hfsC]
      · intro i
        fin_cases i
        · simp [lhs, emb, substW, eW, σW, hfs1]
        · simp [lhs, emb, substW, eW, σW, r0, MvPolynomial.finSuccEquiv_X_zero]
        · simp [lhs, emb, substW, eW, σW, hfs2]
    simpa [lhs] using congrArg (fun f : MvPolynomial (Fin 3) K →+* MvPolynomial (Fin 3) K => f Q)
      hlhs
  have hemb_inj : Function.Injective emb := by
    let retr : MvPolynomial (Fin 3) K →ₐ[K] MvPolynomial (Fin 2) K :=
      MvPolynomial.aeval (fun i : Fin 3 =>
        match i with | ⟨0, _⟩ => MvPolynomial.X 0 | ⟨1, _⟩ => 0 | ⟨2, _⟩ => MvPolynomial.X 1)
    have hcomp : retr.comp emb = AlgHom.id K _ := by
      apply MvPolynomial.algHom_ext; intro i; fin_cases i <;> simp [retr, emb]
    exact Function.LeftInverse.injective (fun x => by
      simpa [AlgHom.comp_apply] using congrArg
        (fun f : MvPolynomial (Fin 2) K →ₐ[K] MvPolynomial (Fin 2) K => f x) hcomp)
  have hroot : Polynomial.IsRoot (eW Q) r0 := hemb_inj (by rw [heval_root, hQsub, map_zero])
  rcases Polynomial.dvd_iff_isRoot.mpr hroot with ⟨S, hS⟩
  apply hnot_det
  refine ⟨eW.symm S, ?_⟩
  have hlin : eW (MvPolynomial.X 1 + MvPolynomial.X 0 * MvPolynomial.X 2) =
      Polynomial.X - Polynomial.C r0 := by
    simp only [eW, AlgEquiv.trans_apply, MvPolynomial.renameEquiv_apply, map_add, map_mul,
      MvPolynomial.rename_X, σW, Equiv.coe_fn_mk, MvPolynomial.finSuccEquiv_X_zero,
      hfs1, hfs2, r0, map_neg, sub_neg_eq_add]
  apply eW.injective
  rw [map_mul, AlgEquiv.apply_symm_apply, hlin, hS]

private lemma surface_totalDegree_ev3 {Q : MvPolynomial (Fin 3) K} (hQ_ne : Q ≠ 0) :
    let B := MvPolynomial (Fin 2) K
    let E2 := MvPolynomial (Fin 2) B
    let ξ2 : E2 := MvPolynomial.C (MvPolynomial.X 0)
    let η2 : E2 := MvPolynomial.C (MvPolynomial.X 1)
    let a2 : E2 := MvPolynomial.X 0
    let c2 : E2 := MvPolynomial.X 1
    let ev3 : MvPolynomial (Fin 3) K →ₐ[K] E2 := MvPolynomial.aeval (fun i : Fin 3 =>
      match i with | ⟨0, _⟩ => a2 | ⟨1, _⟩ => η2 * (ξ2 - c2) - a2 * ξ2 | ⟨2, _⟩ => c2)
    (ev3 Q).totalDegree = Q.totalDegree := by
  classical
  intro B E2 ξ2 η2 a2 c2 ev3
  let δ := Q.totalDegree
  apply le_antisymm
  · have hsum_deg : ∀ (s : Finset (Fin 3 →₀ ℕ)) (f : (Fin 3 →₀ ℕ) → E2),
        (∀ m ∈ s, (f m).totalDegree ≤ δ) → (∑ m ∈ s, f m).totalDegree ≤ δ := by
      intro s f hf
      induction s using Finset.induction with
      | empty => simp
      | insert x s hx ih =>
        rw [Finset.sum_insert hx]
        exact (MvPolynomial.totalDegree_add _ _).trans
          (max_le (hf x (Finset.mem_insert_self x s))
            (ih (fun m hm => hf m (Finset.mem_insert_of_mem hm))))
    conv_lhs => rw [Q.as_sum, map_sum]
    refine hsum_deg _ _ (fun m hm => ?_)
    have hm_le : m 0 + m 1 + m 2 ≤ δ := by
      have h1 := Finset.le_sup (f := fun s : Fin 3 →₀ ℕ => s.sum (fun _ e => e)) hm
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_three] at h1
      exact h1
    rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
      map_mul, map_prod, Fin.prod_univ_three]
    simp only [map_pow, ev3, MvPolynomial.aeval_C, MvPolynomial.aeval_X]
    have hw1 : (η2 * (ξ2 - c2) - a2 * ξ2).totalDegree ≤ 1 := by
      have h1 : (η2 * (ξ2 - c2)).totalDegree ≤ 1 :=
        (MvPolynomial.totalDegree_mul _ _).trans (by
          have ha : η2.totalDegree = 0 := MvPolynomial.totalDegree_C _
          have hb : (ξ2 - c2).totalDegree ≤ 1 := (MvPolynomial.totalDegree_sub _ _).trans
            (max_le (by simp [ξ2]) (by simp [c2]))
          omega)
      have h2 : (a2 * ξ2).totalDegree ≤ 1 :=
        (MvPolynomial.totalDegree_mul _ _).trans (by
          have ha : a2.totalDegree ≤ 1 := by simp [a2]
          have hb : ξ2.totalDegree = 0 := MvPolynomial.totalDegree_C _
          omega)
      exact (MvPolynomial.totalDegree_sub _ _).trans (max_le h1 h2)
    have hC0 : (algebraMap K E2 (Q.coeff m)).totalDegree = 0 := MvPolynomial.totalDegree_C _
    have hap : (a2 ^ m 0).totalDegree ≤ m 0 :=
      (MvPolynomial.totalDegree_pow _ _).trans (by simp [a2])
    have hwp : ((η2 * (ξ2 - c2) - a2 * ξ2) ^ m 1).totalDegree ≤ m 1 :=
      (MvPolynomial.totalDegree_pow _ _).trans (by nlinarith)
    have hcp : (c2 ^ m 2).totalDegree ≤ m 2 :=
      (MvPolynomial.totalDegree_pow _ _).trans (by simp [c2])
    have hd1 := MvPolynomial.totalDegree_mul (algebraMap K E2 (Q.coeff m))
      (a2 ^ m 0 * (η2 * (ξ2 - c2) - a2 * ξ2) ^ m 1 * c2 ^ m 2)
    have hd2 := MvPolynomial.totalDegree_mul (a2 ^ m 0 * (η2 * (ξ2 - c2) - a2 * ξ2) ^ m 1)
      (c2 ^ m 2)
    have hd3 := MvPolynomial.totalDegree_mul (a2 ^ m 0) ((η2 * (ξ2 - c2) - a2 * ξ2) ^ m 1)
    omega
  · -- Specialize `η ↦ 0` in `B = K[ξ, η]`: `m ↦ (m 0 + m 1, m 2, m 1)` is injective.
    obtain ⟨m₀, hm₀, hm₀_deg⟩ :=
      Finset.exists_mem_eq_sup' (MvPolynomial.support_nonempty.mpr hQ_ne)
        (fun f : Fin 3 →₀ ℕ => f.sum (fun _ e => e))
    have hm₀_sum : m₀ 0 + m₀ 1 + m₀ 2 = δ := by
      have h1 : δ = Q.support.sup' (MvPolynomial.support_nonempty.mpr hQ_ne)
          (fun f : Fin 3 →₀ ℕ => f.sum (fun _ e => e)) := by
        rw [Finset.sup'_eq_sup]
        rfl
      rw [h1, hm₀_deg, Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_three]
    let s₀ : Fin 2 →₀ ℕ := Finsupp.equivFunOnFinite.symm ![m₀ 0 + m₀ 1, m₀ 2]
    have hs₀_ne : (ev3 Q).coeff s₀ ≠ 0 := by
      intro h0
      let proj0 : B →ₐ[K] Polynomial K := MvPolynomial.aeval (fun i : Fin 2 =>
        match i with | ⟨0, _⟩ => Polynomial.X | ⟨1, _⟩ => (0 : Polynomial K))
      let map0 : E2 →+* MvPolynomial (Fin 2) (Polynomial K) := MvPolynomial.map proj0.toRingHom
      have hmap0_C : ∀ p : B, map0 (MvPolynomial.C p) = MvPolynomial.C (proj0 p) := fun p =>
        MvPolynomial.map_C proj0.toRingHom p
      have hmap0_X : ∀ i : Fin 2, map0 (MvPolynomial.X i) = MvPolynomial.X i := fun i =>
        MvPolynomial.map_X proj0.toRingHom i
      have hproj0_C : ∀ k : K, proj0 (MvPolynomial.C k) = Polynomial.C k := fun k =>
        MvPolynomial.aeval_C _ k
      have hproj0_X0 : proj0 (MvPolynomial.X 0) = Polynomial.X := MvPolynomial.aeval_X _ 0
      have hproj0_X1 : proj0 (MvPolynomial.X 1) = 0 := MvPolynomial.aeval_X _ 1
      have hmap0_s0 : (map0 (ev3 Q)).coeff s₀ = 0 := by
        rw [MvPolynomial.coeff_map, h0, map_zero]
      have hx0 : map0 (ev3 (MvPolynomial.X 0)) = MvPolynomial.X 0 := by
        simp [ev3, a2, hmap0_X]
      have hx1 : map0 (ev3 (MvPolynomial.X 1)) =
          -(MvPolynomial.C Polynomial.X * MvPolynomial.X 0) := by
        simp only [ev3, MvPolynomial.aeval_X, ξ2, η2, a2, c2, map_sub, map_mul,
          hmap0_C, hmap0_X, hproj0_X0, hproj0_X1, map_zero, zero_mul, zero_sub]
        ring
      have hx2 : map0 (ev3 (MvPolynomial.X 2)) = MvPolynomial.X 1 := by
        simp [ev3, c2, hmap0_X]
      have hterm_eq : ∀ m : Fin 3 →₀ ℕ,
          map0 (ev3 (MvPolynomial.monomial m (Q.coeff m))) =
            MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm ![m 0 + m 1, m 2])
              (Polynomial.C ((-1 : K) ^ m 1 * Q.coeff m) * Polynomial.X ^ m 1) := by
        intro m
        rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
          map_mul, map_mul, map_prod, map_prod, Fin.prod_univ_three]
        simp only [map_pow, hx0, hx1, hx2]
        have hCm : map0 (ev3 (MvPolynomial.C (Q.coeff m))) =
            MvPolynomial.C (Polynomial.C (Q.coeff m)) := by
          have hk : algebraMap K E2 (Q.coeff m) = MvPolynomial.C (MvPolynomial.C (Q.coeff m)) :=
            rfl
          simp only [ev3, MvPolynomial.aeval_C, hk, hmap0_C, hproj0_C]
        rw [hCm]
        rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
          Fin.prod_univ_two]
        have hm0 : (Finsupp.equivFunOnFinite.symm ![m 0 + m 1, m 2] : Fin 2 →₀ ℕ) 0 =
            m 0 + m 1 := rfl
        have hm1 : (Finsupp.equivFunOnFinite.symm ![m 0 + m 1, m 2] : Fin 2 →₀ ℕ) 1 = m 2 := rfl
        rw [hm0, hm1, pow_add, neg_pow, mul_pow]
        simp only [Polynomial.C_mul, Polynomial.C_pow, Polynomial.C_neg, Polynomial.C_1,
          MvPolynomial.C_mul, MvPolynomial.C_pow, MvPolynomial.C_neg, MvPolynomial.C_1]
        ring
      have hval : ((map0 (ev3 Q)).coeff s₀).coeff (m₀ 1) = (-1 : K) ^ m₀ 1 * Q.coeff m₀ := by
        conv_lhs =>
          rw [Q.as_sum, map_sum, map_sum, MvPolynomial.coeff_sum]
          change (Polynomial.lcoeff K (m₀ 1)) _
          rw [map_sum]
        rw [Finset.sum_eq_single m₀]
        · change ((map0 (ev3 (MvPolynomial.monomial m₀ (Q.coeff m₀)))).coeff s₀).coeff (m₀ 1) = _
          rw [hterm_eq m₀, MvPolynomial.coeff_monomial, ite_eq_left rfl,
            Polynomial.coeff_C_mul_X_pow, ite_eq_left rfl]
        · intro m _ hne
          change ((map0 (ev3 (MvPolynomial.monomial m (Q.coeff m)))).coeff s₀).coeff (m₀ 1) = 0
          rw [hterm_eq m, MvPolynomial.coeff_monomial]
          by_cases hsm : Finsupp.equivFunOnFinite.symm ![m 0 + m 1, m 2] = s₀
          · rw [ite_eq_left hsm, Polynomial.coeff_C_mul_X_pow]
            have hw_ne : m 1 ≠ m₀ 1 := by
              intro hweq; apply hne
              have ha : m 0 + m 1 = m₀ 0 + m₀ 1 := by
                simpa [s₀] using congrArg (fun f : Fin 2 →₀ ℕ => f 0) hsm
              have hc : m 2 = m₀ 2 := by
                simpa [s₀] using congrArg (fun f : Fin 2 →₀ ℕ => f 1) hsm
              ext i; fin_cases i
              · change m 0 = m₀ 0; omega
              · change m 1 = m₀ 1; exact hweq
              · change m 2 = m₀ 2; exact hc
            rw [ite_eq_right (Ne.symm hw_ne)]
          · rw [ite_eq_right hsm, Polynomial.coeff_zero]
        · intro hnot; exact absurd hm₀ hnot
      rw [hmap0_s0, Polynomial.coeff_zero] at hval
      exact (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
        (MvPolynomial.mem_support_iff.mp hm₀)) hval.symm
    have hs₀_mem : s₀ ∈ (ev3 Q).support := MvPolynomial.mem_support_iff.mpr hs₀_ne
    have hle : s₀.sum (fun _ e => e) ≤ (ev3 Q).totalDegree :=
      Finset.le_sup (f := fun f : Fin 2 →₀ ℕ => f.sum (fun _ e => e)) hs₀_mem
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at hle
    have hs0 : s₀ 0 = m₀ 0 + m₀ 1 := rfl
    have hs1 : s₀ 1 = m₀ 2 := rfl
    rw [hs0, hs1] at hle
    omega

/-- Generic specialization bound (`eq:rich3`, middle and left inequalities): if
`(X - c)^r * H = clearedSurfacePullback Q Q.totalDegree` where `Q ∈ K[a, w, c]` (`0 = a, 1 = w,
2 = c`) has `Q.totalDegree ≥ 1` and `¬ (w + a c ∣ Q)` (not the determinant-zero surface), then
`1 ≤ degBC H`, `Q.totalDegree ≤ 2 * degBC H`, and `degY4 H ≤ Q.totalDegree`. -/
theorem surface_degree_bounds {Q : MvPolynomial (Fin 3) K} {H : MvPolynomial Var4 K} {r : ℕ}
    (hQ_ne : Q ≠ 0) (hQ_deg : 1 ≤ Q.totalDegree)
    (hnot_det : ¬ (MvPolynomial.X 1 + MvPolynomial.X 0 * MvPolynomial.X 2 ∣ Q))
    (hlift : (MvPolynomial.X .X - MvPolynomial.X .c) ^ r * H =
      clearedSurfacePullback Q Q.totalDegree) :
    1 ≤ degBC H ∧ Q.totalDegree ≤ 2 * degBC H ∧ degY4 H ≤ Q.totalDegree := by
  classical
  let δ := Q.totalDegree
  let B := MvPolynomial (Fin 2) K
  let E2 := MvPolynomial (Fin 2) B
  let ξ2 : E2 := MvPolynomial.C (MvPolynomial.X 0)
  let η2 : E2 := MvPolynomial.C (MvPolynomial.X 1)
  let a2 : E2 := MvPolynomial.X 0
  let c2 : E2 := MvPolynomial.X 1
  let ev4 : MvPolynomial Var4 K →ₐ[K] E2 := MvPolynomial.aeval (fun
    | .X => ξ2 | .Y => η2 | .b => (η2 - a2) * (ξ2 - c2) | .c => c2)
  let ev3 : MvPolynomial (Fin 3) K →ₐ[K] E2 := MvPolynomial.aeval (fun i : Fin 3 =>
    match i with | ⟨0, _⟩ => a2 | ⟨1, _⟩ => η2 * (ξ2 - c2) - a2 * ξ2 | ⟨2, _⟩ => c2)
  have hev_eq : ev4 (clearedSurfacePullback Q δ) = (ξ2 - c2) ^ δ * ev3 Q :=
    clearedSurfacePullback_eval_eq ξ2 η2 a2 c2 Q le_rfl
  have hnot_dvd : ¬ ((ξ2 - c2) ∣ ev3 Q) := surface_not_dvd_xi_sub_c hnot_det
  have hdeg_ev3 : (ev3 Q).totalDegree = δ := surface_totalDegree_ev3 hQ_ne
  have hev3_ne : ev3 Q ≠ 0 := by
    intro h0; rw [h0, MvPolynomial.totalDegree_zero] at hdeg_ev3; omega
  have hxc_ne : (ξ2 - c2 : E2) ≠ 0 := by
    intro h
    have hc := congrArg (fun p : E2 =>
      MvPolynomial.eval (fun _ : Fin 2 => (0 : K))
        (MvPolynomial.eval (fun i : Fin 2 => match i with | ⟨0, _⟩ => (0 : B) | ⟨1, _⟩ => 1) p)) h
    simp [ξ2, c2] at hc
  have heq_E2 : (ξ2 - c2) ^ r * ev4 H = (ξ2 - c2) ^ δ * ev3 Q := by
    have h := congrArg ev4 hlift
    rw [map_mul, map_pow, show ev4 (MvPolynomial.X .X - MvPolynomial.X .c) = ξ2 - c2 by simp [ev4],
      hev_eq] at h
    exact h
  have hH_ne : H ≠ 0 := by
    intro h0
    rw [h0, map_zero, mul_zero] at heq_E2
    exact mul_ne_zero (pow_ne_zero δ hxc_ne) hev3_ne heq_E2.symm
  have hdegY : degY4 H ≤ δ := by
    rw [← degY4_mul_X_sub_c_pow hH_ne r, hlift]
    exact degY4_clearedSurfacePullback_le le_rfl
  have hdeg_ev4 : (ev4 H).totalDegree ≤ 2 * degBC H := by
    have hsum_deg : ∀ (s : Finset (Var4 →₀ ℕ)) (f : (Var4 →₀ ℕ) → E2),
        (∀ m ∈ s, (f m).totalDegree ≤ 2 * degBC H) → (∑ m ∈ s, f m).totalDegree ≤ 2 * degBC H := by
      intro s f hf
      induction s using Finset.induction with
      | empty => simp
      | insert x s hx ih =>
        rw [Finset.sum_insert hx]
        exact (MvPolynomial.totalDegree_add _ _).trans
          (max_le (hf x (Finset.mem_insert_self x s))
            (ih (fun m hm => hf m (Finset.mem_insert_of_mem hm))))
    conv_lhs => rw [H.as_sum, map_sum]
    refine hsum_deg _ _ (fun m hm => ?_)
    have hm_bc : m .b + m .c ≤ degBC H :=
      Finset.le_sup (f := fun f : Var4 →₀ ℕ => f .b + f .c) hm
    have huniv : (Finset.univ : Finset Var4) = {.X, .Y, .b, .c} := rfl
    rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
      map_mul, map_prod, huniv]
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.prod_insert,
      Finset.prod_singleton, reduceCtorEq, or_self, not_false_eq_true, map_pow, ev4,
      MvPolynomial.aeval_C, MvPolynomial.aeval_X]
    have h1 : ((η2 - a2) * (ξ2 - c2)).totalDegree ≤ 2 := by
      have ha : (η2 - a2).totalDegree ≤ 1 := (MvPolynomial.totalDegree_sub _ _).trans
        (max_le (by simp [η2]) (by simp [a2]))
      have hb : (ξ2 - c2).totalDegree ≤ 1 := (MvPolynomial.totalDegree_sub _ _).trans
        (max_le (by simp [ξ2]) (by simp [c2]))
      exact (MvPolynomial.totalDegree_mul _ _).trans (by omega)
    have hC0 : (algebraMap K E2 (H.coeff m)).totalDegree = 0 := MvPolynomial.totalDegree_C _
    have hξ0 : (ξ2 ^ m .X).totalDegree = 0 := by rw [← map_pow]; exact MvPolynomial.totalDegree_C _
    have hη0 : (η2 ^ m .Y).totalDegree = 0 := by rw [← map_pow]; exact MvPolynomial.totalDegree_C _
    have hbp : (((η2 - a2) * (ξ2 - c2)) ^ m .b).totalDegree ≤ 2 * m .b :=
      (MvPolynomial.totalDegree_pow _ _).trans (by nlinarith)
    have hcp : (c2 ^ m .c).totalDegree ≤ m .c :=
      (MvPolynomial.totalDegree_pow _ _).trans (by simp [c2])
    have hd1 := MvPolynomial.totalDegree_mul (algebraMap K E2 (H.coeff m))
      (ξ2 ^ m .X * (η2 ^ m .Y * (((η2 - a2) * (ξ2 - c2)) ^ m .b * c2 ^ m .c)))
    have hd2 := MvPolynomial.totalDegree_mul (ξ2 ^ m .X)
      (η2 ^ m .Y * (((η2 - a2) * (ξ2 - c2)) ^ m .b * c2 ^ m .c))
    have hd3 := MvPolynomial.totalDegree_mul (η2 ^ m .Y)
      (((η2 - a2) * (ξ2 - c2)) ^ m .b * c2 ^ m .c)
    have hd4 := MvPolynomial.totalDegree_mul (((η2 - a2) * (ξ2 - c2)) ^ m .b) (c2 ^ m .c)
    omega
  have hr_le_δ : r ≤ δ := by
    by_contra hgt
    have hpow : (ξ2 - c2) ^ r = (ξ2 - c2) ^ δ * ((ξ2 - c2) * (ξ2 - c2) ^ (r - δ - 1)) := by
      rw [← pow_succ', ← pow_add]; congr 1; omega
    rw [hpow, mul_assoc] at heq_E2
    have hcancel := mul_left_cancel₀ (pow_ne_zero δ hxc_ne) heq_E2
    exact hnot_dvd ⟨(ξ2 - c2) ^ (r - δ - 1) * ev4 H, by rw [← mul_assoc]; exact hcancel.symm⟩
  have hpow' : (ξ2 - c2) ^ δ = (ξ2 - c2) ^ r * (ξ2 - c2) ^ (δ - r) := by
    rw [← pow_add, Nat.add_sub_of_le hr_le_δ]
  rw [hpow', mul_assoc] at heq_E2
  have hev4_eq : ev4 H = (ξ2 - c2) ^ (δ - r) * ev3 Q :=
    mul_left_cancel₀ (pow_ne_zero r hxc_ne) heq_E2
  have hdeg_ge : δ ≤ (ev4 H).totalDegree := by
    rw [hev4_eq, MvPolynomial.totalDegree_mul_of_isDomain (pow_ne_zero _ hxc_ne) hev3_ne, hdeg_ev3]
    omega
  exact ⟨by omega, by omega, hdegY⟩

end SurfaceDegreeBounds

end Paley.Incidence

end
