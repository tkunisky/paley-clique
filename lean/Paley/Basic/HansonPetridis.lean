/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Data.EReal.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Paley.Frozen.Defs.PaleyCliqueConst
public import Paley.Frozen.Defs.PaleyGraph

import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.RingTheory.Polynomial.Basic
import Paley.Basic.ConferenceMatrix

/-!
# The Hanson–Petridis Bound on the Paley Graph Clique Number

Proves Theorem 6.1 (`thm:hp`, Table 1 Row 4) via Stepanov's auxiliary polynomial and
Lagrange interpolation:
- Every clique of size `k` in `G_p` (`p ≡ 1 (mod 4)` prime) satisfies `k (k - 1) ≤ (p - 1) / 2`.
- Consequently `ω(G_p) ≤ (1 + √(2p - 1)) / 2` and `paleyCliqueConst ≤ 1 / √2`.
-/

public section

namespace Paley.Basic

open Finset Polynomial

section LagrangeIdentity

variable {F : Type*} [Field F] [DecidableEq F]

/-- Weights `w_a = (-1)^(|A| - 1) * leadingCoeff (Lagrange.basis A id a)`. -/
private noncomputable def lagrangeWeight (A : Finset F) (a : F) : F :=
  (-1 : F) ^ (A.card - 1) * (Lagrange.basis A id a).leadingCoeff

/-- Key Lagrange interpolation identity: for any nonempty `A : Finset F`, `x : F`, and
`0 ≤ j ≤ |A| - 1`, `∑ a ∈ A, w_a (x - a)^j` is `0` for `j < |A| - 1` and `1` for `j = |A| - 1`. -/
private lemma sum_lagrangeWeight_sub_pow (A : Finset F) (hA : A.Nonempty) (x : F) {j : ℕ}
    (hj : j ≤ A.card - 1) :
    ∑ a ∈ A, lagrangeWeight A a * (x - a) ^ j = if j = A.card - 1 then 1 else 0 := by
  have hinj : Set.InjOn (id : F → F) A := Function.injective_id.injOn
  let Q : F[X] := (X - C x) ^ j
  have hQdeg : Q.degree < A.card := by
    have hnat : Q.natDegree = j := by
      simp [Q]
    have hQne : Q ≠ 0 := pow_ne_zero j (X_sub_C_ne_zero x)
    rw [degree_eq_natDegree hQne, hnat]
    have hpos : 0 < A.card := hA.card_pos
    exact_mod_cast (show j < A.card by omega)
  have hinterp : Q = Lagrange.interpolate A id (fun a => Q.eval a) :=
    Lagrange.eq_interpolate hinj hQdeg
  -- Compare coefficients of `X ^ (A.card - 1)` on both sides
  have hcoeff := congrArg (fun P : F[X] => P.coeff (A.card - 1)) hinterp.symm
  rw [Lagrange.interpolate_apply, ← lcoeff_apply, map_sum] at hcoeff
  simp only [lcoeff_apply] at hcoeff
  have hrhs : ∀ a ∈ A,
      (C (Q.eval a) * Lagrange.basis A id a).coeff (A.card - 1) =
        (a - x) ^ j * (Lagrange.basis A id a).leadingCoeff := by
    intro a ha
    rw [coeff_C_mul]
    have hdeg : (Lagrange.basis A id a).natDegree = A.card - 1 :=
      Lagrange.natDegree_basis hinj ha
    rw [← hdeg, coeff_natDegree]
    simp [Q, eval_pow, eval_sub, eval_X, eval_C]
  rw [Finset.sum_congr rfl hrhs] at hcoeff
  -- LHS of `hcoeff` is `(-1)^j * (-1)^(A.card - 1) * ∑ w_a (x - a)^j`
  have hlhs_eq : ∑ a ∈ A, (a - x) ^ j * (Lagrange.basis A id a).leadingCoeff =
      (-1 : F) ^ (A.card - 1) * (-1 : F) ^ j *
        ∑ a ∈ A, lagrangeWeight A a * (x - a) ^ j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    have hsub : a - x = (-1 : F) * (x - a) := by ring
    have hsign : (-1 : F) ^ (A.card - 1) * (-1 : F) ^ (A.card - 1) = 1 := by
      rw [← mul_pow]; norm_num
    rw [lagrangeWeight, hsub, mul_pow]
    calc (-1 : F) ^ j * (x - a) ^ j * (Lagrange.basis A id a).leadingCoeff
        = ((-1 : F) ^ (A.card - 1) * (-1 : F) ^ (A.card - 1)) *
            ((-1 : F) ^ j * (x - a) ^ j * (Lagrange.basis A id a).leadingCoeff) := by
          rw [hsign, one_mul]
      _ = (-1 : F) ^ (A.card - 1) * (-1 : F) ^ j *
            ((-1 : F) ^ (A.card - 1) * (Lagrange.basis A id a).leadingCoeff * (x - a) ^ j) := by
          ring
  rw [hlhs_eq] at hcoeff
  -- RHS of `hcoeff` is `Q.coeff (A.card - 1)`
  have hQcoeff : Q.coeff (A.card - 1) = if j = A.card - 1 then 1 else 0 := by
    by_cases hjeq : j = A.card - 1
    · simp only [hjeq, ↓reduceIte, Q]
      have hmon : ((X - C x) ^ (A.card - 1)).Monic := (monic_X_sub_C x).pow (A.card - 1)
      have hdeg : ((X - C x) ^ (A.card - 1)).natDegree = A.card - 1 := by
        simp [natDegree_pow]
      simpa [hdeg] using hmon.coeff_natDegree
    · simp only [hjeq, ↓reduceIte, Q]
      apply coeff_eq_zero_of_natDegree_lt
      rw [natDegree_pow, natDegree_X_sub_C, mul_one]
      omega
  rw [hQcoeff] at hcoeff
  by_cases hjeq : j = A.card - 1
  · rw [hjeq] at hcoeff ⊢
    simp only [↓reduceIte] at hcoeff ⊢
    have hsign : (-1 : F) ^ (A.card - 1) * (-1 : F) ^ (A.card - 1) = 1 := by
      rw [← mul_pow]; norm_num
    rwa [hsign, one_mul] at hcoeff
  · simp only [hjeq, ↓reduceIte] at hcoeff ⊢
    have hne : (-1 : F) ^ (A.card - 1) * (-1 : F) ^ j ≠ 0 := by
      exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
        (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
    exact (mul_eq_zero.mp hcoeff).resolve_left hne

end LagrangeIdentity

section HansonPetridisProof

/-- Stepanov's auxiliary-polynomial proof of the Hanson–Petridis clique bound:
for any prime `p ≡ 1 (mod 4)` and any `k`-clique `A` in `G_p`, `k (k - 1) ≤ (p - 1) / 2`. -/
theorem hansonPetridis_clique_sq_le (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 1)
    {k : ℕ} {A : Finset (ZMod p)}
    (hA : (paleyGraph (ZMod p) (by simpa [ZMod.card] using hp4)).IsNClique k A) :
    k * (k - 1) ≤ (p - 1) / 2 := by
  by_cases hk : k < 2
  · have : k * (k - 1) = 0 := by
      rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl <;> simp
    rw [this]
    exact Nat.zero_le _
  push Not at hk
  have hp_prime : p.Prime := Fact.out
  have hq : Fintype.card (ZMod p) % 4 = 1 := by simpa [ZMod.card] using hp4
  have h2 : ringChar (ZMod p) ≠ 2 := ringChar_ne_two_of_card_mod_four hq
  have hp5 : 5 ≤ p := by
    have := card_ge_five_of_card_mod_four (K := ZMod p) hq
    simpa [ZMod.card] using this
  have hksq : k ^ 2 ≤ p := by
    simpa [ZMod.card] using paleyGraph_isNClique_sq_le (K := ZMod p) hq hA
  set d : ℕ := (p - 1) / 2
  have hd_eq : 2 * d = p - 1 := by omega
  have hd_half : Fintype.card (ZMod p) / 2 = d := by
    rw [ZMod.card]; omega
  have hdk_lt_p : d + k - 1 < p := by
    have hk_le : 2 * k ≤ p + 1 := by nlinarith
    omega
  have hAne : A.Nonempty := Finset.card_pos.mp (by rw [hA.card_eq]; omega)
  let w : ZMod p → ZMod p := lagrangeWeight A
  have hw : ∀ x : ZMod p, ∀ j : ℕ, j ≤ k - 1 →
      ∑ a ∈ A, w a * (x - a) ^ j = if j = k - 1 then 1 else 0 := by
    intro x j hj
    have hj' : j ≤ A.card - 1 := by rw [hA.card_eq]; exact hj
    simpa [w, hA.card_eq] using sum_lagrangeWeight_sub_pow A hAne x hj'
  -- Define the Stepanov auxiliary polynomial `R(X) = -1 + ∑ a ∈ A, w_a (X - a)^(d + k - 1)`
  let R : (ZMod p)[X] := -1 + ∑ a ∈ A, C (w a) * (X - C a) ^ (d + k - 1)
  have hsum_coeff : ∀ (S : Finset (ZMod p)) (g : ZMod p → (ZMod p)[X]) (m : ℕ),
      (∑ a ∈ S, g a).coeff m = ∑ a ∈ S, (g a).coeff m := fun S g m => by
    simp [← lcoeff_apply]
  -- Helper for coefficient of `(X + C c)^n`
  have hcoeff_X_add_C_pow : ∀ (c : ZMod p) (n m : ℕ),
      ((X + C c) ^ n).coeff m = (n.choose m : ZMod p) * c ^ (n - m) := by
    intro c n m
    rw [add_pow, ← lcoeff_apply, map_sum]
    simp only [lcoeff_apply]
    by_cases hm : m ≤ n
    · rw [Finset.sum_eq_single m]
      · rw [mul_assoc, ← C_pow, ← C_eq_natCast, ← C_mul, mul_comm (X ^ m), coeff_C_mul,
          coeff_X_pow_self, mul_one, mul_comm]
      · intro i _ him
        rw [mul_assoc, ← C_pow, ← C_eq_natCast, ← C_mul, mul_comm (X ^ i), coeff_C_mul,
          coeff_X_pow]
        simp [Ne.symm him]
      · intro hnot
        exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hm)) hnot
    · push Not at hm
      rw [Nat.choose_eq_zero_of_lt hm, Nat.cast_zero, zero_mul]
      refine Finset.sum_eq_zero (fun i hi => ?_)
      have hi_ne : m ≠ i := by
        have := Finset.mem_range.mp hi
        omega
      rw [mul_assoc, ← C_pow, ← C_eq_natCast, ← C_mul, mul_comm (X ^ i), coeff_C_mul,
        coeff_X_pow]
      simp [hi_ne]
  -- 1. Degree of `R` is `d` and `R ≠ 0`
  have hR_coeff_hi : ∀ m : ℕ, d < m → R.coeff m = 0 := by
    intro m hm
    have hm0 : m ≠ 0 := by omega
    simp only [R, coeff_add, coeff_neg, coeff_one, hm0, ↓reduceIte, neg_zero, zero_add]
    rw [hsum_coeff]
    have hterm : ∀ a ∈ A, (C (w a) * (X - C a) ^ (d + k - 1)).coeff m =
        ((d + k - 1).choose m : ZMod p) * (w a * (0 - a) ^ (d + k - 1 - m)) := by
      intro a _
      have hsub : X - C a = X + C (0 - a) := by simp [sub_eq_add_neg]
      rw [coeff_C_mul, hsub, hcoeff_X_add_C_pow]
      ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    by_cases hle : m ≤ d + k - 1
    · have hj_lt : d + k - 1 - m < k - 1 := by omega
      rw [hw 0 (d + k - 1 - m) (le_of_lt hj_lt)]
      simp [ne_of_lt hj_lt]
    · push Not at hle
      rw [Nat.choose_eq_zero_of_lt hle, Nat.cast_zero, zero_mul]
  have hR_coeff_d : R.coeff d = ((d + k - 1).choose d : ZMod p) := by
    have hd0 : d ≠ 0 := by omega
    simp only [R, coeff_add, coeff_neg, coeff_one, hd0, ↓reduceIte, neg_zero, zero_add]
    rw [hsum_coeff]
    have hterm : ∀ a ∈ A, (C (w a) * (X - C a) ^ (d + k - 1)).coeff d =
        ((d + k - 1).choose d : ZMod p) * (w a * (0 - a) ^ (k - 1)) := by
      intro a _
      have hsub : X - C a = X + C (0 - a) := by simp [sub_eq_add_neg]
      have hexp : d + k - 1 - d = k - 1 := by omega
      rw [coeff_C_mul, hsub, hcoeff_X_add_C_pow, hexp]
      ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, hw 0 (k - 1) le_rfl]
    simp
  have hchoose_ne : ((d + k - 1).choose d : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro hdvd
    have hfac : (d + k - 1).choose d ∣ (d + k - 1).factorial := by
      refine ⟨d.factorial * (d + k - 1 - d).factorial, ?_⟩
      have hle_dk : d ≤ d + k - 1 := by omega
      have hmul := Nat.choose_mul_factorial_mul_factorial hle_dk
      linarith [mul_assoc ((d + k - 1).choose d) d.factorial (d + k - 1 - d).factorial]
    have hp_dvd_fac : p ∣ (d + k - 1).factorial := dvd_trans hdvd hfac
    have hle := (Nat.Prime.dvd_factorial hp_prime).mp hp_dvd_fac
    omega
  have hR_ne : R ≠ 0 := by
    intro h0
    have := congrArg (fun P : (ZMod p)[X] => P.coeff d) h0
    rw [hR_coeff_d, coeff_zero] at this
    exact hchoose_ne this
  have hR_natDeg : R.natDegree = d := by
    apply le_antisymm
    · exact Polynomial.natDegree_le_iff_coeff_eq_zero.mpr hR_coeff_hi
    · exact Polynomial.le_natDegree_of_ne_zero (by rw [hR_coeff_d]; exact hchoose_ne)
  -- 2. For every `x ∈ A`, `(X - C x)^(k - 1) ∣ R`
  have hdiv_each : ∀ x ∈ A, (X - C x) ^ (k - 1) ∣ R := by
    intro x hx
    have hcomp_eq : R.comp (X + C x) =
        -1 + ∑ a ∈ A, C (w a) * (X + C (x - a)) ^ (d + k - 1) := by
      simp only [R, add_comp, neg_comp, one_comp]
      congr 1
      change (Polynomial.compRingHom (X + C x)) (∑ a ∈ A, C (w a) * (X - C a) ^ (d + k - 1)) = _
      rw [map_sum]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      change (C (w a) * (X - C a) ^ (d + k - 1)).comp (X + C x) = _
      simp only [mul_comp, C_comp, pow_comp, sub_comp, X_comp]
      congr 2
      rw [map_sub]
      ring
    have hpow_drop : ∀ a ∈ A, ∀ e : ℕ, 1 ≤ e → (x - a) ^ (d + e) = (x - a) ^ e := by
      intro a ha e he
      by_cases hax : x = a
      · subst hax
        rw [sub_self, zero_pow (by omega), zero_pow (by omega)]
      · have hadj : (paleyGraph (ZMod p) hq).Adj x a := hA.isClique hx ha hax
        have hsq : (x - a) ^ d = 1 := by
          rw [← hd_half]
          exact (FiniteField.isSquare_iff h2 (sub_ne_zero.mpr hax)).mp hadj.2
        rw [pow_add, hsq, one_mul]
    have hcoeff_lt : ∀ m : ℕ, m < k - 1 → (R.comp (X + C x)).coeff m = 0 := by
      intro m hm
      rw [hcomp_eq, coeff_add, coeff_neg, coeff_one, hsum_coeff]
      have hterm : ∀ a ∈ A, (C (w a) * (X + C (x - a)) ^ (d + k - 1)).coeff m =
          ((d + k - 1).choose m : ZMod p) * (w a * (x - a) ^ (k - 1 - m)) := by
        intro a ha
        rw [coeff_C_mul, hcoeff_X_add_C_pow]
        have hexp : d + k - 1 - m = d + (k - 1 - m) := by omega
        rw [hexp, hpow_drop a ha (k - 1 - m) (by omega)]
        ring
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
      by_cases hm0 : m = 0
      · subst hm0
        simp only [↓reduceIte, Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero]
        rw [hw x (k - 1) le_rfl]
        simp
      · simp only [hm0, ↓reduceIte, neg_zero, zero_add]
        have hj_lt : k - 1 - m < k - 1 := by omega
        rw [hw x (k - 1 - m) (le_of_lt hj_lt)]
        simp [ne_of_lt hj_lt]
    have hXdiv : X ^ (k - 1) ∣ R.comp (X + C x) := by
      rw [Polynomial.X_pow_dvd_iff]
      exact hcoeff_lt
    rcases hXdiv with ⟨Q, hQ⟩
    refine ⟨Q.comp (X - C x), ?_⟩
    have hcomp_back := congrArg (fun P : (ZMod p)[X] => P.comp (X - C x)) hQ
    simp only [comp_assoc, add_comp, X_comp, C_comp, sub_add_cancel, comp_X, mul_comp,
      pow_comp] at hcomp_back
    exact hcomp_back
  -- 3. Product of `(X - C x)^(k - 1)` over `x ∈ A` divides `R`
  have hprod_div : (∏ x ∈ A, (X - C x) ^ (k - 1)) ∣ R := by
    refine Finset.prod_dvd_of_coprime ?_ hdiv_each
    intro x _ y _ hxy
    exact (Polynomial.isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr
      (sub_ne_zero.mpr hxy))).pow
  have hprod_deg : (∏ x ∈ A, (X - C x) ^ (k - 1)).natDegree = k * (k - 1) := by
    have hne : ∀ x ∈ A, (X - C x) ^ (k - 1) ≠ 0 :=
      fun x _ => pow_ne_zero _ (X_sub_C_ne_zero x)
    rw [natDegree_prod A _ hne]
    have hdeg1 : ∀ x ∈ A, ((X - C x) ^ (k - 1)).natDegree = k - 1 := by
      intro x _
      rw [natDegree_pow, natDegree_X_sub_C, mul_one]
    rw [Finset.sum_congr rfl hdeg1, Finset.sum_const, hA.card_eq, smul_eq_mul]
  calc k * (k - 1) = (∏ x ∈ A, (X - C x) ^ (k - 1)).natDegree := hprod_deg.symm
    _ ≤ R.natDegree := Polynomial.natDegree_le_of_dvd hprod_div hR_ne
    _ = d := hR_natDeg

theorem hansonPetridis_cliqueNum_le (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 1) :
    ((paleyGraph (ZMod p) (by simpa [ZMod.card] using hp4)).cliqueNum : ℝ) ≤
      (1 + Real.sqrt (2 * (p : ℝ) - 1)) / 2 := by
  let G := paleyGraph (ZMod p) (by simpa [ZMod.card] using hp4)
  obtain ⟨A, hA⟩ := G.exists_isNClique_cliqueNum
  have hk : G.cliqueNum * (G.cliqueNum - 1) ≤ (p - 1) / 2 :=
    hansonPetridis_clique_sq_le p hp4 hA
  have hp1 : 1 ≤ p := by
    have hp_prime : p.Prime := Fact.out
    exact hp_prime.one_le
  have h4 : 4 * (G.cliqueNum * (G.cliqueNum - 1)) ≤ 2 * (p - 1) := by omega
  set k := G.cliqueNum
  have hsq : (2 * (k : ℝ) - 1) ^ 2 ≤ 2 * (p : ℝ) - 1 := by
    by_cases hk0 : k = 0
    · rw [hk0]
      simp only [Nat.cast_zero, mul_zero, zero_sub, even_two, Even.neg_pow, one_pow]
      have hpR : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp1
      linarith
    · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
      have h4R : (4 : ℝ) * ((k : ℝ) * ((k : ℝ) - 1)) ≤ 2 * ((p : ℝ) - 1) := by
        have h4Z : (4 : ℤ) * ((k : ℤ) * ((k : ℤ) - 1)) ≤ 2 * ((p : ℤ) - 1) := by
          zify [hk1, hp1] at h4
          exact h4
        exact_mod_cast h4Z
      nlinarith
  have hle_sqrt : 2 * (k : ℝ) - 1 ≤ Real.sqrt (2 * (p : ℝ) - 1) := by
    calc 2 * (k : ℝ) - 1 ≤ |2 * (k : ℝ) - 1| := le_abs_self _
      _ = Real.sqrt ((2 * (k : ℝ) - 1) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
      _ ≤ Real.sqrt (2 * (p : ℝ) - 1) := Real.sqrt_le_sqrt hsq
  linarith

theorem paleyCliqueConst_le_inv_sqrt_two :
    paleyCliqueConst ≤ ((1 / Real.sqrt 2 : ℝ) : EReal) := by
  -- Show `paleyCliqueConst ≤ (1 / √2 + ε : EReal)` for every `ε > 0`
  have h_eps : ∀ ε : ℝ, 0 < ε → paleyCliqueConst ≤ ((1 / Real.sqrt 2 + ε : ℝ) : EReal) := by
    intro ε hε
    obtain ⟨P₀, hP₀⟩ := exists_nat_gt (1 / (2 * ε) ^ 2)
    refine paleyCliqueConst_le_of_eventually (1 / Real.sqrt 2 + ε) ⟨max P₀ 5, ?_⟩
    intro p _ hp4 hp_ge
    have hp_pos : (0 : ℝ) < (p : ℝ) := by
      have : 5 ≤ p := le_trans (le_max_right _ _) hp_ge
      positivity
    have hsqrt_p : 0 < Real.sqrt (p : ℝ) := Real.sqrt_pos.mpr hp_pos
    have hcl := hansonPetridis_cliqueNum_le p hp4
    have h2p : Real.sqrt (2 * (p : ℝ) - 1) ≤ Real.sqrt (2 * (p : ℝ)) :=
      Real.sqrt_le_sqrt (by linarith)
    have hdiv1 : Real.sqrt (2 * (p : ℝ)) / (2 * Real.sqrt (p : ℝ)) = 1 / Real.sqrt 2 := by
      rw [Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2)]
      have hs2 : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by positivity))
      have hsp : Real.sqrt (p : ℝ) ≠ 0 := ne_of_gt hsqrt_p
      field_simp [hs2, hsp]
      rw [Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2)]
    have hdiv2 : 1 / (2 * Real.sqrt (p : ℝ)) ≤ ε := by
      have hp_gt : 1 / (2 * ε) ^ 2 < (p : ℝ) :=
        lt_of_lt_of_le hP₀ (by exact_mod_cast le_trans (le_max_left _ _) hp_ge)
      have hsq_lt : 1 / (2 * ε) < Real.sqrt (p : ℝ) := by
        have hpos2e : 0 < 2 * ε := by positivity
        rw [← Real.sqrt_sq (by positivity : 0 ≤ 1 / (2 * ε)), div_pow, one_pow]
        exact Real.sqrt_lt_sqrt (by positivity) hp_gt
      have hmul : 1 < 2 * ε * Real.sqrt (p : ℝ) := by
        have h2e : 0 < 2 * ε := by positivity
        have := (div_lt_iff₀ h2e).mp hsq_lt
        linarith
      rw [div_le_iff₀ (by positivity : 0 < 2 * Real.sqrt (p : ℝ))]
      linarith
    calc ((paleyGraph (ZMod p) (by simpa [ZMod.card] using hp4)).cliqueNum : ℝ) / Real.sqrt (p : ℝ)
        ≤ ((1 + Real.sqrt (2 * (p : ℝ) - 1)) / 2) / Real.sqrt (p : ℝ) :=
          div_le_div_of_nonneg_right hcl (le_of_lt hsqrt_p)
      _ = 1 / (2 * Real.sqrt (p : ℝ)) +
            Real.sqrt (2 * (p : ℝ) - 1) / (2 * Real.sqrt (p : ℝ)) := by ring
      _ ≤ ε + Real.sqrt (2 * (p : ℝ)) / (2 * Real.sqrt (p : ℝ)) := by
          gcongr
      _ = 1 / Real.sqrt 2 + ε := by rw [hdiv1]; ring
  -- Pass `ε ↓ 0` in `EReal`
  by_contra hlt
  push Not at hlt
  rcases EReal.exists_between_coe_real hlt with ⟨r, hr1, hr2⟩
  have hr_gt : 1 / Real.sqrt 2 < r := EReal.coe_lt_coe_iff.mp hr1
  have hle := h_eps (r - 1 / Real.sqrt 2) (sub_pos.mpr hr_gt)
  rw [add_sub_cancel] at hle
  exact not_lt_of_ge hle hr2

end HansonPetridisProof

end Paley.Basic

end
