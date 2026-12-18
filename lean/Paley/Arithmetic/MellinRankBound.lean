/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Frozen.Defs.JacobiPhase
public import Paley.Frozen.Defs.MellinAdjEig
public import Paley.Frozen.Defs.MellinSignedSum
import Paley.Basic.ConferenceMatrix
import Mathlib.NumberTheory.MulChar.Lemmas
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Rank bounds and exceptional Mellin characters

The rank estimate sums the two recurrences of Appendix C.1.
For the quadratic twist, two changes of variables express the signed sum as
the sum of the squares of the two quartic Jacobi phases.
-/

public section

namespace Paley.Arithmetic

open Finset Paley.Basic

private lemma rank_step (a : ℕ → ℝ) (b c : ℝ) (h₀ : a 0 ≤ b)
    (h₁ : a 1 ≤ 2 * a 0 + 2 * c)
    (h₂ : ∀ k : ℕ, a (k + 2) - 2 * a (k + 1) + a k ≤ 2 * (k + 2 : ℝ) * c)
    (k : ℕ) : a k ≤ (k + 1 : ℝ) * (b + k * (k + 2 : ℝ) * c / 3) := by
  have diff (i : ℕ) : a (i + 1) - a i ≤ b + (i + 1 : ℝ) * (i + 2 : ℝ) * c := by
    induction i with
    | zero => norm_num; linarith
    | succ i ih =>
      push_cast
      linarith only [ih, h₂ i]
  induction k with
  | zero => simpa
  | succ k ih =>
    push_cast
    linarith only [ih, diff k]

/-- Sum the second differences in the second index along the row at zero. -/
theorem clebschGordan_rank_zero_m (r : ℕ → ℕ → ℤ → ℝ)
    (h₀ : ∀ j, r 0 0 j ≤ |(j : ℝ)|)
    (h₁ : ∀ j, r 0 1 j ≤ 2 * r 0 0 j + 2)
    (h₂ : ∀ n j, r 0 (n + 2) j - 2 * r 0 (n + 1) j + r 0 n j ≤ 2 * (n + 2 : ℝ))
    (n : ℕ) (j : ℤ) :
    r 0 n j ≤ (n + 1 : ℝ) * (|(j : ℝ)| + n * (n + 2 : ℝ) / 3) := by
  simpa only [mul_one] using rank_step (fun k => r 0 k j) |(j : ℝ)| 1 (h₀ j)
    (by simpa using h₁ j) (fun k => by simpa using h₂ k j) n

/-- The Clebsch–Gordan rank estimate of Appendix C.1, with both indices free. -/
theorem clebschGordan_rank_bound (r : ℕ → ℕ → ℤ → ℝ)
    (h₀ : ∀ j, r 0 0 j ≤ |(j : ℝ)|)
    (hn₁ : ∀ j, r 0 1 j ≤ 2 * r 0 0 j + 2)
    (hn₂ : ∀ n j, r 0 (n + 2) j - 2 * r 0 (n + 1) j + r 0 n j ≤ 2 * (n + 2 : ℝ))
    (hm₁ : ∀ n j, r 1 n j ≤ 2 * r 0 n j + 2 * (n + 1 : ℝ))
    (hm₂ : ∀ m n j, r (m + 2) n j - 2 * r (m + 1) n j + r m n j ≤
      2 * (m + 2 : ℝ) * (n + 1 : ℝ))
    (m n : ℕ) (j : ℤ) :
    r m n j ≤ (m + 1 : ℝ) * (n + 1 : ℝ) *
      (|(j : ℝ)| + (m * (m + 2 : ℝ) + n * (n + 2 : ℝ)) / 3) := by
  refine (rank_step (fun k => r k n j) _ (n + 1)
    (clebschGordan_rank_zero_m r h₀ hn₁ hn₂ n j) (hm₁ n j) (fun k => hm₂ k n j) m).trans_eq ?_
  ring

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

local notation "χ" => MulChar.ringHomComp (quadraticChar K) (Int.castRingHom ℂ)

private lemma chi_sub (hq : Fintype.card K % 4 = 1) (x y : K) :
    χ (x - y) = χ (y - x) := by
  simp only [MulChar.ringHomComp_apply, quadraticChar_sub_comm hq x y]

private lemma chi_sq {a : K} (ha : a ≠ 0) : χ (a ^ 2) = 1 := by
  simp [quadraticChar_sq_one' ha]

private lemma chi_sum (hq : Fintype.card K % 4 = 1) : ∑ x : K, χ x = 0 := by
  rw [show (∑ x : K, χ x) = (Int.castRingHom ℂ) (∑ x : K, quadraticChar K x) by
    rw [map_sum]; rfl, quadraticChar_sum_zero (ringChar_ne_two_of_card_mod_four hq), map_zero]

private lemma chi_pair (hq : Fintype.card K % 4 = 1) {a b : K} (h : a ≠ b) :
    ∑ x : K, χ ((x - a) * (x - b)) = -1 := by
  simp_rw [map_mul, chi_sub hq _ a]
  simpa only [map_sum, map_mul, map_neg, map_one, MulChar.ringHomComp_apply] using
    congrArg (Int.castRingHom ℂ) (sum_quadraticChar_mul_sub hq h)

private lemma sum_squares (hq : Fintype.card K % 4 = 1) (f : K → ℂ) :
    ∑ v : K, f (v ^ 2) = ∑ x : K, (χ x + 1) * f x := by
  rw [← sum_fiberwise' univ (fun v : K => v ^ 2) f]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_const, nsmul_eq_mul]
  congr 1
  have h := quadraticChar_card_sqrts (ringChar_ne_two_of_card_mod_four hq) x
  rw [Set.toFinset_ofPred] at h
  simpa using congrArg (Int.castRingHom ℂ) h

private lemma signed_full (hq : Fintype.card K % 4 = 1) (η : MulChar K ℂ) :
    mellinSignedSum K hq η = (Fintype.card K : ℂ)⁻¹ *
      ∑ t : K, ∑ z : K, η t * χ ((1 - t) * (z * (z - 1) * (z - t))) := by
  unfold mellinSignedSum
  rw [sum_erase_eq_sub (by simp), sum_erase_eq_sub (mem_univ _)]
  simp only [sub_self, sum_const_zero, Int.cast_zero, mul_zero, zero_mul,
    MulChar.map_zero, sub_zero, mul_sum, map_mul, MulChar.ringHomComp_apply, eq_intCast,
    Int.cast_mul, mul_assoc]

private lemma trivial_inner (hq : Fintype.card K % 4 = 1) (z : K) :
    ∑ t : K, (1 : MulChar K ℂ) t * χ ((1 - t) * (z * (z - 1) * (z - t))) =
      χ (z * (z - 1)) * (-1 - χ z) := by
  by_cases hz : z = 1
  · simp [hz]
  rw [← add_sum_erase _ _ (mem_univ (0 : K))]
  have h : ∑ t ∈ univ.erase (0 : K), χ ((t - 1) * (t - z)) = -1 - χ z := by
    rw [sum_erase_eq_sub (mem_univ _), chi_pair hq (Ne.symm hz)]
    simp
  rw [MulChar.map_zero, zero_mul, zero_add, ← h, mul_sum]
  refine sum_congr rfl fun t ht => ?_
  rw [MulChar.one_apply (isUnit_iff_ne_zero.mpr (mem_erase.mp ht).left), one_mul, ← map_mul]
  congr 1
  ring

/-- The unnormalized sum at the trivial character equals two. -/
theorem mellinSignedSum_one_eq (hq : Fintype.card K % 4 = 1) :
    mellinSignedSum K hq 1 = 2 / (Fintype.card K : ℂ) := by
  have h₁ : ∑ z : K, χ (z * (z - 1)) = -1 := by
    simpa only [sub_zero] using chi_pair hq (zero_ne_one : (0 : K) ≠ 1)
  have h₂ : ∑ z : K, χ (z * (z - 1)) * χ z = -1 := by
    rw [← add_sum_erase _ _ (mem_univ (0 : K)), MulChar.map_zero, mul_zero, zero_add]
    have h : ∑ z : K, χ (z - 1) = 0 :=
      (Fintype.sum_equiv (Equiv.subRight 1) _ (fun x : K => χ x) fun _ => rfl).trans
        (chi_sum hq)
    calc
      _ = ∑ z ∈ univ.erase (0 : K), χ (z - 1) := by
        refine sum_congr rfl fun z hz => ?_
        rw [← map_mul, show z * (z - 1) * z = z ^ 2 * (z - 1) by ring,
          map_mul, chi_sq (mem_erase.mp hz).left, one_mul]
      _ = -1 := by
        rw [sum_erase_eq_sub (mem_univ _), h, chi_sub hq 0 1]
        simp
  rw [signed_full, sum_comm]
  simp_rw [trivial_inner hq, mul_sub (α := ℂ), mul_neg_one]
  rw [sum_sub_distrib, sum_neg_distrib, h₁, h₂, div_eq_inv_mul]
  ring

/-- The exact norm at the trivial character. -/
theorem norm_mellinSignedSum_one_eq (hq : Fintype.card K % 4 = 1) :
    ‖mellinSignedSum K hq 1‖ = 2 / (Fintype.card K : ℝ) := by
  rw [mellinSignedSum_one_eq, norm_div, Complex.norm_natCast, Complex.norm_ofNat]

/-- The uniform bound at the trivial character. -/
theorem norm_mellinSignedSum_one_le (hq : Fintype.card K % 4 = 1) :
    ‖mellinSignedSum K hq 1‖ ≤ 2 := by
  rw [norm_mellinSignedSum_one_eq]
  exact div_le_self (by norm_num) (by exact_mod_cast Fintype.card_pos (α := K))

private lemma chi_conj (x : K) : starRingEnd ℂ (χ x) = χ x := by
  simp

omit [Fintype K] [DecidableEq K] in
private lemma char_conj [Finite K] (η : MulChar K ℂ) (x : K) : starRingEnd ℂ (η x) = η⁻¹ x :=
  MulChar.star_apply' η x

/-- Complex conjugation inverts the character in the signed Mellin sum. -/
theorem mellinSignedSum_conj (hq : Fintype.card K % 4 = 1) (η : MulChar K ℂ) :
    starRingEnd ℂ (mellinSignedSum K hq η) = mellinSignedSum K hq η⁻¹ := by
  simp only [signed_full, map_mul, map_sum, map_inv₀, map_natCast, chi_conj, char_conj η]

/-- Inversion fixes the signed kernel because the rescaling contributes a fourth power. -/
theorem mellinSignedSum_inv (hq : Fintype.card K % 4 = 1) (η : MulChar K ℂ) :
    mellinSignedSum K hq η⁻¹ = mellinSignedSum K hq η := by
  rw [signed_full, signed_full]
  congr 1
  refine Fintype.sum_equiv (Equiv.inv K) _ _ fun t => ?_
  simp only [Equiv.inv_apply, MulChar.inv_apply']
  by_cases ht : t = 0
  · simp [ht]
  refine Fintype.sum_equiv (Equiv.mulRight₀ t⁻¹ (inv_ne_zero ht)) _ _ fun z => ?_
  simp only [Equiv.mulRight₀_apply]
  have he : (1 - t⁻¹) * (z * t⁻¹ * (z * t⁻¹ - 1) * (z * t⁻¹ - t⁻¹)) =
      (t - 1) * (z * (z - 1) * (z - t)) * (t⁻¹ ^ 2) ^ 2 := by
    field_simp
  rw [he, map_mul, chi_sub hq 1 t, map_mul χ _ ((t⁻¹ ^ 2) ^ 2),
    chi_sq (pow_ne_zero _ (inv_ne_zero ht)), mul_one, map_mul χ (t - 1) (z * (z - 1) * (z - t))]

/-- Every signed Mellin coefficient is real, including the quadratic twist. -/
theorem mellinSignedSum_real_of_quad (hq : Fintype.card K % 4 = 1) (η : MulChar K ℂ) :
    starRingEnd ℂ (mellinSignedSum K hq η) = mellinSignedSum K hq η := by
  rw [mellinSignedSum_conj, mellinSignedSum_inv]

private lemma jacobi_conj (η : MulChar K ℂ) :
    starRingEnd ℂ (jacobiSum η χ) = jacobiSum η⁻¹ χ := by
  simp only [jacobiSum, map_sum, map_mul, char_conj η, chi_conj]

private lemma jacobi_inv_twist (hq : Fintype.card K % 4 = 1) (η : MulChar K ℂ) :
    jacobiSum η⁻¹ χ = jacobiSum (η * χ) χ := by
  unfold jacobiSum
  refine Fintype.sum_equiv (Equiv.inv K) _ _ fun t => ?_
  simp only [MulChar.inv_apply', Equiv.inv_apply, MulChar.mul_apply]
  by_cases ht : t = 0
  · simp [ht, MulChar.map_zero]
  rw [mul_assoc, ← map_mul, show t⁻¹ * (1 - t⁻¹) = (t - 1) * t⁻¹ ^ 2 by
    field_simp, map_mul, chi_sq (inv_ne_zero ht), mul_one, chi_sub hq]

/-- Restricting the kernel to nonzero squares takes the real part of the Jacobi phase.
This includes both extensions of the trivial character on squares. -/
theorem mellinAdjEig_eq_re_jacobiPhase (hq : Fintype.card K % 4 = 1) (η : MulChar K ℂ) :
    mellinAdjEig K hq η = ((jacobiPhase K hq η).re : ℂ) := by
  classical
  have h : 2 * ∑ t ∈ univ.filter (fun t : K => t ≠ 0 ∧ IsSquare t), χ (1 - t) * η t =
      jacobiSum η χ + jacobiSum (η * χ) χ := by
    rw [jacobiSum, jacobiSum, ← sum_add_distrib, sum_filter, mul_sum]
    refine sum_congr rfl fun t _ => ?_
    by_cases ht : t = 0
    · simp [ht, MulChar.map_zero]
    by_cases hs : IsSquare t
    · simp [ht, hs, (quadraticChar_one_iff_isSquare ht).mpr hs]
      ring
    · simp [ht, hs, quadraticChar_neg_one_iff_not_isSquare.mpr hs]
  have ha := Complex.add_conj (jacobiPhase K hq η)
  rw [jacobiPhase, map_div₀, jacobi_conj, jacobi_inv_twist hq, Complex.conj_ofReal,
    ← add_div, ← h, Complex.ofReal_mul, Complex.ofReal_ofNat] at ha
  apply mul_left_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0)
  rw [jacobiPhase, ← ha, mellinAdjEig, div_eq_inv_mul, mul_left_comm]
  congr 2
  exact sum_congr (by ext; simp) (fun _ _ => rfl)

/-- The adjacency eigenvalue has norm equal to the absolute real part of the phase. -/
theorem mellinAdjEig_norm_eq (hq : Fintype.card K % 4 = 1) (η : MulChar K ℂ) :
    ‖mellinAdjEig K hq η‖ = |(jacobiPhase K hq η).re| := by
  rw [mellinAdjEig_eq_re_jacobiPhase, Complex.norm_real, Real.norm_eq_abs]

/- For fixed sum s, the product p of two elements has multiplicity 1 + χ(s² - 4p).
The constant term will disappear when we sum over s. -/
private lemma sum_products (hq : Fintype.card K % 4 = 1) (s : K) (f : K → ℂ) :
    ∑ x : K, f (x * (s - x)) = ∑ p : K, (χ (s ^ 2 - 4 * p) + 1) * f p := by
  have h₂ : (2 : K) ≠ 0 := Ring.two_ne_zero (ringChar_ne_two_of_card_mod_four hq)
  have h₄ : (4 : K) ≠ 0 := by rw [show (4 : K) = 2 ^ 2 by ring]; exact pow_ne_zero _ h₂
  calc
    _ = ∑ v : K, f ((s ^ 2 - v ^ 2) / 4) := by
      refine Fintype.sum_equiv ((Equiv.mulLeft₀ 2 h₂).trans (Equiv.subRight s)) _ _ fun x => ?_
      change f (x * (s - x)) = f ((s ^ 2 - (2 * x - s) ^ 2) / 4)
      congr 1
      apply (eq_div_iff h₄).mpr
      ring
    _ = ∑ u : K, (χ u + 1) * f ((s ^ 2 - u) / 4) :=
      sum_squares hq (fun u => f ((s ^ 2 - u) / 4))
    _ = _ := by
      symm
      refine Fintype.sum_equiv ((Equiv.mulLeft₀ 4 h₄).trans (Equiv.subLeft (s ^ 2))) _ _
        fun p => ?_
      change _ = (χ (s ^ 2 - 4 * p) + 1) * f ((s ^ 2 - (s ^ 2 - 4 * p)) / 4)
      rw [sub_sub_cancel, mul_div_cancel_left₀ _ h₄]

private lemma jacobi_square (hq : Fintype.card K % 4 = 1) (ρ : MulChar K ℂ) :
    jacobiSum ρ χ ^ 2 =
      ∑ p : K, ρ p * ∑ s : K, χ (s ^ 2 - 4 * p) * χ (1 - s + p) := by
  calc
    _ = ∑ x : K, ∑ s : K, ρ (x * (s - x)) * χ (1 - s + x * (s - x)) := by
      rw [jacobiSum, sq, sum_mul_sum]
      refine sum_congr rfl fun x _ => Fintype.sum_equiv (Equiv.addLeft x) _ _ fun y => ?_
      change _ = ρ (x * (x + y - x)) * χ (1 - (x + y) + x * (x + y - x))
      rw [add_sub_cancel_left, show 1 - (x + y) + x * y = (1 - x) * (1 - y) by ring,
        map_mul, map_mul]
      ring
    _ = ∑ s : K, ∑ p : K, (χ (s ^ 2 - 4 * p) + 1) * (ρ p * χ (1 - s + p)) := by
      rw [sum_comm]
      exact sum_congr rfl fun s _ => sum_products hq s (fun p => ρ p * χ (1 - s + p))
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun p _ => ?_
      have h : ∑ s : K, χ (1 - s + p) = 0 := by
        rw [← chi_sum hq]
        refine Fintype.sum_equiv (Equiv.subLeft (1 + p)) _ _ fun s => ?_
        change _ = χ (1 + p - s)
        congr 1
        ring
      simp only [add_mul, one_mul, sum_add_distrib, ← mul_sum, h, mul_zero, add_zero]
      rw [mul_sum]
      exact sum_congr rfl fun s _ => mul_left_comm _ _ _

/- For the signed sum, fix d = z - t and put v = z + t - 1.
The four linear factors become (v² - (1 + d)²)(v² - (1 - d)²) / 16. -/
private lemma signed_slice (hq : Fintype.card K % 4 = 1) {d : K} (hd : d ≠ 0) :
    ∑ t : K, χ (t * (t - 1) * (t + d) * (t + d - 1)) =
      (∑ s : K, χ (s ^ 2 - 4 * d ^ 2) * χ (1 - s + d ^ 2)) - 1 := by
  have h₂ : (2 : K) ≠ 0 := Ring.two_ne_zero (ringChar_ne_two_of_card_mod_four hq)
  let a := (1 + d) ^ 2
  let b := (1 - d) ^ 2
  have hab : a ≠ b := by
    intro h
    apply mul_ne_zero (pow_ne_zero 2 h₂) hd
    dsimp [a, b] at h
    linear_combination h
  calc
    _ = ∑ v : K, χ ((v ^ 2 - a) * (v ^ 2 - b)) := by
      refine Fintype.sum_equiv ((Equiv.mulLeft₀ 2 h₂).trans (Equiv.addRight (d - 1))) _ _
        fun t => ?_
      change _ = χ (((2 * t + (d - 1)) ^ 2 - a) * ((2 * t + (d - 1)) ^ 2 - b))
      rw [show ((2 * t + (d - 1)) ^ 2 - a) * ((2 * t + (d - 1)) ^ 2 - b) =
        (2 ^ 2) ^ 2 * (t * (t - 1) * (t + d) * (t + d - 1)) by dsimp [a, b]; ring,
        map_mul χ ((2 ^ 2) ^ 2), chi_sq (pow_ne_zero _ h₂), one_mul]
    _ = ∑ u : K, (χ u + 1) * χ ((u - a) * (u - b)) :=
      sum_squares hq (fun u => χ ((u - a) * (u - b)))
    _ = _ := by
      simp only [add_mul (R := ℂ), one_mul, sum_add_distrib, chi_pair hq hab]
      rw [← sub_eq_add_neg]
      congr 1
      symm
      refine Fintype.sum_equiv (Equiv.subLeft (1 + d ^ 2)) _ _ fun s => ?_
      simp only [Equiv.subLeft_apply, a, b, ← map_mul]
      congr 1
      ring

private lemma signed_quad_sum (hq : Fintype.card K % 4 = 1) :
    mellinSignedSum K hq χ = (Fintype.card K : ℂ)⁻¹ *
      ∑ d : K, χ d * ∑ s : K, χ (s ^ 2 - 4 * d ^ 2) * χ (1 - s + d ^ 2) := by
  rw [signed_full]
  congr 1
  calc
    _ = ∑ t : K, ∑ d : K, χ d * χ (t * (t - 1) * (t + d) * (t + d - 1)) := by
      refine sum_congr rfl fun t _ => ?_
      symm
      refine Fintype.sum_equiv (Equiv.addLeft t) _ _ fun d => ?_
      change _ = χ t * χ ((1 - t) * ((t + d) * (t + d - 1) * (t + d - t)))
      rw [add_sub_cancel_left]
      rw [map_mul χ (1 - t), chi_sub hq 1 t]
      simp only [map_mul]
      ring
    _ = ∑ d : K, χ d * ((∑ s : K, χ (s ^ 2 - 4 * d ^ 2) * χ (1 - s + d ^ 2)) - 1) := by
      rw [sum_comm]
      refine sum_congr rfl fun d _ => ?_
      rw [← mul_sum]
      by_cases hd : d = 0
      · simp [hd]
      rw [signed_slice hq hd]
    _ = _ := by
      simp only [mul_sub (α := ℂ), mul_one, sum_sub_distrib, chi_sum hq, sub_zero]

private lemma chi_quad : MulChar.IsQuadratic χ :=
  (quadraticChar_isQuadratic K).comp _

private lemma chi_ne_one (hq : Fintype.card K % 4 = 1) : χ ≠ 1 :=
  (MulChar.ringHomComp_ne_one_iff (f := Int.castRingHom ℂ) Int.cast_injective).mpr
    (quadraticChar_ne_one (ringChar_ne_two_of_card_mod_four hq))

/-- Over these fields the quadratic character has a quartic square root. -/
theorem exists_quartic_char (hq : Fintype.card K % 4 = 1) :
    ∃ ρ : MulChar K ℂ, ρ ^ 2 = χ := by
  obtain ⟨ρ, hr⟩ := MulChar.exists_mulChar_orderOf K (by omega) Complex.isPrimitiveRoot_I
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Kˣ)
  have gen (φ : MulChar K ℂ) (hn : φ ≠ 1) (hs : φ ^ 2 = 1) : φ g = -1 := by
    have h : φ g ^ 2 = 1 := by
      rw [← MulChar.pow_apply_coe, hs, MulChar.one_apply g.isUnit]
    refine (sq_eq_one_iff.mp h).resolve_left fun he => hn ((MulChar.eq_iff hg _ _).mpr ?_)
    rw [MulChar.one_apply g.isUnit, he]
  have hne : ρ ^ 2 ≠ 1 := fun h => by
    have := orderOf_dvd_of_pow_eq_one h
    rw [hr] at this
    omega
  have hs : (ρ ^ 2) ^ 2 = 1 := by
    rw [← pow_mul, show 2 * 2 = orderOf ρ by omega, pow_orderOf_eq_one]
  exact ⟨ρ, (MulChar.eq_iff hg _ _).mpr
    ((gen _ hne hs).trans (gen _ (chi_ne_one hq) chi_quad.sq_eq_one).symm)⟩

private lemma quartic_inv {ρ : MulChar K ℂ} (hr : ρ ^ 2 = χ) : ρ⁻¹ = ρ * χ := by
  symm
  apply eq_inv_of_mul_eq_one_right
  rw [← mul_assoc, ← sq, hr, ← sq, chi_quad.sq_eq_one]

private lemma quartic_weight (hq : Fintype.card K % 4 = 1) {ρ : MulChar K ℂ}
    (hr : ρ ^ 2 = χ) (f : K → ℂ) :
    ∑ d : K, χ d * f (d ^ 2) = ∑ p : K, (ρ p + ρ⁻¹ p) * f p := by
  calc
    _ = ∑ d : K, ρ (d ^ 2) * f (d ^ 2) := by
      refine sum_congr rfl fun d _ => ?_
      rw [map_pow, ← MulChar.pow_apply' ρ (by decide : 2 ≠ 0), hr]
    _ = ∑ p : K, (χ p + 1) * (ρ p * f p) := sum_squares hq (fun p => ρ p * f p)
    _ = _ := by
      refine sum_congr rfl fun p _ => ?_
      rw [quartic_inv hr, MulChar.mul_apply]
      ring

/-- The quadratic twist is the sum of the squared Jacobi phases of either
quartic character and its inverse. -/
theorem mellinSignedSum_quad_eq_jacobi (hq : Fintype.card K % 4 = 1) {ρ : MulChar K ℂ}
    (hr : ρ ^ 2 = χ) :
    mellinSignedSum K hq χ = jacobiPhase K hq ρ ^ 2 + jacobiPhase K hq ρ⁻¹ ^ 2 := by
  have h : (Real.sqrt (Fintype.card K : ℝ) : ℂ) ^ 2 = Fintype.card K := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast]
  rw [signed_quad_sum hq, quartic_weight hq hr (fun p =>
    ∑ s : K, χ (s ^ 2 - 4 * p) * χ (1 - s + p))]
  simp only [add_mul (R := ℂ), sum_add_distrib, jacobiPhase, div_pow, h, ← add_div,
    jacobi_square hq]
  rw [div_eq_inv_mul]

private lemma quartic_jacobi_product (hq : Fintype.card K % 4 = 1) {ρ : MulChar K ℂ}
    (hr : ρ ^ 2 = χ) :
    jacobiSum ρ χ * jacobiSum ρ⁻¹ χ = Fintype.card K := by
  have hc : ringChar ℂ ≠ ringChar K := by
    simpa only [ringChar.eq_zero] using (CharP.ringChar_ne_zero_of_finite K).symm
  have hn : ρ ≠ 1 := fun h => chi_ne_one hq (by rw [← hr, h, one_pow])
  have hm : ρ * χ ≠ 1 := by rw [← quartic_inv hr]; exact inv_ne_one.mpr hn
  simpa only [chi_quad.inv] using jacobiSum_mul_jacobiSum_inv hc hn (chi_ne_one hq) hm

/-- The quadratic twist in terms of the squared trace of the curve y² = x(1 - x²).
The expression is independent of the choice of quartic character. -/
theorem mellinSignedSum_quad_eq (hq : Fintype.card K % 4 = 1) :
    mellinSignedSum K hq χ =
      (∑ x : K, (quadraticChar K (x * (1 - x ^ 2)) : ℂ)) ^ 2 / (Fintype.card K : ℂ) - 2 := by
  obtain ⟨ρ, hr⟩ := exists_quartic_char hq
  have ht : ∑ x : K, (quadraticChar K (x * (1 - x ^ 2)) : ℂ) =
      jacobiSum ρ χ + jacobiSum ρ⁻¹ χ := by
    change ∑ x : K, χ (x * (1 - x ^ 2)) = _
    simp_rw [map_mul]
    rw [quartic_weight hq hr (fun p => χ (1 - p))]
    simp only [add_mul, sum_add_distrib, jacobiSum]
  have h : (Real.sqrt (Fintype.card K : ℝ) : ℂ) ^ 2 = Fintype.card K := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast]
  have hq₀ : (Fintype.card K : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [mellinSignedSum_quad_eq_jacobi hq hr, ht, jacobiPhase, jacobiPhase, div_pow, div_pow, h,
    ← add_div, eq_sub_iff_add_eq, div_add' _ _ _ hq₀]
  congr 1
  linear_combination -2 * quartic_jacobi_product hq hr

/-- The bound at the quadratic character follows from the two unit Jacobi phases. -/
theorem norm_mellinSignedSum_quad_le (hq : Fintype.card K % 4 = 1) :
    ‖mellinSignedSum K hq χ‖ ≤ 2 := by
  obtain ⟨ρ, hr⟩ := exists_quartic_char hq
  have hp := quartic_jacobi_product hq hr
  rw [← jacobi_conj] at hp
  have hn := congrArg norm hp
  rw [norm_mul, Complex.norm_conj, Complex.norm_natCast, ← sq] at hn
  have hq₀ : (Fintype.card K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [mellinSignedSum_quad_eq_jacobi hq hr]
  refine (norm_add_le _ _).trans ?_
  rw [jacobiPhase, jacobiPhase, ← jacobi_conj]
  simp only [norm_pow, norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), div_pow, hn, Real.sq_sqrt (Nat.cast_nonneg _),
    div_self hq₀]
  norm_num

end Paley.Arithmetic

end
