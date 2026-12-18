/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Data.Nat.Dist
public import Paley.Arithmetic.MellinParityAndKatzMonodromy
public import Paley.Arithmetic.MellinRawCurvePerversity
import all Paley.Arithmetic.MellinEvenAxisAndCrossSign
import all Paley.Arithmetic.MellinCubicGoodTwistExclusion
import all Paley.Arithmetic.MellinDegreeFourAndOpen
import all Paley.Arithmetic.MellinHigherDegree
import all Paley.Arithmetic.MellinSealing
import all Paley.Arithmetic.MellinUniformRankBounds
import all Paley.Arithmetic.MellinMixedMiddle
import all Paley.Arithmetic.MellinMultConv
import all Paley.Arithmetic.NecklaceTwistedOrigin
import all Paley.Arithmetic.MellinRankBound
import all Paley.Arithmetic.NecklaceMiddleConvStep
import all Paley.Arithmetic.MellinParityAndKatzMonodromy

/-!
# The fourth coefficient determines all even-axis unit terms

Write $c_r(z)$ for the signed coefficient of $z$ in degree $(2r,0,0)$.
For $r > 0$ all unit terms vanish except possibly at $z = 1$ with $r$ even.
There the coefficient equals $c_2(1)$, which is either zero or $-1$.
The latter case remains open.
It would give fourth moment three and sixth moment ten.

* The quadratic norm lift computes the determinant.
 A sum over the trace-one line and the second moment force every nontrivial
 character to have two reciprocal unit roots.
* For $x = 2\cos θ$, the differences of successive even Chebyshev polynomials
 give $2\cos(2rθ)$.
 Their Cesàro means form an integral Toeplitz matrix.
 Positivity is strict because a vanishing nonnegative test would have bounded
 total squared mass by the weight gap, contradicting the many infinite norm orbits.
* Integer vectors rule out a first deviation from either possible sequence.
 The two first rows are $(2,-1,0,0,\ldots)$ and $(2,-1,1,-1,\ldots)$.
 In the second case, tilting by $1 \pm \Re(z^{-i})$ excludes every other unit root.
* Thus strict decay in all degrees at least three is equivalent to $c_2(1)=0$.
 It is also equivalent to keeping a fixed fraction greater than half the traces
 away from zero on an unbounded sequence of extensions.

This argument needs no identification of a convolution group.
Using a translate obstruction instead would require a further implication from
the exceptional moments to an isomorphism with a nontrivial translate.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

noncomputable section

open AlgebraicGeometry

namespace Paley.Arithmetic.MellinMultConv

open Filter Topology FiniteField MellinSheaf LegendreSymPower NecklaceSealing
open Finset

attribute [local instance] extensionFintype extensionDecidableEq

local notation "E" => PadicAlgCl 2

variable {K : Type} [Field K] [Fintype K]
local notation "q" => Fintype.card K
local notation "L" i:max => galoisExtension K i
local notation "D" => galoisExtension K 2
local notation "σ" => frobeniusAlgHom K (galoisExtension K 2)
local notation "T" => Algebra.trace K (galoisExtension K 2)
local notation "X" => MulChar.ringHomComp (quadraticChar (galoisExtension K 2)) (Int.castRingHom ℂ)

section TraceLine

private lemma quad_trace (x : D) : algebraMap K D (T x) = x + σ x := by
  rw [algebraMap_trace_eq_sum_pow, finrank_galoisExtension _ _ two_ne_zero,
    Nat.card_eq_fintype_card, sum_range_succ, sum_range_one, pow_zero, pow_one, pow_one]
  rfl

private lemma quad_norm (x : D) : algebraMap K D (Algebra.norm K x) = x * σ x := by
  rw [algebraMap_norm_eq_prod_pow, finrank_galoisExtension _ _ two_ne_zero,
    Nat.card_eq_fintype_card, prod_range_succ, prod_range_one, pow_zero, pow_one, pow_one]
  rfl

private lemma trace_line_card [DecidableEq K] (hq : q % 4 = 1) (a : K) :
    #{x : D | T x = a} = q := by
  have ht : (2 : K) ≠ 0 := by
    have : Fact (ringChar K ≠ 2) := ⟨Basic.ringChar_ne_two_of_card_mod_four hq⟩
    intro h
    exact (minus_ne (F := K)) (by linear_combination -h)
  have he (b : K) : #{x : D | T x = b} = #{x : D | T x = a} := by
    let d := algebraMap K D ((a - b) / 2)
    have hd : T d = a - b := by
      rw [show d = _ from rfl, Algebra.trace_algebraMap, finrank_galoisExtension _ _ two_ne_zero,
        nsmul_eq_mul, Nat.cast_ofNat, mul_div_cancel₀ _ ht]
    refine card_bij' (fun x _ ↦ x + d) (fun x _ ↦ x - d) ?_ ?_
      (fun _ _ ↦ add_sub_cancel_right _ _) (fun _ _ ↦ sub_add_cancel _ _)
    · intro x hx
      simp [map_add, hd, (mem_filter.mp hx).2]
    intro x hx
    simp [map_sub, hd, (mem_filter.mp hx).2]
  have h := card_eq_sum_card_fiberwise (s := univ) (t := univ) (f := T) (by simp)
  simp only [he, card_univ, ext_card two_ne_zero, sum_const, smul_eq_mul] at h
  exact mul_left_cancel₀ Fintype.card_pos.ne' (h.symm.trans (sq q))

private lemma quad_residue (hq : q % 4 = 1) {x : D} (hx : x ≠ 0)
    {s : ℤ} (hs : s = 1 ∨ s = -1) (he : σ x = s * x) : X x = s := by
  have hc : ringChar D ≠ 2 :=
    Basic.ringChar_ne_two_of_card_mod_four (normLift_card hq two_ne_zero)
  have h : (quadraticChar D x : D) = s := by
    have hp : x ^ (q - 1) = (s : D) := by
      apply mul_right_cancel₀ hx
      rw [← pow_succ, Nat.sub_add_cancel Fintype.card_pos]
      exact he
    have hd : q ^ 2 / 2 = (q - 1) * (2 * (q / 4) + 1) := by
      have hq' : q = 4 * (q / 4) + 1 := by omega
      generalize q / 4 = m at hq' ⊢
      rw [hq', Nat.add_sub_cancel, show (4 * m + 1) ^ 2 =
        2 * (4 * m * (2 * m + 1)) + 1 by ring, Nat.mul_add_div (by decide : 0 < 2)]
      simp
    rw [quadraticChar_eq_pow_of_char_ne_two' hc, ext_card two_ne_zero, hd, pow_mul, hp,
      pow_succ, pow_mul]
    rcases hs with rfl | rfl <;> simp
  have hm : (-1 : D) ≠ 1 := by
    have : Fact (ringChar D ≠ 2) := ⟨hc⟩
    exact minus_ne
  simp only [MulChar.ringHomComp_apply, eq_intCast]
  rcases quadraticChar_dichotomy hx with h' | h' <;> rcases hs with rfl | rfl <;>
    simp_all only [Int.cast_one, Int.cast_neg, Ne.symm hm]

variable [DecidableEq K]

private lemma trace_line_sum (hq : q % 4 = 1) (a : K) :
    ∑ x : D with T x = a, X x = 1 - if a = 0 then (q : ℂ) else 0 := by
  let f (b : K) := ∑ x : D with T x = b, X x
  have h₀ : f 0 = 1 - (q : ℂ) := by
    have h (x : D) (hx : x ∈ univ.filter fun y : D ↦ T y = 0) :
        X x = (if x = 0 then (1 : ℂ) else 0) - 1 := by
      split_ifs with h
      · simp [h]
      have hh := quad_trace x
      rw [(mem_filter.mp hx).2, map_zero] at hh
      simpa using quad_residue hq h (s := -1) (.inr rfl)
        (by simpa using eq_neg_of_add_eq_zero_right hh.symm)
    unfold f
    rw [sum_congr rfl h, sum_sub_distrib, sum_ite_eq', sum_const, trace_line_card hq]
    simp
  have h₁ (b : K) (hb : b ≠ 0) : f 1 = f b := by
    have hu : X (algebraMap K D b) = 1 := by
      simpa using quad_residue hq (show algebraMap K D b ≠ 0 by
        simpa using hb) (s := 1) (.inl rfl) (by simp)
    unfold f
    refine sum_bij' (fun x _ ↦ b • x) (fun x _ ↦ b⁻¹ • x) ?_ ?_
      (fun x _ ↦ inv_smul_smul₀ hb x) (fun x _ ↦ smul_inv_smul₀ hb x) ?_
    · intro x hx
      simp [map_smul, (mem_filter.mp hx).2]
    · intro x hx
      simp [map_smul, (mem_filter.mp hx).2, hb]
    intro x _
    rw [Algebra.smul_def, map_mul, hu, one_mul]
  split_ifs with ha
  · subst a
    exact h₀
  have hz : ∑ b, f b = 0 := by
    unfold f
    rw [sum_fiberwise]
    exact chi_sum (normLift_card hq two_ne_zero)
  rw [← add_sum_erase _ _ (mem_univ (0 : K)), h₀, sum_congr rfl
    (fun b hb ↦ (h₁ b (mem_erase.mp hb).1).symm), sum_const, card_erase_of_mem (mem_univ _),
    card_univ, nsmul_eq_mul, Nat.cast_sub Fintype.card_pos, Nat.cast_one] at hz
  have hn : (q : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast Fintype.one_lt_card.ne')
  change f a = _
  rw [sub_zero, ← h₁ a ha]
  exact mul_left_cancel₀ hn (by linear_combination hz)

private lemma line_cubic (hq : q % 4 = 1) :
    ∑ a : D with T a = 1, ∑ v : D, X (v * (v - 1) * (v - a)) = -1 - (q : ℂ) ^ 2 := by
  have hf (v : D) : ∑ a : D with T a = 1, X (v - a) =
      1 - if T v = 1 then (q : ℂ) else 0 := by
    simp_rw [← sub_eq_zero (a := T v) (b := 1), ← trace_line_sum hq]
    refine sum_bij' (fun a _ ↦ v - a) (fun a _ ↦ v - a) ?_ ?_
      (fun _ _ ↦ sub_sub_cancel _ _) (fun _ _ ↦ sub_sub_cancel _ _) (fun _ _ ↦ rfl)
    · intro a ha
      simp [(mem_filter.mp ha).2]
    intro a ha
    simp [(mem_filter.mp ha).2]
  have ht (v : D) (hv : T v = 1) : X (v * (v - 1)) = 1 := by
    have hz : v ≠ 0 := by intro e; simp [e] at hv
    have ho : v ≠ 1 := by
      intro he
      have hh := quad_trace v
      rw [hv, he, map_one, map_one] at hh
      exact one_ne_zero (add_left_cancel (hh.symm.trans (add_zero _).symm))
    have hh := quad_trace v
    rw [hv, map_one] at hh
    have he : σ v = 1 - v := by linear_combination -hh
    simpa using quad_residue hq (mul_ne_zero hz (sub_ne_zero.mpr ho)) (s := 1) (.inl rfl)
      (by rw [map_mul, map_sub, map_one, he]; push_cast; ring)
  have hs : ∑ v : D, X (v * (v - 1)) = -1 := by
    simpa only [sub_zero] using chi_pair (normLift_card hq two_ne_zero)
      (zero_ne_one : (0 : D) ≠ 1)
  rw [sum_comm]
  simp_rw [map_mul X (_ * _) (_ - _), ← mul_sum, hf, mul_sub (α := ℂ), mul_one, mul_ite_zero]
  rw [sum_sub_distrib, hs, ← sum_filter, sum_congr rfl (g := fun _ ↦ (q : ℂ))
    (fun v hv ↦ by rw [ht v (mem_filter.mp hv).2, one_mul]), sum_const,
    trace_line_card hq, nsmul_eq_mul, sq]

omit [Fintype K] [DecidableEq K] in
private lemma norm_line [Finite K] (t : D) (ht : t ≠ 1) :
    Algebra.norm K t = 1 ↔ T (1 - t)⁻¹ = 1 := by
  let := Fintype.ofFinite K
  rw [← (algebraMap K D).injective.eq_iff, ← (algebraMap K D).injective.eq_iff
    (a := T _), quad_norm, quad_trace, map_one, map_inv₀, map_sub, map_one]
  have h : 1 - t ≠ 0 := sub_ne_zero.mpr (Ne.symm ht)
  have h' : 1 - σ t ≠ 0 := by
    rw [← map_one σ, ← map_sub]
    exact fun e ↦ h ((σ).injective (e.trans (map_zero σ).symm))
  field_simp
  constructor <;> intro e <;> linear_combination -e

private lemma circle_sum (hq : q % 4 = 1) :
    ∑ t : D with Algebra.norm K t = 1,
      ∑ z : D, X ((1 - t) * (z * (z - 1) * (z - t))) = -1 - (q : ℂ) ^ 2 := by
  let s := univ.filter fun t : D ↦ Algebra.norm K t = 1
  have h1 : 1 ∈ s := by simp [s]
  rw [← add_sum_erase _ _ h1, show (∑ z : D, X ((1 - 1) * (z * (z - 1) * (z - 1)))) =
    0 by simp, zero_add, ← line_cubic hq]
  have ha (a : D) (h : a ∈ univ.filter fun a : D ↦ T a = 1) : a ≠ 0 := by
    intro e
    simp [e] at h
  refine sum_bij' (fun t _ ↦ (1 - t)⁻¹) (fun a _ ↦ 1 - a⁻¹) ?_ ?_ ?_ ?_ ?_
  · intro t ht
    obtain ⟨hne, hm⟩ := mem_erase.mp ht
    exact mem_filter.mpr ⟨mem_univ _, (norm_line t hne).mp (mem_filter.mp hm).2⟩
  · intro a h
    have hn : 1 - a⁻¹ ≠ 1 := by simp [ha a h]
    refine mem_erase.mpr ⟨hn, mem_filter.mpr ⟨mem_univ _, (norm_line _ hn).mpr ?_⟩⟩
    simpa using (mem_filter.mp h).2
  · simp
  · simp
  intro t ht
  have hn := sub_ne_zero.mpr (mem_erase.mp ht).1
  refine (Fintype.sum_equiv ((Equiv.mulLeft₀ (t - 1) hn).trans (Equiv.addRight 1))
    _ _ (fun v ↦ ?_)).symm
  simp only [Equiv.trans_apply, Equiv.mulLeft₀_apply,
    show ∀ x : D, Equiv.addRight 1 x = x + 1 from fun _ ↦ rfl]
  have hm : 1 - t ≠ 0 := sub_ne_zero.mpr (mem_erase.mp ht).1.symm
  have hf : X (-1) = 1 := by
    simp only [MulChar.ringHomComp_apply, Basic.quadraticChar_neg_one_of_card_mod_four
      (normLift_card hq two_ne_zero), map_one]
  rw [show (1 - t) * (((t - 1) * v + 1) * ((t - 1) * v + 1 - 1) *
    ((t - 1) * v + 1 - t)) =
      (-1) * ((1 - t) ^ 2) ^ 2 * (v * (v - 1) * (v - (1 - t)⁻¹)) by field_simp; ring,
    map_mul X ((-1) * _), map_mul X (-1), hf, chi_sq (pow_ne_zero _ hm), one_mul, one_mul]

omit [DecidableEq K] in
/-- Averaging all quadratic norm lifts, including the trivial one, gives
$-1-q^{-2}$. The substitution $a=1/(1-t)$ turns the norm-one circle minus
one into the trace-one line. -/
theorem sum_normLiftSum_two (hq : q % 4 = 1) [Fintype (MulChar K ℂ)] :
    ∑ η : MulChar K ℂ, normLiftSum hq η 2 =
      (Fintype.card (MulChar K ℂ) : ℂ) * (-1 - 1 / (q : ℂ) ^ 2) := by
  classical
  have ho (t : D) : ∑ η : MulChar K ℂ, normLift η 2 t =
      if Algebra.norm K t = 1 then (Fintype.card (MulChar K ℂ) : ℂ) else 0 := by
    simp only [normLift, MulChar.compLocalHom_apply]
    split_ifs with h
    · simp [h]
    obtain ⟨ξ, hξ⟩ := MulChar.exists_apply_ne_one_of_hasEnoughRootsOfUnity K ℂ h
    refine eq_zero_of_mul_eq_self_left hξ ?_
    simp only [mul_sum, ← MulChar.mul_apply]
    exact Fintype.sum_bijective _ (Group.mulLeft_bijective ξ) _ _ fun _ ↦ rfl
  simp only [normLiftSum, dite_eq_right two_ne_zero, signed_full, ← mul_sum]
  rw [sum_comm]
  simp_rw [← sum_mul, ho, ite_mul, zero_mul, ← sum_filter, ← mul_sum, circle_sum hq,
    ext_card two_ne_zero, Nat.cast_pow]
  field_simp
  ring

end TraceLine

section Roots

open NecklaceTwistedOrigin

variable [DecidableEq K]

private lemma lift_pair_bound (hq : q % 4 = 1) (η : MulChar K ℂ) :
    ∃ a b : ℂ, ‖a‖ ≤ 1 ∧ ‖b‖ ≤ 1 ∧ mellinSignedSum K hq η = a + b ∧
      ∀ i, normLiftSum hq η i = a ^ i + b ^ i := by
  have : Fact (ringChar K ≠ 2) := ⟨Basic.ringChar_ne_two_of_card_mod_four hq⟩
  obtain ⟨τ⟩ := PadicAlgCl.nonempty_ringHom_complex 2
  obtain ⟨ξ, rfl, -⟩ := exists_lift_mulChar K τ η
  obtain ⟨u, v, he⟩ := Multiset.card_eq_two.mp ((roots_card _).trans (twist_rank_two ξ))
  let a (x : E) := τ x / (q : ℂ)
  have h (x : E) (hx : x ∈ (twistH ξ).frobeniusEnd.charpoly.roots) : ‖a x‖ ≤ 1 := by
    have hp := isPunctuallyPureOfWeight_mellinLegendreSheaf K 2 ξ τ
    have hm := ((WeilComplex.isMixedOfWeightsAtMost_toComplex_iff _).mpr hp.isMixedOfWeightsAtMost
      ).hasWeightsAtMostOver_compactlySupportedCohomology 1 x (eigen hx)
    unfold a
    rw [norm_div, Complex.norm_natCast, div_le_one (by positivity)]
    simpa [Nat.card_eq_fintype_card] using hm
  refine ⟨a u, a v, h u (by simp [he]), h v (by simp [he]), ?_, fun n ↦ ?_⟩
  · rw [twist_at_one τ hq, tr, LinearMap.trace_pow_eq_sum_pow_roots_charpoly, he]
    simp [a, add_div]
  by_cases hn : n = 0
  · norm_num [hn, normLiftSum]
  rw [normLiftSum, dite_eq_right hn, twist_over_extension τ hq ξ hn, tr,
    LinearMap.trace_pow_eq_sum_pow_roots_charpoly, he]
  simp [a, add_div, div_pow]

private lemma det_sum (hq : q % 4 = 1) [Fintype (MulChar K ℂ)] :
    ∑ η : MulChar K ℂ, ((mellinSignedSum K hq η ^ 2 - normLiftSum hq η 2).re / 2) =
      (q : ℝ) - 2 + 1 / (q : ℝ) ^ 2 := by
  have : Fact (ringChar K ≠ 2) := ⟨Basic.ringChar_ne_two_of_card_mod_four hq⟩
  obtain ⟨τ⟩ := PadicAlgCl.nonempty_ringHom_complex 2
  have hv := avg_eq τ hq 2 0
  rw [right_zero, mul_one, sumTrace_marginalTerms_two τ hq] at hv
  have hv' : average hq (leftU 2) = -(2 * (q : ℝ) + 3) / (q : ℝ) ^ 2 := by
    exact_mod_cast hv
  have hs := total_test hq (leftU 2)
  simp only [hv', leftU, (u_values _).2.1, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul,
    mul_one, card_chars] at hs
  have hr (η) : (mellinSignedSum K hq η ^ 2).re = (mellinSignedSum K hq η).re ^ 2 := by
    conv_lhs => rw [← Complex.conj_eq_iff_re.mp (mellinSignedSum_real_of_quad hq η),
      ← Complex.ofReal_pow, Complex.ofReal_re]
  simp only [Complex.sub_re, hr, ← sum_div, sum_sub_distrib]
  rw [← Complex.re_sum, sum_normLiftSum_two hq]
  have he : ((Fintype.card (MulChar K ℂ) : ℂ) * (-1 - 1 / (q : ℂ) ^ 2)).re =
      ((q : ℝ) - 1) * (-1 - 1 / (q : ℝ) ^ 2) := by
    rw [← card_chars (K := K)]
    exact congrArg Complex.re (show
      (Fintype.card (MulChar K ℂ) : ℂ) * (-1 - 1 / (q : ℂ) ^ 2) =
        (((Fintype.card (MulChar K ℂ) : ℝ) * (-1 - 1 / (q : ℝ) ^ 2) : ℝ) : ℂ) by push_cast; rfl)
  rw [he, sub_eq_iff_eq_add.mp hs.symm]
  field_simp
  ring

/-- Outside the trivial twist the normalized determinant is one. -/
theorem mellinSignedSum_sq_sub_normLiftSum_two (hq : q % 4 = 1)
    {η : MulChar K ℂ} (hη : η ≠ 1) :
    mellinSignedSum K hq η ^ 2 - normLiftSum hq η 2 = 2 := by
  classical
  let := Fintype.ofFinite (MulChar K ℂ)
  let f (ξ : MulChar K ℂ) := (mellinSignedSum K hq ξ ^ 2 - normLiftSum hq ξ 2).re / 2
  have ht : normLift (1 : MulChar K ℂ) 2 = 1 := by
    ext x
    change (1 : MulChar K ℂ) (Algebra.norm K x.val) = _
    rw [MulChar.one_apply (isUnit_iff_ne_zero.mpr (Algebra.norm_ne_zero_iff.mpr x.ne_zero)),
      MulChar.one_apply x.isUnit]
  have h1 : f 1 = 1 / (q : ℝ) ^ 2 := by
    have he : (2 / (q : ℂ)) ^ 2 - 2 / (q : ℂ) ^ 2 = ((2 / (q : ℝ) ^ 2 : ℝ) : ℂ) := by
      push_cast
      ring
    unfold f
    rw [normLiftSum, dite_eq_right two_ne_zero, ht,
      mellinSignedSum_one_eq, mellinSignedSum_one_eq, ext_card two_ne_zero, Nat.cast_pow,
      he, Complex.ofReal_re]
    ring
  have hb (ξ : MulChar K ℂ) : ‖mellinSignedSum K hq ξ ^ 2 - normLiftSum hq ξ 2‖ ≤ 2 := by
    obtain ⟨a, b, ha, hb, hx, he⟩ := lift_pair_bound hq ξ
    rw [hx, he, show (a + b) ^ 2 - (a ^ 2 + b ^ 2) = 2 * (a * b) by ring, norm_mul,
      norm_mul, Complex.norm_ofNat]
    exact mul_le_of_le_one_right (by norm_num)
      ((mul_le_of_le_one_right (norm_nonneg a) hb).trans ha)
  let s := univ.erase (1 : MulChar K ℂ)
  have hs : ∑ ξ ∈ s, f ξ = ∑ _ξ ∈ s, (1 : ℝ) := by
    have h : ∑ ξ, f ξ = (q : ℝ) - 2 + 1 / (q : ℝ) ^ 2 := det_sum hq
    rw [← add_sum_erase _ _ (mem_univ (1 : MulChar K ℂ)), h1] at h
    unfold s
    rw [sum_const, nsmul_eq_mul, mul_one, card_erase_of_mem (mem_univ _), card_univ,
      Nat.cast_sub Fintype.card_pos, card_chars, Nat.cast_one]
    linarith
  have hl (ξ) (_ : ξ ∈ s) : f ξ ≤ 1 :=
    (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
      ((Complex.re_le_norm _).trans ((hb ξ).trans_eq (one_mul _).symm))
  have he := (sum_eq_sum_iff_of_le hl).mp hs η (mem_erase.mpr ⟨hη, mem_univ _⟩)
  let z := mellinSignedSum K hq η ^ 2 - normLiftSum hq η 2
  have hr : z.re = 2 := by change z.re / 2 = 1 at he; linarith
  have hi : z.im = 0 := by
    have h := pow_le_pow_left₀ (norm_nonneg z) (hb η) 2
    change ‖z‖ ^ 2 ≤ 2 ^ 2 at h
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hr] at h
    nlinarith
  exact Complex.ext (by simpa [z] using hr) (by simpa [z] using hi)

/-- Every nontrivial character has reciprocal unit roots on its entire norm tower. -/
theorem mellinSignedSum_unit_pair_of_ne_one (hq : q % 4 = 1)
    {η : MulChar K ℂ} (hη : η ≠ 1) :
    ∃ a : ℂ, ‖a‖ = 1 ∧ mellinSignedSum K hq η = a + a⁻¹ ∧
      ∀ i, normLiftSum hq η i = a ^ i + (a⁻¹) ^ i := by
  obtain ⟨a, b, ha, hb, hx, he⟩ := lift_pair_bound hq η
  have hd := mellinSignedSum_sq_sub_normLiftSum_two hq hη
  rw [hx, he] at hd
  have hab : a * b = 1 := by linear_combination hd / 2
  have ht : ‖a‖ * ‖b‖ = 1 := by rw [← norm_mul, hab, norm_one]
  have hu := le_antisymm ha (ht.symm.trans_le (mul_le_of_le_one_right (norm_nonneg a) hb))
  rw [← inv_eq_of_mul_eq_one_right hab] at hx he
  exact ⟨a, hu, hx, he⟩

end Roots

/-! ## Strict positivity from norm lifts -/

open QuadraticKummer
open Paley.FreeProb.AmalgamatedCentering

variable [Fact (ringChar K ≠ 2)] (ι : E →+* ℂ)

local notation "V₀" => Values K (gmScheme K)
local notation "S" r:max => marginalSpectrum K ι (2 * r) 0 0

private def realizable (hq : q % 4 = 1) : AddSubgroup Test where
  carrier := {f | ∃ u : V₀, splitsTrace ι u ∧
    ∀ i : ℕ, ∀ hi : i ≠ 0, ∀ η : MulChar (L i) ℂ,
      mellinTransform (fun x ↦ u i (gmPoint K i x)) η =
        (f (mellinSignedSum (L i) (normLift_card hq hi) η).re 0 : ℂ)}
  zero_mem' := ⟨0, splits_zero ι, by simp [mellinTransform]⟩
  add_mem' := by
    rintro f g ⟨u, hu, eu⟩ ⟨v, hv, ev⟩
    refine ⟨u + v, splits_add ι hu hv, fun i hi η ↦ ?_⟩
    simp only [Pi.add_apply, Complex.ofReal_add]
    rw [← eu i hi, ← ev i hi]
    simp [mellinTransform, mul_add, sum_add_distrib]
  neg_mem' := by
    rintro f ⟨u, hu, eu⟩
    refine ⟨-u, splits_neg ι hu, fun i hi η ↦ ?_⟩
    simp only [Pi.neg_apply, Complex.ofReal_neg]
    rw [← eu i hi]
    simp [mellinTransform, sum_neg_distrib]

private lemma power_realizable (hq : q % 4 = 1) (m : ℕ) :
    (fun x _ ↦ x ^ (2 * m)) ∈ realizable ι hq := by
  refine ⟨complexValues ι (rawProduct K ι (2 * m) 0 0),
    splits_complex ι _ (rawProduct_integral_weights_unconditional ι _ _ _), ?_⟩
  intro i hi η
  have h := normLift_card hq hi
  have : Fact (ringChar (L i) ≠ 2) := ⟨Basic.ringChar_ne_two_of_card_mod_four h⟩
  have ht (n : ℕ) (z : (L i)ˣ) : ι (extFn (rawProduct K ι n 0 0) i z) =
      ((-1) ^ (i + 1)) ^ n * trace ι (rawProduct (L i) ι n 0 0) z := by
    induction n generalizing z with
    | zero =>
      rw [pow_zero, one_mul]
      exact ext_phase ι hi 0 z
    | succ n ih =>
      rw [pow_succ']
      have hh := ext_convolution ι hi _ _ _ _ (ext_legendre ι hi) ih z
      simpa only [rawProduct, List.replicate_succ, iteratedMultConv, List.foldr_cons] using hh
  have he (z) : complexValues ι (rawProduct K ι (2 * m) 0 0) i (gmPoint K i z) =
      trace ι (rawProduct (L i) ι (2 * m) 0 0) z := by
    change ι (extFn _ _ _) = _
    rw [ht, ← pow_mul, mul_comm (i + 1), mul_assoc, pow_mul]
    simp
  rw [show (fun x ↦ complexValues ι (rawProduct K ι (2 * m) 0 0) i (gmPoint K i x)) = _
      from funext he, mellinTransform_rawProduct, mellinTransform_phasePower ι η h,
    show twistedMellin ι η = mellinSignedSum (L i) h η from
      (mellinSignedSum_eq_traceFunction ι h η).symm, Complex.ofReal_pow,
    Complex.conj_eq_iff_re.mp (mellinSignedSum_real_of_quad _ _)]
  simp

private lemma axis_realizable (hq : q % 4 = 1) (m : ℕ) :
    leftU (2 * m) ∈ realizable ι hq := by
  suffices ∀ n : ℕ, (fun x _ ↦ x ^ (2 * n) * uVal (2 * m) x) ∈ realizable ι hq by
    simpa only [Nat.mul_zero, pow_zero, one_mul, leftU, chebUHalf, uVal] using! this 0
  induction m using Nat.twoStepInduction with
  | zero =>
    intro n
    simpa [uVal] using power_realizable ι hq n
  | one =>
    intro n
    convert (realizable ι hq).sub_mem (power_realizable ι hq (n + 1))
      (power_realizable ι hq n) using 1
    ext x y
    change x ^ (2 * n) * chebUHalf 2 x = x ^ (2 * (n + 1)) - x ^ (2 * n)
    rw [(u_values x).2.1, mul_add, pow_add]
    ring
  | more m ih ih' =>
    intro n
    convert (realizable ι hq).sub_mem ((realizable ι hq).sub_mem (ih' (n + 1))
      ((realizable ι hq).add_mem (ih' n) (ih' n))) (ih n) using 1
    ext x y
    simp only [Pi.sub_apply, Pi.add_apply, mul_add, mul_one, pow_add,
      show 2 * 2 = 2 + (2 : ℕ) by decide, ← Nat.add_assoc]
    rw [u_step (2 * m + 2), u_step (2 * m + 1), u_step (2 * m)]
    ring

private lemma test_gap (hq : q % 4 = 1) (f : Test) (hf : f ∈ realizable ι hq)
    (ht : Tendsto (fun i ↦ tower hq i (fun x _ ↦ f x 0 ^ 2)) atTop (𝓝 0)) :
    ∃ C : ℝ, ∀ i : ℕ, i ≠ 0 → (q : ℝ) ^ i * tower hq i (fun x _ ↦ f x 0 ^ 2) ≤ C := by
  classical
  obtain ⟨u, hu, he⟩ := hf
  have h (i : ℕ) (hi : i ≠ 0) : (∑ᶠ y, ‖u i y‖ ^ 2) = tower hq i (fun x _ ↦ f x 0 ^ 2) := by
    let := Fintype.ofFinite (MulChar (L i) ℂ)
    rw [← finsum_comp_equiv (gmPointsEquiv K (L i)).symm, finsum_eq_sum_of_fintype]
    apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr
      (Fintype.card_pos (α := MulChar (L i) ℂ)).ne' : (Fintype.card (MulChar (L i) ℂ) : ℝ) ≠ 0)
    erw [← parseval (fun x ↦ u i (gmPoint K i x)), tower, dite_eq_right hi, card_chars, total_test]
    exact sum_congr rfl fun η _ ↦ by rw [he i hi, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  obtain ⟨C, hc⟩ := splits_gap ι hu (ht.congr' (by
    filter_upwards [eventually_gt_atTop 0] with i hi
    exact (h i hi.ne').symm))
  refine ⟨C, fun i hi ↦ ?_⟩
  rw [← h i hi, ← Nat.card_eq_fintype_card]
  exact hc i hi

private lemma many_lifts (hq : q % 4 = 1) (f : Test) (H : ℤ) (hh : 1 ≤ H)
    (hl : ∀ a : ℂ, ‖a‖ = 1 → ¬IsOfFinOrder a →
      HasMean (fun i ↦ f (a ^ i + (a⁻¹) ^ i).re 0) H)
    (C : ℝ) (hc : ∀ i : ℕ, i ≠ 0 →
      (q : ℝ) ^ i * tower hq i (fun x _ ↦ f x 0 ^ 2) ≤ C) :
    (q : ℝ) ≤ 2 * C + 4 := by
  classical
  let := Fintype.ofFinite (MulChar K ℂ)
  let b := univ.filter fun η : MulChar K ℂ ↦
    (Set.range fun i : ℕ ↦ normLiftSum hq η (2 ^ i)).Finite
  let s := (univ \ b).erase 1
  have hb : 4 * b.card < q - 1 :=
    card_finite_normLift_lt_quarter hq b (fun _ h ↦ (mem_filter.mp h).2)
  have hcard : q ≤ 2 * s.card + 4 := by
    have he : Fintype.card (MulChar K ℂ) = q - 1 := by
      rw [← Fintype.card_units, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
      exact MulChar.card_eq_card_units_of_hasEnoughRootsOfUnity K ℂ
    unfold s
    rw [card_erase_eq_ite, card_sdiff_of_subset (subset_univ _), card_univ, he]
    split <;> omega
  let g (η : MulChar K ℂ) (i : ℕ) := f (normLiftSum hq η i).re 0
  have hm (η) (hη : η ∈ s) : HasMean (g η) H := by
    obtain ⟨hn, hη'⟩ := mem_erase.mp hη
    obtain ⟨a, ha, -, he⟩ := mellinSignedSum_unit_pair_of_ne_one hq hn
    have hi : ¬IsOfFinOrder a := by
      intro ht
      apply (mem_sdiff.mp hη').2
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      refine (ht.finite_powers.image (fun z : ℂ ↦ z + z⁻¹)).subset ?_
      rintro _ ⟨i, rfl⟩
      exact ⟨a ^ (2 ^ i : ℕ), ⟨_, rfl⟩, by simp only [he, inv_pow]⟩
    simpa only [g, he] using hl a ha hi
  have hsum : HasMean (fun i ↦ ∑ η ∈ s, g η i) (s.card * (H : ℝ)) := by
    have h := tendsto_finsetSum s hm
    simp only [sum_const, nsmul_eq_mul, ← mul_sum] at h
    simp_rw [sum_comm (s := s)] at h
    exact h
  have bound := mean_le ((hsum.scale 2).add (mean_const_real (-(s.card : ℝ))))
    (mean_const_real C) (by
      filter_upwards [eventually_gt_atTop 0] with i hi
      let := Fintype.ofFinite (MulChar (L i) ℂ)
      have ht := normLift_card hq hi.ne'
      let p : Test := fun x _ ↦ f x 0 ^ 2
      have hn : 0 ≤ tower hq i p := by
        rw [tower, dite_eq_right hi.ne']
        exact mul_nonneg (by positivity) (sum_nonneg fun _ _ ↦ sq_nonneg _)
      refine le_trans ?_ (le_trans (mul_le_mul_of_nonneg_right
        (sub_le_self _ zero_le_one) hn) (hc i hi.ne'))
      rw [tower, dite_eq_right hi.ne', ← Nat.cast_pow, ← ext_card hi.ne', total_test]
      refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
        (subset_univ (s.image (fun η ↦ normLift η i))) (fun _ _ _ ↦ sq_nonneg _))
      rw [sum_image (normLift_injective i).injOn, mul_sum, ← sub_eq_add_neg,
        ← show ∑ _η ∈ s, (1 : ℝ) = s.card by simp, ← sum_sub_distrib]
      refine sum_le_sum fun η _ ↦ ?_
      simp only [g, normLiftSum, dite_eq_right hi.ne', p]
      nlinarith [sq_nonneg (f (mellinSignedSum (L i) ht (normLift η i)).re 0 - 1)])
  have hc' : (q : ℝ) ≤ 2 * s.card + 4 := by exact_mod_cast hcard
  have hh' : 1 ≤ (H : ℝ) := by exact_mod_cast hh
  nlinarith [show 0 ≤ (s.card : ℝ) by positivity]

/-- The two integer coordinates record the mean over all characters in the tower
and the mean along the powers of any one infinite-order unit, respectively. -/
private def laws (hq : q % 4 = 1) : AddSubgroup (Test × ℤ × ℤ) where
  carrier := {p | p.1 ∈ realizable ι hq ∧ (∀ x y, p.1 x y = p.1 x 0) ∧
    (∃ C : ℝ, ∀ x : ℝ, |x| ≤ 2 → |p.1 x 0| ≤ C) ∧
    (∃ c : ℂ →₀ ℤ, c 1 = p.2.1 ∧ (∀ z ∈ c.support, ‖z‖ ≤ 1) ∧
      ∀ i : ℕ, i ≠ 0 → powerEval i c = (tower hq i p.1 : ℂ)) ∧
    ∀ a : ℂ, ‖a‖ = 1 → ¬IsOfFinOrder a →
      HasMean (fun i ↦ p.1 (a ^ i + (a⁻¹) ^ i).re 0) p.2.2}
  zero_mem' := by
    refine ⟨(realizable ι hq).zero_mem, fun _ _ ↦ rfl, ⟨0, by simp⟩, ⟨0, by simp⟩, ?_⟩
    exact fun _ _ _ ↦ by simpa using mean_const_real 0
  add_mem' := by
    rintro ⟨f, m, n⟩ ⟨g, r, s⟩ ⟨hf, ef, ⟨B, hb⟩, ⟨c, hc, sc, ec⟩, lf⟩
      ⟨hg, eg, ⟨C, hd⟩, ⟨d, hd', sd, ed⟩, lg⟩
    dsimp only at *
    refine ⟨(realizable ι hq).add_mem hf hg, fun x y ↦ congrArg₂ (· + ·) (ef x y) (eg x y),
      ⟨B + C, fun x hx ↦ (abs_add_le _ _).trans (add_le_add (hb x hx) (hd x hx))⟩,
      ⟨c + d, by simp [hc, hd'], fun z hz ↦ ?_, fun i hi ↦ ?_⟩, fun a ha ho ↦ ?_⟩
    · exact (mem_union.mp (Finsupp.support_add hz)).elim (sc z) (sd z)
    · simp [ec i hi, ed i hi]
    simpa using (lf a ha ho).add (lg a ha ho)
  neg_mem' := by
    rintro ⟨f, m, n⟩ ⟨hf, ef, ⟨B, hb⟩, ⟨c, hc, sc, ec⟩, lf⟩
    dsimp only at *
    refine ⟨(realizable ι hq).neg_mem hf, fun x y ↦ congrArg Neg.neg (ef x y),
      ⟨B, fun x hx ↦ by simpa using hb x hx⟩, ⟨-c, by simp [hc], by simpa using sc,
        fun i hi ↦ by simp [ec i hi]⟩, fun a ha ho ↦ ?_⟩
    simpa using (lf a ha ho).scale (-1)

private lemma strict_law (hq : q % 4 = 1) {f : Test} {m n : ℤ}
    (h : (f, m, n) ∈ laws ι hq) (hn : 1 ≤ n)
    (hp : ∀ x : ℝ, |x| ≤ 2 → 0 ≤ f x 0) : 0 < m := by
  obtain ⟨hf, ef, ⟨C, hc⟩, ⟨c, h1, hs, he⟩, hl⟩ := h
  dsimp only at hf ef hc h1 he hl
  have h₀ (i) : 0 ≤ tower hq i f := by
    rw [← map_zero (tower hq i)]
    unfold tower
    split <;> apply avg_mono <;> intro x y hx _ <;> rw [ef] <;> exact hp x hx
  by_contra! hm
  have hr (z : ℂ) (hz : z ∈ c.support) : ‖z‖ < 1 := by
    refine (hs z hz).lt_of_ne fun hu ↦ ?_
    have ht := positive_leading c (fun i ↦ tower hq i f) (by
      filter_upwards [eventually_gt_atTop 0] with i hi
      exact ⟨he i hi.ne', h₀ i⟩) (show 0 < ‖z‖ by rw [hu]; norm_num) (by rwa [hu])
    rw [hu, Complex.ofReal_one, h1] at ht
    have hm' : (m : ℝ) ≤ 0 := by exact_mod_cast hm
    exact Finsupp.mem_support_iff.mp hz (by exact_mod_cast abs_nonpos_iff.mp (ht.trans hm'))
  have ht : Tendsto (fun i ↦ powerEval i c) atTop (𝓝 0) := by
    have hu := tendsto_finsetSum c.support fun z hz ↦
      (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (hr z hz)).const_mul (c z : ℂ)
    change Tendsto (fun i ↦ ∑ z ∈ c.support, (c z : ℂ) * z ^ i) atTop (𝓝 0)
    simpa only [mul_zero, sum_const_zero] using hu
  have ht' : Tendsto (fun i ↦ tower hq i f) atTop (𝓝 0) := by
    refine (Complex.continuous_re.continuousAt.tendsto.comp ht).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with i hi
    simp only [Function.comp_apply, he i hi.ne', Complex.ofReal_re]
  obtain ⟨B, hb⟩ := test_gap ι hq f hf (by
    refine squeeze_zero (fun i ↦ ?_) (fun i ↦ ?_) (by simpa using ht'.const_mul C)
    · rw [← map_zero (tower hq i)]
      unfold tower
      split <;> apply avg_mono <;> intro x y _ _ <;> exact sq_nonneg _
    rw [← smul_eq_mul, ← map_smul]
    unfold tower
    split <;> apply avg_mono <;> intro x y hx _ <;>
      simp only [Pi.smul_apply, smul_eq_mul, ef x y, sq] <;>
      exact mul_le_mul_of_nonneg_right (le_of_abs_le (hc x hx)) (hp x hx))
  have hg := tendsto_pow_atTop_atTop_of_one_lt
    (show 1 < (q : ℝ) by exact_mod_cast Fintype.one_lt_card)
  obtain ⟨d, hd, hbig⟩ := ((eventually_gt_atTop 0).and
    (hg.eventually (eventually_gt_atTop (2 * B + 4)))).exists
  have hd' := normLift_card hq hd.ne'
  have : Fact (ringChar (L d) ≠ 2) := ⟨Basic.ringChar_ne_two_of_card_mod_four hd'⟩
  have hbound := many_lifts hd' f n hn hl B (by
    intro i hi
    rw [tower_base_change hq hd' hd.ne' (ext_card hd.ne') hi, ext_card hd.ne', Nat.cast_pow,
      ← pow_mul]
    exact hb _ (mul_ne_zero hd.ne' hi))
  rw [ext_card hd.ne', Nat.cast_pow] at hbound
  exact hbig.not_ge hbound

private lemma conj_unit {a : ℂ} (ha : ‖a‖ = 1) : star a = a⁻¹ := by
  exact (inv_eq_of_mul_eq_one_right (show a * star a = 1 by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, ha]; norm_num)).symm

private lemma diff_power (x : ℝ) (a : ℂ) (hx : (x : ℂ) = a + a⁻¹) (ha : a ≠ 0)
    (n : ℕ) :
    ((uVal (n + 2) x - uVal n x : ℝ) : ℂ) = a ^ (n + 2) + (a⁻¹) ^ (n + 2) := by
  induction n using Nat.twoStepInduction with
  | zero =>
    rw [u_step]
    norm_num [uVal, hx]
    field_simp
    ring
  | one =>
    rw [u_step 1, u_step 0]
    norm_num [uVal, hx]
    field_simp
    ring
  | more n ih ih' =>
    have he : uVal (n + 2 + 2) x - uVal (n + 2) x =
        x * (uVal (n + 1 + 2) x - uVal (n + 1) x) - (uVal (n + 2) x - uVal n x) := by
      rw [u_step (n + 2), u_step n]
      ring
    rw [he, Complex.ofReal_sub, Complex.ofReal_mul, ih', ih, hx]
    simp only [pow_add]
    field_simp
    ring

private lemma u_lift (a : ℂ) (ha : ‖a‖ = 1) (hi : ¬IsOfFinOrder a) (n : ℕ) :
    HasMean (fun i ↦ leftU (2 * n) (a ^ i + (a⁻¹) ^ i).re 0) 1 := by
  induction n with
  | zero => simpa only [mul_zero, left_zero, Pi.one_apply] using mean_const_real 1
  | succ n ih =>
    have h (i : ℕ) : leftU (2 * (n + 1)) (a ^ i + (a⁻¹) ^ i).re 0 =
        leftU (2 * n) (a ^ i + (a⁻¹) ^ i).re 0 + 2 * ((a ^ i) ^ (2 * n + 2)).re := by
      have hu : ‖a ^ i‖ = 1 := by simp [ha]
      have he : ((a ^ i + (a⁻¹) ^ i).re : ℂ) = a ^ i + (a ^ i)⁻¹ := by
        rw [inv_pow, ← conj_unit hu]
        exact Complex.conj_eq_iff_re.mp (by simp [add_comm])
      rw [Nat.mul_succ]
      have hd := congrArg Complex.re (diff_power _ _ he (norm_pos_iff.mp (by rw [hu]; norm_num))
        (2 * n))
      rw [Complex.ofReal_re, ← conj_unit hu, ← star_pow, Complex.star_def] at hd
      conv_rhs at hd => rw [Complex.add_re, Complex.conj_re]
      change uVal _ _ = uVal _ _ + _
      linarith
    simp_rw [h]
    have ht : HasMean (fun i ↦ ((a ^ i) ^ (2 * n + 2)).re) 0 := by
      simpa only [one_mul, add_zero, HasMean] using
        power_mean ha hi 1 0 (2 * n + 2) one_pos (by omega)
    simpa using ih.add (ht.scale 2)

private def axisInt (K : Type) [Field K] [Fintype K] [Fact (ringChar K ≠ 2)]
    (ι : E →+* ℂ) (n : ℕ) : ℤ := -marginalSpectrum K ι (2 * n) 0 0 1

private lemma axis_law (hq : q % 4 = 1) (n : ℕ) :
    (leftU (2 * n), axisInt K ι n, 1) ∈ laws ι hq := by
  refine ⟨axis_realizable ι hq n, fun _ _ ↦ rfl, ⟨_, fun _ hx ↦ u_bound (2 * n) hx⟩,
    ⟨-(S n), by simp [axisInt], fun z hz ↦ ?_, fun i hi ↦ ?_⟩, fun a ha hi ↦ ?_⟩
  · exact (marginalSpectrum_support ι hq _ _ _ (by simpa using hz)).2
  · rw [map_neg, axis_powers ι hq hi _ (by simp), neg_neg]
  simpa using u_lift a ha hi n

private def cosine (f : ℕ → ℤ) : ℕ → ℤ
  | 0 => 2
  | n + 1 => f (n + 1) - f n

private def wave : ℕ → Test
  | 0 => 1 + 1
  | n + 1 => leftU (2 * (n + 1)) - leftU (2 * n)

private def diagonal (n : ℕ) : ℤ := if n = 0 then 2 else 0

private lemma axisInt_low (hq : q % 4 = 1) :
    axisInt K ι 0 = 1 ∧ axisInt K ι 1 = 0 := by
  have h0 := even_axis_mean ι hq 0 norm_one
  simp only [mul_zero, left_zero, tower_one, inv_one, one_pow, Complex.one_re, mul_one] at h0
  have he := tendsto_nhds_unique h0 (mean_const_real 1)
  exact ⟨by unfold axisInt; exact_mod_cast he, by simp [axisInt, (low_unit ι hq norm_one).2]⟩

private lemma wave_law (hq : q % 4 = 1) (n : ℕ) :
    (wave n, cosine (axisInt K ι) n, diagonal n) ∈ laws ι hq := by
  cases n with
  | zero =>
    have he := axis_law ι hq 0
    rw [mul_zero, left_zero, (axisInt_low ι hq).1] at he
    simpa [wave, cosine, diagonal] using (laws ι hq).add_mem he he
  | succ n =>
    simpa [wave, cosine, diagonal] using
      (laws ι hq).sub_mem (axis_law ι hq (n + 1)) (axis_law ι hq n)

private lemma axis_prefix_pos (hq : q % 4 = 1) (r : ℕ) :
    0 < ∑ i ∈ range (r + 1), axisInt K ι i := by
  have h (k : ℕ) :
      ((∑ i ∈ range k, leftU (2 * i)), ∑ i ∈ range k, axisInt K ι i, (k : ℤ)) ∈ laws ι hq := by
    induction k with
    | zero =>
      simp only [range_zero, sum_empty, Nat.cast_zero]
      exact (laws ι hq).zero_mem
    | succ k ih =>
      simp only [sum_range_succ, Nat.cast_succ]
      exact (laws ι hq).add_mem ih (axis_law ι hq k)
  apply strict_law ι hq (h (r + 1)) (by omega)
  rw [← u_square leftU (.inl rfl) r]
  exact fun _ _ ↦ sq_nonneg _

/-! ## Strict positivity of the Toeplitz forms -/

private abbrev Terms := List (ℕ × ℤ)

private def row {M : Type} [AddCommGroup M] (b : ℕ → M) (i : ℕ) : Terms → M
  | [] => 0
  | (j, c) :: l => c • b (Nat.dist i j) + row b i l

private def form {M : Type} [AddCommGroup M] (b : ℕ → M) (l : Terms) : Terms → M
  | [] => 0
  | (i, c) :: s => c • row b i l + form b l s

private def gram (b : ℕ → ℤ) (l : Terms) := form b l l

private lemma form_law (hq : q % 4 = 1) (l s : Terms) :
    (form wave l s, form (cosine (axisInt K ι)) l s, form diagonal l s) ∈ laws ι hq := by
  have hr (i : ℕ) :
      (row wave i l, row (cosine (axisInt K ι)) i l, row diagonal i l) ∈ laws ι hq := by
    induction l with
    | nil => exact (laws ι hq).zero_mem
    | cons p l ih =>
      obtain ⟨j, c⟩ := p
      exact (laws ι hq).add_mem ((laws ι hq).zsmul_mem (wave_law ι hq (Nat.dist i j)) c) ih
  induction s with
  | nil => exact (laws ι hq).zero_mem
  | cons p s ih =>
    obtain ⟨i, c⟩ := p
    exact (laws ι hq).add_mem ((laws ι hq).zsmul_mem (hr i) c) ih

private lemma wave_unit {x : ℝ} {a : ℂ} (hx : (x : ℂ) = a + a⁻¹) (ha : ‖a‖ = 1) (n : ℕ) :
    wave n x 0 = 2 * (a ^ (2 * n)).re := by
  cases n with
  | zero => norm_num [wave]
  | succ n =>
    have hd := congrArg Complex.re (diff_power _ _ hx (norm_pos_iff.mp (by rw [ha]; norm_num))
      (2 * n))
    rw [Complex.ofReal_re, ← conj_unit ha, ← star_pow, Complex.star_def, Complex.add_re,
      Complex.conj_re, ← two_mul] at hd
    rw [wave, Nat.mul_succ]
    exact hd

private lemma wave_dist {x : ℝ} {a : ℂ} (hx : (x : ℂ) = a + a⁻¹) (ha : ‖a‖ = 1)
    (i j : ℕ) :
    wave (Nat.dist i j) x 0 = 2 * (a ^ (2 * i) * star (a ^ (2 * j))).re := by
  have h (i j : ℕ) (hij : j ≤ i) :
      wave (Nat.dist i j) x 0 = 2 * (a ^ (2 * i) * star (a ^ (2 * j))).re := by
    rw [wave_unit hx ha, Nat.dist, Nat.sub_eq_zero_of_le hij, add_zero, Nat.mul_sub,
      pow_sub₀ a (norm_pos_iff.mp (by rw [ha]; norm_num)) (by omega),
      conj_unit (a := a ^ (2 * j)) (by simp [ha])]
  rcases le_total j i with hij | hij
  · exact h i j hij
  rw [Nat.dist_comm, h j i hij]
  simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

private def vec (u : ℕ → ℂ) : Terms → ℂ
  | [] => 0
  | (j, c) :: l => c * u j + vec u l

private lemma circle_param {x : ℝ} (hx : |x| ≤ 2) :
    ∃ a : ℂ, ‖a‖ = 1 ∧ (x : ℂ) = a + a⁻¹ := by
  let a : ℂ := ⟨x / 2, Real.sqrt (1 - (x / 2) ^ 2)⟩
  have ha : ‖a‖ = 1 := by
    rw [Complex.norm_def, Complex.normSq_apply]
    dsimp only [a]
    rw [Real.mul_self_sqrt (by nlinarith [(abs_le.mp hx).1, (abs_le.mp hx).2]),
      ← sq, add_sub_cancel, Real.sqrt_one]
  have he : (x : ℂ) = a + a⁻¹ := by
    rw [← conj_unit ha, Complex.star_def]
    apply Complex.ext <;> simp [a]
  exact ⟨a, ha, he⟩

private lemma form_nonneg (l : Terms) (x : ℝ) (hx : |x| ≤ 2) : 0 ≤ form wave l l x 0 := by
  obtain ⟨a, ha, he⟩ := circle_param hx
  let u (i : ℕ) := a ^ (2 * i)
  have hr (i : ℕ) : row wave i l x 0 = 2 * (u i * star (vec u l)).re := by
    induction l with
    | nil => simp [row, vec]
    | cons p l ih =>
      obtain ⟨j, c⟩ := p
      simp only [row, vec, Pi.add_apply, Pi.smul_apply, ih, wave_dist he ha,
        star_add, star_mul', star_intCast, mul_add, ← mul_assoc, mul_right_comm (u i) (c : ℂ),
        Complex.add_re, u]
      simp [zsmul_eq_mul, Complex.mul_re, Complex.mul_im]
      ring
  have hs (s : Terms) : form wave l s x 0 = 2 * (vec u s * star (vec u l)).re := by
    induction s with
    | nil => simp [form, vec]
    | cons p s ih =>
      obtain ⟨i, c⟩ := p
      simp only [form, vec, Pi.add_apply, Pi.smul_apply, ih, hr, add_mul,
        mul_assoc, Complex.add_re]
      simp [zsmul_eq_mul, Complex.mul_re, Complex.mul_im]
      ring
  rw [hs, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
  exact mul_nonneg (by norm_num) (Complex.normSq_nonneg _)

private def Strict (b : ℕ → ℤ) : Prop := ∀ l, 0 < gram diagonal l → 0 < gram b l

private lemma axis_strict (hq : q % 4 = 1) : Strict (cosine (axisInt K ι)) :=
  fun l hl ↦ strict_law ι hq (form_law ι hq l l) hl (form_nonneg l)

private lemma strict_bounds {b : ℕ → ℤ} (hg : Strict b) (h0 : b 0 = 2) (n : ℕ) (hn : n ≠ 0) :
    -1 ≤ b n ∧ b n ≤ 1 := by
  have hp := hg [(0, 1), (n, 1)] (by
    simp [gram, form, row, Nat.dist_zero_left, Nat.dist_zero_right, diagonal, hn])
  have hm := hg [(0, 1), (n, -1)] (by
    simp [gram, form, row, Nat.dist_zero_left, Nat.dist_zero_right, diagonal, hn])
  simp [gram, form, row, Nat.dist_zero_left, Nat.dist_zero_right, h0] at hp hm
  omega

/-! ## Integer certificates for the possible moment sequences

A first nonzero coefficient after the fourth would force one of the following
small Gram matrices to fail strict positivity. Each list gives a vector by its
nonzero entries, indexed from zero. -/

set_option maxHeartbeats 1600000 in
-- Expanding the quadratic forms gives a separate term for each pair of indices.
private lemma path_3 {b : ℕ → ℤ} (hg : Strict b)
    (h0 : b 0 = 2) (h1 : b 1 = -1) (h2 : b 2 = 0) (h3 : b 3 = 1) : False := by
  have e0 := hg [(0, 1), (1, 1), (3, -1), (4, -1)] (by decide)
  have e1 := hg [(0, 1), (1, 1), (3, -1), (5, 1), (7, -1), (8, -1)] (by decide)
  have e2 := hg [(0, 1), (3, -1), (6, 1)] (by decide)
  have e3 := hg [(0, 1), (1, 1), (2, 1), (5, -1), (6, -1), (7, -1)] (by decide)
  have e4 := hg [(0, 1), (1, 1), (3, -1), (5, 1), (6, 1)] (by decide)
  have e5 := hg [(0, 1), (1, 1), (3, -1), (4, -1), (5, -1), (7, 1), (8, 1)] (by decide)
  have e6 := hg [(0, 1), (2, -1), (4, 1), (6, -1), (8, 1)] (by decide)
  norm_num [gram, form, row, Nat.dist] at e0 e1 e2 e3 e4 e5 e6
  have t4 := strict_bounds hg h0 4 (by decide)
  have t5 := strict_bounds hg h0 5 (by decide)
  have t6 := strict_bounds hg h0 6 (by decide)
  have t7 := strict_bounds hg h0 7 (by decide)
  have t8 := strict_bounds hg h0 8 (by decide)
  omega

set_option maxHeartbeats 1600000 in
-- Expanding the quadratic forms gives a separate term for each pair of indices.
private lemma path_4 {b : ℕ → ℤ} (hg : Strict b)
    (h0 : b 0 = 2) (h1 : b 1 = -1) (h2 : b 2 = 0) (h3 : b 3 = 0)
    (h4 : b 4 = 1) : False := by
  have e0 := hg [(0, 1), (1, 1), (2, 1), (4, -1), (5, -1), (6, -1)] (by decide)
  have e1 := hg [(0, 1), (1, 1), (3, -1), (4, -1), (6, 1), (7, 1)] (by decide)
  have e2 := hg [(0, 1), (1, 1), (7, -1), (8, -1)] (by decide)
  have e3 := hg [(0, 1), (4, -1), (8, 1)] (by decide)
  norm_num [gram, form, row, Nat.dist] at e0 e1 e2 e3
  have t5 := strict_bounds hg h0 5 (by decide)
  have t6 := strict_bounds hg h0 6 (by decide)
  have t7 := strict_bounds hg h0 7 (by decide)
  have t8 := strict_bounds hg h0 8 (by decide)
  omega

set_option maxHeartbeats 1600000 in
-- Expanding the quadratic forms gives a separate term for each pair of indices.
private lemma path_5 {b : ℕ → ℤ} (hg : Strict b)
    (h0 : b 0 = 2) (h1 : b 1 = -1) (h2 : b 2 = 0) (h3 : b 3 = 0)
    (h4 : b 4 = 0) (h5 : b 5 = 1) : False := by
  have e0 := hg [(0, 1), (1, 1), (2, 1), (5, -1), (6, -1), (7, -1)] (by decide)
  have e1 := hg [(0, 1), (1, 1), (3, -1), (4, -1), (5, -1), (7, 1), (8, 1)] (by decide)
  have e2 := hg [(0, 1), (1, 1), (2, 1), (3, 1), (5, -1), (6, -1), (7, -1), (8, -1)] (by decide)
  norm_num [gram, form, row, Nat.dist] at e0 e1 e2
  have t6 := strict_bounds hg h0 6 (by decide)
  have t7 := strict_bounds hg h0 7 (by decide)
  have t8 := strict_bounds hg h0 8 (by decide)
  omega

set_option maxHeartbeats 1600000 in
-- Expanding the quadratic forms gives a separate term for each pair of indices.
private lemma path_6 {b : ℕ → ℤ} (hg : Strict b)
    (h0 : b 0 = 2) (h1 : b 1 = -1) (h2 : b 2 = 0) (h3 : b 3 = 0)
    (h4 : b 4 = 0) (h5 : b 5 = 0) (h6 : b 6 = 1) : False := by
  have e0 := hg [(0, 1), (1, 2), (2, 2), (3, 1), (5, -1), (6, -2), (7, -2), (8, -1)] (by decide)
  have e1 := hg [(0, 1), (1, 1), (7, 1), (8, 1)] (by decide)
  norm_num [gram, form, row, Nat.dist] at e0 e1
  have t7 := strict_bounds hg h0 7 (by decide)
  have t8 := strict_bounds hg h0 8 (by decide)
  omega

private lemma dist_offset (i k j : ℕ) (h : i ≤ j) : Nat.dist i (k + j) = k + (j - i) := by
  unfold Nat.dist
  omega

private lemma offset_dist (i k j : ℕ) (h : i ≤ j) : Nat.dist (k + j) i = k + (j - i) := by
  rw [Nat.dist_comm, dist_offset i k j h]

set_option maxHeartbeats 1600000 in
-- Expanding the quadratic forms gives a separate term for each pair of indices.
private lemma path_large {b : ℕ → ℤ} (hg : Strict b) (k : ℕ)
    (h0 : b 0 = 2) (h1 : b 1 = -1) (hz : ∀ i, 2 ≤ i → i < k + 7 → b i = 0)
    (he : b (k + 7) = 1) : False := by
  have h := hg [(0, 2), (1, 3), (2, 2), (3, 1), (k + 5, -1), (k + 6, -2),
    (k + 7, -3), (k + 8, -2)] (by
    simp (disch := decide) only [gram, form, row, Nat.dist_add_add_left, dist_offset,
      offset_dist]
    norm_num [Nat.dist, diagonal])
  simp (disch := decide) only [gram, form, row, Nat.dist_add_add_left, dist_offset,
      offset_dist] at h
  norm_num [Nat.dist] at h
  have h2 := hz 2 (by omega) (by omega)
  have h3 := hz 3 (by omega) (by omega)
  have e2 := hz (k + 2) (by omega) (by omega)
  have e3 := hz (k + 3) (by omega) (by omega)
  have e4 := hz (k + 4) (by omega) (by omega)
  have e5 := hz (k + 5) (by omega) (by omega)
  have e6 := hz (k + 6) (by omega) (by omega)
  have hh := strict_bounds hg h0 (k + 8) (by omega)
  omega

private lemma path_exclusion {b : ℕ → ℤ} (hg : Strict b) (h0 : b 0 = 2) (h1 : b 1 = -1)
    (r : ℕ) (hr : 3 ≤ r) (hz : ∀ i, 2 ≤ i → i < r → b i = 0) (he : b r = 1) : False := by
  have h2 := hz 2 (by omega) hr
  rcases eq_or_lt_of_le hr with rfl | hr
  · exact path_3 hg h0 h1 h2 he
  have h3 := hz 3 (by omega) hr
  rcases eq_or_lt_of_le (show 4 ≤ r by omega) with rfl | hr
  · exact path_4 hg h0 h1 h2 h3 he
  have h4 := hz 4 (by omega) hr
  rcases eq_or_lt_of_le (show 5 ≤ r by omega) with rfl | hr
  · exact path_5 hg h0 h1 h2 h3 h4 he
  have h5 := hz 5 (by omega) hr
  rcases eq_or_lt_of_le (show 6 ≤ r by omega) with rfl | hr
  · exact path_6 hg h0 h1 h2 h3 h4 h5 he
  obtain ⟨k, rfl⟩ : ∃ k, r = k + 7 := ⟨r - 7, by omega⟩
  exact path_large hg k h0 h1 hz he

private def alt (b : ℕ → ℤ) (i : ℕ) : ℤ := (-1) ^ i * b i

private def flipSigns (l : Terms) : Terms := l.map fun (i, c) ↦ (i, (-1) ^ i * c)

private lemma alt_gram (b : ℕ → ℤ) (l : Terms) : gram b (flipSigns l) = gram (alt b) l := by
  have hm (i j : ℕ) : (-1 : ℤ) ^ i * (-1) ^ j = (-1) ^ Nat.dist i j := by
    rw [← pow_add, show i + j = 2 * min i j + Nat.dist i j by unfold Nat.dist; omega,
      pow_add, pow_mul]
    norm_num
  have hr (i : ℕ) : (-1 : ℤ) ^ i * row b i (flipSigns l) = row (alt b) i l := by
    induction l with
    | nil => simp [flipSigns, row]
    | cons p l ih =>
      obtain ⟨j, c⟩ := p
      change (-1 : ℤ) ^ i * row b i ((j, (-1) ^ j * c) :: flipSigns l) = _
      rw [row, row, mul_add, ih, alt, zsmul_eq_mul, zsmul_eq_mul, ← hm]
      simp only [Int.cast_id]
      ring
  suffices ∀ s, form b (flipSigns l) (flipSigns s) = form (alt b) l s from this l
  intro s
  induction s with
  | nil => simp [flipSigns, form]
  | cons p s ih =>
    obtain ⟨i, c⟩ := p
    change form b _ ((i, (-1) ^ i * c) :: flipSigns s) = _
    rw [form, form, ih, zsmul_eq_mul, zsmul_eq_mul, ← hr]
    simp only [Int.cast_id]
    ring

private lemma alt_strict {b : ℕ → ℤ} (hg : Strict b) : Strict (alt b) := by
  have hd : alt diagonal = diagonal := by
    funext i
    by_cases h : i = 0 <;> simp [alt, diagonal, h]
  intro l hl
  rw [← alt_gram]
  apply hg
  rwa [alt_gram, hd]

set_option maxHeartbeats 1600000 in
-- Expanding the quadratic forms gives a separate term for each pair of indices.
private lemma spoke_3 {b : ℕ → ℤ} (hg : Strict b)
    (h0 : b 0 = 2) (h1 : b 1 = 1) (h2 : b 2 = 1) (h3 : b 3 ≠ 1) : False := by
  have e0 := hg [(0, 1), (1, -1), (2, -2), (3, 3), (5, -3), (6, 2), (7, 1), (8, -1)] (by decide)
  have e1 := hg [(0, 1), (1, -1), (2, -1), (3, 1), (5, 1), (6, -1), (7, -1), (8, 1)] (by decide)
  have e2 := hg [(1, 1), (3, -1), (5, 1), (7, -1)] (by decide)
  have e3 := hg [(0, 1), (1, -1), (3, 1), (4, -1), (5, 1), (7, -1), (8, 1)] (by decide)
  have e4 := hg [(0, 1), (1, -1), (7, 1), (8, -1)] (by decide)
  have e5 := hg [(0, 1), (2, -1), (6, 1), (8, -1)] (by decide)
  have e6 := hg [(0, 1), (2, -1), (4, 1), (6, -1), (8, 1)] (by decide)
  have e7 := hg [(0, 1), (2, -1), (3, 1), (5, -1), (6, 1), (8, -1)] (by decide)
  have e8 := hg [(0, 1), (1, -1), (2, -1), (3, 2), (5, -2), (6, 1), (7, 1), (8, -1)] (by decide)
  norm_num [gram, form, row, Nat.dist] at e0 e1 e2 e3 e4 e5 e6 e7 e8
  have t3 := strict_bounds hg h0 3 (by decide)
  have t4 := strict_bounds hg h0 4 (by decide)
  have t5 := strict_bounds hg h0 5 (by decide)
  have t6 := strict_bounds hg h0 6 (by decide)
  have t7 := strict_bounds hg h0 7 (by decide)
  have t8 := strict_bounds hg h0 8 (by decide)
  have d (i : ℕ) (hi : i ≠ 0) : b i = -1 ∨ b i = 0 ∨ b i = 1 := by
    have := strict_bounds hg h0 i hi
    omega
  rcases d 4 (by decide) with h | h | h <;>
    rcases d 5 (by decide) with p | p | p <;> omega

set_option maxHeartbeats 1600000 in
-- Expanding the quadratic forms gives a separate term for each pair of indices.
private lemma spoke_4 {b : ℕ → ℤ} (hg : Strict b)
    (h0 : b 0 = 2) (h1 : b 1 = 1) (h2 : b 2 = 1) (h3 : b 3 = 1)
    (h4 : b 4 ≠ 1) : False := by
  have e0 := hg [(0, 1), (1, -1), (2, -1), (4, 2), (6, -1), (7, -1), (8, 1)] (by decide)
  have e1 := hg [(1, 1), (2, -1), (5, 1), (6, -1)] (by decide)
  have e2 := hg [(0, 1), (2, -1), (3, -1), (5, 1), (6, 1), (8, -1)] (by decide)
  have e3 := hg [(0, 1), (1, -1), (7, 1), (8, -1)] (by decide)
  have e4 := hg [(0, 1), (2, -1), (4, 1), (6, -1), (8, 1)] (by decide)
  norm_num [gram, form, row, Nat.dist] at e0 e1 e2 e3 e4
  have t4 := strict_bounds hg h0 4 (by decide)
  have t5 := strict_bounds hg h0 5 (by decide)
  have t6 := strict_bounds hg h0 6 (by decide)
  have t7 := strict_bounds hg h0 7 (by decide)
  have t8 := strict_bounds hg h0 8 (by decide)
  omega

set_option maxHeartbeats 2400000 in
-- Expanding the quadratic forms gives a separate term for each pair of indices.
private lemma spoke_large {b : ℕ → ℤ} (hg : Strict b) (k : ℕ)
    (h0 : b 0 = 2) (hz : ∀ i, 1 ≤ i → i < k + 5 → b i = 1)
    (he : b (k + 5) ≠ 1) : False := by
  have p0 := hg [(0, 1), (3, -1), (4, -1), (k + 5, 1), (k + 7, 1), (k + 9, -1)] (by
    simp (disch := decide) only [gram, form, row, Nat.dist_add_add_left, dist_offset,
      offset_dist]
    norm_num [Nat.dist, diagonal])
  have p1 := hg [(2, 1), (4, -1), (k + 7, 1), (k + 9, -1)] (by
    simp (disch := decide) only [gram, form, row, Nat.dist_add_add_left, dist_offset,
      offset_dist]
    norm_num [Nat.dist, diagonal])
  have p2 := hg [(0, 1), (1, -1), (k + 5, 1), (k + 6, -1)] (by
    simp (disch := decide) only [gram, form, row, Nat.dist_add_add_left, dist_offset,
      offset_dist]
    norm_num [Nat.dist, diagonal])
  have p3 := hg [(1, 1), (3, -1), (4, -1), (k + 6, 1), (k + 7, 1), (k + 9, -1)] (by
    simp (disch := decide) only [gram, form, row, Nat.dist_add_add_left, dist_offset,
      offset_dist]
    norm_num [Nat.dist, diagonal])
  have p4 := hg [(0, 1), (4, -1), (k + 8, 1)] (by
    simp (disch := decide) only [gram, form, row, Nat.dist_add_add_left, dist_offset,
      offset_dist]
    norm_num [Nat.dist, diagonal])
  simp (disch := decide) only [gram, form, row, Nat.dist_add_add_left, dist_offset,
      offset_dist] at p0 p1 p2 p3 p4
  norm_num [Nat.dist] at p0 p1 p2 p3 p4
  have h1 := hz 1 (by omega) (by omega)
  have e1 := hz (k + 1) (by omega) (by omega)
  have h2 := hz 2 (by omega) (by omega)
  have e2 := hz (k + 2) (by omega) (by omega)
  have h3 := hz 3 (by omega) (by omega)
  have e3 := hz (k + 3) (by omega) (by omega)
  have h4 := hz 4 (by omega) (by omega)
  have e4 := hz (k + 4) (by omega) (by omega)
  have t5 := strict_bounds hg h0 (k + 5) (by omega)
  have t6 := strict_bounds hg h0 (k + 6) (by omega)
  have t7 := strict_bounds hg h0 (k + 7) (by omega)
  have t8 := strict_bounds hg h0 (k + 8) (by omega)
  have t9 := strict_bounds hg h0 (k + 9) (by omega)
  omega

private lemma spoke_all {b : ℕ → ℤ} (hg : Strict b) (h0 : b 0 = 2) (h1 : b 1 = 1)
    (h2 : b 2 = 1) (r : ℕ) (hr : 1 ≤ r) : b r = 1 := by
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    by_contra he
    have h3 : b 3 = 1 := Classical.byContradiction fun h ↦ spoke_3 hg h0 h1 h2 h
    have h4 : b 4 = 1 := Classical.byContradiction fun h ↦ spoke_4 hg h0 h1 h2 h3 h
    by_cases h : r ≤ 4
    · interval_cases r <;> contradiction
    obtain ⟨k, rfl⟩ : ∃ k, r = k + 5 := ⟨r - 5, by omega⟩
    exact spoke_large hg k h0 (fun i hi hi' ↦ ih i hi' hi) he

/-! ## Classification of the even moments -/

private lemma first_bound (hq : q % 4 = 1) (r : ℕ) (hr : 2 ≤ r)
    (hz : ∀ i, 1 ≤ i → i < r → axisInt K ι i = 0) :
    axisInt K ι r = 0 ∨ axisInt K ι r = 1 := by
  have hh := axis_prefix_pos ι hq r
  rw [sum_range_succ, sum_eq_single_of_mem 0 (mem_range.mpr (by omega))
    (fun j hj he ↦ hz j (by omega) (mem_range.mp hj)), (axisInt_low ι hq).1] at hh
  obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
  have ht := strict_bounds (axis_strict ι hq) rfl (k + 1) (by omega)
  rw [cosine, hz k (by omega) (by omega)] at ht
  omega

private lemma axis_path (hq : q % 4 = 1) (h : axisInt K ι 2 = 0)
    (r : ℕ) (hr : 1 ≤ r) : axisInt K ι r = 0 := by
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    obtain ⟨h0, h1⟩ := axisInt_low ι hq
    by_cases hs : r ≤ 2
    · interval_cases r <;> assumption
    rcases first_bound ι hq r (by omega) (fun i hi hi' ↦ ih i hi' hi) with he | he
    · exact he
    exfalso
    apply path_exclusion (axis_strict ι hq) rfl (by simp [cosine, h0, h1]) r (by omega)
    · rintro (_ | i) hi hi'
      · omega
      rw [cosine, ih _ hi' (by omega), ih i (by omega) (by omega), sub_zero]
    obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
    rw [cosine, he, ih k (by omega) (by omega), sub_zero]

private lemma axis_spoke (hq : q % 4 = 1) (h : axisInt K ι 2 = 1) (r : ℕ) :
    2 * axisInt K ι r = 1 + (-1) ^ r := by
  obtain ⟨h0, h1⟩ := axisInt_low ι hq
  induction r with
  | zero => norm_num [h0]
  | succ r ih =>
    have hs := spoke_all (alt_strict (axis_strict ι hq)) (by simp [alt, cosine])
      (by norm_num [alt, cosine, h1, h0]) (by norm_num [alt, cosine, h, h1]) (r + 1) (by omega)
    rw [alt, cosine] at hs
    have ht := congrArg ((-1 : ℤ) ^ (r + 1) * ·) hs
    rw [← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul, mul_one, pow_succ] at ht
    rw [pow_succ]
    linarith

private lemma axis_cases (hq : q % 4 = 1) :
    axisInt K ι 2 = 0 ∨ axisInt K ι 2 = 1 := by
  apply first_bound ι hq 2 le_rfl
  intro i hi hi'
  rw [show i = 1 by omega]
  exact (axisInt_low ι hq).2

private lemma axis_pattern (hq : q % 4 = 1) (r : ℕ) (hr : 1 ≤ r) :
    axisInt K ι r = if Even r then axisInt K ι 2 else 0 := by
  rcases axis_cases ι hq with h | h
  · simp [axis_path ι hq h r hr, h]
  have hh := axis_spoke ι hq h r
  rw [h]
  split_ifs with he
  · rw [he.neg_one_pow] at hh
    omega
  rw [(Nat.not_even_iff_odd.mp he).neg_one_pow] at hh
  omega

local notation "A" r:max => ((S r) 1 + (S r) (-1))

/-- The quadratic extension admits just the fourth moments two and three. -/
theorem marginalSpectrum_fourth_axis_cases (hq : q % 4 = 1) :
    A 2 = 0 ∨ A 2 = -1 := by
  have hd : (2 : ℕ) ≠ 0 := by decide
  have hf := normLift_card hq hd
  have : Fact (ringChar D ≠ 2) := ⟨Basic.ringChar_ne_two_of_card_mod_four hf⟩
  have he : axisInt D ι 2 = -(A 2) :=
    congrArg Neg.neg (marginalSpectrum_even_quadratic_one ι hq hf ι (ext_card hd) 4 0 (by decide))
  have hc := axis_cases ι hf
  omega

/-- In either case the fourth coefficient determines all real unit sums.
In particular every degree congruent to two modulo four has zero sum. -/
theorem marginalSpectrum_even_axis_real_sum (hq : q % 4 = 1) (r : ℕ) (hr : 1 ≤ r) :
    A r = if Even r then A 2 else 0 := by
  have hd : (2 : ℕ) ≠ 0 := by decide
  have hf := normLift_card hq hd
  have : Fact (ringChar D ≠ 2) := ⟨Basic.ringChar_ne_two_of_card_mod_four hf⟩
  have he (n : ℕ) : axisInt D ι n = -(A n) :=
    congrArg Neg.neg (marginalSpectrum_even_quadratic_one ι hq hf ι (ext_card hd) (2 * n) 0
      (by simp))
  have hc := axis_pattern ι hf r hr
  rw [he, he] at hc
  split_ifs at * <;> omega

/-- All higher even-axis parities are determined by one fourth-degree test. -/
theorem marginalSpectrum_axis_parity_iff_fourth (hq : q % 4 = 1) :
    (∀ r : ℕ, 2 ≤ r → EvenAxisParity K ι r) ↔ A 2 ≠ -1 := by
  refine ⟨fun h ↦ (marginalSpectrum_fourth_axis_parity_iff ι hq).2.mp (h 2 le_rfl), ?_⟩
  intro h r hr
  change Even (A r)
  rw [marginalSpectrum_even_axis_real_sum ι hq r (by omega),
    (marginalSpectrum_fourth_axis_cases ι hq).resolve_right h, ite_self]
  exact Even.zero

/-- One integer controls strict decay in every high degree, including all mixed
degrees and phases. The remaining question is whether the value $-1$ can occur. -/
theorem marginalSpectrum_lt_one_iff_fourth_axis (hq : q % 4 = 1) :
    (∀ m n : ℕ, 3 ≤ m + n → ∀ j : ℤ,
      ∀ z ∈ (marginalSpectrum K ι m n j).support, ‖z‖ < 1) ↔
    marginalSpectrum K ι 4 0 0 1 + marginalSpectrum K ι 4 0 0 (-1) ≠ -1 :=
  (marginalSpectrum_lt_one_iff_axis_parity ι hq).trans
    (marginalSpectrum_axis_parity_iff_fourth ι hq)

/-! ## Exclusion of nontrivial unit roots on the even axis -/

private lemma cubic_lower (x y : ℝ) :
    0 ≤ leftU 6 x y + 5 * leftU 4 x y + 6 * leftU 2 x y + 4 := by
  change 0 ≤ uVal (4 + 2) x + 5 * uVal 4 x + 6 * uVal 2 x + 4
  rw [u_step 4, u_step 3]
  change 0 ≤ x * (x * chebUHalf 4 x - chebUHalf 3 x) - chebUHalf 4 x +
    5 * chebUHalf 4 x + 6 * chebUHalf 2 x + 4
  rw [(u_values x).2.2.2, (u_values x).2.2.1, (u_values x).2.1]
  convert mul_nonneg (sq_nonneg (x ^ 2 - 1)) (show 0 ≤ x ^ 2 + 2 by positivity) using 1
  ring

private lemma exceptional_base (hq : q % 4 = 1) (h : A 2 = -1) : axisInt K ι 2 = 1 := by
  rcases axis_cases ι hq with h0 | h1
  · exfalso
    have h3 := marginalSpectrum_even_axis_real_sum ι hq 3 (by decide)
    have hs := axis_path ι hq h0 3 (by decide)
    simp only [ite_eq_right (show ¬Even 3 by decide)] at h3
    have a1 := signedAxis_mean ι hq 1 (-1)
    have a2 := signedAxis_mean ι hq 2 (-1)
    have a3 := signedAxis_mean ι hq 3 (-1)
    have he1 : signedAxis K ι 1 (-1) = 0 := by
      simp [signedAxis, (low_unit ι hq norm_one).2, (low_unit ι hq (z := -1) (by simp)).2]
    have he2 : signedAxis K ι 2 (-1) = -1 := by
      simp only [axisInt, signedAxis, neg_one_mul] at h0 ⊢
      omega
    have he3 : signedAxis K ι 3 (-1) = 0 := by
      simp only [axisInt, signedAxis, neg_one_mul] at hs ⊢
      omega
    rw [he1] at a1
    rw [he2] at a2
    rw [he3] at a3
    have ht := mean_le (mean_const_real 0)
      (((a3.add (a2.scale 5)).add (a1.scale 6)).add ((signWeight_mean (-1)).scale 4)) (by
        filter_upwards with i
        have hx : tower hq i 0 ≤ tower hq i
            (leftU 6 + (5 : ℝ) • leftU 4 + (6 : ℝ) • leftU 2 + (4 : ℝ) • (1 : Test)) := by
          unfold tower
          split <;> apply avg_mono <;> intro x y _ _ <;>
            simpa only [Pi.zero_apply, Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul,
              mul_one] using cubic_lower x y
        simp only [map_zero, map_add, map_smul, smul_eq_mul, tower_one] at hx
        linear_combination mul_le_mul_of_nonneg_left hx (signWeight_nonneg (.inr rfl) i))
    norm_num at ht
  exact h1

private lemma wave_complex {x : ℝ} {a : ℂ} (he : (x : ℂ) = a + a⁻¹) (ha : ‖a‖ = 1)
    (r : ℕ) (y : ℝ) :
    (wave r x y : ℂ) = a ^ (2 * r) + (a⁻¹) ^ (2 * r) := by
  cases r with
  | zero => simp [wave]
  | succ r =>
    rw [wave, Nat.mul_succ]
    exact diff_power _ _ he (norm_pos_iff.mp (by rw [ha]; norm_num)) _

private def weighted (r : ℕ) := wave (r + 1) + wave r + wave r + wave (r - 1)

private lemma wave_facts {x : ℝ} (hx : |x| ≤ 2) (y : ℝ) (r : ℕ) :
    |wave r x y| ≤ 2 ∧ wave (2 * r) x y = wave r x y ^ 2 - 2 ∧
    (1 ≤ r → weighted r x y = x ^ 2 * wave r x y) := by
  obtain ⟨a, ha, he⟩ := circle_param hx
  have hn : a ≠ 0 := norm_pos_iff.mp (by rw [ha]; norm_num)
  have hw := wave_complex he ha
  refine ⟨?_, ?_, ?_⟩
  · rw [← Real.norm_eq_abs, ← Complex.norm_real, hw]
    exact (norm_add_le _ _).trans (by simp [ha]; norm_num)
  · apply Complex.ofReal_injective
    rw [Complex.ofReal_sub, Complex.ofReal_pow, hw, hw, mul_comm 2 (2 * r),
      pow_mul, pow_mul]
    simp only [inv_pow]
    push_cast
    field_simp
    ring
  intro hr
  obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
  apply Complex.ofReal_injective
  simp only [weighted, Pi.add_apply, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_pow,
    Nat.add_sub_cancel, hw, he, Nat.mul_succ, pow_add, inv_pow]
  field_simp
  ring

private lemma wave_mean (hq : q % 4 = 1) {z : ℂ} (hz : ‖z‖ = 1) (r : ℕ) :
    HasMean (fun i ↦ tower hq i (wave (r + 1)) * (z⁻¹ ^ i).re)
      (((S r) z - (S (r + 1)) z : ℤ) : ℝ) := by
  have h := (even_axis_mean ι hq (r + 1) hz).add ((even_axis_mean ι hq r hz).scale (-1))
  convert h using 1
  · funext i
    rw [wave, map_sub]
    ring
  push_cast
  ring

private lemma exceptional_mean (hq : q % 4 = 1) (h : axisInt K ι 2 = 1)
    (r : ℕ) (hr : 1 ≤ r) : HasMean (fun i ↦ tower hq i (wave r)) ((-1) ^ r) := by
  obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
  have he : (S k) 1 - (S (k + 1)) 1 = (-1) ^ (k + 1) := by
    have h1 := axis_spoke ι hq h k
    have h2 := axis_spoke ι hq h (k + 1)
    unfold axisInt at h1 h2
    rw [pow_succ] at h2 ⊢
    linarith
  simpa only [inv_one, one_pow, Complex.one_re, mul_one, he, Int.cast_pow, Int.cast_neg,
    Int.cast_one] using wave_mean ι hq norm_one k

private lemma weighted_mean (hq : q % 4 = 1) (h : axisInt K ι 2 = 1) (r : ℕ) (hr : 2 ≤ r) :
    HasMean (fun i ↦ tower hq i (weighted r)) 0 := by
  have hm := exceptional_mean ι hq h
  have he := (((hm (r + 1) (by omega)).add (hm r (by omega))).add
    (hm r (by omega))).add (hm (r - 1) (by omega))
  simp only [weighted, map_add]
  convert he using 1
  rw [pow_succ, show (-1 : ℝ) ^ r = (-1) ^ (r - 1) * (-1) by
    rw [← pow_succ, Nat.sub_add_cancel (by omega)]]
  ring

private lemma tilt_bound (X₀ W t : ℝ) (hx : 0 ≤ X₀) (hx' : X₀ ≤ 4)
    (hw : W ≤ 2) (ht : 0 ≤ t) (ht' : t ≤ 2) :
    9 * (t * X₀) ≤ 2 * (X₀ * (W + 1) ^ 2) + 24 * (t * (2 - W)) := by
  have h1 := mul_nonneg (sub_nonneg.mpr ht') (mul_nonneg hx (sq_nonneg (W + 1)))
  have h2 := mul_nonneg (mul_nonneg ht (sub_nonneg.mpr hw))
    (show 0 ≤ 24 - X₀ * (W + 4) by nlinarith [mul_nonneg hx (sub_nonneg.mpr hw)])
  linarith

private lemma tilt_pointwise (r : ℕ) (hr : 2 ≤ r) (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 2)
    (x y : ℝ) (hx : |x| ≤ 2) :
    9 * (t * (leftU 2 x y + 1)) ≤
      2 * (3 * (leftU 2 x y + 1) + weighted (2 * r) x y + 2 * (-1) ^ r * weighted r x y) +
      24 * (t * (2 - (-1) ^ r * wave r x y)) := by
  obtain ⟨hw, he, hv⟩ := wave_facts hx y r
  rw [(wave_facts hx y (2 * r)).2.2 (by omega), hv (by omega), he,
    show leftU 2 x y = x ^ 2 - 1 from (u_values x).2.1, sub_add_cancel]
  have hu : (-1 : ℝ) ^ r * wave r x y ≤ 2 :=
    le_of_abs_le (by rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]; exact hw)
  have hx' : x ^ 2 ≤ 4 := by nlinarith [(abs_le.mp hx).1, (abs_le.mp hx).2]
  convert tilt_bound (x ^ 2) _ t (sq_nonneg x) hx' hu ht ht' using 1
  rcases Nat.even_or_odd r with h | h <;> rw [h.neg_one_pow] <;> ring

/-- The tilted averages with weights $1 \pm \Re(z^{-i})$ have the same second
moment. Saturation of the cosine bound for either tilt contradicts this. -/
private lemma no_wave_mode (hq : q % 4 = 1) (h : axisInt K ι 2 = 1)
    {z : ℂ} (hz : ‖z‖ = 1) (hn : z ≠ 1) (k : ℕ) (hk : 1 ≤ k) :
    (S k) z = (S (k + 1)) z := by
  let r := k + 1
  have hr : 2 ≤ r := by omega
  let d := (S k) z - (S (k + 1)) z
  have a := even_axis_mean ι hq 1 norm_one
  have b := even_axis_mean ι hq 1 hz
  simp only [inv_one, one_pow, Complex.one_re, mul_one, (low_unit ι hq norm_one).2,
    Int.cast_zero, neg_zero] at a
  rw [(low_unit ι hq hz).2, Int.cast_zero, neg_zero] at b
  have hc := mean_re_pow (z := z⁻¹) (by simp [hz]) (by simpa)
  have hW := exceptional_mean ι hq h r (by omega)
  have hWz := wave_mean ι hq hz k
  have hY := a.add (mean_const_real 1)
  have hM := ((hY.scale 3).add (weighted_mean ι hq h (2 * r) (by omega))).add
    ((weighted_mean ι hq h r hr).scale (2 * (-1) ^ r))
  have bound (s : ℝ) (hs : |s| = 1) : (-1 : ℝ) ^ r * s * d < 1 := by
    have ht := (mean_const_real 1).add (hc.scale s)
    have hyt := (a.add (b.scale s)).add ht
    have hwt := hW.add (hWz.scale s)
    have hf := (ht.scale 2).add (hwt.scale (-((-1 : ℝ) ^ r)))
    have hi := mean_le (hyt.scale 9) ((hM.scale 2).add (hf.scale 24)) (by
      filter_upwards with i
      let t := 1 + s * (z⁻¹ ^ i).re
      have hp : |s * (z⁻¹ ^ i).re| ≤ 1 := by
        rw [abs_mul, hs, one_mul]
        exact (Complex.abs_re_le_norm _).trans (by simp [hz])
      have ht0 : 0 ≤ t := by unfold t; linarith [(abs_le.mp hp).1]
      have ht2 : t ≤ 2 := by unfold t; linarith [(abs_le.mp hp).2]
      have hx : tower hq i ((9 : ℝ) • (t • (leftU 2 + 1))) ≤ tower hq i
          ((2 : ℝ) • ((3 : ℝ) • (leftU 2 + 1) + weighted (2 * r) +
            (2 * (-1 : ℝ) ^ r) • weighted r) +
            (24 : ℝ) • (t • ((2 : ℝ) • (1 : Test) - ((-1 : ℝ) ^ r) • wave r))) := by
        unfold tower
        split <;> apply avg_mono <;> intro x y hx _ <;>
          simpa only [Pi.smul_apply, Pi.add_apply, Pi.one_apply, Pi.sub_apply,
            smul_eq_mul, mul_one] using tilt_pointwise r hr t ht0 ht2 x y hx
      simp only [map_add, map_sub, map_smul, smul_eq_mul, tower_one, t, r] at hx
      dsimp only [r]
      linear_combination hx)
    change 9 * (0 + s * 0 + (1 + s * 0)) ≤ 2 * (3 * (0 + 1) + 0 + 2 * (-1) ^ r * 0) +
      24 * (2 * (1 + s * 0) + -((-1) ^ r) * ((-1) ^ r + s * d)) at hi
    have he : (-1 : ℝ) ^ r * (-1) ^ r = 1 := by rw [← mul_pow]; norm_num
    linarith
  have hu (s : ℝ) (hs : |s| = 1) : s * d < 1 := by
    have ht := bound ((-1) ^ r * s) (by simp [abs_mul, hs])
    rwa [← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul] at ht
  have hp : (d : ℝ) < 1 := by simpa using hu 1 (by simp)
  have hm : -(d : ℝ) < 1 := by simpa using hu (-1) (by simp)
  have hp' : d < 1 := by exact_mod_cast hp
  have hm' : -d < 1 := by exact_mod_cast hm
  exact sub_eq_zero.mp (show d = 0 by omega)

/-- At any nontrivial point of the unit circle every even-axis coefficient vanishes. -/
theorem marginalSpectrum_even_axis_unit_ne_one (hq : q % 4 = 1) (r : ℕ) (hr : 1 ≤ r)
    {z : ℂ} (hz : ‖z‖ = 1) (hn : z ≠ 1) : (S r) z = 0 := by
  induction r, hr using Nat.le_induction with
  | base => exact (low_unit ι hq hz).2
  | succ k hk ih =>
    by_cases h : A 2 = -1
    · exact (no_wave_mode ι hq (exceptional_base ι hq h) hz hn k hk).symm.trans ih
    exact Finsupp.notMem_support_iff.mp fun hu ↦
      ((marginalSpectrum_lt_one_iff_fourth_axis ι hq).mpr h (2 * (k + 1)) 0
        (by omega) 0 z hu).ne hz

/-- Exact unit-circle coefficients on every positive even axis. The exceptional
value, if present, occurs only at one and only in degrees divisible by four. -/
theorem marginalSpectrum_even_axis_unit_formula (hq : q % 4 = 1) (r : ℕ) (hr : 1 ≤ r)
    {z : ℂ} (hz : ‖z‖ = 1) :
    (S r) z = if z = 1 ∧ Even r then marginalSpectrum K ι 4 0 0 1 else 0 := by
  by_cases he : z = 1
  · subst z
    have h := axis_pattern ι hq r hr
    simp only [axisInt, show (2 : ℕ) * 2 = 4 by decide, true_and] at h ⊢
    split_ifs at * <;> omega
  simp [he, marginalSpectrum_even_axis_unit_ne_one ι hq r hr hz he]

/-- Unconditional strict decay on the axes of degree two modulo four. -/
theorem marginalSpectrum_two_mod_four_lt_one (hq : q % 4 = 1) (k : ℕ) :
    ∀ z ∈ (marginalSpectrum K ι (4 * k + 2) 0 0).support, ‖z‖ < 1 := by
  rw [show 4 * k + 2 = 2 * (2 * k + 1) by omega]
  intro z hz
  apply (marginalSpectrum_support ι hq _ _ _ hz).2.lt_of_ne
  intro hu
  apply Finsupp.mem_support_iff.mp hz
  rw [marginalSpectrum_even_axis_unit_formula ι hq _ (by omega) hu,
    ite_eq_right (by simp)]

/-- The one remaining coefficient is either zero or minus one on the base itself. -/
theorem marginalSpectrum_fourth_one_cases (hq : q % 4 = 1) :
    marginalSpectrum K ι 4 0 0 1 = 0 ∨ marginalSpectrum K ι 4 0 0 1 = -1 := by
  have h := marginalSpectrum_fourth_axis_cases ι hq
  rw [marginalSpectrum_even_axis_unit_ne_one ι hq 2 (by decide) (z := -1)
    (by simp) (by norm_num), add_zero] at h
  exact h

/-- No higher parity, mixed sign or nonreal unit test is needed once the
coefficient at one in degree four vanishes. -/
theorem marginalSpectrum_lt_one_iff_fourth_one (hq : q % 4 = 1) :
    (∀ m n : ℕ, 3 ≤ m + n → ∀ j : ℤ,
      ∀ z ∈ (marginalSpectrum K ι m n j).support, ‖z‖ < 1) ↔
    marginalSpectrum K ι 4 0 0 1 = 0 := by
  refine ⟨fun h ↦ Finsupp.notMem_support_iff.mp fun hu ↦
    (h 4 0 (by decide) 0 1 hu).ne norm_one, ?_⟩
  intro h
  apply (marginalSpectrum_lt_one_iff_fourth_axis ι hq).mpr
  have he : marginalSpectrum K ι 4 0 0 (-1) = 0 :=
    marginalSpectrum_even_axis_unit_ne_one ι hq 2 (by decide) (by simp) (by norm_num)
  norm_num [h, he]

/-- Extension of scalars and a change of complex embedding preserve the possible
unit term in every even degree. -/
theorem marginalSpectrum_even_axis_one_base_change (hq : q % 4 = 1)
    {F : Type} [Field F] [Fintype F] [Fact (ringChar F ≠ 2)]
    (hf : Fintype.card F % 4 = 1) (τ : E →+* ℂ) {d : ℕ} (hd : d ≠ 0)
    (he : Fintype.card F = q ^ d) (r : ℕ) (hr : 1 ≤ r) :
    marginalSpectrum F τ (2 * r) 0 0 1 = (S r) 1 := by
  rw [marginalSpectrum_even_base_change ι hq hf τ hd he _ _ (by simp)]
  have h := Finsupp.mapDomain_apply_eq_sum (fun z : ℂ ↦ z ^ d) (S r) (a := 1)
  conv_lhs at h => rw [one_pow]
  rw [h, sum_eq_single 1]
  · intro z hz hn
    obtain ⟨hs, hu⟩ := mem_filter.mp hz
    rw [one_pow] at hu
    have hn' : ‖z‖ = 1 := by
      have hi := (marginalSpectrum_support ι hq _ _ _ hs).2
      exact hi.eq_or_lt.resolve_right fun hl ↦
        (pow_lt_one₀ (norm_nonneg z) hl hd).ne (by rw [← norm_pow, hu, norm_one])
    exact marginalSpectrum_even_axis_unit_ne_one ι hq r hr hn' hn
  intro hn
  exact Finsupp.notMem_support_iff.mp fun h' ↦ hn (mem_filter.mpr ⟨h', rfl⟩)

/-- A single fourth coefficient on the minimal field suffices in each odd
characteristic, for all fields of cardinality one modulo four. -/
theorem marginalSpectrum_high_of_minimal_fourth_one (hq : q % 4 = 1)
    {F : Type} [Field F] [Fintype F] [Fact (ringChar F ≠ 2)]
    (hb : Fintype.card F = if ringChar K % 4 = 1 then ringChar K else ringChar K ^ 2)
    (τ : E →+* ℂ) (h : marginalSpectrum F τ 4 0 0 1 = 0)
    (m n : ℕ) (hm : 3 ≤ m + n) (j : ℤ) :
    ∀ z ∈ (marginalSpectrum K ι m n j).support, ‖z‖ < 1 := by
  have hf : Fintype.card F % 4 = 1 := by
    split_ifs at hb with hp
    · rw [hb, hp]
    obtain ⟨_, hprime, _⟩ := FiniteField.card K (ringChar K)
    have hu := hprime.odd_of_ne_two (Fact.out : ringChar K ≠ 2)
    rw [Nat.odd_iff] at hu
    rw [hb, Nat.pow_mod, show ringChar K % 4 = 3 by omega]
  exact marginalSpectrum_high_of_minimal_axis_parity ι hq hb τ
    ((marginalSpectrum_lt_one_iff_axis_parity τ hf).mp
      ((marginalSpectrum_lt_one_iff_fourth_one τ hf).mpr h)) m n hm j

/-! ## An equivalent test using the number of small traces -/

/-- Fraction of characters in extension degree $i$ with absolute normalized
trace at most $ε$. The degree-zero value is a convention. -/
def mellinSmallTraceFraction (hq : q % 4 = 1) (ε : ℝ) (i : ℕ) : ℝ := by
  classical
  exact if hi : i = 0 then 0 else
    let _ := Fintype.ofFinite (MulChar (L i) ℂ)
    (Fintype.card (MulChar (L i) ℂ) : ℝ)⁻¹ *
      ∑ η : MulChar (L i) ℂ, if |(mellinSignedSum (L i) (normLift_card hq hi) η).re| ≤ ε
        then (1 : ℝ) else 0

private def smallTrace (ε : ℝ) : Test := fun x _ ↦ if |x| ≤ ε then 1 else 0

omit [Fact (ringChar K ≠ 2)] in
private lemma smallTrace_eq (hq : q % 4 = 1) (ε : ℝ) (i : ℕ) (hi : i ≠ 0) :
    mellinSmallTraceFraction hq ε i = tower hq i (smallTrace ε) := by
  rw [mellinSmallTraceFraction, tower, dite_eq_right hi, dite_eq_right hi]
  rfl

private lemma axis_tendsto (hq : q % 4 = 1) (r : ℕ) (hr : 1 ≤ r) :
    Tendsto (fun i ↦ tower hq i (leftU (2 * r))) atTop (𝓝 (axisInt K ι r : ℝ)) := by
  let c := (S r) - Finsupp.single 1 ((S r) 1)
  have he (z : ℂ) (hz : z ∈ c.support) : ‖z‖ < 1 := by
    have hn : z ≠ 1 := by
      rintro rfl
      exact Finsupp.mem_support_iff.mp hz (by simp [c])
    have hs : z ∈ (S r).support := by
      simpa [c, Finsupp.mem_support_iff, hn.symm] using hz
    exact (marginalSpectrum_support ι hq _ _ _ hs).2.lt_of_ne fun hu ↦
      Finsupp.mem_support_iff.mp hs (marginalSpectrum_even_axis_unit_ne_one ι hq r hr hu hn)
  have ht : Tendsto (fun i ↦ powerEval i c) atTop (𝓝 0) := by
    have hl := tendsto_finsetSum c.support fun z hz ↦
      (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (he z hz)).const_mul (c z : ℂ)
    change Tendsto (fun i ↦ ∑ z ∈ c.support, (c z : ℂ) * z ^ i) atTop (𝓝 0)
    simpa only [mul_zero, sum_const_zero] using hl
  have ht' : Tendsto (fun i ↦ (axisInt K ι r : ℝ) - (powerEval i c).re) atTop
      (𝓝 (axisInt K ι r : ℝ)) := by
    simpa using (Complex.continuous_re.continuousAt.tendsto.comp ht).const_sub
      (axisInt K ι r : ℝ)
  refine ht'.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with i hi
  have hp : powerEval i (Finsupp.single 1 ((S r) 1)) = ((S r) 1 : ℂ) := by
    change (Finsupp.single (1 : ℂ) ((S r) 1)).sum (fun z a ↦ (a : ℂ) * z ^ i) = _
    simp
  rw [show c = _ from rfl, map_sub, hp, axis_powers ι hq hi.ne' _ (by simp)]
  simp [axisInt]
  ring

/-- The alternating sum of the first $n$ cosines is at most $2n$ in absolute
value. Multiplication by $x$ telescopes the sum, leaving a bound of four. -/
private def blockTest : ℕ → Test
  | 0 => 0
  | k + 1 => blockTest k + ((-1 : ℝ) ^ (k + 1)) • wave (k + 1)

private lemma block_bound (n : ℕ) (x y : ℝ) (hx : |x| ≤ 2) :
    |blockTest n x y| ≤ 2 * n ∧ |x * blockTest n x y| ≤ 4 := by
  constructor
  · induction n with
    | zero => simp [blockTest]
    | succ k ih =>
      rw [blockTest, Pi.add_apply, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul]
      apply (abs_add_le _ _).trans
      rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, Nat.cast_succ]
      linarith [(wave_facts hx y (k + 1)).1]
  obtain ⟨a, ha, he⟩ := circle_param hx
  have hn : a ≠ 0 := norm_pos_iff.mp (by rw [ha]; norm_num)
  have hh : ((x * blockTest n x y : ℝ) : ℂ) =
      -(x : ℂ) + (-1) ^ n * (a ^ (2 * n + 1) + (a⁻¹) ^ (2 * n + 1)) := by
    induction n with
    | zero => simp [blockTest, he]
    | succ k ih =>
      rw [blockTest, Pi.add_apply, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul,
        mul_add, Complex.ofReal_add, ih, Complex.ofReal_mul, Complex.ofReal_mul,
        wave_complex he ha, he]
      push_cast
      simp only [Nat.mul_succ, pow_add, pow_one, inv_pow]
      field_simp
      ring
  rw [← Real.norm_eq_abs, ← Complex.norm_real, hh]
  apply (norm_add_le _ _).trans
  rw [norm_neg, Complex.norm_real, Real.norm_eq_abs, norm_mul, norm_pow, norm_neg,
    norm_one, one_pow, one_mul]
  exact (add_le_add hx ((norm_add_le _ _).trans (by norm_num [ha] : _ ≤ (2 : ℝ)))).trans
    (by norm_num)

private lemma block_tendsto (hq : q % 4 = 1) (h : axisInt K ι 2 = 1) (n : ℕ) :
    Tendsto (fun i ↦ tower hq i (blockTest n)) atTop (𝓝 (n : ℝ)) := by
  induction n with
  | zero => simp [blockTest]
  | succ k ih =>
    have hl (j : ℕ) : Tendsto (fun i ↦ tower hq i (leftU (2 * j))) atTop
        (𝓝 (axisInt K ι j : ℝ)) := by
      by_cases hj : j = 0
      · simp [hj, left_zero, tower_one, (axisInt_low ι hq).1]
      exact axis_tendsto ι hq j (by omega)
    have he : axisInt K ι (k + 1) - axisInt K ι k = (-1) ^ (k + 1) := by
      have ht := axis_spoke ι hq h (k + 1)
      rw [pow_succ] at ht ⊢
      linarith [axis_spoke ι hq h k]
    have he' : (axisInt K ι (k + 1) : ℝ) - axisInt K ι k = (-1) ^ (k + 1) := by
      exact_mod_cast he
    simp only [blockTest, wave, map_add, map_smul, map_sub, smul_eq_mul, Nat.cast_succ]
    have ht := ih.add (((hl (k + 1)).sub (hl k)).const_mul ((-1 : ℝ) ^ (k + 1)))
    rwa [he', ← mul_pow, neg_one_mul, neg_neg, one_pow] at ht

/-- In the exceptional case, for every fixed neighborhood of zero the lower
limit of the proportion of traces in that neighborhood is at least one half. -/
theorem mellinSmallTraceFraction_of_fourth_exception (hq : q % 4 = 1)
    (h : marginalSpectrum K ι 4 0 0 1 = -1) {ε δ : ℝ} (hε : 0 < ε) (hδ : δ < 1 / 2) :
    ∀ᶠ i in atTop, δ < mellinSmallTraceFraction hq ε i := by
  obtain ⟨n, hn⟩ := exists_nat_gt (4 / ε / (1 - 2 * δ))
  have hg : 2 * n * δ + 4 / ε < (n : ℝ) := by
    linarith [(div_lt_iff₀ (by linarith : 0 < 1 - 2 * δ)).mp hn]
  have he : axisInt K ι 2 = 1 := by
    change -marginalSpectrum K ι 4 0 0 1 = 1
    simp [h]
  filter_upwards [eventually_gt_atTop 0, (block_tendsto ι hq he n).eventually_const_lt hg]
    with i hi ht
  rw [smallTrace_eq hq ε i hi.ne']
  have hu : tower hq i (blockTest n) ≤
      tower hq i ((2 * (n : ℝ)) • smallTrace ε + (4 / ε) • (1 : Test)) := by
    have hp (x y : ℝ) (hx : |x| ≤ 2) :
        blockTest n x y ≤ 2 * n * smallTrace ε x y + 4 / ε := by
      obtain ⟨ha, hb⟩ := block_bound n x y hx
      rw [abs_mul] at hb
      unfold smallTrace
      split_ifs with hs
      · rw [mul_one]
        exact (le_of_abs_le ha).trans (le_add_of_nonneg_right (by positivity))
      rw [mul_zero, zero_add]
      apply le_of_abs_le
      rw [le_div_iff₀ hε, mul_comm]
      exact (mul_le_mul_of_nonneg_right (le_of_not_ge hs) (abs_nonneg _)).trans hb
    unfold tower
    split <;> apply avg_mono <;> intro x y hx _ <;>
      simpa only [Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one] using hp x y hx
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, tower_one, mul_one] at hu
  by_contra! hh
  exact ht.not_ge (hu.trans (add_le_add_left (mul_le_mul_of_nonneg_left hh (by positivity)) _))

private lemma majorant (x y : ℝ) (hx : |x| ≤ 2) :
    33 * smallTrace (1 / 5) x y ≤
      15 - 9 * leftU 2 x y + 8 * leftU 4 x y - 4 * leftU 6 x y := by
  have he : 15 - 9 * leftU 2 x y + 8 * leftU 4 x y - 4 * leftU 6 x y =
      (4 - x ^ 2) * (3 - 2 * x ^ 2) ^ 2 := by
    change 15 - 9 * uVal 2 x + 8 * uVal 4 x - 4 * uVal (4 + 2) x = _
    rw [u_step 4, u_step 3]
    change 15 - 9 * chebUHalf 2 x + 8 * chebUHalf 4 x -
      4 * (x * (x * chebUHalf 4 x - chebUHalf 3 x) - chebUHalf 4 x) = _
    rw [(u_values x).2.2.2, (u_values x).2.2.1, (u_values x).2.1]
    ring
  rw [he]
  unfold smallTrace
  split_ifs with hs
  · have hh : x ^ 2 ≤ 1 / 25 := by nlinarith [(abs_le.mp hs).1, (abs_le.mp hs).2]
    refine le_trans (by norm_num : (33 : ℝ) * 1 ≤ 99 / 25 * (73 / 25) ^ 2) ?_
    exact mul_le_mul (by linarith) (by nlinarith [sq_nonneg (x ^ 2 - 1 / 25)])
      (sq_nonneg _) (by linarith)
  rw [mul_zero]
  exact mul_nonneg (by nlinarith [(abs_le.mp hx).1, (abs_le.mp hx).2]) (sq_nonneg _)

/-- In the other case the second, fourth and sixth moments bound the mass
within $1/5$ of zero by $5/11 + o(1)$. -/
theorem mellinSmallTraceFraction_of_fourth_zero (hq : q % 4 = 1)
    (h : marginalSpectrum K ι 4 0 0 1 = 0) {δ : ℝ} (hδ : 5 / 11 < δ) :
    ∀ᶠ i in atTop, mellinSmallTraceFraction hq (1 / 5) i < δ := by
  have he : axisInt K ι 2 = 0 := by
    change -marginalSpectrum K ι 4 0 0 1 = 0
    simp [h]
  have hl (r : ℕ) (hr : 1 ≤ r) : Tendsto (fun i ↦ tower hq i (leftU (2 * r))) atTop
      (𝓝 0) := by
    simpa only [axis_path ι hq he r hr, Int.cast_zero] using axis_tendsto ι hq r hr
  have ht := (((hl 1 (by decide)).const_mul 9).const_sub 15 |>.add
    ((hl 2 (by decide)).const_mul 8)).sub ((hl 3 (by decide)).const_mul 4)
  filter_upwards [eventually_gt_atTop 0, ht.eventually_lt_const (by linarith :
    15 - 9 * (0 : ℝ) + 8 * 0 - 4 * 0 < 33 * δ)] with i hi hu
  rw [smallTrace_eq hq _ i hi.ne']
  have hv : tower hq i ((33 : ℝ) • smallTrace (1 / 5)) ≤
      tower hq i ((15 : ℝ) • (1 : Test) - (9 : ℝ) • leftU 2 +
        (8 : ℝ) • leftU 4 - (4 : ℝ) • leftU 6) := by
    unfold tower
    split <;> apply avg_mono <;> intro x y hx _ <;>
      simpa only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.one_apply,
        smul_eq_mul, mul_one] using majorant x y hx
  simp only [map_smul, map_add, map_sub, smul_eq_mul, tower_one, mul_one] at hv
  exact lt_of_mul_lt_mul_left (hv.trans_lt hu) (by norm_num : (0 : ℝ) ≤ 33)

/-- It suffices to keep strictly more than half the traces uniformly away
from zero along an unbounded sequence of extensions. This is also necessary. -/
theorem marginalSpectrum_lt_one_iff_small_trace (hq : q % 4 = 1) :
    (∀ m n : ℕ, 3 ≤ m + n → ∀ j : ℤ,
      ∀ z ∈ (marginalSpectrum K ι m n j).support, ‖z‖ < 1) ↔
    ∃ ε > 0, ∃ δ < 1 / 2, ∃ᶠ i in atTop, mellinSmallTraceFraction hq ε i ≤ δ := by
  rw [marginalSpectrum_lt_one_iff_fourth_one ι hq]
  constructor
  · intro h
    exact ⟨1 / 5, by norm_num, 7 / 15, by norm_num,
      ((mellinSmallTraceFraction_of_fourth_zero ι hq h (δ := 7 / 15)
        (by norm_num)).mono fun _ ht ↦ ht.le).frequently⟩
  rintro ⟨ε, hε, δ, hδ, hf⟩
  exact (marginalSpectrum_fourth_one_cases ι hq).resolve_right fun h ↦
    hf ((mellinSmallTraceFraction_of_fourth_exception ι hq h hε hδ).mono fun _ ht ↦ ht.not_ge)

end Paley.Arithmetic.MellinMultConv
