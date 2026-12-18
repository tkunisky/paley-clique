/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.MellinCubicUnconditional
import all Paley.Arithmetic.MellinCubicCharThreeAndIntegralWeights
import all Paley.Arithmetic.MellinCubicGoodTwistExclusion
import all Paley.Arithmetic.MellinDegreeFourAndOpen
import all Paley.Arithmetic.MellinAndOpenWordSealing
import all Paley.Arithmetic.MellinHigherDegree
import all Paley.Arithmetic.MellinSealing
import all Paley.Arithmetic.MellinMultConv
import all Paley.Arithmetic.MellinModTwoEuler
import all Paley.Arithmetic.LegendreIrreducibility
import all Paley.Arithmetic.NecklaceMiddleConvStep
import all Paley.Arithmetic.MellinPhaseAndMixed
import all Paley.Arithmetic.MellinMixedMiddle

/-!
# Even Mellin moments and the cross sign

Let `c` denote the signed marginal spectrum in bidegree `(2r,0)` at phase zero.
Strict decay for all these axes is equivalent to evenness of `c 1 + c (-1)` for every
`r ≥ 2`, the parity of one coefficient after passing to the quadratic extension.
The equivalence is unconditional.
Proving the parity in general remains open.

At the first exceptional degree, the lower moments bound the Chebyshev average
asymptotically between negative one and two.
The polynomial `x²(1+x) ≥ 5x - 3` on `[-1,1]` bounds correlations
with frequencies of order greater than three, including those of infinite order.
The coefficients are integers, so these correlations vanish.
On each parity class of extension degrees the mean is therefore subject to an
integer constraint.
If the mean is two, a Chebyshev identity forces the mean in the next even degree
to lie within one half of one.
Evenness in both degrees thus forces the mean to vanish.
Cubic base change preserves this parity because inverse roots have equal coefficients.
This also eliminates the primitive cube roots.

For the cross term, a congruence modulo four prevents opposite traces at quadratic pairs.
If the unequal fourth moments decay and the sign fails, the mean squared difference
of the squared traces tends to zero.
Its unnormalized sum is nevertheless unbounded along odd extension degrees.
Integral weights force unequal coefficients at the two real roots of weight minus one.
Galois symmetry excludes this for nonsquare field orders.
For primes congruent to three modulo four, it suffices to check one additional
cross parity on the field of order the square of the prime.
The final bound also needs a uniform estimate on negative multiplicities after cancellation.

In Convolution and Equidistribution, Theorems 14.1 and 15.1, Katz uses the unique
singularity at one to rule out nontrivial translates and deduce Lie irreducibility.
Theorem 15.2 distinguishes Kummer twists by local monodromy at zero and excludes
translation by minus one using the singularity at one.
Here we work with traces and prove that more than three quarters of all characters
have infinitely many distinct traces on dyadic norm lifts.
The passage from these trace statements to a monodromy group is not formalized here.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

noncomputable section

open AlgebraicGeometry

namespace Paley.Arithmetic.MellinMultConv

open FiniteField Filter Topology MellinSheaf MellinModTwoEuler NecklaceSealing
open WeilSheaf TameCurveBound LegendreSheaf LegendreSymPower NecklaceMC QuadraticKummer

variable {K : Type} [Field K] [Fintype K]

local notation "q" => Fintype.card K
local notation "E" => PadicAlgCl 2
local notation "L" n:max => galoisExtension K n
local notation "χ" => MulChar.ringHomComp (quadraticChar K) (Int.castRingHom ℂ)
attribute [local instance] extensionFintype extensionDecidableEq

section Congruences

variable [DecidableEq K]

private lemma cubic_mod_four (hq : q % 4 = 1) {x : K} (h₀ : x ≠ 0) (h₁ : x ≠ 1) :
    (4 : ℤ) ∣ LegendreIrred.cubic x - 2 := by
  let c := quadraticChar K
  let d (t : K) := c (t * (t - 1) * (t - x)) - c t - c (t - 1) - c (t - x) + 2
  have hd : (4 : ℤ) ∣ ∑ t ∈ (LegendreIrred.good K).erase x, d t := by
    refine Finset.dvd_sum fun t ht ↦ ?_
    obtain ⟨hx, ht⟩ := Finset.mem_erase.mp ht
    obtain ⟨ho, ht⟩ := Finset.mem_erase.mp ht
    have hz := (Finset.mem_erase.mp ht).1
    simp only [d, c, map_mul]
    rcases quadraticChar_dichotomy hz with h | h <;>
      rcases quadraticChar_dichotomy (sub_ne_zero.mpr ho) with h' | h' <;>
      rcases quadraticChar_dichotomy (sub_ne_zero.mpr hx) with h'' | h'' <;>
      norm_num [h, h', h'']
  have hx : x ∈ LegendreIrred.good K := by simp [LegendreIrred.good, h₀, h₁]
  have ht : ∑ t, d t = LegendreIrred.cubic x + q * (2 : ℤ) := by
    have hs : ∑ t, c t = 0 :=
      quadraticChar_sum_zero (Basic.ringChar_ne_two_of_card_mod_four hq)
    have hs' (a : K) : ∑ t, c (t - a) = 0 := ((Equiv.subRight a).sum_comp c).trans hs
    simp only [d, Finset.sum_add_distrib, Finset.sum_sub_distrib, hs, hs', sub_zero,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rfl
  rw [LegendreIrred.puncture d, ← Finset.add_sum_erase _ _ hx] at ht
  have he : d 0 + d 1 + d x = 4 - 2 * c x - 2 * c (1 - x) := by
    simp only [d, c, zero_mul, sub_self, mul_zero, zero_sub, sub_zero, quadraticChar_zero,
      map_one, Basic.quadraticChar_sub_comm hq x 1]
    rw [Basic.quadraticChar_neg_one_of_card_mod_four hq,
      ← neg_one_mul x, map_mul, Basic.quadraticChar_neg_one_of_card_mod_four hq]
    ring
  change _ = 4 - 2 * quadraticChar K x - 2 * quadraticChar K (1 - x) at he
  rcases quadraticChar_dichotomy h₀ with h | h <;>
    rcases quadraticChar_dichotomy (sub_ne_zero.mpr h₁.symm) with h' | h' <;> omega

open Classical in
private lemma char_sum_good (η : MulChar K ℂ) :
    ∑ t ∈ LegendreIrred.good K, η t = if η = 1 then (q : ℂ) - 2 else -1 := by
  classical
  rw [LegendreIrred.good, Finset.sum_erase_eq_sub (by simp),
    Finset.sum_erase_eq_sub (by simp), MulChar.map_zero, map_one]
  split_ifs with h
  · rw [h, MulChar.sum_one_eq_card_units, Fintype.card_units, Nat.cast_sub Fintype.card_pos,
      Nat.cast_one]
    ring
  rw [MulChar.sum_eq_zero_of_ne_one h]
  ring

private lemma sum_signed_ne_zero (hq : q % 4 = 1) (η : MulChar K ℂ) (b : K → ℤ)
    (m : ℤ) (hm : ¬(2 : ℤ) ∣ m)
    (he : ∑ t ∈ LegendreIrred.good K, η t * b t = (m : ℂ)) :
    ∑ t ∈ LegendreIrred.good K,
      η t * b t * (quadraticChar K (1 - t) : ℂ) * (LegendreIrred.cubic t : ℂ) ≠ 0 := by
  obtain ⟨ι⟩ := PadicAlgCl.nonempty_ringHom_complex 2
  obtain ⟨ξ, hξ, -⟩ := exists_lift_mulChar K ι η
  let a (t : K) := quadraticChar K (1 - t) * LegendreIrred.cubic t
  have hi : (∑ t ∈ LegendreIrred.good K, ξ t * b t * ((a t : E) - 2) / 4) ∈ integers := by
    refine Subalgebra.sum_mem _ fun t ht ↦ ?_
    obtain ⟨ht₁, ht⟩ := Finset.mem_erase.mp ht
    have ht₀ := (Finset.mem_erase.mp ht).1
    have hd : (4 : ℤ) ∣ a t - 2 := by
      have h := cubic_mod_four hq ht₀ ht₁
      unfold a
      rcases quadraticChar_dichotomy (sub_ne_zero.mpr ht₁.symm) with e | e <;> rw [e] <;> omega
    obtain ⟨d, hd⟩ := hd
    rw [← Int.cast_ofNat (R := E) (n := 2), ← Int.cast_sub, hd, Int.cast_mul,
      Int.cast_ofNat, mul_div_assoc, mul_div_cancel_left₀ _ (by norm_num)]
    exact integers.mul_mem (integers.mul_mem (integralValue ξ (Units.mk0 t ht₀)).property
      (intCast_mem integers _)) (intCast_mem integers _)
  intro hz
  have hw : (∑ t ∈ LegendreIrred.good K, ξ t * b t * ((a t : E) - 2) / 4) =
      ((2 : E) ^ 1)⁻¹ * (-m : ℤ) := by
    apply ι.injective
    simp only [← Finset.sum_div, map_div₀, map_sum, map_mul, map_sub, a, Int.cast_mul,
      map_intCast, map_ofNat, map_inv₀, pow_one, Int.cast_neg, map_neg,
      ← MulChar.ringHomComp_apply, hξ, mul_sub, ← mul_assoc, Finset.sum_sub_distrib,
      ← Finset.sum_mul, hz, he]
    ring
  rw [hw] at hi
  exact hm (by simpa using integer_dvd 1 hi)

/-- No signed Mellin sum vanishes, including the trivial and quadratic twists. -/
theorem mellinSignedSum_ne_zero (hq : q % 4 = 1) (η : MulChar K ℂ) :
    mellinSignedSum K hq η ≠ 0 := by
  classical
  let m : ℤ := if η = 1 then (q : ℤ) - 2 else -1
  have hm : ¬(2 : ℤ) ∣ m := by unfold m; split <;> omega
  have he : ∑ t ∈ LegendreIrred.good K, η t * ((1 : ℤ) : ℂ) = (m : ℂ) := by
    simp [m, char_sum_good]
  refine mul_ne_zero (by positivity : (q : ℂ)⁻¹ ≠ 0) ?_
  simpa only [LegendreIrred.good, LegendreIrred.cubic, Int.cast_sum, Int.cast_one, mul_one]
    using sum_signed_ne_zero hq η (fun _ ↦ 1) m hm he

/-- Restricting to square parameters still gives a nonzero sum. Thus a quadratic twist
cannot change a signed Mellin sum to its negative. -/
theorem mellinSignedSum_add_quad_ne_zero (hq : q % 4 = 1) (η : MulChar K ℂ) :
    mellinSignedSum K hq η + mellinSignedSum K hq (η * χ) ≠ 0 := by
  classical
  let b (t : K) := (1 + quadraticChar K t) / 2
  have hb (t : K) (ht : t ∈ LegendreIrred.good K) :
      2 * (η t * (b t : ℂ)) = η t + (η * χ) t := by
    have hn := (Finset.mem_erase.mp (Finset.mem_erase.mp ht).2).1
    have he : 2 * b t = 1 + quadraticChar K t := by
      unfold b
      rcases quadraticChar_dichotomy hn with h | h <;> rw [h] <;> decide
    rw [MulChar.mul_apply, MulChar.ringHomComp_apply, eq_intCast]
    have he' : 2 * (b t : ℂ) = 1 + quadraticChar K t := by exact_mod_cast he
    linear_combination (η t) * he'
  let a (ξ : MulChar K ℂ) : ℤ := if ξ = 1 then (q : ℤ) - 2 else -1
  obtain ⟨m, hm, he⟩ : ∃ m : ℤ, ¬2 ∣ m ∧ 2 * m = a η + a (η * χ) := by
    refine ⟨(a η + a (η * χ)) / 2, ?_⟩
    unfold a
    split_ifs <;> omega
  have hs : ∑ t ∈ LegendreIrred.good K, η t * (b t : ℂ) = (m : ℂ) := by
    apply mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0)
    rw [Finset.mul_sum, Finset.sum_congr rfl hb, Finset.sum_add_distrib, char_sum_good,
      char_sum_good]
    simpa [a] using congrArg (Int.cast : ℤ → ℂ) he.symm
  rw [mellinSignedSum, mellinSignedSum, ← mul_add, ← Finset.sum_add_distrib]
  refine mul_ne_zero (by positivity) ?_
  have hn := mul_ne_zero (by norm_num : (2 : ℂ) ≠ 0) (sum_signed_ne_zero hq η b m hm hs)
  apply ne_of_eq_of_ne _ hn
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  rw [LegendreIrred.cubic, Int.cast_sum, ← mul_assoc, ← mul_assoc, hb t ht, add_mul, add_mul]

end Congruences

open NecklaceTwistedOrigin

variable [Fact (ringChar K ≠ 2)] (ι : E →+* ℂ)
local notation "S" m:max n:max => marginalSpectrum K ι m n 0

/-! ## Detecting unequal traces in odd extension degrees -/

private lemma large_pair [DecidableEq K] (hq : q % 4 = 1) (hs : 4 ≤ Real.sqrt q)
    (η : MulChar K ℂ) (hx : 5 / 4 < ‖mellinSignedSum K hq η‖) :
    ∃ a b : ℂ, ‖a‖ = 1 ∧ ‖b‖ = 1 ∧
      mellinSignedSum K hq η = a + b ∧ ∀ n, normLiftSum hq η n = a ^ n + b ^ n := by
  obtain ⟨τ⟩ := PadicAlgCl.nonempty_ringHom_complex 2
  obtain ⟨ξ, rfl, -⟩ := exists_lift_mulChar K τ η
  obtain ⟨H, B, hp, hb, ht⟩ := twist_decomposition τ ξ
  have hr : Module.finrank E H.carrier = 2 ∧ Module.finrank E B.carrier = 0 := by
    have h := twist_ranks τ ξ H B ht
    have ht' := normalized_trace τ ξ H B ht one_ne_zero
    rw [pow_one, pow_one] at ht'
    rw [twist_at_one τ hq, ht', norm_div, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), lt_div_iff₀ (by positivity)] at hx
    have hh := hp.hasWeightsAtMost.norm_map_trace_frobeniusEnd_pow_le 1
    have hl := hb.norm_map_trace_frobeniusEnd_pow_le 1
    rw [← Real.sqrt_eq_rpow, pow_one] at hh
    rw [zero_div, Real.rpow_zero, one_pow, mul_one] at hl
    have ha := hx.trans_le ((norm_add_le _ _).trans (add_le_add hh hl))
    by_contra hf
    have hc : (Module.finrank E H.carrier : ℝ) + Module.finrank E B.carrier = 2 := by
      exact_mod_cast h
    have hd : (Module.finrank E H.carrier : ℝ) ≤ 1 := by
      exact_mod_cast (by omega : Module.finrank E H.carrier ≤ 1)
    nlinarith only [ha, hc, hd, hs]
  have : Subsingleton B.carrier := Module.finrank_zero_iff.mp hr.2
  obtain ⟨a, b, he⟩ := Multiset.card_eq_two.mp ((roots_card H).trans hr.1)
  let u (x : E) := τ x / (Real.sqrt q : ℂ)
  have hu (x : E) (hx : x ∈ H.frobeniusEnd.charpoly.roots) : ‖u x‖ = 1 := by
    rw [show u x = _ from rfl, norm_div, hp x (NecklaceTwistedOrigin.eigen hx),
      ← Real.sqrt_eq_rpow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
      div_self (by positivity)]
  have h (n : ℕ) (hn : n ≠ 0) :
      τ (tr (twistH ξ) n) / (q : ℂ) ^ n = u a ^ n + u b ^ n := by
    have hb₀ : tr B n = 0 := LinearMap.trace_eq_zero_of_subsingleton _
    rw [normalized_trace τ ξ H B ht hn, hb₀, tr, map_zero, add_zero,
      LinearMap.trace_pow_eq_sum_pow_roots_charpoly, he]
    simp [u, div_pow, add_div]
  refine ⟨u a, u b, hu a (by simp [he]), hu b (by simp [he]), ?_, fun n ↦ ?_⟩
  · rw [twist_at_one τ hq]
    simpa only [pow_one] using h 1 one_ne_zero
  by_cases hn : n = 0
  · norm_num [normLiftSum, hn]
  rw [normLiftSum, dite_eq_right hn, twist_over_extension τ hq ξ hn]
  exact h n hn

private def pairSq (a b : ℂ) : ℂ →₀ ℤ :=
  Finsupp.single (a * a) 1 + Finsupp.single (a * b) 2 + Finsupp.single (b * b) 1

private lemma pairSq_eval (a b : ℂ) (n : ℕ) :
    powerEval n (pairSq a b) = (a ^ n + b ^ n) ^ 2 := by
  have hs (z : ℂ) (m : ℤ) : powerEval n (Finsupp.single z m) = (m : ℂ) * z ^ n := by
    change (Finsupp.single z m).sum (fun w d ↦ (d : ℂ) * w ^ n) = _
    rw [Finsupp.sum_single_index (by simp)]
  simp only [pairSq, map_add, hs, mul_pow, Int.cast_one, Int.cast_ofNat]
  ring

private lemma pairSq_zero {a b z : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hz : ‖z‖ ≠ 1) :
    pairSq a b z = 0 := by
  have h (x y : ℂ) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) : z ≠ x * y :=
    fun he ↦ hz (by rw [he, norm_mul, hx, hy, one_mul])
  simp [pairSq, Finsupp.single_eq_of_ne (h a a ha ha), Finsupp.single_eq_of_ne (h a b ha hb),
    Finsupp.single_eq_of_ne (h b b hb hb)]

/-- Distinct large Mellin sums at a quadratic pair give positive mean square for the
difference of their squares, even after deleting all even extension degrees.
The factor `1 - (-1)^i` selects the odd degrees and doubles the difference there. -/
theorem normLift_quad_separation [DecidableEq K] (hq : q % 4 = 1) (hs : 4 ≤ Real.sqrt q)
    (η : MulChar K ℂ) (hx : 5 / 4 < ‖mellinSignedSum K hq η‖)
    (hy : 5 / 4 < ‖mellinSignedSum K hq (η * χ)‖)
    (hne : mellinSignedSum K hq η ≠ mellinSignedSum K hq (η * χ)) :
    ∃ r : ℝ, 1 ≤ r ∧ Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ i ∈ Finset.range N,
      ‖(1 - (-1 : ℂ) ^ i) * (normLiftSum hq η i ^ 2 - normLiftSum hq (η * χ) i ^ 2)‖ ^ 2)
        atTop (𝓝 r) := by
  obtain ⟨a, b, ha, hb, hx', ht⟩ := large_pair hq hs η hx
  obtain ⟨c, d, hc, hd, hy', hu⟩ := large_pair hq hs (η * χ) hy
  let u := pairSq a b - pairSq c d
  let v := u - u.mapDomain Neg.neg
  have hv (i : ℕ) : powerEval i v =
      (1 - (-1 : ℂ) ^ i) * ((a ^ i + b ^ i) ^ 2 - (c ^ i + d ^ i) ^ 2) := by
    rw [show v = _ from rfl, reflected_powers, show u = _ from rfl, map_sub,
      pairSq_eval, pairSq_eval]
  have hn : v ≠ 0 := by
    intro h
    have h₁ := hv 1
    rw [h, map_zero, pow_one, pow_one, pow_one, pow_one, pow_one, ← hx', ← hy'] at h₁
    rw [sq_sub_sq] at h₁
    exact mul_ne_zero (by norm_num : 1 - (-1 : ℂ) ≠ 0)
      (mul_ne_zero (mellinSignedSum_add_quad_ne_zero hq η) (sub_ne_zero.mpr hne)) h₁.symm
  have hs' (z : ℂ) (hz : z ∈ v.support) : ‖z‖ = 1 := by
    by_contra he
    apply Finsupp.mem_support_iff.mp hz
    have hm := Finsupp.mapDomain_apply_of_injective (neg_injective (G := ℂ)) u (-z)
    rw [neg_neg] at hm
    have hh : ‖-z‖ ≠ 1 := by rwa [norm_neg]
    simp only [v, Finsupp.sub_apply, hm, u, pairSq_zero ha hb he, pairSq_zero hc hd he,
      pairSq_zero ha hb hh, pairSq_zero hc hd hh, sub_zero]
  refine ⟨∑ z ∈ v.support with ‖z‖ = 1, (v z : ℝ) ^ 2, ?_, ?_⟩
  · obtain ⟨z, hz⟩ := Finsupp.support_nonempty_iff.mpr hn
    have h : 1 ≤ |(v z : ℝ)| := by
      exact_mod_cast Int.one_le_abs (Finsupp.mem_support_iff.mp hz)
    exact le_trans (show 1 ≤ (v z : ℝ) ^ 2 by nlinarith [sq_abs (v z : ℝ)])
      (Finset.single_le_sum (f := fun w ↦ (v w : ℝ) ^ 2) (fun _ _ ↦ sq_nonneg _)
        (Finset.mem_filter.mpr ⟨hz, hs' z hz⟩))
  simp only [ht, hu, ← hv]
  exact mean_square v.support v (fun z hz ↦ (hs' z hz).le)

private def difference : Test := fun x y ↦ (x ^ 2 - y ^ 2) ^ 2

private def witness : Test := fun x y ↦
  (x - y) ^ 2 * (x ^ 2 + x * y + y ^ 2 - 7 / 4) - 8 * difference x y

private lemma witness_bound (x y : ℝ) (hx : |x| ≤ 2) (hy : |y| ≤ 2) :
    witness x y ≤ 192 ∧
      (0 < witness x y → 5 / 4 < |x| ∧ 5 / 4 < |y| ∧ x ≠ y) := by
  have hh : (x - y) ^ 2 ≤ 16 := by nlinarith [abs_le.mp hx, abs_le.mp hy]
  have h : x ^ 2 + x * y + y ^ 2 - 7 / 4 ≤ 12 := by
    nlinarith [abs_le.mp hx, abs_le.mp hy, sq_nonneg (x - y)]
  have he : witness x y = (x - y) ^ 2 * (x ^ 2 + x * y + y ^ 2 - 7 / 4 - 8 * (x + y) ^ 2) := by
    unfold witness difference
    ring
  constructor
  · unfold witness difference
    nlinarith only [mul_le_mul_of_nonneg_left h (sq_nonneg (x - y)), hh,
      sq_nonneg (x ^ 2 - y ^ 2)]
  rw [he]
  intro hp
  have h₁ := pos_of_mul_pos_right hp (sq_nonneg _)
  have hl (a b : ℝ) (ha : (a - b) ^ 2 ≤ 16)
      (hp : 0 < a ^ 2 + a * b + b ^ 2 - 7 / 4 - 8 * (a + b) ^ 2) : 5 / 4 < |a| := by
    by_contra! h'
    have h₃ : a ^ 2 ≤ (5 / 4) ^ 2 := by simpa using pow_le_pow_left₀ (abs_nonneg _) h' 2
    nlinarith only [h₃, hp, sq_nonneg (a - b + 30 * (a + b)), ha]
  exact ⟨hl x y hh h₁, hl y x (by linarith) (by linarith),
    fun e ↦ by simp [e] at hp⟩

omit [Fact (ringChar K ≠ 2)] in
private lemma card_chars [Fintype (MulChar K ℂ)] :
    (Fintype.card (MulChar K ℂ) : ℝ) = (q : ℝ) - 1 := by
  classical
  have h : Fintype.card (MulChar K ℂ) = q - 1 := by
    rw [← Fintype.card_units, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
    exact MulChar.card_eq_card_units_of_hasEnoughRootsOfUnity K ℂ
  rw [h, Nat.cast_sub Fintype.card_pos, Nat.cast_one]

omit [Fact (ringChar K ≠ 2)] in
private lemma total_test [DecidableEq K] [inst : Fintype (MulChar K ℂ)]
    (hq : q % 4 = 1) (f : Test) :
    ((q : ℝ) - 1) * average hq f =
      ∑ η : MulChar K ℂ, f (mellinSignedSum K hq η).re (mellinSignedSum K hq (η * χ)).re := by
  rw [← card_chars (K := K), Subsingleton.elim inst (Fintype.ofFinite (MulChar K ℂ))]
  simp only [average, LinearMap.coe_mk, AddHom.coe_mk]
  rw [mul_inv_cancel_left₀ (by positivity)]

private def oddError [DecidableEq K] (hq : q % 4 = 1) (η : MulChar K ℂ) (i : ℕ) : ℝ :=
  ‖(1 - (-1 : ℂ) ^ i) * (normLiftSum hq η i ^ 2 - normLiftSum hq (η * χ) i ^ 2)‖ ^ 2

omit [Fact (ringChar K ≠ 2)] in
private lemma lift_difference [DecidableEq K] (hq : q % 4 = 1)
    (s : Finset (MulChar K ℂ)) (i : ℕ) (hi : i ≠ 0) :
    ∑ η ∈ s, oddError hq η i ≤
      2 * ((q : ℝ) ^ i * ((1 - (-1 : ℝ) ^ i) * tower hq i difference)) := by
  classical
  rcases Nat.even_or_odd i with ho | ho
  · simp [oddError, ho.neg_one_pow]
  let _ := Fintype.ofFinite (MulChar (L i) ℂ)
  let c := (quadraticChar (L i)).ringHomComp (Int.castRingHom ℂ)
  let h := normLift_card hq hi
  let x (η : MulChar (L i) ℂ) := mellinSignedSum (L i) h η
  have hr (η) : ((x η).re : ℂ) = x η :=
    Complex.conj_eq_iff_re.mp (mellinSignedSum_real_of_quad h η)
  have he (η : MulChar K ℂ) : normLift (η * χ) i = normLift η i * c := by
    ext z
    simp only [normLift, MulChar.compLocalHom_apply, MulChar.mul_apply, c,
      MulChar.ringHomComp_apply, NecklaceMC.char_norm (Basic.ringChar_ne_two_of_card_mod_four hq)]
  let g (η : MulChar (L i) ℂ) := difference (x η).re (x (η * c)).re
  have hh (η : MulChar K ℂ) : oddError hq η i = 4 * g (normLift η i) := by
    simp only [oddError, normLiftSum, dite_eq_right hi, he, ho.neg_one_pow]
    change ‖(1 - (-1 : ℂ)) * (x _ ^ 2 - x _ ^ 2)‖ ^ 2 = _
    rw [← hr, ← hr (normLift η i * c), ← Complex.ofReal_pow, ← Complex.ofReal_pow,
      ← Complex.ofReal_sub, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    norm_num [g, difference]
  have hp (η) : 0 ≤ g η := sq_nonneg _
  have ht : ((q : ℝ) ^ i - 1) * tower hq i difference = ∑ η, g η := by
    rw [tower, dite_eq_right hi, ← total_test h difference, ext_card hi, Nat.cast_pow]
  simp_rw [hh, ← Finset.mul_sum]
  rw [ho.neg_one_pow]
  have hsub : ∑ η ∈ s, g (normLift η i) ≤ ∑ η, g η := by
    rw [← Finset.sum_image (normLift_injective i).injOn]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun η _ _ ↦ hp η)
  have hn : 0 ≤ tower hq i difference := by
    rw [tower, dite_eq_right hi]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  linarith only [ht, hsub, hn]

private lemma witness_sum_bound [DecidableEq K] (hq : q % 4 = 1) (hs : 4 ≤ Real.sqrt q)
    (C : ℝ) (hC : ∀ᶠ i : ℕ in atTop,
      (q : ℝ) ^ i * ((1 - (-1 : ℝ) ^ i) * tower hq i difference) ≤ C) :
    ((q : ℝ) - 1) * average hq witness ≤ 384 * C := by
  classical
  let _ := Fintype.ofFinite (MulChar K ℂ)
  let x (η : MulChar K ℂ) := mellinSignedSum K hq η
  let f (η : MulChar K ℂ) := witness (x η).re (x (η * χ)).re
  let s := Finset.univ.filter fun η ↦ 0 < f η
  have hb (η) := (Complex.abs_re_le_norm (x η)).trans (norm_mellinSignedSum_le_two hq η)
  have ht (η) (hη : η ∈ s) : ∃ r : ℝ, 1 ≤ r ∧
      Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ i ∈ Finset.range N, oddError hq η i)
        atTop (𝓝 r) := by
    obtain ⟨hx, hy, hn⟩ := (witness_bound _ _ (hb η) (hb (η * χ))).2 (Finset.mem_filter.mp hη).2
    exact normLift_quad_separation hq hs η (hx.trans_le (Complex.abs_re_le_norm _))
      (hy.trans_le (Complex.abs_re_le_norm _)) (fun e ↦ hn (congrArg Complex.re e))
  choose! r hr ht' using ht
  have hh : ∑ η ∈ s, r η ≤ 2 * C := by
    have hl := tendsto_finsetSum s fun η hη ↦ ht' η hη
    simp only [← Finset.mul_sum] at hl
    simp_rw [Finset.sum_comm (s := s)] at hl
    refine mean_le hl (tendsto_const_nhds (x := 2 * C) (f := atTop (α := ℕ))).cesaro ?_
    filter_upwards [hC, eventually_gt_atTop 0] with i hc hi
    exact (lift_difference hq s i hi.ne').trans (by linarith)
  rw [total_test]
  have he : ∑ η, f η ≤ ∑ η ∈ s, (192 : ℝ) := by
    rw [Finset.sum_filter]
    refine Finset.sum_le_sum fun η _ ↦ ?_
    split_ifs with h
    · exact (witness_bound _ _ (hb η) (hb _)).1
    exact le_of_not_gt h
  have hl : ∑ η ∈ s, (1 : ℝ) ≤ ∑ η ∈ s, r η := Finset.sum_le_sum hr
  rw [Finset.sum_const, nsmul_eq_mul] at he hl
  change ∑ η, f η ≤ _
  linarith only [he, hl, hh]

omit [Fact (ringChar K ≠ 2)] in
private lemma unbounded_difference (hq : q % 4 = 1)
    (hw : Tendsto (fun n ↦ tower hq n witness) atTop (𝓝 (1 / 2))) (C : ℝ) :
    ∃ᶠ i in atTop, C < (q : ℝ) ^ i * ((1 - (-1 : ℝ) ^ i) * tower hq i difference) := by
  by_contra h
  push Not at h
  have hp := tendsto_pow_atTop_atTop_of_one_lt
    (show 1 < (q : ℝ) by exact_mod_cast Fintype.one_lt_card)
  have ht : Tendsto (fun i : ℕ ↦ 2 * i + 1) atTop atTop :=
    tendsto_atTop_mono (f := id) (by intro n; simp only [id]; omega) tendsto_id
  obtain ⟨i, hl, hb, hs⟩ := (ht.eventually
    ((hw.eventually_const_le (by norm_num : (1 : ℝ) / 4 < 1 / 2)).and
      ((hp.eventually (eventually_gt_atTop (1536 * C + 1))).and
        ((tower_growth K).eventually (eventually_ge_atTop 4))))).exists
  let d := 2 * i + 1
  have hd : d ≠ 0 := Nat.succ_ne_zero _
  have he := normLift_card hq hd
  have : Fact (ringChar (L d) ≠ 2) := ⟨Basic.ringChar_ne_two_of_card_mod_four he⟩
  have hu : Tendsto (fun n ↦ d * n) atTop atTop :=
    tendsto_atTop_mono (fun n ↦ Nat.le_mul_of_pos_left n (Nat.pos_of_ne_zero hd)) tendsto_id
  have h' : ∀ᶠ n : ℕ in atTop, (Fintype.card (L d) : ℝ) ^ n *
      ((1 - (-1 : ℝ) ^ n) * tower he n difference) ≤ C := by
    filter_upwards [hu.eventually h, eventually_gt_atTop 0] with n hn hn'
    have hdn := mul_ne_zero hd hn'.ne'
    have ho : Odd d := ⟨i, rfl⟩
    have ht' : tower he n difference = tower hq (d * n) difference := by
      rw [tower, tower, dite_eq_right hn'.ne', dite_eq_right hdn]
      exact average_transfer _ _ (by rw [ext_card hn'.ne', ext_card hdn, ext_card hd, pow_mul]) _
    rw [ht', ext_card hd, Nat.cast_pow, ← pow_mul]
    rwa [pow_mul (-1 : ℝ) d, ho.neg_one_pow] at hn
  have ht' := witness_sum_bound he (by rw [ext_card hd, Nat.cast_pow]; exact hs) C h'
  rw [ext_card hd, Nat.cast_pow] at ht'
  change 1 / 4 ≤ tower hq d witness at hl
  rw [tower, dite_eq_right hd] at hl
  have hn : 0 ≤ (q : ℝ) ^ d - 1 := sub_nonneg.mpr
    (one_le_pow₀ (by exact_mod_cast Fintype.one_lt_card.le))
  linarith only [hb, ht', mul_le_mul_of_nonneg_left hl hn]

open Paley.FreeProb.AmalgamatedCentering

private lemma u_values (x : ℝ) : chebUHalf 1 x = x ∧ chebUHalf 2 x = x ^ 2 - 1 ∧
    chebUHalf 3 x = x ^ 3 - 2 * x ∧ chebUHalf 4 x = x ^ 4 - 3 * x ^ 2 + 1 := by
  obtain ⟨h₃, -, -, h₂, -, -, h₁, -⟩ := cubic_polys x 0
  have h₄ := (higher_polys x 0).1
  simpa only [chebUHalf, realTest, Nat.cast_zero, Polynomial.Chebyshev.U_zero,
    Polynomial.eval_one, mul_one] using And.intro h₁ (And.intro h₂ (And.intro h₃ h₄))

private lemma difference_expand :
    difference = leftU 4 + rightU 4 + (leftU 2 + rightU 2) + (2 : ℝ) • (1 : Test) -
      (2 : ℝ) • (leftU 2 * rightU 2) := by
  ext x y
  simp only [difference, leftU, rightU, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.mul_apply,
    Pi.one_apply, smul_eq_mul, (u_values x).2.1, (u_values x).2.2.2,
    (u_values y).2.1, (u_values y).2.2.2]
  ring

private lemma witness_expand :
    witness = leftU 4 + rightU 4 + (5 / 4 : ℝ) • (leftU 2 + rightU 2) +
      (1 / 2 : ℝ) • (1 : Test) - (leftU 3 * rightU 1 + leftU 1 * rightU 3) -
      (1 / 2 : ℝ) • (leftU 1 * rightU 1) - (8 : ℝ) • difference := by
  ext x y
  simp only [witness, leftU, rightU, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.mul_apply,
    Pi.one_apply, smul_eq_mul, (u_values x).1, (u_values x).2.1, (u_values x).2.2.1,
    (u_values x).2.2.2, (u_values y).1, (u_values y).2.1, (u_values y).2.2.1,
    (u_values y).2.2.2]
  ring

private lemma witness_limit (hq : q % 4 = 1)
    (h₄ : ∀ z ∈ (S 4 0).support, ‖z‖ < 1)
    (h₃ : ∀ z ∈ (S 3 1).support, ‖z‖ < 1)
    (hd : Tendsto (fun i ↦ tower hq i difference) atTop (𝓝 0)) :
    Tendsto (fun n ↦ tower hq n witness) atTop (𝓝 (1 / 2)) := by
  have ha : ∀ r : ℕ, 2 ≤ r → r ≤ 2 →
      ∀ z ∈ (marginalSpectrum K ι (2 * r) 0 0).support, ‖z‖ < 1 := by
    intro r hr hr'
    rw [show r = 2 by omega]
    exact h₄
  have ax (f : ℕ → Test) (hf : f = leftU ∨ f = rightU) (r : ℕ) (h : 0 < r) (h' : r ≤ 2) :
      Tendsto (fun n ↦ tower hq n (f (2 * r))) atTop (𝓝 0) := by
    simpa only [ite_eq_right h.ne'] using axis_limit ι hq ha f hf r h'
  have h₁ := tower_zero ι hq 1 1 (fun z hz ↦ by
    refine (marginalSpectrum_through_cubic_axis ι hq 1 1 0 (by decide)
      (.inl (by decide)) z hz).trans_lt ?_
    rw [div_lt_one (by positivity), Real.lt_sqrt (by norm_num : (0 : ℝ) ≤ 1), one_pow]
    exact_mod_cast Fintype.one_lt_card (α := K))
  have hxy := tower_zero ι hq 3 1 h₃
  have hyx := tower_zero ι hq 1 3 (spectrum_swap ι hq _ _ _ h₃)
  have ht := (ax leftU (.inl rfl) 2 (by decide) (by decide)).add
    (ax rightU (.inr rfl) 2 (by decide) (by decide))
  have ht' := (ax leftU (.inl rfl) 1 (by decide) (by decide)).add
    (ax rightU (.inr rfl) 1 (by decide) (by decide))
  simp only [witness_expand, map_add, map_sub, map_smul, smul_eq_mul, tower_one, mul_one]
  simpa only [Nat.reduceMul, zero_add, mul_zero, sub_zero] using
    (((((ht.add (ht'.const_mul (5 / 4))).add_const (1 / 2)).sub (hxy.add hyx)).sub
      (h₁.const_mul (1 / 2))).sub (hd.const_mul 8))

/-! ## Comparing the fourth spectra -/

private def diffSpec (K : Type) [Field K] [Fintype K] [Fact (ringChar K ≠ 2)]
    (ι : E →+* ℂ) : ℂ →₀ ℤ :=
  (2 : ℤ) • (marginalSpectrum K ι 2 2 0 - marginalSpectrum K ι 4 0 0 -
    marginalSpectrum K ι 2 0 0 - marginalSpectrum K ι 0 0 0)

private lemma diff_eval (hq : q % 4 = 1) {i : ℕ} (hi : i ≠ 0) :
    powerEval i (diffSpec K ι) = (tower hq i difference : ℂ) := by
  have ha := axis_powers ι hq hi
  have hb : powerEval i (S 2 2) = -(tower hq i (leftU 2 * rightU 2) : ℂ) := by
    rw [show powerEval i (S 2 2) = momentSeq K ι 2 2 0 i from
      (marginalSpectrum_powers ι 2 2 0 i).symm]
    rw [zero_phase_ext ι hq _ _ hi]
    norm_num
  have hh (m : ℕ) : tower hq i (rightU m) = tower hq i (leftU m) := by
    simpa only [left_zero, right_zero, one_mul, mul_one] using tower_symm ι hq 0 m i
  simp only [diffSpec, map_zsmul, map_sub, hb, ha 4 (by decide), ha 2 (by decide),
    ha 0 (by decide), left_zero, difference_expand, map_add, map_smul, smul_eq_mul, hh,
    zsmul_eq_mul]
  push_cast
  ring

private lemma diff_support {z : ℂ} (hz : z ∈ (diffSpec K ι).support) :
    z ∈ (S 2 2).support ∨ z ∈ (S 4 0).support ∨ z ∈ (S 2 0).support ∨
      z ∈ (S 0 0).support := by
  simp only [Finsupp.mem_support_iff] at *
  by_contra! h
  apply hz
  simp only [diffSpec, Finsupp.smul_apply, Finsupp.sub_apply, h.1, h.2.1, h.2.2.1,
    h.2.2.2, sub_zero, smul_zero]

private lemma diff_radius (hq : q % 4 = 1) {z : ℂ} (hz : z ∈ (diffSpec K ι).support) :
    ‖z‖ ≤ 1 ∧ ∃ w : ℤ, ‖z‖ ^ 2 = (q : ℝ) ^ w := by
  have h (m n : ℕ) (hm : z ∈ (marginalSpectrum K ι m n 0).support) :=
    And.intro (marginalSpectrum_support ι hq m n 0 hm).2
      (marginal_integral_weights_unconditional ι m n 0 hm)
  rcases diff_support ι hz with hm | hm | hm | hm <;> exact h _ _ hm

omit [Fact (ringChar K ≠ 2)] in
private lemma diff_nonneg (hq : q % 4 = 1) (i : ℕ) : 0 ≤ tower hq i difference := by
  simp only [tower, average]
  split <;> exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

private lemma low_unit (hq : q % 4 = 1) {z : ℂ} (hz : ‖z‖ = 1) :
    (S 0 0) z = Finsupp.single 1 (-1 : ℤ) z ∧ (S 2 0) z = 0 := by
  constructor
  · refine equal_of_powers _ _ (fun i hi ↦ ?_) (norm_pos_iff.mp (by rw [hz]; norm_num))
    rw [axis_powers ι hq hi 0 (by decide), left_zero, tower_one]
    change _ = (Finsupp.single (1 : ℂ) (-1 : ℤ)).sum (fun z a ↦ (a : ℂ) * z ^ i)
    rw [Finsupp.sum_single_index (by simp)]
    simp
  refine Finsupp.notMem_support_iff.mp fun h ↦ ?_
  have hu := marginalSpectrum_through_cubic_axis ι hq 2 0 0 (by decide)
    (.inl (by decide)) z h
  rw [hz, le_div_iff₀ (by positivity), one_mul] at hu
  exact hu.not_gt ((Real.lt_sqrt (by norm_num : (0 : ℝ) ≤ 1)).mpr
    (by rw [one_pow]; exact_mod_cast Fintype.one_lt_card (α := K)))

private lemma diff_one (hq : q % 4 = 1) :
    diffSpec K ι 1 = 2 * (1 + (S 2 2) 1 - (S 4 0) 1) := by
  obtain ⟨h₀, h₂⟩ := low_unit ι hq norm_one
  rw [Finsupp.single_eq_same] at h₀
  simp only [diffSpec, Finsupp.smul_apply, Finsupp.sub_apply, h₀, h₂, zsmul_eq_mul]
  ring

private lemma diff_dominates (hq : q % 4 = 1) {z : ℂ} (hz : ‖z‖ = 1) :
    |diffSpec K ι z| ≤ diffSpec K ι 1 := by
  have h := positive_leading (diffSpec K ι) (fun i ↦ tower hq i difference)
    (by filter_upwards [eventually_gt_atTop 0] with i hi
        exact ⟨diff_eval ι hq hi.ne', diff_nonneg hq i⟩)
    (show 0 < ‖z‖ by rw [hz]; norm_num)
    (fun w hw ↦ (diff_radius ι hq hw).1.trans_eq hz.symm)
  rw [hz, Complex.ofReal_one] at h
  exact_mod_cast h

/-- The mixed coefficient can fall below the fourth axis coefficient by at most one.
Equality forces the entire squared difference of the two quadratic tests to tend to zero. -/
theorem marginalSpectrum_cross_ge_axis_sub_one (hq : q % 4 = 1) :
    (S 4 0) 1 - 1 ≤ (S 2 2) 1 := by
  have h := diff_dominates ι hq norm_one
  rw [diff_one ι hq] at h
  have := (abs_nonneg _).trans h
  omega

private lemma diff_limit (hq : q % 4 = 1) (h : (S 2 2) 1 ≤ (S 4 0) 1 - 1) :
    Tendsto (fun i ↦ tower hq i difference) atTop (𝓝 0) := by
  have he (z : ℂ) (hz : z ∈ (diffSpec K ι).support) : ‖z‖ < 1 := by
    refine (diff_radius ι hq hz).1.lt_of_ne fun hh ↦ ?_
    have hd := diff_dominates ι hq hh
    rw [diff_one ι hq] at hd
    rw [abs_le] at hd
    exact Finsupp.mem_support_iff.mp hz (by omega)
  have ht : Tendsto (fun i ↦ powerEval i (diffSpec K ι)) atTop (𝓝 0) := by
    let c := diffSpec K ι
    have hl := tendsto_finsetSum c.support fun z hz ↦
      (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (he z hz)).const_mul (c z : ℂ)
    change Tendsto (fun i ↦ ∑ z ∈ c.support, (c z : ℂ) * z ^ i) atTop (𝓝 0)
    simpa only [mul_zero, Finset.sum_const_zero] using hl
  refine (Complex.continuous_re.continuousAt.tendsto.comp ht).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with i hi
  simp only [Function.comp_apply, diff_eval ι hq hi.ne', Complex.ofReal_re]

omit [Fact (ringChar K ≠ 2)] in
private lemma diff_fixed [DecidableEq K] (hq : q % 4 = 1) (σ : ℂ ≃+* ℂ) :
    σ (average hq difference : ℂ) = (average hq difference : ℂ) := by
  classical
  let _ := Fintype.ofFinite (MulChar K ℂ)
  let e : MulChar K ℂ ≃ MulChar K ℂ :=
    { toFun := fun η ↦ η.ringHomComp σ.toRingHom
      invFun := fun η ↦ η.ringHomComp σ.symm.toRingHom
      left_inv := by intro η; ext; simp
      right_inv := by intro η; ext; simp }
  have h (η : MulChar K ℂ) : σ (mellinSignedSum K hq η) = mellinSignedSum K hq (e η) := by
    simp only [mellinSignedSum, map_mul, map_sum, map_inv₀, map_natCast,
      map_intCast]
    rfl
  have hχ (η : MulChar K ℂ) : e (η * χ) = e η * χ := by ext; simp [e]
  have hm (η : MulChar K ℂ) :
      ((mellinSignedSum K hq η).re : ℂ) = mellinSignedSum K hq η :=
    Complex.conj_eq_iff_re.mp (mellinSignedSum_real_of_quad hq η)
  simp only [average, LinearMap.coe_mk, AddHom.coe_mk, Complex.ofReal_mul, Complex.ofReal_inv,
    Complex.ofReal_natCast, Complex.ofReal_sum, map_mul, map_inv₀, map_natCast, map_sum]
  refine congrArg (_ * ·) (Fintype.sum_equiv e _ _ fun η ↦ ?_)
  simp only [difference, Complex.ofReal_pow, Complex.ofReal_sub, hm, map_pow, map_sub, h, hχ]

private lemma diff_aut (hq : q % 4 = 1) (σ : ℂ ≃+* ℂ) (z : ℂ) :
    diffSpec K ι (σ z) = diffSpec K ι z := by
  classical
  by_cases hz : z = 0
  · simp [hz]
  let c := diffSpec K ι
  obtain ⟨F, hF⟩ := exists_power_test (fun w ↦ if w = σ z then 1 else 0)
  have h (i : ℕ) : σ (powerEval (i + 1) c) = powerEval (i + 1) c := by
    rw [show c = _ from rfl, diff_eval ι hq (Nat.succ_ne_zero i), tower,
      dite_eq_right (Nat.succ_ne_zero i)]
    exact diff_fixed _ σ
  have h₁ := extract_coeff c σ z F hF
  have h₂ := extract_coeff c (RingEquiv.refl ℂ) (σ z) F hF
  simp only [h] at h₁
  have he : (c (σ z) : ℂ) * σ z = (c z : ℂ) * σ z := h₂.symm.trans h₁
  exact Int.cast_injective (α := ℂ) (mul_right_cancel₀ (by simpa) he)

private lemma diff_asymmetry (hq : q % 4 = 1)
    (h₄ : ∀ z ∈ (S 4 0).support, ‖z‖ < 1)
    (h₃ : ∀ z ∈ (S 3 1).support, ‖z‖ < 1) (hs : (S 2 2) 1 < 0) :
    let t : ℂ := (Real.sqrt q : ℂ)⁻¹
    diffSpec K ι (-t) < diffSpec K ι t := by
  have hz : (S 4 0) 1 = 0 :=
    Finsupp.notMem_support_iff.mp fun h ↦ (h₄ 1 h).ne norm_one
  have hd := diff_limit ι hq (by omega)
  let c := diffSpec K ι
  let f (i : ℕ) := (1 - (-1 : ℝ) ^ i) * tower hq i difference
  have he (i : ℕ) : 0 ≤ 1 - (-1 : ℝ) ^ i ∧ 1 - (-1 : ℝ) ^ i ≤ 2 := by
    rcases Nat.even_or_odd i with h | h <;> norm_num [h.neg_one_pow]
  have hf : ∀ᶠ i in atTop, powerEval i (c - c.mapDomain Neg.neg) = (f i : ℂ) ∧ 0 ≤ f i := by
    filter_upwards [eventually_gt_atTop 0] with i h
    refine ⟨?_, mul_nonneg (he i).1 (diff_nonneg hq i)⟩
    rw [reflected_powers, show c = _ from rfl, diff_eval ι hq h.ne']
    simp [f]
  have ht : Tendsto f atTop (𝓝 0) := by
    have h := hd.const_mul 2
    rw [mul_zero] at h
    exact squeeze_zero (fun i ↦ mul_nonneg (he i).1 (diff_nonneg hq i))
      (fun i ↦ mul_le_mul_of_nonneg_right (he i).2 (diff_nonneg hq i)) h
  obtain ⟨r, hr, hu, h, -⟩ := interior_leading _ f hf ht q (by positivity)
    (unbounded_difference hq (witness_limit ι hq h₄ h₃ hd))
  have hm := Finsupp.mapDomain_apply_of_injective (neg_injective (G := ℂ)) c (-(r : ℂ))
  rw [neg_neg] at hm
  rw [Finsupp.sub_apply, hm, sub_pos] at h
  have hp : 0 < r := (by positivity : 0 < 1 / (q : ℝ)).trans hr
  have hw : ∃ w : ℤ, r ^ 2 = (q : ℝ) ^ w := by
    by_cases hh : c (r : ℂ) = 0
    · have hn : c (-(r : ℂ)) ≠ 0 := h.ne.trans_eq hh
      simpa only [norm_neg, Complex.norm_of_nonneg hp.le] using
        (diff_radius ι hq (Finsupp.mem_support_iff.mpr hn)).2
    simpa only [Complex.norm_of_nonneg hp.le] using
      (diff_radius ι hq (Finsupp.mem_support_iff.mpr hh)).2
  rw [weight_in_gap Fintype.one_lt_card hr hu hw, Complex.ofReal_inv] at h
  exact h

/-- If the two unequal fourth tests decay but the cross sign fails, the field has
square order. The discrepancy is visible at the two real roots of weight minus one. -/
theorem cross_sign_obstruction (hq : q % 4 = 1)
    (h₄ : ∀ z ∈ (S 4 0).support, ‖z‖ < 1)
    (h₃ : ∀ z ∈ (S 3 1).support, ‖z‖ < 1) (hs : (S 2 2) 1 < 0) :
    let t : ℂ := (Real.sqrt q : ℂ)⁻¹
    IsSquare q ∧ (S 2 2) 1 = -1 ∧
      (S 2 2) (-t) - (S 4 0) (-t) < (S 2 2) t - (S 4 0) t := by
  intro t
  have h := diff_asymmetry ι hq h₄ h₃ hs
  change diffSpec K ι (-t) < diffSpec K ι t at h
  have hz : (S 4 0) 1 = 0 :=
    Finsupp.notMem_support_iff.mp fun h ↦ (h₄ 1 h).ne norm_one
  refine ⟨?_, by have := marginalSpectrum_cross_ge_axis_sub_one ι hq; omega, ?_⟩
  · by_contra hn
    obtain ⟨σ, hσ⟩ := sqrt_conjugate hn
    have he : σ t = -t := by simp [t, hσ]
    exact h.ne (he ▸ diff_aut ι hq σ t)
  have hq' : 1 < (q : ℝ) := by exact_mod_cast Fintype.one_lt_card
  have ht : ‖t‖ = (Real.sqrt q)⁻¹ := by
    rw [show t = _ from rfl, norm_inv, Complex.norm_of_nonneg (by positivity)]
  have hu : 1 < Real.sqrt q := (Real.lt_sqrt (by norm_num)).mpr (by rwa [one_pow])
  have hl : 1 / (q : ℝ) < ‖t‖ := by
    rw [ht, one_div, inv_lt_inv₀ (by positivity) (by positivity)]
    nlinarith [Real.sq_sqrt (by positivity : 0 ≤ (q : ℝ))]
  have hb : ‖t‖ < 1 := by rw [ht]; exact inv_lt_one_of_one_lt₀ hu
  obtain ⟨h₀, h₂⟩ := low_axis ι hq hl hb
  obtain ⟨h₀', h₂'⟩ := low_axis ι hq (z := -t) (by rwa [norm_neg]) (by rwa [norm_neg])
  simp only [diffSpec, Finsupp.smul_apply, Finsupp.sub_apply, h₀, h₂, h₀', h₂', sub_zero,
    zsmul_eq_mul] at h
  norm_num at h
  omega

/-! ## A twist with infinitely many traces -/

private lemma quadratic_not_endpoint [DecidableEq K] (hq : q % 4 = 1) (hn : ¬IsSquare q) :
    mellinSignedSum K hq χ ^ 2 ≠ 4 := by
  have hc : ∑ x : K, (quadraticChar K (x * (1 - x ^ 2)) : ℂ) =
      (LegendreIrred.cubic (-1 : K) : ℂ) := by
    rw [LegendreIrred.cubic, Int.cast_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [show x * (1 - x ^ 2) = -1 * (x * (x - 1) * (x - -1)) by ring,
      map_mul, Basic.quadraticChar_neg_one_of_card_mod_four hq, one_mul]
  have ha : LegendreIrred.cubic (-1 : K) ≠ 0 := by
    have h := cubic_mod_four hq (neg_ne_zero.mpr (one_ne_zero (α := K))) minus_ne
    omega
  intro he
  rw [mellinSignedSum_quad_eq hq, hc] at he
  let a := LegendreIrred.cubic (-1 : K)
  have hp : (a : ℂ) ^ 2 / (q : ℂ) ≠ 0 :=
    div_ne_zero (pow_ne_zero _ (Int.cast_ne_zero.mpr ha)) (by positivity)
  have hh : (a : ℂ) ^ 2 / (q : ℂ) = 4 := by
    apply sub_eq_zero.mp
    apply mul_left_cancel₀ hp
    linear_combination he
  have ha' : a ^ 2 = 4 * (q : ℤ) := by
    exact_mod_cast (div_eq_iff (by positivity : (q : ℂ) ≠ 0)).mp hh
  apply hn
  rw [← Rat.isSquare_natCast_iff]
  refine ⟨(a : ℚ) / 2, ?_⟩
  have he' : (a : ℚ) ^ 2 = 4 * (q : ℚ) := by exact_mod_cast ha'
  linear_combination -he' / 4

/-- For nonsquare field order the quadratic character gives infinitely many distinct
Mellin traces, already on the tower of degrees `2^i`. This rules out any fixed finite
trace set for these twists. -/
theorem quadratic_normLift_injective [DecidableEq K] (hq : q % 4 = 1) (hn : ¬IsSquare q) :
    Function.Injective (fun i : ℕ ↦ normLiftSum hq χ (2 ^ i)) := by
  obtain ⟨τ⟩ := PadicAlgCl.nonempty_ringHom_complex 2
  have hp := isPunctuallyPureOfWeight_legendreSheaf K 2 τ (LegendreIrred.minusOne K)
  rw [Scheme.Hom.residueCard, LegendreIrred.minusOne, degree_parameterPoint, pow_one,
    Nat.card_eq_fintype_card] at hp
  have hr : (fibre K).frobeniusEnd.charpoly.roots.card = 2 := by
    rw [LinearMap.card_roots_charpoly]
    exact finrank_stalk_legendreSheaf K 2 _
  obtain ⟨u, v, he⟩ := Multiset.card_eq_two.mp hr
  let a (x : E) := τ x ^ 2 / (q : ℂ)
  have hu (x : E) (hx : x ∈ (fibre K).frobeniusEnd.charpoly.roots) : ‖a x‖ = 1 := by
    unfold a
    rw [norm_div, norm_pow, hp x (NecklaceTwistedOrigin.eigen hx), ← Real.sqrt_eq_rpow,
      Real.sq_sqrt (by positivity), Complex.norm_natCast, div_self (by positivity)]
  have h (n : ℕ) (hn' : n ≠ 0) : normLiftSum hq χ n = a u ^ n + a v ^ n := by
    have ht : normLift χ n = (quadraticChar (L n)).ringHomComp (Int.castRingHom ℂ) := by
      ext z
      simp only [normLift, MulChar.compLocalHom_apply, MulChar.ringHomComp_apply,
        NecklaceMC.char_norm (Basic.ringChar_ne_two_of_card_mod_four hq)]
    rw [normLiftSum, dite_eq_right hn', ht, fibre_power τ hq hn',
      LinearMap.trace_pow_eq_sum_pow_roots_charpoly, he]
    simp [a, pow_mul, div_pow, add_div]
  let t (i : ℕ) := normLiftSum hq χ (2 ^ i)
  have h₀ : t 0 = mellinSignedSum (L 1) (normLift_card hq one_ne_zero)
      ((quadraticChar (L 1)).ringHomComp (Int.castRingHom ℂ)) := by
    simp only [t, pow_zero, normLiftSum, dite_eq_right one_ne_zero]
    congr 1
    ext z
    simp only [normLift, MulChar.compLocalHom_apply, MulChar.ringHomComp_apply,
      NecklaceMC.char_norm (Basic.ringChar_ne_two_of_card_mod_four hq)]
    rfl
  have hn₀ : t 0 ≠ 0 := by rw [h₀]; exact mellinSignedSum_ne_zero _ _
  have ht : t 0 = a u + a v := by simp only [t, pow_zero, h 1 one_ne_zero, pow_one]
  have hab := pair_product (hu u (by simp [he])) (hu v (by simp [he]))
    (by rw [← ht, h₀]; exact mellinSignedSum_real_of_quad _ _) (by rwa [← ht])
  obtain ⟨R, hR, hmem⟩ := half_integral (normLift_card hq (n := 1) one_ne_zero)
    ((quadraticChar (L 1)).ringHomComp (Int.castRingHom ℂ))
  refine no_cycle R hR t ?_ (by rwa [h₀]) hn₀ ?_
  · intro i
    have hh : a u ^ (2 ^ i : ℕ) * a v ^ (2 ^ i : ℕ) = 1 := by rw [← mul_pow, hab, one_pow]
    unfold t
    rw [h _ (by positivity), h _ (by positivity), pow_succ 2 i, pow_mul, pow_mul]
    linear_combination -2 * hh
  rw [h₀]
  have : Fact (ringChar (L 1) ≠ 2) := ⟨by rw [← Algebra.ringChar_eq K]; exact Fact.out⟩
  exact quadratic_not_endpoint _ (by rw [ext_card one_ne_zero, pow_one]; exact hn)

/-! ## Detecting infinite order without a size threshold -/

private lemma unit_of_recurrence {z : ℂ} (hz : z ≠ 0) {m n : ℕ}
    (hm : m < n) (h : z ^ m = z ^ n) : ‖z‖ = 1 := by
  refine Complex.norm_eq_one_of_pow_eq_one (n := n - m) ?_ (by omega)
  apply mul_left_cancel₀ (pow_ne_zero m hz)
  rw [← pow_add, Nat.add_sub_of_le hm.le, mul_one, h]

private lemma pair_recurrence {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) {m n : ℕ}
    (hm : m < n) (h : a ^ m + b ^ m = a ^ n + b ^ n)
    (h' : (a ^ m) ^ 2 + (b ^ m) ^ 2 = (a ^ n) ^ 2 + (b ^ n) ^ 2) :
    ‖a‖ = 1 ∧ ‖b‖ = 1 := by
  have he : (a ^ m - a ^ n) * (a ^ m - b ^ n) = 0 := by
    linear_combination (a ^ m - b ^ m - a ^ n - b ^ n) * h / 2 + h' / 2
  rcases mul_eq_zero.mp he with he | he
  · have hu := sub_eq_zero.mp he
    rw [hu] at h
    exact ⟨unit_of_recurrence ha hm hu, unit_of_recurrence hb hm (add_left_cancel h)⟩
  have hu := sub_eq_zero.mp he
  rw [hu, add_comm (a ^ n)] at h
  have hv := add_left_cancel h
  have hl := Nat.pow_lt_pow_left hm (by decide : 2 ≠ 0)
  rw [sq, sq] at hl
  refine ⟨unit_of_recurrence ha hl ?_, unit_of_recurrence hb hl ?_⟩
  · rw [pow_mul, pow_mul, hu, ← pow_mul, mul_comm n, pow_mul, hv]
  rw [pow_mul, pow_mul, hv, ← pow_mul, mul_comm n, pow_mul, hu]

/-- At every character with trace different from both endpoints, successive pairs of
dyadic norm lifts are distinct. The compactly supported group has rank two even when
it has a boundary contribution. Repetition would force both normalized roots to have norm one. -/
theorem normLift_dyadic_pairs_injective [DecidableEq K] (hq : q % 4 = 1) (η : MulChar K ℂ)
    (hx : mellinSignedSum K hq η ^ 2 ≠ 4) :
    Function.Injective (fun i : ℕ ↦
      (normLiftSum hq η (2 ^ i), normLiftSum hq η (2 ^ (i + 1)))) := by
  obtain ⟨τ⟩ := PadicAlgCl.nonempty_ringHom_complex 2
  obtain ⟨ξ, rfl, -⟩ := exists_lift_mulChar K τ η
  obtain ⟨u, v, he⟩ := Multiset.card_eq_two.mp ((roots_card _).trans (twist_rank_two ξ))
  let a (x : E) := τ x / (q : ℂ)
  let t (i : ℕ) := normLiftSum hq (ξ.ringHomComp τ) (2 ^ i)
  have hn (x : E) (h : x ∈ (twistH ξ).frobeniusEnd.charpoly.roots) : a x ≠ 0 :=
    div_ne_zero ((map_ne_zero τ).mpr (FrobeniusModule.ne_zero_of_hasEigenvalue
      (NecklaceTwistedOrigin.eigen h))) (by positivity)
  have ht (n : ℕ) : t n = a u ^ (2 ^ n : ℕ) + a v ^ (2 ^ n : ℕ) := by
    have hd : (2 : ℕ) ^ n ≠ 0 := by positivity
    unfold t
    rw [normLiftSum, dite_eq_right hd, twist_over_extension τ hq ξ hd,
      tr, LinearMap.trace_pow_eq_sum_pow_roots_charpoly, he]
    simp [a, div_pow, add_div]
  have h₀ : mellinSignedSum K hq (ξ.ringHomComp τ) = a u + a v := by
    rw [twist_at_one τ hq, tr, LinearMap.trace_pow_eq_sum_pow_roots_charpoly, he]
    simp [a, add_div]
  have h₁ : t 0 = mellinSignedSum K hq (ξ.ringHomComp τ) := by simp [ht, h₀]
  have hne := mellinSignedSum_ne_zero hq (ξ.ringHomComp τ)
  have h (i j : ℕ) (hij : i < j) (h : t i = t j) (h' : t (i + 1) = t (j + 1)) : False := by
    simp only [ht, pow_succ 2 i, pow_succ 2 j, pow_mul] at h h'
    obtain ⟨hu, hv⟩ := pair_recurrence (hn u (by simp [he])) (hn v (by simp [he]))
      (Nat.pow_lt_pow_right (by decide : 1 < 2) hij) h h'
    have hab := pair_product hu hv (by rw [← h₀]; exact mellinSignedSum_real_of_quad _ _)
      (by rwa [← h₀])
    obtain ⟨R, hR, hmem⟩ := half_integral hq (ξ.ringHomComp τ)
    apply hij.ne
    refine no_cycle R hR t ?_ (by rwa [h₁]) (by rwa [h₁]) (by rwa [h₁]) (by rwa [ht, ht])
    intro k
    have hh : a u ^ (2 ^ k : ℕ) * a v ^ (2 ^ k : ℕ) = 1 := by rw [← mul_pow, hab, one_pow]
    rw [ht, ht, pow_succ 2 k, pow_mul, pow_mul]
    linear_combination -2 * hh
  intro i j e
  obtain ⟨e, e'⟩ := Prod.mk.inj e
  exact le_antisymm (le_of_not_gt fun hh ↦ h j i hh e.symm e'.symm)
    (le_of_not_gt fun hh ↦ h i j hh e e')

private lemma infinite_lifts [DecidableEq K] (hq : q % 4 = 1) (η : MulChar K ℂ)
    (hx : mellinSignedSum K hq η ^ 2 ≠ 4) :
    (Set.range (fun i : ℕ ↦ normLiftSum hq η (2 ^ i))).Infinite := by
  intro h
  apply Set.infinite_range_of_injective (normLift_dyadic_pairs_injective hq η hx)
  exact (h.prod h).subset (by rintro _ ⟨i, rfl⟩; exact ⟨⟨i, rfl⟩, ⟨i + 1, rfl⟩⟩)

/-- Fewer than a quarter of the characters have only finitely many traces along
the dyadic tower. This bound holds for each field, including those of square order. -/
theorem card_finite_normLift_lt_quarter (hq : q % 4 = 1) (s : Finset (MulChar K ℂ))
    (hs : ∀ η ∈ s, (Set.range (fun i : ℕ ↦ normLiftSum hq η (2 ^ i))).Finite) :
    4 * s.card < q - 1 := by
  classical
  let _ := Fintype.ofFinite (MulChar K ℂ)
  obtain ⟨τ⟩ := PadicAlgCl.nonempty_ringHom_complex 2
  let f (η : MulChar K ℂ) := (mellinSignedSum K hq η).re ^ 2
  have he (η : MulChar K ℂ) (hη : η ∈ s) : f η = 4 := by
    have h : mellinSignedSum K hq η ^ 2 = 2 ^ 2 := by
      norm_num
      exact of_not_not fun hh ↦ infinite_lifts hq η hh (hs η hη)
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with h | h <;> norm_num [f, h]
  have hl : 4 * (s.card : ℝ) ≤ ∑ η, f η := by
    refine le_trans (le_of_eq ?_) (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ s) (fun _ _ _ ↦ sq_nonneg _))
    rw [Finset.sum_congr rfl he, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hu : average hq (leftU 2) < 0 := by
    have hv := avg_eq τ hq 2 0
    rw [right_zero, mul_one, sumTrace_marginalTerms_two τ hq] at hv
    have hv' : average hq (leftU 2) = -(2 * (q : ℝ) + 3) / (q : ℝ) ^ 2 := by
      exact_mod_cast hv
    rw [hv', neg_div]
    exact neg_neg_of_pos (by positivity)
  have hq' : 1 < (q : ℝ) := by exact_mod_cast Fintype.one_lt_card
  have hb := mul_neg_of_pos_of_neg (sub_pos.mpr hq') hu
  rw [total_test hq (leftU 2)] at hb
  simp only [leftU, (u_values _).2.1, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, mul_one, card_chars] at hb
  have ht : 4 * (s.card : ℝ) < q - 1 := hl.trans_lt (sub_neg.mp hb)
  rw [lt_tsub_iff_right] at ht
  have ht' : 4 * s.card + 1 < q := by exact_mod_cast ht
  omega

/-- In particular one can choose a nontrivial character in every field. -/
theorem exists_infinite_normLift (hq : q % 4 = 1) :
    ∃ η : MulChar K ℂ, η ≠ 1 ∧
      (Set.range (fun i : ℕ ↦ normLiftSum hq η (2 ^ i))).Infinite := by
  classical
  let _ := Fintype.ofFinite (MulChar K ℂ)
  by_contra! h
  have hb := card_finite_normLift_lt_quarter hq (Finset.univ.erase 1) fun η hη ↦
    h η (Finset.mem_erase.mp hη).1
  have hc : Fintype.card (MulChar K ℂ) = q - 1 := by
    rw [← Fintype.card_units, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
    exact MulChar.card_eq_card_units_of_hasEnoughRootsOfUnity K ℂ
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hc] at hb
  have := Fintype.one_lt_card (α := K)
  omega

/-! ## The first even-axis exception -/

private def HasMean (f : ℕ → ℝ) (x : ℝ) : Prop :=
  Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ i ∈ Finset.range N, f i) atTop (𝓝 x)

private lemma HasMean.scale {f : ℕ → ℝ} {x : ℝ} (hf : HasMean f x) (a : ℝ) :
    HasMean (fun i ↦ a * f i) (a * x) := by
  unfold HasMean at *
  simpa only [← Finset.mul_sum, mul_left_comm a] using hf.const_mul a

private lemma HasMean.add {f g : ℕ → ℝ} {x y : ℝ} (hf : HasMean f x) (hg : HasMean g y) :
    HasMean (fun i ↦ f i + g i) (x + y) := by
  unfold HasMean at *
  simpa only [Finset.sum_add_distrib, mul_add] using hf.add hg

private lemma mean_const_real (a : ℝ) : HasMean (fun _ ↦ a) a :=
  (tendsto_const_nhds (x := a) (f := atTop (α := ℕ))).cesaro

private lemma mean_re_pow {z : ℂ} (hz : ‖z‖ = 1) (h : z ≠ 1) :
    HasMean (fun i ↦ (z ^ i).re) 0 := by
  simpa only [HasMean, one_mul, ite_eq_right h] using mean_geometric 1 z hz.le

private lemma peak_mean {z : ℂ} (hz : ‖z‖ = 1) (h₂ : z ^ 2 ≠ 1) (h₃ : z ^ 3 ≠ 1)
    (s : ℝ) (hs : s = 1 ∨ s = -1) :
    HasMean (fun i ↦ (s * (z ^ i).re) ^ 2 * (1 + s * (z ^ i).re)) (1 / 2) := by
  have h := mean_re_pow hz (show z ≠ 1 by rintro rfl; simp at h₂)
  have h' := mean_re_pow (by rw [norm_pow, hz, one_pow]) h₂
  have h'' := mean_re_pow (by rw [norm_pow, hz, one_pow]) h₃
  have ht := ((((mean_const_real 2).add (h.scale (3 * s))).add
    (h'.scale 2)).add (h''.scale s)).scale (1 / 4)
  have he (i : ℕ) : (s * (z ^ i).re) ^ 2 * (1 + s * (z ^ i).re) =
      1 / 4 * (2 + 3 * s * (z ^ i).re + 2 * ((z ^ 2) ^ i).re + s * ((z ^ 3) ^ i).re) := by
    have hm : (z ^ i).re ^ 2 + (z ^ i).im ^ 2 = 1 := by
      rw [sq, sq, ← Complex.normSq_apply, Complex.normSq_eq_norm_sq, norm_pow, hz, one_pow,
        one_pow]
    have ht₀ (n : ℕ) : (z ^ n) ^ i = (z ^ i) ^ n := by rw [← pow_mul, ← pow_mul, mul_comm]
    rw [ht₀ 2, ht₀ 3, pow_succ (z ^ i) 2]
    simp only [sq, Complex.mul_re, Complex.mul_im]
    rcases hs with rfl | rfl
    · linear_combination (1 / 2 + 3 / 4 * (z ^ i).re) * hm
    linear_combination (1 / 2 - 3 / 4 * (z ^ i).re) * hm
  simp_rw [he]
  norm_num at ht ⊢
  exact ht

private lemma peak_bound (x g : ℝ) (hx : -1 ≤ x) (hg : 0 ≤ g) (hu : g ≤ 31 / 10) :
    5 * (g * x) ≤ 3 * g + 31 / 10 * (x ^ 2 * (1 + x)) := by
  have hl : 5 * x - 3 ≤ x ^ 2 * (1 + x) := by
    nlinarith only [mul_nonneg (sq_nonneg (x - 1)) (by linarith : 0 ≤ x + 3)]
  have hp := mul_nonneg (sq_nonneg x) (by linarith : 0 ≤ 1 + x)
  linarith only [mul_le_mul_of_nonneg_left hl hg, mul_le_mul_of_nonneg_right hu hp]

private lemma small_correlation {z : ℂ} (hz : ‖z‖ = 1) (h₂ : z ^ 2 ≠ 1) (h₃ : z ^ 3 ≠ 1)
    (g : ℕ → ℝ) (hg : ∀ᶠ i in atTop, 0 ≤ g i ∧ g i ≤ 31 / 10)
    {a b : ℝ} (hm : HasMean g a) (ha : a ≤ 21 / 20)
    (hb : HasMean (fun i ↦ g i * (z ^ i).re) b) : |b| < 1 := by
  have h (s : ℝ) (hs : s = 1 ∨ s = -1) : s * b < 1 := by
    have hh : 5 * (s * b) ≤ 3 * a + 31 / 10 * (1 / 2) := by
      refine mean_le ((hb.scale s).scale 5)
        ((hm.scale 3).add ((peak_mean hz h₂ h₃ s hs).scale (31 / 10))) ?_
      filter_upwards [hg] with i hi
      have hx : -1 ≤ s * (z ^ i).re := by
        have h : |(z ^ i).re| ≤ 1 :=
          (Complex.abs_re_le_norm _).trans_eq (by rw [norm_pow, hz, one_pow])
        rcases hs with rfl | rfl <;> linarith [abs_le.mp h]
      rw [mul_left_comm s (g i)]
      exact peak_bound _ _ hx hi.1 hi.2
    linarith
  exact abs_lt.mpr ⟨by linarith [h (-1) (.inr rfl)], by linarith [h 1 (.inl rfl)]⟩

private lemma even_axis_mean (hq : q % 4 = 1) (r : ℕ) {z : ℂ} (hz : ‖z‖ = 1) :
    HasMean (fun i ↦ tower hq i (leftU (2 * r)) * ((z⁻¹) ^ i).re)
      (-((marginalSpectrum K ι (2 * r) 0 0) z : ℝ)) := by
  have h := unit_coefficient ι hq (2 * r) 0 hz
  let f (i : ℕ) := -(momentSeq K ι (2 * r) 0 0 i * (z⁻¹) ^ i).re
  have ht : HasMean f (-((marginalSpectrum K ι (2 * r) 0 0) z : ℝ)) := by
    simpa only [HasMean, f, Finset.sum_neg_distrib, mul_neg] using h.neg
  have he : ∀ᶠ i in atTop, f i = tower hq i (leftU (2 * r)) * ((z⁻¹) ^ i).re := by
    filter_upwards [eventually_gt_atTop 0] with i hi
    unfold f
    rw [zero_phase_ext ι hq _ _ hi.ne', right_zero, mul_one,
      Nat.add_zero, pow_mul]
    norm_num [Complex.mul_re]
  have hh := ht.add (show HasMean
    (fun i ↦ tower hq i (leftU (2 * r)) * ((z⁻¹) ^ i).re - f i) 0 from
      (tendsto_const_nhds.congr' (he.mono fun _ h ↦ (sub_eq_zero.mpr h.symm).symm)).cesaro)
  simpa only [add_sub_cancel, add_zero] using hh

private lemma axis_ceiling (k : ℕ) (x : ℝ) (hx : |x| ≤ 2) :
    chebUHalf (2 * (k + 2)) x ≤ 2 + chebUHalf (2 * (k + 1)) x := by
  have h : x ^ 2 ≤ 4 := by nlinarith [abs_le.mp hx]
  change uVal _ x ≤ 2 + uVal _ x
  rw [show 2 * (k + 2) = (k + 1) + (k + 1) + 2 by omega,
    show 2 * (k + 1) = k + k + 2 by omega, u_add, u_add, u_step k]
  linear_combination mul_nonneg (sub_nonneg.mpr h) (sq_nonneg (uVal (k + 1) x)) +
    2 * u_energy k x

private lemma axis_window (hq : q % 4 = 1) (r : ℕ) (hr : 2 ≤ r)
    (ha : ∀ s : ℕ, 2 ≤ s → s < r →
      ∀ z ∈ (marginalSpectrum K ι (2 * s) 0 0).support, ‖z‖ < 1) :
    ∀ᶠ i in atTop, -(21 / 20) ≤ tower hq i (leftU (2 * r)) ∧
      tower hq i (leftU (2 * r)) ≤ 41 / 20 := by
  obtain ⟨k, rfl⟩ : ∃ k, r = k + 2 := ⟨r - 2, by omega⟩
  have hh : ∀ s : ℕ, 2 ≤ s → s ≤ k + 1 →
      ∀ z ∈ (marginalSpectrum K ι (2 * s) 0 0).support, ‖z‖ < 1 :=
    fun s h h' ↦ ha s h (by omega)
  have ht := axis_square ι hq hh leftU (.inl rfl) (k + 1) le_rfl
  have hu := axis_limit ι hq hh leftU (.inl rfl) (k + 1) le_rfl
  rw [ite_eq_right (Nat.succ_ne_zero _)] at hu
  filter_upwards [ht.eventually_le_const (by norm_num : (1 : ℝ) < 21 / 20),
    hu.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 20)] with i ht' hu'
  have hl : 0 ≤ tower hq i (leftU (k + 2) ^ 2) := by
    unfold tower average
    split <;> exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  rw [u_square leftU (.inl rfl), Finset.sum_range_succ, ← u_square leftU (.inl rfl),
    map_add] at hl
  have hb : tower hq i (leftU (2 * (k + 2))) ≤
      tower hq i ((2 : ℝ) • (1 : Test) + leftU (2 * (k + 1))) := by
    unfold tower
    split <;> apply avg_mono <;> intro x y hx _ <;>
      simpa only [Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one, leftU]
        using axis_ceiling k x hx
  rw [map_add, map_smul, tower_one, smul_eq_mul] at hb
  constructor <;> linarith

/-- At the first failing even test only frequencies of order one, two
or three can occur. For `r = 2` there are no prior hypotheses. -/
theorem marginalSpectrum_even_axis_unit_order (hq : q % 4 = 1) (r : ℕ) (hr : 2 ≤ r)
    (ha : ∀ s : ℕ, 2 ≤ s → s < r →
      ∀ z ∈ (marginalSpectrum K ι (2 * s) 0 0).support, ‖z‖ < 1)
    {z : ℂ} (hz : z ∈ (marginalSpectrum K ι (2 * r) 0 0).support) (hu : ‖z‖ = 1) :
    z ^ 2 = 1 ∨ z ^ 3 = 1 := by
  by_contra! h
  let c := marginalSpectrum K ι (2 * r) 0 0
  let f (i : ℕ) := tower hq i (leftU (2 * r))
  have h₁ : HasMean f (-(c 1 : ℝ)) := by
    simpa only [inv_one, one_pow, Complex.one_re, mul_one] using even_axis_mean ι hq r norm_one
  have h₂ : (z⁻¹) ^ 2 ≠ 1 := by simpa only [inv_pow, Ne, inv_eq_one] using h.1
  have h₃ : (z⁻¹) ^ 3 ≠ 1 := by simpa only [inv_pow, Ne, inv_eq_one] using h.2
  have ht : ‖z⁻¹‖ = 1 := by rw [norm_inv, hu, inv_one]
  have hv := mean_re_pow ht (show z⁻¹ ≠ 1 by intro e; simp [e] at h₂)
  obtain ⟨a, b, hb, hw, hm⟩ : ∃ a b : ℝ, |b| = 1 ∧
      (∀ᶠ i in atTop, 0 ≤ a + b * f i ∧ a + b * f i ≤ 31 / 10) ∧
      a + b * (-(c 1 : ℝ)) ≤ 21 / 20 := by
    have hw := axis_window ι hq r hr ha
    by_cases hc : 0 ≤ c 1
    · have hh : (0 : ℝ) ≤ c 1 := by exact_mod_cast hc
      refine ⟨21 / 20, 1, abs_one, ?_, by linarith⟩
      filter_upwards [hw] with i hi
      unfold f
      constructor <;> linarith
    have hh : (c 1 : ℝ) ≤ -1 := by exact_mod_cast (show c 1 ≤ -1 by omega)
    refine ⟨41 / 20, -1, by norm_num, ?_, by linarith⟩
    filter_upwards [hw] with i hi
    unfold f
    constructor <;> linarith
  have he : HasMean (fun i ↦ (a + b * f i) * (z⁻¹ ^ i).re) (b * -(c z : ℝ)) := by
    simpa only [add_mul, mul_assoc, mul_zero, zero_add] using
      (hv.scale a).add ((even_axis_mean ι hq r hu).scale b)
  have hh := small_correlation ht h₂ h₃ _ hw ((mean_const_real a).add (h₁.scale b)) hm he
  rw [abs_mul, hb, one_mul, abs_neg] at hh
  exact hh.not_ge (by exact_mod_cast Int.one_le_abs (Finsupp.mem_support_iff.mp hz))

/-- Unconditional restriction on the fourth moment. Outside the four indicated
roots of unity every root satisfies the square-root bound. -/
theorem marginalSpectrum_fourth_axis_gap (hq : q % 4 = 1) {z : ℂ}
    (hz : z ∈ (S 4 0).support) (h₂ : z ^ 2 ≠ 1) (h₃ : z ^ 3 ≠ 1) :
    Real.sqrt q * ‖z‖ ≤ 1 := by
  refine sqrt_mul_norm_le_one_of_integral_weight Fintype.one_lt_card
    ((marginalSpectrum_support ι hq _ _ _ hz).2.lt_of_ne fun hu ↦ ?_)
    (marginal_integral_weights_unconditional ι _ _ _ hz)
  exact (marginalSpectrum_even_axis_unit_order ι hq 2 le_rfl
    (by intro s hs h; omega) hz hu).elim h₂ h₃

/-- Each even degree requires just four integer coefficient tests once the smaller
even degrees have been treated. -/
theorem marginalSpectrum_even_axis_of_small_orders (hq : q % 4 = 1) (r : ℕ) (hr : 2 ≤ r)
    (ha : ∀ s : ℕ, 2 ≤ s → s ≤ r → ∀ z : ℂ, z ^ 2 = 1 ∨ z ^ 3 = 1 →
      marginalSpectrum K ι (2 * s) 0 0 z = 0) :
    ∀ z ∈ (marginalSpectrum K ι (2 * r) 0 0).support, ‖z‖ < 1 := by
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    intro z hz
    refine (marginalSpectrum_support ι hq _ _ _ hz).2.lt_of_ne fun hu ↦ ?_
    refine Finsupp.mem_support_iff.mp hz (ha r hr le_rfl z
      (marginalSpectrum_even_axis_unit_order ι hq r hr ?_ hz hu))
    exact fun s hs h ↦ ih s h hs (fun t ht ht' ↦ ha t ht (ht'.trans h.le))

/-! ## Two scalar tests in place of the four roots -/

private lemma axis_symm_inv (hq : q % 4 = 1) (r : ℕ) {z : ℂ} (hz : ‖z‖ = 1) :
    marginalSpectrum K ι (2 * r) 0 0 z⁻¹ = marginalSpectrum K ι (2 * r) 0 0 z := by
  have h := even_axis_mean ι hq r hz
  have h' := even_axis_mean ι hq r (z := z⁻¹) (by rw [norm_inv, hz, inv_one])
  simp only [inv_inv] at h'
  simp only [inv_pow, Complex.inv_re, Complex.normSq_eq_norm_sq, norm_pow, hz,
    one_pow, div_one] at h
  have he := tendsto_nhds_unique h' h
  exact_mod_cast neg_injective he

private lemma axis_coeff_bound (hq : q % 4 = 1) (r : ℕ) (hr : 2 ≤ r)
    (ha : ∀ s : ℕ, 2 ≤ s → s < r →
      ∀ z ∈ (marginalSpectrum K ι (2 * s) 0 0).support, ‖z‖ < 1)
    {z : ℂ} (hz : ‖z‖ = 1) (hne : z ≠ 1) :
    let c := marginalSpectrum K ι (2 * r) 0 0
    |c z| ≤ 1 - c 1 := by
  let c := marginalSpectrum K ι (2 * r) 0 0
  let f (i : ℕ) := tower hq i (leftU (2 * r))
  have h₁ : HasMean f (-(c 1 : ℝ)) := by
    simpa only [inv_one, one_pow, Complex.one_re, mul_one] using even_axis_mean ι hq r norm_one
  have hv := mean_re_pow (z := z⁻¹) (by rw [norm_inv, hz, inv_one]) (by simpa)
  have hm := (mean_const_real (21 / 20)).add h₁
  have ht := (hv.scale (21 / 20)).add (even_axis_mean ι hq r hz)
  have h (s : ℤ) (hs : s = 1 ∨ s = -1) : s * c z ≤ 1 - c 1 := by
    have he : -(s : ℝ) * (21 / 20 * 0 + -(c z : ℝ)) ≤ 21 / 20 + -(c 1 : ℝ) := by
      refine mean_le (ht.scale (-(s : ℝ))) hm ?_
      filter_upwards [axis_window ι hq r hr ha] with i hi
      have hp : 0 ≤ 21 / 20 + f i := by unfold f; linarith [hi.1]
      have hu : |((z⁻¹) ^ i).re| ≤ 1 := (Complex.abs_re_le_norm _).trans_eq
        (by rw [norm_pow, norm_inv, hz, inv_one, one_pow])
      change -(s : ℝ) * (21 / 20 * _ + f i * _) ≤ _
      rw [← add_mul]
      rcases hs with rfl | rfl <;> simp only [Int.cast_one, Int.cast_neg] <;>
        nlinarith only [hp, (abs_le.mp hu).1, (abs_le.mp hu).2]
    have hl : ((20 * (s * c z + c 1) : ℤ) : ℝ) ≤ 21 := by push_cast; linarith
    have hb : 20 * (s * c z + c 1) ≤ 21 := by exact_mod_cast hl
    omega
  have h' := h (-1) (.inr rfl)
  rw [neg_one_mul] at h'
  exact abs_le.mpr ⟨neg_le.mp h', by simpa using h 1 (.inl rfl)⟩

/-- The two scalar tests for a single even degree. The sum is the coefficient at
one after extension of degree six. Its definition here uses the base field only. -/
def EvenAxisTest (K : Type) [Field K] [Fintype K] [Fact (ringChar K ≠ 2)]
    (ι : E →+* ℂ) (r : ℕ) : Prop :=
  let c := marginalSpectrum K ι (2 * r) 0 0
  0 ≤ c 1 ∧ (∑ z ∈ c.support with z ^ 6 = 1, c z) = 0

private lemma small_orders_vanish (hq : q % 4 = 1) (r : ℕ) (hr : 2 ≤ r)
    (ha : ∀ s : ℕ, 2 ≤ s → s < r →
      ∀ z ∈ (marginalSpectrum K ι (2 * s) 0 0).support, ‖z‖ < 1)
    (ht : EvenAxisTest K ι r) :
    ∀ z ∈ (marginalSpectrum K ι (2 * r) 0 0).support, ‖z‖ < 1 := by
  classical
  let c := marginalSpectrum K ι (2 * r) 0 0
  obtain ⟨w, hw⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot ℂ 3
  have h₁ := hw.ne_one (by decide)
  have h₂ : w ^ 2 ≠ 1 := hw.pow_ne_one_of_pos_of_lt (by decide) (by decide)
  have hn := hw.norm'_eq_one (by decide)
  have hi : w⁻¹ = w ^ 2 := inv_eq_of_mul_eq_one_right (by rw [← pow_succ', hw.pow_eq_one])
  have hm : w ≠ -1 := fun h ↦ h₂ (by rw [h]; norm_num)
  have hm' : w⁻¹ ≠ -1 := fun h ↦ hm (by rw [← inv_inv w, h]; norm_num)
  have hw' : w ≠ w⁻¹ := fun h ↦ h₂ (by
    rw [sq, ← mul_inv_cancel₀ (norm_pos_iff.mp (by linarith : 0 < ‖w‖)), ← h])
  let t : Finset ℂ := {1, -1, w, w⁻¹}
  have hsub (z : ℂ) (hz : z ∈ c.support) (hu : ‖z‖ = 1) : z ∈ t := by
    simp only [t, Finset.mem_insert, Finset.mem_singleton]
    rcases marginalSpectrum_even_axis_unit_order ι hq r hr ha hz hu with h | h
    · have he := sq_eq_sq_iff_eq_or_eq_neg.mp (h.trans (one_pow 2).symm)
      tauto
    obtain ⟨i, hi', rfl⟩ := hw.eq_pow_of_pow_eq_one h
    interval_cases i <;> simp [hi]
  have h6 (z : ℂ) (hz : z ∈ t) : z ^ 6 = 1 := by
    have h : w ^ 6 = 1 := by rw [show 6 = 3 * 2 by decide, pow_mul, hw.pow_eq_one, one_pow]
    simp only [t, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> norm_num [inv_pow, h]
  have he : ∑ z ∈ t, c z = 0 := by
    rw [← show (∑ z ∈ c.support with z ^ 6 = 1, c z) = 0 from ht.2]
    symm
    apply Finset.sum_subset
    · intro z hz
      obtain ⟨hz, he⟩ := Finset.mem_filter.mp hz
      exact hsub z hz (Complex.norm_eq_one_of_pow_eq_one he (by decide))
    exact fun z hz hh ↦ Finsupp.notMem_support_iff.mp
      (fun h ↦ hh (Finset.mem_filter.mpr ⟨h, h6 z hz⟩))
  have hn' : w⁻¹ ≠ 1 := by simpa
  have ha' : c w⁻¹ = c w := axis_symm_inv ι hq r hn
  rw [show t = {1, -1, w, w⁻¹} from rfl,
    Finset.sum_insert (by norm_num [h₁.symm, hn'.symm]),
    Finset.sum_insert (by simp [hm.symm, hm'.symm]), Finset.sum_insert (by simpa),
    Finset.sum_singleton, ha'] at he
  have hb : |c (-1)| ≤ 1 - c 1 := axis_coeff_bound ι hq r hr ha (by simp) (by norm_num)
  have hc : |c w| ≤ 1 - c 1 := axis_coeff_bound ι hq r hr ha hn h₁
  rw [abs_le] at hb hc
  have h₀ : 0 ≤ c 1 := ht.1
  intro z hz
  refine (marginalSpectrum_support ι hq _ _ _ hz).2.lt_of_ne fun hu ↦ ?_
  have hh := hsub z hz hu
  apply Finsupp.mem_support_iff.mp hz
  change c z = 0
  simp only [t, Finset.mem_insert, Finset.mem_singleton] at hh
  rcases hh with rfl | rfl | rfl | rfl <;> omega

/-- These two tests in each degree are necessary and sufficient on every finite prefix. -/
theorem marginalSpectrum_even_axis_iff (hq : q % 4 = 1) (R : ℕ) :
    (∀ r : ℕ, 2 ≤ r → r ≤ R → ∀ z ∈ (marginalSpectrum K ι (2 * r) 0 0).support, ‖z‖ < 1) ↔
      ∀ r : ℕ, 2 ≤ r → r ≤ R → EvenAxisTest K ι r := by
  constructor
  · intro h r hr hr'
    refine ⟨le_of_eq (Finsupp.notMem_support_iff.mp (fun hz ↦
      (h r hr hr' 1 hz).ne norm_one)).symm, Finset.sum_eq_zero fun z hz ↦ ?_⟩
    obtain ⟨hz, he⟩ := Finset.mem_filter.mp hz
    exact ((h r hr hr' z hz).ne (Complex.norm_eq_one_of_pow_eq_one he (by decide))).elim
  intro h r
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    intro hr hr'
    exact small_orders_vanish ι hq r hr (fun s hs hsr ↦ ih s hsr hs (hsr.le.trans hr'))
      (h r hr hr')

/-! ## Extension of the base field -/

omit [Fact (ringChar K ≠ 2)] in
private lemma tower_base_change (hq : q % 4 = 1) {F : Type} [Field F] [Fintype F]
    (hf : Fintype.card F % 4 = 1) {d : ℕ} (hd : d ≠ 0) (he : Fintype.card F = q ^ d)
    {i : ℕ} (hi : i ≠ 0) (f : Test) : tower hf i f = tower hq (d * i) f := by
  have hdi := mul_ne_zero hd hi
  rw [tower, tower, dite_eq_right hi, dite_eq_right hdi]
  exact average_transfer _ _ (by rw [ext_card hi, ext_card hdi, he, pow_mul]) _

/-- In even total degree at phase zero, extension of degree `d` raises roots to
the power `d` and adds signed multiplicities in each fibre. -/
theorem marginalSpectrum_even_base_change (hq : q % 4 = 1)
    {F : Type} [Field F] [Fintype F] [Fact (ringChar F ≠ 2)]
    (hf : Fintype.card F % 4 = 1) (τ : E →+* ℂ) {d : ℕ} (hd : d ≠ 0)
    (he : Fintype.card F = q ^ d) (m n : ℕ) (hm : Even (m + n)) :
    marginalSpectrum F τ m n 0 = (S m n).mapDomain (fun z ↦ z ^ d) := by
  ext z
  have heval (i : ℕ) :
      powerEval i ((S m n).mapDomain (fun w ↦ w ^ d)) = powerEval (d * i) (S m n) := by
    change ((S m n).mapDomain (fun w ↦ w ^ d)).sum (fun w a ↦ (a : ℂ) * w ^ i) =
      (S m n).sum (fun w a ↦ (a : ℂ) * w ^ (d * i))
    rw [Finsupp.sum_mapDomain_index (by simp) (by simp [add_mul])]
    simp only [pow_mul]
  by_cases hz : z = 0
  · subst z
    have hc : marginalSpectrum F τ m n 0 0 = 0 :=
      (exists_marginalSpectrum τ (K := F) m n 0).choose_spec.1
    rw [hc, Finsupp.mapDomain_apply, Finsupp.sum]
    symm
    refine Finset.sum_eq_zero fun w hw ↦ ?_
    exact Finsupp.single_eq_of_ne (pow_ne_zero d (marginalSpectrum_support ι hq _ _ _ hw).1).symm
  refine equal_of_powers _ _ (fun i hi ↦ ?_) hz
  rw [heval]
  have h₁ : powerEval i (marginalSpectrum F τ m n 0) = momentSeq F τ m n 0 i :=
    (marginalSpectrum_powers τ m n 0 i).symm
  have h₂ : powerEval (d * i) (S m n) = momentSeq K ι m n 0 (d * i) :=
    (marginalSpectrum_powers ι m n 0 (d * i)).symm
  rw [h₁, h₂, zero_phase_ext τ hf _ _ hi, zero_phase_ext ι hq _ _ (mul_ne_zero hd hi),
    hm.neg_one_pow, one_pow, one_pow, tower_base_change hq hf hd he hi]

/-- The sixth-root sum in `EvenAxisTest` is one integer on the sextic extension. -/
theorem evenAxisTest_iff_sextic (hq : q % 4 = 1)
    {F : Type} [Field F] [Fintype F] [Fact (ringChar F ≠ 2)]
    (hf : Fintype.card F % 4 = 1) (τ : E →+* ℂ) (he : Fintype.card F = q ^ 6) (r : ℕ) :
    EvenAxisTest K ι r ↔ 0 ≤ marginalSpectrum K ι (2 * r) 0 0 1 ∧
      marginalSpectrum F τ (2 * r) 0 0 1 = 0 := by
  have h := Finsupp.mapDomain_apply_eq_sum (fun w : ℂ ↦ w ^ 6)
    (marginalSpectrum K ι (2 * r) 0 0) (a := 1)
  simp only [one_pow] at h
  rw [EvenAxisTest, marginalSpectrum_even_base_change ι hq hf τ (by decide) he _ _
    (by simp), h]

/-- The cross sign follows from just the two unequal fourth tests over nonsquare fields. -/
theorem marginalSpectrum_cross_sign_of_nonsquare (hq : q % 4 = 1) (hn : ¬IsSquare q)
    (h₄ : ∀ z ∈ (S 4 0).support, ‖z‖ < 1) (h₃ : ∀ z ∈ (S 3 1).support, ‖z‖ < 1) :
    0 ≤ (S 2 2) 1 :=
  le_of_not_gt fun hs ↦ hn (cross_sign_obstruction ι hq h₄ h₃ hs).1

private lemma cross_of_tests (hq : q % 4 = 1) {R : ℕ} (hr : 6 ≤ R)
    (ha : ∀ r : ℕ, 2 ≤ r → r ≤ R →
      ∀ z ∈ (marginalSpectrum K ι (2 * r) 0 0).support, ‖z‖ < 1)
    (hs : IsSquare q → 0 ≤ (S 2 2) 1) :
    ∀ z ∈ (S 2 2).support, ‖z‖ < 1 := by
  refine marginalSpectrum_cross_of_sign ι hq (fun r h h' ↦ ha r h (by omega)) ?_
  by_cases h : IsSquare q
  · exact hs h
  exact marginalSpectrum_cross_sign_of_nonsquare ι hq h (ha 2 le_rfl (by omega))
    (marginalSpectrum_lt_one_of_unequal ι hq ha 3 1 (by decide) hr (by omega))

/-- Exact criterion on one field. Only fields of square order still require a
separate cross sign. All displayed hypotheses on integer coefficients are open. -/
theorem marginalSpectrum_lt_one_iff_axis_tests_and_square_sign (hq : q % 4 = 1) :
    (∀ m n : ℕ, 3 ≤ m + n → ∀ j : ℤ,
      ∀ z ∈ (marginalSpectrum K ι m n j).support, ‖z‖ < 1) ↔
    (∀ r : ℕ, 2 ≤ r → EvenAxisTest K ι r) ∧ (IsSquare q → 0 ≤ (S 2 2) 1) := by
  rw [marginalSpectrum_lt_one_iff_even_and_sign ι hq]
  constructor
  · rintro ⟨ha, hs⟩
    exact ⟨fun r hr ↦ (marginalSpectrum_even_axis_iff ι hq r).mp
      (fun s h _ ↦ ha s h) r hr le_rfl, fun _ ↦ hs⟩
  rintro ⟨ha, hs⟩
  have h (R : ℕ) := (marginalSpectrum_even_axis_iff ι hq R).mpr (fun r hr _ ↦ ha r hr)
  exact ⟨fun r hr ↦ h r r hr le_rfl, le_of_eq (Finsupp.notMem_support_iff.mp
    fun hz ↦ (cross_of_tests ι hq le_rfl (h 6) hs 1 hz).ne norm_one).symm⟩

/-! ## Detecting a first failure by parity -/

private lemma axis_defect (k : ℕ) (x : ℝ) :
    2 + chebUHalf (2 * (k + 1)) x - chebUHalf (2 * (k + 2)) x =
      (4 - x ^ 2) * uVal (k + 1) x ^ 2 := by
  change 2 + uVal _ x - uVal _ x = _
  rw [show 2 * (k + 2) = (k + 1) + (k + 1) + 2 by omega,
    show 2 * (k + 1) = k + k + 2 by omega, u_add, u_add, u_step k]
  linear_combination -2 * u_energy k x

private lemma next_defect (k : ℕ) (x s : ℝ) (hx : |x| ≤ 2) (hs : s = 1 ∨ s = -1) :
    s * (chebUHalf (2 * (k + 3)) x - chebUHalf (2 * (k + 2)) x - chebUHalf 2 x + 1) ≤
      2 * (2 + chebUHalf (2 * (k + 1)) x - chebUHalf (2 * (k + 2)) x) + 1 / 2 := by
  have he : chebUHalf (2 * (k + 3)) x - chebUHalf (2 * (k + 2)) x - chebUHalf 2 x + 1 =
      -(4 - x ^ 2) * uVal (k + 1) x * uVal (k + 3) x := by
    rw [(u_values x).2.1, show k + 3 = k + 1 + 2 by omega, u_step (k + 1)]
    linear_combination -axis_defect (k + 1) x - (4 - x ^ 2) * u_energy (k + 1) x
  rw [he, axis_defect]
  have hh : 0 ≤ 4 - x ^ 2 := by nlinarith [abs_le.mp hx]
  have hb : (4 - x ^ 2) * uVal (k + 3) x ^ 2 ≤ 4 := by
    linear_combination 4 * u_energy (k + 2) x +
      sq_nonneg (2 * uVal (k + 2) x - x * uVal (k + 3) x)
  have h := mul_nonneg hh (sq_nonneg (4 * uVal (k + 1) x + s * uVal (k + 3) x))
  rcases hs with rfl | rfl <;> linear_combination h / 8 + hb / 8

private def signWeight (s : ℤ) (i : ℕ) : ℝ := 1 + s * ((-1 : ℂ) ^ i).re

private lemma signWeight_nonneg {s : ℤ} (hs : s = 1 ∨ s = -1) (i : ℕ) :
    0 ≤ signWeight s i := by
  rcases Nat.even_or_odd i with h | h <;> rcases hs with rfl | rfl <;>
    norm_num [signWeight, h.neg_one_pow]

private lemma signWeight_mean (s : ℤ) : HasMean (signWeight s) 1 := by
  change HasMean (fun i ↦ 1 + s * ((-1 : ℂ) ^ i).re) 1
  simpa only [mul_zero, add_zero] using (mean_const_real 1).add
    ((mean_re_pow (z := -1) (by simp) (by norm_num)).scale s)

private def signedAxis (K : Type) [Field K] [Fintype K] [Fact (ringChar K ≠ 2)]
    (ι : E →+* ℂ) (r : ℕ) (s : ℤ) : ℤ :=
  let c := marginalSpectrum K ι (2 * r) 0 0
  Neg.neg (c 1 + s * c (-1))

private lemma signedAxis_mean (hq : q % 4 = 1) (r : ℕ) (s : ℤ) :
    HasMean (fun i ↦ signWeight s i * tower hq i (leftU (2 * r))) (signedAxis K ι r s) := by
  have h := (even_axis_mean ι hq r norm_one).add
    ((even_axis_mean ι hq r (z := -1) (by simp)).scale s)
  simp only [inv_one, one_pow, Complex.one_re, mul_one, inv_neg] at h
  convert h using 1
  · ext i
    unfold signWeight
    ring
  simp only [signedAxis, Int.cast_neg, Int.cast_add, Int.cast_mul]
  ring

private lemma signedAxis_zero (hq : q % 4 = 1) (r : ℕ) (hr : 2 ≤ r)
    (ha : ∀ t : ℕ, 2 ≤ t → t < r →
      ∀ z ∈ (marginalSpectrum K ι (2 * t) 0 0).support, ‖z‖ < 1)
    (s : ℤ) (hs : s = 1 ∨ s = -1) (h : Even (signedAxis K ι r s))
    (h' : Even (signedAxis K ι (r + 1) s)) : signedAxis K ι r s = 0 := by
  obtain ⟨k, rfl⟩ : ∃ k, r = k + 2 := ⟨r - 2, by omega⟩
  have h₀ (j : ℕ) (hj : 1 ≤ j) (hj' : j < k + 2) :
      HasMean (fun i ↦ signWeight s i * tower hq i (leftU (2 * j))) 0 := by
    have hh (z : ℂ) (hz : ‖z‖ = 1) : marginalSpectrum K ι (2 * j) 0 0 z = 0 := by
      apply Finsupp.notMem_support_iff.mp
      intro hm
      by_cases hj₁ : j = 1
      · subst j
        exact Finsupp.mem_support_iff.mp hm (low_unit ι hq hz).2
      exact (ha j (by omega) hj' z hm).ne hz
    simpa [signedAxis, hh 1 norm_one, hh (-1) (by simp)] using signedAxis_mean ι hq j s
  have hm := signedAxis_mean ι hq (k + 2) s
  have hn := signedAxis_mean ι hq (k + 3) s
  have hw := signWeight_mean s
  have hl := mean_le (hw.scale (-(21 / 20))) hm (by
    filter_upwards [axis_window ι hq _ hr ha] with i hi
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left hi.1 (signWeight_nonneg hs i))
  have hu := mean_le hm (hw.scale (41 / 20)) (by
    filter_upwards [axis_window ι hq _ hr ha] with i hi
    rw [mul_comm (41 / 20 : ℝ)]
    exact mul_le_mul_of_nonneg_left hi.2 (signWeight_nonneg hs i))
  have lo : -1 ≤ signedAxis K ι (k + 2) s := by
    have : (-21 : ℤ) ≤ 20 * signedAxis K ι (k + 2) s := by exact_mod_cast
      (show (-21 : ℝ) ≤ 20 * (signedAxis K ι (k + 2) s : ℝ) by linarith)
    omega
  have up : signedAxis K ι (k + 2) s ≤ 2 := by
    have : 20 * signedAxis K ι (k + 2) s ≤ 41 := by exact_mod_cast
      (show 20 * (signedAxis K ι (k + 2) s : ℝ) ≤ 41 by linarith)
    omega
  obtain ⟨a, ha'⟩ := h
  by_contra hh
  have he : signedAxis K ι (k + 2) s = 2 := by omega
  have hb (b : ℝ) (hb : b = 1 ∨ b = -1) :
      b * ((signedAxis K ι (k + 3) s : ℝ) - 1) ≤ 1 / 2 := by
    have h₁ := h₀ 1 le_rfl (by omega)
    have hp := h₀ (k + 1) (by omega) (by omega)
    have hv := mean_le ((((hn.add (hm.scale (-1))).add (h₁.scale (-1))).add hw).scale b)
      ((((hw.scale 2).add hp).add (hm.scale (-1))).scale 2 |>.add (hw.scale (1 / 2))) (by
        filter_upwards with i
        have hx : tower hq i (b • (leftU (2 * (k + 3)) - leftU (2 * (k + 2)) - leftU 2 + 1)) ≤
            tower hq i ((2 : ℝ) • ((2 : ℝ) • (1 : Test) + leftU (2 * (k + 1)) -
              leftU (2 * (k + 2))) + (1 / 2 : ℝ) • (1 : Test)) := by
          unfold tower
          split <;> apply avg_mono <;> intro x y hx _ <;>
            simpa only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul,
              mul_one, leftU] using next_defect k x b hx hb
        simp only [map_add, map_sub, map_smul, smul_eq_mul, tower_one, mul_one] at hx
        linear_combination mul_le_mul_of_nonneg_left hx (signWeight_nonneg hs i))
    rw [he] at hv
    push_cast at hv
    linarith
  have hn' : 1 ≤ signedAxis K ι (k + 3) s ∧ signedAxis K ι (k + 3) s ≤ 1 := by
    have hp : 1 ≤ 2 * signedAxis K ι (k + 3) s ∧ 2 * signedAxis K ι (k + 3) s ≤ 3 := by
      exact_mod_cast (show 1 ≤ 2 * (signedAxis K ι (k + 3) s : ℝ) ∧
        2 * (signedAxis K ι (k + 3) s : ℝ) ≤ 3 by
          constructor <;> linarith [hb 1 (.inl rfl), hb (-1) (.inr rfl)])
    omega
  obtain ⟨b, hb⟩ := h'
  change signedAxis K ι (k + 3) s = b + b at hb
  omega

/-- The parity of the sum at the two real unit roots. Equivalently this is
the parity of the coefficient at one after quadratic base change. -/
def EvenAxisParity (K : Type) [Field K] [Fintype K] [Fact (ringChar K ≠ 2)]
    (ι : E →+* ℂ) (r : ℕ) : Prop :=
  let c := marginalSpectrum K ι (2 * r) 0 0
  Even (c 1 + c (-1))

private lemma real_roots_zero (hq : q % 4 = 1) (r : ℕ) (hr : 2 ≤ r)
    (ha : ∀ t : ℕ, 2 ≤ t → t < r →
      ∀ z ∈ (marginalSpectrum K ι (2 * t) 0 0).support, ‖z‖ < 1)
    (h : EvenAxisParity K ι r) (h' : EvenAxisParity K ι (r + 1)) :
    let c := marginalSpectrum K ι (2 * r) 0 0
    c 1 = 0 ∧ c (-1) = 0 := by
  have he (j : ℕ) (hj : EvenAxisParity K ι j) (s : ℤ) (hs : s = 1 ∨ s = -1) :
      Even (signedAxis K ι j s) := by
    obtain ⟨a, ha⟩ := hj
    rcases hs with rfl | rfl
    · exact ⟨-a, by simp only [signedAxis, one_mul]; omega⟩
    exact ⟨marginalSpectrum K ι (2 * j) 0 0 (-1) - a,
      by simp only [signedAxis, neg_one_mul]; omega⟩
  have hp := signedAxis_zero ι hq r hr ha 1 (.inl rfl) (he r h 1 (.inl rfl))
    (he _ h' 1 (.inl rfl))
  have hn := signedAxis_zero ι hq r hr ha (-1) (.inr rfl) (he r h (-1) (.inr rfl))
    (he _ h' (-1) (.inr rfl))
  simp only [signedAxis, one_mul, neg_one_mul] at hp hn
  dsimp
  omega

private lemma cube_axis_coefficient (hq : q % 4 = 1) (r : ℕ) {w : ℂ}
    (hw : IsPrimitiveRoot w 3) (s : ℂ) (hs : s = 1 ∨ s = -1) :
    let c := marginalSpectrum K ι (2 * r) 0 0
    (c.mapDomain (fun z ↦ z ^ 3)) s = c s + 2 * c (s * w) := by
  classical
  intro c
  have h₁ := hw.ne_one (by decide)
  have h₂ : w ^ 2 ≠ 1 := hw.pow_ne_one_of_pos_of_lt (by decide) (by decide)
  have hn := hw.norm'_eq_one (by decide)
  have hi : w⁻¹ = w ^ 2 := inv_eq_of_mul_eq_one_right (by rw [← pow_succ', hw.pow_eq_one])
  have hwi : w ≠ w⁻¹ := fun h ↦ h₂ (by
    rw [sq, ← mul_inv_cancel₀ (norm_pos_iff.mp (by linarith : 0 < ‖w‖)), ← h])
  have h₀ : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
  have hs₃ : s ^ 3 = s := by rcases hs with rfl | rfl <;> norm_num
  have hsi : s⁻¹ = s := by rcases hs with rfl | rfl <;> norm_num
  let t : Finset ℂ := {s, s * w, s * w⁻¹}
  have he : (c.mapDomain (fun z ↦ z ^ 3)) s = ∑ z ∈ t, c z := by
    have h := Finsupp.mapDomain_apply_eq_sum (fun z : ℂ ↦ z ^ 3) c (a := s)
    rw [hs₃] at h
    rw [h]
    apply Finset.sum_subset
    · intro z hz
      have hz' : (z / s) ^ 3 = 1 := by
        rw [div_pow, (Finset.mem_filter.mp hz).2, hs₃, div_self h₀]
      obtain ⟨i, hi', he⟩ := hw.eq_pow_of_pow_eq_one hz'
      have hv : z = s * w ^ i := (eq_div_iff h₀).mp he |>.symm.trans (mul_comm _ _)
      rw [hv]
      interval_cases i <;> simp [t, hi]
    intro z hz hh
    have hz' : z ^ 3 = s := by
      simp only [t, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl <;> simp [mul_pow, hs₃, inv_pow, hw.pow_eq_one]
    exact Finsupp.notMem_support_iff.mp fun h ↦ hh (Finset.mem_filter.mpr ⟨h, hz'⟩)
  have h₁' : s ≠ s * w := by simpa [h₀] using h₁
  have h₂' : s ≠ s * w⁻¹ := by simp [h₀, h₁]
  have hh : c (s * w⁻¹) = c (s * w) := by
    have h := axis_symm_inv ι hq r (z := s * w) (by rcases hs with rfl | rfl <;> simp [hn])
    rwa [mul_inv, hsi] at h
  rw [he, show t = {s, s * w, s * w⁻¹} from rfl, Finset.sum_insert (by simp [h₁', h₂']),
    Finset.sum_insert (by simp [hwi, h₀]), Finset.sum_singleton, hh, two_mul]

/-- A failure of strict decay in degree `2 * r` after all lower even degrees forces
an odd sum of the real unit coefficients in this degree or the next even degree. -/
theorem marginalSpectrum_even_axis_of_parity (hq : q % 4 = 1) (r : ℕ) (hr : 2 ≤ r)
    (ha : ∀ t : ℕ, 2 ≤ t → t < r →
      ∀ z ∈ (marginalSpectrum K ι (2 * t) 0 0).support, ‖z‖ < 1)
    (h : EvenAxisParity K ι r) (h' : EvenAxisParity K ι (r + 1)) :
    ∀ z ∈ (marginalSpectrum K ι (2 * r) 0 0).support, ‖z‖ < 1 := by
  obtain ⟨h₁, h₂⟩ := real_roots_zero ι hq r hr ha h h'
  obtain ⟨w, hw⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot ℂ 3
  have hd : (3 : ℕ) ≠ 0 := by decide
  have hf := normLift_card hq hd
  have : Fact (ringChar (L 3) ≠ 2) := ⟨Basic.ringChar_ne_two_of_card_mod_four hf⟩
  have he (j : ℕ) := marginalSpectrum_even_base_change ι hq hf ι hd (ext_card hd)
    (2 * j) 0 (by simp)
  have hp (j : ℕ) (hj : EvenAxisParity K ι j) : EvenAxisParity (L 3) ι j := by
    obtain ⟨a, ha⟩ := hj
    simp only [EvenAxisParity, he, cube_axis_coefficient ι hq j hw 1 (.inl rfl),
      cube_axis_coefficient ι hq j hw (-1) (.inr rfl)]
    exact ⟨a + marginalSpectrum K ι (2 * j) 0 0 (1 * w) +
      marginalSpectrum K ι (2 * j) 0 0 (-1 * w), by omega⟩
  have hax (j : ℕ) (hj : 2 ≤ j) (hj' : j < r) :
      ∀ z ∈ (marginalSpectrum (L 3) ι (2 * j) 0 0).support, ‖z‖ < 1 := by
    rw [he]
    intro z hz
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hz)
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) (ha j hj hj' x hx) hd
  have h₃ := (real_roots_zero ι hf r hr hax (hp r h) (hp _ h')).1
  rw [he, cube_axis_coefficient ι hq r hw 1 (.inl rfl), one_mul, h₁] at h₃
  have hw₀ : marginalSpectrum K ι (2 * r) 0 0 w = 0 := by omega
  intro z hz
  refine (marginalSpectrum_support ι hq _ _ _ hz).2.lt_of_ne fun hu ↦ ?_
  apply Finsupp.mem_support_iff.mp hz
  rcases marginalSpectrum_even_axis_unit_order ι hq r hr ha hz hu with h | h
  · rcases sq_eq_sq_iff_eq_or_eq_neg.mp (h.trans (one_pow 2).symm) with rfl | rfl
    · exact h₁
    exact h₂
  obtain ⟨i, hi, rfl⟩ := hw.eq_pow_of_pow_eq_one h
  have hi' : w⁻¹ = w ^ 2 := inv_eq_of_mul_eq_one_right (by rw [← pow_succ', hw.pow_eq_one])
  interval_cases i
  · rwa [pow_zero]
  · rwa [pow_one]
  rwa [← hi', axis_symm_inv ι hq r (hw.norm'_eq_one (by decide))]

/-- One parity bit per degree suffices. For a finite prefix it is enough to check
through the first even degree beyond the prefix. -/
theorem marginalSpectrum_even_axis_of_parity_through (hq : q % 4 = 1) (R : ℕ)
    (ha : ∀ r : ℕ, 2 ≤ r → r ≤ R + 1 → EvenAxisParity K ι r) :
    ∀ r : ℕ, 2 ≤ r → r ≤ R →
      ∀ z ∈ (marginalSpectrum K ι (2 * r) 0 0).support, ‖z‖ < 1 := by
  intro r
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    intro hr hr'
    exact marginalSpectrum_even_axis_of_parity ι hq r hr (fun t ht h ↦ ih t h ht (by omega))
      (ha r hr (by omega)) (ha _ (by omega) (by omega))

/-- Even-axis decay in all degrees is equivalent to a single parity per degree. -/
theorem marginalSpectrum_even_axis_iff_parity (hq : q % 4 = 1) :
    (∀ r : ℕ, 2 ≤ r → ∀ z ∈ (marginalSpectrum K ι (2 * r) 0 0).support, ‖z‖ < 1) ↔
      ∀ r : ℕ, 2 ≤ r → EvenAxisParity K ι r := by
  constructor
  · intro h r hr
    have he (z : ℂ) (hz : ‖z‖ = 1) : marginalSpectrum K ι (2 * r) 0 0 z = 0 :=
      Finsupp.notMem_support_iff.mp fun hm ↦ (h r hr z hm).ne hz
    simp [EvenAxisParity, he 1 norm_one, he (-1) (by simp)]
  exact fun ha r hr ↦ marginalSpectrum_even_axis_of_parity_through ι hq r
    (fun t ht _ ↦ ha t ht) r hr le_rfl

/-- Necessary and sufficient parity conditions for strict decay in all degrees and phases.
Only the square case needs a separate cross sign. -/
theorem marginalSpectrum_lt_one_iff_parity_and_square_sign (hq : q % 4 = 1) :
    (∀ m n : ℕ, 3 ≤ m + n → ∀ j : ℤ,
      ∀ z ∈ (marginalSpectrum K ι m n j).support, ‖z‖ < 1) ↔
    (∀ r : ℕ, 2 ≤ r → EvenAxisParity K ι r) ∧ (IsSquare q → 0 ≤ (S 2 2) 1) := by
  constructor
  · intro h
    exact ⟨(marginalSpectrum_even_axis_iff_parity ι hq).mp
      ((marginalSpectrum_lt_one_iff_even_and_sign ι hq).mp h).1,
      ((marginalSpectrum_lt_one_iff_axis_tests_and_square_sign ι hq).mp h).2⟩
  rintro ⟨ha, hs⟩
  refine (marginalSpectrum_lt_one_iff_axis_tests_and_square_sign ι hq).mpr ⟨?_, hs⟩
  intro r hr
  exact (marginalSpectrum_even_axis_iff ι hq r).mp
    (marginalSpectrum_even_axis_of_parity_through ι hq r (fun t ht _ ↦ ha t ht)) r hr le_rfl

/-- On a quadratic extension the two real unit coefficients add at one. -/
theorem marginalSpectrum_even_quadratic_one (hq : q % 4 = 1)
    {F : Type} [Field F] [Fintype F] [Fact (ringChar F ≠ 2)]
    (hf : Fintype.card F % 4 = 1) (τ : E →+* ℂ) (he : Fintype.card F = q ^ 2)
    (m n : ℕ) (hm : Even (m + n)) :
    marginalSpectrum F τ m n 0 1 = (S m n) 1 + (S m n) (-1) := by
  classical
  rw [marginalSpectrum_even_base_change ι hq hf τ (by decide) he m n hm]
  have h := Finsupp.mapDomain_apply_eq_sum (fun z : ℂ ↦ z ^ 2) (S m n) (a := 1)
  conv_lhs at h => rw [one_pow]
  rw [h]
  trans ∑ z ∈ ({1, -1} : Finset ℂ), (S m n) z
  swap
  · rw [Finset.sum_insert (by norm_num), Finset.sum_singleton]
  apply Finset.sum_subset
  · intro z hz
    rw [Finset.mem_insert, Finset.mem_singleton]
    exact sq_eq_sq_iff_eq_or_eq_neg.mp (Finset.mem_filter.mp hz).2
  intro z hz hn
  apply Finsupp.notMem_support_iff.mp
  intro h'
  apply hn
  rw [Finset.mem_insert, Finset.mem_singleton] at hz
  exact Finset.mem_filter.mpr ⟨h', sq_eq_sq_iff_eq_or_eq_neg.mpr hz⟩

/-- Given fourth-axis decay, the parity of the two real unit coefficients
of the cross spectrum already gives the required sign. -/
theorem marginalSpectrum_cross_sign_of_parity (hq : q % 4 = 1)
    (h₄ : ∀ z ∈ (S 4 0).support, ‖z‖ < 1)
    (hp : Even ((S 2 2) 1 + (S 2 2) (-1))) : 0 ≤ (S 2 2) 1 := by
  have hz (z : ℂ) (hn : ‖z‖ = 1) : (S 4 0) z = 0 :=
    Finsupp.notMem_support_iff.mp fun h ↦ (h₄ z h).ne hn
  obtain ⟨h₀, h₂⟩ := low_unit ι hq (z := -1) (by simp)
  rw [Finsupp.single_eq_of_ne (by norm_num : (-1 : ℂ) ≠ 1)] at h₀
  have h := diff_dominates ι hq (z := -1) (by simp)
  rw [diff_one ι hq, hz 1 norm_one, abs_le] at h
  simp only [diffSpec, Finsupp.smul_apply, Finsupp.sub_apply, hz (-1) (by simp),
    h₀, h₂, zsmul_eq_mul] at h
  norm_num at h
  obtain ⟨a, ha⟩ := hp
  omega

/-- An exact criterion using only parity. On a nonsquare field the cross condition
drops out. Each parity is the parity at one over the quadratic extension. -/
theorem marginalSpectrum_lt_one_iff_parity (hq : q % 4 = 1) :
    (∀ m n : ℕ, 3 ≤ m + n → ∀ j : ℤ,
      ∀ z ∈ (marginalSpectrum K ι m n j).support, ‖z‖ < 1) ↔
    (∀ r : ℕ, 2 ≤ r → EvenAxisParity K ι r) ∧
      (IsSquare q → Even ((S 2 2) 1 + (S 2 2) (-1))) := by
  constructor
  · intro h
    refine ⟨((marginalSpectrum_lt_one_iff_parity_and_square_sign ι hq).mp h).1, fun _ ↦ ?_⟩
    have he (z : ℂ) (hz : ‖z‖ = 1) : (S 2 2) z = 0 :=
      Finsupp.notMem_support_iff.mp fun hm ↦ (h _ _ (by decide) 0 z hm).ne hz
    simp [he 1 norm_one, he (-1) (by simp)]
  rintro ⟨ha, hp⟩
  refine (marginalSpectrum_lt_one_iff_parity_and_square_sign ι hq).mpr ⟨ha, fun h ↦ ?_⟩
  exact marginalSpectrum_cross_sign_of_parity ι hq
    (marginalSpectrum_even_axis_of_parity_through ι hq 2 (fun t ht _ ↦ ha t ht) 2 le_rfl le_rfl)
    (hp h)

/-! ## Reduction to one field in each characteristic -/

/-- Passing to arbitrary extensions requires no further unit-circle hypotheses.
In particular a nonsquare base only needs the axis tests, even for square extensions. -/
theorem marginalSpectrum_high_of_base_tests (hq : q % 4 = 1)
    (ha : ∀ r : ℕ, 2 ≤ r → EvenAxisParity K ι r)
    (hs : IsSquare q → Even ((S 2 2) 1 + (S 2 2) (-1)))
    {F : Type} [Field F] [Fintype F] [Fact (ringChar F ≠ 2)] (hf : Fintype.card F % 4 = 1)
    (τ : E →+* ℂ) {d : ℕ} (hd : d ≠ 0) (he : Fintype.card F = q ^ d)
    (m n : ℕ) (hm : 3 ≤ m + n) (j : ℤ) :
    ∀ z ∈ (marginalSpectrum F τ m n j).support, ‖z‖ < 1 := by
  have h := (marginalSpectrum_lt_one_iff_parity ι hq).mpr ⟨ha, hs⟩
  have ht (a b : ℕ) (hab : 3 ≤ a + b) (hp : Even (a + b)) :
      ∀ z ∈ (marginalSpectrum F τ a b 0).support, ‖z‖ < 1 := by
    rw [marginalSpectrum_even_base_change ι hq hf τ hd he a b hp]
    intro z hz
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hz)
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) (h a b hab 0 w hw) hd
  refine (marginalSpectrum_lt_one_iff_even_and_sign τ hf).mpr ⟨?_, ?_⟩ m n hm j
  · exact fun r hr ↦ ht _ _ (by omega) (by simp)
  exact le_of_eq (Finsupp.notMem_support_iff.mp fun hz ↦
    (ht 2 2 (by decide) (by decide) 1 hz).ne norm_one).symm

/-- For each odd characteristic it suffices to check one field. When the prime
is one modulo four, no separate cross sign is needed anywhere in that characteristic. -/
theorem marginalSpectrum_high_of_minimal_field_tests (hq : q % 4 = 1)
    {F : Type} [Field F] [Fintype F] [Fact (ringChar F ≠ 2)]
    (hb : Fintype.card F = if ringChar K % 4 = 1 then ringChar K else ringChar K ^ 2)
    (τ : E →+* ℂ) (ha : ∀ r : ℕ, 2 ≤ r → EvenAxisParity F τ r)
    (hs : ringChar K % 4 = 3 →
      Even (marginalSpectrum F τ 2 2 0 1 + marginalSpectrum F τ 2 2 0 (-1)))
    (m n : ℕ) (hm : 3 ≤ m + n) (j : ℤ) :
    ∀ z ∈ (marginalSpectrum K ι m n j).support, ‖z‖ < 1 := by
  obtain ⟨e, hp, he⟩ := FiniteField.card K (ringChar K)
  split_ifs at hb with h
  · have hf : Fintype.card F % 4 = 1 := by rw [hb, h]
    have hn : ¬IsSquare (Fintype.card F) := by rw [hb]; exact hp.prime.not_isSquare
    exact marginalSpectrum_high_of_base_tests τ hf ha (fun h' ↦ (hn h').elim) hq ι
      (Nat.ne_of_gt e.prop) (by rw [hb]; exact he) m n hm j
  have h₃ : ringChar K % 4 = 3 := by
    have hu := hp.odd_of_ne_two (Fact.out : ringChar K ≠ 2)
    rw [Nat.odd_iff] at hu
    omega
  have hf : Fintype.card F % 4 = 1 := by rw [hb, Nat.pow_mod, h₃]
  have hev : (e : ℕ) = 2 * ((e : ℕ) / 2) := by
    by_contra hh
    rw [he, show (e : ℕ) = 2 * ((e : ℕ) / 2) + 1 by omega, odd_pow_mod_four h₃] at hq
    contradiction
  have hd : (e : ℕ) / 2 ≠ 0 := by
    intro h₀
    rw [h₀, mul_zero] at hev
    exact (Nat.ne_of_gt e.prop) hev
  have hc : q = Fintype.card F ^ ((e : ℕ) / 2) := by rw [hb, ← pow_mul, ← hev, ← he]
  exact marginalSpectrum_high_of_base_tests τ hf ha (fun _ ↦ hs h₃) hq ι hd hc m n hm j

/-! ## A common multiplicity estimate for cubic and higher degrees -/

/-- The same signed count after cancellation suffices in every remaining degree.
The cubic axis at phase zero needs no input. The other cubic counts are open. -/
theorem remainingMixedHigh_of_parity_and_signed_counts {C : ℝ} (hq : q % 4 = 1)
    (hC : 0 ≤ C)
    (ha : ∀ m n : ℕ, n ≤ m → 4 ≤ m + n →
      24 * (1 + (3 + C)) * marginalCost m n 0 < Real.sqrt q →
      ∀ r : ℕ, 2 ≤ r → r ≤ max 8 (m + n + 1) + 1 → EvenAxisParity K ι r)
    (hs : IsSquare q → 24 * (1 + (3 + C)) * 12 < Real.sqrt q →
      Even ((S 2 2) 1 + (S 2 2) (-1)))
    (hc : ∀ m n : ℕ, ∀ j : ℤ, n ≤ m → 0 ≤ j → 3 ≤ m + n →
      (4 ≤ m + n ∨ n ≠ 0 ∨ j ≠ 0) →
      24 * (1 + (3 + C)) * marginalCost m n j < Real.sqrt q →
      let c := marginalSpectrum K ι m n j
      2 * (∑ z ∈ c.support with ‖z‖ < 1, max 0 (-(c z : ℝ))) ≤
        (2 + C) * marginalCost m n j * ((m + 1 : ℝ) * (n + 1 : ℝ))) :
    RemainingMixedHigh K ι (3 + C) := by
  rw [show (3 : ℝ) + C = 1 + (2 + C) by ring]
  refine remainingMixedHigh_of_spectralExcess ι ?_
  intro m n j hn hj hd hsize
  rw [show (1 : ℝ) + (2 + C) = 3 + C by ring] at hsize
  by_cases h : 4 ≤ m + n ∨ n ≠ 0 ∨ j ≠ 0
  · have hu : ∀ z ∈ (marginalSpectrum K ι m n j).support, ‖z‖ < 1 := by
      rcases hd.eq_or_lt with hd | hd
      · exact marginalSpectrum_lt_one_of_cubic_unconditional ι hq m n hd.symm j
      have h₀ : 24 * (1 + (3 + C)) * marginalCost m n 0 < Real.sqrt q := by
        refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ (by positivity)) hsize
        norm_num [marginalCost]
      have hl : 12 ≤ marginalCost m n 0 := by
        norm_num [marginalCost]
        have hm : 4 ≤ (m : ℝ) + n := by exact_mod_cast (show 4 ≤ m + n by omega)
        nlinarith [sq_nonneg ((m : ℝ) - n), sq_nonneg ((m : ℝ) + n - 4)]
      have hax := marginalSpectrum_even_axis_of_parity_through ι hq _ (ha m n hn hd h₀)
      have hcross := cross_of_tests ι hq (R := max 8 (m + n + 1)) (by omega) hax
        (fun hs' ↦ marginalSpectrum_cross_sign_of_parity ι hq (hax 2 le_rfl (by omega))
          (hs hs' (lt_of_le_of_lt (mul_le_mul_of_nonneg_left hl (by positivity)) h₀)))
      exact marginalSpectrum_lt_one_of_even_and_cross ι hq hax hcross (by omega)
        m n j (by omega) (by omega)
    rw [excess_eq_interior hu]
    exact (interiorExcess_le_of_integral_weights Fintype.one_lt_card _
      (fun _ hz _ ↦ marginal_integral_weights_unconditional ι m n j hz)).trans
        (hc m n j hn hj hd h hsize)
  push Not at h
  obtain ⟨h, rfl, rfl⟩ := h
  have hm : m = 3 := by omega
  subst m
  refine (spectralExcess_cubic_axis ι hq 3 0 rfl rfl).trans ?_
  norm_num [marginalCost]
  linarith

end Paley.Arithmetic.MellinMultConv
