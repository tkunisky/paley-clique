/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.MellinDegreeFourAndOpen
public import Paley.Arithmetic.MellinAndOpenWordSealing
public import Paley.Arithmetic.MellinHigherDegree
public import Paley.Arithmetic.MellinSealing
public import Paley.Arithmetic.MellinMultConv
public import Paley.Arithmetic.MellinMixedMiddle
public import Paley.Arithmetic.NecklaceKatzSealing
import all Paley.Arithmetic.MellinDegreeFourAndOpen
import all Paley.Arithmetic.MellinAndOpenWordSealing
import all Paley.Arithmetic.MellinHigherDegree
import all Paley.Arithmetic.MellinSealing
import all Paley.Arithmetic.MellinMixedMiddle
import all Paley.Arithmetic.MellinPhaseAndMixed
import all Paley.Arithmetic.MellinMultConv
import all Paley.Arithmetic.MellinModTwoEuler
import all Paley.Arithmetic.MellinRankBound
import all Paley.Arithmetic.LegendreIrreducibility
import all Paley.Arithmetic.NecklaceKatzSealing
import all Paley.Arithmetic.NecklaceTwistedOrigin

/-!
# Norm lifts and the mixed cubic obstruction

Let $x$ be a signed Mellin sum and $P(x) = x(x^2-4)(x^4-3x^2+1)$.
Both signs of the four-point law have first coordinate in the zero set of $P$.
For $3/2 < |x| < 2$, compactifying the twisted Legendre sheaf leaves two unit
roots after normalization. The divisibility of the character sum by two prevents
the roots from having finite order. On every arithmetic progression of norm lifts,
the Cesàro mean of $|P|^2$ is exactly four.

Consequently a nonzero cubic index forces unbounded total squared error on every
progression of extension degrees, even though the average over characters tends
to zero. Odd extension degrees force unequal multiplicities at opposite real roots.
For nonsquare $q$, Galois symmetry then forces a real eigenvalue of nonintegral
weight at or above the middle degree of a raw even convolution of length
$4,6,8,10,12$ or $14$. This is the conclusion of
`raw_nonintegral_of_cubicIndex_ne_zero`. The cubic index itself is unchanged
by extending the field or changing the embedding (`cubicIndex_eq_of_card_pow`).

The unconditional vanishing of the cubic index and the unconditional cubic
open-disk statement remain open here. The criterion requires integral weights
for the indicated roots over a nonsquare base of order $1$ modulo $4$.
It applies to every finite extension of that base.
The bound `rawLoss_le_rank_and_annulus` is unconditional. Uniform bounds on
the counts and the even-axis and sign tests in
`remainingMixedHigh_of_even_and_counts` remain to be proved.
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
attribute [local instance] extensionFintype extensionDecidableEq

/-! ## Divisibility of the Legendre coefficients -/

private lemma even_legendre [DecidableEq K] (hq : q % 4 = 1) {x : K} (h₀ : x ≠ 0)
    (h₁ : x ≠ 1) : (2 : ℤ) ∣ LegendreIrred.cubic x := by
  let f (z : K) := quadraticChar K (z * (z - 1) * (z - x))
  let g (z : K) : ℤ := 1 - (if z = 0 then 1 else 0) -
    (if z = 1 then 1 else 0) - (if z = x then 1 else 0)
  have hd : (2 : ℤ) ∣ ∑ z, (f z - g z) := by
    refine Finset.dvd_sum fun z _ ↦ ?_
    by_cases hz : z = 0
    · simp [hz, f, g, Ne.symm h₀]
    by_cases he : z = 1
    · simp [he, f, g, Ne.symm h₁]
    by_cases hx : z = x
    · simp [hx, f, g, h₀, h₁]
    rcases quadraticChar_dichotomy
      (mul_ne_zero (mul_ne_zero hz (sub_ne_zero.mpr he)) (sub_ne_zero.mpr hx)) with h | h <;>
      unfold f <;> rw [h] <;> norm_num [g, hz, he, hx]
  simp only [Finset.sum_sub_distrib, g, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    Finset.sum_const, Finset.card_univ, nsmul_one] at hd
  change (2 : ℤ) ∣ ∑ z, f z
  omega

private lemma half_integral [DecidableEq K] (hq : q % 4 = 1) (η : MulChar K ℂ) :
    ∃ R : Subring ℂ, (2 : ℂ)⁻¹ ∉ R ∧ mellinSignedSum K hq η / 2 ∈ R := by
  obtain ⟨ι⟩ := PadicAlgCl.nonempty_ringHom_complex 2
  obtain ⟨ξ, hξ, -⟩ := exists_lift_mulChar K ι η
  let s := (Finset.univ.erase (0 : K)).erase 1
  let a : E := ∑ t ∈ s, ξ t * (quadraticChar K (1 - t) : E) * (LegendreIrred.cubic t : E)
  have ha : a / 2 ∈ integers := by
    unfold a
    rw [Finset.sum_div]
    refine Subalgebra.sum_mem _ fun t ht ↦ ?_
    obtain ⟨ht₁, ht⟩ := Finset.mem_erase.mp ht
    have ht₀ := (Finset.mem_erase.mp ht).1
    obtain ⟨d, hd⟩ := even_legendre hq ht₀ ht₁
    rw [hd, Int.cast_mul, Int.cast_ofNat, mul_div_assoc, mul_div_cancel_left₀ _ (by norm_num)]
    exact integers.mul_mem (integers.mul_mem (integralValue ξ (Units.mk0 t ht₀)).property
      (intCast_mem integers _)) (intCast_mem integers _)
  have hm : mellinSignedSum K hq η = ι (a / q) := by
    simp only [← hξ, mellinSignedSum, a, LegendreIrred.cubic, map_inv₀, map_natCast, map_sum,
      Int.cast_sum, map_mul, map_intCast, MulChar.ringHomComp_apply, div_eq_inv_mul]
    rfl
  refine ⟨integers.map ι, ?_, ?_⟩
  · rintro ⟨x, hx, he⟩
    have hh : x = 2⁻¹ := ι.injective (by rw [map_inv₀, map_ofNat]; exact he)
    have h := integer_dvd (c := 1) 1 (by simpa [hh] using hx)
    norm_num at h
  refine ⟨a / 2 * (q : E)⁻¹, integers.mul_mem ha (inverse_card q (by rw [Nat.odd_iff]; omega)), ?_⟩
  rw [hm, map_mul, map_div₀, map_div₀, map_inv₀, map_ofNat]
  ring

/-- No signed Mellin sum can be a root of the polynomial for the two asymmetric
atoms of the cubic law, with either choice of the overall sign. -/
theorem mellinSignedSum_ne_cubicLaw_atom [DecidableEq K] (hq : q % 4 = 1)
    (η : MulChar K ℂ) :
    let x := mellinSignedSum K hq η
    x ^ 4 - 3 * x ^ 2 + 1 ≠ 0 := by
  intro x hx
  obtain ⟨R, hr, h⟩ := half_integral hq η
  change x / 2 ∈ R at h
  have hx' : x ∈ R := by simpa using R.mul_mem h (by norm_num : (2 : ℂ) ∈ R)
  apply hr
  have he : (2 : ℂ)⁻¹ = x / 2 * (3 * x - x ^ 3) := by linear_combination hx / 2
  rw [he]
  exact R.mul_mem h (R.sub_mem (R.mul_mem (by norm_num) hx') (R.pow_mem hx' _))

variable [Fact (ringChar K ≠ 2)] (ι : E →+* ℂ)

/-! ## Compactification of a single twist -/

private abbrev twistH (ξ : MulChar K E) :=
  (mellinLegendreSheaf K 2 ξ).compactlySupportedCohomology 1

private lemma twist_rank_two (ξ : MulChar K E) :
    Module.finrank E (twistH ξ).carrier = 2 := by
  exact finrank_h1_eq_of_eulerChar (b := 3) (r := 2)
    (isLisse_mellinLegendreSheaf K 2 ξ)
    (LegendreIrred.subsingleton_geometricCoinvariants_mellinLegendreSheaf_unconditional K 2 ξ)
    (by decide) (by norm_num; exact eulerChar_mellinLegendreSheaf_two K ξ)

private lemma twist_trace (ξ : MulChar K E) {n : ℕ} (hn : n ≠ 0) :
    LinearMap.trace E _ ((twistH ξ).frobeniusEnd ^ n) =
      ∑ x : (L n)ˣ, ξ (Algebra.norm K x.val) *
        ∑ t : L n, (quadraticChar _ (MellinModTwoEuler.branch x.val t) : E) := by
  have h := altTrace_units K ξ hn
  have := subsingleton_compactlySupportedCohomology_two_of_subsingleton_coinvariants
    (isLisse_mellinLegendreSheaf K 2 ξ)
    (LegendreIrred.subsingleton_geometricCoinvariants_mellinLegendreSheaf_unconditional K 2 ξ)
  rw [altTrace_pos _ hn, LegendreIrred.trace_curve (isLisse_mellinLegendreSheaf K 2 ξ) hn,
    LinearMap.trace_eq_zero_of_subsingleton, zero_sub, neg_inj] at h
  exact h

open NecklaceTwistedOrigin

private lemma split_completion (D : LisseOnDenseOpen K 2)
    (hg : D.sheaf.IsGeometricallyIrreducible) (hw : D.sheaf.IsPunctuallyPureOfWeight ι 0)
    (hc : Subsingleton (D.sheaf.geometricCoinvariants hg.1).carrier) :
    ∃ H B : FrobeniusModule.{1} E, H.IsPureOfWeight ι q 1 ∧ B.HasWeightsAtMost ι q 0 ∧
      ∀ n : ℕ, n ≠ 0 → -(∑ x ∈ Finset.univ.erase (1 : (L n)ˣ), lineTr D n x.val) =
        tr H n + tr B n := by
  obtain ⟨H, hp, ht⟩ := complete_sum hg hw hc
  have hi := weight_infinity hw
  rw [Nat.card_eq_fintype_card] at hi hp
  have hi' : Controlled q ι 0 (tr (atInfinity D)) := ⟨_, hi, fun _ ↦ rfl⟩
  obtain ⟨B, hb, he⟩ := Controlled.add ι (Controlled.add ι
    (controlled_point ι hw 0) (controlled_point ι hw 1)) hi'
  refine ⟨H, B, hp, hb, fun n hn ↦ ?_⟩
  specialize he n
  simp only [map_zero, map_one] at he
  specialize ht n hn
  change (∑ x : L n, lineTr D n x) + tr (atInfinity D) n = -tr H n at ht
  rw [sum_split, ← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : (L n)ˣ)), Units.val_one] at ht
  change lineTr D n 0 + lineTr D n 1 + tr (atInfinity D) n = tr B n at he
  linear_combination -ht + he

private lemma twist_at_one [DecidableEq K] (hq : q % 4 = 1) (ξ : MulChar K E) :
    mellinSignedSum K hq (ξ.ringHomComp ι) = ι (tr (twistH ξ) 1) / q := by
  have := subsingleton_compactlySupportedCohomology_two_of_subsingleton_coinvariants
    (isLisse_mellinLegendreSheaf K 2 ξ)
    (LegendreIrred.subsingleton_geometricCoinvariants_mellinLegendreSheaf_unconditional K 2 ξ)
  rw [mellinSignedSum_eq_sum_mellinLegendreSheaf ξ ι hq _ rfl, sum_puncturedAffineLine_eq,
    LegendreIrred.trace_curve (isLisse_mellinLegendreSheaf K 2 ξ) one_ne_zero,
    LinearMap.trace_eq_zero_of_subsingleton, zero_sub, map_neg, neg_mul_neg, div_eq_inv_mul]

private lemma twist_weight (ξ : MulChar K E) :
    ((mellinLegendreSheaf K 2 ξ).constantTwist (halfTwist K 2 ι)).IsPunctuallyPureOfWeight ι 0 := by
  apply (isPunctuallyPureOfWeight_mellinLegendreSheaf K 2 ξ ι).constantTwist_zero
  rw [map_halfTwist, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), Nat.card_eq_fintype_card, Real.sqrt_eq_rpow]
  rw [neg_div, Real.rpow_neg (by positivity)]

omit [Fintype K] in
private lemma irred_constant_twist [Finite K] {F : WeilSheaf K 2 (legendreBase K)}
    (h : F.IsGeometricallyIrreducible) (b : Eˣ) :
    (F.constantTwist b).IsGeometricallyIrreducible := h

private lemma twist_decomposition (ξ : MulChar K E) :
    ∃ H B : FrobeniusModule.{1} E, H.IsPureOfWeight ι q 1 ∧ B.HasWeightsAtMost ι q 0 ∧
      ∀ n : ℕ, n ≠ 0 → (halfTwist K 2 ι : E) ^ n *
        tr (twistH ξ) n = tr H n + tr B n := by
  classical
  let M := mellinLegendreSheaf K 2 ξ
  let b := halfTwist K 2 ι
  have hF : (M.constantTwist b).IsLisse := isLisse_constantTwist.mpr
    (isLisse_mellinLegendreSheaf K 2 ξ)
  let D := puncturedDatum (punctures K) (M.constantTwist b) hF
  have hg : (M.constantTwist b).IsGeometricallyIrreducible :=
    irred_constant_twist (isGeometricallyIrreducible_mellinLegendreSheaf K ξ
      (LegendreIrred.isGeometricallyIrreducible_legendreSheaf K 2)) b
  have : IrreducibleSpace (legendreBase K ↘ Spec (.of K)).geometricFiber :=
    D.irreducibleSpace_geometricFiber
  have hr : 2 ≤
      Module.finrank E ((M.constantTwist b).stalk (LegendreIrred.minusOne K)).carrier := by
    obtain ⟨e⟩ := M.nonempty_equiv_stalk_constantTwist b (LegendreIrred.minusOne K)
    exact (e.toLinearEquiv.finrank_eq.trans (finrank_stalk_mellinLegendreSheaf K 2 ξ _)).ge
  have hc := subsingleton_geometricCoinvariants_of_geometricallyIrreducible_of_two_le_finrank hg hr
  obtain ⟨H, B, hp, hb, ht⟩ := split_completion ι D hg (twist_weight ι ξ) hc
  refine ⟨H, B, hp, hb, fun n hn ↦ ?_⟩
  rw [← ht n hn, tr, twist_trace ξ hn, ← Finset.add_sum_erase _ _ (Finset.mem_univ 1)]
  simp only [Units.val_one, MellinModTwoEuler.branch, sub_self, zero_mul, quadraticChar_zero,
    Int.cast_zero, Finset.sum_const_zero, mul_zero, zero_add]
  rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  have hx' : x.val ≠ 1 := fun h ↦ (Finset.mem_erase.mp hx).1 (Units.ext h)
  have ha : ∀ s ∈ punctures K, x.val ≠ algebraMap K (L n) s := by
    simp [punctures, hx']
  let e := puncturedAffineLinePointsEquiv K (punctures K) (L n)
  have hd := direct_trace (S := punctures K) hF n (e.symm ⟨x.val, ha⟩)
  unfold e at hd
  rw [Equiv.apply_symm_apply, traceFunction_constantTwist, trace_mellin K ξ hn,
    neg_mul, mul_neg] at hd
  exact neg_eq_iff_eq_neg.mp hd.symm

/-- Pull a multiplicative character up the finite-field tower by the norm. -/
def normLift {K : Type} [Field K] [Finite K] (η : MulChar K ℂ) (n : ℕ) :
    MulChar (galoisExtension K n) ℂ :=
  let f : galoisExtension K n →* K := Algebra.norm K
  letI : IsLocalHom f := ⟨fun _ h ↦ isUnit_iff_ne_zero.mpr
    (Algebra.norm_ne_zero_iff.mp h.ne_zero)⟩
  η.compLocalHom f

private lemma twist_over_extension (hq : q % 4 = 1) (ξ : MulChar K E)
    {n : ℕ} (hn : n ≠ 0) :
    mellinSignedSum (L n) (extension_card hq hn) (normLift (ξ.ringHomComp ι) n) =
      ι (tr (twistH ξ) n) / (q : ℂ) ^ n := by
  have he := extension_card hq hn
  have : Fact (ringChar (L n) ≠ 2) := ⟨Basic.ringChar_ne_two_of_card_mod_four he⟩
  have hm : mellinSignedSum (L n) he (normLift (ξ.ringHomComp ι) n) =
      twistedMellin ι (normLift (ξ.ringHomComp ι) n) :=
    mellinSignedSum_eq_traceFunction ι he _
  rw [hm, ← mellinTransform_legendreKernel,
    mellinTransform, tr, twist_trace ξ hn, map_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [trace_legendreKernel, ext_card hn, Nat.cast_pow, ← mul_div_assoc, map_mul, map_sum]
  simp only [normLift, MulChar.compLocalHom_apply, MulChar.ringHomComp_apply,
    MellinModTwoEuler.branch, map_mul, map_intCast, Int.cast_mul, cubic, eq_intCast,
    Finset.mul_sum]

private lemma normalized_trace (ξ : MulChar K E) (H B : FrobeniusModule.{1} E)
    (ht : ∀ n : ℕ, n ≠ 0 → (halfTwist K 2 ι : E) ^ n *
      tr (twistH ξ) n = tr H n + tr B n) {n : ℕ} (hn : n ≠ 0) :
    ι (tr (twistH ξ) n) / (q : ℂ) ^ n =
      (ι (tr H n) + ι (tr B n)) / (Real.sqrt q : ℂ) ^ n := by
  rw [← map_add, ← ht n hn, map_mul, map_pow, map_halfTwist, inv_pow,
    ← sqrt_sq (K := K), sq, mul_pow, div_mul_eq_div_div, div_eq_inv_mul, mul_div_assoc]

private lemma twist_ranks (ξ : MulChar K E) (H B : FrobeniusModule.{1} E)
    (ht : ∀ n : ℕ, n ≠ 0 → (halfTwist K 2 ι : E) ^ n *
      tr (twistH ξ) n = tr H n + tr B n) :
    Module.finrank E H.carrier + Module.finrank E B.carrier = 2 := by
  let X := (twistH ξ).rescale (halfTwist K 2 ι : E)
  have h (n : ℕ) (hn : n ≠ 0) : tr X n = tr H n + tr B n := by
    rw [tr, show X = (twistH ξ).rescale (halfTwist K 2 ι : E) from rfl,
      FrobeniusModule.trace_frobeniusEnd_rescale_pow _ (Units.ne_zero (halfTwist K 2 ι))]
    exact ht n hn
  have e := congrArg Multiset.card (trace_spectrum h)
  rw [Multiset.card_add, roots_card, roots_card, roots_card] at e
  exact e.symm.trans (twist_rank_two ξ)

private lemma rank_two_of_large [DecidableEq K] (hq : q % 4 = 1) (ξ : MulChar K E)
    (hx : 3 / 2 < ‖mellinSignedSum K hq (ξ.ringHomComp ι)‖) (H B : FrobeniusModule.{1} E)
    (hp : H.IsPureOfWeight ι q 1) (hb : B.HasWeightsAtMost ι q 0)
    (ht : ∀ n : ℕ, n ≠ 0 → (halfTwist K 2 ι : E) ^ n *
      tr (twistH ξ) n = tr H n + tr B n) :
    Module.finrank E H.carrier = 2 ∧ Module.finrank E B.carrier = 0 := by
  have h := twist_ranks ι ξ H B ht
  have ht' := normalized_trace ι ξ H B ht one_ne_zero
  rw [pow_one, pow_one] at ht'
  rw [twist_at_one ι hq, ht', norm_div, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), lt_div_iff₀ (by positivity)] at hx
  have hh := hp.hasWeightsAtMost.norm_map_trace_frobeniusEnd_pow_le 1
  have hl := hb.norm_map_trace_frobeniusEnd_pow_le 1
  rw [← Real.sqrt_eq_rpow, pow_one] at hh
  rw [zero_div, Real.rpow_zero, one_pow, mul_one] at hl
  have ha := hx.trans_le ((norm_add_le _ _).trans (add_le_add hh hl))
  have hq' : 1 < q := Fintype.one_lt_card
  have hs : 2 ≤ Real.sqrt q := (Real.le_sqrt (by norm_num) (by positivity)).mpr
    (by norm_num; exact_mod_cast (show 4 ≤ q by omega))
  by_contra hf
  have he : Module.finrank E H.carrier ≤ 1 := by omega
  have hc : (Module.finrank E H.carrier : ℝ) + Module.finrank E B.carrier = 2 := by
    exact_mod_cast h
  have hd : (Module.finrank E H.carrier : ℝ) ≤ 1 := by exact_mod_cast he
  nlinarith

omit [Fact (ringChar K ≠ 2)] in
/-- The norm-lift tower preserves the cardinality condition. -/
theorem normLift_card (hq : q % 4 = 1) {n : ℕ} (hn : n ≠ 0) :
    Fintype.card (L n) % 4 = 1 := extension_card hq hn

/-- Above $3/2$ the boundary has rank zero. Two unit roots give the Mellin sums of
the character and all its norm lifts, with no error term. -/
theorem mellinSignedSum_unit_pair [DecidableEq K] (hq : q % 4 = 1)
    (η : MulChar K ℂ) (hx : 3 / 2 < ‖mellinSignedSum K hq η‖) :
    ∃ a b : ℂ, ‖a‖ = 1 ∧ ‖b‖ = 1 ∧ mellinSignedSum K hq η = a + b ∧
      ∀ n : ℕ, ∀ hn : n ≠ 0,
        mellinSignedSum (L n) (normLift_card hq hn) (normLift η n) = a ^ n + b ^ n := by
  obtain ⟨ι⟩ := PadicAlgCl.nonempty_ringHom_complex 2
  obtain ⟨ξ, rfl, -⟩ := exists_lift_mulChar K ι η
  obtain ⟨H, B, hp, hb, ht⟩ := twist_decomposition ι ξ
  obtain ⟨hr, hz⟩ := rank_two_of_large ι hq ξ hx H B hp hb ht
  have : Subsingleton B.carrier := Module.finrank_zero_iff.mp hz
  obtain ⟨a, b, he⟩ := Multiset.card_eq_two.mp ((roots_card H).trans hr)
  let u (x : E) := ι x / (Real.sqrt q : ℂ)
  have hu (x : E) (hx : x ∈ H.frobeniusEnd.charpoly.roots) : ‖u x‖ = 1 := by
    unfold u
    rw [norm_div, hp x (NecklaceTwistedOrigin.eigen hx),
      ← Real.sqrt_eq_rpow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
      div_self (by positivity)]
  have h (n : ℕ) (hn : n ≠ 0) :
      ι (tr (twistH ξ) n) / (q : ℂ) ^ n = u a ^ n + u b ^ n := by
    have hb₀ : tr B n = 0 := LinearMap.trace_eq_zero_of_subsingleton _
    rw [normalized_trace ι ξ H B ht hn, hb₀, tr, map_zero, add_zero,
      LinearMap.trace_pow_eq_sum_pow_roots_charpoly, he]
    simp [u, div_pow, add_div]
  refine ⟨u a, u b, hu a (by simp [he]), hu b (by simp [he]), ?_, fun n hn ↦ ?_⟩
  · rw [twist_at_one ι hq]
    simpa only [pow_one] using h 1 one_ne_zero
  rw [twist_over_extension ι hq ξ hn]
  exact h n hn

/-- The monic polynomial vanishing on the union of the two signed marginal laws. -/
def cubicDefect (x : ℂ) : ℂ := x * (x ^ 2 - 4) * (x ^ 4 - 3 * x ^ 2 + 1)

/-- The Mellin sum at a norm lift. We use the rank two at degree zero. -/
def normLiftSum (hq : q % 4 = 1) (η : MulChar K ℂ) (n : ℕ) : ℂ :=
  if hn : n = 0 then 2 else mellinSignedSum (L n) (normLift_card hq hn) (normLift η n)

/-! ## Power traces along norm lifts -/

private lemma no_cycle (R : Subring ℂ) (hr : (2 : ℂ)⁻¹ ∉ R)
    (t : ℕ → ℂ) (ht : ∀ i, t (i + 1) = t i ^ 2 - 2)
    (h₀ : t 0 / 2 ∈ R) (h₁ : t 0 ≠ 0) (h₂ : t 0 ^ 2 ≠ 4) : Function.Injective t := by
  have h (i : ℕ) : t i / 2 ∈ R ∧ t i ≠ 0 ∧ t i ^ 2 ≠ 4 := by
    induction i with
    | zero => exact ⟨h₀, h₁, h₂⟩
    | succ i ih =>
      rw [ht]
      refine ⟨?_, ?_, ?_⟩
      · rw [show (t i ^ 2 - 2) / 2 = 2 * (t i / 2) ^ 2 - 1 by ring]
        exact R.sub_mem (R.mul_mem (by norm_num) (R.pow_mem ih.1 _)) R.one_mem
      · intro he
        apply hr
        rw [show (2 : ℂ)⁻¹ = (t i / 2) ^ 2 by linear_combination -he / 4]
        exact R.pow_mem ih.1 _
      · intro he
        apply mul_ne_zero (pow_ne_zero 2 ih.2.1) (sub_ne_zero.mpr ih.2.2)
        linear_combination he
  have hdiv (i j : ℕ) (hij : i < j) : ∃ c ∈ R, t j ^ 2 - 4 = 2 * c * (t i ^ 2 - 4) := by
    induction j, hij using Nat.le_induction with
    | base =>
      refine ⟨2 * (t i / 2) ^ 2, R.mul_mem (by norm_num) (R.pow_mem (h i).1 _), ?_⟩
      rw [ht]
      ring
    | succ j _ ih =>
      obtain ⟨c, hc, he⟩ := ih
      refine ⟨t j ^ 2 * c, R.mul_mem (R.pow_mem ?_ _) hc, ?_⟩
      · simpa using R.mul_mem (h j).1 (by norm_num : (2 : ℂ) ∈ R)
      rw [ht]
      linear_combination t j ^ 2 * he
  have hne (i j : ℕ) (hij : i < j) : t i ≠ t j := by
    intro he
    obtain ⟨c, hc, hd⟩ := hdiv i j hij
    rw [← he] at hd
    have hv : 2 * c = 1 := mul_right_cancel₀ (sub_ne_zero.mpr (h i).2.2) (by rw [one_mul, ← hd])
    exact hr ((inv_eq_of_mul_eq_one_right hv).symm ▸ hc)
  exact fun i j he ↦ le_antisymm (le_of_not_gt fun h ↦ hne j i h he.symm)
    (le_of_not_gt fun h ↦ hne i j h he)

private lemma pair_product {a b : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (h : starRingEnd ℂ (a + b) = a + b) (hne : a + b ≠ 0) : a * b = 1 := by
  have h₁ : a * starRingEnd ℂ a = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, ha]; norm_num
  have h₂ : b * starRingEnd ℂ b = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hb]; norm_num
  rw [map_add] at h
  apply mul_right_cancel₀ hne
  linear_combination b * h₁ + a * h₂ - a * b * h

/-- Below modulus two a large Mellin sum is the trace of a unit circle element of
infinite order. Its norm lifts are the traces of the corresponding powers. -/
theorem normLiftSum_infinite_order [DecidableEq K] (hq : q % 4 = 1) (η : MulChar K ℂ)
    (hx : 3 / 2 < ‖mellinSignedSum K hq η‖) (hy : ‖mellinSignedSum K hq η‖ < 2) :
    ∃ a b : ℂ, ‖a‖ = 1 ∧ ‖b‖ = 1 ∧ a * b = 1 ∧ ¬IsOfFinOrder a ∧
      ∀ n, normLiftSum hq η n = a ^ n + b ^ n := by
  obtain ⟨a, b, ha, hb, he, ht⟩ := mellinSignedSum_unit_pair hq η hx
  have hn : a + b ≠ 0 := he ▸ norm_pos_iff.mp (by linarith : 0 < ‖mellinSignedSum K hq η‖)
  have hp := pair_product ha hb (by rw [← he]; exact mellinSignedSum_real_of_quad hq η) hn
  refine ⟨a, b, ha, hb, hp, ?_, fun n ↦ ?_⟩
  · let t (i : ℕ) := a ^ (2 ^ i : ℕ) + b ^ (2 ^ i : ℕ)
    have h₀ : t 0 = mellinSignedSum K hq η := by simp [t, he]
    have hd (i : ℕ) : t (i + 1) = t i ^ 2 - 2 := by
      have hh : a ^ (2 ^ i : ℕ) * b ^ (2 ^ i : ℕ) = 1 := by rw [← mul_pow, hp, one_pow]
      simp only [t, pow_succ 2 i, pow_mul]
      linear_combination -2 * hh
    obtain ⟨R, hr, hm⟩ := half_integral hq η
    have h₂ : t 0 ^ 2 ≠ 4 := by
      intro e
      have h := congrArg norm e
      rw [norm_pow, h₀] at h
      norm_num at h
      nlinarith [norm_nonneg (mellinSignedSum K hq η)]
    have hin := no_cycle R hr t hd (by rwa [h₀]) (by rwa [h₀, he]) h₂
    intro hf
    let f (i : ℕ) : Fin (orderOf a) := ⟨2 ^ i % orderOf a, Nat.mod_lt _ hf.orderOf_pos⟩
    apply not_injective_infinite_finite f
    intro i j hij
    have he' : a ^ (2 ^ i : ℕ) = a ^ (2 ^ j : ℕ) :=
      hf.pow_eq_pow_iff_modEq.mpr (congrArg Fin.val hij)
    apply hin
    simp only [t, show b = a⁻¹ from (inv_eq_of_mul_eq_one_right hp).symm, inv_pow, he']
  by_cases hn : n = 0
  · norm_num [normLiftSum, hn]
  rw [normLiftSum, dite_eq_right hn, ht n hn]

private lemma energy_identity {a b : ℂ} (ha : ‖a‖ = 1) (hp : a * b = 1) :
    ‖cubicDefect (a + b)‖ ^ 2 =
      4 + (a ^ 14 + b ^ 14).re + (a ^ 6 + b ^ 6).re -
        2 * ((a ^ 10 + b ^ 10).re + (a ^ 4 + b ^ 4).re) := by
  have he : starRingEnd ℂ a = b := by
    apply mul_left_cancel₀ (norm_pos_iff.mp (by linarith : 0 < ‖a‖))
    rw [hp, Complex.mul_conj, Complex.normSq_eq_norm_sq, ha]
    norm_num
  have hf : starRingEnd ℂ (cubicDefect (a + b)) = cubicDefect (a + b) := by
    have h : starRingEnd ℂ (a + b) = a + b := by
      rw [← he, map_add, RingHomCompTriple.comp_apply, RingHom.id_apply, add_comm]
    obtain ⟨x, hx⟩ := Complex.conj_eq_iff_real.mp h
    rw [hx]
    simp [cubicDefect, map_ofNat]
  have ht : cubicDefect (a + b) ^ 2 =
      4 + (a ^ 14 + b ^ 14) + (a ^ 6 + b ^ 6) -
        2 * ((a ^ 10 + b ^ 10) + (a ^ 4 + b ^ 4)) := by
    have hn := left_ne_zero_of_mul_eq_one hp
    rw [cubicDefect, ← inv_eq_of_mul_eq_one_right hp]
    field_simp
    ring
  have hc := Complex.mul_conj (cubicDefect (a + b))
  rw [hf, ← sq, ht, Complex.normSq_eq_norm_sq] at hc
  simpa [← Complex.ofReal_pow] using congrArg Complex.re hc.symm

private lemma power_mean {a : ℂ} (ha : ‖a‖ = 1) (hf : ¬IsOfFinOrder a)
    (d r k : ℕ) (hd : 0 < d) (hk : 0 < k) :
    Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ i ∈ Finset.range N,
      ((a ^ (d * i + r)) ^ k).re) atTop (𝓝 0) := by
  have h := mean_geometric ((a ^ r) ^ k) (a ^ (d * k)) (by rw [norm_pow, ha, one_pow])
  rw [ite_eq_right (fun e ↦ hf (isOfFinOrder_iff_pow_eq_one.mpr ⟨_, Nat.mul_pos hd hk, e⟩))] at h
  refine h.congr fun N ↦ ?_
  refine congrArg (_ * ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_mul]
  congr 2
  ring

/-- For a twist of modulus strictly between $3/2$ and $2$ the mean squared error
is exactly four on every arithmetic progression of extension degrees. -/
theorem normLift_cubicDefect_energy [DecidableEq K] (hq : q % 4 = 1)
    (η : MulChar K ℂ) (hx : 3 / 2 < ‖mellinSignedSum K hq η‖)
    (hy : ‖mellinSignedSum K hq η‖ < 2) (d r : ℕ) (hd : 0 < d) :
    Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ i ∈ Finset.range N,
      ‖cubicDefect (normLiftSum hq η (d * i + r))‖ ^ 2) atTop (𝓝 4) := by
  obtain ⟨a, b, ha, hb, hp, hf, he⟩ := normLiftSum_infinite_order hq η hx hy
  have hg : ¬IsOfFinOrder b := by
    intro h
    obtain ⟨n, hn, hne⟩ := h.exists_pow_eq_one
    apply hf
    refine isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, ?_⟩
    have hw := congrArg (· ^ n) hp
    rwa [mul_pow, hne, mul_one, one_pow] at hw
  have ht (k : ℕ) (hk : 0 < k) :=
    (power_mean ha hf d r k hd hk).add (power_mean hb hg d r k hd hk)
  have h := ((((tendsto_const_nhds (x := (4 : ℝ)) (f := atTop (α := ℕ))).cesaro.add
    (ht 14 (by decide))).add (ht 6 (by decide))).sub
    (((ht 10 (by decide)).add (ht 4 (by decide))).const_mul 2))
  have hh (n : ℕ) := energy_identity (a := a ^ n) (b := b ^ n) (by simp [ha])
    (by rw [← mul_pow, hp, one_pow])
  simp only [he, hh, Complex.add_re, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum]
  simp only [add_zero, mul_zero, sub_zero] at h
  convert h using 1
  ext N
  ring

omit [Fact (ringChar K ≠ 2)] [Fintype K] in
private lemma normLift_injective [Finite K] (n : ℕ) :
    Function.Injective (fun η : MulChar K ℂ ↦ normLift η n) := by
  intro η ξ h
  ext x
  obtain ⟨y, hy⟩ := FiniteField.norm_surjective K (L n) x
  rw [← hy]
  exact DFunLike.congr_fun h y

/-! ## Growth of the total error over characters -/

/-- Total squared defect over all characters of the field. -/
def cubicDefectEnergy [DecidableEq K] (hq : q % 4 = 1) : ℝ :=
  let _ := Fintype.ofFinite (MulChar K ℂ)
  ∑ η : MulChar K ℂ, ‖cubicDefect (mellinSignedSum K hq η)‖ ^ 2

omit [Fact (ringChar K ≠ 2)] in
private lemma lift_le_energy (hq : q % 4 = 1) (s : Finset (MulChar K ℂ))
    {n : ℕ} (hn : n ≠ 0) :
    ∑ η ∈ s, ‖cubicDefect (normLiftSum hq η n)‖ ^ 2 ≤
      cubicDefectEnergy (normLift_card hq hn) := by
  classical
  let _ := Fintype.ofFinite (MulChar (L n) ℂ)
  unfold cubicDefectEnergy
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ (s.image (fun η ↦ normLift η n))) (fun _ _ _ ↦ sq_nonneg _))
  rw [Finset.sum_image (normLift_injective n).injOn]
  simp only [normLiftSum, dite_eq_right hn, le_refl]

/-- An eventual upper bound on total defect energy also bounds the number of
large characters of the base field away from the endpoint. -/
theorem card_le_cubicDefectEnergy_bound [DecidableEq K] (hq : q % 4 = 1)
    (s : Finset (MulChar K ℂ))
    (hs : ∀ η ∈ s, 3 / 2 < ‖mellinSignedSum K hq η‖ ∧ ‖mellinSignedSum K hq η‖ < 2)
    (m : ℕ) (hm : 0 < m) (C : ℝ) (hC : ∀ᶠ n : ℕ in atTop, ∀ hn : n ≠ 0,
      n ≡ 1 [MOD m] → cubicDefectEnergy (normLift_card hq hn) ≤ C) :
    (s.card : ℝ) * 4 ≤ C := by
  let f (η : MulChar K ℂ) (i : ℕ) := ‖cubicDefect (normLiftSum hq η (m * i + 1))‖ ^ 2
  let g (i : ℕ) := max (∑ η ∈ s, f η i) C
  have ht : Tendsto (fun n ↦ m * n + 1) atTop atTop :=
    tendsto_atTop_mono (f := id) (fun n ↦ (Nat.le_mul_of_pos_left n hm).trans
      (Nat.le_succ _)) tendsto_id
  have hg : Tendsto g atTop (𝓝 C) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [ht.eventually hC] with i hi
    exact (max_eq_right ((lift_le_energy hq s (Nat.succ_ne_zero (m * i))).trans
      (hi (by omega) (by simp [Nat.ModEq, Nat.add_mod])))).symm
  have hlim := tendsto_finsetSum s fun η hη ↦
    normLift_cubicDefect_energy hq η (hs η hη).1 (hs η hη).2 m 1 hm
  rw [Finset.sum_const, nsmul_eq_mul] at hlim
  refine le_of_tendsto_of_tendsto hlim hg.cesaro (Eventually.of_forall fun N ↦ ?_)
  dsimp only
  rw [← Finset.mul_sum, Finset.sum_comm]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ le_max_left _ _) (by positivity)

private def detector : Test := fun x _ ↦ max 0 ((x ^ 2 - 9 / 4) * (4 - x ^ 2))

private lemma detector_pos : 0 < cubicLaw 1 detector := by
  have hr : 1 / 2 < cubicLawRoot ∧ cubicLawRoot < 1 := by
    unfold cubicLawRoot
    constructor <;> nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5), Real.sqrt_nonneg 5]
  have h : 0 < (cubicLawConjugate ^ 2 - 9 / 4) * (4 - cubicLawConjugate ^ 2) := by
    unfold cubicLawConjugate
    exact mul_pos (by nlinarith [root_sq]) (by nlinarith [root_sq])
  unfold cubicLaw detector
  simp only [one_mul]
  exact add_pos_of_nonneg_of_pos
    (by positivity) (div_pos (lt_max_of_lt_right h) (by norm_num))

private lemma detector_limit (hq : q % 4 = 1) (hi : cubicIndex K ι ≠ 0) :
    Tendsto (fun n ↦ phaseTower hq 0 n detector) atTop (𝓝 (cubicLaw 1 detector)) := by
  refine split_sign _ (abs_mixed_tendsto ι hq hi) ?_
  intro l hl s hs hm
  have h := interp_limit ι hq hi hl hs hm 0 detector (by unfold detector; fun_prop)
  rcases hs with rfl | rfl <;> simpa [cubicLaw, detector] using h

omit [Fact (ringChar K ≠ 2)] in
private lemma character_transfer [DecidableEq K] {F : Type} [Field F] [Fintype F]
    [DecidableEq F] (hq : q % 4 = 1) (hf : Fintype.card F % 4 = 1) (e : K ≃+* F) :
    ∃ d : MulChar K ℂ ≃ MulChar F ℂ,
      (∀ η, mellinSignedSum K hq η = mellinSignedSum F hf (d η)) ∧
      ∀ η, d (η * (quadraticChar K).ringHomComp (Int.castRingHom ℂ)) =
        d η * (quadraticChar F).ringHomComp (Int.castRingHom ℂ) := by
  classical
  let d : MulChar K ℂ ≃ MulChar F ℂ :=
    { toFun := fun η ↦ η.compLocalHom e.symm
      invFun := fun η ↦ η.compLocalHom e
      left_inv := by intro η; ext; simp
      right_inv := by intro η; ext; simp }
  have he (x : K) : quadraticChar F (e x) = quadraticChar K x := by
    have h : IsSquare (e x) ↔ IsSquare x :=
      ⟨fun h ↦ by simpa using h.map e.symm, IsSquare.map e⟩
    simp only [quadraticChar_apply, quadraticCharFun, map_eq_zero_iff e e.injective, h]
  refine ⟨d, fun η ↦ ?_, fun η ↦ ?_⟩
  · rw [signed_full hq, signed_full hf, Fintype.card_congr e.toEquiv]
    refine congrArg (_ * ·) (Fintype.sum_equiv e.toEquiv _ _ fun t ↦ ?_)
    refine Fintype.sum_equiv e.toEquiv _ _ fun z ↦ ?_
    change η t * _ = (η.compLocalHom e.symm) (e t) * _
    simp only [MulChar.compLocalHom_apply, RingEquiv.symm_apply_apply, MulChar.ringHomComp_apply,
      RingEquiv.toEquiv_eq_coe, RingEquiv.coe_toEquiv, ← e.map_one, ← map_sub, ← map_mul, he]
  ext x
  have h := he (e.symm x.val)
  rw [RingEquiv.apply_symm_apply] at h
  simp only [d, Equiv.coe_fn_mk, MulChar.compLocalHom_apply, MulChar.mul_apply,
    MulChar.ringHomComp_apply, h]

omit [Fact (ringChar K ≠ 2)] in
private lemma energy_transfer [DecidableEq K] {F : Type} [Field F] [Fintype F]
    [DecidableEq F] (hq : q % 4 = 1) (hf : Fintype.card F % 4 = 1) (e : K ≃+* F) :
    cubicDefectEnergy hq = cubicDefectEnergy hf := by
  classical
  let _ := Fintype.ofFinite (MulChar K ℂ)
  let _ := Fintype.ofFinite (MulChar F ℂ)
  obtain ⟨d, hd, -⟩ := character_transfer hq hf e
  exact Fintype.sum_equiv d _ _ fun η ↦ by rw [hd]

omit [Fact (ringChar K ≠ 2)] in
private lemma average_transfer [DecidableEq K] {F : Type} [Field F] [Fintype F]
    [DecidableEq F] (hq : q % 4 = 1) (hf : Fintype.card F % 4 = 1)
    (hcard : q = Fintype.card F) (f : Test) : average hq f = average hf f := by
  classical
  let _ := Fintype.ofFinite (MulChar K ℂ)
  let _ := Fintype.ofFinite (MulChar F ℂ)
  obtain ⟨d, hd, ht⟩ := character_transfer hq hf (FiniteField.ringEquivOfCardEq hcard)
  simp only [average, LinearMap.coe_mk, AddHom.coe_mk, Fintype.card_congr d]
  refine congrArg (_ * ·) (Fintype.sum_equiv d _ _ fun η ↦ ?_)
  rw [hd, hd, ht]

omit [Fact (ringChar K ≠ 2)] in
private lemma transfer_bound (hq : q % 4 = 1) {C : ℝ} {m r : ℕ}
    (hC : ∀ᶠ n : ℕ in atTop, ∀ hn : n ≠ 0,
      n ≡ r [MOD m] → cubicDefectEnergy (normLift_card hq hn) ≤ C)
    {d : ℕ} (hd : d ≠ 0) (hdr : d ≡ r [MOD m]) :
    ∀ᶠ n : ℕ in atTop, ∀ hn : n ≠ 0, n ≡ 1 [MOD m] →
      cubicDefectEnergy (normLift_card (normLift_card hq hd) hn) ≤ C := by
  have ht : Tendsto (fun n ↦ d * n) atTop atTop :=
    tendsto_atTop_mono (fun n ↦ Nat.le_mul_of_pos_left n (Nat.pos_of_ne_zero hd)) tendsto_id
  filter_upwards [ht.eventually hC] with n hn hn'
  obtain ⟨e, -⟩ := NecklaceSealing.extension_equiv (k := K) hd n hn'
  rw [← energy_transfer (normLift_card hq (mul_ne_zero hd hn')) _ e]
  intro he
  exact hn (mul_ne_zero hd hn') (by simpa only [mul_one] using hdr.mul he)

private lemma detector_bound [DecidableEq K] (hq : q % 4 = 1) {C : ℝ} {m : ℕ} (hm : 0 < m)
    (hC : ∀ᶠ n : ℕ in atTop, ∀ hn : n ≠ 0,
      n ≡ 1 [MOD m] → cubicDefectEnergy (normLift_card hq hn) ≤ C) :
    ((q : ℝ) - 1) * weighted hq 0 detector ≤ C * 16 := by
  classical
  let _ := Fintype.ofFinite (MulChar K ℂ)
  let x (η : MulChar K ℂ) := mellinSignedSum K hq η
  let P (η : MulChar K ℂ) := 3 / 2 < ‖x η‖ ∧ ‖x η‖ < 2
  let s := Finset.univ.filter P
  have hs := card_le_cubicDefectEnergy_bound hq s (fun η h ↦ (Finset.mem_filter.mp h).2) m hm C hC
  have hsc : (s.card : ℝ) ≤ C := by linarith [Nat.cast_nonneg (α := ℝ) s.card]
  have hcard : Fintype.card (MulChar K ℂ) = q - 1 := by
    rw [← Fintype.card_units, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
    exact MulChar.card_eq_card_units_of_hasEnoughRootsOfUnity K ℂ
  have hc : (q : ℝ) - 1 = (Fintype.card (MulChar K ℂ) : ℝ) := by
    rw [hcard, Nat.cast_sub (by exact Fintype.card_pos), Nat.cast_one]
  rw [hc]
  simp only [weighted, LinearMap.coe_mk, AddHom.coe_mk, pow_zero, Complex.one_re, mul_one,
    mul_inv_cancel_left₀ (by positivity : (Fintype.card (MulChar K ℂ) : ℝ) ≠ 0)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hsc (by norm_num : (0 : ℝ) ≤ 16))
  rw [← nsmul_eq_mul, ← Finset.sum_const, show s = _ from rfl, Finset.sum_filter]
  refine Finset.sum_le_sum fun η _ ↦ ?_
  have h : ‖x η‖ = |(x η).re| := by
    have hi : ((x η).re : ℂ) = x η :=
      Complex.conj_eq_iff_re.mp (mellinSignedSum_real_of_quad hq η)
    exact (congrArg norm hi.symm).trans ((Complex.norm_real _).trans (Real.norm_eq_abs _))
  change detector (x η).re _ ≤ if P η then 16 else 0
  rw [detector, ← sq_abs, ← h]
  split_ifs with hp
  · exact max_le (by norm_num) (by nlinarith [sq_nonneg (‖x η‖ ^ 2 - 25 / 8)])
  rw [max_le_iff]
  refine ⟨le_rfl, ?_⟩
  unfold P at hp
  push Not at hp
  by_cases ht : 3 / 2 < ‖x η‖
  · exact mul_nonpos_of_nonneg_of_nonpos (by nlinarith) (by nlinarith [hp ht])
  exact mul_nonpos_of_nonpos_of_nonneg (by nlinarith [norm_nonneg (x η)])
    (by nlinarith [norm_nonneg (x η)])

/-- It suffices to bound the unnormalized squared error along any one arithmetic
progression of extension degrees. The bound may depend on the field and progression. -/
theorem cubicIndex_eq_zero_of_bounded_defect (hq : q % 4 = 1) (m r : ℕ) (hm : 0 < m) (C : ℝ)
    (hC : ∀ᶠ n : ℕ in atTop, ∀ hn : n ≠ 0,
      n ≡ r [MOD m] → cubicDefectEnergy (normLift_card hq hn) ≤ C) :
    cubicIndex K ι = 0 := by
  by_contra hi
  have ht := detector_limit ι hq hi
  have h₀ : 0 < cubicLaw 1 detector / 2 := half_pos detector_pos
  have hp := tendsto_pow_atTop_atTop_of_one_lt
    (show 1 < (q : ℝ) by exact_mod_cast Fintype.one_lt_card)
  have hprog : Tendsto (fun n ↦ m * n + r) atTop atTop :=
    tendsto_atTop_mono (f := id)
      (fun n ↦ (Nat.le_mul_of_pos_left n hm).trans (Nat.le_add_right _ _)) tendsto_id
  obtain ⟨i, hd, h₁, h₂⟩ := (hprog.eventually ((eventually_gt_atTop (0 : ℕ)).and
    ((ht.eventually (lt_mem_nhds (show cubicLaw 1 detector / 2 < cubicLaw 1 detector from
      half_lt_self detector_pos))).and
      (hp.eventually (eventually_gt_atTop (C * 16 / (cubicLaw 1 detector / 2) + 1)))))).exists
  let d := m * i + r
  have hdr : d ≡ r [MOD m] := by simp [d, Nat.ModEq, Nat.add_mod]
  have he := normLift_card hq hd.ne'
  have : Fact (ringChar (L d) ≠ 2) := ⟨Basic.ringChar_ne_two_of_card_mod_four he⟩
  have h := detector_bound he hm (transfer_bound hq hC hd.ne' hdr)
  rw [phaseTower, dite_eq_right hd.ne'] at h₁
  rw [ext_card hd.ne', Nat.cast_pow] at h
  have hn : 0 ≤ (q : ℝ) ^ d - 1 := sub_nonneg.mpr
    (one_le_pow₀ (by exact_mod_cast Fintype.one_lt_card.le))
  have hl := (div_lt_iff₀ h₀).mp (lt_sub_iff_add_lt.mpr h₂)
  exact (not_lt_of_ge h) (hl.trans_le (mul_le_mul_of_nonneg_left h₁.le hn))

/-- A nonzero cubic index forces arbitrarily large total error from the finite law
in every residue class of extension degrees. -/
theorem unbounded_defect_of_cubicIndex_ne_zero (hq : q % 4 = 1) (hi : cubicIndex K ι ≠ 0)
    (m r : ℕ) (hm : 0 < m) (C : ℝ) : ∃ᶠ n : ℕ in atTop, ∃ hn : n ≠ 0,
      n ≡ r [MOD m] ∧ C < cubicDefectEnergy (normLift_card hq hn) := by
  by_contra h
  apply hi (cubicIndex_eq_zero_of_bounded_defect ι hq m r hm C ?_)
  push Not at h
  exact h

/-! ## The leading root of a nonnegative power sum -/

private def powerEval (n : ℕ) : (ℂ →₀ ℤ) →+ ℂ where
  toFun c := c.sum fun z a ↦ (a : ℂ) * z ^ n
  map_zero' := by simp
  map_add' := by
    intro c d
    exact Finsupp.sum_add_index' (by simp) (by simp [add_mul])

private lemma coefficient_mean (c : ℂ →₀ ℤ) {z : ℂ} (hz : 0 < ‖z‖)
    (h : ∀ w ∈ c.support, ‖w‖ ≤ ‖z‖) :
    Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ i ∈ Finset.range N,
      (powerEval i c / z ^ i).re) atTop (𝓝 (c z : ℝ)) := by
  have ht := tendsto_finsetSum c.support fun w hw ↦
    mean_geometric (c w : ℂ) (w / z) (by
      rw [norm_div, div_le_one hz]
      exact h w hw)
  have he : (∑ w ∈ c.support, if w / z = 1 then (c w : ℂ).re else 0) = (c z : ℝ) := by
    simp only [div_eq_one_iff_eq (norm_pos_iff.mp hz)]
    by_cases he : z ∈ c.support
    · simp [he]
    simp [he, Finsupp.notMem_support_iff.mp he]
  rw [he] at ht
  refine ht.congr fun N ↦ ?_
  simp only [powerEval, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Finsupp.sum,
    Finset.sum_div, Complex.re_sum, div_pow, ← mul_div_assoc, ← Finset.mul_sum]
  rw [Finset.sum_comm]

private lemma positive_leading (c : ℂ →₀ ℤ) (f : ℕ → ℝ)
    (hf : ∀ᶠ i in atTop, powerEval i c = (f i : ℂ) ∧ 0 ≤ f i)
    {z : ℂ} (hz : 0 < ‖z‖) (h : ∀ w ∈ c.support, ‖w‖ ≤ ‖z‖) :
    |(c z : ℝ)| ≤ (c (‖z‖ : ℂ) : ℝ) := by
  have hr : ‖(‖z‖ : ℂ)‖ = ‖z‖ := Complex.norm_of_nonneg (norm_nonneg _)
  have ht := coefficient_mean c hz h
  have hs := coefficient_mean c (show 0 < ‖(‖z‖ : ℂ)‖ by rwa [hr]) (by rwa [hr])
  have hle : ∀ᶠ i in atTop,
      |(powerEval i c / z ^ i).re| ≤ (powerEval i c / (‖z‖ : ℂ) ^ i).re := by
    filter_upwards [hf] with i hi
    refine (Complex.abs_re_le_norm _).trans_eq ?_
    rw [hi.1, norm_div, Complex.norm_of_nonneg hi.2, norm_pow, ← Complex.ofReal_pow,
      ← Complex.ofReal_div, Complex.ofReal_re]
  refine abs_le.mpr ⟨neg_le.mp ?_, mean_le ht hs (hle.mono fun _ ht ↦ (abs_le.mp ht).2)⟩
  have ht' : Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ i ∈ Finset.range N,
      -(powerEval i c / z ^ i).re) atTop (𝓝 (-(c z : ℝ))) := by
    simpa only [Finset.sum_neg_distrib, mul_neg] using ht.neg
  exact mean_le ht' hs (hle.mono fun _ ht ↦ (neg_le_abs _).trans ht)

private lemma interior_leading (c : ℂ →₀ ℤ) (f : ℕ → ℝ)
    (hf : ∀ᶠ i in atTop, powerEval i c = (f i : ℂ) ∧ 0 ≤ f i)
    (ht : Tendsto f atTop (𝓝 0)) (Q : ℝ) (hQ : 0 < Q)
    (hbig : ∀ C : ℝ, ∃ᶠ i in atTop, C < Q ^ i * f i) :
    ∃ r : ℝ, 1 / Q < r ∧ r < 1 ∧ 0 < c (r : ℂ) ∧ ∀ w ∈ c.support, ‖w‖ ≤ r := by
  have he : ∃ w ∈ c.support, 1 / Q < ‖w‖ := by
    by_contra! hh
    obtain ⟨i, hi, hi'⟩ := ((hbig (∑ z ∈ c.support, ‖(c z : ℂ)‖)).and_eventually hf).exists
    apply hi.not_ge
    rw [← Complex.norm_of_nonneg hi'.2, ← hi'.1]
    change Q ^ i * ‖∑ z ∈ c.support, (c z : ℂ) * z ^ i‖ ≤ _
    refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun z hz ↦ ?_
    rw [norm_mul, norm_pow, mul_left_comm, ← mul_pow]
    exact mul_le_of_le_one_right (norm_nonneg _)
      (pow_le_one₀ (by positivity) (by rw [mul_comm]; exact (le_div_iff₀ hQ).mp (hh z hz)))
  obtain ⟨w, hw, hw'⟩ := he
  obtain ⟨z, hz, h⟩ := Finset.exists_max_image c.support norm ⟨w, hw⟩
  have hr := hw'.trans_le (h w hw)
  have hp := (by positivity : 0 < 1 / Q).trans hr
  have ha := positive_leading c f hf hp h
  have hb : 0 < (c (‖z‖ : ℂ) : ℝ) :=
    (abs_pos.mpr (by exact_mod_cast Finsupp.mem_support_iff.mp hz)).trans_le ha
  refine ⟨‖z‖, hr, ?_, by exact_mod_cast hb, h⟩
  by_contra! hl
  have hv : Tendsto (fun i ↦ (powerEval i c / (‖z‖ : ℂ) ^ i).re) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ ht
    filter_upwards [hf] with i hi
    rw [Real.norm_eq_abs]
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [hi.1, norm_div, Complex.norm_of_nonneg hi.2, norm_pow,
      Complex.norm_of_nonneg (norm_nonneg _)]
    exact div_le_self hi.2 (one_le_pow₀ hl)
  have hm := coefficient_mean c (z := (‖z‖ : ℂ)) (by simpa using hp) (by simpa using h)
  exact hb.ne' (tendsto_nhds_unique hm hv.cesaro)

/-! ## Expansion in even Chebyshev moments -/

private def defectTest : Test := fun x _ ↦ (x * (x ^ 2 - 4) * (x ^ 4 - 3 * x ^ 2 + 1)) ^ 2

private lemma defect_expansion :
    defectTest = (4 : ℝ) • leftU 0 + (2 : ℝ) • leftU 2 - (3 : ℝ) • leftU 4 + leftU 6 +
      (2 : ℝ) • leftU 8 - (2 : ℝ) • leftU 10 - leftU 12 + leftU 14 := by
  have h (k : ℕ) (x : ℝ) :
      uVal (k + 4) x = (x ^ 2 - 2) * uVal (k + 2) x - uVal k x := by
    linear_combination u_step (k + 2) x + x * u_step (k + 1) x + u_step k x
  ext x y
  change _ = 4 * uVal 0 x + 2 * uVal 2 x - 3 * uVal 4 x + uVal 6 x +
    2 * uVal 8 x - 2 * uVal 10 x - uVal 12 x + uVal 14 x
  rw [h 10, h 8, h 6, h 4, h 2, h 0, u_step 0]
  norm_num [uVal, defectTest]
  ring

private lemma defect_vanishes (s : ℝ) (hs : s = 1 ∨ s = -1) : cubicLaw s defectTest = 0 := by
  have hr : cubicLawRoot ^ 4 - 3 * cubicLawRoot ^ 2 + 1 = 0 := by
    linear_combination (cubicLawRoot ^ 2 - cubicLawRoot - 1) * root_sq
  have hc : cubicLawConjugate ^ 4 - 3 * cubicLawConjugate ^ 2 + 1 = 0 := by
    unfold cubicLawConjugate
    linear_combination (cubicLawRoot ^ 2 + 3 * cubicLawRoot + 1) * root_sq
  rcases hs with rfl | rfl <;> norm_num [cubicLaw, defectTest, hr, hc]

private lemma defect_limit (hq : q % 4 = 1) (hi : cubicIndex K ι ≠ 0) :
    Tendsto (fun n ↦ tower hq n defectTest) atTop (𝓝 0) := by
  refine split_sign _ (abs_mixed_tendsto ι hq hi) ?_
  intro l hl s hs hm
  have h := interp_limit ι hq hi hl hs hm 0 defectTest (by unfold defectTest; fun_prop)
  rw [ite_eq_left rfl, defect_vanishes s hs] at h
  refine h.congr fun n ↦ ?_
  simp [phaseTower, tower, average, weighted]

omit [Fact (ringChar K ≠ 2)] in
private lemma defect_average [DecidableEq K] (hq : q % 4 = 1) :
    cubicDefectEnergy hq = ((q : ℝ) - 1) * average hq defectTest := by
  classical
  let _ := Fintype.ofFinite (MulChar K ℂ)
  have hc : (q : ℝ) - 1 = (Fintype.card (MulChar K ℂ) : ℝ) := by
    have h : Fintype.card (MulChar K ℂ) = q - 1 := by
      rw [← Fintype.card_units, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
      exact MulChar.card_eq_card_units_of_hasEnoughRootsOfUnity K ℂ
    rw [h, Nat.cast_sub Fintype.card_pos, Nat.cast_one]
  rw [hc]
  simp only [average, LinearMap.coe_mk, AddHom.coe_mk, cubicDefectEnergy,
    mul_inv_cancel_left₀ (by positivity : (Fintype.card (MulChar K ℂ) : ℝ) ≠ 0)]
  refine Finset.sum_congr rfl fun η _ ↦ ?_
  obtain ⟨x, hx⟩ := Complex.conj_eq_iff_real.mp (mellinSignedSum_real_of_quad hq η)
  rw [hx, Complex.ofReal_re]
  have he : cubicDefect (x : ℂ) = ((x * (x ^ 2 - 4) * (x ^ 4 - 3 * x ^ 2 + 1) : ℝ) : ℂ) :=
    by simp [cubicDefect]
  rw [he, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rfl

local notation "S" m:max => marginalSpectrum K ι m 0 0

/-- Signed spectrum for the average of the squared defect after combining equal roots.
The sign compensates for the sign convention of the even marginal spectra. -/
def cubicDefectSpectrum (K : Type) [Field K] [Fintype K] [Fact (ringChar K ≠ 2)]
    (ι : E →+* ℂ) : ℂ →₀ ℤ := by
  let A (m : ℕ) := marginalSpectrum K ι m 0 0
  exact -((4 : ℤ) • A 0 + (2 : ℤ) • A 2 - (3 : ℤ) • A 4 + A 6 + (2 : ℤ) • A 8 -
    (2 : ℤ) • A 10 - A 12 + A 14)

private lemma axis_powers (hq : q % 4 = 1) {i : ℕ} (hi : i ≠ 0) (m : ℕ) (hm : Even m) :
    powerEval i (S m) = -(tower hq i (leftU m) : ℂ) := by
  change (S m).sum (fun z a ↦ (a : ℂ) * z ^ i) = _
  rw [Finsupp.sum, ← marginalSpectrum_powers]
  change momentSeq K ι m 0 0 i = _
  rw [zero_phase_ext ι hq m 0 hi, Nat.add_zero, hm.neg_one_pow, one_pow, right_zero,
    mul_one, neg_one_mul]

private lemma defect_powers (hq : q % 4 = 1) {i : ℕ} (hi : i ≠ 0) :
    powerEval i (cubicDefectSpectrum K ι) = (tower hq i defectTest : ℂ) := by
  have h := axis_powers ι hq hi
  simp only [cubicDefectSpectrum, map_neg, map_add, map_sub, map_zsmul,
    h 0 (by decide), h 2 (by decide), h 4 (by decide), h 6 (by decide), h 8 (by decide),
    h 10 (by decide), h 12 (by decide), h 14 (by decide), defect_expansion,
    map_smul, smul_eq_mul, zsmul_eq_mul]
  push_cast
  ring

/-- If the cubic survives then the largest modulus in the combined even-axis
spectrum is attained at a positive real root strictly between $1/q$ and $1$.
The signed multiplicity there is positive. -/
theorem positive_root_of_cubicIndex_ne_zero (hq : q % 4 = 1) (hi : cubicIndex K ι ≠ 0) :
    ∃ r : ℝ, 1 / (q : ℝ) < r ∧ r < 1 ∧ 0 < cubicDefectSpectrum K ι r ∧
      ∀ w ∈ (cubicDefectSpectrum K ι).support, ‖w‖ ≤ r := by
  have hp (i : ℕ) : 0 ≤ tower hq i defectTest := by
    simp only [tower, average]
    split <;> exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  refine interior_leading _ _ ?_ (defect_limit ι hq hi) q (by positivity) ?_
  · filter_upwards [eventually_gt_atTop 0] with i hi
    exact ⟨defect_powers ι hq hi.ne', hp i⟩
  intro C
  refine (unbounded_defect_of_cubicIndex_ne_zero ι hq hi 1 0 one_pos C).mono ?_
  rintro i ⟨hi, -, hc⟩
  rw [defect_average, ext_card hi, Nat.cast_pow] at hc
  rw [tower, dite_eq_right hi]
  refine hc.trans_le (mul_le_mul_of_nonneg_right (sub_le_self _ zero_le_one) ?_)
  simpa only [tower, dite_eq_right hi] using hp i

/-- A sign test on the interior positive real axis suffices to remove all cubic
unit roots, including the phases with nonzero Jacobi exponent. -/
theorem marginalSpectrum_lt_one_of_cubicDefect_sign (hq : q % 4 = 1)
    (h : ∀ r : ℝ, 1 / (q : ℝ) < r → r < 1 → cubicDefectSpectrum K ι r ≤ 0)
    (m n : ℕ) (hd : m + n = 3) (j : ℤ) :
    ∀ z ∈ (marginalSpectrum K ι m n j).support, ‖z‖ < 1 := by
  refine marginalSpectrum_lt_one_of_cubic ι hq ?_ m n hd j
  by_contra hi
  obtain ⟨r, hr, hr', hp, -⟩ := positive_root_of_cubicIndex_ne_zero ι hq hi
  exact hp.not_ge (h r hr hr')

private lemma reflected_powers (c : ℂ →₀ ℤ) (i : ℕ) :
    powerEval i (c - c.mapDomain Neg.neg) =
      (1 - (-1 : ℂ) ^ i) * powerEval i c := by
  rw [map_sub, sub_mul, one_mul]
  congr 1
  change (c.mapDomain Neg.neg).sum (fun z a ↦ (a : ℂ) * z ^ i) =
    _ * c.sum (fun z a ↦ (a : ℂ) * z ^ i)
  rw [Finsupp.sum_mapDomain_index (by simp) (by simp [add_mul]), Finsupp.sum, Finsupp.sum,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun z _ ↦ by rw [neg_pow, mul_left_comm]

/-- Restricting the error to odd extension degrees forces a strict imbalance
between two opposite real roots. -/
theorem asymmetric_root_of_cubicIndex_ne_zero (hq : q % 4 = 1) (hi : cubicIndex K ι ≠ 0) :
    ∃ r : ℝ, 1 / (q : ℝ) < r ∧ r < 1 ∧
      cubicDefectSpectrum K ι (-(r : ℂ)) < cubicDefectSpectrum K ι r := by
  let c := cubicDefectSpectrum K ι
  let f (i : ℕ) := (1 - (-1 : ℝ) ^ i) * tower hq i defectTest
  have hp (i : ℕ) : 0 ≤ tower hq i defectTest := by
    simp only [tower, average]
    split <;> exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have he (i : ℕ) : 0 ≤ 1 - (-1 : ℝ) ^ i ∧ 1 - (-1 : ℝ) ^ i ≤ 2 := by
    rcases Nat.even_or_odd i with h | h
    · norm_num [h.neg_one_pow]
    norm_num [h.neg_one_pow]
  have hf : ∀ᶠ i in atTop, powerEval i (c - c.mapDomain Neg.neg) = (f i : ℂ) ∧ 0 ≤ f i := by
    filter_upwards [eventually_gt_atTop 0] with i h
    refine ⟨?_, mul_nonneg (he i).1 (hp i)⟩
    rw [reflected_powers, show c = _ from rfl, defect_powers ι hq h.ne']
    simp [f]
  have ht : Tendsto f atTop (𝓝 0) := by
    have h := (defect_limit ι hq hi).const_mul 2
    rw [mul_zero] at h
    exact squeeze_zero (fun i ↦ mul_nonneg (he i).1 (hp i))
      (fun i ↦ mul_le_mul_of_nonneg_right (he i).2 (hp i)) h
  have hh (C : ℝ) : ∃ᶠ i in atTop, C < (q : ℝ) ^ i * f i := by
    refine (unbounded_defect_of_cubicIndex_ne_zero ι hq hi 2 1 (by decide) C).mono ?_
    rintro i ⟨hn, hm, hc⟩
    have ho : Odd i := Nat.odd_iff.mpr hm
    rw [defect_average, ext_card hn, Nat.cast_pow, ← show tower hq i defectTest =
      average (normLift_card hq hn) defectTest by rw [tower, dite_eq_right hn]] at hc
    rw [show f i = (1 - -1) * tower hq i defectTest by simp only [f, ho.neg_one_pow]]
    exact hc.trans_le (by nlinarith [hp i, mul_nonneg (pow_nonneg
      (Nat.cast_nonneg (α := ℝ) q) i) (hp i)])
  obtain ⟨r, hr, hr', h, -⟩ := interior_leading _ _ hf ht q (by positivity) hh
  refine ⟨r, hr, hr', ?_⟩
  have hm := Finsupp.mapDomain_apply_of_injective (neg_injective (G := ℂ)) c (-(r : ℂ))
  rw [neg_neg] at hm
  rw [Finsupp.sub_apply, hm] at h
  exact sub_pos.mp h

/-! ## Galois symmetry and nonsquare field orders -/

omit [Fact (ringChar K ≠ 2)] in
private lemma defect_fixed [DecidableEq K] (hq : q % 4 = 1) (σ : ℂ ≃+* ℂ) :
    σ (average hq defectTest : ℂ) = (average hq defectTest : ℂ) := by
  classical
  let _ := Fintype.ofFinite (MulChar K ℂ)
  let e : MulChar K ℂ ≃ MulChar K ℂ :=
    { toFun := fun η ↦ η.ringHomComp σ.toRingHom
      invFun := fun η ↦ η.ringHomComp σ.symm.toRingHom
      left_inv := by intro η; ext; simp
      right_inv := by intro η; ext; simp }
  have h (η : MulChar K ℂ) : σ (mellinSignedSum K hq η) = mellinSignedSum K hq (e η) := by
    simp only [signed_full hq, map_mul, map_sum, map_inv₀, map_natCast,
      MulChar.ringHomComp_apply, eq_intCast, map_intCast]
    rfl
  have hm (η : MulChar K ℂ) :
      ((mellinSignedSum K hq η).re : ℂ) = mellinSignedSum K hq η :=
    Complex.conj_eq_iff_re.mp (mellinSignedSum_real_of_quad hq η)
  simp only [average, LinearMap.coe_mk, AddHom.coe_mk, Complex.ofReal_mul, Complex.ofReal_inv,
    Complex.ofReal_natCast, Complex.ofReal_sum, map_mul, map_inv₀, map_natCast, map_sum]
  refine congrArg (_ * ·) (Fintype.sum_equiv e _ _ fun η ↦ ?_)
  unfold defectTest
  push_cast
  simp only [hm, map_mul, map_sub, map_pow, map_add, map_ofNat, map_one, h]

private lemma extract_coeff (c : ℂ →₀ ℤ) (σ : ℂ ≃+* ℂ) (z : ℂ)
    (F : (ℕ → ℂ) →ₗ[ℂ] ℂ) (hF : ∀ w : ℂ, F (fun i ↦ w ^ i) = if w = σ z then 1 else 0) :
    F (fun i ↦ σ (powerEval (i + 1) c)) = (c z : ℂ) * σ z := by
  classical
  have he : (fun i ↦ σ (powerEval (i + 1) c)) =
      ∑ w ∈ c.support, ((c w : ℂ) * σ w) • (fun i : ℕ ↦ (σ w) ^ i) := by
    ext i
    simp only [powerEval, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Finsupp.sum, map_sum, map_mul,
      map_pow, map_intCast, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, pow_succ']
    simp only [mul_assoc]
  rw [he, map_sum]
  simp only [map_smul, hF, σ.injective.eq_iff, smul_eq_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq']
  split
  · rfl
  rename_i hn
  simp [Finsupp.notMem_support_iff.mp hn]

/-- Galois symmetry of the signed defect spectrum. No compatibility between
the automorphism and the complex absolute value is needed. -/
theorem cubicDefectSpectrum_aut (hq : q % 4 = 1) (σ : ℂ ≃+* ℂ) (z : ℂ) :
    cubicDefectSpectrum K ι (σ z) = cubicDefectSpectrum K ι z := by
  classical
  by_cases hz : z = 0
  · simp [hz]
  let c := cubicDefectSpectrum K ι
  obtain ⟨F, hF⟩ := exists_power_test (fun w ↦ if w = σ z then 1 else 0)
  have h (i : ℕ) : σ (powerEval (i + 1) c) = powerEval (i + 1) c := by
    rw [show c = _ from rfl, defect_powers ι hq (Nat.succ_ne_zero i), tower,
      dite_eq_right (Nat.succ_ne_zero i)]
    exact defect_fixed _ σ
  have h₁ := extract_coeff c σ z F hF
  have h₂ := extract_coeff c (RingEquiv.refl ℂ) (σ z) F hF
  simp only [h] at h₁
  have he : (c (σ z) : ℂ) * σ z = (c z : ℂ) * σ z := h₂.symm.trans h₁
  exact Int.cast_injective (α := ℂ) (mul_right_cancel₀ (by simpa) he)

-- Extend the automorphism on algebraic numbers via a transcendence basis.
private theorem extend_complex_aut {A : Type} [Field A] [Algebra A ℂ]
    (σ : A ≃+* A) : ∃ τ : ℂ ≃+* ℂ, ∀ a, τ (algebraMap A ℂ a) = algebraMap A ℂ (σ a) := by
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis A ℂ
  let v := fun i : s ↦ (i : ℂ)
  let R := Algebra.adjoin A (Set.range v)
  have := IsAlgClosed.isAlgClosure_of_transcendence_basis v hs
  let e := hs.1.aevalEquiv
  let φ := e.symm.toRingEquiv.trans ((MvPolynomial.mapEquiv s σ).trans e.toRingEquiv)
  refine ⟨IsAlgClosure.equivOfEquiv ℂ ℂ φ, fun a ↦ ?_⟩
  have he : φ (algebraMap A R a) = algebraMap A R (σ a) := by
    change e (MvPolynomial.mapEquiv _ σ (e.symm (algebraMap A _ a))) = _
    rw [AlgEquiv.commutes, MvPolynomial.algebraMap_eq, MvPolynomial.mapEquiv_apply,
      MvPolynomial.map_C, ← MvPolynomial.algebraMap_eq, AlgEquiv.commutes]
    rfl
  rw [IsScalarTower.algebraMap_apply A R ℂ a, IsAlgClosure.equivOfEquiv_algebraMap,
    he, ← IsScalarTower.algebraMap_apply]

private lemma sqrt_conjugate {Q : ℕ} (hQ : ¬IsSquare Q) :
    ∃ σ : ℂ ≃+* ℂ, σ (Real.sqrt Q : ℂ) = -(Real.sqrt Q : ℂ) := by
  let A := algebraicClosure ℚ ℂ
  have hs : (Real.sqrt Q : ℂ) ^ 2 = Q := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by positivity), Complex.ofReal_natCast]
  have ha : _root_.IsIntegral ℚ (Real.sqrt Q : ℂ) :=
    IsIntegral.of_pow (by decide : 0 < 2) (by rw [hs]; exact isIntegral_natCast Q)
  let z : A := ⟨_, mem_algebraicClosure_iff'.mpr ha⟩
  have hn : z ∉ (⊥ : IntermediateField ℚ A) := by
    intro h
    obtain ⟨x, hx⟩ := IntermediateField.mem_bot.mp h
    apply (irrational_sqrt_natCast_iff.mpr hQ).ne_rat x
    apply Complex.ofReal_injective
    rw [Complex.ofReal_ratCast]
    have hh := congrArg (algebraMap A ℂ) hx
    rw [← IsScalarTower.algebraMap_apply, eq_ratCast] at hh
    exact hh.symm
  obtain ⟨y, hy, hc⟩ := (notMem_iff_exists_ne_and_isConjRoot
    (IsSeparable.of_integral ℚ z) (Normal.splits inferInstance z)).mp hn
  obtain ⟨σ, hσ⟩ := hc.symm.exists_algEquiv
  obtain ⟨τ, hτ⟩ := extend_complex_aut σ.toRingEquiv
  have he : τ (Real.sqrt Q : ℂ) = algebraMap A ℂ y :=
    (hτ z).trans (congrArg (algebraMap A ℂ) hσ)
  have he' : τ (Real.sqrt Q : ℂ) ^ 2 = (Real.sqrt Q : ℂ) ^ 2 := by
    rw [← map_pow, hs, map_natCast]
  refine ⟨τ, (sq_eq_sq_iff_eq_or_eq_neg.mp he').resolve_left ?_⟩
  rw [he]
  exact fun h ↦ hy ((algebraMap A ℂ).injective h.symm)

private lemma weight_in_gap {Q : ℕ} (hQ : 1 < Q) {r : ℝ}
    (hr : 1 / (Q : ℝ) < r) (hr' : r < 1)
    (hw : ∃ w : ℤ, r ^ 2 = (Q : ℝ) ^ w) : r = (Real.sqrt Q)⁻¹ := by
  have h : (1 : ℝ) < Q := by exact_mod_cast hQ
  have hp : 0 < r := (by positivity : 0 < 1 / (Q : ℝ)).trans hr
  obtain ⟨w, hw⟩ := hw
  have hh : w < 0 := by
    rw [← zpow_lt_zpow_iff_right₀ h, ← hw, zpow_zero]
    nlinarith
  have hl : -2 < w := by
    rw [← zpow_lt_zpow_iff_right₀ h, ← hw, zpow_neg, zpow_ofNat, ← inv_pow, ← one_div]
    exact pow_lt_pow_left₀ hr (by positivity) (by decide)
  rw [show w = -1 by omega, zpow_neg_one] at hw
  apply (pow_left_inj₀ hp.le (by positivity : 0 ≤ (Real.sqrt Q)⁻¹) (by decide : 2 ≠ 0)).mp
  rw [hw, inv_pow, Real.sq_sqrt (by positivity)]

/-- Over a field of nonsquare order a surviving cubic would force a real root of
nonintegral weight. This is a restriction on the interior of the spectrum. -/
theorem nonintegral_root_of_cubicIndex_ne_zero (hq : q % 4 = 1) (hns : ¬IsSquare q)
    (hi : cubicIndex K ι ≠ 0) :
    ∃ r : ℝ, 1 / (q : ℝ) < r ∧ r < 1 ∧
      cubicDefectSpectrum K ι (-(r : ℂ)) < cubicDefectSpectrum K ι r ∧
      ¬∃ w : ℤ, r ^ 2 = (q : ℝ) ^ w := by
  obtain ⟨r, hr, hr', ht⟩ := asymmetric_root_of_cubicIndex_ne_zero ι hq hi
  refine ⟨r, hr, hr', ht, fun hw ↦ ?_⟩
  obtain ⟨σ, hσ⟩ := sqrt_conjugate hns
  have he : σ (r : ℂ) = -(r : ℂ) := by
    rw [weight_in_gap Fintype.one_lt_card hr hr' hw, Complex.ofReal_inv, map_inv₀, hσ, inv_neg]
  exact ht.ne (he ▸ cubicDefectSpectrum_aut ι hq σ (r : ℂ))

private lemma equal_of_powers (c d : ℂ →₀ ℤ)
    (h : ∀ i : ℕ, i ≠ 0 → powerEval i c = powerEval i d) {z : ℂ} (hz : z ≠ 0) : c z = d z := by
  obtain ⟨F, hF⟩ := exists_power_test (fun w ↦ if w = z then 1 else 0)
  have hc := extract_coeff c (RingEquiv.refl ℂ) z F hF
  have hd := extract_coeff d (RingEquiv.refl ℂ) z F hF
  simp_rw [h _ (Nat.succ_ne_zero _)] at hc
  exact Int.cast_injective (α := ℂ) (mul_right_cancel₀ hz (hc.symm.trans hd))

private lemma low_axis (hq : q % 4 = 1) {z : ℂ}
    (hz : 1 / (q : ℝ) < ‖z‖) (hu : ‖z‖ < 1) : (S 0) z = 0 ∧ (S 2) z = 0 := by
  have hn := norm_pos_iff.mp ((by positivity : 0 < 1 / (q : ℝ)).trans hz)
  have hp (w : ℂ) (a : ℤ) (i : ℕ) : powerEval i (Finsupp.single w a) = (a : ℂ) * w ^ i := by
    change (Finsupp.single w a).sum (fun z b ↦ (b : ℂ) * z ^ i) = _
    rw [Finsupp.sum_single_index (by simp)]
  constructor
  · have h : z ≠ 1 := fun he ↦ hu.ne (by rw [he, norm_one])
    suffices (S 0) z = Finsupp.single 1 (-1 : ℤ) z by
      exact this.trans (Finsupp.single_eq_of_ne h)
    refine equal_of_powers _ _ (fun i hi ↦ ?_) hn
    rw [axis_powers ι hq hi 0 (by decide), left_zero, tower_one, hp]
    simp
  let w := (q : ℂ)⁻¹
  have hw : ‖w‖ = 1 / (q : ℝ) := by
    unfold w
    rw [norm_inv, Complex.norm_natCast, one_div]
  have hz₁ : z ≠ w := fun e ↦ hz.ne (by rw [e, hw])
  have hz₂ : z ≠ w ^ 2 := by
    intro e
    rw [e, norm_pow, hw] at hz
    have h : 1 / (q : ℝ) ≤ 1 := (div_le_one (by positivity)).mpr
      (by exact_mod_cast Fintype.one_lt_card.le)
    nlinarith [one_div_pos.mpr (by positivity : 0 < (q : ℝ))]
  suffices (S 2) z = (Finsupp.single w 2 + Finsupp.single (w ^ 2) 3 : ℂ →₀ ℤ) z by
    rwa [Finsupp.add_apply, Finsupp.single_eq_of_ne hz₁, Finsupp.single_eq_of_ne hz₂, zero_add]
      at this
  refine equal_of_powers _ _ (fun i hi ↦ ?_) hn
  have he := normLift_card hq hi
  have : Fact (ringChar (L i) ≠ 2) := ⟨Basic.ringChar_ne_two_of_card_mod_four he⟩
  have h := avg_eq ι he 2 0
  rw [right_zero, mul_one, sumTrace_marginalTerms_two ι he, ext_card hi, Nat.cast_pow] at h
  rw [axis_powers ι hq hi 2 (by decide), tower, dite_eq_right hi, h, map_add, hp, hp]
  unfold w
  rw [← pow_mul _ 2 i, mul_comm 2 i, pow_mul _ i 2, inv_pow]
  push_cast
  field_simp

/-- Over nonsquare fields it is enough to know integral weights at real interior
roots in just six bidegrees, with no restriction on the unit roots. -/
theorem cubicIndex_eq_zero_of_real_integral_weights (hq : q % 4 = 1) (hns : ¬IsSquare q)
    (hw : ∀ k : ℕ, 2 ≤ k → k ≤ 7 → ∀ x : ℝ, (x : ℂ) ∈ (S (2 * k)).support →
      1 / (q : ℝ) < |x| → |x| < 1 → ∃ w : ℤ, x ^ 2 = (q : ℝ) ^ w) :
    cubicIndex K ι = 0 := by
  by_contra hi
  obtain ⟨r, hr, hu, ht, hn⟩ := nonintegral_root_of_cubicIndex_ne_zero ι hq hns hi
  have hp : 0 < r := (by positivity : 0 < 1 / (q : ℝ)).trans hr
  have he (x : ℝ) (hx : |x| = r) : cubicDefectSpectrum K ι x = 0 := by
    have hz : ‖(x : ℂ)‖ = r := by rw [Complex.norm_real, Real.norm_eq_abs, hx]
    obtain ⟨h₀, h₂⟩ := low_axis ι hq (hr.trans_eq hz.symm) (hz.trans_lt hu)
    have h (k : ℕ) (hk : 2 ≤ k) (hk' : k ≤ 7) : (S (2 * k)) x = 0 := by
      refine Finsupp.notMem_support_iff.mp fun ha ↦ hn ?_
      rw [← hx, sq_abs]
      exact hw k hk hk' x ha (hr.trans_eq hx.symm) (hx.trans_lt hu)
    simp only [cubicDefectSpectrum, Finsupp.neg_apply, Finsupp.add_apply, Finsupp.sub_apply,
      Finsupp.smul_apply, h₀, h₂, h 2 (by decide) (by decide), h 3 (by decide) (by decide),
      h 4 (by decide) (by decide), h 5 (by decide) (by decide), h 6 (by decide) (by decide),
      h 7 (by decide) (by decide), smul_zero, add_zero, sub_zero, neg_zero]
  rw [← Complex.ofReal_neg, he (-r) (by rw [abs_neg, abs_of_pos hp]), he r (abs_of_pos hp)] at ht
  exact lt_irrefl _ ht

/-- The real-weight criterion applies simultaneously to the four cubic bidegrees
and every Jacobi phase. -/
theorem marginalSpectrum_lt_one_of_cubic_real_weights (hq : q % 4 = 1) (hns : ¬IsSquare q)
    (hw : ∀ k : ℕ, 2 ≤ k → k ≤ 7 → ∀ x : ℝ, (x : ℂ) ∈ (S (2 * k)).support →
      1 / (q : ℝ) < |x| → |x| < 1 → ∃ w : ℤ, x ^ 2 = (q : ℝ) ^ w)
    (m n : ℕ) (hd : m + n = 3) (j : ℤ) :
    ∀ z ∈ (marginalSpectrum K ι m n j).support, ‖z‖ < 1 :=
  marginalSpectrum_lt_one_of_cubic ι hq
    (cubicIndex_eq_zero_of_real_integral_weights ι hq hns hw) m n hd j

/-! ## Losses away from the middle degree -/

/-- Total rank in the degrees with negative sign in the uncontracted convolution. -/
def rawNegativeRank (K : Type) [Field K] [Fintype K] [Fact (ringChar K ≠ 2)]
    (ι : E →+* ℂ) (m n : ℕ) (j : ℤ) : ℕ :=
  ∑ᶠ i : ℤ, if ((m + n + j.natAbs + 1 : ℕ) : ℤ).negOnePow * i.negOnePow = -1 then
    Module.finrank E (stalkOne (rawProduct K ι m n j) i).carrier else 0

/-- Count with multiplicity the high-degree eigenvalues strictly between
the square-root bound and the unit circle. -/
def rawAnnulusCount (K : Type) [Field K] [Fintype K] [Fact (ringChar K ≠ 2)]
    (ι : E →+* ℂ) (m n : ℕ) (j : ℤ) : ℕ :=
  ∑ᶠ i : ℤ, if (m + n + j.natAbs : ℕ) ≤ i then
    ((stalkOne (rawProduct K ι m n j) i).frobeniusEnd.charpoly.roots.filter
      (fun x ↦ 1 < Real.sqrt (Fintype.card K) * ‖ι x‖ ∧ ‖ι x‖ < 1)).card else 0

private lemma degreeLoss_count {Q : ℕ} (hQ : 1 < Q) (ε : ℤˣ) (V : FrobeniusModule.{1} E) :
    degreeLoss Q ι ε V ≤ (Module.finrank E V.carrier : ℝ) * (1 - (ε.val : ℝ)) +
      (Real.sqrt Q - 1) * (V.frobeniusEnd.charpoly.roots.filter
        (fun x ↦ 1 < Real.sqrt Q * ‖ι x‖ ∧ ‖ι x‖ < 1)).card := by
  have hs : 1 ≤ Real.sqrt Q := Real.one_le_sqrt.mpr (by exact_mod_cast hQ.le)
  have h : 0 ≤ 1 - (ε.val : ℝ) := by
    rcases Int.units_eq_one_or ε with rfl | rfl <;> norm_num
  unfold degreeLoss
  rw [← roots_card V]
  generalize V.frobeniusEnd.charpoly.roots = s
  induction s using Multiset.induction_on with
  | empty => simp
  | cons x s ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, Nat.cast_add, Nat.cast_one,
      Multiset.filter_cons]
    unfold interiorRootLoss at *
    split_ifs with hn hx hy
    · rw [Multiset.card_add, Multiset.card_singleton, Nat.cast_add, Nat.cast_one]
      have hr : Real.sqrt Q * ‖ι x‖ ≤ Real.sqrt Q :=
        mul_le_of_le_one_right (by positivity) hn.le
      rcases le_total 0 (Real.sqrt Q * ‖ι x‖ - (ε.val : ℝ)) with hh | hh
      · rw [max_eq_right hh]
        linarith
      rw [max_eq_left hh]
      linarith
    · have hr : Real.sqrt Q * ‖ι x‖ ≤ 1 := le_of_not_gt fun h ↦ hx ⟨h, hn⟩
      have hh : max 0 (Real.sqrt Q * ‖ι x‖ - (ε.val : ℝ)) ≤ 1 - (ε.val : ℝ) :=
        max_le h (by linarith)
      rw [zero_add]
      linarith
    · exact (hn hy.2).elim
    · rw [zero_add, zero_add]
      linarith

/-- An unconditional bound for every raw product, including arbitrary Jacobi phases.
The only cost with a factor growing in $q$ counts roots above the middle degree
in the open annulus $1/\sqrt q < |z| < 1$. -/
theorem rawLoss_le_rank_and_annulus (m n : ℕ) (j : ℤ) :
    rawLoss K ι m n j ≤ 2 * (rawNegativeRank K ι m n j : ℝ) +
      (Real.sqrt q - 1) * rawAnnulusCount K ι m n j := by
  let C := rawProduct K ι m n j
  let ε (i : ℤ) := ((m + n + j.natAbs + 1 : ℕ) : ℤ).negOnePow * i.negOnePow
  let V (i : ℤ) := stalkOne C i
  let a (i : ℤ) := if ε i = -1 then Module.finrank E (V i).carrier else 0
  let b (i : ℤ) := degreeLoss q ι (ε i) (V i)
  let c (i : ℤ) := if (m + n + j.natAbs : ℕ) ≤ i then
    ((V i).frobeniusEnd.charpoly.roots.filter
      (fun x ↦ 1 < Real.sqrt q * ‖ι x‖ ∧ ‖ι x‖ < 1)).card else 0
  obtain ⟨s, hs⟩ := C.exists_finset_isZero_homologySheaf
  have hz (i : ℤ) (hi : i ∉ s) : b i = 0 ∧ a i = 0 ∧ c i = 0 := by
    have : Subsingleton (V i).carrier := WeilSheaf.subsingleton_stalk_of_isZero (hs i hi) _
    have he : (V i).frobeniusEnd.charpoly.roots = 0 := by
      rw [← Multiset.card_eq_zero, LinearMap.card_roots_charpoly,
        Module.finrank_zero_of_subsingleton]
    simp [a, b, c, degreeLoss, he, Module.finrank_zero_of_subsingleton]
  change ∑ᶠ i, b i ≤ 2 * ((∑ᶠ i, a i : ℕ) : ℝ) + (Real.sqrt q - 1) * ((∑ᶠ i, c i : ℕ) : ℝ)
  rw [finsum_eq_sum_of_support_subset _ (s := s) (fun i hi ↦ by
    by_contra hh
    exact hi (hz i hh).1), finsum_eq_sum_of_support_subset _ (s := s) (fun i hi ↦ by
      by_contra hh
      exact hi (hz i hh).2.1), finsum_eq_sum_of_support_subset _ (s := s) (fun i hi ↦ by
        by_contra hh
        exact hi (hz i hh).2.2), Nat.cast_sum, Nat.cast_sum, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have h := degreeLoss_count ι (Fintype.one_lt_card (α := K)) (ε i) (V i)
  have ha : (Module.finrank E (V i).carrier : ℝ) * (1 - ((ε i).val : ℝ)) = 2 * a i := by
    unfold a
    rcases Int.units_eq_one_or (ε i) with he | he <;> norm_num [he]
    ring
  rw [ha] at h
  unfold c
  split
  · exact h
  rename_i hi
  have he : (V i).frobeniusEnd.charpoly.roots.filter
      (fun x ↦ 1 < Real.sqrt q * ‖ι x‖ ∧ ‖ι x‖ < 1) = 0 := by
    refine Multiset.filter_eq_nil.mpr fun x hx he ↦ ?_
    exact he.1.not_ge (raw_eigenvalue_through_middle ι m n j i (lt_of_not_ge hi)
      (NecklaceTwistedOrigin.eigen hx))
  rwa [he, Multiset.card_zero] at h

/-- With integral weights above the middle degree the annulus is empty. -/
theorem rawLoss_le_twice_negative_rank (m n : ℕ) (j : ℤ)
    (hw : ∀ i : ℤ, (m + n + j.natAbs : ℕ) ≤ i →
      ∀ x ∈ (stalkOne (rawProduct K ι m n j) i).frobeniusEnd.charpoly.roots,
        ‖ι x‖ < 1 → ∃ w : ℤ, ‖ι x‖ ^ 2 = (q : ℝ) ^ w) :
    rawLoss K ι m n j ≤ 2 * (rawNegativeRank K ι m n j : ℝ) := by
  have he : rawAnnulusCount K ι m n j = 0 := by
    unfold rawAnnulusCount
    refine (finsum_congr (g := fun _ ↦ (0 : ℕ)) fun i ↦ ?_).trans (by simp)
    split
    · rename_i hi
      rw [Multiset.card_eq_zero]
      refine Multiset.filter_eq_nil.mpr fun x hx he ↦ ?_
      exact he.1.not_ge (sqrt_mul_norm_le_one_of_integral_weight Fintype.one_lt_card he.2
        (hw i hi x hx he.2))
    rfl
  simpa only [he, Nat.cast_zero, mul_zero, add_zero] using
    rawLoss_le_rank_and_annulus (K := K) ι m n j

/-- A version of the even-axis reduction with rank and multiplicity counts for the
two loss estimates. The raw weight condition starts above the middle degree. -/
theorem remainingMixedHigh_of_even_and_counts {C : ℝ} (hq : q % 4 = 1) (hC : 0 ≤ C)
    (ha : ∀ m n : ℕ, n ≤ m → 4 ≤ m + n →
      24 * (1 + (3 + C)) * marginalCost m n 0 < Real.sqrt q →
      ∀ r : ℕ, 2 ≤ r → r ≤ max 8 (m + n + 1) →
        ∀ z ∈ (S (2 * r)).support, ‖z‖ < 1)
    (hs : 24 * (1 + (3 + C)) * 12 < Real.sqrt q → 0 ≤ marginalSpectrum K ι 2 2 0 1)
    (hc : ∀ m n : ℕ, ∀ j : ℤ, n ≤ m → 0 ≤ j → m + n = 3 → (n ≠ 0 ∨ j ≠ 0) →
      24 * (1 + (3 + C)) * marginalCost m n j < Real.sqrt q →
      (∀ i : ℤ, (m + n + j.natAbs : ℕ) ≤ i →
        ∀ x ∈ (stalkOne (rawProduct K ι m n j) i).frobeniusEnd.charpoly.roots,
          ‖ι x‖ < 1 → ∃ w : ℤ, ‖ι x‖ ^ 2 = (q : ℝ) ^ w) ∧
      2 * (rawNegativeRank K ι m n j : ℝ) ≤
        C * marginalCost m n j * ((m + 1 : ℝ) * (n + 1 : ℝ)))
    (he : ∀ m n : ℕ, ∀ j : ℤ, n ≤ m → 0 ≤ j → 4 ≤ m + n →
      24 * (1 + (3 + C)) * marginalCost m n j < Real.sqrt q →
      let c := marginalSpectrum K ι m n j
      (∀ z ∈ c.support, ‖z‖ < 1 → ∃ w : ℤ, ‖z‖ ^ 2 = (q : ℝ) ^ w) ∧
      2 * (∑ z ∈ c.support with ‖z‖ < 1, max 0 (-(c z : ℝ))) ≤
        (2 + C) * marginalCost m n j * ((m + 1 : ℝ) * (n + 1 : ℝ))) :
    RemainingMixedHigh K ι (3 + C) := by
  refine remainingMixedHigh_of_even_and_sign ι hq hC ha hs ?_ ?_
  · intro m n j hn hj hd hh h
    obtain ⟨hw, hr⟩ := hc m n j hn hj hd hh h
    exact (rawLoss_le_twice_negative_rank ι m n j hw).trans hr
  intro m n j hn hj hd h
  obtain ⟨hw, hr⟩ := he m n j hn hj hd h
  exact (interiorExcess_le_of_integral_weights Fintype.one_lt_card _ hw).trans hr

/-! ## Locating the putative nonintegral weight in raw cohomology -/

private lemma axis_gap_lift (hq : q % 4 = 1) {z : ℂ}
    (hz : 1 / (q : ℝ) < ‖z‖) (hu : ‖z‖ < 1) (k : ℕ)
    (hs : z ∈ (marginalSpectrum K ι (2 * k) 0 0).support) :
    ∃ (a : ℕ) (i : ℤ) (x : E), 2 ≤ a ∧ a ≤ k ∧ 2 * (a : ℤ) - 1 ≤ i ∧
      (stalkOne (rawProduct K ι (2 * a) 0 0) i).frobeniusEnd.HasEigenvalue x ∧ ι x = z := by
  obtain ⟨F, hf⟩ := exists_power_test fun w ↦ if w = z then 1 else 0
  obtain ⟨d, hd, hp⟩ := positive_member ι _ _ _ F (positive_test ι _ 0 0 hs F hf)
  obtain ⟨u, v, r, s, ha, hb, he, hh⟩ := marginal_member ι _ 0 0 hd
  let a := k - r
  have hua : u = 2 * a := by unfold a; omega
  have hv : v = 0 := by omega
  subst u v
  have ht : shiftedTrace ι (2 * k + 0 + (0 : ℤ).natAbs + 1) d.2 =
      rawPowers K ι (2 * a) 0 0 := by
    funext n
    rw [shiftedTrace, hh, rawPowers, show 2 * k + 0 + (0 : ℤ).natAbs + 1 =
      2 * r + (2 * a + 0 + (0 : ℤ).natAbs + 1) by omega, pow_add, pow_mul]
    simp
  rw [ht] at hp
  have hn : F (rawPowers K ι (2 * a) 0 0) ≠ 0 := by
    intro h
    simp [h] at hp
  have hl : 2 ≤ a := by
    have h (m : ℕ) (hm : (S m) z = 0) : F (momentSeq K ι m 0 0) = 0 := by
      have h' : momentSeq K ι m 0 0 =
          ∑ w ∈ (S m).support, ((S m) w : ℂ) • (fun i : ℕ ↦ w ^ i) := by
        funext i
        simp only [momentSeq, marginalSpectrum_powers, Finset.sum_apply, Pi.smul_apply,
          smul_eq_mul]
      rw [h', map_sum]
      simp [hf, hm]
    obtain ⟨h₀, h₂⟩ := low_axis ι hq hz hu
    by_contra! hh'
    rcases (by omega : 2 * a = 0 ∨ 2 * a = 2) with e | e
    · rw [e, raw_single ι 0 0 0 (by decide) (by decide)] at hn
      exact hn (h 0 h₀)
    rw [e, (raw_at_most_two ι 0).1, map_add, h 0 h₀, h 2 h₂, add_zero] at hn
    exact hn rfl
  obtain ⟨i, x, hx, hxz, -⟩ := raw_root_of_positive_test ι (2 * a) 0 0 _ z F hf hp
  refine ⟨a, i, x, hl, by omega, ?_, hx, hxz⟩
  by_contra! hi
  have hw : (stalkOne (rawProduct K ι (2 * a) 0 0) i).HasWeightsAtMost ι q (-2) := by
    have h := (mixed_rawProduct (K := K) ι (2 * a) 0 0 i).hasWeightsAtMost
      (WeilSheaf.finitePointOfFieldPoint (gmBasePoint K 1))
    rw [Scheme.Hom.residueCard, degree_one, pow_one, Nat.card_eq_fintype_card] at h
    apply h.mono Fintype.card_pos
    have h' : (i : ℝ) + 2 ≤ 2 * (a : ℝ) := by
      exact_mod_cast (show i + 2 ≤ 2 * (a : ℤ) by omega)
    simp only [Int.natAbs_zero, Nat.add_zero, Nat.cast_mul, Nat.cast_ofNat]
    linarith
  have h := hw x hx
  rw [hxz, neg_div, div_self (by norm_num : (2 : ℝ) ≠ 0), Real.rpow_neg (by positivity),
    Real.rpow_one, ← one_div] at h
  exact hz.not_ge h

/-- A surviving cubic over a nonsquare field forces an exceptional real eigenvalue
in one of six actual convolution complexes at one, at or above its middle degree. -/
theorem raw_nonintegral_of_cubicIndex_ne_zero (hq : q % 4 = 1) (hns : ¬IsSquare q)
    (hi : cubicIndex K ι ≠ 0) :
    ∃ (a : ℕ) (i : ℤ) (x : E), 2 ≤ a ∧ a ≤ 7 ∧ 2 * (a : ℤ) - 1 ≤ i ∧
      (stalkOne (rawProduct K ι (2 * a) 0 0) i).frobeniusEnd.HasEigenvalue x ∧
      (ι x).im = 0 ∧ 1 / (q : ℝ) < ‖ι x‖ ∧ ‖ι x‖ < 1 ∧
      ¬∃ w : ℤ, ‖ι x‖ ^ 2 = (q : ℝ) ^ w := by
  by_contra! h
  refine hi (cubicIndex_eq_zero_of_real_integral_weights ι hq hns ?_)
  intro k _ hk y hy hl hu
  rw [← Real.norm_eq_abs, ← Complex.norm_real] at hl hu
  obtain ⟨a, i, x, ha, ha', hi, he, hx⟩ := axis_gap_lift ι hq hl hu k hy
  have hw := h a i x ha (ha'.trans hk) hi he (by rw [hx, Complex.ofReal_im])
    (by rwa [hx]) (by rwa [hx])
  simpa only [hx, Complex.norm_real, Real.norm_eq_abs, sq_abs] using hw

/-- The raw weight criterion for all four cubic bidegrees, uniformly in the phase.
Only real eigenvalues in the specified interval enter the hypothesis. -/
theorem marginalSpectrum_lt_one_of_raw_even_weights (hq : q % 4 = 1) (hns : ¬IsSquare q)
    (hw : ∀ a : ℕ, 2 ≤ a → a ≤ 7 → ∀ i : ℤ, 2 * (a : ℤ) - 1 ≤ i → ∀ x : E,
      (stalkOne (rawProduct K ι (2 * a) 0 0) i).frobeniusEnd.HasEigenvalue x →
      (ι x).im = 0 → 1 / (q : ℝ) < ‖ι x‖ → ‖ι x‖ < 1 →
        ∃ w : ℤ, ‖ι x‖ ^ 2 = (q : ℝ) ^ w)
    (m n : ℕ) (hd : m + n = 3) (j : ℤ) :
    ∀ z ∈ (marginalSpectrum K ι m n j).support, ‖z‖ < 1 := by
  refine marginalSpectrum_lt_one_of_cubic ι hq ?_ m n hd j
  by_contra hi
  obtain ⟨a, i, x, ha, ha', hi, he, hx, hl, hu, hn⟩ :=
    raw_nonintegral_of_cubicIndex_ne_zero ι hq hns hi
  exact hn (hw a ha ha' i hi x he hx hl hu)

/-! ## Descent to a smaller base field -/

private lemma index_limit (hq : q % 4 = 1) :
    Tendsto (fun i ↦ -(tower hq (2 * i) (leftU 2 * rightU 1) : ℂ))
      atTop (𝓝 (cubicIndex K ι : ℂ)) := by
  rw [cubicIndex_eq_mixed ι hq]
  refine (cubic_even ι hq 2 1 rfl).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with i hi
  have h := zero_phase_ext ι hq 2 1 (show 2 * i ≠ 0 by omega)
  norm_num [momentSeq, pow_mul] at h
  exact h

/-- Changing the embedding or passing to a finite extension preserves the cubic
index. This also applies when the extension is given only by its cardinality. -/
theorem cubicIndex_eq_of_card_pow (hq : q % 4 = 1) {F : Type} [Field F] [Fintype F]
    [Fact (ringChar F ≠ 2)] (hf : Fintype.card F % 4 = 1) (τ : E →+* ℂ)
    {d : ℕ} (hd : d ≠ 0) (he : Fintype.card F = q ^ d) :
    cubicIndex F τ = cubicIndex K ι := by
  have ht : Tendsto (fun n ↦ d * n) atTop atTop :=
    tendsto_atTop_mono (fun n ↦ Nat.le_mul_of_pos_left n (Nat.pos_of_ne_zero hd)) tendsto_id
  apply Int.cast_injective (α := ℂ)
  refine tendsto_nhds_unique (index_limit τ hf) (((index_limit ι hq).comp ht).congr' ?_)
  filter_upwards [eventually_gt_atTop 0] with i hi
  have h : 2 * (d * i) ≠ 0 := by positivity
  have h' : 2 * i ≠ 0 := by omega
  simp only [Function.comp_apply, tower, dite_eq_right h, dite_eq_right h']
  rw [average_transfer (normLift_card hq h) (normLift_card hf h') (by
    rw [ext_card h, ext_card h', he, ← pow_mul, mul_left_comm])]

/-- A single verification of the real weights over a nonsquare base covers the
cubic spectrum over every extension, including fields of square order. -/
theorem marginalSpectrum_lt_one_of_cubic_base_weights (hq : q % 4 = 1) (hns : ¬IsSquare q)
    (hw : ∀ k : ℕ, 2 ≤ k → k ≤ 7 → ∀ x : ℝ, (x : ℂ) ∈ (S (2 * k)).support →
      1 / (q : ℝ) < |x| → |x| < 1 → ∃ w : ℤ, x ^ 2 = (q : ℝ) ^ w)
    {F : Type} [Field F] [Fintype F] [Fact (ringChar F ≠ 2)]
    (hf : Fintype.card F % 4 = 1) (τ : E →+* ℂ) {d : ℕ} (hd : d ≠ 0)
    (he : Fintype.card F = q ^ d) (m n : ℕ) (hm : m + n = 3) (j : ℤ) :
    ∀ z ∈ (marginalSpectrum F τ m n j).support, ‖z‖ < 1 :=
  marginalSpectrum_lt_one_of_cubic τ hf
    ((cubicIndex_eq_of_card_pow ι hq hf τ hd he).trans
      (cubicIndex_eq_zero_of_real_integral_weights ι hq hns hw)) m n hm j

end Paley.Arithmetic.MellinMultConv
