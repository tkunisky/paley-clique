/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.MellinPhaseAndMixed
import all Paley.Arithmetic.MellinPhaseAndMixed
import all Paley.Arithmetic.MellinMultConv
import all Paley.Arithmetic.MellinRankBound
import all Paley.Arithmetic.LegendreIrreducibility
import all Paley.Arithmetic.FourierGeometricIrred
import all Paley.Arithmetic.NecklaceKatzSealing
import all Paley.Arithmetic.MellinModTwoEuler
import all Paley.Arithmetic.LegendreSymPowerEuler

/-!
# Mixed Mellin moments and virtual stalk dimensions

For one signed Legendre factor, the quadratic Mellin coefficient detects the
boundary stalks of the twice twisted Legendre sheaf. Fourier iteration preserves
the rank difference between minus one and one. This keeps the input rank at
least two, so the next transform is nonexceptional.

For two factors and one Jacobi kernel, reflection in the complement reduces
the trace to phase powers or moments with one Legendre factor. The identities
over extension fields give a single Frobenius module in `mixed_low_stalk_model`.

For arbitrary degrees, interpolate the character sums and their supports at
exponent zero. The Chebyshev recurrence gives the virtual dimension at every
rational point. Its absolute value off the identity is `rankBound`. At one
there is a signed drop of size `(m + 1) * (n + 1)`.

Passing from a virtual dimension to an upper bound for a primitive piece
requires control of the opposite signs. `MiddleComparison` constructs the
subquotient from equivariant maps. `VirtualMiddleTrace.rank` gives a sufficient
condition on the corrections. `RemainingMixedMiddle` records the open cases
for the marginal and the joint polynomial law.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

noncomputable section

open AlgebraicGeometry

namespace Paley.Arithmetic.MellinMultConv

open QuadraticKummer LegendreSymPower MellinSheaf LegendreSheaf TameCurveBound
open WeilSheaf FiniteField QuadraticGauss NecklaceMC FourierGeom MellinModTwoEuler
open NecklaceSealing

variable {K : Type} [Field K] [Fintype K] [Fact (ringChar K ≠ 2)]
  (ι : PadicAlgCl 2 →+* ℂ)

local notation "q" => Fintype.card K
local notation "E" => PadicAlgCl 2
local notation "L" n:max => galoisExtension K n
local notation "sχ" x:max => (quadraticChar _ x : E)
local notation "T" m:max n:max j:max => sumTrace ι (marginalTerms K ι m n j)
attribute [local instance] extensionFintype extensionDecidableEq

section Start

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

private def signed (x : F) : E :=
  sχ (1 - x) * -(LegendreIrred.cubic x : E)

omit [Fact (ringChar K ≠ 2)] in
private lemma sum_signed_quad (hq : Fintype.card F % 4 = 1) :
    ∑ x : Fˣ, sχ x.val * signed x.val =
      -((LegendreIrred.cubic (-1 : F) : E) ^ 2 - 2 * Fintype.card F) := by
  obtain ⟨e⟩ := PadicAlgCl.nonempty_ringHom_complex 2
  apply e.injective
  let μ := MulChar.ringHomComp (quadraticChar F) (Int.castRingHom ℂ)
  have he : ∑ x : Fˣ, e (sχ x.val * signed x.val) =
      -∑ x : F, ∑ t : F, μ x * μ ((1 - x) * (t * (t - 1) * (t - x))) := by
    rw [← Finset.sum_neg_distrib]
    refine Fintype.sum_of_injective Units.val Units.val_injective _ _ ?_ ?_
    · intro x hx
      have hz : x = 0 := by
        by_contra h
        exact hx ⟨Units.mk0 x h, rfl⟩
      simp [hz, MulChar.map_zero]
    intro x
    simp only [signed, LegendreIrred.cubic, map_mul, Int.cast_sum, Int.cast_mul, map_neg,
      map_sum, map_intCast, μ, MulChar.ringHomComp_apply, eq_intCast, ← Finset.mul_sum,
      mul_neg]
  have hc : ∑ x : F, (quadraticChar F (x * (1 - x ^ 2)) : ℂ) =
      (LegendreIrred.cubic (-1 : F) : ℂ) := by
    rw [LegendreIrred.cubic, Int.cast_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [show x * (1 - x ^ 2) = -1 * (x * (x - 1) * (x - -1)) by ring,
      map_mul, Basic.quadraticChar_neg_one_of_card_mod_four hq, one_mul]
  have h := mellinSignedSum_quad_eq hq
  rw [signed_full, hc, ← div_eq_inv_mul] at h
  rw [map_sum, he, map_neg, map_sub, map_pow, map_intCast, map_mul, map_ofNat, map_natCast]
  congr 1
  field_simp at h
  simpa only [μ, mul_assoc, mul_comm (Fintype.card F : ℂ) 2] using h

omit [Fintype F] [DecidableEq F] in
private lemma minus_ne [Fact (ringChar F ≠ 2)] : (-1 : F) ≠ 1 := by
  intro he
  exact Ring.two_ne_zero (Fact.out : ringChar F ≠ 2)
    (by rw [← one_add_one_eq_two, ← neg_eq_iff_add_eq_zero]; exact he)

private def fibre (K : Type) [Field K] [Fintype K] [Fact (ringChar K ≠ 2)] :=
  (legendreSheaf K 2).stalk (LegendreIrred.minusOne K)

omit [Fintype K] in
private lemma minus_point [Finite K] (n : ℕ) (h : (-1 : L n) ≠ 1) :
    finitePointOfFieldPoint (LegendreIrred.point K (-1 : L n)
      (neg_ne_zero.mpr one_ne_zero) h) = LegendreIrred.minusOne K := by
  let j := puncturedAffineLineIncl K (punctures K)
  have e (m : ℕ) (hm : (-1 : L m) ≠ 1) :
      j.mapFieldPoints (L m) (LegendreIrred.point K (-1 : L m)
        (neg_ne_zero.mpr one_ne_zero) hm) =
      (AffineSpace.fieldPointsEquiv K (L m)).symm (algebraMap K (L m) (-1)) := by
    apply (Equiv.eq_symm_apply _).mpr
    rw [map_neg, map_one]
    exact congrArg Subtype.val ((puncturedAffineLinePointsEquiv K (punctures K)
      (L m)).apply_symm_apply ⟨-1, by simp [punctures, hm]⟩)
  apply Subtype.ext
  apply j.isOpenEmbedding.injective
  have h1 : (-1 : L 1) ≠ 1 := by
    rw [← map_one (algebraMap K (L 1)), ← map_neg]
    exact (algebraMap K (L 1)).injective.ne minus_ne
  have he := congrArg Subtype.val (NecklaceSealing.point_eq (-1 : K) n)
  rw [← e n h, ← e 1 h1] at he
  have hh : LegendreIrred.point K (-1 : L 1) (neg_ne_zero.mpr one_ne_zero) h1 =
      legendreBasePoint K (-1) (neg_ne_zero.mpr one_ne_zero) minus_ne := by
    apply (puncturedAffineLinePointsEquiv K (punctures K) (L 1)).injective
    rw [LegendreIrred.point, Equiv.apply_symm_apply]
    apply Subtype.ext
    change -1 = AffineSpace.fieldPointsEquiv K (L 1)
      (j.mapFieldPoints _ (legendreBasePoint K (-1) _ _))
    simp [j, legendreBasePoint]
  rw [hh] at he
  exact he

private lemma fibre_traces (hq : q % 4 = 1) {n : ℕ} (hn : n ≠ 0) :
    LinearMap.trace E _ ((fibre K).frobeniusEnd ^ n) = -(LegendreIrred.cubic (-1 : L n) : E) ∧
    ∑ x : (L n)ˣ, sχ x.val * signed x.val =
      -LinearMap.trace E _ ((fibre K).frobeniusEnd ^ (2 * n)) := by
  have : Fact (ringChar (L n) ≠ 2) := ⟨Basic.ringChar_ne_two_of_card_mod_four
    (extension_card hq hn)⟩
  obtain ⟨h, h'⟩ := LegendreIrred.rational_traces K 2 hn (-1) (neg_ne_zero.mpr one_ne_zero)
    minus_ne
  rw [traceFunction_eq_trace, minus_point n, LegendreIrred.minusOne, degree_parameterPoint,
    Nat.div_one] at h
  let f (x : (legendreBase K).finitePoints) :=
    LinearMap.trace E _ ((((legendreSheaf K 2).stalk x).frobeniusEnd ^
      (n / (legendreBase K ↘ Spec (.of K)).degreeOver x.val)) ^ 2)
  change f (finitePointOfFieldPoint (LegendreIrred.point K (-1 : L n)
    (neg_ne_zero.mpr one_ne_zero) minus_ne)) = _ at h'
  rw [minus_point n] at h'
  unfold f at h'
  rw [LegendreIrred.minusOne, degree_parameterPoint, Nat.div_one] at h'
  rw [sum_signed_quad (extension_card hq hn), ← h', mul_comm 2 n, pow_mul]
  exact ⟨h, rfl⟩

private def doubleTwist (K : Type) [Field K] [Fintype K] [Fact (ringChar K ≠ 2)] :
    LisseOnDenseOpen K 2 :=
  puncturedDatum (punctures K) _
    (KatzMC.isLisse_kummerTwist (parameterMap K)
      (KatzMC.isLisse_kummerTwist (complementMap K) (isLisse_legendreSheaf K 2)))

private lemma double_geometric : (doubleTwist K).sheaf.IsGeometricallyIrreducible :=
  isGeometricallyIrreducible_kummerTwist (parameterMap K)
    (isGeometricallyIrreducible_kummerTwist (complementMap K)
      (LegendreIrred.isGeometricallyIrreducible_legendreSheaf K 2))

private lemma double_pure : (doubleTwist K).sheaf.IsPunctuallyPureOfWeight ι 1 :=
  KatzMC.isPunctuallyPureOfWeight_kummerTwist (parameterMap K)
    (KatzMC.isPunctuallyPureOfWeight_kummerTwist (complementMap K)
      (isPunctuallyPureOfWeight_legendreSheaf K 2 ι))

private lemma double_trace {n : ℕ} (hn : n ≠ 0) (x : (L n)ˣ) (hx : x.val ≠ 1) :
    lineTr (doubleTwist K) n x.val = sχ x.val * signed x.val := by
  let e := puncturedAffineLinePointsEquiv K (punctures K) (L n)
  let y := LegendreIrred.point K x.val x.ne_zero hx
  have hv : (Scheme.ΓSpecIso (.of (L n))).hom.hom
      (y.val.appTop (parameter K)) = x.val :=
    congrArg Subtype.val (e.apply_symm_apply ⟨x.val, by simp [punctures, hx]⟩)
  have ht := direct_trace (S := punctures K)
    (KatzMC.isLisse_kummerTwist (parameterMap K)
      (KatzMC.isLisse_kummerTwist (complementMap K) (isLisse_legendreSheaf K 2))) n y
  have hv₀ : (quadraticKummerPullback 2 (parameterMap K)).traceFunction n y = sχ x.val := by
    rw [traceFunction_quadraticKummerPullback _ _ hn, gmPointsEquiv_val,
      Scheme.Hom.mapFieldPoints_coe, Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
      parameterMap, gmOfUnit_coord, hv]
  have hv₁ : (quadraticKummerPullback 2 (complementMap K)).traceFunction n y =
      sχ (1 - x.val) := by
    rw [traceFunction_quadraticKummerPullback _ _ hn, gmPointsEquiv_val,
      Scheme.Hom.mapFieldPoints_coe, Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
      complementMap, gmOfUnit_coord, map_sub, map_one, map_sub, map_one, hv]
  rw [KatzMC.traceFunction_kummerTwist, KatzMC.traceFunction_kummerTwist, hv₀, hv₁] at ht
  unfold y LegendreIrred.point at ht
  rw [Equiv.apply_symm_apply] at ht
  exact ht.trans (congrArg (fun a ↦ sχ x.val * (sχ (1 - x.val) * a))
    (LegendreIrred.rational_traces K 2 hn _ x.ne_zero hx).1)

private lemma no_boundary {A B : FrobeniusModule.{1} E}
    (hw : A.HasWeightsAtMost ι q 1)
    (he : ∀ n : ℕ, n ≠ 0 →
      LinearMap.trace E _ (A.frobeniusEnd ^ n) + LinearMap.trace E _ (B.frobeniusEnd ^ n) =
      LinearMap.trace E _ ((fibre K).frobeniusEnd ^ (2 * n))) :
    ∀ n : ℕ, LinearMap.trace E _ (A.frobeniusEnd ^ n) = 0 := by
  classical
  have hp := isPunctuallyPureOfWeight_legendreSheaf K 2 ι (LegendreIrred.minusOne K)
  rw [Scheme.Hom.residueCard, LegendreIrred.minusOne, degree_parameterPoint, pow_one,
    Nat.card_eq_fintype_card] at hp
  let S := A.frobeniusEnd.charpoly.roots + B.frobeniusEnd.charpoly.roots
  have h (n : ℕ) (hn : 0 < n) :
      LegendreIrred.powers S n = LegendreIrred.powers (LegendreIrred.squares (fibre K)) n := by
    rw [LegendreIrred.powers_squares, ← he n hn.ne']
    simp [LegendreIrred.powers, S, LinearMap.trace_pow_eq_sum_pow_roots_charpoly]
  have hz : A.frobeniusEnd.charpoly.roots = 0 := by
    by_contra hne
    obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero hne
    have ha := (Module.End.hasEigenvalue_iff_isRoot_charpoly A.frobeniusEnd x).mpr
      (Polynomial.isRoot_of_mem_roots hx)
    have ht : x ∈ LegendreIrred.squares (fibre K) := by
      rw [← Multiset.count_pos, ← LegendreIrred.count_eq_of_powers h
        (FrobeniusModule.ne_zero_of_hasEigenvalue ha), Multiset.count_pos]
      exact Multiset.mem_add.mpr (.inl hx)
    obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.mp ht
    have hy' := hp y ((Module.End.hasEigenvalue_iff_isRoot_charpoly _ _).mpr
      (Polynomial.isRoot_of_mem_roots hy))
    have hh := hw _ ha
    rw [map_pow, norm_pow, hy', ← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity)] at hh
    have hq' : 1 < (q : ℝ) := by exact_mod_cast Fintype.one_lt_card
    rw [Real.le_sqrt (by positivity) (by positivity)] at hh
    nlinarith
  intro n
  rw [LinearMap.trace_pow_eq_sum_pow_roots_charpoly, hz]
  simp

include ι in
private lemma clean_double (hq : q % 4 = 1) {ψ : AddChar K E} (hψ : ψ ≠ 1)
    {n : ℕ} (hn : n ≠ 0) (x : (L n)ˣ) :
    lineTr (doubleTwist K) n x.val = sχ x.val * signed x.val := by
  by_cases hx : x.val ≠ 1
  · exact double_trace hn x hx
  let D := doubleTwist K
  have hr : 2 ≤ Module.finrank E (D.sheaf.stalk (LegendreIrred.minusOne K)).carrier := by
    change 2 ≤ Module.finrank E ((KatzMC.kummerTwist (parameterMap K)
      (KatzMC.kummerTwist (complementMap K) (legendreSheaf K 2))).stalk _).carrier
    rw [KatzMC.finrank_stalk_kummerTwist, KatzMC.finrank_stalk_kummerTwist,
      finrank_stalk_legendreSheaf]
  obtain ⟨P, ht, -⟩ := exists_middleConvolution_of_isFourierNonexceptional hψ
    (D := D) double_geometric
    (isFourierNonexceptional_of_geometricallyIrreducible_of_two_le_finrank
      (D := D) double_geometric hr ψ) (double_pure ι)
  obtain ⟨A, ha, ea⟩ := controlled_point ι (P := D) (double_pure ι) 1
  simp only [map_one] at ea
  let B := D.directImage.stalk (affineLine.origin K)
  let C := P.directImage.stalk (affineLine.origin K)
  have he (m : ℕ) (hm : m ≠ 0) :
      LinearMap.trace E _ (A.frobeniusEnd ^ m) +
      LinearMap.trace E _ ((B.prod C).frobeniusEnd ^ m) =
      LinearMap.trace E _ ((fibre K).frobeniusEnd ^ (2 * m)) := by
    have hs : ∑ t : (L m)ˣ, lineTr D m t.val = lineTr D m 1 +
        ∑ t : (L m)ˣ, sχ t.val * signed t.val := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : (L m)ˣ)),
        ← Finset.add_sum_erase _ (fun t : (L m)ˣ ↦ sχ t.val * signed t.val)
          (Finset.mem_univ 1)]
      simp only [Units.val_one, show signed (1 : L m) = 0 by simp [signed], mul_zero, zero_add]
      exact congrArg (_ + ·) (Finset.sum_congr rfl fun t h ↦ double_trace hm t
        (fun e ↦ (Finset.mem_erase.mp h).1 (Units.ext e)))
    have hp := KatzMC.affineLineTraceFunction_fourierPartner ht hm 0
    simp only [FiniteField.fourierTransform, mul_zero, map_zero, AddChar.map_zero_eq_one,
      mul_one] at hp
    rw [sum_split, hs, (fibre_traces hq hm).2] at hp
    rw [← ea, FrobeniusModule.trace_frobeniusEnd_prod_pow,
      ← origin_trace D.directImage, ← origin_trace P.directImage, hp]
    unfold lineTr
    ring
  have hz := no_boundary ι ha he n
  change lineTr D n x.val = _
  rw [not_ne_iff.mp hx, ea, hz]
  simp [signed]

end Start

section Iteration

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

private def iterateSigned : ℕ → F → E
  | 0 => signed
  | d + 1 => fun z ↦ ∑ x : F, sχ x * iterateSigned d x * sχ (z - x)

private lemma iterate_units (d : ℕ) (z : F) :
    iterateSigned (d + 1) z =
      ∑ x : Fˣ, sχ x.val * iterateSigned d x.val * sχ (z - x.val) := by
  simp only [iterateSigned]
  rw [sum_split (K := F)]
  simp

private lemma quad_next (hq : Fintype.card F % 4 = 1) (d : ℕ) :
    ∑ z : Fˣ, sχ z.val * iterateSigned (d + 1) z.val =
      -∑ z : Fˣ, sχ z.val * iterateSigned d z.val := by
  simp only [iterate_units, Finset.mul_sum]
  rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [← mul_neg_one, ← sign_conv hq x, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [Basic.quadraticChar_sub_comm hq x.val z.val]
  ring

omit [Fact (ringChar K ≠ 2)] in
private lemma signed_expansion (hq : q % 4 = 1) (d : ℕ) :
    Expansion (k := K) (fun _ x ↦ iterateSigned d x) := by
  induction d with
  | zero =>
    have hs : Series (⊤ : Subring E) (fun _ ↦ -1) := by
      simpa using Series.term (R := ⊤) (-1 : E) (x := 1) one_ne_zero trivial
    have h := (((Expansion.one (k := K)).shift_mul 0).shift_mul 1).convolution
    refine ((h.scale hs).shift_mul 1).congr ?_
    intro n hn x
    simp only [shift, NecklaceSealing.conv, signAt, map_one, map_zero, sub_zero,
      Basic.quadraticChar_sub_comm (extension_card hq hn) 1 x, iterateSigned, signed,
      LegendreIrred.cubic, Int.cast_sum, mul_one, neg_one_mul]
    congr 2
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [Basic.quadraticChar_sub_comm (extension_card hq hn) x t]
    simp only [map_mul, Int.cast_mul]
    ring
  | succ d ih =>
    refine (ih.shift_mul 0).convolution.congr ?_
    intro n _ x
    simp only [iterateSigned, NecklaceSealing.conv, signAt, shift, map_zero, sub_zero]

private lemma series_quad (hq : q % 4 = 1) (d : ℕ) :
    ∃ s : ℕ → E, Series ⊤ s ∧ s 0 = (-1) ^ d * (-2) ∧
      ∀ n : ℕ, n ≠ 0 → s n = ∑ x : L n, sχ x * iterateSigned d x := by
  induction d with
  | zero =>
    have h := ((Series.trace (fibre K) (R := ⊤) (fun _ _ ↦ trivial)).dilate 2).scale (-1)
    refine ⟨_, h, ?_, fun n hn ↦ ?_⟩
    · rw [mul_zero, pow_zero, LinearMap.trace_one]
      rw [show Module.finrank E (fibre K).carrier = 2 from finrank_stalk_legendreSheaf K 2 _]
      norm_num
    rw [sum_split]
    simp only [iterateSigned, quadraticChar_zero, Int.cast_zero, zero_mul, zero_add, neg_one_mul]
    exact (fibre_traces hq hn).2.symm
  | succ d ih =>
    obtain ⟨s, hs, hz, he⟩ := ih
    refine ⟨_, hs.scale (-1), by rw [hz, pow_succ]; ring, fun n hn ↦ ?_⟩
    rw [he n hn, sum_split, sum_split (fun x : L n ↦ sχ x * iterateSigned (d + 1) x)]
    simp only [quadraticChar_zero, Int.cast_zero, zero_mul, zero_add, neg_one_mul,
      quad_next (extension_card hq hn)]

open scoped Classical in
private lemma series_signed (hq : q % 4 = 1) (d : ℕ) (a : K) (ha : a = 1 ∨ a = -1) :
    ∃ t : ℕ → E, Series ⊤ t ∧ t 0 = (-1) ^ d * (2 * d + if a = 1 then 0 else 2) ∧
      ∀ n : ℕ, n ≠ 0 → t n = iterateSigned d (algebraMap K (L n) a) := by
  classical
  have hx (n : ℕ) (hn : n ≠ 0) : sχ (algebraMap K (L n) a) = 1 := by
    rcases ha with rfl | rfl
    · simp
    rw [map_neg, map_one, Basic.quadraticChar_neg_one_of_card_mod_four (extension_card hq hn),
      Int.cast_one]
  induction d with
  | zero =>
    rcases ha with rfl | rfl
    · exact ⟨_, Series.zero, by simp, fun n _ ↦ by simp [iterateSigned, signed]⟩
    have ht := Series.trace (fibre K) (R := ⊤) (fun _ _ ↦ trivial)
    have h2 : (2 : K) ≠ 0 := Ring.two_ne_zero Fact.out
    have hu : (quadraticChar K 2 : E) ≠ 0 := by
      rcases quadraticChar_dichotomy h2 with h | h <;> simp [h]
    refine ⟨_, mul_series (Series.term 1 hu trivial) ht, ?_, fun n hn ↦ ?_⟩
    · rw [pow_zero, pow_zero, LinearMap.trace_one]
      rw [show Module.finrank E (fibre K).carrier = 2 from finrank_stalk_legendreSheaf K 2 _]
      simp [minus_ne]
    rw [(fibre_traces hq hn).1, iterateSigned, signed, map_neg, map_one, sub_neg_eq_add,
      one_add_one_eq_two, ← map_ofNat (algebraMap K (L n)) 2,
      quadratic_scalar Fact.out, finrank_galoisExtension _ _ hn, Int.cast_pow, one_mul]
  | succ d ih =>
    obtain ⟨t, ht, hz, he⟩ := ih
    obtain ⟨s, hs, hs₀, es⟩ := series_quad hq d
    have hf : Expansion (k := K) (fun _ x ↦ sχ x * iterateSigned d x) := by
      exact ((signed_expansion hq d).shift_mul 0).congr fun _ _ _ ↦ by
        simp only [shift, signAt, map_zero, sub_zero]
    obtain ⟨u, hu, hu₀, eu⟩ := conv_value hf a hs ht es
      (fun n hn ↦ by rw [hx n hn, one_mul, he n hn])
    refine ⟨u, hu, ?_, eu⟩
    rw [hu₀, hs₀, hz, pow_succ, Nat.cast_succ]
    ring

end Iteration

section Fourier

variable {ψ : AddChar K E} {g : ℕ → E} {a b : ℕ → E} {d : ℕ}

open scoped Classical in
private lemma scaled_series (hq : q % 4 = 1) (hg : GaussData ψ g)
    (d : ℕ) (z : K) (hz : z = 1 ∨ z = -1) :
    ∃ t : ℕ → E, Series ⊤ t ∧ t 0 = 2 * d + (if z = 1 then 0 else 2) ∧
      ∀ n : ℕ, n ≠ 0 → t n = g n ^ d * iterateSigned d (algebraMap K (L n) z) := by
  classical
  obtain ⟨s, hs, hs₀, es⟩ := series_signed hq d z hz
  have hu : -g 1 ≠ 0 := neg_ne_zero.mpr (by simpa using hg.ne hq one_ne_zero 1)
  refine ⟨_, mul_series (Series.term ((-1 : E) ^ d) (pow_ne_zero d hu) trivial) hs,
    ?_, fun n hn ↦ ?_⟩
  · rw [pow_zero, mul_one, hs₀, ← mul_assoc, ← mul_pow, neg_mul_neg, one_mul, one_pow, one_mul]
  rw [es n hn, ← pow_mul, mul_comm d n, pow_mul, ← hg.powers, ← mul_pow,
    neg_mul_neg, one_mul]

private lemma Controlled.series {p : ℕ} {w : ℝ} (ha : Controlled p ι w a) : Series ⊤ a := by
  obtain ⟨A, _, ea⟩ := ha
  exact (funext ea).symm ▸ (Series.trace A (R := ⊤) (fun _ _ ↦ trivial))

private lemma rank_gap (hq : q % 4 = 1) (hg : GaussData ψ g)
    (B : WeilSheaf K 2 (affineLine K)) (c : E)
    (ha : Series ⊤ a) (hb : Series ⊤ b)
    (hf : ∀ n, n ≠ 0 → ∀ x : (L n)ˣ, sχ x.val = 1 →
      c * B.affineLineTraceFunction n x.val =
        g n ^ d * iterateSigned d x.val - a n - b n) :
    c * rationalStalkRank B (-1) = c * rationalStalkRank B 1 + 2 := by
  classical
  have h (z : K) (hz : z = 1 ∨ z = -1) :
      c * (rationalStalkRank B z : E) = 2 * d + (if z = 1 then 0 else 2) - a 0 - b 0 := by
    obtain ⟨t, ht, ht₀, et⟩ := scaled_series hq hg d z hz
    have he := ((rational_series B z).scale c).eq_zero ((ht.sub ha).sub hb) (by
      intro n hn
      have hzn : z ≠ 0 := by rcases hz with rfl | rfl <;> simp
      have hχ : sχ (algebraMap K (L n) z) = 1 := by
        rcases hz with rfl | rfl
        · simp
        rw [map_neg, map_one, Basic.quadraticChar_neg_one_of_card_mod_four (extension_card hq hn),
          Int.cast_one]
      let x := Units.mk0 (algebraMap K (L n) z) (map_ne_zero_of_mem_nonZeroDivisors _
        (algebraMap K (L n)).injective (mem_nonZeroDivisors_iff_ne_zero.mpr hzn))
      rw [et n hn]
      exact hf n hn x hχ)
    rw [rational_zero, ht₀] at he
    exact he
  rw [h (-1) (.inr rfl), h 1 (.inl rfl), ite_eq_right minus_ne, ite_eq_left rfl]
  ring

omit [Fact (ringChar K ≠ 2)] in
private lemma signed_step [DecidableEq K] (hq : q % 4 = 1) (d : ℕ) (g a b : E) (f : K → E)
    (hf : ∀ x : Kˣ, f x.val = sχ x.val *
      (g ^ d * iterateSigned d x.val - a - b * sχ x.val)) (z : Kˣ) :
    g ^ (d + 1) * iterateSigned (d + 1) z.val =
      g * (∑ t, f t * sχ (z.val - t)) - g * a - g * (b + f 0) * sχ z.val := by
  have hs : ∑ x : Kˣ, sχ (z.val - x.val) = -sχ z.val := by
    have he : ∑ t, sχ (z.val - t) = 0 := by
      rw [← Int.cast_sum, show ∑ t, quadraticChar K (z.val - t) = ∑ t, quadraticChar K t
          from Equiv.sum_comp (Equiv.subLeft z.val) (quadraticChar K),
        quadraticChar_sum_zero (Basic.ringChar_ne_two_of_card_mod_four hq), Int.cast_zero]
    rw [sum_split, sub_zero] at he
    exact eq_neg_of_add_eq_zero_right he
  have ht (x : Kˣ) : f x.val * sχ (z.val - x.val) =
      g ^ d * (sχ x.val * iterateSigned d x.val * sχ (z.val - x.val)) -
      a * (sχ x.val * sχ (z.val - x.val)) - b * sχ (z.val - x.val) := by
    rw [hf]
    have hh : sχ x.val ^ 2 = 1 := by rw [← Int.cast_pow, quadraticChar_sq_one x.ne_zero]; simp
    linear_combination -b * sχ (z.val - x.val) * hh
  rw [sum_split, sub_zero, iterate_units]
  simp only [ht, Finset.sum_sub_distrib, ← Finset.mul_sum, hs, sign_conv hq]
  ring

private lemma signed_fourier_step (hq : q % 4 = 1) (hg : GaussData ψ g)
    {B Q R : LisseOnDenseOpen K 2} (hp : B.IsFourierPartner ψ Q)
    {n : ℕ} (hn : n ≠ 0) (hr : ∀ t : (L n)ˣ, lineTr R n t.val = sχ t.val * lineTr Q n t.val)
    (d : ℕ) (a b : E) (hf : ∀ x : (L n)ˣ, lineTr B n x.val = sχ x.val *
      (g n ^ d * iterateSigned d x.val - a - b * sχ x.val))
    (z : (L n)ˣ) :
    g n ^ (d + 1) * iterateSigned (d + 1) z.val =
      -FiniteField.fourierTransform ψ⁻¹ (lineTr R n) z.val + (lineTr R n 0 - g n * a) +
        (-g n * (b + lineTr B n 0)) * sχ z.val := by
  let f := fun t ↦ sχ t * FiniteField.fourierTransform ψ (lineTr B n) t
  have he : FiniteField.fourierTransform ψ⁻¹ (lineTr R n) z.val =
      lineTr R n 0 - FiniteField.fourierTransform ψ⁻¹ f z.val := by
    have ht (x : (L n)ˣ) : lineTr R n x.val = -f x.val := by
      rw [hr]
      unfold f lineTr
      rw [KatzMC.affineLineTraceFunction_fourierPartner hp hn, mul_neg]
    have h0 : f 0 = 0 := by simp [f]
    unfold FiniteField.fourierTransform
    rw [sum_split, sum_split (fun t ↦ f t * ψ⁻¹ (Algebra.trace K (L n) (t * z.val)))]
    simp only [ht, h0, zero_mul, map_zero, AddChar.map_zero_eq_one, mul_one, zero_add, neg_mul,
      Finset.sum_neg_distrib, sub_eq_add_neg]
  rw [signed_step (extension_card hq hn) d (g n) a b _ hf, he]
  unfold f
  rw [fourierTransform_mul_quadraticChar_fourierTransform_galoisExtension Fact.out,
    ← hg.eqn n hn]
  ring

private lemma inverse_signed (hq : q % 4 = 1) (hg : GaussData ψ g)
    {R : LisseOnDenseOpen K 2} (hi : R.sheaf.IsGeometricallyIrreducible)
    (ha : Series ⊤ a) (hb : Series ⊤ b)
    (hf : ∀ n, n ≠ 0 → ∀ x : (L n)ˣ, g n ^ d * iterateSigned d x.val =
      -FiniteField.fourierTransform ψ⁻¹ (lineTr R n) x.val + a n + b n * sχ x.val) :
    ∃ W, R.IsFourierPartner ψ⁻¹ W := by
  classical
  have hn := inv_ne_one.mpr hg.nontrivial
  rcases exists_fourierPartner_or_punctual hn
    (isIrreducibleLisse_of_geometricallyIrreducible hi) with h | ⟨G, hG, ⟨e⟩⟩
  · exact h
  have hr := (punctual_rank G hG hg.nontrivial e).trans_le (rank_punctual hn hi G hG e)
  have hs := rank_gap hq hg G (-1) ha hb (d := d) (by
    intro n hn' x hx
    have h : (toComplex.obj G).affineLineTraceFunction n x.val =
        -FiniteField.fourierTransform ψ⁻¹ (R.middleExtension.affineLineTraceFunction n) x.val :=
      (WeilComplex.traceFunction_congr e.symm n _).trans
        (WeilComplex.traceFunction_fourierTransform ψ⁻¹ R.middleExtension hn' x.val)
    rw [KatzMC.affineLineTraceFunction_middleExtension, FiniteField.fourierTransform_neg,
      neg_neg] at h
    have he := (WeilComplex.traceFunction_toComplex G n _).symm.trans h
    rw [hf n hn' x, hx, mul_one, neg_one_mul, affineLineTraceFunction, he]
    unfold lineTr
    ring)
  rw [point_rank, point_rank, neg_one_mul, neg_one_mul] at hs
  have he : Module.finrank E (G.stalk (linePoint 1)).carrier =
      Module.finrank E (G.stalk (linePoint (-1))).carrier + 2 := by
    apply Nat.cast_injective (R := E)
    push_cast
    linear_combination hs
  have h1 : Nontrivial (G.stalk (linePoint 1)).carrier :=
    Module.finrank_pos_iff.mp (show 0 < Module.finrank E (G.stalk (linePoint 1)).carrier by omega)
  have ht := Finset.single_le_sum
    (f := fun x ↦ (affineLine K ↘ Spec (.of K)).degreeOver x.val *
      Module.finrank E (G.stalk x).carrier)
    (fun _ _ ↦ Nat.zero_le _) (hG.mem_toFinset.mpr
      (show linePoint 1 ∈ G.support from h1))
  have hd := Nat.eq_one_of_dvd_one (degreeOver_finitePointOfFieldPoint_dvd
    ((AffineSpace.fieldPointsEquiv K (L 1)).symm (algebraMap K (L 1) 1)))
  change (affineLine K ↘ Spec (.of K)).degreeOver (linePoint 1).val = 1 at hd
  rw [hd, one_mul] at ht
  have := ht.trans hr
  omega

private lemma decompose_signed (hq : q % 4 = 1) (hg : GaussData ψ g) (d : ℕ) :
    ∃ (P : LisseOnDenseOpen K 2) (a b : ℕ → E), P.sheaf.IsGeometricallyIrreducible ∧
      P.sheaf.IsPunctuallyPureOfWeight ι (1 + 2 * d) ∧
      Controlled q ι (2 * d) a ∧ Controlled q ι (2 * d) b ∧
      ∀ n, n ≠ 0 → ∀ x : (L n)ˣ, g n ^ d * iterateSigned d x.val =
        lineTr P n x.val + a n + b n * sχ x.val := by
  induction d with
  | zero =>
    obtain ⟨P, hi, hw, ht⟩ := exists_twist_nonzero ι (doubleTwist K)
      double_geometric (double_pure ι)
    have hz : Controlled q ι 0 (fun _ ↦ 0) := Controlled.zero ι
    rw [Nat.cast_zero, mul_zero, add_zero]
    refine ⟨P, _, _, hi, hw, hz, hz, ?_⟩
    intro n hn x
    rw [lineTr, ht n hn x, show (doubleTwist K).directImage.affineLineTraceFunction n x.val =
      _ from clean_double ι hq hg.nontrivial hn x,
      ← mul_assoc, ← sq, ← Int.cast_pow, quadraticChar_sq_one x.ne_zero]
    simp [iterateSigned]
  | succ d ih =>
    obtain ⟨P, a, b, hi, hw, ha, hb, e⟩ := ih
    obtain ⟨B, hiB, hwB, hB⟩ := exists_twist_nonzero ι P hi hw
    have hf (n : ℕ) (hn : n ≠ 0) (x : (L n)ˣ) :
        lineTr B n x.val = sχ x.val *
          (g n ^ d * iterateSigned d x.val - a n - b n * sχ x.val) := by
      rw [e n hn]
      exact (hB n hn x).trans (congrArg (_ * ·) (by ring))
    have hs := rank_gap hq hg B.directImage 1 (ha.series ι) (hb.series ι) (d := d) (by
      intro n hn x hx
      simpa only [hx, mul_one, one_mul, lineTr] using hf n hn x)
    rw [one_mul, one_mul, point_rank, point_rank] at hs
    have hr : lineRank B (-1) = lineRank B 1 + 2 := by
      unfold lineRank
      exact_mod_cast hs
    obtain ⟨x, -⟩ := B.sheaf.exists_nontrivial_stalk_of_not_isZero
      (isIrreducibleLisse_of_geometricallyIrreducible hiB).2.1
    have h2 : 2 ≤ Module.finrank E (B.sheaf.stalk x).carrier :=
      (show 2 ≤ lineRank B (-1) by omega).trans
        (finrank_stalk_directImage_le B x (linePoint (-1)))
    obtain ⟨Q, hp, hiQ, hwQ, -⟩ := exists_middleConvolution_of_isFourierNonexceptional
      hg.nontrivial (D := B) hiB
      (isFourierNonexceptional_of_geometricallyIrreducible_of_two_le_finrank
        (D := B) hiB h2 ψ) hwB
    obtain ⟨R, hiR, hwR, hR⟩ := exists_twist_nonzero ι Q hiQ hwQ
    have hB₀ : Controlled q ι (1 + 2 * d) (fun n ↦ lineTr B n 0) := by
      simpa only [map_zero] using controlled_point ι (P := B) hwB 0
    have hR₀ : Controlled q ι (1 + 2 * d + 1) (fun n ↦ lineTr R n 0) := by
      simpa only [map_zero] using controlled_point ι hwR 0
    have ha := ha.raise ι
    have hb := hb.raise ι
    rw [add_comm (2 * (d : ℝ))] at ha hb
    have ha' := hR₀.add ι (ha.gauss ι hq hg)
    have hb' := (hb.add ι hB₀).gauss ι hq hg
    have es (n : ℕ) (hn : n ≠ 0) (z : (L n)ˣ) :=
      signed_fourier_step hq hg hp hn (R := R) (hR n hn) d _ _ (hf n hn) z
    obtain ⟨W, hW⟩ := inverse_signed hq hg hiR (ha'.series ι) (hb'.series ι)
      (d := d + 1) (fun n hn z ↦ by simpa only [sub_eq_add_neg, neg_mul] using es n hn z)
    have hψ := inv_ne_one.mpr hg.nontrivial
    rw [show 2 * (↑(d + 1 : ℕ) : ℝ) = 1 + 2 * d + 1 by push_cast; ring,
      show 1 + (1 + 2 * (d : ℝ) + 1) = 1 + 2 * d + 1 + 1 by ring]
    refine ⟨W, _, _, isGeometricallyIrreducible_fourierPartner hψ hiR hW,
      pure_fourierPartner hψ (isIrreducibleLisse_of_geometricallyIrreducible hiR) hwR hW,
      ha', hb', ?_⟩
    intro n hn z
    rw [es n hn z, ← KatzMC.affineLineTraceFunction_fourierPartner hW hn, sub_eq_add_neg,
      ← neg_mul]

private lemma signed_model (hq : q % 4 = 1) (hg : GaussData ψ g) (d : ℕ) :
    ∃ M : FrobeniusModule.{1} E, M.HasWeightsAtMost ι q (1 + 2 * d) ∧
      Module.finrank E M.carrier = 2 * d ∧
      ∀ n : ℕ, n ≠ 0 → g n ^ d * iterateSigned d (1 : L n) =
        LinearMap.trace E _ (M.frobeniusEnd ^ n) := by
  obtain ⟨P, a, b, _, hw, ha, hb, e⟩ := decompose_signed ι hq hg d
  have hp : Controlled q ι (1 + 2 * d) (fun n ↦ lineTr P n 1) := by
    simpa only [map_one] using controlled_point ι hw 1
  have ha := ha.raise ι
  have hb := hb.raise ι
  rw [add_comm (2 * (d : ℝ))] at ha hb
  obtain ⟨M, hm, em⟩ := (hp.add ι ha).add ι hb
  have he (n : ℕ) (hn : n ≠ 0) :
      g n ^ d * iterateSigned d (1 : L n) = LinearMap.trace E _ (M.frobeniusEnd ^ n) := by
    simpa only [Units.val_one, map_one, Int.cast_one, mul_one, ← em] using e n hn 1
  obtain ⟨t, ht, ht₀, et⟩ := scaled_series hq hg d 1 (.inl rfl)
  have hz := (Series.trace M (R := ⊤) (fun _ _ ↦ trivial)).eq_zero ht (by
    intro n hn
    rw [et n hn, map_one, he n hn])
  rw [pow_zero, LinearMap.trace_one, ht₀, ite_eq_left rfl, add_zero] at hz
  exact ⟨M, hm, by exact_mod_cast hz, he⟩

end Fourier

section Normalization

local notation "a₀" => (halfTwist K 2 ι : E)
local notation "A" => legendreKernel K 2 ι
local notation "J" => jacobiKernel K 2 ι

private lemma trace_signed_extension {n : ℕ} (hn : n ≠ 0) (x : (L n)ˣ) :
    (legendreKernel K 2 ι).extend.traceFunction n (gmPoint K n x) =
      (-(a₀ ^ 2)) ^ n * signed x.val := by
  have := parameter_open K
  have := parameter_qc K
  rw [legendreKernel, Kernel.extend, fromParameter]
  by_cases h : x.val = 1
  · have he : gmPoint K n x ∉ Set.range ((parameterMap K).mapFieldPoints (L n)) := by
      rintro ⟨y, hy⟩
      have hc := congrArg (fun t ↦ (gmPointsEquiv K (L n) t).val) hy
      rw [gmPointsEquiv_val, Scheme.Hom.mapFieldPoints_coe, Scheme.Hom.comp_appTop,
        CommRingCat.comp_apply, parameterMap, gmOfUnit_coord, gmPoint,
        Equiv.apply_symm_apply, h] at hc
      have hu := ((isUnit_parameter_sub_one K).map y.val.appTop.hom).map
        (Scheme.ΓSpecIso (.of (L n))).hom.hom
      rw [map_sub, map_one, map_sub, map_one, hc, sub_self] at hu
      exact hu.ne_zero rfl
    rw [WeilComplex.traceFunction_derivedLowerShriek_of_notMem_range _ _ hn _ he, h]
    simp [signed]
  have hx : ∀ s ∈ punctures K, x.val ≠ algebraMap K (L n) s := by
    simp [punctures, h]
  let e := puncturedAffineLinePointsEquiv K (punctures K) (L n)
  let y := e.symm ⟨x.val, hx⟩
  have hv : (Scheme.ΓSpecIso (.of (L n))).hom.hom
      (y.val.appTop (parameter K)) = x.val :=
    congrArg Subtype.val (e.apply_symm_apply ⟨x.val, hx⟩)
  have he : (parameterMap K).mapFieldPoints (L n) y = gmPoint K n x := by
    apply (gmPointsEquiv K (L n)).injective
    rw [gmPoint, Equiv.apply_symm_apply]
    apply Units.ext
    rw [gmPointsEquiv_val, Scheme.Hom.mapFieldPoints_coe, Scheme.Hom.comp_appTop,
      CommRingCat.comp_apply, parameterMap, gmOfUnit_coord, hv]
  have hv₁ : (quadraticKummerPullback 2 (complementMap K)).traceFunction n y =
      sχ (1 - x.val) := by
    rw [traceFunction_quadraticKummerPullback _ _ hn, gmPointsEquiv_val,
      Scheme.Hom.mapFieldPoints_coe, Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
      complementMap, gmOfUnit_coord, map_sub, map_one, map_sub, map_one, hv]
  rw [← he, WeilComplex.traceFunction_derivedLowerShriek_mapFieldPoints _ _ hn,
    WeilComplex.traceFunction_toComplex, WeilSheaf.traceFunction_constantTwist,
    KatzMC.traceFunction_kummerTwist, hv₁, Units.val_neg, Units.val_pow_eq_pow_val]
  exact congrArg (fun c ↦ (-(a₀ ^ 2)) ^ n * (sχ (1 - x.val) * c))
    (LegendreIrred.rational_traces K 2 hn _ x.ne_zero h).1

private lemma step_raw {n : ℕ} (hn : n ≠ 0) (d : ℕ) (z : (L n)ˣ) :
    (rawProduct K ι 1 0 (↑(d + 1 : ℕ))).traceFunction n (gmPoint K n z) =
      (multConv J (rawProduct K ι 1 0 d)).traceFunction n (gmPoint K n z) := by
  have h (i : ℕ) : phaseKernel K ι (↑i) = J := by simp [phaseKernel]
  have he : phasePower K ι (↑(d + 1 : ℕ)) = multConv J (phasePower K ι d) := by
    simp only [phasePower, h, Int.natAbs_natCast, List.replicate_succ, iteratedMultConv,
      List.foldr_cons]
  change (multConv A (phasePower K ι (↑(d + 1 : ℕ)))).traceFunction n (gmPoint K n z) =
    (multConv J (multConv A (phasePower K ι d))).traceFunction n (gmPoint K n z)
  simp only [he, traceFunction_multConv (k := K) _ _ hn, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
  rw [mul_right_comm z, mul_left_comm]

private lemma trace_raw_signed (hq : q % 4 = 1) {n : ℕ} (hn : n ≠ 0) (d : ℕ)
    (z : (L n)ˣ) :
    (rawProduct K ι 1 0 d).traceFunction n (gmPoint K n z) =
      (-(a₀ ^ 2) * a₀ ^ d) ^ n * iterateSigned d z.val := by
  induction d generalizing z with
  | zero =>
    change (multConv A (unitComplex K 2)).traceFunction n (gmPoint K n z) = _
    rw [traceFunction_multConv _ _ hn]
    simp_rw [traceFunction_unitComplex K hn, mul_ite, mul_one, mul_zero, mul_inv_eq_one]
    rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ _), trace_signed_extension ι hn,
      pow_zero, mul_one, iterateSigned]
  | succ d ih =>
    rw [step_raw ι hn, traceFunction_multConv _ _ hn, iterate_units, Finset.mul_sum]
    symm
    refine Fintype.sum_equiv (Equiv.divLeft z) _ _ fun x ↦ ?_
    rw [traceFunction_jacobiKernel K ι hn, ih, Equiv.divLeft_apply,
      show z * (z / x)⁻¹ = x by rw [← div_eq_mul_inv, div_div_cancel],
      div_eq_mul_inv, Units.val_mul, Units.val_inv_eq_inv_val,
      show 1 - z.val * x.val⁻¹ = (x.val - z.val) * x.val⁻¹ by
        rw [sub_mul, mul_inv_cancel₀ x.ne_zero], map_mul, ← MulChar.inv_apply',
      (quadraticChar_isQuadratic (L n)).inv,
      Basic.quadraticChar_sub_comm (extension_card hq hn) x.val, Int.cast_mul,
      pow_succ a₀ d, ← mul_assoc (-(a₀ ^ 2)), mul_pow (_ * a₀ ^ d)]
    ring

/-- The alternating trace on the identity stalk for one signed factor and
`d` Jacobi factors comes from a single module of dimension exactly `2 * d`. -/
theorem single_legendre_stalk_model (hq : q % 4 = 1) (d : ℕ) :
    ∃ M : FrobeniusModule.{1} E, M.HasWeightsAtMost ι q (-1) ∧
      Module.finrank E M.carrier = 2 * d ∧
      ∀ n : ℕ, (rawProduct K ι 1 0 d).traceFunction n (gmPoint K n 1) =
        (-1 : E) ^ d * LinearMap.trace E _ (M.frobeniusEnd ^ n) := by
  obtain ⟨ψ, hψ⟩ := AddChar.exists_ne_one_of_isAlgClosed K E (by
    rw [ringChar.eq_zero]
    exact (CharP.char_is_prime K (ringChar K)).ne_zero.symm)
  obtain ⟨g, hg⟩ := gauss_data ι hq hψ
  obtain ⟨M, hw, hr, he⟩ := signed_model ι hq hg d
  let c := (-(a₀ ^ 2) * a₀ ^ d) / (-g 1) ^ d
  have hu : -g 1 ≠ 0 := neg_ne_zero.mpr (by simpa using hg.ne hq one_ne_zero 1)
  have hc : c ≠ 0 := div_ne_zero (mul_ne_zero
    (neg_ne_zero.mpr (pow_ne_zero 2 (halfTwist K 2 ι).ne_zero))
    (pow_ne_zero _ (halfTwist K 2 ι).ne_zero)) (pow_ne_zero d hu)
  have hm : (M.rescale c).HasWeightsAtMost ι q (-1) := by
    apply rescale_weight ι hw hc
    rw [show (1 + 2 * (d : ℝ)) / 2 = 1 / 2 + d by ring,
      Real.rpow_add (by positivity : (0 : ℝ) < q), Real.rpow_natCast, neg_div,
      Real.rpow_neg (by positivity : (0 : ℝ) ≤ q), ← Real.sqrt_eq_rpow]
    unfold c
    simp only [map_div₀, map_mul, map_neg, map_pow, norm_div, norm_mul, norm_neg, norm_pow,
      map_halfTwist, gauss_norm ι hq hg, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), inv_pow]
    rw [show (q : ℝ) ^ d = ((Real.sqrt q) ^ d) ^ 2 by
      rw [← pow_mul, mul_comm d, pow_mul, Real.sq_sqrt (by positivity)]]
    have : 0 < Real.sqrt q := by positivity
    field_simp
  have ht (n : ℕ) (hn : n ≠ 0) :
      (rawProduct K ι 1 0 d).traceFunction n (gmPoint K n 1) =
        (-1 : E) ^ d * LinearMap.trace E _ ((M.rescale c).frobeniusEnd ^ n) := by
    rw [trace_raw_signed ι hq hn, Units.val_one, FrobeniusModule.trace_frobeniusEnd_rescale_pow
      _ hc, ← he n hn]
    unfold c
    rw [div_pow, ← pow_mul (-g 1), mul_comm d n, pow_mul (-g 1), ← hg.powers,
      ← neg_one_mul (g n), mul_pow]
    have := hg.ne hq hn d
    field_simp
    rw [mul_assoc, ← mul_pow, neg_one_mul, mul_div_cancel_right₀ _ (pow_ne_zero _ (neg_ne_zero.mpr
      (by simpa using hg.ne hq hn 1)))]
  refine ⟨_, hm, hr, ?_⟩
  obtain ⟨s, hs, _, es⟩ := series_stalk (rawProduct K ι 1 0 d)
  intro n
  by_cases hn : n = 0
  · subst n
    rw [← es]
    exact hs.eq_zero ((Series.trace (M.rescale c) (R := ⊤) (fun _ _ ↦ trivial)).scale
      ((-1 : E) ^ d)) (fun n hn ↦ (es n).trans (ht n hn))
  exact ht n hn

/-- Euler characteristic of the actual identity stalk, without concentration. -/
theorem stalkEuler_rawProduct_first (hq : q % 4 = 1) (d : ℕ) :
    stalkEuler (rawProduct K ι 1 0 d) = (-1) ^ d * (2 * d : ℤ) := by
  obtain ⟨M, _, hr, he⟩ := single_legendre_stalk_model ι hq d
  obtain ⟨s, _, h₀, es⟩ := series_stalk (rawProduct K ι 1 0 d)
  have h := (es 0).trans (he 0)
  rw [h₀, pow_zero, LinearMap.trace_one, hr] at h
  exact_mod_cast h

end Normalization

section Reflection

variable [DecidableEq K]

local notation "χ" => MulChar.ringHomComp (quadraticChar K) (Int.castRingHom ℂ)
local notation "N" => trace ι (Kernel.extend (legendreKernel K 2 ι))
local notation "B" => trace ι (Kernel.extend (quadTwist (legendreKernel K 2 ι)))
local notation "J" => trace ι (Kernel.extend (jacobiKernel K 2 ι))
local notation "P" d:max => jacobiPower K ι d

omit [Fact (ringChar K ≠ 2)] in
private lemma reflect_sum (f g : Kˣ → ℂ)
    (he : ∀ x y : Kˣ, 1 - x.val = y.val → f x = g y) :
    ∑ x, f x = (∑ y, g y) - g 1 + f 1 := by
  rw [← Finset.sum_erase_eq_sub (Finset.mem_univ _),
    ← Finset.sum_erase_add _ f (Finset.mem_univ 1)]
  congr 1
  have h (x : Kˣ) (hx : x ∈ Finset.univ.erase (1 : Kˣ)) : 1 - x.val ≠ 0 :=
    sub_ne_zero.mpr (fun e ↦ (Finset.mem_erase.mp hx).1 (Units.ext e.symm))
  refine Finset.sum_bij (fun x hx ↦ Units.mk0 (1 - x.val) (h x hx)) ?_ ?_ ?_
    (fun x _ ↦ he x _ rfl)
  · intro x hx
    simp only [Finset.mem_erase, Finset.mem_univ, and_true]
    exact fun e ↦ x.ne_zero (by simpa using congrArg Units.val e)
  · intro x hx y hy e
    have h : 1 - x.val = 1 - y.val := congrArg Units.val e
    exact Units.ext (sub_right_injective h)
  intro y hy
  let x := Units.mk0 (1 - y.val) (h y hy)
  have hx : x ∈ Finset.univ.erase (1 : Kˣ) := by
    simp only [Finset.mem_erase, Finset.mem_univ, and_true]
    exact fun e ↦ y.ne_zero (by simpa [x] using congrArg Units.val e)
  exact ⟨x, hx, Units.ext (sub_sub_cancel _ _)⟩

private lemma reflected_N (hq : q % 4 = 1) (x y : Kˣ) (he : 1 - x.val = y.val) :
    N x = (P 2) y⁻¹ := by
  rw [trace_legendreKernel, jacobiPower_two ι hq]
  change _ = (q : ℂ)⁻¹ * cubic (y⁻¹).val
  rw [cubic_inv, ← he, cubic_complement hq]
  ring

omit [DecidableEq K] in
private lemma reflected_B (hq : q % 4 = 1) (x y : Kˣ) (he : 1 - x.val = y.val) :
    B x = B y := by
  classical
  rw [trace_quadTwist, trace_quadTwist, trace_legendreKernel, trace_legendreKernel,
    ← he, cubic_complement hq, sub_sub_cancel]
  ring

omit [Fact (ringChar K ≠ 2)] in
private lemma conv_comm (f g : Kˣ → ℂ) : conv f g = conv g f := by
  funext z
  refine Fintype.sum_equiv (Equiv.divLeft z) _ _ fun x ↦ ?_
  rw [Equiv.divLeft_apply, show z * (z / x)⁻¹ = x by rw [← div_eq_mul_inv, div_div_cancel],
    div_eq_mul_inv, mul_comm]

private lemma reflected_inner (hq : q % 4 = 1) (x y : Kˣ) (he : 1 - x.val = y.val) :
    conv B J x = (P 3) y + χ x.val / (Real.sqrt q : ℂ) / q := by
  rw [jacobiPower, conv_comm J (P 2), conv, conv]
  have h (t u : Kˣ) (ht : 1 - t.val = u.val) :
      B t * J (x * t⁻¹) = (P 2) u * J (y * u⁻¹) := by
    rw [trace_quadTwist, trace_legendreKernel, trace_jacobiKernel, trace_jacobiKernel,
      jacobiPower_two ι hq]
    change _ = (q : ℂ)⁻¹ * cubic u.val * _
    have hu (a b : Kˣ) : 1 - (a * b⁻¹).val = (b.val - a.val) * b.val⁻¹ := by
      rw [Units.val_mul, Units.val_inv_eq_inv_val, sub_mul, mul_inv_cancel₀ b.ne_zero]
    rw [hu, hu, map_mul, map_mul, chi_inv, chi_inv, ← ht, ← he, cubic_complement hq,
      sub_sub_sub_cancel_left, chi_sub hq x.val t.val]
    linear_combination χ (1 - t.val) * cubic t.val * χ (t.val - x.val) /
      ((q : ℂ) * Real.sqrt q) * chi_unit_sq t
  rw [reflect_sum _ _ h, jacobiPower_two_one ι hq, inv_one, mul_one, trace_jacobiKernel,
    ← he, sub_sub_cancel, trace_quadTwist, trace_legendreKernel, Units.val_one,
    sub_self, MulChar.map_zero]
  ring

private lemma reflected_outer (hq : q % 4 = 1) (f g : Kˣ → ℂ) (h : f 1 = 0)
    (he : ∀ x y : Kˣ, 1 - x.val = y.val → f x = g y) :
    ∑ x, f x * conv B J x =
      (∑ y, g y * (P 3) y) - g 1 * (P 3) 1 + mellinTransform f χ / (Real.sqrt q : ℂ) / q := by
  have hs : ∑ x, (f x * conv B J x - χ x.val * f x / (Real.sqrt q : ℂ) / q) =
      (∑ y, g y * (P 3) y) - g 1 * (P 3) 1 := by
    rw [reflect_sum _ (fun y ↦ g y * (P 3) y) (by
      intro x y hy
      rw [reflected_inner ι hq x y hy, he x y hy]
      ring)]
    simp [h]
  rw [Finset.sum_sub_distrib, ← Finset.sum_div, ← Finset.sum_div] at hs
  exact sub_eq_iff_eq_add.mp hs

private lemma pair_trace (hq : q % 4 = 1) :
    (T 1 1 1) 1 = ∑ x, N x * conv B J x ∧
    (T 0 2 1) 1 = ∑ x, B x * conv B J x := by
  have hh : trace ι (phasePower K ι 1) = J := by
    funext x
    rw [trace_phasePower, ite_eq_right (by decide : ¬ (1 : ℤ) < 0), one_mul,
      show (1 : ℤ).natAbs = 1 from rfl, jacobiPower_one]
  have hz : J 1 = 0 := by rw [← jacobiPower_one, jacobiPower_one_one]
  have hi (x : Kˣ) : B x⁻¹ = B x := by
    rw [trace_quadTwist, trace_quadTwist, trace_legendreKernel_inv ι hq,
      Units.val_inv_eq_inv_val, chi_inv]
  simp only [sumTrace, marginalTerms, chebyshev, prepend, negate, List.map_cons,
    List.map_nil, List.nil_append, List.cons_append, List.sum_cons, List.sum_nil, add_zero,
    Int.cast_one, one_mul, Int.cast_neg, trace_multConv, hh, hz, mul_zero]
  constructor
  · refine Fintype.sum_equiv (Equiv.inv _) _ _ fun x ↦ ?_
    rw [Equiv.inv_apply, one_mul, trace_legendreKernel_inv ι hq]
  refine Fintype.sum_equiv (Equiv.inv _) _ _ fun x ↦ ?_
  rw [Equiv.inv_apply, one_mul, hi]

omit [DecidableEq K] in
/-- Two reflections replace the cross term by the fifth phase moment.
Both missing endpoints contribute the same third moment. -/
theorem sumTrace_marginalTerms_cross_one (hq : q % 4 = 1) :
    (T 1 1 1) 1 = trace ι (phasePower K ι 5) 1 +
      2 * trace ι (phasePower K ι 3) 1 / q := by
  classical
  have he : (P 5) = conv (P 2) (P 3) := by
    rw [jacobiPower, jacobiPower, ← conv_assoc]
    congr 2
    rw [jacobiPower_one]
  have hs : ∑ y : Kˣ, (P 2) y⁻¹ * (P 3) y = (P 5) 1 := by
    rw [he, conv_comm, conv]
    exact Finset.sum_congr rfl fun y _ ↦ by rw [one_mul, mul_comm]
  rw [(pair_trace ι hq).1, reflected_outer ι hq N (fun y ↦ (P 2) y⁻¹)
    (by simp [trace_legendreKernel]) (reflected_N ι hq), hs, inv_one,
    jacobiPower_two_one ι hq, mellinTransform_legendreKernel,
    show twistedMellin ι χ = mellinSignedSum K hq χ from
      (mellinSignedSum_eq_traceFunction ι hq χ).symm, ← jacobiPower_three_one ι hq,
    trace_phasePower_one, trace_phasePower_one, show (5 : ℤ).natAbs = 5 from rfl,
    show (3 : ℤ).natAbs = 3 from rfl]
  ring

omit [DecidableEq K] in
/-- With two equal factors only one endpoint contributes. -/
theorem sumTrace_marginalTerms_two_one (hq : q % 4 = 1) :
    (T 2 0 1) 1 = (T 1 0 3) 1 + (T 1 0 1) 1 / q := by
  classical
  have hb (x : Kˣ) : B x⁻¹ = B x := by
    rw [trace_quadTwist, trace_quadTwist, trace_legendreKernel_inv ι hq,
      Units.val_inv_eq_inv_val, chi_inv]
  have hs : ∑ y : Kˣ, B y * (P 3) y = (T 0 1 3) 1 := by
    simp only [sumTrace, marginalTerms, chebyshev, prepend, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero, Int.cast_one, one_mul, trace_multConv]
    refine Fintype.sum_equiv (Equiv.inv _) _ _ fun y ↦ ?_
    rw [Equiv.inv_apply, hb, one_mul, inv_inv, trace_phasePower,
      ite_eq_right (by decide : ¬ (3 : ℤ) < 0), one_mul, show (3 : ℤ).natAbs = 3 from rfl]
  have hz : B 1 = 0 := by simp [trace_quadTwist, trace_legendreKernel]
  have hc : MulChar.IsQuadratic χ := (quadraticChar_isQuadratic K).comp _
  rw [sumTrace_marginalTerms_comm ι hq 2 0, (pair_trace ι hq).2,
    reflected_outer ι hq B B hz (reflected_B ι hq), hz, zero_mul, sub_zero, hs,
    sumTrace_marginalTerms_comm ι hq 0 1, mellinTransform_twistedLegendreKernel,
    ← sq, hc.sq_eq_one, show twistedMellin ι 1 = mellinSignedSum K hq 1 from
      (mellinSignedSum_eq_traceFunction ι hq 1).symm, mellinSignedSum_one_eq hq,
    sumTrace_marginalTerms_one_one ι hq, div_div]
  ring

end Reflection

section Euler

open MvPolynomial

/- At exponent zero one can count the support of each polynomial under the
quadratic sign. Keep the sign and the support together through convolution.
The polynomial takes the inverse of the torus parameter as its first argument,
so convolution replaces this variable by a product. -/

private abbrev TorusFamily (K : Type) [Field K] [Fintype K] :=
  (n : ℕ) → (galoisExtension K n)ˣ → E

private def packet {I : Type} [Fintype I] [DecidableEq I] (p : MvPolynomial (Option I) K)
    (e : ℕ) : TorusFamily K :=
  fun _ z ↦ ∑ v : I → _, sχ (aeval (consPoint z.val⁻¹ v) p) ^ e

private inductive Paired : TorusFamily K → TorusFamily K → Prop
  | atom {I : Type} [Fintype I] [DecidableEq I] (p : MvPolynomial (Option I) K) :
      Paired (packet p 1) (packet p 2)
  | sub {f g u v} : Paired f u → Paired g v →
      Paired (fun n z ↦ f n z - g n z) (fun n z ↦ u n z - v n z)
  | scale {f u} {c : E} : c ≠ 0 → Paired f u →
      Paired (fun n z ↦ c ^ n * f n z) (fun n z ↦ c ^ n * u n z)
  | congr {f g u v} : Paired f u →
      (∀ n, n ≠ 0 → ∀ z, f n z = g n z) → (∀ n, n ≠ 0 → ∀ z, u n z = v n z) → Paired g v

private def liftUnit {k : Type} [Field k] [Finite k] (n : ℕ) (y : kˣ) :
    (galoisExtension k n)ˣ :=
  Units.map (algebraMap k (galoisExtension k n) : k →* galoisExtension k n) y

private lemma paired_at {f u : TorusFamily K} (h : Paired f u) (y : Kˣ) :
    Vanishes (fun n ↦ f n (liftUnit n y) - u n (liftUnit n y)) := by
  induction h with
  | @atom I _ _ p =>
    let b : Option I → MvPolynomial I K := fun i ↦ i.elim (C y.val⁻¹) X
    refine (affine_sign (aeval b p)).congr ?_
    intro n hn
    rw [packet, packet, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    have he : (fun i ↦ aeval w (b i)) = consPoint (liftUnit n y).val⁻¹ w := by
      funext i
      cases i with
      | none =>
        change aeval w (C y.val⁻¹) = (algebraMap K (L n) y.val)⁻¹
        rw [aeval_C, map_inv₀]
      | some i => exact aeval_X _ _
    rw [comp_aeval_apply, he, pow_one]
  | sub _ _ ih ih' => exact (ih.sub ih').congr fun _ _ ↦ by ring
  | scale hc _ ih =>
    exact (ih.mul (Series.term 1 hc trivial)).congr fun _ _ ↦ by rw [one_mul, mul_sub]
  | congr _ hf hu ih => exact ih.congr fun n hn ↦ by rw [hf n hn, hu n hn]

private def rad {R : Type} [CommRing R] (b r : ℕ) (x t : R) :=
  x ^ 2 * x ^ b * (1 - x) * (t * (t - 1) * (t - x)) ^ r

private def row (K : Type) [Field K] [Fintype K] (b r e : ℕ) : TorusFamily K :=
  fun _ x ↦ ∑ t, sχ (rad b r x.val t) ^ e

private def actRow (f g : TorusFamily K) : TorusFamily K :=
  fun n z ↦ ∑ x, f n x * g n (z * x⁻¹)

omit [Fact (ringChar K ≠ 2)] in
private lemma packet_step {I : Type} [Fintype I] [DecidableEq I]
    (p : MvPolynomial (Option I) K) (b r : ℕ) :
    ∃ p' : MvPolynomial (Option (Option (Option I))) K, ∀ e : ℕ, e ≠ 0 →
      packet p' e = actRow (row K b r e) (packet p e) := by
  let x : MvPolynomial (Option (Option (Option I))) K := X (some none)
  let t : MvPolynomial (Option (Option (Option I))) K := X (some (some none))
  let a : Option I → MvPolynomial (Option (Option (Option I))) K :=
    fun i ↦ i.elim (X none * x) (fun j ↦ X (some (some (some j))))
  refine ⟨rad b r x t * aeval a p, fun e he ↦ ?_⟩
  funext n z
  have hv (y s : L n) (w : I → L n) :
      let l := consPoint z.val⁻¹ (consPoint y (consPoint s w))
      aeval l (rad b r x t * aeval a p) =
        rad b r y s * aeval (consPoint (z.val⁻¹ * y) w) p := by
    intro l
    have ha : (fun i ↦ aeval l (a i)) = consPoint (z.val⁻¹ * y) w := by
      funext i
      cases i with
      | none =>
        change aeval l (X none * X (some none)) = _
        rw [map_mul, aeval_X, aeval_X]
        rfl
      | some i => exact aeval_X l (some (some (some i)))
    rw [map_mul, comp_aeval_apply, ha]
    simp only [rad, x, t, map_mul, map_pow, map_sub, map_one, aeval_X]
    rfl
  simp only [packet, actRow, row]
  rw [sum_option, sum_split]
  have hz (s : L n) (w : I → L n) : rad b r (0 : L n) s *
      aeval (consPoint (z.val⁻¹ * 0) w) p = 0 := by simp [rad]
  rw [sum_option]
  simp only [hv, hz, quadraticChar_zero, Int.cast_zero, zero_pow he, Finset.sum_const_zero,
    zero_add]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [sum_option, Finset.sum_mul]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [hv, map_mul, Int.cast_mul, mul_pow, Units.val_mul, Units.val_inv_eq_inv_val,
    mul_inv, inv_inv]

omit [Fact (ringChar K ≠ 2)] in
private lemma paired_step {f u : TorusFamily K} (h : Paired f u) (b r : ℕ) :
    Paired (actRow (row K b r 1) f) (actRow (row K b r 2) u) := by
  induction h with
  | atom p =>
    obtain ⟨p', hp⟩ := packet_step p b r
    rw [← hp 1 one_ne_zero, ← hp 2 (by decide)]
    exact .atom _
  | sub _ _ ih ih' =>
    exact (ih.sub ih').congr (fun _ _ _ ↦ by simp only [actRow, mul_sub, Finset.sum_sub_distrib])
      (fun _ _ _ ↦ by simp only [actRow, mul_sub, Finset.sum_sub_distrib])
  | scale hc _ ih =>
    exact (ih.scale hc).congr
      (fun _ _ _ ↦ by
        simp only [actRow, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ mul_left_comm _ _ _)
      (fun _ _ _ ↦ by
        simp only [actRow, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ mul_left_comm _ _ _)
  | congr _ hf hu ih =>
    exact ih.congr (fun n hn _ ↦ by simp only [actRow, hf n hn])
      (fun n hn _ ↦ by simp only [actRow, hu n hn])

open scoped Classical in
private def off (y : Kˣ) : E := if y = 1 then 0 else 1

/-- The two parameters are the total and the identity values at exponent zero.
Every other rational point has the same value, the identity value minus the total. -/
private def Certified (f : TorusFamily K) (d h : E) : Prop :=
  ∀ y : Kˣ, ∃ (u : TorusFamily K) (a b : ℕ → E), Paired f u ∧ Series ⊤ a ∧ Series ⊤ b ∧
    a 0 = d ∧ b 0 = h - off y * d ∧ ∀ n, n ≠ 0 → a n = ∑ x, u n x ∧ b n = u n (liftUnit n y)

omit [Fact (ringChar K ≠ 2)] in
private lemma cert_congr {f g : TorusFamily K} {d h : E} (hf : Certified f d h)
    (he : ∀ n, n ≠ 0 → ∀ x, f n x = g n x) : Certified g d h := by
  intro y
  obtain ⟨u, a, b, hp, ha⟩ := hf y
  exact ⟨u, a, b, hp.congr he (fun _ _ _ ↦ rfl), ha⟩

omit [Fact (ringChar K ≠ 2)] in
private lemma cert_sub {f g : TorusFamily K} {d h e k : E} (hf : Certified f d h)
    (hg : Certified g e k) : Certified (fun n z ↦ f n z - g n z) (d - e) (h - k) := by
  intro y
  obtain ⟨u, a, b, hp, ha, hb, rfl, h₀, he⟩ := hf y
  obtain ⟨v, a', b', hp', ha', hb', rfl, h₁, he'⟩ := hg y
  refine ⟨_, _, _, hp.sub hp', ha.sub ha', hb.sub hb', rfl, ?_, fun n hn ↦ ?_⟩
  · rw [h₀, h₁]; ring
  rw [Finset.sum_sub_distrib, (he n hn).1, (he n hn).2, (he' n hn).1, (he' n hn).2]
  exact ⟨rfl, rfl⟩

omit [Fact (ringChar K ≠ 2)] in
private lemma cert_neg {f : TorusFamily K} {d h : E} (hf : Certified f d h) :
    Certified (fun n x ↦ -f n x) (-d) (-h) := by
  simpa only [sub_self, zero_sub] using cert_sub (cert_sub hf hf) hf

private def extFn (B : WeilComplex K 2 (gmScheme K)) : TorusFamily K :=
  fun n z ↦ B.traceFunction n (gmPoint K n z)

private lemma cert_unit : Certified (extFn (unitComplex K 2)) 1 1 := by
  let p : MvPolynomial (Option Empty) K := (1 - X none) ^ 2
  have h (n : ℕ) (x : (L n)ˣ) (e : ℕ) (he : e ≠ 0) :
      packet (1 : MvPolynomial (Option Empty) K) e n x - packet p e n x =
        if x = 1 then 1 else 0 := by
    simp only [packet, p, Fintype.sum_unique, map_one, map_pow, map_sub, aeval_X,
      Int.cast_one, one_pow]
    rw [show consPoint x.val⁻¹ (default : Empty → L n) none = x.val⁻¹ from rfl]
    by_cases hx : x = 1
    · simp [hx, he]
    have hx' : 1 ≠ x.val⁻¹ := fun hx' ↦ hx (Units.ext (inv_eq_one.mp hx'.symm))
    rw [quadraticChar_sq_one (sub_ne_zero.mpr hx'), ite_eq_right hx]
    simp
  have hs : Series ⊤ (fun _ ↦ (1 : E)) := by
    simpa using Series.term 1 (R := ⊤) (one_ne_zero : (1 : E) ≠ 0) trivial
  have ht (a : E) : Series ⊤ (fun _ ↦ a) := by
    simpa using hs.scale a
  intro y
  refine ⟨fun n x ↦ if x = 1 then 1 else 0, _, _, ?_, hs, ht _, rfl, rfl, ?_⟩
  · refine ((Paired.atom (1 : MvPolynomial (Option Empty) K)).sub (.atom p)).congr
      ?_ (fun n _ x ↦ h n x 2 (by decide))
    intro n hn x
    rw [extFn, traceFunction_unitComplex K hn, h n x 1 one_ne_zero]
  · intro n _
    have hy : liftUnit n y = 1 ↔ y = 1 := by
      constructor
      · intro h
        apply Units.ext
        apply (algebraMap K (L n)).injective
        rw [Units.val_one, map_one]
        exact congrArg Units.val h
      · rintro rfl
        exact map_one _
    by_cases hx : y = 1
    · subst y; simp [liftUnit, off]
    · simp [hy, off, hx]

omit [Fact (ringChar K ≠ 2)] in
private lemma q_card {n : ℕ} (hn : n ≠ 0) : (Fintype.card (L n) : E) = (q : E) ^ n := by
  rw [← Nat.card_eq_fintype_card, nat_card_galoisExtension K n hn, Nat.card_eq_fintype_card,
    Nat.cast_pow]

omit [Fact (ringChar K ≠ 2)] in
private lemma row_support (b r : ℕ) (hr : r = 0 ∨ r = 1) {n : ℕ} (hn : n ≠ 0)
    (x : (L n)ˣ) :
    row K b r 2 n x = if x = 1 then 0 else (q : E) ^ n - 3 * r := by
  by_cases hx : x = 1
  · simp [hx, row, rad]
  have hx' : (1 : L n) ≠ x.val := fun h ↦ hx (Units.ext h.symm)
  have hu := mul_ne_zero (mul_ne_zero (pow_ne_zero 2 x.ne_zero) (pow_ne_zero b x.ne_zero))
    (sub_ne_zero.mpr hx')
  simp only [ite_eq_right hx, row, rad, map_mul (quadraticChar (L n))
    (x.val ^ 2 * x.val ^ b * (1 - x.val)), ← Int.cast_pow, mul_pow,
    quadraticChar_sq_one hu, one_mul]
  rcases hr with rfl | rfl
  · simp [q_card hn]
  simp only [pow_one, ← Int.cast_sum]
  rw [← q_card hn]
  have hh := congrArg (Int.cast : ℤ → E) (LegendreSymEuler.sum_cubic_sq x hx)
  push_cast at hh ⊢
  simpa [LegendreSymEuler.cubic] using hh

omit [Fact (ringChar K ≠ 2)] in
private lemma support_act (b r : ℕ) (hr : r = 0 ∨ r = 1) (u : TorusFamily K)
    {n : ℕ} (hn : n ≠ 0) (z : (L n)ˣ) :
    actRow (row K b r 2) u n z = ((q : E) ^ n - 3 * r) * ((∑ x, u n x) - u n z) := by
  have h : ∑ x, u n (z * x⁻¹) = ∑ x, u n x :=
    Fintype.sum_equiv (Equiv.divLeft z) _ _ (fun x ↦ by simp [div_eq_mul_inv])
  have he (x : (L n)ˣ) : row K b r 2 n x =
      ((q : E) ^ n - 3 * r) - if x = 1 then ((q : E) ^ n - 3 * r) else 0 := by
    rw [row_support b r hr hn]
    split <;> simp
  simp only [actRow, he, sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, h, ite_mul,
    zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, inv_one, mul_one, mul_sub]

omit [Fact (ringChar K ≠ 2)] in
private lemma cert_step {f : TorusFamily K} {d h c : E} (hf : Certified f d h)
    (hc : c ≠ 0) (b r : ℕ) (hr : r = 0 ∨ r = 1) :
    Certified (fun n z ↦ c ^ n * actRow (row K b r 1) f n z)
      ((3 * r - 1) * d) ((1 - 3 * r) * (d - h)) := by
  intro y
  obtain ⟨u, a, t, hp, ha, ht, rfl, h₀, he⟩ := hf y
  have hq : (q : E) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  have hQ : Series ⊤ (fun n ↦ (q : E) ^ n) := by
    simpa using Series.term 1 (R := ⊤) hq trivial
  have hC : Series ⊤ (fun n ↦ c ^ n) := by
    simpa using Series.term 1 (R := ⊤) hc trivial
  have hS (x : E) : Series ⊤ (fun _ ↦ x) := by
    simpa using Series.term x (R := ⊤) one_ne_zero trivial
  have hs := mul_series hC (hQ.sub (hS (3 * r)))
  refine ⟨_, _, _, (paired_step hp b r).scale hc, mul_series hs
    ((mul_series (hQ.sub (hS 1)) ha).sub ha), mul_series hs (ha.sub ht), ?_, ?_, ?_⟩
  · ring
  · rw [h₀]; ring
  intro n hn
  have hcard : (Fintype.card (L n)ˣ : E) = (q : E) ^ n - 1 := by
    rw [Fintype.card_units, Nat.cast_sub Fintype.card_pos, q_card hn, Nat.cast_one]
  simp only [(he n hn).1, (he n hn).2, support_act b r hr u hn, ← Finset.mul_sum,
    Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard,
    mul_assoc, and_self]

private lemma trace_extension_twist (A : Kernel K 2) {n : ℕ} (hn : n ≠ 0) (x : (L n)ˣ) :
    extFn (quadTwist A).extend n x = sχ x.val * extFn A.extend n x := by
  change ((WeilComplex.derivedLowerShriek K 2 A.inc).obj (WeilSheaf.toComplex.obj
    (KatzMC.kummerTwist A.inc A.sheaf))).traceFunction n (gmPoint K n x) = _
  unfold extFn Kernel.extend
  by_cases hx : gmPoint K n x ∈ Set.range (A.inc.mapFieldPoints (L n))
  · obtain ⟨y, hy⟩ := hx
    rw [← hy, WeilComplex.traceFunction_derivedLowerShriek_mapFieldPoints _ _ hn,
      WeilComplex.traceFunction_derivedLowerShriek_mapFieldPoints _ _ hn,
      WeilComplex.traceFunction_toComplex, WeilComplex.traceFunction_toComplex,
      KatzMC.traceFunction_kummerTwist, quadraticKummerPullback, WeilSheaf.traceFunction_upperStar,
      hy, traceFunction_quadraticKummerSheaf K 2 hn]
  · rw [WeilComplex.traceFunction_derivedLowerShriek_of_notMem_range _ _ hn _ hx,
      WeilComplex.traceFunction_derivedLowerShriek_of_notMem_range _ _ hn _ hx, mul_zero]

omit [Fact (ringChar K ≠ 2)] in
private lemma row_twist (r n : ℕ) (x : (L n)ˣ) :
    row K 1 r 1 n x = sχ x.val * row K 0 r 1 n x := by
  simp only [row, rad, pow_one, pow_zero, mul_one, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  simp only [map_mul, Int.cast_mul]
  ring

local notation "a₀" => (halfTwist K 2 ι : E)

private def Step (A : Kernel K 2) (k : E) : Prop :=
  ∀ ⦃f : TorusFamily K⦄ ⦃d h : E⦄, Certified f d h →
    Certified (actRow (extFn A.extend) f) (-k * d) (k * (d - h))

private lemma step_both (A : Kernel K 2) (r : ℕ) (hr : r = 0 ∨ r = 1)
    (c : E) (hc : c ≠ 0)
    (he : ∀ n, n ≠ 0 → ∀ x, extFn A.extend n x = (-1) ^ r * c ^ n * row K 0 r 1 n x) :
    Step A (1 + r) ∧ Step (quadTwist A) (1 + r) := by
  have aux (B : Kernel K 2) (b : ℕ)
      (hb : ∀ n, n ≠ 0 → ∀ x, extFn B.extend n x = (-1) ^ r * c ^ n * row K b r 1 n x) :
      Step B (1 + r) := by
    intro f d h hf
    have eqn (n : ℕ) (hn : n ≠ 0) (z : (L n)ˣ) :
        actRow (extFn B.extend) f n z = (-1) ^ r * (c ^ n * actRow (row K b r 1) f n z) := by
      simp only [actRow, hb n hn, Finset.mul_sum, mul_assoc]
    have hh := cert_step hf hc b r hr
    rcases hr with rfl | rfl
    · norm_num at hh ⊢
      exact cert_congr hh fun n hn z ↦ by rw [eqn n hn]; simp
    · have hn := cert_neg hh
      norm_num at hn ⊢
      exact cert_congr hn fun n hh z ↦ by rw [eqn n hh]; simp
  refine ⟨aux A 0 he, aux _ 1 fun n hn x ↦ ?_⟩
  rw [trace_extension_twist _ hn, he n hn, row_twist]
  ring

private lemma step_legendre :
    Step (legendreKernel K 2 ι) 2 ∧ Step (quadTwist (legendreKernel K 2 ι)) 2 := by
  rw [show (2 : E) = 1 + (↑(1 : ℕ) : E) by norm_num]
  refine step_both _ 1 (.inr rfl) (-(a₀ ^ 2))
    (neg_ne_zero.mpr (pow_ne_zero _ (Units.ne_zero _))) ?_
  intro n hn x
  have hx : sχ x.val ^ 2 = 1 := by rw [← Int.cast_pow, quadraticChar_sq_one x.ne_zero]; simp
  simp only [extFn, trace_signed_extension ι hn, signed, row, rad, pow_zero, pow_one,
    mul_one, map_mul, map_pow, Int.cast_mul, Int.cast_pow, hx, one_mul, ← Finset.mul_sum,
    LegendreIrred.cubic, Int.cast_sum]
  ring

private lemma step_phase (j : ℤ) : Step (phaseKernel K ι j) 1 := by
  have hq : (q : E) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  have hh := step_both (jacobiKernel K 2 ι) 0 (.inl rfl) (a₀ / q)
    (div_ne_zero (Units.ne_zero _) hq) (by
      intro n hn x
      have hx : sχ x.val ^ 2 = 1 := by
        rw [← Int.cast_pow, quadraticChar_sq_one x.ne_zero]; simp
      simp only [extFn, traceFunction_jacobiKernel K ι hn, row, rad, pow_zero, pow_one,
        mul_one, map_mul, map_pow, Int.cast_mul, Int.cast_pow, hx, one_mul,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul, q_card hn]
      rw [div_pow, ← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero _ hq)])
  simp only [Nat.cast_zero, add_zero] at hh
  unfold phaseKernel
  split
  · exact hh.2
  · exact hh.1

private def extSum (D : Combination K 2) : TorusFamily K :=
  fun n z ↦ (D.map fun d ↦ (d.1 : E) * extFn d.2 n z).sum

private lemma cert_prepend {A : Kernel K 2} (ha : Step A 2)
    {D : Combination K 2} {d h : E} (hf : Certified (extSum D) d h) :
    Certified (extSum (prepend A D)) (-2 * d) (2 * (d - h)) := by
  refine cert_congr (ha hf) ?_
  intro n hn z
  clear hf
  induction D with
  | nil => simp [actRow, extSum, prepend]
  | cons a D ih =>
    change _ = (a.1 : E) * extFn (multConv A a.2) n z + extSum (prepend A D) n z
    rw [← ih]
    simp only [actRow, extSum, List.map_cons, List.sum_cons, mul_add, Finset.sum_add_distrib,
      extFn, traceFunction_multConv (k := K) _ _ hn, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun _ _ ↦ mul_left_comm _ _ _

private lemma cert_diff {B D : Combination K 2} {d h e k : E}
    (hf : Certified (extSum B) d h) (hg : Certified (extSum D) e k) :
    Certified (extSum (B ++ negate D)) (d - e) (h - k) := by
  refine cert_congr (cert_sub hf hg) ?_
  intro n hn z
  clear hg
  simp only [extSum, negate, List.map_append, List.map_map, List.sum_append, Function.comp_def,
    Int.cast_neg, neg_mul, sub_eq_add_neg, add_right_inj]
  induction D with
  | nil => simp
  | cons x D ih => simp [ih, add_comm]

private lemma cert_power (j : ℤ) (i : ℕ) :
    Certified (extFn (iteratedMultConv (List.replicate i (phaseKernel K ι j))
      (unitComplex K 2))) ((-1) ^ i) ((-1) ^ i * (1 - i)) := by
  induction i with
  | zero =>
    simp only [List.replicate_zero, iteratedMultConv, List.foldr_nil, pow_zero,
      Nat.cast_zero, sub_zero, mul_one]
    exact cert_unit
  | succ i ih =>
    have h := step_phase ι j ih
    rw [List.replicate_succ]
    have hh := cert_congr (g := extFn (iteratedMultConv
      (phaseKernel K ι j :: List.replicate i (phaseKernel K ι j)) (unitComplex K 2)))
      h (fun n hn z ↦ (traceFunction_multConv _ _ hn z).symm)
    convert hh using 1 <;> push_cast <;> ring

private lemma cert_cheb {D : Combination K 2} {A : Kernel K 2} (hA : Step A 2)
    (R : ℕ → ℕ) (e : ℕ) (s : E)
    (h₁ : R 1 = 2 * R 0 + 2 * e)
    (h₂ : ∀ m, R (m + 2) + R m = 2 * R (m + 1) + 2 * (m + 2) * e)
    (hD : Certified (extSum D) (s * e) (s * (e - (R 0 : E)))) (i : ℕ) :
    Certified (extSum (chebyshev A D i)) ((-1) ^ i * s * ((i + 1 : E) * e))
      ((-1) ^ i * s * ((i + 1 : E) * e - R i)) := by
  induction i using Nat.twoStepInduction with
  | zero => simpa [chebyshev] using hD
  | one =>
    rw [chebyshev, h₁]
    convert cert_prepend hA hD using 1 <;> push_cast <;> ring
  | more i h k =>
    have he := congrArg (Nat.cast : ℕ → E) (h₂ i)
    push_cast at he
    rw [chebyshev]
    convert cert_diff (cert_prepend hA k) h using 1 <;> push_cast
    · ring
    rw [show (R (i + 2) : E) = _ from eq_sub_of_add_eq he]
    ring

private lemma cert_marginal (m n : ℕ) (j : ℤ) :
    Certified (extSum (marginalTerms K ι m n j))
      ((-1) ^ (m + n + j.natAbs) * ((m + 1 : E) * (n + 1 : E)))
      ((-1) ^ (m + n + j.natAbs) * ((m + 1 : E) * (n + 1 : E) - rankBound m n j)) := by
  have h₀ : Certified (extSum [(1, phasePower K ι j)]) ((-1) ^ j.natAbs * (↑(1 : ℕ) : E))
      ((-1) ^ j.natAbs * ((↑(1 : ℕ) : E) - rankBound 0 0 j)) := by
    have he : extSum [(1, phasePower K ι j)] = extFn (phasePower K ι j) := by
      funext i x
      simp [extSum]
    rw [he]
    simpa [phasePower, rankBound_phase] using cert_power (K := K) ι j j.natAbs
  have hn := cert_cheb (step_legendre ι).2 (fun i ↦ rankBound 0 i j) 1 ((-1) ^ j.natAbs)
    (by simpa using rankBound_firstRight j) (fun i ↦ by simpa using rankBound_stepRight i j)
    h₀ n
  simp only [Nat.cast_one, mul_one] at hn
  have hm := cert_cheb (step_legendre ι).1 (fun i ↦ rankBound i n j) (n + 1)
    ((-1) ^ n * (-1) ^ j.natAbs) (rankBound_firstLeft n j)
    (fun i ↦ rankBound_stepLeft i n j) (by simpa using hn) m
  simpa only [marginalTerms, pow_add, mul_assoc, Nat.cast_add, Nat.cast_one] using hm

/-- Power traces of the virtual combination at the identity. -/
def combinationPowerTrace (D : Combination K 2) (n : ℕ) : E :=
  (D.map fun d ↦ (d.1 : E) * d.2.traceFunction n (gmPoint K n 1)).sum

/-- Euler characteristic of the virtual identity stalk, with integer coefficients. -/
def combinationEuler (D : Combination K 2) : ℤ :=
  (D.map fun d ↦ d.1 * stalkEuler d.2).sum

open CategoryTheory

omit [Fact (ringChar K ≠ 2)] [Fintype K] in
private lemma finitePoint_lift [Finite K] (x : Kˣ) (n : ℕ) :
    finitePointOfFieldPoint (gmPoint K n (liftUnit n x)) =
      finitePointOfFieldPoint (gmBasePoint K x) := by
  let c := (Scheme.ΓSpecIso (.of K)).inv.hom
  let f := gmOfUnit K _ (x.isUnit.map c)
  have : f.IsOver (Spec (.of K)) := by unfold f; infer_instance
  have hp (m : ℕ) : (finitePointOfFieldPoint (gmPoint K m (liftUnit m x))).val =
      f.base (IsLocalRing.closedPoint K) := by
    let y : (Spec (.of K) ↘ Spec (.of K)).fieldPoints (L m) :=
      ⟨Spec.map (CommRingCat.ofHom (algebraMap K (L m))), Category.comp_id _⟩
    have he : f.mapFieldPoints (L m) y = gmPoint K m (liftUnit m x) := by
      apply (gmPointsEquiv K (L m)).injective
      rw [gmPoint, Equiv.apply_symm_apply]
      apply Units.ext
      rw [gmPointsEquiv_val, Scheme.Hom.mapFieldPoints_coe, Scheme.Hom.comp_appTop,
        CommRingCat.comp_apply]
      unfold f
      rw [gmOfUnit_coord]
      dsimp only [y, c]
      rw [← CommRingCat.comp_apply, Scheme.ΓSpecIso_naturality, ← CommRingCat.comp_apply,
        Iso.inv_hom_id_assoc]
      rfl
    rw [← he]
    exact congrArg f.base (Subsingleton.elim (y.val.base (IsLocalRing.closedPoint (L m))) _)
  exact Subtype.ext ((hp n).trans (hp 1).symm)

/-- Euler characteristic of the stalk at an arbitrary rational point. -/
def stalkEulerAt (C : WeilComplex K 2 (gmScheme K)) (x : Kˣ) : ℤ :=
  ∑ᶠ i : ℤ, (i.negOnePow : ℤ) * (Module.finrank E
    (((WeilComplex.homologySheaf i).obj C).stalk (finitePointOfFieldPoint
      (gmBasePoint K x))).carrier : ℤ)

/-- The integral virtual rank function of a combination. -/
def combinationEulerAt (D : Combination K 2) (x : Kˣ) : ℤ :=
  (D.map fun d ↦ d.1 * stalkEulerAt d.2 x).sum

private lemma series_at (C : WeilComplex K 2 (gmScheme K)) (x : Kˣ) :
    Series ⊤ (fun n ↦ extFn C n (liftUnit n x)) ∧
    extFn C 0 (liftUnit 0 x) = (stalkEulerAt C x : E) := by
  obtain ⟨S, hT⟩ := C.exists_finset_isZero_homologySheaf
  let M (i : ℤ) := ((WeilComplex.homologySheaf i).obj C).stalk
    (finitePointOfFieldPoint (gmBasePoint K x))
  let t (i : ℤ) (n : ℕ) := (i.negOnePow : ℤ) •
    LinearMap.trace E _ ((M i).frobeniusEnd ^ n)
  have h (n : ℕ) : extFn C n (liftUnit n x) = ∑ i ∈ S, t i n := by
    rw [extFn, WeilComplex.traceFunction, finsum_eq_sum_of_support_subset _ (s := S)]
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hd := Nat.eq_one_of_dvd_one
        (degreeOver_finitePointOfFieldPoint_dvd (gmBasePoint K x))
      rw [WeilSheaf.traceFunction_eq_trace, finitePoint_lift, hd, Nat.div_one]
    intro i hi
    by_contra hn
    exact hi (by simp only [WeilSheaf.traceFunction_eq_zero_of_isZero _ (hT i hn), smul_zero])
  simp only [h]
  refine ⟨Series.sum S t ?_, ?_⟩
  · intro i
    simp only [t, zsmul_eq_mul]
    exact (Series.trace _ (fun _ _ ↦ trivial)).scale _
  rw [stalkEulerAt, finsum_eq_sum_of_support_subset _ (s := S)]
  · simp [t, LinearMap.trace_one, zsmul_eq_mul, M]
  intro i hi
  by_contra hn
  have : Subsingleton (M i).carrier :=
    WeilSheaf.subsingleton_stalk_of_isZero (hT i hn) _
  exact hi (by simp only [Module.finrank_zero_of_subsingleton, Nat.cast_zero, mul_zero])

private lemma extSum_series (D : Combination K 2) (x : Kˣ) :
    Series ⊤ (fun n ↦ extSum D n (liftUnit n x)) ∧
    extSum D 0 (liftUnit 0 x) = (combinationEulerAt D x : E) := by
  induction D with
  | nil => exact ⟨Series.zero, by simp [combinationEulerAt, extSum]⟩
  | cons d D ih =>
    obtain ⟨hs, h₀⟩ := series_at d.2 x
    refine ⟨(hs.scale d.1).add ih.1, ?_⟩
    change (d.1 : E) * extFn d.2 0 (liftUnit 0 x) + extSum D 0 (liftUnit 0 x) = _
    rw [h₀, ih.2]
    simp [combinationEulerAt]

private lemma combination_series (D : Combination K 2) :
    Series ⊤ (combinationPowerTrace D) ∧
    combinationPowerTrace D 0 = (combinationEuler D : E) := by
  have h := extSum_series D 1
  have h1 (n : ℕ) : liftUnit (k := K) n 1 = 1 := map_one _
  simp only [h1] at h
  exact h

/-- The alternating dimension is exactly the difference of the two terms
in the rank calculation. The sign includes the shifts of all kernels. -/
theorem combinationEuler_marginalTerms (m n : ℕ) (j : ℤ) :
    combinationEuler (marginalTerms K ι m n j) =
      (-1 : ℤ) ^ (m + n + j.natAbs) * ((m + 1 : ℤ) * (n + 1 : ℤ) - rankBound m n j) := by
  obtain ⟨u, a, b, hp, _, hb, _, h₀, he⟩ := cert_marginal (K := K) ι m n j 1
  obtain ⟨g, hg, h₁, hf⟩ := paired_at hp 1
  have h1 (n : ℕ) : liftUnit (k := K) n 1 = 1 := map_one _
  simp only [off, ite_true, zero_mul, sub_zero] at h₀
  obtain ⟨hs, hz⟩ := combination_series (marginalTerms K ι m n j)
  have h := hs.eq_zero (hg.add hb) (fun n hn ↦ by
    rw [hf n hn, (he n hn).2, sub_add_cancel, h1]
    rfl)
  rw [hz, h₁, zero_add, h₀] at h
  exact_mod_cast h

/-- At every rational point away from the identity, the virtual rank equals
the integral solution of the rank recurrence, up to the cohomological sign. -/
theorem combinationEulerAt_marginalTerms_of_ne_one (m n : ℕ) (j : ℤ) {x : Kˣ} (hx : x ≠ 1) :
    combinationEulerAt (marginalTerms K ι m n j) x =
      (-1 : ℤ) ^ (m + n + j.natAbs + 1) * rankBound m n j := by
  obtain ⟨u, a, b, hp, _, hb, _, h₀, he⟩ := cert_marginal (K := K) ι m n j x
  obtain ⟨g, hg, h₁, hf⟩ := paired_at hp x
  obtain ⟨hs, hz⟩ := extSum_series (marginalTerms K ι m n j) x
  have h := hs.eq_zero (hg.add hb) (fun n hn ↦ by
    rw [hf n hn, (he n hn).2, sub_add_cancel])
  rw [hz, h₁, zero_add, h₀, off, ite_eq_right hx] at h
  apply (Int.cast_injective (α := E))
  rw [h]
  push_cast
  ring

end Euler

section Primitive

local notation "D" m:max n:max => ((m + 1 : ℝ) * (n + 1 : ℝ))

/-- An identity for positive powers, allowing corrections with both signs.
The modules need not split off inside the original complex. -/
def VirtualMiddleTrace (K : Type) [Field K] [Fintype K] [Fact (ringChar K ≠ 2)]
    (ι : E →+* ℂ) (m n : ℕ) (j : ℤ) (M A B : FrobeniusModule.{1} E) : Prop :=
  ∀ i : ℕ, i ≠ 0 → combinationPowerTrace (marginalTerms K ι m n j) i =
    (-1 : E) ^ (m + n + j.natAbs + 1) *
      (LinearMap.trace E _ (M.frobeniusEnd ^ i) +
       LinearMap.trace E _ (A.frobeniusEnd ^ i) -
       LinearMap.trace E _ (B.frobeniusEnd ^ i))

variable {m n : ℕ} {j : ℤ} {M A B : FrobeniusModule.{1} E}

/-- The excess dimension of the positive part is determined by the opposite
part. This uses no purity or concentration hypothesis. -/
theorem VirtualMiddleTrace.finrank (h : VirtualMiddleTrace K ι m n j M A B) :
    Module.finrank E M.carrier + Module.finrank E A.carrier + (m + 1) * (n + 1) =
      rankBound m n j + Module.finrank E B.carrier := by
  obtain ⟨hs, he⟩ := combination_series (marginalTerms K ι m n j)
  have ht (V : FrobeniusModule.{1} E) := Series.trace V (R := ⊤) (fun _ _ ↦ trivial)
  have hz := hs.eq_zero ((((ht M).add (ht A)).sub (ht B)).scale
    ((-1 : E) ^ (m + n + j.natAbs + 1))) h
  rw [he, combinationEuler_marginalTerms, pow_zero, pow_zero, pow_zero,
    LinearMap.trace_one, LinearMap.trace_one, LinearMap.trace_one] at hz
  push_cast at hz
  rw [pow_succ, mul_assoc] at hz
  have hh := mul_left_cancel₀ (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) hz
  apply (Nat.cast_injective (R := E))
  push_cast
  linear_combination hh

/-- In particular, an opposite part with at most the dimension of the
positive correction plus the Euler drop costs no rank. -/
theorem VirtualMiddleTrace.rank (h : VirtualMiddleTrace K ι m n j M A B)
    (hb : Module.finrank E B.carrier ≤ Module.finrank E A.carrier + (m + 1) * (n + 1)) :
    Module.finrank E M.carrier ≤ rankBound m n j := by
  have := h.finrank ι
  omega

private lemma map_combinationPowerTrace (c : Combination K 2) :
    ι (combinationPowerTrace c 1) = sumTrace ι c 1 := by
  induction c with
  | nil => simp [combinationPowerTrace, sumTrace]
  | cons a c ih =>
    change ι (a.1 * a.2.traceFunction 1 (gmPoint K 1 1) + combinationPowerTrace c 1) =
      a.1 * trace ι a.2 1 + sumTrace ι c 1
    rw [map_add, map_mul, map_intCast, ih, trace, gmBasePoint, map_one]

private lemma correction_bound {C : ℝ} (h : VirtualMiddleTrace K ι m n j M A B)
    (ha : A.HasWeightsAtMost ι q (-2)) (hb : B.HasWeightsAtMost ι q (-2))
    (hr : (Module.finrank E A.carrier : ℝ) + Module.finrank E B.carrier ≤
      C * D m n * Real.sqrt q) :
    ‖(T m n j) 1 - (-1 : ℂ) ^ (m + n + j.natAbs + 1) *
      ι (LinearMap.trace E _ M.frobeniusEnd)‖ ≤ C * D m n / Real.sqrt q := by
  have ht (V : FrobeniusModule.{1} E) (hw : V.HasWeightsAtMost ι q (-2)) :
      ‖ι (LinearMap.trace E _ V.frobeniusEnd)‖ ≤ (Module.finrank E V.carrier : ℝ) / q := by
    have hv := hw.norm_map_trace_frobeniusEnd_pow_le 1
    rw [pow_one, pow_one, show (-2 : ℝ) / 2 = -1 by norm_num, Real.rpow_neg_one,
      ← div_eq_mul_inv] at hv
    exact hv
  rw [← map_combinationPowerTrace, h 1 one_ne_zero, pow_one, pow_one, pow_one,
    map_mul, map_pow, map_neg, map_one, map_sub, map_add, ← mul_sub, norm_mul,
    norm_pow, norm_neg, norm_one, one_pow, one_mul, sub_right_comm, add_sub_cancel_left]
  refine (norm_sub_le _ _).trans ((add_le_add (ht A ha) (ht B hb)).trans ?_)
  rw [← add_div]
  refine (div_le_div_of_nonneg_right hr (by positivity)).trans_eq ?_
  rw [div_eq_div_iff (by positivity) (by positivity), mul_assoc, Real.mul_self_sqrt
    (by positivity)]

/-- Given the primitive subquotient and lower-weight corrections, the
virtual computation supplies the rank, and the weights supply the error. -/
def MiddleWithError.of_virtualMiddleTrace {C : ℝ} (P : MiddlePiece (rawMiddle K ι m n j))
    (h : VirtualMiddleTrace K ι m n j P.piece A B)
    (ha : A.HasWeightsAtMost ι q (-2)) (hb : B.HasWeightsAtMost ι q (-2))
    (hd : Module.finrank E B.carrier ≤ Module.finrank E A.carrier + (m + 1) * (n + 1))
    (hr : (Module.finrank E A.carrier : ℝ) + Module.finrank E B.carrier ≤
      C * D m n * Real.sqrt q) : MiddleWithError K ι C m n j where
  middle := P
  rank := h.rank ι hd
  sign := (-1) ^ (m + n + j.natAbs + 1)
  unit := by simp
  error := by exact correction_bound ι h ha hb hr

end Primitive

section Comparison

/-- Linear data of the contractions and of the comparison from compact
support to ordinary cohomology. The target of the first map may collect
all contractions into a single direct sum. -/
structure MiddleComparison (V : FrobeniusModule.{1} E) where
  lower : FrobeniusModule.{1} E
  ordinary : FrobeniusModule.{1} E
  contract : V.carrier →ₗ[E] lower.carrier
  compare : V.carrier →ₗ[E] ordinary.carrier
  contract_comm : ∀ x, contract (V.frobenius x) = lower.frobenius (contract x)
  compare_comm : ∀ x, compare (V.frobenius x) = ordinary.frobenius (compare x)

namespace MiddleComparison

variable {V : FrobeniusModule.{1} E} (P : MiddleComparison V)

/-- Take the image of the simultaneous kernel under comparison.
Frobenius is invertible on each stable space by finite dimensionality. -/
def primitive : MiddlePiece V := by
  let U := LinearMap.ker P.contract
  let f := P.compare.domRestrict U
  have hU : ∀ x ∈ U, V.frobeniusEnd x ∈ U := by
    intro x hx
    exact LinearMap.mem_ker.mpr
      ((P.contract_comm x).trans (by rw [LinearMap.mem_ker.mp hx, map_zero]))
  have hW : ∀ y ∈ f.range, P.ordinary.frobeniusEnd y ∈ f.range := by
    rintro _ ⟨x, rfl⟩
    exact ⟨⟨_, hU _ x.property⟩, P.compare_comm x.val⟩
  let S : FrobeniusModule.{1} E := {
    carrier := U
    frobenius := LinearEquiv.ofInjectiveEndo (V.frobeniusEnd.restrict hU)
      (fun _ _ h ↦ Subtype.ext (V.frobenius.injective (congrArg Subtype.val h))) }
  let W : FrobeniusModule.{1} E := {
    carrier := f.range
    frobenius := LinearEquiv.ofInjectiveEndo (P.ordinary.frobeniusEnd.restrict hW)
      (fun _ _ h ↦ Subtype.ext (P.ordinary.frobenius.injective (congrArg Subtype.val h))) }
  refine ⟨S, W, U.subtype, f.rangeRestrict, fun _ ↦ rfl, ?_, Subtype.val_injective, ?_⟩
  · exact fun x ↦ Subtype.ext (P.compare_comm x.val)
  · rintro ⟨_, x, rfl⟩
    exact ⟨x, rfl⟩

/-- Rank loss through contraction and through the comparison kernel is additive. -/
theorem finrank_primitive :
    Module.finrank E P.primitive.piece.carrier +
      Module.finrank E (P.compare.domRestrict P.contract.ker).ker +
      Module.finrank E P.contract.range = Module.finrank E V.carrier := by
  change Module.finrank E (P.compare.domRestrict P.contract.ker).range + _ + _ = _
  rw [LinearMap.finrank_range_add_finrank_ker, add_comm,
    LinearMap.finrank_range_add_finrank_ker]

end MiddleComparison

variable {m n : ℕ} {j : ℤ}
local notation "D" m:max n:max => ((m + 1 : ℝ) * (n + 1 : ℝ))

/-- The four exceptional characters can instead be removed on the Mellin side.
The two discarded ranks replace an a priori bound on the primitive piece. -/
def MiddleWithError.of_comparison [DecidableEq K] {C : ℝ} (hq : q % 4 = 1)
    (P : MiddleComparison (rawMiddle K ι m n j))
    (hr : Module.finrank E (rawMiddle K ι m n j).carrier ≤ rankBound m n j +
      Module.finrank E (P.compare.domRestrict P.contract.ker).ker +
      Module.finrank E P.contract.range)
    (s : ℂ) (hs : ‖s‖ = 1) (f : Kˣ → ℂ)
    (he : ∀ η : MulChar K ℂ, η ^ 4 ≠ 1 →
      mellinTransform (T m n j) η = mellinTransform f η)
    (hb : ∀ η : MulChar K ℂ, η ^ 4 = 1 →
      ‖mellinTransform (T m n j) η - mellinTransform f η‖ ≤ D m n * Real.sqrt q)
    (hf : ‖f 1 - s * ι (LinearMap.trace E _ P.primitive.piece.frobeniusEnd)‖ ≤
      C * D m n / Real.sqrt q) :
    MiddleWithError K ι (5 + C) m n j :=
  MiddleWithError.of_exceptional ι hq P.primitive
    (by have := P.finrank_primitive; omega) s hs f he hb hf

end Comparison

section BaseChange

variable {i : ℕ}

private lemma ext_convolution [Fact (ringChar (L i) ≠ 2)]
    (hn : i ≠ 0)
    (A : Kernel K 2) (A' : Kernel (L i) 2)
    (B : WeilComplex K 2 (gmScheme K)) (B' : WeilComplex (L i) 2 (gmScheme (L i)))
    {s t : ℂ}
    (ha : ∀ x, ι (extFn A.extend i x) = s * trace ι A'.extend x)
    (hb : ∀ x, ι (extFn B i x) = t * trace ι B' x) (z : (L i)ˣ) :
    ι (extFn (multConv A B) i z) = s * t * trace ι (multConv A' B') z := by
  rw [trace_multConv, extFn, traceFunction_multConv _ _ hn, map_sum, conv, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [map_mul]
  change ι (extFn A.extend i x) * ι (extFn B i _) = _
  rw [ha, hb]
  ring

private lemma ext_twisted [Fact (ringChar (L i) ≠ 2)]
    (A : Kernel K 2) (A' : Kernel (L i) 2) (hn : i ≠ 0) {s : ℂ}
    (ha : ∀ x, ι (extFn A.extend i x) = s * trace ι A'.extend x) (x : (L i)ˣ) :
    ι (extFn (quadTwist A).extend i x) = s * trace ι (quadTwist A').extend x := by
  rw [trace_extension_twist _ hn, map_mul, ha, trace_quadTwist,
    MulChar.ringHomComp_apply, eq_intCast, map_intCast, mul_left_comm]

omit [Fact (ringChar K ≠ 2)] in
private lemma ext_card (hn : i ≠ 0) : Fintype.card (L i) = q ^ i := by
  rw [← Nat.card_eq_fintype_card, nat_card_galoisExtension K i hn, Nat.card_eq_fintype_card]

private lemma ext_legendre [Fact (ringChar (L i) ≠ 2)]
    (hn : i ≠ 0) (x : (L i)ˣ) :
    ι (extFn (legendreKernel K 2 ι).extend i x) =
      (-1) ^ (i + 1) * trace ι (legendreKernel (L i) 2 ι).extend x := by
  rw [extFn, trace_signed_extension ι hn, signed, trace_legendreKernel, map_mul, map_pow,
    map_neg, map_pow, map_halfTwist, inv_pow, sqrt_sq, map_mul, map_intCast, map_neg,
    map_intCast, ext_card hn, Nat.cast_pow]
  simp only [LegendreIrred.cubic, cubic, Int.cast_sum, MulChar.ringHomComp_apply, eq_intCast]
  rw [← neg_one_mul ((q : ℂ)⁻¹), mul_pow, inv_pow]
  ring

private lemma ext_phase [Fact (ringChar (L i) ≠ 2)]
    (hn : i ≠ 0) (j : ℤ) (x : (L i)ˣ) :
    ι (extFn (phasePower K ι j) i x) = trace ι (phasePower (L i) ι j) x := by
  have ha (y : (L i)ˣ) : ι (extFn (jacobiKernel K 2 ι).extend i y) =
      1 * trace ι (jacobiKernel (L i) 2 ι).extend y := by
    have hsq : Real.sqrt ((q : ℝ) ^ i) = Real.sqrt q ^ i := by
      rw [← Real.sqrt_sq (show 0 ≤ Real.sqrt q ^ i by positivity), ← pow_mul,
        mul_comm i, pow_mul, Real.sq_sqrt (by positivity)]
    rw [extFn, traceFunction_jacobiKernel K ι hn, map_mul, map_pow, map_halfTwist,
      map_intCast, trace_jacobiKernel, ext_card hn, Nat.cast_pow, hsq,
      Complex.ofReal_pow, inv_pow, one_mul, div_eq_inv_mul]
    rfl
  have h (y : (L i)ˣ) : ι (extFn (phaseKernel K ι j).extend i y) =
      1 * trace ι (phaseKernel (L i) ι j).extend y := by
    unfold phaseKernel
    split
    · exact ext_twisted ι _ _ hn ha y
    exact ha y
  unfold phasePower
  generalize j.natAbs = d
  induction d generalizing x with
  | zero =>
    simp [iteratedMultConv, extFn, traceFunction_unitComplex K hn, trace_unitComplex, delta]
  | succ d ih =>
    simp only [List.replicate_succ, iteratedMultConv, List.foldr_cons]
    simpa only [one_mul, iteratedMultConv] using ext_convolution ι hn _ _
      (iteratedMultConv (List.replicate d (phaseKernel K ι j)) (unitComplex K 2))
      (iteratedMultConv (List.replicate d (phaseKernel (L i) ι j)) (unitComplex (L i) 2))
      h (t := 1) (fun x ↦ by rw [ih, one_mul]) x

private def Matches (i : ℕ) [Fact (ringChar (L i) ≠ 2)] (s : ℂ)
    (D : Combination K 2) (D' : Combination (L i) 2) : Prop :=
  List.Forall₂ (fun d e ↦ d.1 = e.1 ∧ ∀ x, ι (extFn d.2 i x) = s * trace ι e.2 x) D D'

private lemma match_prepend [Fact (ringChar (L i) ≠ 2)]
    {A : Kernel K 2} {A' : Kernel (L i) 2}
    {D : Combination K 2} {D' : Combination (L i) 2} {s t : ℂ} (hn : i ≠ 0)
    (ha : ∀ x, ι (extFn A.extend i x) = s * trace ι A'.extend x) (hd : Matches ι i t D D') :
    Matches ι i (s * t) (prepend A D) (prepend A' D') := by
  induction hd with
  | nil => exact .nil
  | cons h _ ih => exact .cons ⟨h.1, ext_convolution ι hn A A' _ _ ha h.2⟩ ih

private lemma match_negate [Fact (ringChar (L i) ≠ 2)]
    {D : Combination K 2} {D' : Combination (L i) 2} {s : ℂ} (h : Matches ι i s D D') :
    Matches ι i s (negate D) (negate D') := by
  induction h with
  | nil => exact .nil
  | cons hh _ ih => exact .cons ⟨congrArg Neg.neg hh.1, hh.2⟩ ih

private lemma match_chebyshev [Fact (ringChar (L i) ≠ 2)]
    {A : Kernel K 2} {A' : Kernel (L i) 2}
    {D : Combination K 2} {D' : Combination (L i) 2} {s t : ℂ} (hn : i ≠ 0)
    (ha : ∀ x, ι (extFn A.extend i x) = s * trace ι A'.extend x) (hs : s ^ 2 = 1)
    (hd : Matches ι i t D D') (m : ℕ) :
    Matches ι i (s ^ m * t) (chebyshev A D m) (chebyshev A' D' m) := by
  induction m using Nat.twoStepInduction with
  | zero => simpa [chebyshev] using hd
  | one => simpa [chebyshev] using match_prepend ι hn ha hd
  | more m h k =>
    rw [chebyshev, chebyshev, pow_add, hs, mul_one]
    have hp := match_prepend ι hn ha k
    rw [← mul_assoc, ← pow_succ', pow_add s m 2, hs, mul_one] at hp
    exact List.rel_append hp (match_negate ι h)

private lemma match_one [Fact (ringChar (L i) ≠ 2)]
    {D : Combination K 2} {D' : Combination (L i) 2} {s : ℂ} (h : Matches ι i s D D') :
    ι (combinationPowerTrace D i) = s * sumTrace ι D' 1 := by
  induction h with
  | nil => simp [combinationPowerTrace, sumTrace]
  | @cons a b d e h _ ih =>
    change ι (a.1 * extFn a.2 i 1 + combinationPowerTrace d i) =
      s * (b.1 * trace ι b.2 1 + sumTrace ι e 1)
    rw [map_add, map_mul, map_intCast, h.1, h.2, ih, mul_add, mul_left_comm]

/-- The constant twist of a Legendre factor contributes a sign in even
extension degrees. All monomials in each Chebyshev polynomial have the
same parity, so the sign factors out of the entire virtual trace. -/
private theorem combinationPowerTrace_extension [Fact (ringChar (L i) ≠ 2)] (hi : i ≠ 0)
    (m n : ℕ) (j : ℤ) :
    ι (combinationPowerTrace (marginalTerms K ι m n j) i) =
      ((-1 : ℂ) ^ (i + 1)) ^ (m + n) * sumTrace ι (marginalTerms (L i) ι m n j) 1 := by
  have hs : ((-1 : ℂ) ^ (i + 1)) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
  have h : Matches ι i 1 [(1, phasePower K ι j)] [(1, phasePower (L i) ι j)] :=
    .cons ⟨rfl, fun x ↦ by rw [ext_phase ι hi, one_mul]⟩ .nil
  have hn := match_chebyshev ι hi (ext_twisted ι _ _ hi (ext_legendre ι hi)) hs h n
  have hm := match_chebyshev ι hi (ext_legendre ι hi) hs hn m
  rw [mul_one, ← pow_add] at hm
  exact match_one ι hm

end BaseChange

section AllDegrees

private def Model (p : ℕ) (ι : E →+* ℂ) (f : ℕ → ℂ) : Prop :=
  ∃ M : FrobeniusModule.{1} E, M.HasWeightsAtMost ι p (-1) ∧
    ∀ i : ℕ, i ≠ 0 → f i = ι (LinearMap.trace E _ (M.frobeniusEnd ^ i))

variable {p : ℕ} {a b : ℕ → ℂ}

private lemma model_eq (ha : Model p ι a) (h : ∀ i, i ≠ 0 → b i = a i) :
    Model p ι b := by
  obtain ⟨M, hw, he⟩ := ha
  exact ⟨M, hw, fun i hi ↦ (h i hi).trans (he i hi)⟩

private lemma model_add (ha : Model p ι a) (hb : Model p ι b) :
    Model p ι (fun i ↦ a i + b i) := by
  obtain ⟨M, hm, em⟩ := ha
  obtain ⟨N, hn, en⟩ := hb
  have h (V : FrobeniusModule.{1} E) (hw : V.HasWeightsAtMost ι p (-1)) :
      Controlled p ι (-1) (fun i ↦ LinearMap.trace E _ (V.frobeniusEnd ^ i)) :=
    ⟨V, hw, fun _ ↦ rfl⟩
  obtain ⟨V, hv, he⟩ := (h M hm).add ι (h N hn)
  exact ⟨V, hv, fun i hi ↦ by dsimp only; rw [← he, map_add, em i hi, en i hi]⟩

private lemma model_scale (ha : Model p ι a) {c : E} (hc : c ≠ 0) (hle : ‖ι c‖ ≤ 1) :
    Model p ι (fun i ↦ ι c ^ i * a i) := by
  obtain ⟨M, hw, he⟩ := ha
  refine ⟨M.rescale c, ?_, fun i hi ↦ ?_⟩
  · intro y hy
    obtain ⟨x, rfl⟩ : ∃ x, y = c * x := ⟨c⁻¹ * y, by field_simp⟩
    rw [map_mul, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hle).trans
      (hw x ((FrobeniusModule.hasEigenvalue_frobeniusEnd_rescale_iff hc x).mp hy))
  dsimp only
  rw [FrobeniusModule.trace_frobeniusEnd_rescale_pow _ hc, map_mul, map_pow, he i hi]

private lemma model_div (hp : 0 < p) (ha : Model p ι a) :
    Model p ι (fun i ↦ a i / (p : ℂ) ^ i) := by
  have hc : (p : E)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr hp.ne')
  refine model_eq ι (model_scale ι ha hc ?_) ?_
  · rw [map_inv₀, map_natCast, norm_inv, Complex.norm_natCast]
    exact inv_le_one_of_one_le₀ (by exact_mod_cast hp)
  intro i _
  rw [map_inv₀, map_natCast, inv_pow, div_eq_inv_mul]

private lemma model_inv (hp : 0 < p) : Model p ι (fun i ↦ 1 / (p : ℂ) ^ i) := by
  have hc : (p : E)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr hp.ne')
  let M := scalarModule _ hc 1
  refine ⟨M, ?_, fun i _ ↦ ?_⟩
  · intro y hy
    obtain ⟨x, hx⟩ := hy.exists_hasEigenvector
    have e : (p : E)⁻¹ = y := by
      apply smul_left_injective E hx.2
      exact Module.End.mem_eigenspace_iff.mp hx.1
    rw [← e, map_inv₀, map_natCast, norm_inv, Complex.norm_natCast, neg_div,
      Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow]
    exact (inv_le_inv₀ (by positivity) (by positivity)).mpr
      (Real.sqrt_le_self_iff.mpr (Or.inr (by exact_mod_cast hp)))
  have he : M.frobeniusEnd = (p : E)⁻¹ • (1 : Module.End E M.carrier) := by
    ext x
    exact LinearEquiv.smulOfNeZero_apply E _ _ hc x
  dsimp only
  rw [he, smul_pow, one_pow, map_smul, LinearMap.trace_one, finrank_scalarModule,
    Nat.cast_one, smul_eq_mul, mul_one, map_pow, map_inv₀, map_natCast, inv_pow, one_div]

private def momentSeq (k : Type) [Field k] [Fintype k] [Fact (ringChar k ≠ 2)]
    (ι : E →+* ℂ) (m n : ℕ) (j : ℤ) (i : ℕ) : ℂ :=
  (-1 : ℂ) ^ (m + n + j.natAbs + 1) *
    ι (combinationPowerTrace (marginalTerms k ι m n j) i)

local notation "Z" m:max n:max j:max => momentSeq K ι m n j

private lemma moment_ext {i : ℕ} [Fact (ringChar (L i) ≠ 2)] (hi : i ≠ 0)
    (m n : ℕ) (j : ℤ) :
    (Z m n j) i = (-1 : ℂ) ^ (m + n + j.natAbs + 1) * (((-1) ^ (i + 1)) ^ (m + n) *
      sumTrace ι (marginalTerms (L i) ι m n j) 1) := by
  rw [momentSeq, combinationPowerTrace_extension ι hi]

private lemma phase_moment {i : ℕ} [Fact (ringChar (L i) ≠ 2)] (hi : i ≠ 0) (j : ℤ) :
    (Z 0 0 j) i = (-1 : ℂ) ^ (j.natAbs + 1) * trace ι (phasePower (L i) ι j) 1 := by
  rw [moment_ext ι hi]
  simp [sumTrace, marginalTerms, chebyshev]

private lemma model_ordered (hq : q % 4 = 1) (m n : ℕ) (j : ℤ)
    (h : Model q ι (Z m n j.natAbs)) :
    Model q ι (Z m n j) ∧ Model q ι (Z n m j) := by
  have hs : Model q ι (Z m n j) := by
    refine model_eq ι h fun i hi ↦ ?_
    have he := extension_card hq hi
    have : Fact (ringChar (L i) ≠ 2) := ⟨Basic.ringChar_ne_two_of_card_mod_four he⟩
    rw [moment_ext ι hi, moment_ext ι hi, Int.natAbs_natCast, Int.natCast_natAbs]
    rcases le_total 0 j with hj | hj
    · rw [abs_of_nonneg hj]
    rw [abs_of_nonpos hj, sumTrace_marginalTerms_neg ι he]
  refine ⟨hs, model_eq ι hs fun i hi ↦ ?_⟩
  have he := extension_card hq hi
  have : Fact (ringChar (L i) ≠ 2) := ⟨Basic.ringChar_ne_two_of_card_mod_four he⟩
  rw [moment_ext ι hi, moment_ext ι hi, add_comm n m, sumTrace_marginalTerms_comm ι he]

private lemma model_phase (hq : q % 4 = 1) (d : ℕ) (hd : d ≠ 0) :
    Model q ι (Z 0 0 d) := by
  cases d with
  | zero => contradiction
  | succ d =>
    obtain ⟨M, hw, _, he⟩ := phase_stalk_model ι hq d
    refine ⟨M, hw, fun i _ ↦ ?_⟩
    simp only [momentSeq, combinationPowerTrace, marginalTerms, chebyshev, List.map_cons,
      List.map_nil, List.sum_cons, List.sum_nil, Int.cast_one, one_mul, add_zero,
      Int.natAbs_natCast, zero_add, he, map_mul, map_pow, map_neg, map_one]
    rw [← mul_assoc, ← pow_add, show d + 1 + 1 + d = 2 * (d + 1) by omega, pow_mul]
    simp

private lemma model_single (hq : q % 4 = 1) (d : ℕ) : Model q ι (Z 1 0 d) := by
  obtain ⟨M, hw, _, he⟩ := single_legendre_stalk_model ι hq d
  refine ⟨M, hw, fun i _ ↦ ?_⟩
  have eqn : combinationPowerTrace (marginalTerms K ι 1 0 d) i =
      (rawProduct K ι 1 0 d).traceFunction i (gmPoint K i 1) := by
    simp [combinationPowerTrace, marginalTerms, chebyshev, prepend, rawProduct,
      iteratedMultConv]
  rw [momentSeq, eqn, he, map_mul, map_pow, map_neg, map_one, Int.natAbs_natCast,
    ← mul_assoc, ← pow_add, show 1 + 0 + d + 1 + d = 2 * (d + 1) by omega, pow_mul]
  simp

private lemma model_two_zero (hq : q % 4 = 1) : Model q ι (Z 2 0 0) := by
  have h := model_inv ι (Fintype.card_pos (α := K))
  have hh := model_div ι Fintype.card_pos h
  refine model_eq ι (model_add ι (model_add ι h h) (model_add ι (model_add ι hh hh) hh))
    fun i hi ↦ ?_
  have he := extension_card hq hi
  have : Fact (ringChar (L i) ≠ 2) := ⟨Basic.ringChar_ne_two_of_card_mod_four he⟩
  rw [moment_ext ι hi, sumTrace_marginalTerms_two ι he, ext_card hi, Nat.cast_pow]
  have hs : ((-1 : ℂ) ^ (i + 1)) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
  norm_num [hs]
  field_simp
  ring

private lemma model_cross_zero (hq : q % 4 = 1) : Model q ι (Z 1 1 0) := by
  have h := model_inv ι (Fintype.card_pos (α := K))
  refine model_eq ι (model_add ι (model_phase ι hq 4 (by decide))
    (model_div ι Fintype.card_pos h)) fun i hi ↦ ?_
  have he := extension_card hq hi
  have : Fact (ringChar (L i) ≠ 2) := ⟨Basic.ringChar_ne_two_of_card_mod_four he⟩
  rw [moment_ext ι hi, sumTrace_marginalTerms_cross ι he, ext_card hi, Nat.cast_pow,
    phase_moment ι hi]
  have hs : ((-1 : ℂ) ^ (i + 1)) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
  norm_num [hs, div_div, sq]
  ring

private lemma model_cross_one (hq : q % 4 = 1) : Model q ι (Z 1 1 1) := by
  have h := model_div ι Fintype.card_pos (model_phase ι hq 3 (by decide))
  refine model_eq ι (model_add ι (model_phase ι hq 5 (by decide)) (model_add ι h h))
    fun i hi ↦ ?_
  have he := extension_card hq hi
  have : Fact (ringChar (L i) ≠ 2) := ⟨Basic.ringChar_ne_two_of_card_mod_four he⟩
  rw [moment_ext ι hi, sumTrace_marginalTerms_cross_one ι he, ext_card hi, Nat.cast_pow,
    phase_moment ι hi, phase_moment ι hi]
  have hs : ((-1 : ℂ) ^ (i + 1)) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
  norm_num [hs]
  ring

private lemma model_two_one (hq : q % 4 = 1) : Model q ι (Z 2 0 1) := by
  have h := model_add ι (model_single ι hq 3)
    (model_div ι Fintype.card_pos (model_single ι hq 1))
  refine model_eq ι (model_scale ι h (c := -1) (by simp) (by simp)) fun i hi ↦ ?_
  have he := extension_card hq hi
  have : Fact (ringChar (L i) ≠ 2) := ⟨Basic.ringChar_ne_two_of_card_mod_four he⟩
  rw [moment_ext ι hi, sumTrace_marginalTerms_two_one ι he, ext_card hi, Nat.cast_pow,
    moment_ext ι hi, moment_ext ι hi]
  have hs : ((-1 : ℂ) ^ (i + 1)) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
  norm_num [hs]
  rw [pow_succ]
  ring_nf
  simp

private lemma model_low (hq : q % 4 = 1) (m n : ℕ) (j : ℤ)
    (hne : m ≠ 0 ∨ n ≠ 0 ∨ j ≠ 0)
    (hl : m + n ≤ 1 ∨ m + n = 2 ∧ j.natAbs ≤ 1) :
    Model q ι (Z m n j) := by
  rcases hl with hl | ⟨hl, hj⟩
  · rcases (by omega : m = 0 ∧ n = 0 ∨ m = 1 ∧ n = 0 ∨ m = 0 ∧ n = 1) with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact (model_ordered ι hq 0 0 j (model_phase ι hq _ (by omega))).1
    · exact (model_ordered ι hq 1 0 j (model_single ι hq _)).1
    exact (model_ordered ι hq 1 0 j (model_single ι hq _)).2
  have h : Model q ι (Z 2 0 j.natAbs) ∧ Model q ι (Z 1 1 j.natAbs) := by
    rcases (by omega : j.natAbs = 0 ∨ j.natAbs = 1) with e | e
    · rw [e, Nat.cast_zero]
      exact ⟨model_two_zero ι hq, model_cross_zero ι hq⟩
    rw [e, Nat.cast_one]
    exact ⟨model_two_one ι hq, model_cross_one ι hq⟩
  rcases (by omega : m = 2 ∧ n = 0 ∨ m = 0 ∧ n = 2 ∨ m = 1 ∧ n = 1) with
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact (model_ordered ι hq 2 0 j h.1).1
  · exact (model_ordered ι hq 2 0 j h.1).2
  exact (model_ordered ι hq 1 1 j h.2).1

/-- On these nontrivial triples, one module gives the alternating trace for
every extension degree. Its dimension is the rank bound minus the Euler drop. -/
theorem mixed_low_stalk_model (hq : q % 4 = 1) (m n : ℕ) (j : ℤ)
    (hne : m ≠ 0 ∨ n ≠ 0 ∨ j ≠ 0)
    (hl : m + n ≤ 1 ∨ m + n = 2 ∧ j.natAbs ≤ 1) :
    ∃ M : FrobeniusModule.{1} E, M.HasWeightsAtMost ι q (-1) ∧
      Module.finrank E M.carrier + (m + 1) * (n + 1) = rankBound m n j ∧
      ∀ i : ℕ, combinationPowerTrace (marginalTerms K ι m n j) i =
        (-1 : E) ^ (m + n + j.natAbs + 1) * LinearMap.trace E _ (M.frobeniusEnd ^ i) := by
  obtain ⟨M, hw, he⟩ := model_low ι hq m n j hne hl
  let r := m + n + j.natAbs + 1
  have ht (i : ℕ) (hi : i ≠ 0) :
      combinationPowerTrace (marginalTerms K ι m n j) i =
        (-1 : E) ^ r * LinearMap.trace E _ (M.frobeniusEnd ^ i) := by
    apply ι.injective
    have eqn := he i hi
    unfold momentSeq at eqn
    rw [map_mul, map_pow, map_neg, map_one, ← eqn]
    change _ = (-1 : ℂ) ^ r * ((-1 : ℂ) ^ r * _)
    rw [← mul_assoc, ← sq, ← pow_mul, mul_comm r, pow_mul]
    simp
  have hu : VirtualMiddleTrace K ι m n j M M M := by
    intro i hi
    rw [add_sub_cancel_right]
    exact ht i hi
  refine ⟨M, hw, by have := hu.finrank ι; omega, fun i ↦ ?_⟩
  by_cases hi : i = 0
  · subst i
    exact (combination_series (marginalTerms K ι m n j)).1.eq_zero
      ((Series.trace M (R := ⊤) (fun _ _ ↦ trivial)).scale ((-1 : E) ^ r)) ht
  exact ht i hi

/-- The alternating trace gives a witness of dimension at most the rank bound
minus the full drop at one. -/
theorem realizesAtOne_mixed_low (hq : q % 4 = 1) (m n : ℕ) (j : ℤ)
    (hne : m ≠ 0 ∨ n ≠ 0 ∨ j ≠ 0)
    (hl : m + n ≤ 1 ∨ m + n = 2 ∧ j.natAbs ≤ 1) :
    RealizesAtOne ι (T m n j) (rankBound m n j - (m + 1) * (n + 1)) := by
  obtain ⟨M, hw, hr, he⟩ := mixed_low_stalk_model ι hq m n j hne hl
  refine ⟨M, hw, by omega, ?_⟩
  rw [← map_combinationPowerTrace, he, pow_one, map_mul, map_pow, map_neg, map_one,
    norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]

/-- Either position and both signs, including the zero phase. -/
theorem realizesAtOne_single_legendre (hq : q % 4 = 1) (m n : ℕ) (j : ℤ) (h : m + n = 1) :
    RealizesAtOne ι (T m n j) (2 * j.natAbs) := by
  have he := realizesAtOne_mixed_low ι hq m n j (by omega) (by omega)
  convert he using 1
  rcases (by omega : m = 1 ∧ n = 0 ∨ m = 0 ∧ n = 1) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp [rankBound]

/-- In particular the first new case `(1,0,3)` costs `6 / √q`. -/
theorem norm_sumTrace_single_legendre (hq : q % 4 = 1) (m n : ℕ) (j : ℤ) (h : m + n = 1) :
    ‖(T m n j) 1‖ ≤ 2 * |(j : ℝ)| / Real.sqrt q := by
  simpa only [Nat.cast_mul, Nat.cast_ofNat, ← Int.cast_abs, ← Int.natCast_natAbs,
    Int.cast_natCast] using (realizesAtOne_single_legendre ι hq m n j h).bound ι

/-- The quadratic tests with phase of absolute value one. -/
theorem norm_sumTrace_second_unit_phase (hq : q % 4 = 1) (m n : ℕ) (j : ℤ)
    (h : m + n = 2) (hj : j.natAbs = 1) :
    ‖(T m n j) 1‖ ≤ 8 / Real.sqrt q := by
  have he := (realizesAtOne_mixed_low ι hq m n j (by omega) (by omega)).bound ι
  rcases (by omega : m = 2 ∧ n = 0 ∨ m = 0 ∧ n = 2 ∨ m = 1 ∧ n = 1) with
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num [rankBound, hj, Nat.choose] at he ⊢ <;>
    exact he

private lemma mixed_low_bound (hq : q % 4 = 1) (m n : ℕ) (j : ℤ)
    (hne : m ≠ 0 ∨ n ≠ 0 ∨ j ≠ 0)
    (hl : m + n ≤ 1 ∨ m + n = 2 ∧ j.natAbs ≤ 1) :
    ‖(T m n j) 1‖ ≤ (rankBound m n j : ℝ) / Real.sqrt q :=
  ((realizesAtOne_mixed_low ι hq m n j hne hl).bound ι).trans
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le _ _)) (Real.sqrt_nonneg _))

end AllDegrees

section Remaining

open Polynomial Chebyshev

local notation "D" m:max n:max => ((m + 1 : ℝ) * (n + 1 : ℝ))
local notation "χ" => MulChar.ringHomComp (quadraticChar K) (Int.castRingHom ℂ)
variable {C : ℝ}

/-- The degree factor in the marginal estimate. -/
def marginalCost (m n : ℕ) (j : ℤ) : ℝ :=
  1 + |(j : ℝ)| + m * (m + 2 : ℝ) + n * (n + 2 : ℝ)

/-- What remains of the comparison problem. The discrepancy can grow with
the degree factor, and the triangle inequality handles large degrees. -/
structure RemainingMixedMiddle (K : Type) [Field K] [Fintype K] [Fact (ringChar K ≠ 2)]
    (ι : PadicAlgCl 2 →+* ℂ) (C : ℝ) : Prop where
  mixed : ∀ (m n : ℕ) (j : ℤ), n ≤ m → 0 ≤ j → 2 ≤ m + n →
    (m + n = 2 → 2 ≤ j) →
    24 * (1 + C) * marginalCost m n j < Real.sqrt (Fintype.card K) →
    Nonempty (MiddleWithError K ι (C * marginalCost m n j) m n j)

private lemma ordered_remaining (hq : q % 4 = 1) (hc : 0 ≤ C)
    (H : RemainingMixedMiddle K ι C) (m n : ℕ) (j : ℤ) (hn : n ≤ m) (hj : 0 ≤ j)
    (hne : m ≠ 0 ∨ n ≠ 0 ∨ j ≠ 0)
    (hs : 24 * (1 + C) * marginalCost m n j < Real.sqrt q) :
    ‖(T m n j) 1‖ ≤
      ((rankBound m n j : ℝ) + C * marginalCost m n j * D m n) / Real.sqrt q := by
  by_cases hl : m + n ≤ 1 ∨ m + n = 2 ∧ j.natAbs ≤ 1
  · have hp : 0 ≤ marginalCost m n j := by unfold marginalCost; positivity
    exact (mixed_low_bound ι hq m n j hne hl).trans
      (div_le_div_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (Real.sqrt_nonneg _))
  obtain ⟨H'⟩ := H.mixed m n j hn hj (by omega) (by omega) hs
  exact H'.bound ι

private lemma remaining_bound (hq : q % 4 = 1) (hc : 0 ≤ C)
    (H : RemainingMixedMiddle K ι C) (m n : ℕ) (j : ℤ) (hne : m ≠ 0 ∨ n ≠ 0 ∨ j ≠ 0)
    (hs : 24 * (1 + C) * marginalCost m n j < Real.sqrt q) :
    ‖(T m n j) 1‖ ≤
      ((rankBound m n j : ℝ) + C * marginalCost m n j * D m n) / Real.sqrt q := by
  have h (i : ℤ) (hi : 0 ≤ i) (ha : m ≠ 0 ∨ n ≠ 0 ∨ i ≠ 0)
      (hh : 24 * (1 + C) * marginalCost m n i < Real.sqrt q) :
      ‖(T m n i) 1‖ ≤
        ((rankBound m n i : ℝ) + C * marginalCost m n i * D m n) / Real.sqrt q := by
    rcases le_total n m with hn | hn
    · exact ordered_remaining ι hq hc H m n i hn hi ha hh
    have hc' : marginalCost m n i = marginalCost n m i := by unfold marginalCost; ring
    rw [sumTrace_marginalTerms_comm ι hq, rankBound_comm, mul_comm (m + 1 : ℝ), hc']
    exact ordered_remaining ι hq hc H n m i hn hi (by omega) (hc' ▸ hh)
  rcases le_total 0 j with hj | hj
  · exact h j hj hne hs
  have he : marginalCost m n (-j) = marginalCost m n j := by simp [marginalCost]
  rw [← sumTrace_marginalTerms_neg ι hq m n j,
    show rankBound m n j = rankBound m n (-j) by simp [rankBound], ← he]
  exact h (-j) (by omega) (by omega) (by rw [he]; exact hs)

variable [DecidableEq K]

omit [Fact (ringChar K ≠ 2)] in
/-- The marginal in the unconditional ranges, with the four exceptional
characters removed. For large degrees the triangle inequality suffices. -/
theorem norm_admissible_marginal_mixed_low [Fintype (MulChar K ℂ)] [DecidableEq (MulChar K ℂ)]
    (hq : q % 4 = 1) (m n : ℕ) (j : ℤ) (hne : m ≠ 0 ∨ n ≠ 0 ∨ j ≠ 0)
    (hl : m + n ≤ 1 ∨ (m + n = 2 ∧ j.natAbs ≤ 1) ∨
      Real.sqrt q ≤ 24 * (1 + |(j : ℝ)| + m * (m + 2 : ℝ) + n * (n + 2 : ℝ)))
    (ha : (Finset.univ.filter (fun η : MulChar K ℂ ↦ η ^ 4 ≠ 1)).Nonempty) :
    let adm := Finset.univ.filter (fun η : MulChar K ℂ ↦ η ^ 4 ≠ 1)
    ‖(adm.card : ℂ)⁻¹ * ∑ η ∈ adm,
      (U ℂ m).eval (mellinSignedSum K hq η / 2) *
      (U ℂ n).eval (mellinSignedSum K hq (η * χ) / 2) * jacobiPhase K hq η ^ j‖ ≤
      24 * (D m n * (1 + |(j : ℝ)| + m * (m + 2 : ℝ) + n * (n + 2 : ℝ))) /
        Real.sqrt q := by
  let : Fact (ringChar K ≠ 2) := ⟨Basic.ringChar_ne_two_of_card_mod_four hq⟩
  obtain ⟨e⟩ := PadicAlgCl.nonempty_ringHom_complex 2
  suffices h : 24 * (1 + |(j : ℝ)| + m * (m + 2 : ℝ) + n * (n + 2 : ℝ)) < Real.sqrt q →
      ‖sumTrace e (marginalTerms K e m n j) 1‖ ≤ (rankBound m n j : ℝ) / Real.sqrt q by
    simpa only [add_zero, mul_one] using
      norm_admissible_marginal_le e hq (le_refl 0) m n j
        (by simpa only [add_zero, zero_mul, mul_one] using h) ha
  intro h
  have := h.not_ge
  exact mixed_low_bound e hq m n j hne (by tauto)

/-- The uniform constant is unchanged when the error grows with the degree factor. -/
theorem norm_admissible_marginal_of_remaining
    [Fintype (MulChar K ℂ)] [DecidableEq (MulChar K ℂ)]
    (hq : q % 4 = 1) (hc : 0 ≤ C) (m n : ℕ) (j : ℤ)
    (H : RemainingMixedMiddle K ι C) (hne : m ≠ 0 ∨ n ≠ 0 ∨ j ≠ 0)
    (ha : (Finset.univ.filter (fun η : MulChar K ℂ ↦ η ^ 4 ≠ 1)).Nonempty) :
    let adm := Finset.univ.filter (fun η : MulChar K ℂ ↦ η ^ 4 ≠ 1)
    ‖(adm.card : ℂ)⁻¹ * ∑ η ∈ adm,
      (U ℂ m).eval (mellinSignedSum K hq η / 2) *
      (U ℂ n).eval (mellinSignedSum K hq (η * χ) / 2) * jacobiPhase K hq η ^ j‖ ≤
      24 * (1 + C) * (D m n * (1 + |(j : ℝ)| + m * (m + 2 : ℝ) + n * (n + 2 : ℝ))) /
        Real.sqrt q := by
  intro adm
  have hs : (∑ η ∈ adm,
      (U ℂ m).eval (mellinSignedSum K hq η / 2) *
      (U ℂ n).eval (mellinSignedSum K hq (η * χ) / 2) * jacobiPhase K hq η ^ j) =
      ∑ η ∈ adm, mellinTransform (T m n j) η := by
    refine Finset.sum_congr rfl fun η hη ↦ ?_
    rw [mellinTransform_marginalTerms,
      mellinTransform_phasePower_of_admissible ι η hq j (Finset.mem_filter.mp hη).2,
      mellinSignedSum_eq_traceFunction ι, mellinSignedSum_eq_traceFunction ι]
    rfl
  rw [hs]
  by_cases hb : 24 * (1 + C) * (1 + |(j : ℝ)| + m * (m + 2 : ℝ) + n * (n + 2 : ℝ)) <
      Real.sqrt q
  swap
  · have ht : ‖∑ η ∈ adm, mellinTransform (T m n j) η‖ ≤ adm.card * D m n := by
      apply (norm_sum_le _ _).trans
      simpa only [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum
        (fun η (_ : η ∈ adm) ↦ norm_mellinTransform_marginalTerms_le ι hq m n j η)
    rw [norm_mul, norm_inv, Complex.norm_natCast]
    have hd : 0 < (adm.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr ha)
    refine (mul_le_mul_of_nonneg_left ht (by positivity)).trans ?_
    rw [inv_mul_cancel_left₀ hd.ne', le_div_iff₀ (by positivity), mul_left_comm (24 * _)]
    exact mul_le_mul_of_nonneg_left (le_of_not_gt hb) (by positivity)
  have hid := remaining_bound ι hq hc H m n j hne hb
  have hp : 0 ≤ marginalCost m n j := by unfold marginalCost; positivity
  refine (norm_admissible_mean_le (T m n j) (by positivity) (by positivity) hid
    (fun η _ ↦ norm_mellinTransform_marginalTerms_le ι hq m n j η) ha).trans ?_
  apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
  rw [mul_assoc 24]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have h1 : 0 ≤ (m : ℝ) * (m + 2) := by positivity
  have h2 : 0 ≤ (n : ℝ) * (n + 2) := by positivity
  calc
    _ ≤ D m n + (D m n * (|(j : ℝ)| + m * (m + 2 : ℝ) + n * (n + 2 : ℝ)) +
        C * marginalCost m n j * D m n) := by
      gcongr
      exact (rankBound_le m n j).trans
        (mul_le_mul_of_nonneg_left (by linarith only [h1, h2]) (by positivity))
    _ = _ := by unfold marginalCost; ring

/-- A single uniform error constant suffices across all fields and degrees. -/
theorem mellin_marginal_of_remaining_mixed (hc : 0 ≤ C)
    (h : ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] (hq : Fintype.card F % 4 = 1),
      letI : Fact (ringChar F ≠ 2) := ⟨Basic.ringChar_ne_two_of_card_mod_four hq⟩
      ∃ e : PadicAlgCl 2 →+* ℂ, RemainingMixedMiddle F e C) :
    Mellin.MellinMarginalStmt := by
  refine ⟨24 * (1 + C), by positivity, ?_⟩
  intro F _ _ _ hq
  let : Fact (ringChar F ≠ 2) := ⟨Basic.ringChar_ne_two_of_card_mod_four hq⟩
  obtain ⟨e, he⟩ := h F hq
  let : Fintype (MulChar F ℂ) := Fintype.ofFinite _
  let : DecidableEq (MulChar F ℂ) := Classical.decEq _
  intro _ _ adm ha m n j hne _
  exact norm_admissible_marginal_of_remaining e hq hc m n j he hne ha

/-- The same uniform discrepancy gives the joint polynomial law. -/
theorem pure_mellin_law_of_remaining_mixed (hc : 0 ≤ C)
    (h : ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] (hq : Fintype.card F % 4 = 1),
      letI : Fact (ringChar F ≠ 2) := ⟨Basic.ringChar_ne_two_of_card_mod_four hq⟩
      ∃ e : PadicAlgCl 2 →+* ℂ, RemainingMixedMiddle F e C) :
    ∀ (f : MvPolynomial (Fin 3) ℂ), ∃ C : ℝ, 0 < C ∧
      ∀ (K : Type) [Field K] [Fintype K] [DecidableEq K]
        (hq : Fintype.card K % 4 = 1),
        let _ : Fintype (MulChar K ℂ) := Fintype.ofFinite _
        let _ : DecidableEq (MulChar K ℂ) := Classical.decEq _
        let adm : Finset (MulChar K ℂ) := Finset.univ.filter (fun η ↦ η ^ 4 ≠ 1)
        adm.Nonempty →
        let χℂ : MulChar K ℂ := (quadraticChar K).ringHomComp (Int.castRingHom ℂ)
        ‖(adm.card : ℂ)⁻¹ *
          (∑ η ∈ adm,
            MvPolynomial.eval
              ![mellinAdjEig K hq η, mellinSignedSum K hq η,
                mellinSignedSum K hq (η * χℂ)] f) -
          ∫ x in (-1 : ℝ)..1,
            ((1 / (Real.pi * Real.sqrt (1 - x ^ 2)) : ℝ) : ℂ) *
              ∫ y in (-2 : ℝ)..2,
                ((Real.sqrt (4 - y ^ 2) / (2 * Real.pi) : ℝ) : ℂ) *
                  ∫ z in (-2 : ℝ)..2,
                    ((Real.sqrt (4 - z ^ 2) / (2 * Real.pi) : ℝ) : ℂ) *
                      MvPolynomial.eval ![(x : ℂ), (y : ℂ), (z : ℂ)] f‖ ≤
          C / Real.sqrt (Fintype.card K : ℝ) :=
  Mellin.pure_mellin_law_of_marginal
    (mellin_marginal_of_remaining_mixed hc h)

end Remaining

end Paley.Arithmetic.MellinMultConv
