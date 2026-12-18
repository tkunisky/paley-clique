/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.FourierGeometricIrred
public import Paley.Arithmetic.MellinModTwoEuler
import all Paley.Arithmetic.FourierGeometricIrred
import all Paley.Arithmetic.MellinModTwoEuler
import all Paley.Arithmetic.TameEulerChar
import all Paley.Arithmetic.QuadraticGaussAndConvolution
import WeilConjectures.WeilSheaf.LSeries
import WeilConjectures.WeilSheaf.ArtinSchreierNormalization
import WeilConjectures.ZetaFunction.TraceFormulaExamples

/-!
# Quadratic twists at two and the necklace convolution

The closed point expansion of the global trace detects the full two-part of the
extension degree whenever a quadratic twist changes the trace. For iterated
convolutions, we expand the trace in sums of quadratic characters of polynomials.
A double cover computes the Euler characteristic of each sign on its nonzero
locus. The coefficients of the expansion can be arbitrary Frobenius power sums.

Both Fourier partners exist on dense opens, including at the initial rank-one
stage. At that stage comparison with a smooth proper double cover determines
the generic output rank. For subsequent stages, the change in stalk dimension
under convolution is constant across all closed points if the dual is lisse
away from zero. Excision then propagates the Euler identity.

`LocalCalculation` specifies the remaining local inputs to the chain construction.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

open AlgebraicGeometry CategoryTheory Limits WeilSheaf
open scoped ProEtale

universe u

namespace Paley.Arithmetic.NecklaceSealing

open TameCurveBound QuadraticGauss QuadraticKummer NecklaceMC FourierGeom
open MellinModTwoEuler

local notation "E" => PadicAlgCl 2

section Congruences

/-- A finite sum of exponentials whose inverse bases are integral at two. -/
def IntegralSeries (f : ℕ → E) : Prop :=
  ∃ s : Multiset (E × E), (∀ b ∈ s, b.2 ≠ 0 ∧ b.2⁻¹ ∈ integralClosure ℤ_[2] E) ∧
    ∀ n, f n = (s.map fun b ↦ b.1 * b.2 ^ n).sum

/-- The congruence argument also works with quotients in the integral closure.
Only the value at zero needs to be a rational integer. -/
theorem zero_of_integral_congruences {f : ℕ → E} (hf : IntegralSeries f) {c : ℤ}
    (hc : f 0 = c)
    (hd : ∀ m b : ℕ, b ≠ 0 → ((2 : E) ^ m)⁻¹ * f (2 ^ m * b) ∈ integralClosure ℤ_[2] E) :
    c = 0 := by
  have hs : Series integers f := hf
  have ha (m : ℕ) : (2 : ℤ) ^ m ∣ c := by
    have hi := (hs.dilate (2 ^ m)).scale (((2 : E) ^ m)⁻¹)
    have he := hi.at_zero integers.toAddSubgroup
      (fun _ ha _ hb ↦ integers.mul_mem ha hb) (hd m)
    rw [mul_zero, hc] at he
    exact integer_dvd _ he
  by_contra h
  have hd := Int.natAbs_dvd_natAbs.mpr (ha c.natAbs)
  rw [Int.natAbs_pow, show (2 : ℤ).natAbs = 2 from rfl] at hd
  exact (not_lt_of_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr h) hd)) Nat.lt_two_pow_self

variable {k : Type u} [Field k] [Finite k] [Fact (ringChar k ≠ 2)]
  {X : Scheme.{u}} [X.Over (Spec (.of k))]

local notation "π₀" => (X ↘ Spec (CommRingCat.of k))
local notation "L" n:max => FiniteField.galoisExtension k n

/-- Integrality on field points, including points defined over proper subfields. -/
def IntegralTraces (F : WeilSheaf k 2 X) : Prop :=
  ∀ n : ℕ, n ≠ 0 → ∀ x, F.traceFunction n x ∈ integralClosure ℤ_[2] E

variable (f : X ⟶ gmScheme k) [f.IsOver (Spec (.of k))]

private lemma kummer_sign {n : ℕ} (hn : n ≠ 0) (y : (π₀).fieldPoints (L n)) :
    (quadraticKummerPullback 2 f).traceFunction n y = 1 ∨
    (quadraticKummerPullback 2 f).traceFunction n y = -1 := by
  classical
  have : Finite (L n) := Module.finite_of_finite k
  let := Fintype.ofFinite (L n)
  rw [traceFunction_quadraticKummerPullback _ _ hn]
  rcases quadraticChar_dichotomy (gmPointsEquiv k _ (f.mapFieldPoints _ y)).ne_zero with
    h | h <;> simp [h]

theorem IntegralTraces.kummerTwist {F : WeilSheaf k 2 X} (hF : IntegralTraces F) :
    IntegralTraces (KatzMC.kummerTwist f F) := by
  intro n hn y
  rw [KatzMC.traceFunction_kummerTwist]
  rcases kummer_sign f hn y with h | h
  · rw [h, one_mul]
    exact hF n hn y
  · rw [h, neg_one_mul]
    exact integers.neg_mem (hF n hn y)

private lemma kummer_even {n : ℕ} (y : (π₀).fieldPoints (L n)) (x : X.finitePoints)
    (hy : y.val.base (IsLocalRing.closedPoint _) = x.val)
    (he : Even (n / (π₀).degreeOver x.val)) :
    (quadraticKummerPullback 2 f).traceFunction n y = 1 := by
  let d := (π₀).degreeOver x.val
  have hd : d ≠ 0 := (π₀).degreeOver_ne_zero x.property
  obtain ⟨z, hz⟩ := (π₀).exists_fieldPoints_base_eq_of_degreeOver_dvd hd x.property dvd_rfl
  have h := kummer_sign f hd z
  let M := quadraticKummerPullback 2 f
  rw [traceFunction_eq_trace_frobeniusEnd_stalk_pow M _ _ x hz,
    Nat.div_self (Nat.pos_of_ne_zero hd), pow_one] at h
  rw [traceFunction_eq_trace_frobeniusEnd_stalk_pow M _ _ x hy,
    LinearMap.eq_trace_smul_id_of_finrank_eq_one
      (finrank_stalk_quadraticKummerPullback 2 f x) (M.stalk x).frobeniusEnd, smul_pow]
  rcases h with h | h <;>
    simp [h, he.neg_one_pow, finrank_stalk_quadraticKummerPullback, M]

variable [LocallyOfFiniteType (X ↘ Spec (.of k))]
  [IsSeparated (X ↘ Spec (.of k))] [QuasiCompact (X ↘ Spec (.of k))]

private lemma trace_congruences (F G : WeilSheaf k 2 X)
    (hF : IntegralTraces F) (hG : IntegralTraces G)
    (h : ∀ n : ℕ, n ≠ 0 → ∀ (y : (π₀).fieldPoints (L n)) (x : X.finitePoints),
      y.val.base (IsLocalRing.closedPoint _) = x.val →
      Even (n / (π₀).degreeOver x.val) → F.traceFunction n y = G.traceFunction n y)
    (m b : ℕ) (hb : b ≠ 0) :
    ((2 : E) ^ m)⁻¹ * (altTrace F (2 ^ m * b) - altTrace G (2 ^ m * b)) ∈ integers := by
  classical
  let n := 2 ^ m * b
  have hn : n ≠ 0 := by unfold n; positivity
  let T := ((π₀).finite_setOf_degreeOver_le n).toFinset
  have ht (x : X.finitePoints) (hx : (π₀).degreeOver x.val ∣ n) : x ∈ T :=
    (((π₀).finite_setOf_degreeOver_le n).mem_toFinset).mpr
      (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hx)
  rw [altTrace_pos _ hn, altTrace_pos _ hn, sum_traceFunction_eq_sum F hn ht,
    sum_traceFunction_eq_sum G hn ht, ← Finset.sum_sub_distrib, Finset.mul_sum]
  apply Subring.sum_mem
  intro x hx
  have hd := (Finset.mem_filter.mp hx).2
  obtain ⟨y, hy⟩ := (π₀).exists_fieldPoints_base_eq_of_degreeOver_dvd hn x.property hd
  rw [← traceFunction_eq_trace_frobeniusEnd_stalk_pow F _ _ _ hy,
    ← traceFunction_eq_trace_frobeniusEnd_stalk_pow G _ _ _ hy, ← mul_sub, ← mul_assoc]
  rcases Nat.even_or_odd (n / (π₀).degreeOver x.val) with he | ho
  · rw [h n hn y x hy he, sub_self, mul_zero]
    exact integers.zero_mem
  have hd' : 2 ^ m ∣ (π₀).degreeOver x.val := by
    apply ((Nat.coprime_two_left.mpr ho).pow_left m).dvd_of_dvd_mul_right
    rw [Nat.mul_div_cancel' hd]
    exact dvd_mul_right _ _
  obtain ⟨d, hd'⟩ := hd'
  refine integers.mul_mem ?_ (integers.sub_mem (hF n hn y) (hG n hn y))
  rw [hd', Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, inv_mul_cancel_left₀ (by positivity)]
  exact natCast_mem integers d

/-- A quadratic twist preserves the Euler characteristic if the trace difference
has an integral recurrence and the untwisted local traces are integral at two. -/
theorem eulerChar_kummerTwist_eq_at_two (F : WeilSheaf k 2 X) (hF : IntegralTraces F)
    (hs : IntegralSeries fun n ↦ altTrace (KatzMC.kummerTwist f F) n - altTrace F n) :
    compactlySupportedEulerChar (KatzMC.kummerTwist f F) = compactlySupportedEulerChar F := by
  apply sub_eq_zero.mp
  refine zero_of_integral_congruences hs (by rw [altTrace_zero, altTrace_zero, Int.cast_sub])
    (trace_congruences _ _ (hF.kummerTwist f) hF ?_)
  intro n _ y x hy he
  rw [KatzMC.traceFunction_kummerTwist, kummer_even f y x hy he, one_mul]

end Congruences

section Collisions

variable {K : Type u} [Field K] [Fintype K] [Fact (ringChar K ≠ 2)]
  {S Z : Finset K} {x : K}

/-- A collision is the product of two signs. There is no recurrence hypothesis
on the intermediate masked sheaf. -/
theorem eulerChar_collisionTwist_eq_at_two (hZ : Z ⊆ S) (hx : x ∈ S)
    (F : WeilSheaf K 2 (puncturedAffineLine K S)) (hF : IntegralTraces F)
    (hs : IntegralSeries fun n ↦ altTrace (collisionTwist S Z hZ x hx F) n - altTrace F n) :
    compactlySupportedEulerChar (collisionTwist S Z hZ x hx F) =
      compactlySupportedEulerChar F := by
  have ht := (hF.kummerTwist (maskToGm K S Z hZ)).kummerTwist (shiftToGm K S x hx)
  apply sub_eq_zero.mp
  refine zero_of_integral_congruences hs (by rw [altTrace_zero, altTrace_zero, Int.cast_sub])
    (trace_congruences _ _ ht hF ?_)
  intro n _ y a hy he
  unfold collisionTwist maskTwistOnPunctured
  rw [KatzMC.traceFunction_kummerTwist, kummer_even _ y a hy he, one_mul,
    KatzMC.traceFunction_kummerTwist, kummer_even _ y a hy he, one_mul]

end Collisions

section Signs

variable {K : Type u} [Field K] [Fintype K] [DecidableEq K]
  {S T : Finset K} {x : K}

private lemma mask_sign (hx : x ∉ T) : mask T x = 1 ∨ mask T x = -1 := by
  apply sq_eq_one_iff.mp
  unfold mask
  rw [← Finset.prod_pow]
  apply Finset.prod_eq_one
  intro a ha
  rw [← Int.cast_pow, quadraticChar_sq_one (sub_ne_zero.mpr (by rintro rfl; contradiction)),
    Int.cast_one]

/-- A nonempty mask takes both signs off any sufficiently small set. -/
private lemma mask_signs (hk : ringChar K ≠ 2) (ht : T ⊆ S) (hne : T.Nonempty)
    (hq : (S.card : ℝ) + 1 < Real.sqrt (Fintype.card K : ℝ)) (ε : ℝ)
    (hε : ε = 1 ∨ ε = -1) : ∃ t ∉ S, mask T t = ε := by
  by_contra! h
  have he (t : K) (ht' : t ∉ S) : mask T t = -ε := by
    have hm := mask_sign (mt (@ht t) ht')
    specialize h t ht'
    rcases hε with rfl | rfl <;> rcases hm with he | he <;> simp_all
  have hb := TameEulerChar.norm_sum_mask_le hk ht hne
  rw [Finset.sum_congr rfl (fun t ht' ↦ congrArg Complex.ofReal
    (he t (Finset.mem_filter.mp ht').2)), Finset.sum_const, nsmul_eq_mul,
    norm_mul, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs, abs_neg,
    show |ε| = 1 by rcases hε with rfl | rfl <;> simp, mul_one] at hb
  have hc : Fintype.card K ≤ (Finset.univ.filter (· ∉ S)).card + S.card := by
    rw [← Finset.card_univ]
    exact (Finset.card_le_card (show Finset.univ ⊆ Finset.univ.filter (· ∉ S) ∪ S by
      intro a _; by_cases ha : a ∈ S <;> simp [ha])).trans (Finset.card_union_le _ _)
  have hc' : (Fintype.card K : ℝ) ≤ ((Finset.univ.filter (· ∉ S)).card : ℝ) + S.card :=
    by exact_mod_cast hc
  have hle : ((S.card - 1 : ℕ) : ℝ) ≤ S.card := by exact_mod_cast Nat.sub_le _ _
  nlinarith [Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) (Fintype.card K)),
    mul_le_mul_of_nonneg_right hle (Real.sqrt_nonneg (Fintype.card K : ℝ))]

private lemma mask_times_shift (a : K) (hx : x ∉ insert a S) :
    mask T x * (quadraticChar K (x - a) : ℝ) =
      mask (if a ∈ T then T.erase a else insert a T) x := by
  unfold mask
  by_cases ha : a ∈ T
  · rw [ite_eq_left ha, ← Finset.mul_prod_erase T _ ha, mul_comm _ (∏ _ ∈ T.erase a, _),
      mul_assoc, ← pow_two, ← Int.cast_pow, quadraticChar_sq_one
        (sub_ne_zero.mpr (by rintro rfl; simp at hx)), Int.cast_one, mul_one]
  · rw [ite_eq_right ha, Finset.prod_insert ha, mul_comm]

end Signs

section FirstTransform

open FiniteField

variable {k : Type u} [Field k] [Fintype k] [DecidableEq k] [Fact (ringChar k ≠ 2)]
  {S Z : Finset k} {y : k} {ψ : AddChar k E}

local notation "L" n:max => galoisExtension k n

/-- The input to the first additive transform. -/
def firstInput (hZ : Z ⊆ S) (hy : y ∈ S) : LisseOnDenseOpen k 2 :=
  maskedDatum S Z hZ (shiftKummerOnPunctured k 2 S y hy)
    (isLisse_shiftKummerOnPunctured k 2 S y hy)

omit [DecidableEq k] in
private lemma first_geometric (hZ : Z ⊆ S) (hy : y ∈ S) :
    (firstInput hZ hy).sheaf.IsGeometricallyIrreducible :=
  isGeometricallyIrreducible_maskTwistOnPunctured _ _ _
    (isGeometricallyIrreducible_shiftKummer k 2 S y hy)

omit [DecidableEq k] in
private lemma first_pure (hZ : Z ⊆ S) (hy : y ∈ S) (ι : E →+* ℂ) :
    (firstInput hZ hy).sheaf.IsPunctuallyPureOfWeight ι 0 :=
  isPunctuallyPureOfWeight_maskTwistOnPunctured _ _ _
    (isPunctuallyPureOfWeight_shiftKummerOnPunctured k 2 S y hy ι)

private lemma first_trace (hZ : Z ⊆ S) (hy : y ∈ S) (hyZ : y ∉ Z)
    (ι : E →+* ℂ) {n : ℕ} (hn : n ≠ 0) [Fintype (L n)] [DecidableEq (L n)]
    (t : L n) (ht : t ∉ S.image (algebraMap k (L n))) :
    ι ((firstInput hZ hy).directImage.affineLineTraceFunction n t) =
      (mask ((insert y Z).image (algebraMap k (L n))) t : ℂ) := by
  have ht' (a : k) (ha : a ∈ S) : t ≠ algebraMap k (L n) a := fun he ↦
    ht (Finset.mem_image.mpr ⟨a, ha, he.symm⟩)
  let p := (puncturedAffineLinePointsEquiv k S (L n)).symm ⟨t, ht'⟩
  have hp : (puncturedAffineLinePointsEquiv k S (L n) p).val = t :=
    congrArg Subtype.val (Equiv.apply_symm_apply _ _)
  have he : (AffineSpace.fieldPointsEquiv k (L n)).symm t =
      (puncturedAffineLineIncl k S).mapFieldPoints _ p :=
    (Equiv.symm_apply_eq _).mpr hp.symm
  rw [affineLineTraceFunction, he]
  unfold firstInput maskedDatum puncturedDatum LisseOnDenseOpen.directImage
  rw [traceFunction_directImage_mapFieldPoints]
  change ι ((maskTwistOnPunctured S Z hZ
    (shiftKummerOnPunctured k 2 S y hy)).traceFunction n p) = _
  rw [maskTwistOnPunctured, KatzMC.traceFunction_kummerTwist]
  change ι ((maskKummerOnPunctured k 2 S Z hZ).traceFunction n p * _) = _
  rw [traceFunction_maskKummerOnPunctured_extension _ _ _ _ _ hn,
    traceFunction_shiftKummerOnPunctured_extension _ _ _ _ _ hn, hp, mask,
    Finset.prod_image (algebraMap k (L n)).injective.injOn, Finset.prod_insert hyZ, mul_comm]
  simp only [map_mul, map_prod, map_intCast, Complex.ofReal_mul, Complex.ofReal_prod,
    Complex.ofReal_intCast]

omit [DecidableEq k] [Fact (ringChar k ≠ 2)] in
private lemma large_field (k : Type u) [Field k] [Finite k] (A : ℝ) (hA : 1 ≤ A) :
    ∃ n : ℕ, n ≠ 0 ∧ A < Real.sqrt ((Nat.card k : ℝ) ^ n) := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (A ^ 2)
    (show 1 < (Nat.card k : ℝ) by exact_mod_cast (Finite.one_lt_card (α := k)))
  exact ⟨n, fun he ↦ by rw [he, pow_zero] at hn; nlinarith,
    (Real.lt_sqrt (by linarith)).mpr hn⟩

omit [DecidableEq k] in
/-- A quadratic mask with a simple root has a nonpunctual Fourier transform. -/
theorem exists_first_fourierPartner (hψ : ψ ≠ 1) (hZ : Z ⊆ S) (hy : y ∈ S)
    (hyZ : y ∉ Z) : ∃ P, (firstInput hZ hy).IsFourierPartner ψ P := by
  classical
  let D := firstInput hZ hy
  have hi := isIrreducibleLisse_of_geometricallyIrreducible (first_geometric hZ hy)
  rcases exists_fourierPartner_or_punctual (D := D) hψ hi with h | ⟨G, hG, ⟨e⟩⟩
  · exact h
  obtain ⟨x, -⟩ := D.sheaf.exists_nontrivial_stalk_of_not_isZero hi.2.1
  have hr : Module.finrank E (D.directImage.stalk (affineLine.origin k)).carrier ≤ 1 := by
    refine (finrank_stalk_directImage_le D x _).trans_eq ?_
    exact (finrank_stalk_maskTwistOnPunctured _ _ _ _ x).trans
      (finrank_stalk_shiftKummerOnPunctured k 2 S y hy x)
  obtain ⟨n, hn, hn'⟩ := large_field k (S.card + 1) (by simp)
  have : Finite (L n) := Module.finite_of_finite k
  let := Fintype.ofFinite (L n)
  obtain ⟨a, ha⟩ := trace_punctual_inverse (D := D) G hG (inv_ne_one.mpr hψ)
    (by rw [inv_inv]; exact e) hr hn
  let T := (insert y Z).image (algebraMap k (L n))
  let U := S.image (algebraMap k (L n))
  have ht : T ⊆ U := Finset.image_mono _ (Finset.insert_subset hy hZ)
  have ht' : T.Nonempty := (Finset.insert_nonempty _ _).image _
  have hq : (U.card : ℝ) + 1 < Real.sqrt (Fintype.card (L n) : ℝ) := by
    rw [Finset.card_image_of_injective _ (algebraMap k (L n)).injective,
      ← Nat.card_eq_fintype_card, nat_card_galoisExtension k n hn, Nat.cast_pow]
    exact hn'
  have hk : ringChar (L n) ≠ 2 := by rw [← Algebra.ringChar_eq k]; exact Fact.out
  obtain ⟨s, hs, hs'⟩ := mask_signs hk ht ht' hq 1 (.inl rfl)
  obtain ⟨t, ht, ht'⟩ := mask_signs hk ht ht' hq (-1) (.inr rfl)
  obtain ⟨ι⟩ := PadicAlgCl.nonempty_ringHom_complex 2
  have eq (z : L n) (hz : z ∉ U) :
      (mask T z : ℂ) ^ Fintype.card (L n) =
        ι (D.directImage.affineLineTraceFunction n 0) ^ Fintype.card (L n) := by
    rw [← first_trace hZ hy hyZ ι hn z hz, ha, map_mul, mul_pow,
      ← map_pow ι ((ψ⁻¹).compTrace (L n) (a * z)), ← AddChar.map_nsmul_eq_pow,
      card_nsmul_eq_zero, AddChar.map_zero_eq_one, map_one,
      mul_one]
  have hh := (eq s hs).trans (eq t ht).symm
  rw [hs', ht', Complex.ofReal_one, Complex.ofReal_neg, Complex.ofReal_one, one_pow,
    (Nat.odd_iff.mpr (odd_card_of_char_ne_two hk)).neg_one_pow] at hh
  norm_num at hh

end FirstTransform

section Inverse

open FiniteField

variable {k : Type u} [Field k] [Finite k] [Fact (ringChar k ≠ 2)]
  {ψ : AddChar k E} {D P : LisseOnDenseOpen k 2}

local notation "L" n:max => galoisExtension k n

/-- If the inverse is punctual, the original trace is uniformly close to a
single shifted quadratic character after division by the field size. -/
private lemma approx_shift (ι : E →+* ℂ) (hψ : ψ ≠ 1) (hp : D.IsFourierPartner ψ P)
    (hw : P.sheaf.IsPunctuallyPureOfWeight ι 1)
    (hr : ∀ x, Module.finrank E (P.directImage.stalk x).carrier ≤ 1)
    (hr' : ∀ x, Module.finrank E (P.kummerTwist.directImage.stalk x).carrier ≤ 1)
    {n : ℕ} (hn : n ≠ 0) [Fintype (L n)] [DecidableEq (L n)]
    (a : L n) (ha : ∀ t, P.kummerTwist.directImage.affineLineTraceFunction n t =
      P.kummerTwist.directImage.affineLineTraceFunction n 0 * ψ.compTrace (L n) (a * t)) :
    ∃ c : ℂ, ∀ x : L n,
      ‖(Fintype.card (L n) : ℂ) * ι (D.directImage.affineLineTraceFunction n x) +
        (quadraticChar (L n) (x - a) : ℂ) * c‖ ≤
      (∑ z ∈ (KatzMC.finite_boundaryPoints P).toFinset,
        (affineLine k ↘ Spec (.of k)).degreeOver z.val : ℕ) *
          (2 * Real.sqrt (Fintype.card (L n) : ℝ)) := by
  classical
  let b := P.kummerTwist.directImage.affineLineTraceFunction n 0
  let f (t : L n) := (quadraticChar (L n) t : E) * (b * ψ.compTrace (L n) (a * t))
  let g (t : L n) := P.directImage.affineLineTraceFunction n t - f t
  let B := ((Nat.card k : ℝ) ^ (1 / 2 : ℝ)) ^ n
  have eqf (t : L n) : f t =
      (quadraticChar (L n) t : E) * P.kummerTwist.directImage.affineLineTraceFunction n t := by
    rw [ha]
  have hs (t : L n) (h : finitePointOfFieldPoint ((AffineSpace.fieldPointsEquiv k _).symm t)
      ∉ (KatzMC.finite_boundaryPoints P).toFinset) : g t = 0 := by
    have ht : t ≠ 0 := by
      rintro rfl
      apply h
      rw [Set.Finite.mem_toFinset, zero_point]
      intro hm
      have h₀ : (affineLine.origin k).val ∈ (gmOpen k : Set _)ᶜ := by
        rw [complement_gm]; exact Set.mem_singleton _
      exact h₀ hm.2
    have hc : KatzMC.boundaryCorrection P n t = 0 := by
      by_contra he
      exact h ((KatzMC.finite_boundaryPoints P).mem_toFinset.mpr
        (KatzMC.support_boundaryCorrection P n he))
    rw [← KatzMC.affineLineTraceFunction_kummerTwist_sub P hn, sub_eq_zero] at hc
    rw [show g t = _ - f t from rfl, eqf, hc, ← mul_assoc, ← pow_two, ← Int.cast_pow,
      quadraticChar_sq_one ht, Int.cast_one, one_mul, sub_self]
  have hb (t : L n) : ‖ι (g t)‖ ≤ 2 * B := by
    have hχ : ‖ι (quadraticChar (L n) t : E)‖ ≤ 1 := by
      rcases quadraticChar_isQuadratic (L n) t with h | h | h <;> simp [h]
    rw [show g t = _ - f t from rfl, eqf, map_sub, map_mul, two_mul]
    refine (norm_sub_le _ _).trans (add_le_add (rank_one_bound P hw hr n t) ?_)
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hχ).trans
      (rank_one_bound P.kummerTwist (KatzMC.isPunctuallyPureOfWeight_kummerTwist_sheaf P hw)
        hr' n t)
  have hk : ringChar (L n) ≠ 2 := by rw [← Algebra.ringChar_eq k]; exact Fact.out
  refine ⟨ι (quadGaussSum (ψ.compTrace (L n)) * b) * (quadraticChar (L n) (-1) : ℂ), ?_⟩
  intro x
  have hf : FiniteField.fourierTransform ψ⁻¹ f x =
      (quadraticChar (L n) (a - x) : E) * quadGaussSum (ψ.compTrace (L n)) * b := by
    rw [← quadGaussSum_mul_left hk, Finset.sum_mul, FiniteField.fourierTransform]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [show f t = _ * (b * _) from rfl, AddChar.compTrace_apply, AddChar.compTrace_apply,
      sub_mul, mul_comm x, sub_eq_add_neg, map_add, map_neg, AddChar.map_add_eq_mul,
      AddChar.inv_apply]
    ring
  have he : FiniteField.fourierTransform ψ⁻¹ g x =
      FiniteField.fourierTransform ψ⁻¹ (P.directImage.affineLineTraceFunction n) x -
        FiniteField.fourierTransform ψ⁻¹ f x := by
    simp only [FiniteField.fourierTransform, g, sub_mul, Finset.sum_sub_distrib]
  have ep : P.directImage.affineLineTraceFunction n = fun y ↦
      -FiniteField.fourierTransform ψ (D.directImage.affineLineTraceFunction n) y :=
    funext (KatzMC.affineLineTraceFunction_fourierPartner hp hn)
  simp only [ep, FiniteField.fourierTransform_neg] at he
  rw [fourierTransform_inv_fourierTransform hψ, hf,
    show a - x = -1 * (x - a) by ring, map_mul (quadraticChar (L n))] at he
  have hB : Real.sqrt (Fintype.card (L n) : ℝ) = B := by
    rw [← Nat.card_eq_fintype_card, nat_card_galoisExtension k n hn, Nat.cast_pow,
      Real.sqrt_eq_rpow, ← Real.rpow_natCast_mul (by positivity)]
    unfold B
    rw [← Real.rpow_mul_natCast (by positivity), mul_comm (n : ℝ)]
  rw [hB]
  refine le_trans (le_of_eq ?_) (sparse_transform ι ψ⁻¹ _ g hs _ (by unfold B; positivity) hb x)
  rw [he, ← norm_neg (ι _)]
  congr 1
  simp only [map_sub, map_neg, map_mul, map_intCast, map_natCast, Int.cast_mul]
  ring

end Inverse

section Separation

variable {K : Type u} [Field K] [Fintype K] [DecidableEq K]
  {S T : Finset K}

/-- Off the punctures, a mask with two distinct roots cannot even approximate
a scalar multiple of a single shift with pointwise error strictly below one. -/
private lemma no_approx (hk : ringChar K ≠ 2) (ht : T ⊆ S) (ht' : 1 < T.card)
    (hq : (S.card : ℝ) + 2 < Real.sqrt (Fintype.card K : ℝ))
    (a : K) (c : ℂ) (h : ∀ x ∉ S, ‖(Fintype.card K : ℂ) * (mask T x : ℂ) +
      (quadraticChar K (x - a) : ℂ) * c‖ < Fintype.card K) : False := by
  let U := if a ∈ T then T.erase a else insert a T
  have hu : U ⊆ insert a S := by
    unfold U
    split
    · exact (Finset.erase_subset _ _).trans (ht.trans (Finset.subset_insert _ _))
    · exact Finset.insert_subset_insert _ ht
  have hu' : U.Nonempty := by
    obtain ⟨b, hb, hba⟩ := Finset.exists_mem_ne ht' a
    exact ⟨b, by unfold U; split <;> simp [hb, hba]⟩
  have hq' : ((insert a S).card : ℝ) + 1 < Real.sqrt (Fintype.card K : ℝ) := by
    have hc : ((insert a S).card : ℝ) ≤ S.card + 1 := by exact_mod_cast Finset.card_insert_le a S
    linarith
  have aux (ε : ℝ) (hε : ε = 1 ∨ ε = -1) :
      ‖(Fintype.card K : ℂ) * ε + c‖ < Fintype.card K := by
    obtain ⟨x, hx, he⟩ := mask_signs hk hu hu' hq' ε hε
    have hxa : x - a ≠ 0 := sub_ne_zero.mpr (by rintro rfl; simp at hx)
    have hχ : ‖(quadraticChar K (x - a) : ℂ)‖ = 1 := by
      rcases quadraticChar_dichotomy hxa with h | h <;> simp [h]
    have he' : (mask T x : ℂ) * (quadraticChar K (x - a) : ℂ) = ε := by
      exact_mod_cast (mask_times_shift a hx (T := T)).trans he
    have hsq : (quadraticChar K (x - a) : ℂ) ^ 2 = 1 := by
      rw [← Int.cast_pow, quadraticChar_sq_one hxa, Int.cast_one]
    rw [← he', show (Fintype.card K : ℂ) * ((mask T x : ℂ) * _) + c =
        ((Fintype.card K : ℂ) * (mask T x : ℂ) + (quadraticChar K (x - a) : ℂ) * c) *
          (quadraticChar K (x - a) : ℂ) by linear_combination -c * hsq,
      norm_mul, hχ, mul_one]
    exact h x (fun hx' ↦ hx (Finset.mem_insert_of_mem hx'))
  have hh := (norm_sub_le _ _).trans_lt
    (add_lt_add (aux 1 (.inl rfl)) (aux (-1) (.inr rfl)))
  rw [add_sub_add_right_eq_sub, Complex.ofReal_neg, Complex.ofReal_one, mul_one,
    mul_neg_one, sub_neg_eq_add, ← two_mul, norm_mul, Complex.norm_natCast] at hh
  norm_num at hh
  linarith

end Separation

section FirstStep

open FiniteField

variable {k : Type u} [Field k] [Fintype k] [Fact (ringChar k ≠ 2)]
  {S Z : Finset k} {y : k} {ψ : AddChar k E}

local notation "L" n:max => galoisExtension k n

/-- Both Fourier transforms exist for the initial masked sheaf. The intermediate
partner may be any presentation of the forward transform. -/
theorem exists_first_inverseFourierPartner (hψ : ψ ≠ 1) (hZ : Z ⊆ S) (hnZ : Z.Nonempty)
    (hy : y ∈ S) (hyZ : y ∉ Z) {P : LisseOnDenseOpen k 2}
    (hp : (firstInput hZ hy).IsFourierPartner ψ P) :
    ∃ W, P.kummerTwist.IsFourierPartner ψ⁻¹ W := by
  classical
  obtain ⟨ι⟩ := PadicAlgCl.nonempty_ringHom_complex 2
  have hi := first_geometric hZ hy
  have hw := pure_fourierPartner hψ (isIrreducibleLisse_of_geometricallyIrreducible hi)
    (first_pure hZ hy ι) hp
  rw [zero_add] at hw
  have hg := isGeometricallyIrreducible_kummerTwist_sheaf
    (isGeometricallyIrreducible_fourierPartner hψ hi hp)
  have hiT := isIrreducibleLisse_of_geometricallyIrreducible hg
  rcases exists_fourierPartner_or_punctual (D := P.kummerTwist) (inv_ne_one.mpr hψ) hiT with
    h | ⟨G, hG, ⟨e⟩⟩
  · exact h
  obtain ⟨z, -⟩ := P.kummerTwist.sheaf.exists_nontrivial_stalk_of_not_isZero hiT.2.1
  have hr : Module.finrank E (P.kummerTwist.sheaf.stalk z).carrier ≤ 1 := by
    obtain ⟨b, hb⟩ := P.kummerTwist.exists_hasLinearArtinSchreierConstituent_of_iso
      ψ⁻¹ (inv_ne_one.mpr hψ) hiT.2.1 G hG e
    by_contra! hr
    exact isNonexceptional_of_geometricallyIrreducible_of_two_le_finrank
      (D := P.kummerTwist) hg hr ψ⁻¹ b hb
  have hrP := fun b ↦ (finrank_stalk_directImage_le_kummerTwist P z b).trans hr
  have hrT := fun b ↦ (finrank_stalk_directImage_le P.kummerTwist z b).trans hr
  let d := ∑ z ∈ (KatzMC.finite_boundaryPoints P).toFinset,
    (affineLine k ↘ Spec (.of k)).degreeOver z.val
  obtain ⟨n, hn, hn'⟩ := large_field k (S.card + 2 + 2 * (d : ℝ)) (by
    linarith [Nat.cast_nonneg (α := ℝ) S.card, Nat.cast_nonneg (α := ℝ) d])
  have : Finite (L n) := Module.finite_of_finite k
  let := Fintype.ofFinite (L n)
  obtain ⟨a, ha⟩ := trace_punctual_inverse G hG hψ e (hrT _) hn
  obtain ⟨c, hc⟩ := approx_shift ι hψ hp hw hrP hrT hn a ha
  let T := (insert y Z).image (algebraMap k (L n))
  let U := S.image (algebraMap k (L n))
  have ht : T ⊆ U := Finset.image_mono _ (Finset.insert_subset hy hZ)
  have ht' : 1 < T.card := by
    rw [Finset.card_image_of_injective _ (algebraMap k (L n)).injective,
      Finset.card_insert_of_notMem hyZ]
    exact Nat.succ_lt_succ hnZ.card_pos
  have hq : (U.card : ℝ) + 2 + 2 * d < Real.sqrt (Fintype.card (L n) : ℝ) := by
    rw [Finset.card_image_of_injective _ (algebraMap k (L n)).injective,
      ← Nat.card_eq_fintype_card, nat_card_galoisExtension k n hn, Nat.cast_pow]
    exact hn'
  have hk : ringChar (L n) ≠ 2 := by rw [← Algebra.ringChar_eq k]; exact Fact.out
  exfalso
  apply no_approx hk ht ht' (by linarith [Nat.cast_nonneg (α := ℝ) d]) a c
  intro x hx
  rw [← first_trace hZ hy hyZ ι hn x hx]
  refine (hc x).trans_lt ?_
  have he : 2 * (d : ℝ) < Real.sqrt (Fintype.card (L n) : ℝ) := by
    linarith [Nat.cast_nonneg (α := ℝ) U.card]
  change (d : ℝ) * _ < _
  rw [← mul_assoc, mul_comm (d : ℝ)]
  exact (mul_lt_mul_of_pos_right he (by positivity)).trans_eq
    (Real.mul_self_sqrt (by positivity))

/-- Existence of the first middle convolution on a dense open. -/
theorem exists_first_middleConvolution (hψ : ψ ≠ 1) (hZ : Z ⊆ S) (hnZ : Z.Nonempty)
    (hy : y ∈ S) (hyZ : y ∉ Z) :
    ∃ W, KatzMC.IsMiddleConvolutionPartner ψ (firstInput hZ hy) W := by
  obtain ⟨P, hp⟩ := exists_first_fourierPartner hψ hZ hy hyZ
  obtain ⟨W, hw⟩ := exists_first_inverseFourierPartner hψ hZ hnZ hy hyZ hp
  exact ⟨W, P, hp, hw⟩

end FirstStep

section Covers

open TameEulerChar

variable {k : Type u} [Field k] [Finite k] [Fact (ringChar k ≠ 2)]
  {X : Scheme.{u}} [X.Over (Spec (.of k))] [IsSeparated (X ↘ Spec (.of k))]
  [LocallyOfFiniteType (X ↘ Spec (.of k))] [QuasiCompact (X ↘ Spec (.of k))]

private lemma constant_series (k : Type u) [Field k] [Finite k] [Fact (ringChar k ≠ 2)]
    (Y : Scheme.{u}) [Y.Over (Spec (.of k))] [IsSeparated (Y ↘ Spec (.of k))]
    [LocallyOfFiniteType (Y ↘ Spec (.of k))] [QuasiCompact (Y ↘ Spec (.of k))] :
    Series integers (altTrace (adicConstant k 2 Y)) := by
  obtain ⟨g, hg, he⟩ := count_series k Y
  have h (n : ℕ) (hn : n ≠ 0) : g n = altTrace (adicConstant k 2 Y) n :=
    (he n hn).trans (pointCount_eq_finsum_trace_compactlySupportedCohomology k 2 Y
      (Nat.one_le_iff_ne_zero.mpr hn))
  have heq : g = altTrace (adicConstant k 2 Y) := by
    funext n
    rcases eq_or_ne n 0 with rfl | hn
    · exact hg.forget.eq_zero (geometric_series _) h
    exact h n hn
  exact heq ▸ hg

/-- On any separated scheme of finite type, the quadratic line has the same
Euler characteristic as the constant line, even for a nonsplit unit. -/
theorem eulerChar_quadraticKummerPullback_at_two
    (f : X ⟶ gmScheme k) [f.IsOver (Spec (.of k))] :
    compactlySupportedEulerChar (quadraticKummerPullback 2 f) =
      compactlySupportedEulerChar (adicConstant k 2 X) := by
  let Y := pullback (gmSq k) f
  let p : Y ⟶ X := pullback.snd _ _
  let a : Y ⟶ gmScheme k := pullback.fst _ _
  have hs : IsPullback a p (gmSq k) f := IsPullback.of_hasPullback _ _
  let : Y.Over (Spec (.of k)) := ⟨p ≫ X ↘ Spec (.of k)⟩
  have : p.IsOver (Spec (.of k)) := ⟨rfl⟩
  have : a.IsOver (Spec (.of k)) := by
    constructor
    rw [← comp_over (gmSq k) (Spec (.of k)), ← Category.assoc, hs.w,
      Category.assoc, comp_over, comp_over]
  have : IsFinite p := MorphismProperty.of_isPullback hs (isFinite_gmSq k)
  have : IsSeparated (Y ↘ Spec (.of k)) :=
    inferInstanceAs (IsSeparated (p ≫ X ↘ Spec (.of k)))
  have : QuasiCompact (Y ↘ Spec (.of k)) :=
    inferInstanceAs (QuasiCompact (p ≫ X ↘ Spec (.of k)))
  have : LocallyOfFiniteType (Y ↘ Spec (.of k)) :=
    inferInstanceAs (LocallyOfFiniteType (p ≫ X ↘ Spec (.of k)))
  obtain ⟨e⟩ := nonempty_iso_quadraticCover_pushforward 2 f p a hs
  let F := adicConstant k 2 X
  let G := quadraticKummerPullback 2 f
  let H := adicConstant k 2 Y
  have he (n : ℕ) (hn : n ≠ 0) : altTrace H n - altTrace F n = altTrace G n := by
    have ht : altTrace H n = altTrace ((lowerStar p).obj H) n := by
      refine finsum_congr fun i ↦ ?_
      obtain ⟨b⟩ := nonempty_equiv_finitePushforward p H i
      exact congrArg (fun z : E ↦ (i.negOnePow : ℤ) • z) (b.trace_frobeniusEnd_pow n)
    have : Finite (FiniteField.galoisExtension k n) := Module.finite_of_finite k
    have := (X ↘ Spec (.of k)).finite_fieldPoints (FiniteField.galoisExtension k n)
    let := Fintype.ofFinite ((X ↘ Spec (.of k)).fieldPoints (FiniteField.galoisExtension k n))
    rw [ht, sub_eq_iff_eq_add, add_comm, altTrace_pos _ hn, altTrace_pos _ hn, altTrace_pos _ hn,
      finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ ↦ (traceFunction_eq_of_iso e n x).trans
      (traceFunction_biprod _ _ _ _)
  have h := (constant_series k Y).sub (constant_series k X)
  have hG : Series integers (altTrace G) := by
    have eq : (fun n ↦ altTrace H n - altTrace F n) = altTrace G := by
      funext n
      rcases eq_or_ne n 0 with rfl | hn
      · exact h.forget.eq_zero (geometric_series _) he
      exact he n hn
    rw [← eq]
    exact h
  have hF : IntegralTraces F := fun n _ x ↦ by
    unfold F
    rw [traceFunction_adicConstant]
    exact integers.one_mem
  apply sub_eq_zero.mp
  refine zero_of_integral_congruences (f := fun n ↦ altTrace G n - altTrace F n)
    (hG.sub (constant_series k X)) (by rw [altTrace_zero, altTrace_zero, Int.cast_sub])
    (trace_congruences G F ?_ hF ?_)
  · intro n hn x
    rcases kummer_sign f hn x with h | h
    · exact h.symm ▸ integers.one_mem
    · rw [show G = quadraticKummerPullback 2 f from rfl, h]
      exact integers.neg_mem integers.one_mem
  · intro n _ y x hy he'
    exact (kummer_even f y x hy he').trans (traceFunction_adicConstant _ _ _ _ _).symm

end Covers

section Interpolation

private lemma mul_series {f g : ℕ → E} (hf : Series ⊤ f) (hg : Series ⊤ g) :
    Series ⊤ fun n ↦ f n * g n := by
  obtain ⟨s, hs, he⟩ := hf
  simp_rw [he]
  clear he
  induction s using Multiset.induction_on with
  | empty => simpa using (Series.zero (R := ⊤))
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, add_mul]
    apply Series.add _ (ih fun b hb ↦ hs b (Multiset.mem_cons_of_mem hb))
    obtain ⟨t, ht, et⟩ := hg
    refine ⟨t.map (fun b ↦ (a.1 * b.1, a.2 * b.2)), ?_, ?_⟩
    · intro b hb
      obtain ⟨b, hb', rfl⟩ := Multiset.mem_map.mp hb
      exact ⟨mul_ne_zero (hs _ (Multiset.mem_cons_self _ _)).1 (ht b hb').1, trivial⟩
    · intro n
      dsimp only
      rw [et, ← Multiset.sum_map_mul_left]
      simp only [Multiset.map_map, Function.comp_apply, mul_pow]
      congr 2
      funext b
      ring

/-- Interpolation only constrains the positive degrees. -/
private def Vanishes (f : ℕ → E) : Prop :=
  ∃ g : ℕ → E, Series ⊤ g ∧ g 0 = 0 ∧ ∀ n : ℕ, n ≠ 0 → g n = f n

private lemma Vanishes.sub {f g : ℕ → E} (hf : Vanishes f) (hg : Vanishes g) :
    Vanishes fun n ↦ f n - g n := by
  obtain ⟨a, ha, h0, he⟩ := hf
  obtain ⟨b, hb, h1, he'⟩ := hg
  exact ⟨_, ha.sub hb, by simp [h0, h1], fun n hn ↦ by rw [he n hn, he' n hn]⟩

private lemma Vanishes.mul {f g : ℕ → E} (hf : Vanishes f) (hg : Series ⊤ g) :
    Vanishes fun n ↦ g n * f n := by
  obtain ⟨a, ha, h0, he⟩ := hf
  exact ⟨_, mul_series hg ha, by simp [h0], fun n hn ↦ by rw [he n hn]⟩

private lemma Vanishes.congr {f g : ℕ → E} (hf : Vanishes f)
    (h : ∀ n : ℕ, n ≠ 0 → f n = g n) : Vanishes g := by
  obtain ⟨a, ha, h0, he⟩ := hf
  exact ⟨a, ha, h0, fun n hn ↦ (he n hn).trans (h n hn)⟩

end Interpolation

open FiniteField

local instance extensionFintype (k : Type u) [Field k] [Finite k] (n : ℕ) :
    Fintype (galoisExtension k n) :=
  @Fintype.ofFinite _ (Module.finite_of_finite k)

local instance extensionDecidableEq (k : Type u) [Field k] [Finite k] (n : ℕ) :
    DecidableEq (galoisExtension k n) := Classical.decEq _

section AffineSums

open MvPolynomial

variable {k : Type u} [Field k] {ι : Type u} (P : MvPolynomial ι k)

local notation "B" => Spec (CommRingCat.of k)
local notation "A" => 𝔸(ι; B)
local notation "L" n:max => galoisExtension k n

private def polyFn : Γ(A, ⊤) :=
  eval₂Hom ((A ↘ B).appTop.hom.comp (Scheme.ΓSpecIso (.of k)).inv.hom)
    (AffineSpace.coord B) P

private def domainOpen : (A).Opens := (A).basicOpen (polyFn P)

private abbrev domainScheme := (domainOpen P).toScheme

private instance : IsAffine (domainScheme P) := (isAffineOpen_top (A)).basicOpen _

private instance : QuasiCompact (domainScheme P ↘ B) :=
  (quasiCompact_iff_compactSpace _).mpr inferInstance

private instance [Finite ι] : LocallyOfFiniteType (domainScheme P ↘ B) :=
  inferInstanceAs (LocallyOfFiniteType ((domainOpen P).ι ≫ (A) ↘ B))

private instance : IsSeparated (domainScheme P ↘ B) :=
  inferInstanceAs (IsSeparated ((domainOpen P).ι ≫ (A) ↘ B))

private lemma eval_polyFn {K : Type u} [Field K] [Algebra k K]
    (x : (A ↘ B).fieldPoints K) :
    (Scheme.ΓSpecIso (.of K)).hom.hom (x.val.appTop (polyFn P)) =
      aeval (AffineSpace.fieldPointsEquivPi ι k K x) P := by
  unfold polyFn
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [eval₂Hom_C, aeval_C, RingHom.comp_apply]
    rw [← CommRingCat.comp_apply _ x.val.appTop, ← Scheme.Hom.comp_appTop, x.property,
      ← CommRingCat.comp_apply, Scheme.ΓSpecIso_naturality, ← CommRingCat.comp_apply,
      Iso.inv_hom_id_assoc]
    rfl
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq, map_add]
  | mul_X p i hp =>
    rw [map_mul, map_mul, map_mul, hp, map_mul, aeval_X, eval₂Hom_X',
      AffineSpace.fieldPointsEquivPi_apply]

private def domainPoints (K : Type u) [Field K] [Algebra k K] :
    (domainScheme P ↘ B).fieldPoints K ≃ {x : ι → K // aeval x P ≠ 0} := by
  refine ((A ↘ B).fieldPointsOpensEquiv (domainOpen P) K).trans
    ((AffineSpace.fieldPointsEquivPi ι k K).subtypeEquiv ?_)
  intro x
  have h : x.val default ∈ domainOpen P ↔ IsUnit (x.val.appTop (polyFn P)) := by
    rw [← Scheme.Hom.mem_preimage, domainOpen, Scheme.preimage_basicOpen_top]
    refine ⟨fun hx ↦ Scheme.isUnit_of_le_basicOpen ?_, fun hu ↦ ?_⟩
    · intro w _
      rwa [Unique.eq_default w]
    · rw [Scheme.basicOpen_of_isUnit _ hu]
      trivial
  rw [h, ← MulEquiv.isUnit_map (Scheme.ΓSpecIso (.of K)).commRingCatIsoToRingEquiv]
  change IsUnit ((Scheme.ΓSpecIso (.of K)).hom.hom _) ↔ _
  rw [eval_polyFn, isUnit_iff_ne_zero]

variable [Finite k] [Fact (ringChar k ≠ 2)] [Fintype ι] [DecidableEq ι]

/-- The character sum and the number of nonvanishing tuples agree at exponent zero. -/
private lemma affine_sign :
    Vanishes fun n ↦ ∑ v : ι → L n,
      ((quadraticChar (L n) (aeval v P) : E) - (quadraticChar (L n) (aeval v P) : E) ^ 2) := by
  have hu : IsUnit ((domainOpen P).ι.appTop (polyFn P)) := (A).isUnit_ι_appTop_basicOpen _
  let f := gmOfUnit k _ hu
  have : f.IsOver (Spec (.of k)) := by unfold f; infer_instance
  let F := quadraticKummerPullback 2 f
  let G := adicConstant k 2 (domainScheme P)
  refine ⟨_, (geometric_series F).sub (geometric_series G), ?_, fun n hn ↦ ?_⟩
  · unfold F G
    rw [altTrace_zero, altTrace_zero, eulerChar_quadraticKummerPullback_at_two, sub_self]
  let e := domainPoints P (L n)
  let := Fintype.ofEquiv _ e.symm
  rw [altTrace_pos _ hn, altTrace_pos _ hn, finsum_eq_sum_of_fintype,
    finsum_eq_sum_of_fintype, ← Finset.sum_sub_distrib]
  dsimp only
  conv_rhs => rw [← Fintype.sum_subtype_add_sum_subtype (fun v ↦ aeval v P ≠ 0)]
  rw [Finset.sum_eq_zero (s := (Finset.univ : Finset {v : ι → L n // ¬aeval v P ≠ 0}))
    (fun i _ ↦ by simp [not_not.mp i.property]), add_zero]
  refine Fintype.sum_equiv e _ _ fun x ↦ ?_
  have hx : (gmPointsEquiv k _ (f.mapFieldPoints (L n) x)).val = aeval (e x).val P := by
    unfold f
    rw [gmPointsEquiv_val, Scheme.Hom.mapFieldPoints_coe, Scheme.Hom.comp_appTop,
      CommRingCat.comp_apply, gmOfUnit_coord]
    exact eval_polyFn P ((domainOpen P).ι.mapFieldPoints _ x)
  unfold F G
  rw [traceFunction_quadraticKummerPullback _ _ hn, hx, traceFunction_adicConstant,
    ← Int.cast_pow, quadraticChar_sq_one (e x).property, Int.cast_one]

end AffineSums

section Expansions

open MvPolynomial

variable {k : Type u} [Field k] [Finite k]

local notation "L" n:max => galoisExtension k n

private def consPoint {ι K : Type u} (x : K) (v : ι → K) : Option ι → K :=
  Equiv.piOptionEquivProd.symm (x, v)

private lemma sum_option {ι K : Type u} [Fintype ι] [DecidableEq ι] [Fintype K]
    (f : (Option ι → K) → E) :
    ∑ v, f v = ∑ x, ∑ v, f (consPoint x v) := by
  rw [← Equiv.sum_comp (Equiv.piOptionEquivProd (β := fun _ : Option ι ↦ K)).symm f,
    Fintype.sum_prod_type]
  rfl

private def signAt {n : ℕ} (x : L n) : E := quadraticChar (L n) x

private lemma sign_mul {n : ℕ} (x y : L n) :
    signAt (x * y) = signAt x * signAt y := by
  unfold signAt
  rw [map_mul, Int.cast_mul]

private lemma sign_zero {n : ℕ} : signAt (0 : L n) = 0 := by simp [signAt]

private lemma sign_square {n : ℕ} (x : L n) (hx : x ≠ 0) : signAt x ^ 2 = 1 := by
  unfold signAt
  rw [← Int.cast_pow, quadraticChar_sq_one hx, Int.cast_one]

private abbrev Family (k : Type u) [Field k] [Finite k] :=
  (n : ℕ) → galoisExtension k n → E

private def atom {ι : Type u} [Fintype ι] [DecidableEq ι] (P : MvPolynomial (Option ι) k) :
    Family k := fun _ x ↦ ∑ v : ι → _, signAt (aeval (consPoint x v) P)

/-- A finite linear combination of affine quadratic sums. The scalar sequences
may have arbitrary nonzero exponential bases, including boundary eigenvalues. -/
private inductive Expansion : Family k → Prop
  | basic {ι : Type u} [Fintype ι] [DecidableEq ι] (P : MvPolynomial (Option ι) k) :
      Expansion (atom P)
  | sub {f g : Family k} : Expansion f → Expansion g → Expansion (fun n x ↦ f n x - g n x)
  | scale {f : Family k} {b : ℕ → E} :
      Series ⊤ b → Expansion f → Expansion (fun n x ↦ b n * f n x)
  | congr {f g : Family k} :
      Expansion f → (∀ n : ℕ, n ≠ 0 → ∀ x, f n x = g n x) → Expansion g

private lemma Expansion.one : Expansion (k := k) (fun _ _ ↦ 1) := by
  refine (Expansion.basic (1 : MvPolynomial (Option PEmpty.{u + 1}) k)).congr ?_
  intro n _ x
  simp [atom, signAt]

private lemma Expansion.add {f g : Family k} (hf : Expansion f) (hg : Expansion g) :
    Expansion (fun n x ↦ f n x + g n x) := by
  have hz := (Expansion.one (k := k)).sub Expansion.one
  exact (hf.sub (hz.sub hg)).congr fun _ _ _ ↦ by simp

private def shift (a : k) : Family k := fun n x ↦ signAt (x - algebraMap k (L n) a)

private lemma Expansion.shift_mul {f : Family k} (hf : Expansion f) (a : k) :
    Expansion (fun n x ↦ shift a n x * f n x) := by
  induction hf with
  | @basic ι _ _ P =>
    refine (Expansion.basic ((X none - C a) * P)).congr ?_
    intro n _ x
    unfold atom shift
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [map_mul, sign_mul, map_sub, aeval_X, aeval_C]
    rfl
  | sub _ _ ih ig => exact (ih.sub ig).congr fun _ _ _ ↦ (mul_sub _ _ _).symm
  | scale hb _ ih => exact (ih.scale hb).congr fun _ _ _ ↦ mul_left_comm _ _ _
  | congr _ he ih => exact ih.congr fun n hn x ↦ by rw [he n hn x]

private def conv (f : Family k) : Family k :=
  fun n x ↦ ∑ t, f n t * signAt (x - t)

private lemma Expansion.convolution {f : Family k} (hf : Expansion f) : Expansion (conv f) := by
  induction hf with
  | @basic ι _ _ P =>
    refine (Expansion.basic (rename some P * (X none - X (some none)))).congr ?_
    intro n _ x
    unfold atom conv
    rw [sum_option]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [map_mul, sign_mul, aeval_rename, map_sub, aeval_X, aeval_X]
    rfl
  | sub _ _ ih ig =>
    exact (ih.sub ig).congr fun _ _ _ ↦ by simp only [conv, sub_mul, Finset.sum_sub_distrib]
  | scale hb _ ih =>
    exact (ih.scale hb).congr fun _ _ _ ↦ by simp only [conv, Finset.mul_sum, mul_assoc]
  | congr _ he ih => exact ih.congr fun n hn x ↦ by simp only [conv, he n hn]

variable [Fact (ringChar k ≠ 2)]

private lemma Expansion.shift_difference {f : Family k} (hf : Expansion f) (a : k) :
    Vanishes fun n ↦ ∑ x, (shift a n x * f n x - shift a n x ^ 2 * f n x) := by
  induction hf with
  | @basic ι _ _ P =>
    let R : MvPolynomial (Option ι) k := X none - C a
    refine ((affine_sign (R * P)).sub (affine_sign (R ^ 2 * P))).congr ?_
    intro n _
    rw [sum_option, sum_option, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    unfold atom
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    let w := consPoint x v
    have he : signAt (aeval w R) = shift a n x := by
      unfold R
      rw [map_sub, aeval_X, aeval_C]
      rfl
    change signAt (aeval w (R * P)) - signAt (aeval w (R * P)) ^ 2 -
      (signAt (aeval w (R ^ 2 * P)) - signAt (aeval w (R ^ 2 * P)) ^ 2) = _
    simp only [map_mul, map_pow, pow_two (aeval w R), sign_mul, he]
    by_cases hx : x - algebraMap k (L n) a = 0
    · simp [shift, hx, sign_zero]
    have hs : shift a n x ^ 2 = 1 := sign_square _ hx
    rw [← pow_two, mul_pow, hs, one_mul]
    ring
  | sub _ _ ih ig =>
    refine (ih.sub ig).congr fun n _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  | scale hb _ ih =>
    refine (ih.mul hb).congr fun n _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  | congr _ he ih => exact ih.congr fun n hn ↦ by simp only [he n hn]

end Expansions

section Regular

variable {k : Type u} [Field k] [Finite k] [Fact (ringChar k ≠ 2)]
  {S Z : Finset k}

local notation "L" n:max => galoisExtension k n

private def Good (S : Finset k) {n : ℕ} (x : L n) : Prop :=
  ∀ a ∈ S, x ≠ algebraMap k (L n) a

private def RegularExpansion (S : Finset k) (F : WeilSheaf k 2 (puncturedAffineLine k S)) :
    Prop :=
  ∃ f : Family k, Expansion f ∧ ∀ n : ℕ, n ≠ 0 → ∀ y,
    F.traceFunction n y = f n (puncturedAffineLinePointsEquiv k S (L n) y).val

private def mult (Z : Finset k) : Family k := fun n x ↦ ∏ a ∈ Z, shift a n x

omit [Fact (ringChar k ≠ 2)] in
private lemma Expansion.mult_mul {f : Family k} (hf : Expansion f) (Z : Finset k) :
    Expansion fun n x ↦ mult Z n x * f n x := by
  classical
  induction Z using Finset.induction_on with
  | empty => simpa [mult]
  | @insert a Z ha ih =>
    exact (ih.shift_mul a).congr fun _ _ _ ↦ by rw [mult, mult, Finset.prod_insert ha, mul_assoc]

omit [Fact (ringChar k ≠ 2)] in
private lemma mult_good {n : ℕ} {x : L n} (hx : Good S x) : mult S n x ^ 2 = 1 := by
  rw [mult, ← Finset.prod_pow]
  exact Finset.prod_eq_one fun a ha ↦ sign_square _ (sub_ne_zero.mpr (hx a ha))

omit [Fact (ringChar k ≠ 2)] in
private lemma mult_bad {n : ℕ} {x : L n} (hx : ¬Good S x) : mult S n x = 0 := by
  unfold Good at hx
  push Not at hx
  obtain ⟨a, ha, he⟩ := hx
  exact Finset.prod_eq_zero ha (show shift a n x = 0 by rw [shift, he, sub_self, sign_zero])

private lemma zero_extend {F : WeilSheaf k 2 (puncturedAffineLine k S)}
    (hf : RegularExpansion S F) :
    ∃ f : Family k, Expansion f ∧
      (∀ n : ℕ, n ≠ 0 → ∀ y,
        F.traceFunction n y = f n (puncturedAffineLinePointsEquiv k S (L n) y).val) ∧
      ∀ n : ℕ, ∀ x, ¬Good S x → f n x = 0 := by
  obtain ⟨f, hf, he⟩ := hf
  refine ⟨_, (hf.mult_mul S).mult_mul S, fun n hn y ↦ ?_, fun n x hx ↦ ?_⟩
  · rw [he n hn y, ← mul_assoc, ← pow_two,
      mult_good (puncturedAffineLinePointsEquiv k S (L n) y).property, one_mul]
  rw [mult_bad hx, zero_mul]

private lemma alt_sum {F : WeilSheaf k 2 (puncturedAffineLine k S)} {n : ℕ} (hn : n ≠ 0)
    (f : L n → E) (he : ∀ y, F.traceFunction n y =
      f (puncturedAffineLinePointsEquiv k S (L n) y).val) (hz : ∀ x, ¬Good S x → f x = 0) :
    altTrace F n = ∑ x, f x := by
  classical
  let e : _ ≃ {x : L n // Good S x} := puncturedAffineLinePointsEquiv k S (L n)
  let := Fintype.ofEquiv _ e.symm
  rw [altTrace_pos _ hn, finsum_eq_sum_of_fintype, ← Fintype.sum_subtype_add_sum_subtype
    (Good S) f, Finset.sum_eq_zero (s := (Finset.univ : Finset {x : L n // ¬Good S x}))
      (fun x _ ↦ hz _ x.property), add_zero]
  exact Fintype.sum_equiv e (F.traceFunction n) (fun x ↦ f x.val) (fun x ↦ he x)

private lemma RegularExpansion.twist {F : WeilSheaf k 2 (puncturedAffineLine k S)}
    (hf : RegularExpansion S F) {a : k} (ha : a ∈ S) :
    RegularExpansion S (KatzMC.kummerTwist (shiftToGm k S a ha) F) ∧
      compactlySupportedEulerChar (KatzMC.kummerTwist (shiftToGm k S a ha) F) =
        compactlySupportedEulerChar F := by
  obtain ⟨f, hf, he, hz⟩ := zero_extend hf
  let G := KatzMC.kummerTwist (shiftToGm k S a ha) F
  have hg (n : ℕ) (hn : n ≠ 0) (y) : G.traceFunction n y =
      (fun x ↦ shift a n x * f n x) (puncturedAffineLinePointsEquiv k S (L n) y).val := by
    unfold G
    rw [KatzMC.traceFunction_kummerTwist, he n hn y]
    exact congrArg (· * _) (traceFunction_shiftKummerOnPunctured_extension k 2 S a ha hn y)
  refine ⟨⟨_, hf.shift_mul a, hg⟩, ?_⟩
  obtain ⟨g, hgs, hg0, hge⟩ := hf.shift_difference a
  have h := ((geometric_series G).sub (geometric_series F)).eq_zero hgs (by
    intro n hn
    rw [hge n hn, alt_sum hn (fun x ↦ shift a n x * f n x) (hg n hn)
      (fun x hx ↦ by rw [hz n x hx, mul_zero]),
      alt_sum hn _ (he n hn) (hz n), ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    by_cases hx : Good S x
    · rw [show shift a n x ^ 2 = 1 from sign_square _ (sub_ne_zero.mpr (hx a ha)), one_mul]
    rw [hz n x hx, mul_zero, mul_zero])
  rw [hg0, altTrace_zero, altTrace_zero, sub_eq_zero] at h
  exact Int.cast_injective h

private lemma RegularExpansion.masked {F : WeilSheaf k 2 (puncturedAffineLine k S)}
    (hf : RegularExpansion S F) (hZ : Z ⊆ S) :
    RegularExpansion S (maskTwistOnPunctured S Z hZ F) ∧
      compactlySupportedEulerChar (maskTwistOnPunctured S Z hZ F) =
        compactlySupportedEulerChar F := by
  classical
  have h (n : ℕ) (hn : n ≠ 0) y :
      (maskTwistOnPunctured S Z hZ F).traceFunction n y =
        mult Z n (puncturedAffineLinePointsEquiv k S (L n) y).val * F.traceFunction n y := by
    rw [maskTwistOnPunctured, KatzMC.traceFunction_kummerTwist]
    exact congrArg (· * _) (traceFunction_maskKummerOnPunctured_extension k 2 S Z hZ hn y)
  constructor
  · obtain ⟨f, hf, he⟩ := hf
    exact ⟨_, hf.mult_mul Z, fun n hn y ↦ by rw [h n hn, he n hn]⟩
  induction Z using Finset.induction_on with
  | empty =>
    apply TameRH.eulerChar_galois_congr _ _ (RingEquiv.refl _)
    intro n hn y
    rw [RingEquiv.refl_apply, h n hn, mult, Finset.prod_empty, one_mul]
  | @insert a Z ha ih =>
    have ht := (Finset.insert_subset_iff.mp hZ).2
    have ha' := (Finset.insert_subset_iff.mp hZ).1
    have hm : RegularExpansion S (maskTwistOnPunctured S Z ht F) := by
      obtain ⟨f, hf, he⟩ := hf
      refine ⟨_, hf.mult_mul Z, fun n hn y ↦ ?_⟩
      rw [maskTwistOnPunctured, KatzMC.traceFunction_kummerTwist, he n hn]
      exact congrArg (· * _) (traceFunction_maskKummerOnPunctured_extension k 2 S Z ht hn y)
    have h' (n : ℕ) (hn : n ≠ 0) y :
        (maskTwistOnPunctured S Z ht F).traceFunction n y =
          mult Z n (puncturedAffineLinePointsEquiv k S (L n) y).val * F.traceFunction n y := by
      rw [maskTwistOnPunctured, KatzMC.traceFunction_kummerTwist]
      exact congrArg (· * _) (traceFunction_maskKummerOnPunctured_extension k 2 S Z ht hn y)
    refine Eq.trans ?_ ((hm.twist ha').2.trans (ih ht h'))
    apply TameRH.eulerChar_galois_congr _ _ (RingEquiv.refl _)
    intro n hn y
    rw [RingEquiv.refl_apply, h n hn, KatzMC.traceFunction_kummerTwist, h' n hn,
      mult, mult, Finset.prod_insert ha, mul_assoc]
    exact congrArg (· * _) (traceFunction_shiftKummerOnPunctured_extension k 2 S a ha' hn y).symm

private lemma RegularExpansion.initial {y : k} (hy : y ∈ S) :
    RegularExpansion S (shiftKummerOnPunctured k 2 S y hy) := by
  refine ⟨_, Expansion.one.shift_mul y, fun n hn x ↦ ?_⟩
  rw [mul_one]
  exact traceFunction_shiftKummerOnPunctured_extension _ _ _ _ _ hn x

end Regular

section Scalars

variable {k : Type u} [Field k] [Finite k] [Fact (ringChar k ≠ 2)]

local notation "L" n:max => galoisExtension k n

/-- The Gauss factor has a power-sum expansion by the trace formula on the
punctured line. Its eigenvalues need no integrality hypothesis. -/
private lemma gauss_series (ψ : AddChar k E) :
    ∃ g : ℕ → E, Series ⊤ g ∧ ∀ n : ℕ, n ≠ 0 → g n = quadGaussSum (ψ.compTrace (L n))⁻¹ := by
  let j := puncturedAffineLineIncl k {0}
  let F := (upperStar j).obj (artinSchreier ψ⁻¹ 1)
  let G := KatzMC.kummerTwist (shiftToGm k {0} 0 (Finset.mem_singleton_self _)) F
  refine ⟨_, geometric_series G, fun n hn ↦ ?_⟩
  unfold quadGaussSum
  apply alt_sum hn
  · intro y
    unfold G F
    rw [KatzMC.traceFunction_kummerTwist, traceFunction_upperStar,
      traceFunction_artinSchreier _ _ hn, map_one, one_mul]
    have h := traceFunction_shiftKummerOnPunctured_extension k 2 {0} 0
      (Finset.mem_singleton_self _) hn y
    rw [map_zero, sub_zero] at h
    refine congrArg₂ (· * ·) h ?_
    simp only [AddChar.inv_apply, AddChar.compTrace_apply, map_neg]
    rfl
  intro x hx
  have hx' : x = 0 := by simpa [Good] using hx
  simp [hx']

omit [Fact (ringChar k ≠ 2)] in
private lemma point_eq (a : k) (n : ℕ) :
    finitePointOfFieldPoint ((AffineSpace.fieldPointsEquiv k (L n)).symm
      (algebraMap k (L n) a)) =
    finitePointOfFieldPoint ((AffineSpace.fieldPointsEquiv k (L 1)).symm
      (algebraMap k (L 1) a)) := by
  have h (m : ℕ) :
      (finitePointOfFieldPoint ((AffineSpace.fieldPointsEquiv k (L m)).symm
        (algebraMap k (L m) a))).val ∈ Set.range (affineLineSection k a) := by
    rw [range_affineLineSection]
    let y := (AffineSpace.fieldPointsEquiv k (L m)).symm (algebraMap k (L m) a)
    change y.val (IsLocalRing.closedPoint (L m)) ∉ puncturedAffineLineOpen k {a}
    rw [Subsingleton.elim (IsLocalRing.closedPoint (L m)) (default : Spec (.of (L m))),
      mem_puncturedAffineLineOpen_iff]
    simp [y]
  obtain ⟨x, hx⟩ := h n
  obtain ⟨y, hy⟩ := h 1
  exact Subtype.ext (hx.symm.trans ((congrArg _ (Subsingleton.elim x y)).trans hy))

private lemma rational_series (F : WeilSheaf k 2 (affineLine k)) (a : k) :
    Series ⊤ fun n ↦ F.affineLineTraceFunction n (algebraMap k (L n) a) := by
  let x := (AffineSpace.fieldPointsEquiv k (L 1)).symm (algebraMap k (L 1) a)
  have hd := Nat.eq_one_of_dvd_one (degreeOver_finitePointOfFieldPoint_dvd x)
  have he (n : ℕ) :
      F.affineLineTraceFunction n (algebraMap k (L n) a) =
        LinearMap.trace E _ ((F.stalk (finitePointOfFieldPoint x)).frobeniusEnd ^ n) := by
    rw [affineLineTraceFunction, traceFunction_eq_trace, point_eq, hd, Nat.div_one]
  simp_rw [he]
  exact Series.trace _ (fun _ _ ↦ trivial)

end Scalars

section Direct

variable {k : Type u} [Field k] [Finite k] [Fact (ringChar k ≠ 2)]
  {S : Finset k} {F : WeilSheaf k 2 (puncturedAffineLine k S)}

local notation "L" n:max => galoisExtension k n

private lemma direct_trace [Fintype k] (hF : F.IsLisse) (n : ℕ)
    (y : (puncturedAffineLine k S ↘ Spec (.of k)).fieldPoints (L n)) :
    (puncturedDatum S F hF).directImage.affineLineTraceFunction n
      (puncturedAffineLinePointsEquiv k S (L n) y).val = F.traceFunction n y := by
  have he : (puncturedAffineLinePointsEquiv k S (L n) y).val =
      AffineSpace.fieldPointsEquiv k (L n)
        ((puncturedAffineLineIncl k S).mapFieldPoints _ y) := rfl
  rw [affineLineTraceFunction, he, Equiv.symm_apply_apply]
  exact traceFunction_directImage_mapFieldPoints (puncturedAffineLineIncl k S) F n y

omit [Fact (ringChar k ≠ 2)] in
private lemma patch {f g : Family k} (hf : Expansion f) (T : Finset k)
    (hs : ∀ a : k, Series ⊤ fun n ↦ g n (algebraMap k (L n) a)) :
    Expansion fun n x ↦
      if ∃ a ∈ T, x = algebraMap k (L n) a then g n x else f n x := by
  classical
  induction T using Finset.induction_on with
  | empty => simpa using hf
  | @insert a T ha ih =>
    have p := (Expansion.one (k := k)).sub ((Expansion.one.shift_mul a).shift_mul a)
    refine (((ih.shift_mul a).shift_mul a).add (p.scale (hs a))).congr ?_
    intro n _ x
    by_cases hx : x = algebraMap k (L n) a
    · subst x
      simp [shift, sign_zero]
    have hq : shift a n x ^ 2 = 1 := sign_square _ (sub_ne_zero.mpr hx)
    simp only [← mul_assoc (shift a n x), ← pow_two, hq, one_mul]
    simp [hx]

private lemma RegularExpansion.direct [Fintype k] (hf : RegularExpansion S F) (hF : F.IsLisse) :
    Expansion (puncturedDatum S F hF).directImage.affineLineTraceFunction := by
  obtain ⟨f, hf, he⟩ := hf
  let D := puncturedDatum S F hF
  refine (patch (g := D.directImage.affineLineTraceFunction) hf S
    (rational_series D.directImage)).congr ?_
  intro n hn x
  split
  · rfl
  next hx =>
    let p : {x : L n // ∀ a ∈ S, x ≠ algebraMap k (L n) a} :=
      ⟨x, fun a ha h ↦ hx ⟨a, ha, h⟩⟩
    obtain ⟨y, hy⟩ := (puncturedAffineLinePointsEquiv k S (L n)).surjective p
    have h := (direct_trace hF n y).trans (he n hn y)
    rw [hy] at h
    exact h.symm

private lemma RegularExpansion.of_direct [Fintype k] (hF : F.IsLisse)
    (hf : Expansion (puncturedDatum S F hF).directImage.affineLineTraceFunction) :
    RegularExpansion S F :=
  ⟨_, hf, fun n _ y ↦ (direct_trace hF n y).symm⟩

private lemma RegularExpansion.normalize (hf : RegularExpansion S F) (b : Eˣ) :
    RegularExpansion S (F.constantTwist b) := by
  obtain ⟨f, hf, he⟩ := hf
  exact ⟨_, hf.scale (Series.term 1 b.ne_zero trivial), fun n hn x ↦ by
    rw [traceFunction_constantTwist, he n hn x, one_mul]⟩

private lemma gm_correction {P : LisseOnDenseOpen k 2}
    (h : (gmOpen k : Set _) ⊆ Set.range P.j.base) (ψ : AddChar k E)
    {n : ℕ} (hn : n ≠ 0) (x : L n) :
    FiniteField.fourierTransform ψ (KatzMC.boundaryCorrection P n) x =
      P.kummerTwist.directImage.affineLineTraceFunction n 0 := by
  rw [FiniteField.fourierTransform, Finset.sum_eq_single_of_mem 0 (Finset.mem_univ _)]
  · rw [zero_mul, map_zero, AddChar.map_zero_eq_one, mul_one,
      ← KatzMC.affineLineTraceFunction_kummerTwist_sub P hn, quadraticChar_zero, Int.cast_zero,
      zero_mul, sub_zero]
  intro t _ ht
  have hy : KatzMC.boundaryCorrection P n t = 0 := by
    by_contra he
    have hm := KatzMC.support_boundaryCorrection P n he
    change finitePointOfFieldPoint ((AffineSpace.fieldPointsEquiv k (L n)).symm t) ∈
      KatzMC.boundaryPoints P at hm
    rw [boundaryPoints_eq_singleton_origin h, Set.mem_singleton_iff] at hm
    let y := (AffineSpace.fieldPointsEquiv k (L n)).symm t
    have ho : (affineLine.origin k).val ∈ (gmOpen k : Set _)ᶜ := by
      rw [complement_gm]; exact Set.mem_singleton _
    rw [← hm] at ho
    have hopen : gmOpen k = puncturedAffineLineOpen k {0} := by
      simp [gmOpen, puncturedAffineLineOpen, puncturePolynomial]
    apply ho
    change y.val (IsLocalRing.closedPoint (L n)) ∈ gmOpen k
    rw [hopen, Subsingleton.elim (IsLocalRing.closedPoint (L n)) (default : Spec (.of (L n))),
      mem_puncturedAffineLineOpen_iff]
    simp [y, ht]
  rw [hy, zero_mul]

private lemma Expansion.middle {D P W : LisseOnDenseOpen k 2} {ψ : AddChar k E}
    (hf : Expansion D.directImage.affineLineTraceFunction)
    (hp : D.IsFourierPartner ψ P) (hi : P.kummerTwist.IsFourierPartner ψ⁻¹ W)
    (h : (gmOpen k : Set _) ⊆ Set.range P.j.base) :
    Expansion W.directImage.affineLineTraceFunction := by
  obtain ⟨g, hg, he⟩ := gauss_series ψ
  have hs : Series ⊤ fun n ↦ P.kummerTwist.directImage.affineLineTraceFunction n 0 := by
    simpa only [map_zero] using rational_series P.kummerTwist.directImage 0
  refine ((hf.convolution.scale hg).sub (Expansion.one.scale hs)).congr ?_
  intro n hn x
  rw [he n hn, mul_one, KatzMC.affineLineTraceFunction_middleConvolution_eq_sub hp hi hn,
    fourierTransform_mul_quadraticChar_fourierTransform_galoisExtension Fact.out,
    gm_correction h _ hn]
  rfl

end Direct

section Rank

variable {k : Type u} [Field k] [Finite k] [Fact (ringChar k ≠ 2)]

local notation "L" n:max => galoisExtension k n

private lemma rational_zero (F : WeilSheaf k 2 (affineLine k)) (a : k) :
    F.affineLineTraceFunction 0 (algebraMap k (L 0) a) = (rationalStalkRank F a : E) := by
  let s := affineLineSection k a
  let G := (upperStar s).obj F
  have h := (rational_series F a).eq_zero
    (Series.trace G.globalSections (R := ⊤) (fun _ _ ↦ trivial)) (by
      intro n hn
      let p : (Spec (.of k) ↘ Spec (.of k)).fieldPoints (L n) :=
        ⟨Spec.map (CommRingCat.ofHom (algebraMap k (L n))), Category.comp_id _⟩
      have he : (AffineSpace.fieldPointsEquiv k (L n)).symm (algebraMap k (L n) a) =
          s.mapFieldPoints (L n) p := by
        apply (Equiv.symm_apply_eq _).mpr
        rw [AffineSpace.fieldPointsEquiv_apply, Scheme.Hom.mapFieldPoints_coe,
          Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
        unfold s affineLineSection
        rw [AffineSpace.homOfVector_appTop_coord]
        change _ = (Scheme.ΓSpecIso (.of (L n))).hom.hom
          ((Spec.map (CommRingCat.ofHom (algebraMap k (L n)))).appTop
            ((Scheme.ΓSpecIso (.of k)).inv.hom a))
        rw [← CommRingCat.comp_apply, Scheme.ΓSpecIso_naturality, ← CommRingCat.comp_apply,
          Iso.inv_hom_id_assoc]
        rfl
      rw [← traceFunction_spec_eq_trace_globalSections G n (Nat.one_le_iff_ne_zero.mpr hn) p,
        affineLineTraceFunction, he, ← traceFunction_upperStar])
  rw [pow_zero, LinearMap.trace_one] at h
  exact h

private lemma affine_sum (F : WeilSheaf k 2 (affineLine k)) {n : ℕ} (hn : n ≠ 0) :
    altTrace F n = ∑ x, F.affineLineTraceFunction n x := by
  let e := (AffineSpace.fieldPointsEquiv k (L n)).symm
  let := Fintype.ofEquiv _ e
  rw [altTrace_pos _ hn, finsum_eq_sum_of_fintype]
  exact (Equiv.sum_comp e (F.traceFunction n)).symm

private lemma scalar_sign [Fintype k] [DecidableEq k] (n : ℕ) (hn : n ≠ 0) :
    signAt (-1 : L n) = (quadraticChar k (-1) : E) ^ n := by
  unfold signAt
  rw [← map_one (algebraMap k (L n)), ← map_neg, quadratic_scalar Fact.out,
    finrank_galoisExtension _ _ hn, Int.cast_pow]

private lemma gauss_square {ψ : AddChar k E} (hψ : ψ ≠ 1)
    {g : ℕ → E} (hg : Series ⊤ g) (he : ∀ n : ℕ, n ≠ 0 →
      g n = quadGaussSum (ψ.compTrace (L n))⁻¹) : g 0 ^ 2 = 1 := by
  classical
  let := Fintype.ofFinite k
  let c := (quadraticChar k (-1) : E) * Nat.card k
  have hc : c ≠ 0 := mul_ne_zero (by
    rcases quadraticChar_dichotomy (neg_ne_zero.mpr (one_ne_zero' k)) with h | h <;> simp [h])
      (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  have h := (mul_series hg hg).eq_zero (Series.term 1 hc trivial) (by
    intro n hn
    have hk : ringChar (L n) ≠ 2 := by rw [← Algebra.ringChar_eq k]; exact Fact.out
    rw [he n hn, ← pow_two, quadGaussSum_sq hk (inv_ne_one.mpr (AddChar.compTrace_ne_one hψ)),
      one_mul, ← Nat.card_eq_fintype_card, nat_card_galoisExtension k n hn, Nat.cast_pow,
      ← show _ = (quadraticChar (L n) (-1) : E) from (scalar_sign (k := k) n hn).symm]
    exact (mul_pow _ _ _).symm)
  simpa only [sq, pow_zero, one_mul] using h

/-- Removing the quadratic sign from a convolution at a rational point omits
exactly the diagonal term. -/
private lemma conv_value {f : Family k} (hf : Expansion f) (a : k) {s t : ℕ → E}
    (hs : Series ⊤ s) (ht : Series ⊤ t)
    (hs' : ∀ n : ℕ, n ≠ 0 → s n = ∑ x, f n x)
    (ht' : ∀ n : ℕ, n ≠ 0 → t n = f n (algebraMap k (L n) a)) :
    ∃ g : ℕ → E, Series ⊤ g ∧ g 0 = s 0 - t 0 ∧ ∀ n : ℕ, n ≠ 0 →
        g n = conv f n (algebraMap k (L n) a) := by
  classical
  let := Fintype.ofFinite k
  obtain ⟨g, hg, h0, he⟩ := hf.shift_difference a
  have hc : (quadraticChar k (-1) : E) ≠ 0 := by
    rcases quadraticChar_dichotomy (neg_ne_zero.mpr (one_ne_zero' k)) with h | h <;> simp [h]
  let h := hs.sub ht
  refine ⟨_, mul_series (Series.term 1 hc trivial) (hg.add h), ?_, fun n hn ↦ ?_⟩
  · rw [h0, zero_add, pow_zero, one_mul, one_mul]
  rw [he n hn, one_mul, ← scalar_sign n hn, hs' n hn, ht' n hn]
  let t := algebraMap k (L n) a
  have eq : ∑ x, f n x - f n t = ∑ x, shift a n x ^ 2 * f n x := by
    rw [← Finset.sum_erase_eq_sub (Finset.mem_univ t)]
    symm
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ t)]
    have hz : shift a n t = 0 := by unfold t; rw [shift, sub_self, sign_zero]
    rw [hz, zero_pow (by decide : 2 ≠ 0), zero_mul, add_zero]
    exact Finset.sum_congr rfl fun x hx ↦ by
      rw [show shift a n x ^ 2 = 1 from sign_square _ (sub_ne_zero.mpr
        (Finset.mem_erase.mp hx).1), one_mul]
  rw [eq, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [sub_add_cancel, shift, ← mul_assoc, ← sign_mul, neg_one_mul, neg_sub, mul_comm]

end Rank

section Transfer

variable {k : Type u} [Field k] [Finite k] {d : ℕ}

local notation "L" n:max => galoisExtension k n
local notation "M" d:max n:max => galoisExtension (L d) n

private lemma extension_equiv (hd : d ≠ 0) (n : ℕ) (hn : n ≠ 0) :
    ∃ e : L(d * n) ≃+* M d n, ∀ a : k, e (algebraMap k _ a) =
      algebraMap (L d) _ (algebraMap k (L d) a) := by
  let := Algebra.compHom (M d n) (algebraMap k (L d))
  have : IsScalarTower k (L d) (M d n) := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  obtain ⟨φ⟩ := nonempty_algHom_of_finrank_dvd (F := k) (K := L(d * n)) («L» := M d n)
    (by rw [← Module.finrank_mul_finrank k (L d) (M d n), finrank_galoisExtension _ _ hd,
      finrank_galoisExtension _ _ hn, finrank_galoisExtension _ _ (mul_ne_zero hd hn)])
  have hb : Function.Bijective φ := by
    refine (Fintype.bijective_iff_injective_and_card φ).mpr ⟨φ.injective, ?_⟩
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
      nat_card_galoisExtension k _ (mul_ne_zero hd hn), nat_card_galoisExtension _ _ hn,
      nat_card_galoisExtension k _ hd, pow_mul]
  exact ⟨(AlgEquiv.ofBijective φ hb).toRingEquiv, φ.commutes⟩

private lemma sign_equiv {K : Type u} [Field K] [Finite K] {n m : ℕ}
    (e : L n ≃+* galoisExtension K m) (x : L n) :
    signAt (e x) = signAt x := by
  unfold signAt
  by_cases hx : x = 0
  · simp [hx]
  have he : IsSquare (e x) ↔ IsSquare x :=
    ⟨fun h ↦ by simpa using h.map e.symm, IsSquare.map e⟩
  by_cases hs : IsSquare x
  · rw [(quadraticChar_one_iff_isSquare (map_ne_zero_of_mem_nonZeroDivisors _ e.injective
      (mem_nonZeroDivisors_iff_ne_zero.mpr hx))).mpr (he.mpr hs),
      (quadraticChar_one_iff_isSquare hx).mpr hs]
  rw [quadraticChar_neg_one_iff_not_isSquare.mpr (mt he.mp hs),
    quadraticChar_neg_one_iff_not_isSquare.mpr hs]

private lemma Expansion.transfer {f : Family k} (hf : Expansion f) (hd : d ≠ 0)
    (e : ∀ n, n ≠ 0 → L(d * n) ≃+* M d n)
    (he : ∀ n hn (a : k), e n hn (algebraMap k _ a) =
      algebraMap (L d) _ (algebraMap k (L d) a)) :
    ∃ g : Family (L d), Expansion g ∧ ∀ n hn x, g n (e n hn x) = f (d * n) x := by
  induction hf with
  | @basic ι _ _ P =>
    refine ⟨_, Expansion.basic (P.map (algebraMap k (L d))), fun n hn x ↦ ?_⟩
    symm
    refine Fintype.sum_equiv (Equiv.piCongrRight (fun _ : ι ↦ (e n hn).toEquiv)) _ _ ?_
    intro v
    have h := MvPolynomial.map_aeval_eq_aeval_map (algebraMap k (L d)) (e n hn).toRingHom
      (RingHom.ext (fun a ↦ (he n hn a).symm)) P (consPoint x v)
    have hv : (fun i ↦ (e n hn).toRingHom (consPoint x v i)) =
        consPoint (e n hn x) (fun i ↦ e n hn (v i)) := by
      funext i
      cases i <;> rfl
    rw [hv] at h
    exact (sign_equiv (e n hn) _).symm.trans (congrArg signAt h)
  | sub _ _ ih ig =>
    obtain ⟨g, hg, eg⟩ := ih
    obtain ⟨h, hh, eh⟩ := ig
    exact ⟨_, hg.sub hh, fun n hn x ↦ by rw [eg n hn, eh n hn]⟩
  | scale hb _ ih =>
    obtain ⟨g, hg, eg⟩ := ih
    exact ⟨_, hg.scale (hb.dilate d), fun n hn x ↦ by rw [eg n hn]⟩
  | congr _ eq ih =>
    obtain ⟨g, hg, eg⟩ := ih
    exact ⟨g, hg, fun n hn x ↦ (eg n hn x).trans (eq _ (mul_ne_zero hd hn) x)⟩

private lemma image_point (a : L d)
    (n : ℕ) (e : L(d * n) ≃+* M d n) (he : ∀ t : k, e (algebraMap k _ t) =
      algebraMap (L d) _ (algebraMap k (L d) t)) :
    finitePointOfFieldPoint ((AffineSpace.fieldPointsEquiv k (L(d * n))).symm
      (e.symm (algebraMap (L d) _ a))) =
    finitePointOfFieldPoint ((AffineSpace.fieldPointsEquiv k (L d)).symm a) := by
  let φ := e.symm.toRingHom.comp (algebraMap (L d) (M d n))
  let p := (AffineSpace.fieldPointsEquiv k (L d)).symm a
  let q := Spec.map (CommRingCat.ofHom φ)
  have hφ : φ.comp (algebraMap k (L d)) = algebraMap k (L(d * n)) := by
    ext t
    exact (e.symm_apply_eq.mpr (he t).symm)
  let y : (affineLine k ↘ Spec (.of k)).fieldPoints (L(d * n)) :=
    ⟨q ≫ p.val, by
      rw [Category.assoc, p.property]
      unfold q
      rw [← Spec.map_comp]
      exact congrArg (fun f ↦ Spec.map (CommRingCat.ofHom f)) hφ⟩
  have hy : AffineSpace.fieldPointsEquiv k _ y = φ a := by
    have hp := (AffineSpace.fieldPointsEquiv k (L d)).apply_symm_apply a
    rw [← hp, AffineSpace.fieldPointsEquiv_apply, AffineSpace.fieldPointsEquiv_apply]
    change (Scheme.ΓSpecIso _).hom.hom ((q ≫ p.val).appTop _) = _
    rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
    unfold q
    rw [← CommRingCat.comp_apply, Scheme.ΓSpecIso_naturality, CommRingCat.comp_apply]
    rfl
  rw [show e.symm (algebraMap (L d) _ a) = φ a from rfl, ← hy, Equiv.symm_apply_apply]
  exact Subtype.ext (congrArg p.val.base (Subsingleton.elim (q.base _) _))

end Transfer

section Stalks

variable {k : Type u} [Field k] [Finite k] [Fact (ringChar k ≠ 2)]
  {D P W : LisseOnDenseOpen k 2} {ψ : AddChar k E}

local notation "L" n:max => galoisExtension k n
local notation "M" d:max n:max => galoisExtension (L d) n
local notation "π₀" => (affineLine k ↘ Spec (CommRingCat.of k))

private lemma closed_conv (F : WeilSheaf k 2 (affineLine k))
    (hf : Expansion F.affineLineTraceFunction) (z : (affineLine k).finitePoints) :
    let d := (π₀).degreeOver z.val
    ∃ (a : ∀ n, L(d * n)) (b : ℕ → E), Series ⊤ b ∧
      b 0 = (compactlySupportedEulerChar F : E) - Module.finrank E (F.stalk z).carrier ∧
      ∀ n : ℕ, n ≠ 0 → b n = conv F.affineLineTraceFunction (d * n) (a n) ∧
        finitePointOfFieldPoint ((AffineSpace.fieldPointsEquiv k _).symm (a n)) = z := by
  let d := (π₀).degreeOver z.val
  have hd : d ≠ 0 := (π₀).degreeOver_ne_zero z.property
  obtain ⟨p, hp⟩ := (π₀).exists_fieldPoints_base_eq_of_degreeOver_dvd hd z.property dvd_rfl
  let y := AffineSpace.fieldPointsEquiv k (L d) p
  choose e he using extension_equiv (k := k) hd
  obtain ⟨g, hg, eg⟩ := hf.transfer hd e he
  let a (n : ℕ) : L(d * n) :=
    if hn : n ≠ 0 then (e n hn).symm (algebraMap (L d) (M d n) y) else 0
  have ha (n : ℕ) (hn : n ≠ 0) :
      finitePointOfFieldPoint ((AffineSpace.fieldPointsEquiv k _).symm (a n)) = z := by
    unfold a
    rw [dite_eq_left hn, image_point y n (e n hn) (he n hn)]
    unfold y
    rw [Equiv.symm_apply_apply]
    exact Subtype.ext hp
  have : Fact (ringChar (L d) ≠ 2) := ⟨by rw [← Algebra.ringChar_eq k]; exact Fact.out⟩
  have ht := Series.trace (F.stalk z) (R := ⊤) (fun _ _ ↦ trivial)
  obtain ⟨b, hb, hb0, eb⟩ := conv_value hg y ((geometric_series F).dilate d) ht (by
    intro n hn
    rw [affine_sum F (mul_ne_zero hd hn)]
    exact Fintype.sum_equiv (e n hn).toEquiv _ _ fun x ↦ (eg n hn x).symm) (by
    intro n hn
    have h := F.traceFunction_eq_trace_frobeniusEnd_stalk_pow (d * n)
      ((AffineSpace.fieldPointsEquiv k _).symm (a n)) z (congrArg Subtype.val (ha n hn))
    rw [Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hd)] at h
    rw [← h, ← show e n hn (a n) = algebraMap (L d) (M d n) y by
      unfold a
      rw [dite_eq_left hn, RingEquiv.apply_symm_apply], eg n hn]
    rfl)
  refine ⟨a, b, hb, ?_, fun n hn ↦ ⟨?_, ha n hn⟩⟩
  · rw [hb0, mul_zero, altTrace_zero, pow_zero, LinearMap.trace_one]
  rw [eb n hn]
  symm
  unfold conv
  refine Fintype.sum_equiv (e n hn).toEquiv _ _ fun t ↦ ?_
  change _ = g n (e n hn t) * signAt (algebraMap (L d) (M d n) y - e n hn t)
  rw [eg n hn]
  have hh : e n hn (a n) = algebraMap (L d) (M d n) y := by
    unfold a
    rw [dite_eq_left hn, RingEquiv.apply_symm_apply]
  rw [← hh, ← map_sub, sign_equiv]

/-- The rank increment is constant at every closed point, including singular points. -/
private lemma rank_balance (hψ : ψ ≠ 1) (hf : Expansion D.directImage.affineLineTraceFunction)
    (hp : D.IsFourierPartner ψ P) (hi : P.kummerTwist.IsFourierPartner ψ⁻¹ W)
    (h : (gmOpen k : Set _) ⊆ Set.range P.j.base) (z : (affineLine k).finitePoints) :
    Module.finrank E (W.directImage.stalk z).carrier +
      Module.finrank E (P.kummerTwist.directImage.stalk (affineLine.origin k)).carrier =
    Module.finrank E (D.directImage.stalk z).carrier +
      Module.finrank E (P.directImage.stalk (affineLine.origin k)).carrier := by
  let d := (π₀).degreeOver z.val
  have hd : d ≠ 0 := (π₀).degreeOver_ne_zero z.property
  obtain ⟨a, b, hb, hb0, eb⟩ := closed_conv D.directImage hf z
  obtain ⟨g, hg, eg⟩ := gauss_series ψ
  have ho := Series.trace (W.directImage.stalk z) (R := ⊤) (fun _ _ ↦ trivial)
  have ht := Series.trace (P.kummerTwist.directImage.stalk (affineLine.origin k))
    (R := ⊤) (fun _ _ ↦ trivial)
  have he := (ho.add (ht.dilate d)).eq_zero (mul_series (hg.dilate d) hb) (by
    intro n hn
    have hn' := mul_ne_zero hd hn
    obtain ⟨hconv, ha⟩ := eb n hn
    have hw := W.directImage.traceFunction_eq_trace_frobeniusEnd_stalk_pow (d * n)
      ((AffineSpace.fieldPointsEquiv k _).symm (a n)) z (congrArg Subtype.val ha)
    rw [Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hd)] at hw
    change W.directImage.affineLineTraceFunction (d * n) (a n) = _ at hw
    rw [← hw, ← origin_trace, eg _ hn', hconv,
      KatzMC.affineLineTraceFunction_middleConvolution_eq_sub hp hi hn',
      fourierTransform_mul_quadraticChar_fourierTransform_galoisExtension Fact.out,
      gm_correction h _ hn', sub_add_cancel]
    rfl)
  rw [mul_zero, hb0, eulerChar_directImage_fourierPartner hp, pow_zero, pow_zero,
    LinearMap.trace_one, LinearMap.trace_one, Int.cast_neg, Int.cast_natCast] at he
  have hsq := congrArg (· ^ 2) he
  rw [mul_pow, gauss_square hψ hg eg, one_mul, sub_eq_add_neg, ← neg_add, neg_sq,
    add_comm
    (Module.finrank E (P.directImage.stalk (affineLine.origin k)).carrier : E)] at hsq
  rw [← Nat.cast_add, ← Nat.cast_add, ← Nat.cast_pow, ← Nat.cast_pow] at hsq
  exact Nat.pow_left_injective (by decide : 2 ≠ 0) (Nat.cast_injective hsq)

end Stalks

section Propagation

variable {k : Type u} [Field k] [Fintype k] [Fact (ringChar k ≠ 2)]
  {S : Finset k} {F G : WeilSheaf k 2 (puncturedAffineLine k S)}
  {hF : F.IsLisse} {hG : G.IsLisse} {P : LisseOnDenseOpen k 2} {ψ : AddChar k E}

private def originRank (P : LisseOnDenseOpen k 2) : ℕ :=
  Module.finrank E (P.directImage.stalk (affineLine.origin k)).carrier

private lemma point_rank (H : WeilSheaf k 2 (affineLine k)) (a : k) :
    rationalStalkRank H a = Module.finrank E (H.stalk (linePoint a)).carrier := by
  have h := rational_zero H a
  rw [affineLineTraceFunction, traceFunction_eq_trace, point_eq, Nat.zero_div, pow_zero,
    LinearMap.trace_one] at h
  exact Nat.cast_injective h.symm

private lemma rank_open (hf : RegularExpansion S F) (hψ : ψ ≠ 1)
    (hp : (puncturedDatum S F hF).IsFourierPartner ψ P)
    (hi : P.kummerTwist.IsFourierPartner ψ⁻¹ (puncturedDatum S G hG))
    (h : (gmOpen k : Set _) ⊆ Set.range P.j.base) (z : (puncturedAffineLine k S).finitePoints) :
    Module.finrank E (G.stalk z).carrier + originRank P.kummerTwist =
      Module.finrank E (F.stalk z).carrier + originRank P := by
  let j := puncturedAffineLineIncl k S
  let x := j.mapFinitePoints z
  have eq := rank_balance hψ (hf.direct hF) hp hi h x
  obtain ⟨e⟩ := nonempty_equiv_stalk_directImage j G z x rfl
  obtain ⟨f⟩ := nonempty_equiv_stalk_directImage j F z x rfl
  rw [← e.toLinearEquiv.finrank_eq, ← f.toLinearEquiv.finrank_eq]
  exact eq

/-- Excision and the constant change of stalk rank propagate the tame Euler
identity through the transform, independently of the value of the new rank. -/
private lemma propagate_euler (hf : RegularExpansion S F) (hψ : ψ ≠ 1)
    (hp : (puncturedDatum S F hF).IsFourierPartner ψ P)
    (hi : P.kummerTwist.IsFourierPartner ψ⁻¹ (puncturedDatum S G hG))
    (h : (gmOpen k : Set _) ⊆ Set.range P.j.base) (z : (puncturedAffineLine k S).finitePoints)
    (he : compactlySupportedEulerChar F = (1 - (S.card : ℤ)) *
      Module.finrank E (F.stalk z).carrier) :
    compactlySupportedEulerChar G = (1 - (S.card : ℤ)) *
      Module.finrank E (G.stalk z).carrier := by
  let D := puncturedDatum S F hF
  let W := puncturedDatum S G hG
  have eq (a : k) :
      (rationalStalkRank W.directImage a : ℤ) =
        rationalStalkRank D.directImage a + ((originRank P : ℤ) - originRank P.kummerTwist) := by
    rw [point_rank, point_rank]
    have b : Module.finrank E (W.directImage.stalk (linePoint a)).carrier +
        originRank P.kummerTwist = Module.finrank E (D.directImage.stalk (linePoint a)).carrier +
        originRank P := rank_balance hψ (hf.direct hF) hp hi h (linePoint a)
    omega
  have hr := rank_open hf hψ hp hi h z
  have hr' : (Module.finrank E (G.stalk z).carrier : ℤ) =
      Module.finrank E (F.stalk z).carrier + ((originRank P : ℤ) - originRank P.kummerTwist) := by
    omega
  have hd : compactlySupportedEulerChar F = -(originRank P : ℤ) -
      ∑ a ∈ S, (rationalStalkRank D.directImage a : ℤ) := by
    rw [show -(originRank P : ℤ) = compactlySupportedEulerChar D.directImage from
      (eulerChar_directImage_fourierPartner hp).symm]
    exact compactlySupportedEulerChar_puncturedAffineLine F
  have hw : compactlySupportedEulerChar G = -(originRank P.kummerTwist : ℤ) -
      ∑ a ∈ S, (rationalStalkRank W.directImage a : ℤ) := by
    rw [show -(originRank P.kummerTwist : ℤ) = compactlySupportedEulerChar W.directImage from
      (eulerChar_directImage_inverse (inv_ne_one.mpr hψ) hi).symm]
    exact compactlySupportedEulerChar_puncturedAffineLine G
  simp_rw [eq] at hw
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at hw
  rw [hr']
  linarith only [hw, hd, he]

end Propagation

universe v

section PureRank

open Filter

private lemma card_le_of_powers {α : Type*} [Fintype α] (z : α → ℂ) {R r C : ℝ}
    {b : ℕ} (hR : 0 < R) (hr : 0 ≤ r) (hr' : r < 1) (hz : ∀ i, ‖z i‖ = R)
    (h : ∀ n : ℕ, n ≠ 0 → ‖∑ i, z i ^ n‖ ≤ (b + C * r ^ n) * R ^ n) :
    Fintype.card α ≤ b := by
  classical
  let v := fun i ↦ z i / (R : ℂ)
  have hv (i) : ‖v i‖ = 1 := by
    rw [show v i = _ / _ from rfl, norm_div, hz, Complex.norm_real, Real.norm_of_nonneg hR.le,
      div_self hR.ne']
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one hr hr').const_mul C
  rw [mul_zero] at ht
  obtain ⟨D, hD⟩ := eventually_atTop.mp ((eventually_ge_atTop 1).and
    (ht.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))))
  obtain ⟨L, -, φ, hφ, hlim⟩ := tendsto_subseq_of_bounded
    (Metric.isBounded_closedBall (x := (0 : α → ℂ)) (r := 1))
    (x := fun n i ↦ v i ^ n) (fun n ↦ by
      rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
      intro i
      rw [norm_pow, hv, one_pow])
  let ε := 1 / (2 * ((Fintype.card α : ℝ) + 1))
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff'.mp hlim.cauchySeq ε (by unfold ε; positivity)
  have hadd := hφ.add_le_nat D N
  let d := φ (D + N) - φ N
  obtain ⟨hd, hc⟩ := hD d (by unfold d; omega)
  have hre (i) : 1 - ε ≤ (v i ^ d).re := by
    have h₁ := hN (D + N) (by omega)
    rw [dist_eq_norm] at h₁
    have h₂ := (norm_le_pi_norm (((fun n i ↦ v i ^ n) ∘ φ) (D + N) -
      ((fun n i ↦ v i ^ n) ∘ φ) N) i).trans_lt h₁
    have he : φ (D + N) = φ N + d := by unfold d; omega
    simp only [Pi.sub_apply, Function.comp_apply, he, pow_add, ← mul_sub_one, norm_mul,
      norm_pow, hv, one_pow, one_mul] at h₂
    have h₃ := Complex.abs_re_le_norm (v i ^ d - 1)
    rw [Complex.sub_re, Complex.one_re] at h₃
    linarith [neg_abs_le ((v i ^ d).re - 1)]
  have hle : ‖∑ i, v i ^ d‖ ≤ b + C * r ^ d := by
    simp only [v, div_pow, ← Finset.sum_div, norm_div, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg hR.le]
    exact (div_le_iff₀ (pow_pos hR _)).mpr (h d (by omega))
  have hs := (Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ hre i).trans
    ((Complex.re_sum _ _).symm.le.trans ((Complex.re_le_norm _).trans hle))
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hs
  have hε : Fintype.card α * ε < 1 / 2 := by
    unfold ε
    field_simp
    linarith
  by_contra! hh
  have h₂ : (b : ℝ) + 1 ≤ Fintype.card α := by exact_mod_cast hh
  linarith

private def tnorm (ι : E →+* ℂ) (A : FrobeniusModule.{u} E) (n : ℕ) : ℝ :=
  ‖ι (LinearMap.trace E _ (A.frobeniusEnd ^ n))‖

private lemma rank_le (ι : E →+* ℂ) {A : FrobeniusModule.{u} E} {q : ℕ} (hq : 0 < q)
    {w r C : ℝ} {b m : ℕ} (hw : A.IsPureOfWeight ι q w) (hr : 0 ≤ r) (hr' : r < 1)
    (h : ∀ n : ℕ, n ≠ 0 → tnorm ι A (m * n) ≤
      (b + C * r ^ n) * (((q : ℝ) ^ (w / 2)) ^ m) ^ n) :
    Module.finrank E A.carrier ≤ b := by
  classical
  let S := A.frobeniusEnd.charpoly.roots
  have ht (i : S) : ‖ι (i : E)‖ = (q : ℝ) ^ (w / 2) :=
    hw i ((Module.End.hasEigenvalue_iff_isRoot_charpoly _ _).mpr
      ((Polynomial.mem_roots (LinearMap.charpoly_monic _).ne_zero).mp
        (Multiset.count_pos.mp (Nat.zero_lt_of_lt i.snd.isLt))))
  rw [← LinearMap.charpoly_natDegree A.frobeniusEnd, (IsAlgClosed.splits _).natDegree_eq_card_roots,
    ← Multiset.card_coe]
  refine card_le_of_powers (fun i : S ↦ ι (i : E) ^ m) (C := C)
    (R := ((q : ℝ) ^ (w / 2)) ^ m) (by positivity) hr hr' (fun i ↦ by rw [norm_pow, ht]) ?_
  intro n hn
  have he : ∑ i : S, (ι (i : E) ^ m) ^ n = (S.map fun x ↦ (ι x ^ m) ^ n).sum := by
    rw [← Multiset.map_univ]
    rfl
  rw [he]
  have ht := h n hn
  rw [tnorm, LinearMap.trace_pow_eq_sum_pow_roots_charpoly, map_multiset_sum] at ht
  simpa only [Multiset.map_map, Function.comp_def, map_pow, pow_mul, S] using ht

private lemma equal_ranks (ι : E →+* ℂ) {A : FrobeniusModule.{u} E} {H : FrobeniusModule.{v} E}
    {q m : ℕ} {C : ℝ}
    (hq : 1 < q) (ha : A.IsPureOfWeight ι q 2) (hh : H.IsPureOfWeight ι (q ^ m) 1)
    (hm : m ≠ 0) (h : ∀ n : ℕ, n ≠ 0 →
      |tnorm ι A (m * n) - Real.sqrt (q ^ m : ℝ) ^ n * tnorm ι H n| ≤
        C * Real.sqrt (q ^ m : ℝ) ^ n) :
    Module.finrank E A.carrier = Module.finrank E H.carrier := by
  let R := Real.sqrt (q ^ m : ℝ)
  have hR : 1 < R := (Real.lt_sqrt zero_le_one).mpr (by
    rw [one_pow]; exact_mod_cast Nat.one_lt_pow hm hq)
  have hp : 0 < R := by linarith
  have hi := inv_lt_one_of_one_lt₀ hR
  have he (n : ℕ) : ((q : ℝ) ^ (m * n)) = R ^ n * R ^ n := by
    rw [← mul_pow, ← sq, Real.sq_sqrt (by positivity), pow_mul]
  apply le_antisymm
  · apply rank_le ι (by omega) ha (inv_nonneg.mpr hp.le) hi (C := C) (m := m)
    intro n hn
    have h₁ : tnorm ι H n ≤ Module.finrank E H.carrier * R ^ n := by
      simpa only [tnorm, R, Nat.cast_pow, ← Real.sqrt_eq_rpow] using
        hh.hasWeightsAtMost.norm_map_trace_frobeniusEnd_pow_le n
    have h₂ : tnorm ι A (m * n) - R ^ n * tnorm ι H n ≤ C * R ^ n :=
      (abs_le.mp (h n hn)).2
    rw [div_self (by norm_num : (2 : ℝ) ≠ 0), Real.rpow_one, ← pow_mul, he, inv_pow]
    have h₃ := mul_le_mul_of_nonneg_left h₁ (pow_pos hp n).le
    field_simp
    linarith
  apply rank_le ι (by positivity) hh (inv_nonneg.mpr hp.le) hi (C := C) (m := 1)
  intro n hn
  have h₁ : tnorm ι A (m * n) ≤ Module.finrank E A.carrier * (R ^ n * R ^ n) := by
    simpa only [tnorm, div_self (by norm_num : (2 : ℝ) ≠ 0), Real.rpow_one, he] using
      ha.hasWeightsAtMost.norm_map_trace_frobeniusEnd_pow_le (m * n)
  have h₂ : -(C * R ^ n) ≤ tnorm ι A (m * n) - R ^ n * tnorm ι H n :=
    (abs_le.mp (h n hn)).1
  rw [one_mul, Nat.cast_pow, ← Real.sqrt_eq_rpow, pow_one, inv_pow]
  apply (mul_le_mul_iff_right₀ (pow_pos hp n)).mp
  change R ^ n * _ ≤ R ^ n * ((_ + C * (R ^ n)⁻¹) * R ^ n)
  field_simp
  apply (mul_le_mul_iff_right₀ (pow_pos hp n)).mp
  linarith

end PureRank

section CoverRank

open TameEulerChar

variable {k : Type u} [Field k] [Finite k] [Fact (ringChar k ≠ 2)]
  {T : Finset k}

local notation "L" n:max => galoisExtension k n

/-- The full sum differs from the pure trace of a smooth proper curve by a
uniformly bounded boundary contribution. -/
private lemma cover_trace (ι : E →+* ℂ) (ht : T.Nonempty) :
    ∃ (H : FrobeniusModule.{u+1} E) (C : ℝ), H.IsPureOfWeight ι (Nat.card k) 1 ∧
      Module.finrank E H.carrier = 2 * ((T.card - 1) / 2) ∧
      ∀ n : ℕ, n ≠ 0 → |‖ι (∑ x, mult T n x)‖ - tnorm ι H n| ≤ C := by
  classical
  have hs : T ⊆ T := Finset.Subset.refl _
  obtain ⟨X, Z, _, _, j, i, _, _, _, _, _, _, _, hij, _, _, hg, -⟩ :=
    exists_maskCover_compactification 2 hs ht
  let H := (adicConstant k 2 X).cohomology 1
  let B := (adicConstant k 2 Z).cohomology 0
  have hc := isPureOfWeightOver_cohomology_adicConstant k 2 X 1 ι 1
  have hz := isPureOfWeightOver_cohomology_adicConstant k 2 Z 0 ι 0
  rw [Int.cast_one] at hc
  rw [Int.cast_zero] at hz
  refine ⟨H, 1 + T.card + Module.finrank E B.carrier, hc, ?_, fun n hn ↦ ?_⟩
  · rw [show H = _ from rfl, finrank_h1_constant_properCurve, hg]
  have hm := Nat.one_le_iff_ne_zero.mpr hn
  have h := count_openClosed (k := k) 2 j i hij n
  rw [Scheme.pointCount_eq_one_sub_trace_add_of_curve hm, count_cover 2 hs ht hm,
    pointCount_eq_sum_trace_cohomology k 2 Z 0 hm] at h
  simp only [Nat.mul_zero, zero_add, Finset.sum_range_one, pow_zero, one_mul] at h
  let F := maskKummerOnPunctured k 2 T T hs
  have hf := sum_traceFunction_eq_neg_trace_h1 (isLisse_maskKummerOnPunctured k 2 T T hs)
    (subsingleton_geometricCoinvariants_maskKummer k 2 T T hs ht) hn
  have he : (∑ x, mult T n x) = ∑ᶠ y, F.traceFunction n y := by
    let e : _ ≃ {x : L n // Good T x} := puncturedAffineLinePointsEquiv k T (L n)
    let := Fintype.ofEquiv _ e.symm
    rw [finsum_eq_sum_of_fintype, ← Fintype.sum_subtype_add_sum_subtype (Good T) (mult T n),
      Finset.sum_eq_zero (s := (Finset.univ : Finset {x : L n // ¬Good T x}))
        (fun x _ ↦ mult_bad x.property), add_zero]
    symm
    refine Fintype.sum_equiv e _ _ fun y ↦ ?_
    exact traceFunction_maskKummerOnPunctured_extension k 2 T T hs hn y
  have he' : (∑ x, mult T n x) - -LinearMap.trace E _ (H.frobeniusEnd ^ n) =
      (1 + (T.card : E)) - LinearMap.trace E _ (B.frobeniusEnd ^ n) := by
    rw [he, hf]
    unfold H B
    linear_combination -h
  have hb : tnorm ι B n ≤ Module.finrank E B.carrier := by
    simpa only [tnorm, B, zero_div, Real.rpow_zero, one_pow, mul_one] using
      hz.hasWeightsAtMost.norm_map_trace_frobeniusEnd_pow_le n
  unfold tnorm at *
  rw [← norm_neg (ι (LinearMap.trace E _ (H.frobeniusEnd ^ n))), ← map_neg]
  refine (abs_norm_sub_norm_le _ _).trans ?_
  rw [← map_sub, he', map_sub, map_add, map_one, map_natCast]
  refine (norm_sub_le _ _).trans (add_le_add ?_ hb)
  simpa using norm_add_le (1 : ℂ) (T.card : ℂ)

end CoverRank

section FirstRank

variable {k : Type u} [Field k] [Fintype k] [DecidableEq k] [Fact (ringChar k ≠ 2)]
  {S Z : Finset k} {y : k} {ψ : AddChar k E} {P W : LisseOnDenseOpen k 2}

local notation "L" n:max => galoisExtension k n
local notation "M" d:max n:max => galoisExtension (L d) n
local notation "π₀" => (affineLine k ↘ Spec (CommRingCat.of k))

private lemma sqrt_power {q : ℝ} (hq : 0 ≤ q) (n : ℕ) :
    Real.sqrt (q ^ n) = Real.sqrt q ^ n := by
  rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_natCast_mul hq,
    ← Real.rpow_mul_natCast hq, mul_comm (n : ℝ)]

private lemma first_conv (hZ : Z ⊆ S) (hy : y ∈ S) (hyZ : y ∉ Z)
    (ι : E →+* ℂ) {n : ℕ} (hn : n ≠ 0) (x : L n) :
    |‖ι (conv (firstInput hZ hy).directImage.affineLineTraceFunction n x)‖ -
      ‖ι (conv (mult (insert y Z)) n x)‖| ≤ S.card * (2 : ℝ) := by
  let D := firstInput hZ hy
  let T := insert y Z
  have e (t : L n) : ι (mult T n t) = (mask (T.image (algebraMap k (L n))) t : ℂ) := by
    rw [mask, Finset.prod_image (algebraMap k (L n)).injective.injOn]
    simp only [mult, shift, signAt, map_prod, map_intCast, Complex.ofReal_prod,
      Complex.ofReal_intCast]
  have hi := isIrreducibleLisse_of_geometricallyIrreducible (first_geometric hZ hy)
  obtain ⟨z, -⟩ := D.sheaf.exists_nontrivial_stalk_of_not_isZero hi.2.1
  have hr (a) : Module.finrank E (D.directImage.stalk a).carrier ≤ 1 := by
    refine (finrank_stalk_directImage_le D z _).trans_eq ?_
    exact (finrank_stalk_maskTwistOnPunctured _ _ _ _ z).trans
      (finrank_stalk_shiftKummerOnPunctured k 2 S y hy z)
  refine (abs_norm_sub_norm_le _ _).trans ?_
  rw [← map_sub, conv, conv, ← Finset.sum_sub_distrib, map_sum,
    ← Finset.sum_subset (Finset.subset_univ (S.image (algebraMap k (L n)))) (by
      intro t _ ht
      rw [← sub_mul, map_mul, map_sub, first_trace hZ hy hyZ ι hn t ht, e,
        show T = insert y Z from rfl, sub_self, zero_mul])]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ ↦ (2 : ℝ)) ?_).trans ?_)
  · intro t _
    have h₁ : ‖ι (D.directImage.affineLineTraceFunction n t)‖ ≤ 1 := by
      simpa only [zero_div, Real.rpow_zero, one_pow] using
        rank_one_bound D (first_pure hZ hy ι) hr n t
    have h₂ : ‖ι (mult T n t)‖ ≤ 1 := by
      rw [e, Complex.norm_real, Real.norm_eq_abs]
      exact abs_mask_le_one _ _
    have h₃ : ‖ι (signAt (x - t))‖ ≤ 1 := by
      rcases quadraticChar_isQuadratic (L n) (x - t) with h | h | h <;> simp [signAt, h]
    rw [← sub_mul, map_mul, norm_mul, map_sub]
    refine (mul_le_of_le_one_right (norm_nonneg _) h₃).trans ((norm_sub_le _ _).trans ?_)
    change ‖ι (D.directImage.affineLineTraceFunction n t)‖ + ‖ι (mult T n t)‖ ≤ 2
    linarith
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_image_of_injective _
    (algebraMap k (L n)).injective]

private lemma compare_conv (hZ : Z ⊆ S) (hy : y ∈ S) (hyZ : y ∉ Z)
    (ι : E →+* ℂ) (hψ : ψ ≠ 1) (hp : (firstInput hZ hy).IsFourierPartner ψ P)
    (hi : P.kummerTwist.IsFourierPartner ψ⁻¹ W) :
    ∃ C : ℝ, ∀ n : ℕ, n ≠ 0 → ∀ x : L n,
      |‖ι (W.directImage.affineLineTraceFunction n x)‖ -
        Real.sqrt ((Nat.card k : ℝ) ^ n) * ‖ι (conv (mult (insert y Z)) n x)‖| ≤
          C * Real.sqrt ((Nat.card k : ℝ) ^ n) := by
  have hw := pure_fourierPartner hψ
    (isIrreducibleLisse_of_geometricallyIrreducible (first_geometric hZ hy))
    (first_pure hZ hy ι) hp
  rw [zero_add] at hw
  obtain ⟨C, -, hc⟩ := exists_bound_fourierTransform_boundaryCorrection hw
  refine ⟨C + S.card * 2, fun n hn x ↦ ?_⟩
  have hk : ringChar (L n) ≠ 2 := by rw [← Algebra.ringChar_eq k]; exact Fact.out
  have hg := norm_quadGaussSum hk (inv_ne_one.mpr (AddChar.compTrace_ne_one hψ)) ι
  rw [← Nat.card_eq_fintype_card, nat_card_galoisExtension k _ hn, Nat.cast_pow] at hg
  have hb := hc n ψ⁻¹ x
  rw [← Real.sqrt_eq_rpow, ← sqrt_power (by positivity)] at hb
  have hb' := first_conv hZ hy hyZ ι hn x
  rw [KatzMC.affineLineTraceFunction_middleConvolution_eq_sub hp hi hn,
    fourierTransform_mul_quadraticChar_fourierTransform_galoisExtension Fact.out,
    map_sub, add_mul]
  refine (abs_sub_le _ ‖ι (quadGaussSum (ψ.compTrace (L n))⁻¹ *
    conv (firstInput hZ hy).directImage.affineLineTraceFunction n x)‖ _).trans
    (add_le_add ?_ ?_)
  · refine (abs_norm_sub_norm_le _ _).trans ?_
    simp only [conv, signAt]
    rw [sub_right_comm, sub_self, zero_sub, norm_neg]
    exact hb
  rw [map_mul, norm_mul, hg, ← mul_sub, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), mul_comm]
  exact mul_le_mul_of_nonneg_right hb' (Real.sqrt_nonneg _)

omit [Fact (ringChar k ≠ 2)] [DecidableEq k] [Fintype k] in
private lemma conv_over_extension [Finite k] (ι : E →+* ℂ) (T : Finset k)
    {d n : ℕ} (a : L d) (ha : a ∉ T.image (algebraMap k (L d)))
    (e : L(d * n) ≃+* M d n) (he : ∀ t : k, e (algebraMap k _ t) =
      algebraMap (L d) _ (algebraMap k (L d) t)) :
    ‖ι (conv (mult T) (d * n) (e.symm (algebraMap (L d) _ a)))‖ =
      ‖ι (∑ x, mult (insert a (T.image (algebraMap k (L d)))) n x)‖ := by
  have h : ‖ι (signAt (-1 : M d n))‖ = 1 := by
    rcases quadraticChar_dichotomy (F := M d n) (neg_ne_zero.mpr one_ne_zero) with h | h <;>
      simp [signAt, h]
  rw [← one_mul ‖ι (∑ x, mult _ _ x)‖, ← h, ← norm_mul, ← map_mul, Finset.mul_sum]
  congr 2
  unfold conv
  refine Fintype.sum_equiv e.toEquiv _ _ fun t ↦ ?_
  change _ = signAt _ * mult _ n (e t)
  rw [mult, mult, Finset.prod_insert ha, Finset.prod_image (algebraMap k (L d)).injective.injOn]
  have hm (b : k) : shift (algebraMap k (L d) b) n (e t) = shift b (d * n) t := by
    rw [shift, shift, ← he, ← map_sub, sign_equiv]
  simp_rw [hm]
  rw [← mul_assoc, mul_comm _ (∏ b ∈ T, _), shift, ← sign_mul, neg_one_mul, neg_sub,
    ← RingEquiv.apply_symm_apply e (algebraMap (L d) (M d n) a), ← map_sub, sign_equiv,
    RingEquiv.apply_symm_apply]

omit [DecidableEq k] [Fintype k] in
private lemma point_in_open [Finite k] (W : LisseOnDenseOpen k 2) (T : Finset k) :
    ∃ (d : ℕ) (_ : d ≠ 0) (a : L d), a ∉ T.image (algebraMap k (L d)) ∧
      (finitePointOfFieldPoint ((AffineSpace.fieldPointsEquiv k _).symm a)).val ∈
        Set.range W.j.base := by
  classical
  let U := (KatzMC.finite_boundaryPoints W).toFinset
  let b := ∑ z ∈ U, (π₀).degreeOver z.val
  let d := T.card + b + 1
  have hd : d ≠ 0 := by unfold d; omega
  have hc : T.card + b < Fintype.card (L d) := by
    rw [← Nat.card_eq_fintype_card, nat_card_galoisExtension k _ hd]
    exact lt_trans (Nat.lt_succ_self _) (Nat.lt_pow_self (by exact Finite.one_lt_card))
  let A := T.image (algebraMap k (L d))
  let B := Finset.univ.filter fun t : L d ↦
    finitePointOfFieldPoint ((AffineSpace.fieldPointsEquiv k _).symm t) ∈ U
  have h : (A ∪ B).card < Fintype.card (L d) :=
    (Finset.card_union_le A B).trans_lt ((Nat.add_le_add Finset.card_image_le
      (card_above (n := d) U)).trans_lt hc)
  obtain ⟨a, ha⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (h.trans_eq Finset.card_univ.symm)
  refine ⟨d, hd, a, fun he ↦ ha.2 (Finset.mem_union_left _ he), ?_⟩
  by_contra he
  exact ha.2 (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ha.1,
    (KatzMC.finite_boundaryPoints W).mem_toFinset.mpr (fun h ↦ he h.1)⟩))

omit [DecidableEq k] in
/-- The first rank is determined already on an arbitrary dense open. -/
theorem finrank_first_middleConvolution (hψ : ψ ≠ 1) (hZ : Z ⊆ S)
    (hy : y ∈ S) (hyZ : y ∉ Z) (hw : KatzMC.IsMiddleConvolutionPartner ψ (firstInput hZ hy) W)
    (z : W.U.finitePoints) :
    Module.finrank E (W.sheaf.stalk z).carrier =
      Z.card + 1 - (if Even Z.card then 1 else 0) := by
  classical
  obtain ⟨ι⟩ := PadicAlgCl.nonempty_ringHom_complex 2
  obtain ⟨P, hp, hi⟩ := hw
  obtain ⟨C, hc⟩ := compare_conv hZ hy hyZ ι hψ hp hi
  have hg := first_geometric hZ hy
  have hP := pure_fourierPartner hψ (isIrreducibleLisse_of_geometricallyIrreducible hg)
    (first_pure hZ hy ι) hp
  have hW := pure_fourierPartner (inv_ne_one.mpr hψ)
    (isIrreducibleLisse_of_geometricallyIrreducible (isGeometricallyIrreducible_kummerTwist_sheaf
      (isGeometricallyIrreducible_fourierPartner hψ hg hp)))
    (KatzMC.isPunctuallyPureOfWeight_kummerTwist_sheaf P hP) hi
  norm_num at hW
  let T := insert y Z
  obtain ⟨d, hd, a, ha, hv⟩ := point_in_open W T
  let p := (AffineSpace.fieldPointsEquiv k (L d)).symm a
  let x := finitePointOfFieldPoint p
  let q := (π₀).residueCard x.val
  let A := W.directImage.stalk x
  have hA : A.IsPureOfWeight ι q 2 :=
    LisseOnDenseOpen.isPureOfWeight_stalk_directImage hW x hv
  have hr : Module.finrank E (W.sheaf.stalk z).carrier = Module.finrank E A.carrier := by
    obtain ⟨b, hb⟩ := hv
    let t : W.U.finitePoints :=
      ⟨b, (Scheme.Hom.mem_finitePoints_iff_of_isIso W.j b).mp (hb ▸ x.property)⟩
    obtain ⟨e⟩ := nonempty_equiv_stalk_directImage W.j W.sheaf t x hb
    obtain ⟨f⟩ := nonempty_equiv_stalk_directImage W.j W.sheaf z (W.j.mapFinitePoints z) rfl
    exact le_antisymm (f.toLinearEquiv.finrank_eq.symm.le.trans
      ((finrank_stalk_directImage_le W t _).trans_eq e.toLinearEquiv.finrank_eq.symm))
      (finrank_stalk_directImage_le W z x)
  have hq : 1 < q := Nat.one_lt_pow ((π₀).degreeOver_ne_zero x.property) Finite.one_lt_card
  obtain ⟨m, hm⟩ : (π₀).degreeOver x.val ∣ d := (π₀).degreeOver_dvd_of_fieldPoints d p
  have hm' : m ≠ 0 := by rintro rfl; simp [hd] at hm
  have hq' : Nat.card (L d) = q ^ m := by
    rw [nat_card_galoisExtension k d hd, hm, pow_mul]
    rfl
  let V := insert a (T.image (algebraMap k (L d)))
  have : Fact (ringChar (L d) ≠ 2) := ⟨by rw [← Algebra.ringChar_eq k]; exact Fact.out⟩
  obtain ⟨H, B, hH, he, hb⟩ := cover_trace ι (show V.Nonempty from Finset.insert_nonempty _ _)
  rw [hq'] at hH
  rw [hr, equal_ranks ι hq hA hH hm' (C := C + B) ?_, he]
  · rw [show V = _ from rfl, Finset.card_insert_of_notMem ha,
      Finset.card_image_of_injective _ (algebraMap k (L d)).injective,
      show T = insert y Z from rfl, Finset.card_insert_of_notMem hyZ]
    simp only [even_iff_two_dvd]
    split <;> omega
  intro n hn
  obtain ⟨e, he⟩ := extension_equiv (k := k) hd n hn
  let t := e.symm (algebraMap (L d) (M d n) a)
  have ht : finitePointOfFieldPoint ((AffineSpace.fieldPointsEquiv k _).symm t) = x :=
    image_point a n e he
  have h := hc (d * n) (mul_ne_zero hd hn) t
  have ht' : W.directImage.affineLineTraceFunction (d * n) t =
      LinearMap.trace E _ (A.frobeniusEnd ^ (m * n)) := by
    rw [affineLineTraceFunction, traceFunction_eq_trace, ht,
      show d * n / (π₀).degreeOver x.val = m * n by
        rw [hm, mul_assoc, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero
          ((π₀).degreeOver_ne_zero x.property))]]
  have hcard : (Nat.card k : ℝ) ^ d = (q : ℝ) ^ m := by
    exact_mod_cast (nat_card_galoisExtension k d hd).symm.trans hq'
  rw [ht'] at h
  unfold t at h
  rw [pow_mul (Nat.card k : ℝ), hcard, sqrt_power (by positivity),
    conv_over_extension ι (insert y Z) a ha e he] at h
  rw [add_mul]
  refine (abs_sub_le _ (Real.sqrt (q ^ m : ℝ) ^ n * ‖ι (∑ x, mult V n x)‖) _).trans
    (add_le_add h ?_)
  rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity), mul_comm]
  exact mul_le_mul_of_nonneg_right (hb n hn) (by positivity)

end FirstRank

section ExtraPunctures

open TameEulerChar

variable {k : Type u} [Field k] [Fintype k] [Fact (ringChar k ≠ 2)]
  {S R Z : Finset k} {y : k} {ψ : AddChar k E} {P W : LisseOnDenseOpen k 2}

omit [Fintype k] in
private lemma pull_tensor [Finite k] {U V : Scheme.{u}}
    [U.Over (Spec (.of k))] [V.Over (Spec (.of k))]
    [LocallyOfFiniteType (U ↘ Spec (.of k))] [LocallyOfFiniteType (V ↘ Spec (.of k))]
    (i : U ⟶ V) [i.IsOver (Spec (.of k))]
    {F G : WeilSheaf k 2 V} {F' G' : WeilSheaf k 2 U}
    (a : F.IsLisse) (b : F'.IsLisse)
    (e : Nonempty ((upperStar i).obj F ≅ F')) (f : Nonempty ((upperStar i).obj G ≅ G')) :
    ∀ (A : WeilSheaf k 2 V) (B : WeilSheaf k 2 U),
      A = F.tensorObj G a → B = F'.tensorObj G' b → Nonempty ((upperStar i).obj A ≅ B) := by
  rintro _ _ rfl rfl
  exact ⟨upperStarTensorObjIso i F G a ≪≫ tensorObjIsoOfIso e.some f.some (a.upperStar i) b⟩

omit [Fintype k] [Fact (ringChar k ≠ 2)] in
private lemma map_eq [Finite k] (h : R ⊆ S) (hZ : Z ⊆ R) (hy : y ∈ R) :
    punctureInclusion h ≫ maskToGm k R Z hZ = maskToGm k S Z (hZ.trans h) ∧
      punctureInclusion h ≫ shiftToGm k R y hy = shiftToGm k S y (h hy) := by
  let i := punctureInclusion h
  have hm : i ≫ maskToGm k R Z hZ = maskToGm k S Z (hZ.trans h) := by
    apply gm_ext k
    · rw [comp_over, comp_over]
    rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, maskToGm_coord, maskToGm_coord,
      ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, punctureInclusion_comp h]
  have hs : i ≫ shiftToGm k R y hy = shiftToGm k S y (h hy) := by
    apply gm_ext k
    · rw [comp_over, comp_over]
    rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, shiftToGm_coord, shiftToGm_coord,
      ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, punctureInclusion_comp h]
  exact ⟨hm, hs⟩

omit [Fintype k] in
private lemma first_mask [Finite k] (h : R ⊆ S) (hZ : Z ⊆ R) (hy : y ∈ R) :
    Nonempty ((upperStar (punctureInclusion h)).obj (maskKummerOnPunctured k 2 R Z hZ) ≅
      maskKummerOnPunctured k 2 S Z (hZ.trans h)) :=
  iso_pullback_of_comp k 2 (punctureInclusion h) _ _ (map_eq h hZ hy).1 _ _ rfl rfl

omit [Fintype k] in
private lemma first_shift [Finite k] (h : R ⊆ S) (hZ : Z ⊆ R) (hy : y ∈ R) :
    Nonempty ((upperStar (punctureInclusion h)).obj (shiftKummerOnPunctured k 2 R y hy) ≅
      shiftKummerOnPunctured k 2 S y (h hy)) :=
  iso_pullback_of_comp k 2 (punctureInclusion h) _ _ (map_eq h hZ hy).2 _ _ rfl rfl

omit [Fintype k] in
private lemma mask_tensor [Finite k] (hZ : Z ⊆ R) (F : WeilSheaf k 2 (puncturedAffineLine k R)) :
    maskTwistOnPunctured R Z hZ F = (maskKummerOnPunctured k 2 R Z hZ).tensorObj F
      (isLisse_maskKummerOnPunctured k 2 R Z hZ) := by
  unfold maskTwistOnPunctured KatzMC.kummerTwist maskKummerOnPunctured
  rfl

omit [Fintype k] in
private lemma first_restrict [Finite k] (h : R ⊆ S) (hZ : Z ⊆ R) (hy : y ∈ R) :
    Nonempty ((upperStar (punctureInclusion h)).obj
      (maskTwistOnPunctured R Z hZ (shiftKummerOnPunctured k 2 R y hy)) ≅
      maskTwistOnPunctured S Z (hZ.trans h) (shiftKummerOnPunctured k 2 S y (h hy))) := by
  have e := first_mask h hZ hy
  have f := first_shift h hZ hy
  exact pull_tensor (U := puncturedAffineLine k S) (V := puncturedAffineLine k R)
    (F := maskKummerOnPunctured k 2 R Z hZ)
    (F' := maskKummerOnPunctured k 2 S Z (hZ.trans h))
    (G := shiftKummerOnPunctured k 2 R y hy)
    (G' := shiftKummerOnPunctured k 2 S y (h hy)) (punctureInclusion h)
    (isLisse_maskKummerOnPunctured k 2 R Z hZ)
    (isLisse_maskKummerOnPunctured k 2 S Z (hZ.trans h)) e f _ _
      (mask_tensor hZ _) (mask_tensor (hZ.trans h) _)

omit [Fintype k] in
private lemma rank_adj [Finite k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
    (L : WeilSheaf k 2 (affineLine k) ⥤ WeilSheaf k 2 X)
    (U : WeilSheaf k 2 X ⥤ WeilSheaf k 2 (affineLine k)) (adj : L ⊣ U)
    (A : WeilSheaf k 2 (affineLine k)) {G : WeilSheaf k 2 X}
    (h : Mono (adj.unit.app A)) (e : Nonempty (L.obj A ≅ G))
    (x : (affineLine k).finitePoints) :
    Module.finrank E (A.stalk x).carrier ≤ Module.finrank E ((U.obj G).stalk x).carrier := by
  obtain ⟨d⟩ := nonempty_equiv_stalk_of_iso (U.mapIso e.some) x
  refine le_trans ?_ d.toLinearEquiv.finrank_eq.le
  exact (Nat.le_add_right _ _).trans_eq (TameEulerChar.rank_mono x (adj.unit.app A)).symm

omit [Fintype k] in
private lemma rank_lowerStar_aux [Finite k] {U : Scheme.{u}} [U.Over (Spec (.of k))]
    [LocallyOfFiniteType (U ↘ Spec (.of k))]
    (j : U ⟶ affineLine k) [j.IsOver (Spec (.of k))] [IsOpenImmersion j]
    [QuasiCompact j] [IsDominant j] (D : LisseOnDenseOpen k 2)
    {G : WeilSheaf k 2 U} (e : Nonempty ((upperStar j).obj D.directImage ≅ G))
    (x : (affineLine k).finitePoints) :
    Module.finrank E (D.directImage.stalk x).carrier ≤
    Module.finrank E (((lowerStar j).obj G).stalk x).carrier := by
  have h := mono_unit_app j (G := D.directImage) (fun _ f _ hg ↦
    IsZero.of_mono_eq_zero f (D.eq_zero_of_support_finite hg f))
  exact rank_adj (X := U) (upperStar j) (lowerStar j)
    (upperStarLowerStarAdjunction j) D.directImage (G := G) h e x

private lemma rank_lowerStar (D : LisseOnDenseOpen k 2)
    {G : WeilSheaf k 2 (puncturedAffineLine k S)} (hG : G.IsLisse)
    (e : Nonempty ((upperStar (puncturedAffineLineIncl k S)).obj D.directImage ≅ G))
    (x : (affineLine k).finitePoints) :
    Module.finrank E (D.directImage.stalk x).carrier ≤
    Module.finrank E ((puncturedDatum S G hG).directImage.stalk x).carrier := by
  have hd : (puncturedDatum S G hG).directImage =
      (lowerStar (puncturedAffineLineIncl k S)).obj G := by
    unfold LisseOnDenseOpen.directImage directImage
    rfl
  exact (rank_lowerStar_aux (puncturedAffineLineIncl k S) D e x).trans_eq
    (congrArg (fun A : WeilSheaf k 2 (affineLine k) ↦ Module.finrank E (A.stalk x).carrier)
      hd.symm)

private lemma restrict_mono (h : R ⊆ S)
    {F : WeilSheaf k 2 (puncturedAffineLine k R)}
    {G : WeilSheaf k 2 (puncturedAffineLine k S)} (hF : F.IsLisse) (hG : G.IsLisse)
    (e : Nonempty ((upperStar (punctureInclusion h)).obj F ≅ G))
    (x : (affineLine k).finitePoints) :
    Module.finrank E ((puncturedDatum R F hF).directImage.stalk x).carrier ≤
    Module.finrank E ((puncturedDatum S G hG).directImage.stalk x).carrier := by
  refine rank_lowerStar (puncturedDatum R F hF) hG ?_ x
  have hd : (puncturedDatum R F hF).directImage =
      (directImage (puncturedAffineLineIncl k R)).obj F := rfl
  rw [hd]
  obtain ⟨c⟩ := nonempty_iso_upperStar_obj_upperStar_obj (punctureInclusion h)
    (puncturedAffineLineIncl k R) (puncturedAffineLineIncl k S) (punctureInclusion_comp h)
    ((directImage (puncturedAffineLineIncl k R)).obj F)
  obtain ⟨f⟩ := nonempty_upperStar_directImage_iso (puncturedAffineLineIncl k R) F
  exact ⟨c.symm ≪≫ (upperStar (punctureInclusion h)).mapIso f ≪≫ e.some⟩

private lemma first_extra (h : R ⊆ S) (hZ : Z ⊆ R) (hy : y ∈ R) (a : k) (ha : a ∉ R) :
    1 ≤ Module.finrank E
      ((firstInput (hZ.trans h) (h hy)).directImage.stalk (linePoint a)).carrier := by
  let t := puncturedAffineLinePoint k R a ha
  let z := finitePointOfFieldPoint t
  refine le_trans ?_ (restrict_mono h
    (F := maskTwistOnPunctured R Z hZ (shiftKummerOnPunctured k 2 R y hy))
    (G := maskTwistOnPunctured S Z (hZ.trans h) (shiftKummerOnPunctured k 2 S y (h hy)))
    (firstInput hZ hy).lisse
    (firstInput (hZ.trans h) (h hy)).lisse (first_restrict h hZ hy) (linePoint a))
  have he : (puncturedAffineLineIncl k R).base z.val = (linePoint a).val := by
    rw [linePoint, ← fieldPointsEquiv_puncturedAffineLinePoint k R a ha,
      Equiv.symm_apply_apply]
    rfl
  obtain ⟨e⟩ := nonempty_equiv_stalk_directImage (puncturedAffineLineIncl k R)
    (maskTwistOnPunctured R Z hZ (shiftKummerOnPunctured k 2 R y hy)) z (linePoint a) he
  exact (e.toLinearEquiv.finrank_eq.trans
    ((finrank_stalk_maskTwistOnPunctured _ _ _ _ z).trans
      (finrank_stalk_shiftKummerOnPunctured k 2 R y hy z))).symm.le

end ExtraPunctures

section FirstCorrection

variable {k : Type u} [Field k] [Fintype k] [Fact (ringChar k ≠ 2)]
  {S Z : Finset k} {y : k} {ψ : AddChar k E} {P W : LisseOnDenseOpen k 2}

private lemma first_origin (hZ : Z ⊆ S) (hy : y ∈ S) (hyZ : y ∉ Z)
    (hp : (firstInput hZ hy).IsFourierPartner ψ P) : originRank P ≤ Z.card := by
  classical
  let T := insert y Z
  let D := firstInput hZ hy
  have ht : T ⊆ S := Finset.insert_subset hy hZ
  have he : compactlySupportedEulerChar D.sheaf = 1 - (S.card : ℤ) :=
    ((RegularExpansion.initial hy).masked hZ).2.trans
      ((eulerChar_quadraticKummerPullback_at_two (shiftToGm k S y hy)).trans
        (compactlySupportedEulerChar_adicConstant_puncturedAffineLine k 2 S))
  have hb : (S.card : ℤ) - T.card ≤ ∑ a ∈ S, (rationalStalkRank D.directImage a : ℤ) := by
    rw [← Nat.cast_sub (Finset.card_le_card ht), ← Finset.card_sdiff_of_subset ht]
    calc
      _ = ∑ _a ∈ S \ T, (1 : ℤ) := by simp
      _ ≤ ∑ a ∈ S \ T, (rationalStalkRank D.directImage a : ℤ) := by
        refine Finset.sum_le_sum fun a ha ↦ ?_
        rw [point_rank]
        exact_mod_cast first_extra ht (Finset.subset_insert _ _) (Finset.mem_insert_self _ _)
          a (Finset.mem_sdiff.mp ha).2
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
        (fun _ _ _ ↦ by positivity)
  have h : compactlySupportedEulerChar D.sheaf = -(originRank P : ℤ) -
      ∑ a ∈ S, (rationalStalkRank D.directImage a : ℤ) := by
    rw [show -(originRank P : ℤ) = compactlySupportedEulerChar D.directImage from
      (eulerChar_directImage_fourierPartner hp).symm]
    exact compactlySupportedEulerChar_puncturedAffineLine D.sheaf
  rw [show T = insert y Z from rfl, Finset.card_insert_of_notMem hyZ] at hb
  omega

/-- The correction on the first step is at most one. It vanishes if the mask
has odd cardinality. Only the forward transform needs a specified open. -/
theorem correctionRank_first (hψ : ψ ≠ 1) (hZ : Z ⊆ S) (hn : Z.Nonempty) (hy : y ∈ S)
    (hyZ : y ∉ Z) (hp : (firstInput hZ hy).IsFourierPartner ψ P)
    (h : (gmOpen k : Set _) ⊆ Set.range P.j.base) :
    correctionRank P ≤ if Even Z.card then 1 else 0 := by
  obtain ⟨W, hi⟩ := exists_first_inverseFourierPartner hψ hZ hn hy hyZ hp
  have hw : KatzMC.IsMiddleConvolutionPartner ψ (firstInput hZ hy) W := ⟨P, hp, hi⟩
  have hg := (isGeometricallyIrreducible_middleConvolution hψ (first_geometric hZ hy) hw).1
  obtain ⟨z, -⟩ := W.sheaf.exists_nontrivial_stalk_of_not_isZero
    (isIrreducibleLisse_of_geometricallyIrreducible hg).2.1
  let x := W.j.mapFinitePoints z
  have he := rank_balance (D := firstInput hZ hy) hψ
    (((RegularExpansion.initial hy).masked hZ).1.direct
      (firstInput hZ hy).lisse) hp hi h x
  obtain ⟨e⟩ := nonempty_equiv_stalk_directImage W.j W.sheaf z x rfl
  have hr : Module.finrank E (W.directImage.stalk x).carrier =
      Z.card + 1 - (if Even Z.card then 1 else 0) :=
    e.toLinearEquiv.finrank_eq.trans (finrank_first_middleConvolution hψ hZ hy hyZ hw z)
  have hd : Module.finrank E ((firstInput hZ hy).directImage.stalk x).carrier ≤ 1 := by
    obtain ⟨a, -⟩ := (firstInput hZ hy).sheaf.exists_nontrivial_stalk_of_not_isZero
      (isIrreducibleLisse_of_geometricallyIrreducible (first_geometric hZ hy)).2.1
    exact (finrank_stalk_directImage_le _ a _).trans_eq
      ((finrank_stalk_maskTwistOnPunctured _ _ _ _ a).trans
        (finrank_stalk_shiftKummerOnPunctured k 2 S y hy a))
  have ho := first_origin hZ hy hyZ hp
  unfold originRank at ho
  rw [correctionRank_eq_finrank_origin h]
  omega

/-- Given presentations on the two prescribed opens, the first step requires
no additional numerical input. -/
theorem first_step_of_opens (hψ : ψ ≠ 1) (hZ : Z ⊆ S) (hn : Z.Nonempty)
    (hy : y ∈ S) (hyZ : y ∉ Z) (hp : (firstInput hZ hy).IsFourierPartner ψ P)
    (h : (gmOpen k : Set _) ⊆ Set.range P.j.base)
    {G : WeilSheaf k 2 (puncturedAffineLine k S)} (hg : G.IsLisse)
    (hi : P.kummerTwist.IsFourierPartner ψ⁻¹ (puncturedDatum S G hg)) :
    Nonempty (NecklaceKatzStep ψ S Z hZ (shiftKummerOnPunctured k 2 S y hy)
      (G.constantTwist (cyclotomicUnit k 2)) (isLisse_shiftKummerOnPunctured k 2 S y hy) 1) := by
  refine ⟨⟨P, G, hg, hp, hi, ⟨Iso.refl _⟩, ?_⟩⟩
  refine (correctionRank_first hψ hZ hn hy hyZ hp h).trans ?_
  split <;> decide

end FirstCorrection

section Paths

variable {K : Type u} [Field K] [Fintype K] [DecidableEq K] [Fact (ringChar K ≠ 2)]
  {B : Finset K} {y : K} {hy : y ∉ B} {k : ℕ} {hk : 2 ≤ k} {Z : Fin k → Finset K}
  {hZ : ∀ i, (Z i).Nonempty ∧ Z i ⊆ B} {ψ : AddChar K E}

/-- A prefix records only steps already taken. Each transform is presented on the
specified open, and the rank has been checked at the endpoint of each step. -/
inductive Prefix (ψ : AddChar K E) (B : Finset K) (hk : 2 ≤ k) (Z : Fin k → Finset K)
    (y : K) (hy : y ∉ B) (hZ : ∀ i, (Z i).Nonempty ∧ Z i ⊆ B) :
    (j : ℕ) → j + 2 ≤ k → WeilSheaf K 2 (puncturedAffineLine K (insert y B)) → Prop
  | start : Prefix ψ B hk Z y hy hZ 0 hk
      (shiftKummerOnPunctured K 2 (insert y B) y (Finset.mem_insert_self _ _))
  | next {j : ℕ} {hj : j + 3 ≤ k} {F G : WeilSheaf K 2 (puncturedAffineLine K (insert y B))}
      {hF : F.IsLisse} (prev : Prefix ψ B hk Z y hy hZ j (by omega) F)
      (s : NecklaceKatzStep ψ (insert y B) _ (nextMask_subset y hZ j (by omega))
        F G hF (necklaceRank B y hy Z hZ j (by omega)))
      (open_dual : (gmOpen K : Set _) ⊆ Set.range s.dualLine.j.base)
      (rank : ∃ z, Module.finrank E (G.stalk z).carrier = necklaceRank B y hy Z hZ (j + 1) hj) :
      Prefix ψ B hk Z y hy hZ (j + 1) hj G

variable {j : ℕ} {hj : j + 2 ≤ k} {F : WeilSheaf K 2 (puncturedAffineLine K (insert y B))}

theorem Prefix.geometric (p : Prefix ψ B hk Z y hy hZ j hj F) (hψ : ψ ≠ 1) :
    F.IsGeometricallyIrreducible := by
  induction p with
  | start => exact isGeometricallyIrreducible_shiftKummer K 2 _ y _
  | next _ s _ _ ih => exact isGeometricallyIrreducible_necklaceKatzStep hψ ih s

theorem Prefix.pure (p : Prefix ψ B hk Z y hy hZ j hj F) (hψ : ψ ≠ 1) (ι : E →+* ℂ) :
    F.IsPunctuallyPureOfWeight ι 0 := by
  induction p with
  | start => exact isPunctuallyPureOfWeight_shiftKummerOnPunctured K 2 _ y _ ι
  | next prev s _ _ ih =>
    exact s.pure hψ (isIrreducibleLisse_of_geometricallyIrreducible (prev.geometric hψ)) ih

theorem Prefix.rank (p : Prefix ψ B hk Z y hy hZ j hj F) :
    ∃ z, Module.finrank E (F.stalk z).carrier = necklaceRank B y hy Z hZ j hj := by
  cases p with
  | start =>
    have hi := isIrreducibleLisse_of_geometricallyIrreducible
      (isGeometricallyIrreducible_shiftKummer K 2 (insert y B) y (Finset.mem_insert_self _ _))
    obtain ⟨z, -⟩ := WeilSheaf.exists_nontrivial_stalk_of_not_isZero _ hi.2.1
    exact ⟨z, finrank_stalk_shiftKummerOnPunctured K 2 _ _ _ z⟩
  | next _ _ _ hr => exact hr

private lemma Prefix.expansion (p : Prefix ψ B hk Z y hy hZ j hj F) :
    RegularExpansion (insert y B) F := by
  induction p with
  | start => exact RegularExpansion.initial _
  | @next i hi F G hF prev s ho _ ih =>
    have hm := (ih.masked (nextMask_subset y hZ i (by omega))).1
    have hd := hm.direct (isLisse_maskTwistOnPunctured _ _ _ hF)
    have hg := RegularExpansion.of_direct s.lisse (hd.middle s.forward s.inverse ho)
    obtain ⟨f, hf, he⟩ := hg.normalize (cyclotomicUnit K 2)
    exact ⟨f, hf, fun n hn x ↦ (traceFunction_eq_of_iso s.normalized.some n x).symm.trans
      (he n hn x)⟩

omit [DecidableEq K] [Fintype K] in
private lemma normalized_rank [Finite K] {S : Finset K}
    {A G : WeilSheaf K 2 (puncturedAffineLine K S)}
    (e : A.constantTwist (cyclotomicUnit K 2) ≅ G) (z : (puncturedAffineLine K S).finitePoints) :
    Module.finrank E (G.stalk z).carrier = Module.finrank E (A.stalk z).carrier := by
  obtain ⟨u⟩ := nonempty_equiv_stalk_of_iso e z
  obtain ⟨v⟩ := A.nonempty_equiv_stalk_constantTwist (cyclotomicUnit K 2) z
  exact u.toLinearEquiv.finrank_eq.symm.trans v.toLinearEquiv.finrank_eq

/-- Euler characteristic at every stage, with rank measured at any closed point. -/
theorem Prefix.euler_at (p : Prefix ψ B hk Z y hy hZ j hj F) (hψ : ψ ≠ 1)
    (z : (puncturedAffineLine K (insert y B)).finitePoints) :
    compactlySupportedEulerChar F =
      (1 - ((insert y B).card : ℤ)) * Module.finrank E (F.stalk z).carrier := by
  induction p with
  | start =>
    rw [finrank_stalk_shiftKummerOnPunctured, Nat.cast_one, mul_one]
    exact (eulerChar_quadraticKummerPullback_at_two (shiftToGm K (insert y B) y
      (Finset.mem_insert_self _ _))).trans
        (compactlySupportedEulerChar_adicConstant_puncturedAffineLine K 2 _)
  | @next i hi F G hF prev s ho _ ih =>
    obtain ⟨hm, he⟩ := prev.expansion.masked (nextMask_subset y hZ i (by omega))
    rw [← compactlySupportedEulerChar_congr s.normalized.some,
      normalized_rank s.normalized.some z]
    refine (TameEulerChar.eulerChar_constantTwist _ _).trans
      (propagate_euler hm hψ s.forward s.inverse ho z ?_)
    rw [he, finrank_stalk_maskTwistOnPunctured]
    exact ih

/-- The stage itself satisfies the required Euler identity. -/
theorem Prefix.euler (p : Prefix ψ B hk Z y hy hZ j hj F) (hψ : ψ ≠ 1) :
    compactlySupportedEulerChar F = -(B.card : ℤ) * necklaceRank B y hy Z hZ j hj := by
  obtain ⟨z, hz⟩ := p.rank
  rw [p.euler_at hψ z, hz, Finset.card_insert_of_notMem hy, Nat.cast_add, Nat.cast_one]
  ring

/-- All collisions, including the closing edge, have the same Euler characteristic. -/
theorem Prefix.collision (p : Prefix ψ B hk Z y hy hZ j hj F) (hψ : ψ ≠ 1)
    {T : Finset K} (ht : T ⊆ insert y B) {x : K} (hx : x ∈ insert y B) :
    compactlySupportedEulerChar (collisionTwist _ _ ht x hx F) =
      -(B.card : ℤ) * necklaceRank B y hy Z hZ j hj := by
  obtain ⟨hm, he⟩ := p.expansion.masked ht
  exact (hm.twist hx).2.trans (he.trans (p.euler hψ))

end Paths

section Local

variable {K : Type u} [Field K] [Fintype K] [DecidableEq K] [Fact (ringChar K ≠ 2)]
  {B : Finset K} {y : K} {hy : y ∉ B} {k : ℕ} {hk : 2 ≤ k} {Z : Fin k → Finset K}
  {hZ : ∀ i, (Z i).Nonempty ∧ Z i ⊆ B} {ψ : AddChar K E}
  {j : ℕ} {hj : j + 2 ≤ k} {F : WeilSheaf K 2 (puncturedAffineLine K (insert y B))}

/-- The two transforms exist before making any assumption on their lisse loci. -/
theorem Prefix.exists_partner (p : Prefix ψ B hk Z y hy hZ j hj F) (hψ : ψ ≠ 1) :
    ∃ W, KatzMC.IsMiddleConvolutionPartner ψ
      (maskedDatum _ _ (nextMask_subset y hZ j hj) F (p.geometric hψ).1) W := by
  cases j with
  | zero =>
    cases p with
    | start =>
      exact exists_first_middleConvolution hψ (nextMask_subset y hZ 0 hk) (hZ _).1
        (Finset.mem_insert_self _ _) (fun h ↦ hy ((hZ _).2 h))
  | succ j =>
    obtain ⟨ι⟩ := PadicAlgCl.nonempty_ringHom_complex 2
    obtain ⟨z, hz⟩ := p.rank
    let D := maskedDatum _ _ (nextMask_subset y hZ (j + 1) hj) F (p.geometric hψ).1
    have hr : 2 ≤ Module.finrank E (D.sheaf.stalk z).carrier :=
      (necklaceRank_ge_two B y hy Z hZ (by omega) hj).trans_eq
        (hz.symm.trans (finrank_stalk_maskTwistOnPunctured _ _ _ _ z).symm)
    obtain ⟨P, W, hp, -, -, -, -, hi, -⟩ :=
      exists_middleConvolution_geometricallyIrreducible (D := D) hψ
        (isGeometricallyIrreducible_maskTwistOnPunctured _ _ _ (p.geometric hψ)) hr
        (isPunctuallyPureOfWeight_maskTwistOnPunctured _ _ _ (p.pure hψ ι))
    exact ⟨W, P, hp, hi⟩

/-- At every closed point, the change in stalk dimension is the same. This
includes points where neither direct image has generic rank. -/
theorem Prefix.stalk_balance (p : Prefix ψ B hk Z y hy hZ j hj F) (hψ : ψ ≠ 1)
    {T : Finset K} (ht : T ⊆ insert y B) {P W : LisseOnDenseOpen K 2}
    (hp : (maskedDatum _ T ht F (p.geometric hψ).1).IsFourierPartner ψ P)
    (hi : P.kummerTwist.IsFourierPartner ψ⁻¹ W)
    (h : (gmOpen K : Set _) ⊆ Set.range P.j.base) (z : (affineLine K).finitePoints) :
    Module.finrank E (W.directImage.stalk z).carrier + correctionRank P =
      Module.finrank E ((maskedDatum _ T ht F (p.geometric hψ).1).directImage.stalk z).carrier +
        Module.finrank E (P.directImage.stalk (affineLine.origin K)).carrier := by
  rw [correctionRank_eq_finrank_origin h]
  exact rank_balance hψ ((p.expansion.masked ht).1.direct
    (isLisse_maskTwistOnPunctured _ _ _ (p.geometric hψ).1)) hp hi h z

/-- Every point of the intended output open already has full stalk dimension,
even if the given presentation of the inverse transform omits that point. -/
theorem Prefix.full_rank (p : Prefix ψ B hk Z y hy hZ j hj F) (hψ : ψ ≠ 1)
    {T : Finset K} (ht : T ⊆ insert y B) {P W : LisseOnDenseOpen K 2}
    (hp : (maskedDatum _ T ht F (p.geometric hψ).1).IsFourierPartner ψ P)
    (hi : P.kummerTwist.IsFourierPartner ψ⁻¹ W)
    (h : (gmOpen K : Set _) ⊆ Set.range P.j.base)
    (z : (puncturedAffineLine K (insert y B)).finitePoints) (a : W.U.finitePoints) :
    Module.finrank E (W.directImage.stalk
      ((puncturedAffineLineIncl K (insert y B)).mapFinitePoints z)).carrier =
      Module.finrank E (W.sheaf.stalk a).carrier := by
  let D := maskedDatum _ T ht F (p.geometric hψ).1
  let x := D.j.mapFinitePoints z
  let y' := W.j.mapFinitePoints a
  apply le_antisymm (finrank_stalk_directImage_le W a _)
  have hz := p.stalk_balance hψ ht hp hi h x
  have ha := p.stalk_balance hψ ht hp hi h y'
  obtain ⟨e⟩ := nonempty_equiv_stalk_directImage W.j W.sheaf a y' rfl
  obtain ⟨f⟩ := nonempty_equiv_stalk_directImage D.j D.sheaf z x rfl
  have hd : Module.finrank E (D.directImage.stalk y').carrier ≤
      Module.finrank E (D.directImage.stalk x).carrier :=
    (finrank_stalk_directImage_le D z y').trans_eq f.toLinearEquiv.finrank_eq.symm
  refine e.toLinearEquiv.finrank_eq.symm.le.trans ?_
  exact Nat.le_of_add_le_add_right (ha.trans_le ((Nat.add_le_add_right hd _).trans_eq hz.symm))

/-- Inertia of the masked input to the next convolution. -/
def maskedInertia (B : Finset K) (y : K) (hy : y ∉ B) (Z : Fin k → Finset K)
    (hZ : ∀ i, (Z i).Nonempty ∧ Z i ⊆ B) (j : ℕ) (hj : j + 2 ≤ k) : LocalInertia K :=
  twistStep (switchSet (Z ⟨j + 1, hj⟩)) (necklaceInertia B y hy Z hZ j hj)

omit [Field K] [Fintype K] [Fact (ringChar K ≠ 2)] in
theorem necklaceRank_succ (hj' : j + 3 ≤ k) :
    necklaceRank B y hy Z hZ (j + 1) hj' =
      rankFun (insert y B) (maskedInertia B y hy Z hZ j (Nat.le_of_succ_le hj')) := by
  cases j <;> rfl

/-- A local presentation of a middle convolution. Only inputs of rank at least two
need the sum of finite invariant dimensions and the twisted stalk at zero. -/
structure LocalPresentation (ψ : AddChar K E) (S : Finset K)
    (D : LisseOnDenseOpen K 2) (I : LocalInertia K) where
  dualLine : LisseOnDenseOpen K 2
  output : WeilSheaf K 2 (puncturedAffineLine K S)
  lisse : output.IsLisse
  forward : D.IsFourierPartner ψ dualLine
  inverse : dualLine.kummerTwist.IsFourierPartner ψ⁻¹ (puncturedDatum S output lisse)
  open_dual : (gmOpen K : Set _) ⊆ Set.range dualLine.j.base
  finite_sum : 2 ≤ I.rank →
    ∑ a ∈ S, rationalStalkRank D.directImage a = ∑ a ∈ S, I.distCount (some a)
  origin : 2 ≤ I.rank → Module.finrank E
    (dualLine.kummerTwist.directImage.stalk (affineLine.origin K)).carrier = I.distCount none

variable {S : Finset K} {D : LisseOnDenseOpen K 2} {I : LocalInertia K}

omit [DecidableEq K] in
theorem LocalPresentation.correction (L : LocalPresentation ψ S D I) (hr : 2 ≤ I.rank) :
    correctionRank L.dualLine ≤ I.rank := by
  rw [correctionRank_eq_finrank_origin L.open_dual, L.origin hr]
  exact I.distCount_le_rank _

omit [DecidableEq K] in
private lemma local_rank {A : WeilSheaf K 2 (puncturedAffineLine K S)} {hA : A.IsLisse}
    (hf : RegularExpansion S A) (hψ : ψ ≠ 1)
    (L : LocalPresentation ψ S (puncturedDatum S A hA) I)
    (z : (puncturedAffineLine K S).finitePoints)
    (hI : 2 ≤ I.rank) (hr : Module.finrank E (A.stalk z).carrier = I.rank)
    (he : compactlySupportedEulerChar A = (1 - (S.card : ℤ)) * I.rank) :
    Module.finrank E (L.output.stalk z).carrier = rankFun S I := by
  have h := rank_open hf hψ L.forward L.inverse L.open_dual z
  rw [hr, show originRank L.dualLine.kummerTwist = I.distCount none from L.origin hI] at h
  have eq : compactlySupportedEulerChar A =
      compactlySupportedEulerChar (puncturedDatum S A hA).directImage -
        ∑ a ∈ S, (rationalStalkRank (puncturedDatum S A hA).directImage a : ℤ) :=
    compactlySupportedEulerChar_puncturedAffineLine A
  rw [eulerChar_directImage_fourierPartner L.forward, ← Nat.cast_sum, L.finite_sum hI,
    Nat.cast_sum, he] at eq
  have e : (∑ a ∈ S, (I.rank - I.distCount (some a)) : ℕ) = I.rank + originRank L.dualLine := by
    apply Nat.cast_injective (R := ℤ)
    rw [sum_rank_sub_distCount_cast, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
      Nat.cast_add, originRank]
    linarith only [eq]
  unfold rankFun
  rw [e]
  omega

/-- Local counts give the exact generic rank with no rank assumption on the output. -/
theorem Prefix.next_rank (p : Prefix ψ B hk Z y hy hZ j hj F) (hψ : ψ ≠ 1)
    (hj' : j + 3 ≤ k)
    (L : LocalPresentation ψ (insert y B)
      (maskedDatum _ _ (nextMask_subset y hZ j hj) F (p.geometric hψ).1)
      (maskedInertia B y hy Z hZ j hj)) :
    ∃ z, Module.finrank E (L.output.stalk z).carrier = necklaceRank B y hy Z hZ (j + 1) hj' := by
  obtain ⟨z, hz⟩ := p.rank
  by_cases hj₀ : j = 0
  · subst j
    cases p with
    | start =>
      refine ⟨z, ?_⟩
      rw [necklaceRank_one]
      exact finrank_first_middleConvolution hψ (nextMask_subset y hZ 0 hk)
        (Finset.mem_insert_self _ _) (fun h ↦ hy ((hZ _).2 h))
        (W := puncturedDatum _ L.output L.lisse) ⟨L.dualLine, L.forward, L.inverse⟩ z
  obtain ⟨hf, he⟩ := p.expansion.masked (nextMask_subset y hZ j hj)
  rw [necklaceRank_succ hj']
  refine ⟨z, local_rank hf hψ L z (necklaceRank_ge_two B y hy Z hZ (by omega) hj) ?_ ?_⟩
  · rw [finrank_stalk_maskTwistOnPunctured, hz]
    rfl
  rw [he, p.euler_at hψ z, hz]
  rfl

/-- The first correction uses the rank of the double cover. The others use the
twisted invariant dimension at the origin. -/
theorem Prefix.correction (p : Prefix ψ B hk Z y hy hZ j hj F) (hψ : ψ ≠ 1)
    (L : LocalPresentation ψ (insert y B)
      (maskedDatum _ _ (nextMask_subset y hZ j hj) F (p.geometric hψ).1)
      (maskedInertia B y hy Z hZ j hj)) :
    correctionRank L.dualLine ≤ necklaceRank B y hy Z hZ j hj := by
  cases j with
  | zero =>
    cases p with
    | start =>
      rw [necklaceRank_zero]
      refine (correctionRank_first hψ (nextMask_subset y hZ 0 hk) (hZ _).1
        (Finset.mem_insert_self _ _) (fun h ↦ hy ((hZ _).2 h)) L.forward L.open_dual).trans ?_
      split <;> decide
  | succ i => exact L.correction (necklaceRank_ge_two B y hy Z hZ (by omega) hj)

end Local

section Assembly

variable {K : Type u} [Field K] [Fintype K] [DecidableEq K] [Fact (ringChar K ≠ 2)]
  {B : Finset K} {y : K} {hy : y ∉ B} {k : ℕ} {hk : 2 ≤ k} {Z : Fin k → Finset K}
  {hZ : ∀ i, (Z i).Nonempty ∧ Z i ⊆ B} {ψ : AddChar K E}

/-- Remaining local Fourier calculation for a fixed cut. Only already constructed
prefixes and transforms known to exist are tested. No Euler, purity, geometric
irreducibility, output rank or output invariant dimensions are requested. -/
def LocalCalculation (hψ : ψ ≠ 1) (B : Finset K) (hk : 2 ≤ k) (Z : Fin k → Finset K)
    (y : K) (hy : y ∉ B) (hZ : ∀ i, (Z i).Nonempty ∧ Z i ⊆ B) : Prop :=
  ∀ (j : ℕ) (hj : j + 3 ≤ k) (F : WeilSheaf K 2 (puncturedAffineLine K (insert y B)))
    (p : Prefix ψ B hk Z y hy hZ j (by omega) F),
    let D := maskedDatum _ _ (nextMask_subset y hZ j (by omega)) F (p.geometric hψ).1
    (∃ W, KatzMC.IsMiddleConvolutionPartner ψ D W) →
      Nonempty (LocalPresentation ψ (insert y B) D (maskedInertia B y hy Z hZ j (by omega)))

variable {hψ : ψ ≠ 1} (h : LocalCalculation hψ B hk Z y hy hZ)

include h in
private lemma advance {j : ℕ} (hj : j + 3 ≤ k)
    {F : WeilSheaf K 2 (puncturedAffineLine K (insert y B))}
    (p : Prefix ψ B hk Z y hy hZ j (by omega) F) :
    ∃ G, Prefix ψ B hk Z y hy hZ (j + 1) hj G ∧
      Nonempty (NecklaceKatzStep ψ (insert y B) _ (nextMask_subset y hZ j (by omega))
        F G (p.geometric hψ).1 (necklaceRank B y hy Z hZ j (by omega))) := by
  obtain ⟨L⟩ := h j hj F p (p.exists_partner hψ)
  obtain ⟨z, hz⟩ := p.next_rank hψ hj L
  let G := L.output.constantTwist (cyclotomicUnit K 2)
  let s : NecklaceKatzStep ψ (insert y B) _ (nextMask_subset y hZ j (by omega))
      F G (p.geometric hψ).1 (necklaceRank B y hy Z hZ j (by omega)) :=
    ⟨L.dualLine, L.output, L.lisse, L.forward, L.inverse, ⟨Iso.refl _⟩, by
      have hc : correctionRank L.dualLine ≤ necklaceRank B y hy Z hZ j (by omega) :=
        p.correction hψ L
      omega⟩
  exact ⟨G, p.next s L.open_dual ⟨z, (normalized_rank (Iso.refl _) z).trans hz⟩, ⟨s⟩⟩

private def stages (h : LocalCalculation hψ B hk Z y hy hZ) :
    (j : ℕ) → (hj : j + 2 ≤ k) →
      { F : WeilSheaf K 2 (puncturedAffineLine K (insert y B)) //
        Prefix ψ B hk Z y hy hZ j hj F }
  | 0, _ => ⟨_, .start⟩
  | j + 1, hj =>
    let p := (stages h j (by omega)).property
    ⟨(advance h hj p).choose, (advance h hj p).choose_spec.1⟩

include h in
/-- At two the local Fourier calculation suffices to build the complete chain. -/
theorem nonempty_necklaceKatzChain_of_local :
    Nonempty (NecklaceKatzChain ψ B hk Z y hy hZ) := by
  refine ⟨necklaceKatzChainOfSteps hψ (fun j hj ↦ (stages h j hj).val) ?_
    (fun j hj _ ↦ (stages h j hj).property.rank) ?_
    (fun j hj _ _ hx _ ↦ (stages h j hj).property.collision hψ _ hx)⟩
  · rw [stages]
    exact ⟨Iso.refl _⟩
  intro j hj hg
  have hp := (stages h j (by omega)).property
  simp only [stages]
  exact (advance h hj hp).choose_spec.2.some

/-- No convolution is needed at length two. -/
theorem nonempty_necklaceKatzChain_two (hψ : ψ ≠ 1) (B : Finset K) (Z : Fin 2 → Finset K)
    (y : K) (hy : y ∉ B) (hZ : ∀ i, (Z i).Nonempty ∧ Z i ⊆ B) :
    Nonempty (NecklaceKatzChain ψ B le_rfl Z y hy hZ) :=
  nonempty_necklaceKatzChain_of_local (hψ := hψ) (by intro j hj; omega)

end Assembly

/-- The necklace estimate reduced to local Fourier data at the prime two. -/
theorem necklace_estimate_of_local
    (h : ∀ (K : Type) [Field K] [Fintype K] [DecidableEq K],
      Fintype.card K % 4 = 1 → ∀ [Fact (ringChar K ≠ 2)]
      (B : Finset K) (y : K) (hy : y ∉ B) {k : ℕ} (hk : 2 ≤ k) (Z : Fin k → Finset K)
      (hZ : ∀ i, (Z i).Nonempty ∧ Z i ⊆ B) (ψ : AddChar K E) (hψ : ψ ≠ 1),
        LocalCalculation hψ B hk Z y hy hZ) :
    ∀ (a : ℕ), ∃ C : ℝ, 0 < C ∧
      ∀ (K : Type) [Field K] [Fintype K] [DecidableEq K],
        Fintype.card K % 4 = 1 →
      ∀ (B : Finset K), B.card ≤ a →
      ∀ (k : ℕ) (hk : 1 ≤ k) (Z : Fin k → Finset K),
        (∀ i, (Z i).Nonempty ∧ Z i ⊆ B) →
        |∑ x : Fin k → K,
            ∏ i : Fin k,
              (∏ z ∈ Z i, (quadraticChar K (x i - z) : ℝ)) *
                (quadraticChar K
                  (x ⟨(i.val + 1) % k,
                    Nat.mod_lt _ (Nat.lt_of_lt_of_le Nat.zero_lt_one hk)⟩ -
                    x i) : ℝ)| ≤
          C * ((a + 1 : ℝ) ^ (k - 2)) * (Fintype.card K : ℝ) ^ (((k : ℝ) + 1) / 2) := by
  apply necklace_estimate_of_katzChain
  intro K _ _ _ hq _ B y hy k hk Z hZ
  obtain ⟨ψ, hψ⟩ := AddChar.exists_ne_one_of_isAlgClosed K E (by
    rw [ringChar.eq_zero]
    exact (CharP.char_is_prime K (ringChar K)).ne_zero.symm)
  exact ⟨2, inferInstance, inferInstance, ψ, hψ,
    nonempty_necklaceKatzChain_of_local (h K hq B y hy hk Z hZ ψ hψ)⟩

end Paley.Arithmetic.NecklaceSealing
