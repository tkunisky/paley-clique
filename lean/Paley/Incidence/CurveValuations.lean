/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Incidence.CurveDegrees
public import Mathlib.NumberTheory.FunctionField
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.EssentialFiniteness

import Mathlib.Algebra.Polynomial.Basis
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.FieldTheory.RatFunc.IntermediateField
import Mathlib.FieldTheory.Relrank
import Paley.Incidence.MobiusChart
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.Jacobson.Ring
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.FieldTheory.SeparablyGenerated
import Mathlib.FieldTheory.PurelyInseparable.Exponent
import Mathlib.RingTheory.RamificationInertia.Basic
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis

/-!
# Orders of rational functions on curves

For a nonconstant function x, normalize over E[x] and count the places above zero by
ramification. Applying the same argument to the inverse counts the poles, so the two
degrees agree even for inseparable projections.

To count rational points, extend constants after adjoining a generic slope. One field
model suffices because a valuation centered at a rational point extends to this model.
For a matrix curve, compare generic evaluation to a specialization with no cancellation.
The reverse bound uses the dimension of the space of functions with prescribed pole bounds.
-/

open scoped IntermediateField WithZero
open IsDedekindDomain MvPolynomial

public section

namespace Paley.Incidence

noncomputable section

variable {E F : Type*} [Field E] [Field F] [Algebra E F]

/-- Mac Lane's separating basis has one element for a function field. -/
theorem exists_separating_transcendence (E F : Type*) [Field E] [Field F] [Algebra E F]
    [IsAlgClosed E] [Algebra.EssFiniteType E F] (h : Algebra.trdeg E F = 1) :
    ∃ t : F, Transcendental E t ∧ FiniteDimensional E⟮t⟯ F ∧ Algebra.IsSeparable E⟮t⟯ F := by
  obtain ⟨s, hs, hsep⟩ :=
    exists_isTranscendenceBasis_and_isSeparable_of_perfectField E F
  have hc := hs.cardinalMk_eq_trdeg.trans h
  rw [Cardinal.mk_fintype, Fintype.card_coe] at hc
  obtain ⟨t, rfl⟩ := Finset.card_eq_one.mp (show s.card = 1 by exact_mod_cast hc)
  rw [Finset.coe_singleton] at hsep
  have := Algebra.EssFiniteType.of_comp E E⟮t⟯ F
  exact ⟨t, hs.1.transcendental ⟨t, by simp⟩,
    Algebra.finite_of_essFiniteType_of_isAlgebraic, hsep⟩

section Normalization

private lemma finite_frob [IsAlgClosed E] (p n : ℕ) [ExpChar E p] :
    (iterateFrobenius (Polynomial E) p n).Finite := by
  let f := iterateFrobenius (Polynomial E) p n
  let g := algebraMap E (Polynomial E)
  rw [RingHom.finite_iff_isIntegral_and_finiteType]
  constructor
  · intro x
    let _ := f.toAlgebra
    exact IsIntegral.of_pow (R := Polynomial E) (n := p ^ n) (expChar_pow_pos E p n)
      (isIntegral_algebraMap (x := x))
  · apply RingHom.FiniteType.of_comp_finiteType (f := g)
    have he : f.comp g = g.comp (iterateFrobenius E p n) :=
      RingHom.ext fun x => (g.map_iterateFrobenius p x n).symm
    rw [he]
    exact (RingHom.finiteType_algebraMap.mpr inferInstance).comp
      (.of_surjective _ (iterateFrobeniusEquiv E p n).surjective)

private lemma noetherian_of_finite_comp {R A B : Type*} [CommRing R] [IsNoetherianRing R]
    [CommRing A] [CommRing B] [Algebra R A] (f : A →+* B) (hf : Function.Injective f)
    (h : (f.comp (algebraMap R A)).Finite) : IsNoetherian R A := by
  let _ := (f.comp (algebraMap R A)).toAlgebra
  have : Module.Finite R B := h
  let g : A →ₐ[R] B := { f with commutes' := fun _ => rfl }
  exact isNoetherian_of_injective g.toLinearMap hf

-- The Frobenius power lands in the separable subextension. Restricting scalars
-- along Frobenius on the polynomial ring still gives a finite module.
private lemma normalization_finite_aux {R M : Type*} [CommRing R] [IsNoetherianRing R]
    [Field M] [Algebra R M] [Algebra M F] [Algebra R F] [IsScalarTower R M F]
    [IsPurelyInseparable.HasExponent M F] [Module.Finite R (integralClosure R M)]
    (p : ℕ) [ExpChar R p] [ExpChar M p] (hf : ∀ n, (iterateFrobenius R p n).Finite) :
    IsNoetherian R (integralClosure R F) := by
  let n := IsPurelyInseparable.exponent M F
  let g := IsPurelyInseparable.iterateFrobenius M F p le_rfl
  have hg (x : integralClosure R F) : g x.val ∈ integralClosure R M := by
    apply IsIntegral.tower_bot (algebraMap M F).injective
    rw [show algebraMap M F (g x.val) = x.val ^ p ^ n from
      IsPurelyInseparable.algebraMap_iterateFrobenius M p le_rfl _]
    exact (show IsIntegral R x.val from x.property).pow _
  let f := (g.comp (algebraMap (integralClosure R F) F)).codRestrict
    (integralClosure R M) hg
  apply noetherian_of_finite_comp f (fun x y h => Subtype.ext (g.injective (congrArg
    Subtype.val h)))
  have he : f.comp (algebraMap R (integralClosure R F)) =
      (algebraMap R (integralClosure R M)).comp (iterateFrobenius R p n) := by
    ext x
    change g (algebraMap R F x) = algebraMap R M (x ^ p ^ n)
    rw [IsScalarTower.algebraMap_apply R M F, map_pow]
    exact IsPurelyInseparable.iterateFrobenius_algebraMap F p le_rfl _
  rw [he]
  exact (RingHom.finite_algebraMap.mpr inferInstance).comp (hf n)

variable [IsAlgClosed E] [Algebra (Polynomial E) F] [Algebra (RatFunc E) F]
  [IsScalarTower (Polynomial E) (RatFunc E) F] [FunctionField E F]

omit [Algebra E F] in
/-- Finiteness of normalization, also for an inseparable choice of coordinate. -/
theorem curve_normalization_finite :
    Module.Finite (Polynomial E) (FunctionField.ringOfIntegers E F) := by
  let M := separableClosure (RatFunc E) F
  let p := ringExpChar E
  have : ExpChar M p :=
    expChar_of_injective_ringHom
      ((algebraMap (RatFunc E) M).comp (algebraMap E (RatFunc E))).injective p
  have : IsScalarTower (Polynomial E) M F := .of_algebraMap_eq fun x => by
    rw [IsScalarTower.algebraMap_apply (Polynomial E) (RatFunc E) M,
      ← IsScalarTower.algebraMap_apply (RatFunc E) M F,
      ← IsScalarTower.algebraMap_apply (Polynomial E) (RatFunc E) F]
  have : Module.Finite (Polynomial E) (integralClosure (Polynomial E) M) :=
    IsIntegralClosure.finite _ (RatFunc E) M _
  have := normalization_finite_aux (F := F) (M := M) (R := Polynomial E)
    p (fun n => finite_frob p n)
  exact inferInstanceAs (Module.Finite (Polynomial E) (integralClosure (Polynomial E) F))

omit [Algebra E F] in
/-- Dedekind property without a separability assumption on the coordinate. -/
theorem curve_normalization_dedekind :
    IsDedekindDomain (FunctionField.ringOfIntegers E F) := by
  let A := FunctionField.ringOfIntegers E F
  have : Module.Finite (Polynomial E) A := curve_normalization_finite
  have : IsNoetherianRing A := isNoetherianRing_iff.mpr
    (isNoetherian_of_tower (Polynomial E) inferInstance)
  have : Ring.DimensionLEOne A := .of_isIntegral (Polynomial E) A
  exact { }

end Normalization

/-- A place is a normalized discrete valuation trivial on the constant field.
The definition is independent of the choice of finite projection. -/
abbrev CurvePlace (E F : Type*) [Field E] [Field F] [Algebra E F] :=
  {v : Valuation F ℤᵐ⁰ // Function.Surjective v ∧ ∀ a : E, v (algebraMap E F a) ≤ 1}

variable (v : CurvePlace E F)

/-- Order at a place. We give zero order zero, and state the laws with nonvanishing
hypotheses where needed. -/
@[expose] def ord_v (x : F) : ℤ := -WithZero.log (v.val x)

theorem ord_mul {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    ord_v v (x * y) = ord_v v x + ord_v v y := by
  unfold ord_v
  rw [map_mul, WithZero.log_mul (by simpa using hx) (by simpa using hy), neg_add]

theorem ord_inv (x : F) : ord_v v x⁻¹ = -ord_v v x := by
  simp [ord_v, WithZero.log_inv]

theorem ord_add_ge_min {x y : F} (h : x + y ≠ 0) :
    min (ord_v v x) (ord_v v y) ≤ ord_v v (x + y) := by
  have aux (z : F) (hz : v.val (x + y) ≤ v.val z) : ord_v v z ≤ ord_v v (x + y) := by
    have hn : v.val (x + y) ≠ 0 := by simpa using h
    exact neg_le_neg ((WithZero.log_le_log hn ((lt_of_lt_of_le (pos_of_ne_zero hn) hz).ne')).mpr hz)
  rcases le_max_iff.mp (v.val.map_add x y) with hx | hy
  · exact min_le_of_left_le (aux x hx)
  · exact min_le_of_right_le (aux y hy)

private lemma val_const {a : E} (ha : a ≠ 0) : v.val (algebraMap E F a) = 1 := by
  refine le_antisymm (v.property.2 a) ?_
  have h := v.property.2 a⁻¹
  rw [map_inv₀, map_inv₀, inv_le_one₀ (pos_of_ne_zero (by simp [ha]))] at h
  exact h

theorem ord_algebraMap_eq_zero (a : E) : ord_v v (algebraMap E F a) = 0 := by
  by_cases ha : a = 0
  · simp [ha, ord_v]
  simp [ord_v, val_const v ha]

private lemma place_ext (w : CurvePlace E F) (h : v.val.IsEquiv w.val) : v = w := by
  obtain ⟨t, ht⟩ := v.property.1 (WithZero.exp (1 : ℤ))
  obtain ⟨s, hs⟩ := w.property.1 (WithZero.exp (1 : ℤ))
  have hmin {x : ℤᵐ⁰} (hx : 1 < x) : WithZero.exp (1 : ℤ) ≤ x := by
    have hn := (zero_lt_one.trans hx).ne'
    rw [← WithZero.exp_log hn, WithZero.exp_le_exp]
    have := (WithZero.log_lt_log one_ne_zero hn).mpr hx
    rw [WithZero.log_one] at this
    exact this
  have hwt : w.val t = WithZero.exp (1 : ℤ) := by
    have h1 : (1 : ℤᵐ⁰) < WithZero.exp (1 : ℤ) := by simp
    refine le_antisymm ?_ (hmin (h.one_lt_iff_one_lt.mp (ht.symm ▸ h1)))
    rw [← hs, ← h.le_iff_le, ht]
    exact hmin (h.one_lt_iff_one_lt.mpr (hs.symm ▸ h1))
  apply Subtype.ext
  ext x
  by_cases hx : x = 0
  · simp [hx]
  have hn : v.val x ≠ 0 := by simpa using hx
  have he : v.val x = v.val (t ^ (v.val x).log) := by
    rw [map_zpow₀, ht, ← WithZero.exp_log hn]
    simp
  rw [h.eq_iff.mp he, map_zpow₀, hwt]
  simpa [map_zpow₀, ht] using he

section Center

variable {A : Type*} [CommRing A] [IsDedekindDomain A] [Algebra A F] [IsFractionRing A F]

variable {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] (ν : Valuation F Γ)

private lemma eq_valuation_of_center (q : HeightOneSpectrum A)
    (hle : ∀ a : A, ν (algebraMap A F a) ≤ 1)
    (hmem : ∀ a : A, a ∈ q.asIdeal ↔ ν (algebraMap A F a) < 1) :
    ν.IsEquiv (q.valuation F) := by
  apply Valuation.isEquiv_iff_val_eq_one.mpr
  intro x
  have h (a : A) : ν (algebraMap A F a) = 1 ↔
      q.valuation F (algebraMap A F a) = 1 := by
    rw [q.valuation_eq_one_iff_notMem, hmem, not_lt]
    exact ⟨fun e => e.ge, fun e => le_antisymm (hle a) e⟩
  obtain ⟨n, d, hd⟩ := q.exists_primeCompl_mul_eq_or_mul_eq x
  have hdq := (q.valuation_eq_one_iff_notMem (K := F)).mpr d.property
  have hdv := (h d.val).mpr hdq
  rcases hd with hd | hd
  · simpa only [← hd, map_mul, hdv, hdq, mul_one] using h n
  · have hv := congrArg ν hd
    have hw := congrArg (q.valuation F) hd
    rw [map_mul, hdv] at hv
    rw [map_mul, hdq] at hw
    exact (eq_one_iff_eq_one_of_mul_eq_one hv).trans
      ((h n).trans (eq_one_iff_eq_one_of_mul_eq_one hw).symm)

private lemma val_integral {R : Type*} [CommRing R] [Algebra R F]
    (h : ∀ r : R, ν (algebraMap R F r) ≤ 1)
    {x : F} (hx : IsIntegral R x) : ν x ≤ 1 := by
  let _ := ((algebraMap R F).codRestrict ν.integer h).toAlgebra
  have : IsScalarTower R ν.integer F := .of_algebraMap_eq fun _ => rfl
  exact (Valuation.integer.integers ν).isIntegral_iff_v_le_one.mp hx.tower_top

private lemma centered (a : A) (ha : a ≠ 0)
    (hle : ∀ b : A, ν (algebraMap A F b) ≤ 1)
    (hlt : ν (algebraMap A F a) < 1) :
    ∃ q : HeightOneSpectrum A, a ∈ q.asIdeal ∧ ν.IsEquiv (q.valuation F) := by
  let g := (algebraMap A F).codRestrict ν.valuationSubring hle
  let I := (IsLocalRing.maximalIdeal ν.valuationSubring).comap g
  have hm (b : A) : b ∈ I ↔ ν (algebraMap A F b) < 1 := by
    rw [show I = _ from rfl, Ideal.mem_comap, Valuation.mem_maximalIdeal_iff]
    rfl
  have hi := (hm a).mpr hlt
  have hn : I ≠ ⊥ := fun e => ha (Ideal.mem_bot.mp (e ▸ hi))
  let q : HeightOneSpectrum A := ⟨I, inferInstance, hn⟩
  exact ⟨q, hi, eq_valuation_of_center ν q hle hm⟩

end Center

section Fiber

variable {A : Type*} [CommRing A] [IsDedekindDomain A] [Algebra (Polynomial E) A]
    [Module.Finite (Polynomial E) A]

omit [IsDedekindDomain A] in
private lemma inertia_one [IsAlgClosed E] (p : Ideal (Polynomial E)) [p.IsMaximal]
    (q : Ideal A) [q.IsPrime] [q.LiesOver p] : q.inertiaDeg (Polynomial E) = 1 := by
  have : q.IsMaximal := .of_liesOver_isMaximal q p
  let _ := Ideal.Quotient.field p
  let _ := Ideal.Quotient.field q
  have := finite_of_finite_type_of_isJacobsonRing E (Polynomial E ⧸ p)
  have : IsAlgClosed (Polynomial E ⧸ p) := IsAlgClosed.of_ringEquiv E _
    (RingEquiv.ofBijective _ IsAlgClosed.algebraMap_bijective_of_isIntegral)
  rw [Ideal.inertiaDeg_eq_of_isMaximal p,
    Algebra.finrank_eq_one_iff_bijective_algebraMap]
  exact IsAlgClosed.algebraMap_bijective_of_isIntegral

variable [Algebra (Polynomial E) F] [IsScalarTower E (Polynomial E) F]
  [Algebra A F] [IsFractionRing A F] [IsScalarTower (Polynomial E) A F]
  [FaithfulSMul (Polynomial E) A]

private lemma bounded_poly {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]
    (ν : Valuation F Γ) (hc : ∀ c : E, ν (algebraMap E F c) ≤ 1)
    (h : ν (algebraMap (Polynomial E) F Polynomial.X) ≤ 1)
    (r : Polynomial E) : ν (algebraMap (Polynomial E) F r) ≤ 1 := by
  induction r using Polynomial.induction_on' with
  | add a b ha hb =>
    rw [map_add]
    exact (ν.map_add _ _).trans (max_le ha hb)
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, map_mul, map_pow]
    refine (mul_le_of_le_one_left zero_le ?_).trans (pow_le_one₀ zero_le h)
    rw [← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply]
    exact hc a

private lemma sum_at_fiber [IsAlgClosed E] (A : Type*) [CommRing A] [IsDedekindDomain A]
    [Algebra (Polynomial E) A] [Module.Finite (Polynomial E) A]
    [Algebra A F] [IsFractionRing A F] [IsScalarTower (Polynomial E) A F]
    [FaithfulSMul (Polynomial E) A] :
    let x := algebraMap (Polynomial E) F Polynomial.X
    (Function.support fun w : CurvePlace E F => (ord_v w x).toNat).Finite ∧
    (∑ᶠ w : CurvePlace E F, (ord_v w x).toNat) = Module.finrank (Polynomial E) A := by
  classical
  intro x
  let p : Ideal (Polynomial E) := Ideal.span {Polynomial.X}
  have hp : p ≠ ⊥ := Ideal.span_singleton_eq_bot.not.mpr Polynomial.X_ne_zero
  have hmax : p.IsMaximal :=
    ((Ideal.span_singleton_prime Polynomial.X_ne_zero).mpr Polynomial.prime_X).isMaximal hp
  let a := algebraMap (Polynomial E) A Polynomial.X
  have ha : a ≠ 0 := (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective _ _)).mpr
    Polynomial.X_ne_zero
  have hx : x = algebraMap A F a := IsScalarTower.algebraMap_apply (Polynomial E) A F _
  let q (i : p.primesOver A) : HeightOneSpectrum A :=
    ⟨i.val, inferInstance, Ideal.ne_bot_of_mem_primesOver hp i.property⟩
  let e (i : p.primesOver A) : CurvePlace E F :=
    ⟨(q i).valuation F, (q i).valuation_surjective F, fun c => by
      rw [IsScalarTower.algebraMap_apply E (Polynomial E) F,
        IsScalarTower.algebraMap_apply (Polynomial E) A F]
      exact (q i).valuation_le_one _⟩
  have hi : Function.Injective e := by
    intro i j hij
    exact Subtype.ext (congrArg HeightOneSpectrum.asIdeal
      (HeightOneSpectrum.valuation_injective F (congrArg Subtype.val hij)))
  let g := fun w : CurvePlace E F => (ord_v w x).toNat
  have hs : Function.support g ⊆ ↑(Finset.univ.image e) := by
    intro w hw
    have hpos : 0 < ord_v w x := by
      change (ord_v w x).toNat ≠ 0 at hw
      omega
    have hn : w.val x ≠ 0 := by simp [hx, ha]
    have hlt : w.val x < 1 := (WithZero.log_lt_log hn one_ne_zero).mp (by
      rw [WithZero.log_one]; exact neg_pos.mp hpos)
    have hb (b : A) : w.val (algebraMap A F b) ≤ 1 :=
      val_integral w.val (bounded_poly w.val w.property.2 hlt.le)
        (Algebra.IsIntegral.isIntegral (R := Polynomial E) b).algebraMap
    obtain ⟨j, hj, hjv⟩ := centered w.val a ha hb (hx ▸ hlt)
    have hjp : j.asIdeal.LiesOver p := (Ideal.liesOver_iff _ _).mpr
      (hmax.eq_of_le Ideal.IsPrime.ne_top' (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hj)))
    let i : p.primesOver A := ⟨j.asIdeal, inferInstance, hjp⟩
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, (place_ext w (e i) hjv).symm⟩
  refine ⟨(Finset.finite_toSet _).subset hs, ?_⟩
  rw [finsum_eq_sum_of_support_subset g hs, Finset.sum_image hi.injOn,
    ← Ideal.sum_ramification_inertia_eq_finrank p A]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inertia_one p, mul_one,
    Ideal.IsDedekindDomain.ramificationIdx_eq_multiplicity p _ (Ideal.map_ne_bot_of_ne_bot hp)]
  change (-WithZero.log ((q i).valuation F x)).toNat = _
  rw [hx, HeightOneSpectrum.valuation_of_algebraMap,
    HeightOneSpectrum.intValuation_eq_exp_neg_multiplicity _ ha, WithZero.log_exp,
    neg_neg, Int.toNat_natCast]
  simp only [p, Ideal.map_span, Set.image_singleton]
  rfl

end Fiber

private lemma finite_adjoin [Algebra.EssFiniteType E F] (hd : Algebra.trdeg E F ≤ 1)
    {x : F} (hx : Transcendental E x) : FiniteDimensional E⟮x⟯ F := by
  have hi : AlgebraicIndependent E ((↑) : ({x} : Set F) → F) :=
    (algebraicIndependent_singleton_iff ⟨x, rfl⟩).mpr hx
  have ht := hi.isTranscendenceBasis_of_trdeg_le_of_finite (by simpa using hd)
  have : Algebra.IsAlgebraic E⟮x⟯ F := by
    have he : Set.range ((↑) : ({x} : Set F) → F) = {x} := Subtype.range_val
    rw [← he]
    exact ht.isAlgebraic_field
  have := Algebra.EssFiniteType.of_comp E E⟮x⟯ F
  exact Algebra.finite_of_essFiniteType_of_isAlgebraic

private lemma at_coordinate {x : F} (hx : Transcendental E x) :
    let _ := (Polynomial.aeval (R := E) x).toRingHom.toAlgebra
    ∃ _ : Algebra (Polynomial E) E⟮x⟯,
      IsScalarTower (Polynomial E) E⟮x⟯ F ∧ IsFractionRing (Polynomial E) E⟮x⟯ := by
  intro inst
  let y : E⟮x⟯ := ⟨x, IntermediateField.mem_adjoin_simple_self E x⟩
  let _ := (Polynomial.aeval (R := E) y).toRingHom.toAlgebra
  have he (r : Polynomial E) : algebraMap (Polynomial E) F r =
      algebraMap E⟮x⟯ F (algebraMap (Polynomial E) E⟮x⟯ r) :=
    Polynomial.aeval_algebraMap_apply F y r
  refine ⟨inferInstance, .of_algebraMap_eq he, ?_⟩
  have : FaithfulSMul (Polynomial E) E⟮x⟯ := (faithfulSMul_iff_algebraMap_injective _ _).mpr
    (fun a b h => (transcendental_iff_injective.mp hx)
      ((he a).trans ((congrArg (algebraMap E⟮x⟯ F) h).trans (he b).symm)))
  refine IsFractionRing.of_field _ _ fun z => ?_
  obtain ⟨a, b, h⟩ := (IntermediateField.mem_adjoin_simple_iff E _).mp z.property
  refine ⟨a, b, (algebraMap E⟮x⟯ F).injective ?_⟩
  rw [map_div₀, ← he, ← he]
  exact h

private lemma zeros_at_coordinate [IsAlgClosed E] {x : F} (hx : Transcendental E x)
    [FiniteDimensional E⟮x⟯ F] :
    (Function.support fun w : CurvePlace E F => (ord_v w x).toNat).Finite ∧
    (∑ᶠ w : CurvePlace E F, (ord_v w x).toNat) = Module.finrank E⟮x⟯ F := by
  let _ := (Polynomial.aeval (R := E) x).toRingHom.toAlgebra
  have : IsScalarTower E (Polynomial E) F := .of_algebraMap_eq fun c =>
    (Polynomial.aeval_C (R := E) x c).symm
  obtain ⟨alg, ht, hq⟩ := at_coordinate hx
  have hi : Function.Injective (algebraMap (Polynomial E) F) :=
    transcendental_iff_injective.mp hx
  let _ := (IsFractionRing.lift (K := RatFunc E) hi).toAlgebra
  have : IsScalarTower (Polynomial E) (RatFunc E) F := .of_algebraMap_eq fun r =>
    (IsFractionRing.lift_algebraMap hi r).symm
  have : FunctionField E F := (functionField_iff E F E⟮x⟯).mpr inferInstance
  let A := FunctionField.ringOfIntegers E F
  have : Module.Finite (Polynomial E) A := curve_normalization_finite
  have : IsDedekindDomain A := curve_normalization_dedekind
  have : FaithfulSMul (Polynomial E) A := (faithfulSMul_iff_algebraMap_injective _ _).mpr
    (FunctionField.ringOfIntegers.algebraMap_injective E F)
  have h := sum_at_fiber (E := E) (F := F) A
  rw [IsFractionRing.finrank_eq (Polynomial E) E⟮x⟯ A F]
  change (Function.support fun w : CurvePlace E F =>
    (ord_v w (Polynomial.aeval (R := E) x Polynomial.X)).toNat).Finite ∧
    (∑ᶠ w : CurvePlace E F, (ord_v w (Polynomial.aeval (R := E) x Polynomial.X)).toNat) =
      Module.finrank (Polynomial E) A at h
  rwa [Polynomial.aeval_X] at h

private lemma inv_adjoin (E : Type*) [Field E] [Algebra E F] (x : F) :
    E⟮x⁻¹⟯ = E⟮x⟯ := by
  apply le_antisymm
  · exact IntermediateField.adjoin_simple_le_iff.mpr
      (IntermediateField.inv_mem _ (IntermediateField.mem_adjoin_simple_self E x))
  · apply IntermediateField.adjoin_simple_le_iff.mpr
    simpa using IntermediateField.inv_mem E⟮x⁻¹⟯
      (IntermediateField.mem_adjoin_simple_self E x⁻¹)

/-- The pole divisor has degree equal to the full field degree, inseparability included. -/
theorem pole_degree [IsAlgClosed E] {x : F} (hx : Transcendental E x)
    [FiniteDimensional E⟮x⟯ F] :
    (∑ᶠ w : CurvePlace E F, (-ord_v w x).toNat) = Module.finrank E⟮x⟯ F := by
  have hi : Transcendental E x⁻¹ := fun h => hx (IsAlgebraic.inv_iff.mp h)
  have : FiniteDimensional E⟮x⁻¹⟯ F := by rw [inv_adjoin]; infer_instance
  simp_rw [← ord_inv]
  exact (zeros_at_coordinate hi).2.trans
    (congrArg (fun K : IntermediateField E F => Module.finrank K F) (inv_adjoin E x))

/-- The pole formula over the rational function field with X sent to x. -/
theorem pole_degree_ratFunc [IsAlgClosed E] {x : F} (hx : Transcendental E x)
    [FiniteDimensional E⟮x⟯ F] :
    let _ := (E⟮x⟯.val.comp (RatFunc.algEquivOfTranscendental x hx).toAlgHom).toRingHom.toAlgebra
    (∑ᶠ w : CurvePlace E F, (-ord_v w x).toNat) = Module.finrank (RatFunc E) F := by
  intro inst
  rw [pole_degree hx]
  symm
  refine Algebra.finrank_eq_of_equiv_equiv
    (RatFunc.algEquivOfTranscendental x hx).toRingEquiv (RingEquiv.refl _) ?_
  rfl

private lemma constant_of_algebraic [IsAlgClosed E] {x : F} (hx : IsAlgebraic E x) :
    ∃ c : E, algebraMap E F c = x := by
  have := IntermediateField.adjoin.finiteDimensional hx.isIntegral
  have h := IntermediateField.mem_adjoin_simple_self E x
  rw [IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic E⟮x⟯] at h
  exact h

section Divisors

variable [IsAlgClosed E] [Algebra.EssFiniteType E F] (hd : Algebra.trdeg E F ≤ 1)

include hd in
theorem ord_finite_support (x : F) :
    (Function.support fun w : CurvePlace E F => ord_v w x).Finite := by
  by_cases hx : IsAlgebraic E x
  · obtain ⟨c, rfl⟩ := constant_of_algebraic hx
    simp [ord_algebraMap_eq_zero]
  have := finite_adjoin hd hx
  have : FiniteDimensional E⟮x⁻¹⟯ F := by rw [inv_adjoin]; infer_instance
  have hi : Transcendental E x⁻¹ := fun h => hx (IsAlgebraic.inv_iff.mp h)
  refine ((zeros_at_coordinate hx).1.union (zeros_at_coordinate hi).1).subset ?_
  intro w hw
  simp only [Function.mem_support, Set.mem_union, ord_inv] at hw ⊢
  omega

include hd in
/-- The degree of a principal divisor vanishes. -/
theorem product_formula (x : F) : (∑ᶠ w : CurvePlace E F, ord_v w x) = 0 := by
  classical
  by_cases hx : IsAlgebraic E x
  · obtain ⟨c, rfl⟩ := constant_of_algebraic hx
    simp [ord_algebraMap_eq_zero]
  have := finite_adjoin hd hx
  let s := (ord_finite_support hd x).toFinset
  have hs (w : CurvePlace E F) : w ∈ s ↔ ord_v w x ≠ 0 := by simp [s, Function.mem_support]
  have he := (zeros_at_coordinate hx).2.trans (pole_degree hx).symm
  rw [finsum_eq_sum_of_support_subset _ (s := s) (by
    intro w hw; rw [Finset.mem_coe, hs]; exact fun h => hw (by simp [h])),
    finsum_eq_sum_of_support_subset _ (s := s) (by
      intro w hw; rw [Finset.mem_coe, hs]; exact fun h => hw (by simp [h]))] at he
  rw [finsum_eq_sum_of_support_subset _ (s := s) (fun w => (hs w).mpr)]
  have h := congrArg (Nat.cast : ℕ → ℤ) he
  simp only [Nat.cast_sum] at h
  rw [← sub_eq_zero, ← Finset.sum_sub_distrib] at h
  exact (Finset.sum_congr rfl fun w _ => show ord_v w x =
    ((ord_v w x).toNat : ℤ) - (-ord_v w x).toNat by omega).trans h

end Divisors

section Points

private lemma discretize [IsAlgClosed E] [Algebra.EssFiniteType E F]
    (hd : Algebra.trdeg E F ≤ 1) {Γ : Type*} [LinearOrderedCommGroupWithZero Γ]
    (ν : Valuation F Γ) (hc : ∀ c : E, ν (algebraMap E F c) ≤ 1)
    {x : F} (hn : x ≠ 0) (hlt : ν x < 1) :
    ∃ w : CurvePlace E F, ν.IsEquiv w.val := by
  have hx : Transcendental E x := by
    intro h
    have hle := val_integral ν hc h.inv.isIntegral
    rw [map_inv₀, inv_le_one₀ (pos_of_ne_zero (by simpa using hn))] at hle
    exact hlt.not_ge hle
  have := finite_adjoin hd hx
  let _ := (Polynomial.aeval (R := E) x).toRingHom.toAlgebra
  have : IsScalarTower E (Polynomial E) F := .of_algebraMap_eq fun c =>
    (Polynomial.aeval_C (R := E) x c).symm
  obtain ⟨alg, ht, hq⟩ := at_coordinate hx
  have hi : Function.Injective (algebraMap (Polynomial E) F) :=
    transcendental_iff_injective.mp hx
  let _ := (IsFractionRing.lift (K := RatFunc E) hi).toAlgebra
  have : IsScalarTower (Polynomial E) (RatFunc E) F := .of_algebraMap_eq fun r =>
    (IsFractionRing.lift_algebraMap hi r).symm
  have : FunctionField E F := (functionField_iff E F E⟮x⟯).mpr inferInstance
  let A := FunctionField.ringOfIntegers E F
  have : Module.Finite (Polynomial E) A := curve_normalization_finite
  have : IsDedekindDomain A := curve_normalization_dedekind
  let a := algebraMap (Polynomial E) A Polynomial.X
  have ha : algebraMap A F a = x :=
    (IsScalarTower.algebraMap_apply (Polynomial E) A F _).symm.trans
      (Polynomial.aeval_X x)
  have ht' : ν (algebraMap (Polynomial E) F Polynomial.X) < 1 := by
    change ν (Polynomial.aeval (R := E) x Polynomial.X) < 1
    rwa [Polynomial.aeval_X]
  have hb (b : A) : ν (algebraMap A F b) ≤ 1 :=
    val_integral ν (bounded_poly ν hc ht'.le)
      (Algebra.IsIntegral.isIntegral (R := Polynomial E) b).algebraMap
  obtain ⟨q, _, hq⟩ := centered ν a (fun h => hn (by rw [← ha, h, map_zero])) hb
    (by rwa [ha])
  exact ⟨⟨q.valuation F, q.valuation_surjective F,
    fun c => hq.le_one_iff_le_one.mp (hc c)⟩, hq⟩

variable {L : Type*} [Field L]

/-- Rational points on the component p where D vanishes. -/
@[expose] def ratZeros (p : Ideal (MvPolynomial (Fin 3) L)) (D : MvPolynomial (Fin 3) L) :
    Set (Fin 3 → L) :=
  {x | (∀ f ∈ p, eval x f = 0) ∧ eval x D = 0}

private lemma valuation_at_point {R : Type*} [CommRing R]
    (g : R →+* F) (l : R →+* L) (hk : RingHom.ker g ≤ RingHom.ker l) :
    ∃ B : ValuationSubring F, (∀ r, B.valuation (g r) ≤ 1) ∧
      ∀ r, l r = 0 → B.valuation (g r) < 1 := by
  let I := (RingHom.ker l).map g.rangeRestrict
  have hI : I ≠ ⊤ := by
    intro h
    unfold I at h
    have he := Ideal.comap_map_of_surjective _ g.rangeRestrict_surjective (RingHom.ker l)
    have hle : Ideal.comap g.rangeRestrict ⊥ ≤ RingHom.ker l :=
      fun x hx => hk (show g x = 0 from congrArg Subtype.val (Ideal.mem_bot.mp hx))
    rw [sup_eq_left.mpr hle, h, Ideal.comap_top] at he
    have hone : (1 : R) ∈ RingHom.ker l := by rw [← he]; trivial
    exact one_ne_zero ((map_one l).symm.trans (RingHom.mem_ker.mp hone))
  obtain ⟨B, hb, hm⟩ := I.image_subset_nonunits_valuationSubring hI
  exact ⟨B, fun r => (B.valuation_le_one_iff _).mpr (hb ⟨r, rfl⟩),
    fun r hr => B.mem_nonunits_iff.mp (hm
      ⟨g.rangeRestrict r, Ideal.mem_map_of_mem _ (RingHom.mem_ker.mpr hr), rfl⟩)⟩

/-- Local pole order, zero on all regular functions including zero. -/
@[expose] def pole (w : CurvePlace E F) (x : F) : ℕ := (-ord_v w x).toNat

variable [IsAlgClosed E] [Algebra.EssFiniteType E F] (hd : Algebra.trdeg E F ≤ 1)

include hd in
private lemma finite_pole (x : F) : (Function.support fun w : CurvePlace E F => pole w x).Finite :=
  (ord_finite_support hd x).subset fun w hw h => hw (by
    change ord_v w x = 0 at h
    simp [pole, h])

include hd in
private lemma degree_balance (x : F) :
    (∑ᶠ w : CurvePlace E F, (ord_v w x).toNat) = ∑ᶠ w : CurvePlace E F, pole w x := by
  by_cases hx : IsAlgebraic E x
  · obtain ⟨c, rfl⟩ := constant_of_algebraic hx
    simp [pole, ord_algebraMap_eq_zero]
  have := finite_adjoin hd hx
  exact (zeros_at_coordinate hx).2.trans (pole_degree hx).symm

private lemma count_positive {ι J : Type*} {f : J → ℕ} (hf : (Function.support f).Finite)
    (g : ι → J) (hi : Function.Injective g) (hp : ∀ i, f (g i) ≠ 0) :
    Finite ι ∧ Nat.card ι ≤ ∑ᶠ j, f j := by
  classical
  let e : ι → Function.support f := fun i => ⟨g i, hp i⟩
  have he : Function.Injective e := fun _ _ h => hi (congrArg Subtype.val h)
  have : Finite (Function.support f) := hf
  have : Finite ι := Finite.of_injective e he
  refine ⟨this, (Nat.card_le_card_of_injective e he).trans ?_⟩
  rw [Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card _ hf,
    finsum_eq_sum_of_support_subset _ (s := hf.toFinset) (by simp)]
  simpa using Finset.sum_le_sum (s := hf.toFinset) fun i hi' =>
    Nat.one_le_iff_ne_zero.mpr (hf.mem_toFinset.mp hi')

variable [Algebra L E] [Algebra L F] [IsScalarTower L E F] [Algebra.IsAlgebraic L E]

include hd in
private lemma place_at_point (g : MvPolynomial (Fin 3) L →ₐ[L] F)
    (D : MvPolynomial (Fin 3) L) (hD : g D ≠ 0) (x : Fin 3 → L)
    (hx : x ∈ ratZeros (RingHom.ker g) D) :
    ∃ w : CurvePlace E F, 0 < ord_v w (g D) ∧
      ∀ i, w.val (g (X i) - algebraMap L F (x i)) < 1 := by
  obtain ⟨B, hb, hm⟩ := valuation_at_point g.toRingHom (eval x)
    (fun r h => hx.1 r h)
  have hc (c : L) : B.valuation (algebraMap L F c) ≤ 1 := by
    rw [← g.commutes]
    exact hb _
  have he (c : E) : B.valuation (algebraMap E F c) ≤ 1 :=
    val_integral B.valuation hc (Algebra.IsAlgebraic.isAlgebraic (R := L) c).isIntegral.algebraMap
  have hlt := hm D hx.2
  obtain ⟨w, hw⟩ := discretize hd B.valuation he hD hlt
  refine ⟨w, ?_, fun i => hw.lt_one_iff_lt_one.mp ?_⟩
  · apply neg_pos.mpr
    simpa using (WithZero.log_lt_log (show w.val (g D) ≠ 0 by simpa using hD)
      one_ne_zero).mpr (hw.lt_one_iff_lt_one.mp hlt)
  · rw [← g.commutes, ← map_sub]
    exact hm _ (by simp [algebraMap_eq])

include hd in
/-- Rational points give distinct places even if the scalar extension is not reduced. -/
theorem card_zeros_le_poles (g : MvPolynomial (Fin 3) L →ₐ[L] F)
    (D : MvPolynomial (Fin 3) L) (hD : g D ≠ 0) :
    (ratZeros (RingHom.ker g) D).Finite ∧
    (ratZeros (RingHom.ker g) D).ncard ≤ ∑ᶠ w : CurvePlace E F, pole w (g D) := by
  let S := ratZeros (RingHom.ker g) D
  choose e he hx using fun x : S => place_at_point hd g D hD x.val x.property
  have hi : Function.Injective e := by
    intro x y h
    apply Subtype.ext
    funext i
    have hy := hx y i
    rw [← h] at hy
    have ht := ((e x).val.map_sub _ _).trans_lt (max_lt (hx x i) hy)
    rw [sub_sub_sub_cancel_left, ← map_sub,
      IsScalarTower.algebraMap_apply L E F] at ht
    by_contra hn
    have hn' : algebraMap L E (y.val i - x.val i) ≠ 0 := by
      exact (map_ne_zero_iff _ (algebraMap L E).injective).mpr (sub_ne_zero.mpr (Ne.symm hn))
    rw [val_const _ hn'] at ht
    exact lt_irrefl _ ht
  rw [← degree_balance hd, ← Nat.card_coe_set_eq]
  have hf : (Function.support fun w : CurvePlace E F => (ord_v w (g D)).toNat).Finite :=
    (ord_finite_support hd (g D)).subset fun w hw h => hw (by
      change ord_v w (g D) = 0 at h
      simp [h])
  exact count_positive hf e hi (fun x => by have := he x; omega)

end Points

section Bounds

private lemma pole_le_iff (x : F) (n : ℕ) :
    pole v x ≤ n ↔ v.val x ≤ WithZero.exp (n : ℤ) := by
  by_cases hx : x = 0
  · simp [hx, pole, ord_v]
  rw [← WithZero.log_le_log (show v.val x ≠ 0 by simpa using hx)
    (show WithZero.exp (n : ℤ) ≠ (0 : ℤᵐ⁰) from WithZero.exp_ne_zero),
    WithZero.log_exp, pole, ord_v, neg_neg]
  omega

private lemma pole_mul (x y : F) : pole v (x * y) ≤ pole v x + pole v y := by
  by_cases hx : x = 0
  · simp [hx, pole, ord_v]
  by_cases hy : y = 0
  · simp [hy, pole, ord_v]
  unfold pole
  rw [ord_mul v hx hy]
  omega

private lemma pole_pow (x : F) (n : ℕ) : pole v (x ^ n) ≤ n * pole v x := by
  induction n with
  | zero => simp [pole, ord_v]
  | succ n ih =>
    rw [pow_succ, Nat.succ_mul]
    exact (pole_mul v _ _).trans (Nat.add_le_add_right ih _)

private lemma pole_sum {ι : Type*} (s : Finset ι) (f : ι → F) {n : ℕ}
    (h : ∀ i ∈ s, pole v (f i) ≤ n) : pole v (∑ i ∈ s, f i) ≤ n :=
  (pole_le_iff v _ _).mpr (v.val.map_sum_le fun i hi => (pole_le_iff v _ _).mp (h i hi))

variable {L : Type*} [Field L] [Algebra L E] [Algebra L F] [IsScalarTower L E F]

private lemma pole_poly (g : MvPolynomial (Fin 3) L →ₐ[L] F)
    (D : MvPolynomial (Fin 3) L) {n : ℕ}
    (h : ∀ m ∈ D.support, m 0 * pole v (g (X 0)) + m 1 * pole v (g (X 1)) +
      m 2 * pole v (g (X 2)) ≤ n) : pole v (g D) ≤ n := by
  conv_lhs => rw [D.as_sum, map_sum]
  apply pole_sum
  intro m hm
  rw [monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_three,
    map_mul, ← algebraMap_eq, g.commutes, IsScalarTower.algebraMap_apply L E F]
  refine (pole_mul v _ _).trans ?_
  rw [show ∀ a, pole v (algebraMap E F a) = 0 by simp [pole, ord_algebraMap_eq_zero],
    zero_add, map_mul, map_mul, map_pow, map_pow, map_pow]
  exact (pole_mul v _ _).trans ((Nat.add_le_add
    ((pole_mul v _ _).trans (Nat.add_le_add (pole_pow v _ _) (pole_pow v _ _)))
    (pole_pow v _ _)).trans (h m hm))

private lemma finite_max {ι : Type*} {f g : ι → ℕ}
    (hf : (Function.support f).Finite) (hg : (Function.support g).Finite) :
    (Function.support fun i => max (f i) (g i)).Finite := by
  apply (hf.union hg).subset
  simp only [Set.subset_def, Function.mem_support, Set.mem_union]
  intro i
  omega

variable [IsAlgClosed E] [Algebra.EssFiniteType E F] (hd : Algebra.trdeg E F ≤ 1)
    [Algebra.IsAlgebraic L E]

include hd in
/-- The bidegree estimate before identifying the two projection degrees. -/
theorem card_zeros_le_bidegree_poles (g : MvPolynomial (Fin 3) L →ₐ[L] F)
    (D : MvPolynomial (Fin 3) L) (hD : g D ≠ 0) :
    (ratZeros (RingHom.ker g) D).Finite ∧
    (ratZeros (RingHom.ker g) D).ncard ≤
      degY3 D * (∑ᶠ w : CurvePlace E F, pole w (g (X 0))) +
      degBC3 D * (∑ᶠ w : CurvePlace E F, max (pole w (g (X 1))) (pole w (g (X 2)))) := by
  obtain ⟨hfin, hn⟩ := card_zeros_le_poles hd g D hD
  refine ⟨hfin, hn.trans ?_⟩
  let a := fun w : CurvePlace E F => degY3 D * pole w (g (X 0))
  let b := fun w : CurvePlace E F =>
    degBC3 D * max (pole w (g (X 1))) (pole w (g (X 2)))
  have ha : (Function.support a).Finite := (finite_pole hd _).subset
    (Function.support_mul_subset_right (fun _ => degY3 D) _)
  have hb : (Function.support b).Finite :=
    (finite_max (finite_pole hd _) (finite_pole hd _)).subset
      (Function.support_mul_subset_right (fun _ => degBC3 D) _)
  rw [mul_finsum, mul_finsum, ← finsum_add_distrib ha hb]
  apply finsum_le_finsum (finite_pole hd _) ((ha.union hb).subset (Function.support_add a b))
  intro w
  apply pole_poly
  intro m hm
  rw [add_assoc]
  refine Nat.add_le_add (Nat.mul_le_mul_right _ (degreeOf_le_iff.mp le_rfl m hm)) ?_
  refine le_trans ?_ (Nat.mul_le_mul_right _ (Finset.le_sup (f := fun m => m 1 + m 2) hm))
  rw [add_mul]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (le_max_left _ _))
    (Nat.mul_le_mul_left _ (le_max_right _ _))

end Bounds

section Projection

variable {L K : Type*} [Field L] [Field K] [Algebra L K]

private lemma degree_change (f : K →+* F) (A : Subfield K) (B : Subfield F)
    (h : A.map f ≤ B) (ht : B ⊔ f.fieldRange = ⊤) [FiniteDimensional A K] :
    FiniteDimensional B F ∧ Module.finrank B F ≤ Module.finrank A K := by
  have he : (A.map f).relfinrank f.fieldRange = Module.finrank A K := by
    rw [f.fieldRange_eq_map, Subfield.relfinrank_map_map, Subfield.relfinrank_top_right]
  have hn := he.symm ▸ (Module.finrank_pos (R := A) (M := K)).ne'
  have hr := Subfield.relrank_sup_sup_le B (Subfield.relfinrank_ne_zero_iff.mp hn)
  rw [sup_eq_right.mpr h, sup_comm f.fieldRange, ht] at hr
  have hf := Subfield.relfinrank_ne_zero_iff.mpr
    (hr.trans_lt (Subfield.relfinrank_ne_zero_iff.mp hn))
  rw [Subfield.relfinrank_top_right] at hf
  have hb := Subfield.relfinrank_sup_sup_le B hn
  rw [sup_eq_right.mpr h, sup_comm f.fieldRange, ht, Subfield.relfinrank_top_right, he] at hb
  exact ⟨Module.finite_of_finrank_pos (Nat.pos_of_ne_zero hf), hb⟩

private lemma adjoin_change (f : K →+* F)
    (hc : ∀ a : L, ∃ b : E, f (algebraMap L K a) = algebraMap E F b)
    (ht : ∀ B : Subfield F, (∀ c, algebraMap E F c ∈ B) → (∀ x, f x ∈ B) → B = ⊤)
    (x : K) [FiniteDimensional L⟮x⟯ K] :
    FiniteDimensional E⟮f x⟯ F ∧ Module.finrank E⟮f x⟯ F ≤ Module.finrank L⟮x⟯ K := by
  let B := E⟮f x⟯
  have h : L⟮x⟯.toSubfield.map f ≤ B.toSubfield := by
    rintro _ ⟨y, hy, rfl⟩
    change y ∈ L⟮x⟯ at hy
    change f y ∈ B
    induction hy using IntermediateField.adjoin_induction with
    | mem y hy =>
      obtain rfl : y = x := hy
      exact IntermediateField.mem_adjoin_simple_self E _
    | algebraMap a =>
      obtain ⟨b, hb⟩ := hc a
      rw [hb]
      exact B.algebraMap_mem _
    | add _ _ _ _ ha hb => rw [map_add]; exact B.add_mem ha hb
    | inv _ _ ha => rw [map_inv₀]; exact B.inv_mem ha
    | mul _ _ _ _ ha hb => rw [map_mul]; exact B.mul_mem ha hb
  have : FiniteDimensional L⟮x⟯.toSubfield K :=
    inferInstanceAs (FiniteDimensional L⟮x⟯ K)
  refine degree_change f L⟮x⟯.toSubfield B.toSubfield h (ht _ ?_ ?_)
  · exact fun c => (le_sup_left : B.toSubfield ≤ B.toSubfield ⊔ f.fieldRange)
      (B.algebraMap_mem c)
  · exact fun y => (le_sup_right : f.fieldRange ≤ B.toSubfield ⊔ f.fieldRange) ⟨y, rfl⟩

private lemma dim_change [Algebra.EssFiniteType L K] (hd : Algebra.trdeg L K ≤ 1)
    (f : K →+* F) (hc : ∀ a : L, ∃ b : E, f (algebraMap L K a) = algebraMap E F b)
    (ht : ∀ B : Subfield F, (∀ c, algebraMap E F c ∈ B) → (∀ x, f x ∈ B) → B = ⊤) :
    Algebra.trdeg E F ≤ 1 := by
  by_cases h : ∃ x : K, Transcendental L x
  · obtain ⟨x, hx⟩ := h
    have := finite_adjoin hd hx
    have := (adjoin_change f hc ht x).1
    have : Algebra.IsAlgebraic (Algebra.adjoin E {f x}) F :=
      IntermediateField.isAlgebraic_adjoin_iff_top.mp inferInstance
    simpa using Algebra.IsAlgebraic.trdeg_le_cardinalMk E ({f x} : Set F)
  have : Algebra.IsAlgebraic L K := ⟨fun x => by_contra fun h' => h ⟨x, h'⟩⟩
  have := Algebra.finite_of_essFiniteType_of_isAlgebraic (F := L) (E := K)
  have := Module.Finite.right L L⟮(0 : K)⟯ K
  have he := (adjoin_change f hc ht 0).1
  rw [map_zero, IntermediateField.adjoin_simple_eq_bot_iff.mpr (zero_mem _)] at he
  have : Module.Finite E F := .trans (⊥ : IntermediateField E F) F
  exact (trdeg_eq_zero_iff.mpr inferInstance).le.trans zero_le_one

variable (p : Ideal (MvPolynomial (Fin 3) L)) [p.IsPrime]

/-- Function field of the prime component. -/
abbrev Frac3 := FractionRing (MvPolynomial (Fin 3) L ⧸ p)

/-- Coordinate functions in the component's function field. -/
@[expose] def genericPoint : MvPolynomial (Fin 3) L →ₐ[L] Frac3 p :=
  (Algebra.algHom L _ (Frac3 p)).comp (Ideal.Quotient.mkₐ L p)

omit [p.IsPrime] in
private lemma generic_ker : RingHom.ker (genericPoint p) = p := by
  ext x
  change algebraMap _ (Frac3 p) (Ideal.Quotient.mk p x) = 0 ↔ _
  rw [map_eq_zero_iff _ (IsFractionRing.injective _ _), Ideal.Quotient.eq_zero_iff_mem]

private lemma extend_generic (g : MvPolynomial (Fin 3) L →+* F) (hk : RingHom.ker g = p) :
    ∃ f : Frac3 p →+* F, ∀ r, f (genericPoint p r) = g r := by
  have hz : ∀ r ∈ p, g r = 0 := fun r h => RingHom.mem_ker.mp (hk.symm ▸ h)
  have hi : Function.Injective (Ideal.Quotient.lift p g hz) :=
    RingHom.lift_injective_of_ker_le_ideal p hz hk.le
  exact ⟨IsFractionRing.lift hi, fun r => IsFractionRing.lift_algebraMap hi _⟩

private lemma projection_eq_adjoin (z : MvPolynomial (Fin 3) L)
    (hx : Transcendental L (genericPoint p z)) :
    projectionDegree (Polynomial.aeval (R := L) z).toRingHom p =
      Module.finrank L⟮genericPoint p z⟯ (Frac3 p) := by
  classical
  let x := genericPoint p z
  let φ := (algebraMap _ (Frac3 p)).comp
    ((Ideal.Quotient.mk p).comp (Polynomial.aeval (R := L) z).toRingHom)
  have he (a : Polynomial L) : Polynomial.aeval x a = φ a :=
    Polynomial.aeval_algHom_apply (genericPoint p) z a
  have hi : Function.Injective φ := fun a b h =>
    (transcendental_iff_injective.mp hx) ((he a).trans (h.trans (he b).symm))
  unfold projectionDegree
  dsimp only
  rw [dite_eq_left hi]
  let _ := (IsFractionRing.lift (K := RatFunc L) hi).toAlgebra
  let e := RatFunc.algEquivOfTranscendental x hx
  refine Algebra.finrank_eq_of_equiv_equiv e.toRingEquiv (RingEquiv.refl _) ?_
  apply IsFractionRing.ringHom_ext (A := Polynomial L)
  intro r
  change algebraMap L⟮x⟯ (Frac3 p) (e _) = IsFractionRing.lift hi _
  rw [IsFractionRing.lift_algebraMap, ← he, RatFunc.algEquivOfTranscendental_algebraMap,
    ← Polynomial.aeval_algebraMap_apply]
  rfl

end Projection

section Model

variable {L : Type*} [Field L] [Algebra L E] [Algebra L F] [IsScalarTower L E F]

private def Generates (E : Type*) [Field E] [Algebra E F] (x : Fin 3 → F) : Prop :=
  ∀ B : Subfield F, (∀ c, algebraMap E F c ∈ B) → (∀ i, x i ∈ B) → B = ⊤

private lemma map_generic (p : Ideal (MvPolynomial (Fin 3) L)) [p.IsPrime]
    (g : MvPolynomial (Fin 3) L →ₐ[L] F) (hk : RingHom.ker g = p) :
    ∃ f : Frac3 p →ₐ[L] F, ∀ r, f (genericPoint p r) = g r := by
  obtain ⟨f, hf⟩ := extend_generic p g.toRingHom hk
  have hc (a : L) : f (algebraMap L (Frac3 p) a) = algebraMap L F a := by
    rw [← (genericPoint p).commutes, hf]
    exact g.commutes a
  exact ⟨{ f with commutes' := hc }, hf⟩

private lemma model_trdeg (p : Ideal (MvPolynomial (Fin 3) L)) [p.IsPrime]
    (hd : Algebra.trdeg L (Frac3 p) ≤ 1)
    (g : MvPolynomial (Fin 3) L →ₐ[L] F) (hk : RingHom.ker g = p)
    (ht : Generates E fun i => g (X i)) : Algebra.trdeg E F ≤ 1 := by
  obtain ⟨f, hf⟩ := map_generic p g hk
  exact dim_change hd f.toRingHom (fun a => ⟨algebraMap L E a, (f.commutes a).trans
    (IsScalarTower.algebraMap_apply L E F _)⟩)
    (fun B hB h => ht B hB (fun i => by
      change g (X i) ∈ B
      rw [← hf]
      exact h _))

private lemma model_degree [IsAlgClosed E] [Algebra.EssFiniteType E F]
    (p : Ideal (MvPolynomial (Fin 3) L)) [p.IsPrime]
    (hd : Algebra.trdeg L (Frac3 p) ≤ 1)
    (g : MvPolynomial (Fin 3) L →ₐ[L] F) (hk : RingHom.ker g = p)
    (ht : Generates E fun i => g (X i)) (z : MvPolynomial (Fin 3) L) :
    (∑ᶠ w : CurvePlace E F, pole w (g z)) ≤
      projectionDegree (Polynomial.aeval (R := L) z).toRingHom p := by
  by_cases hz : IsAlgebraic E (g z)
  · obtain ⟨c, hc⟩ := constant_of_algebraic hz
    simp [← hc, pole, ord_algebraMap_eq_zero]
  obtain ⟨f, hf⟩ := map_generic p g hk
  have hx : Transcendental L (genericPoint p z) := by
    intro ha
    have h := ha.algHom f
    rw [hf] at h
    exact hz (h.tower_top E)
  have := finite_adjoin hd hx
  have := finite_adjoin (model_trdeg p hd g hk ht) hz
  rw [projection_eq_adjoin p z hx]
  refine (pole_degree hz).le.trans ?_
  have h := (adjoin_change f.toRingHom (fun a => ⟨algebraMap L E a, (f.commutes a).trans
    (IsScalarTower.algebraMap_apply L E F _)⟩)
    (fun B hB h => ht B hB (fun i => by
      change g (X i) ∈ B
      rw [← hf]
      exact h _))
    (genericPoint p z)).2
  change Module.finrank E⟮f (genericPoint p z)⟯ F ≤ _ at h
  rwa [hf] at h

private lemma generic_generates (p : Ideal (MvPolynomial (Fin 3) L)) [p.IsPrime] :
    Generates L fun i => genericPoint p (X i) := by
  intro B hc hx
  have hm (r : MvPolynomial (Fin 3) L) : genericPoint p r ∈ B := by
    induction r using MvPolynomial.induction_on with
    | C a => rw [← algebraMap_eq, AlgHom.commutes]; exact hc a
    | add _ _ h k => rw [map_add]; exact B.add_mem h k
    | mul_X _ i h => rw [map_mul]; exact B.mul_mem h (hx i)
  apply top_unique
  intro x _
  obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective (MvPolynomial (Fin 3) L ⧸ p) x
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
  exact B.div_mem (hm a) (hm b)

end Model

universe u

private lemma with_model {L : Type u} [Field L]
    (p : Ideal (MvPolynomial (Fin 3) L)) [p.IsPrime] {P : Prop}
    (h : ∀ (E F : Type u) [Field E] [Field F] [Algebra L E] [Algebra L F] [Algebra E F]
      [IsScalarTower L E F] [IsAlgClosed E] [Algebra.IsAlgebraic L E]
      [Algebra.EssFiniteType E F] (g : MvPolynomial (Fin 3) L →ₐ[L] F),
      RingHom.ker g = p → Generates E (fun i => g (X i)) → P) : P := by
  let A := AlgebraicClosure (Frac3 p)
  let E := algebraicClosure L A
  let φ := (Algebra.algHom L (Frac3 p) A).comp (genericPoint p)
  let x := fun i : Fin 3 => φ (X i)
  let B := IntermediateField.adjoin E (Set.range x)
  have hm (i : Fin 3) : x i ∈ B := IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩
  let y : Fin 3 → B := fun i => ⟨x i, hm i⟩
  have : IsAlgClosed E := IsAlgClosure.isAlgClosed L
  have : IsScalarTower L B A := .of_algebraMap_eq fun _ => rfl
  let g := aeval (R := L) y
  have he : (Algebra.algHom L B A).comp g = φ := by
    ext i
    rw [AlgHom.comp_apply, show g (X i) = y i from aeval_X _ _]
    rfl
  have : Algebra.EssFiniteType E B :=
    IntermediateField.essFiniteType_iff.mpr
      (IntermediateField.fg_adjoin_of_finite (Set.finite_range x))
  refine h E B g ?_ ?_
  · refine Eq.trans ?_ (generic_ker p)
    ext r
    rw [RingHom.mem_ker, RingHom.mem_ker,
      ← map_eq_zero_iff _ (Algebra.algHom L B A).injective]
    change ((Algebra.algHom L B A).comp g) r = 0 ↔ _
    rw [he]
    exact map_eq_zero_iff _ (Algebra.algHom L (Frac3 p) A).injective
  · intro S hc hs
    have hs' (i) : y i ∈ S := by simpa [g] using hs i
    let T := S.map (algebraMap B A)
    have ht (a : A) (ha : a ∈ B) : a ∈ T := by
      induction ha using IntermediateField.adjoin_induction with
      | mem z hz =>
        obtain ⟨i, rfl⟩ := hz
        exact ⟨y i, hs' i, rfl⟩
      | algebraMap c =>
        exact ⟨_, hc c, (IsScalarTower.algebraMap_apply E B A c).symm⟩
      | add _ _ _ _ ha hb => exact T.add_mem ha hb
      | inv _ _ ha => exact T.inv_mem ha
      | mul _ _ _ _ ha hb => exact T.mul_mem ha hb
    apply top_unique
    intro a _
    obtain ⟨b, hb, heq⟩ := ht a.val a.property
    exact (show b = a from Subtype.ext heq) ▸ hb

section Slope

variable {L K : Type*} [Field L] [Field K] [Algebra L K] [Algebra.EssFiniteType L K]
  [Algebra L E] [Algebra L F] [IsScalarTower L E F]

private lemma eval_close {x : F} {u : E}
    (h : v.val (x - algebraMap E F u) < 1) (r : Polynomial L) :
    v.val (Polynomial.aeval x r - algebraMap E F (Polynomial.aeval u r)) < 1 := by
  have hx : v.val x ≤ 1 := by
    simpa using (v.val.map_add _ _).trans
      (max_le h.le (v.property.2 u))
  induction r using Polynomial.induction_on with
  | C c => simp [IsScalarTower.algebraMap_apply L E F]
  | add a b ha hb =>
    rw [map_add, map_add, map_add, add_sub_add_comm]
    exact (v.val.map_add _ _).trans_lt (max_lt ha hb)
  | monomial n c ih =>
    have H (a b t s : F) (ht : v.val t ≤ 1) (hb : v.val b ≤ 1)
        (he : v.val (a - b) < 1) (hs : v.val (t - s) < 1) :
        v.val (a * t - b * s) < 1 := by
      rw [show a * t - b * s = (a - b) * t + b * (t - s) by ring]
      apply (v.val.map_add _ _).trans_lt
      rw [map_mul, map_mul]
      exact max_lt ((mul_le_of_le_one_right zero_le ht).trans_lt he)
        ((mul_le_of_le_one_left zero_le hb).trans_lt hs)
    rw [pow_succ, ← mul_assoc, map_mul, map_mul (Polynomial.aeval u),
      map_mul (algebraMap E F), Polynomial.aeval_X, Polynomial.aeval_X]
    exact H _ _ _ _ hx (v.property.2 _) ih h

private lemma no_close (hd : Algebra.trdeg L K ≤ 1) (f : K →ₐ[L] F)
    {u : E} (hu : Transcendental L u) (z c : K) (hp : 1 < v.val (f c)) :
    ¬ v.val (f z - algebraMap E F u) < 1 := by
  intro h
  have hr (r : Polynomial L) (hr : r ≠ 0) :
      v.val (f (Polynomial.aeval z r)) = 1 := by
    have hn : Polynomial.aeval u r ≠ 0 :=
      (map_ne_zero_iff _ (transcendental_iff_injective.mp hu)).mpr hr
    have he := val_const v hn
    rw [← Polynomial.aeval_algHom_apply]
    refine Eq.trans ?_ he
    exact v.val.map_eq_of_sub_lt (by rw [he]; exact eval_close v h r)
  have hz : Transcendental L z := by
    rintro ⟨r, hr', he⟩
    simpa [he] using hr r hr'
  have := finite_adjoin hd hz
  let ν := v.val.comap f.toRingHom
  have hc (a : L⟮z⟯) : ν (algebraMap L⟮z⟯ K a) ≤ 1 := by
    obtain ⟨r, s, he⟩ := (IntermediateField.mem_adjoin_simple_iff L _).mp a.property
    change v.val (f a.val) ≤ 1
    rw [he, map_div₀, map_div₀]
    by_cases hs : s = 0
    · simp [hs]
    rw [hr s hs, div_one]
    by_cases hr' : r = 0
    · simp [hr']
    exact (hr r hr').le
  exact hp.not_ge (val_integral ν hc (IsIntegral.of_finite L⟮z⟯ c))

/-- A transcendental constant cannot cancel a pole from the original function field. -/
theorem pole_linear_combination (hd : Algebra.trdeg L K ≤ 1) (f : K →ₐ[L] F)
    {u : E} (hu : Transcendental L u) (b c : K) :
    max (pole v (f b)) (pole v (f c)) ≤ pole v (f b + algebraMap E F u * f c) := by
  let y := f b + algebraMap E F u * f c
  have hc : pole v (f c) ≤ pole v y := by
    by_contra! h
    have hval : WithZero.exp (pole v y : ℤ) < v.val (f c) :=
      lt_of_not_ge (mt (pole_le_iff v _ _).mpr h.not_ge)
    have hp : 1 < v.val (f c) := lt_of_le_of_lt (by simp) hval
    have hy := ((pole_le_iff v y _).mp le_rfl).trans_lt hval
    apply no_close v hd f hu (-b / c) c hp
    have hn : f c ≠ 0 := by intro h; simp [h] at hp
    rw [map_div₀, map_neg, show -f b / f c - algebraMap E F u = -(y / f c) by
      unfold y; field_simp; ring, v.val.map_neg, map_div₀]
    exact (div_lt_one₀ (zero_lt_one.trans hp)).mpr hy
  refine max_le ?_ hc
  have hv := (pole_le_iff v _ _).mp hc
  have hw := (pole_le_iff v y _).mp le_rfl
  apply (pole_le_iff v _ _).mpr
  have hmul : v.val (algebraMap E F u * f c) ≤ WithZero.exp (pole v y : ℤ) := by
    rw [map_mul]
    exact (mul_le_of_le_one_left zero_le (v.property.2 _)).trans hv
  simpa [y] using v.val.map_sub_le hw hmul

end Slope

section GenericSlope

variable {L : Type*} [Field L]

private abbrev extendPoly (L : Type*) [Field L] :=
  MvPolynomial.map (σ := Fin 3) (algebraMap L (RatFunc L))

private lemma slope_contract (p : Ideal (MvPolynomial (Fin 3) L)) [p.IsPrime] :
    (ratFuncMapIdeal p).comap (extendPoly L) = p := by
  let K := Frac3 p
  let T := RatFunc K
  have : IsScalarTower L K T := by infer_instance
  let t : T := RatFunc.X
  have ht : Transcendental L t := RatFunc.transcendental_X.of_tower_top L
  let e := L⟮t⟯.val.comp (RatFunc.algEquivOfTranscendental t ht).toAlgHom
  let f := (Algebra.algHom L K T).comp (genericPoint p)
  let g := eval₂Hom e.toRingHom (fun i => f (X i))
  have he : g.comp (extendPoly L) = f.toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro a
      change g (MvPolynomial.map _ (C a)) = f (C a)
      rw [map_C, eval₂Hom_C, ← algebraMap_eq, f.commutes]
      exact e.commutes _
    · intro i
      change g (MvPolynomial.map _ (X i)) = f (X i)
      rw [map_X, eval₂Hom_X']
  have hf : RingHom.ker f.toRingHom = p := by
    refine Eq.trans ?_ (generic_ker p)
    ext r
    exact map_eq_zero_iff _ (Algebra.algHom L K T).injective
  have h : (RingHom.ker g).comap (extendPoly L) = p := by
    refine Eq.trans ?_ hf
    rw [← he]; rfl
  refine le_antisymm ?_ Ideal.le_comap_map
  have hl : ratFuncMapIdeal p ≤ RingHom.ker g := Ideal.map_le_iff_le_comap.mpr h.ge
  exact (Ideal.comap_mono hl).trans h.le

private def restrictPoly [Algebra L F] [Algebra (RatFunc L) F] [IsScalarTower L (RatFunc L) F]
    (g : MvPolynomial (Fin 3) (RatFunc L) →ₐ[RatFunc L] F) :
    MvPolynomial (Fin 3) L →ₐ[L] F where
  toRingHom := g.toRingHom.comp (extendPoly L)
  commutes' a := by
    change g (MvPolynomial.map _ (C a)) = _
    rw [map_C, ← algebraMap_eq, g.commutes, ← IsScalarTower.algebraMap_apply]

private lemma restrict_ker [Algebra L F] [Algebra (RatFunc L) F] [IsScalarTower L (RatFunc L) F]
    (p : Ideal (MvPolynomial (Fin 3) L)) [p.IsPrime]
    (g : MvPolynomial (Fin 3) (RatFunc L) →ₐ[RatFunc L] F)
    (hk : RingHom.ker g = ratFuncMapIdeal p) : RingHom.ker (restrictPoly g) = p := by
  change (RingHom.ker g).comap (extendPoly L) = _
  rw [hk, slope_contract]

private lemma slope_trdeg (p : Ideal (MvPolynomial (Fin 3) L)) [p.IsPrime]
    (hd : Algebra.trdeg L (Frac3 p) ≤ 1) :
    Algebra.trdeg (RatFunc L) (Frac3 (ratFuncMapIdeal p)) ≤ 1 := by
  let K := Frac3 (ratFuncMapIdeal p)
  have : IsScalarTower L (RatFunc L) K := by infer_instance
  let g := genericPoint (ratFuncMapIdeal p)
  refine model_trdeg p hd (restrictPoly g) (restrict_ker p g (generic_ker _)) ?_
  intro B hc hx
  apply generic_generates (ratFuncMapIdeal p) B hc
  intro i
  have h : g (MvPolynomial.map _ (X i : MvPolynomial (Fin 3) L)) ∈ B := hx i
  rwa [map_X] at h

private lemma zeros_extend (p : Ideal (MvPolynomial (Fin 3) L))
    (D : MvPolynomial (Fin 3) L)
    (hf : (ratZeros (ratFuncMapIdeal p) (extendPoly L D)).Finite) :
    (ratZeros p D).Finite ∧
    (ratZeros p D).ncard ≤ (ratZeros (ratFuncMapIdeal p) (extendPoly L D)).ncard := by
  let f := algebraMap L (RatFunc L)
  let i := fun x : Fin 3 → L => f ∘ x
  have hi : Function.Injective i := fun _ _ h => funext fun j => f.injective (congrFun h j)
  have hm : Set.MapsTo i (ratZeros p D) (ratZeros (ratFuncMapIdeal p) (extendPoly L D)) := by
    intro x hx
    have he (r) : eval (i x) (extendPoly L r) = f (eval x r) := (map_eval f x r).symm
    have hle : ratFuncMapIdeal p ≤ RingHom.ker (eval (i x)) := by
      apply Ideal.map_le_iff_le_comap.mpr
      intro r hr
      change eval (i x) (extendPoly L r) = 0
      rw [he, hx.1 r hr, map_zero]
    exact ⟨fun _ hr => hle hr, by rw [he, hx.2, map_zero]⟩
  exact ⟨.of_injOn hm hi.injOn hf, Set.ncard_le_ncard_of_injOn i hm hi.injOn hf⟩

end GenericSlope

/-- The two projection degrees bound the pole sums on a model over an algebraically
closed field containing the generic slope. -/
theorem projection_pole_bounds {L : Type*} [Field L]
    [Algebra (RatFunc L) E] [Algebra (RatFunc L) F] [IsScalarTower (RatFunc L) E F]
    [IsAlgClosed E] [Algebra.EssFiniteType E F]
    (p : Ideal (MvPolynomial (Fin 3) L)) [p.IsPrime] (hd : Algebra.trdeg L (Frac3 p) ≤ 1)
    (g : MvPolynomial (Fin 3) (RatFunc L) →ₐ[RatFunc L] F)
    (hk : RingHom.ker g = ratFuncMapIdeal p)
    (ht : ∀ B : Subfield F, (∀ c, algebraMap E F c ∈ B) →
      (∀ i : Fin 3, g (X i) ∈ B) → B = ⊤) :
    (∑ᶠ w : CurvePlace E F, pole w (g (X 0))) ≤ degA p ∧
    (∑ᶠ w : CurvePlace E F, max (pole w (g (X 1))) (pole w (g (X 2)))) ≤ degB p := by
  change Generates E (fun i => g (X i)) at ht
  let _ : Algebra L E :=
    ((algebraMap (RatFunc L) E).comp (algebraMap L (RatFunc L))).toAlgebra
  let _ : Algebra L F :=
    ((algebraMap (RatFunc L) F).comp (algebraMap L (RatFunc L))).toAlgebra
  have : IsScalarTower L (RatFunc L) E := .of_algebraMap_eq fun _ => rfl
  have : IsScalarTower L (RatFunc L) F := .of_algebraMap_eq fun _ => rfl
  have : IsScalarTower L E F := .of_algebraMap_eq fun a => by
    rw [IsScalarTower.algebraMap_apply L (RatFunc L) E, ← IsScalarTower.algebraMap_apply,
      ← IsScalarTower.algebraMap_apply]
  let f := restrictPoly g
  have hf := restrict_ker p g hk
  have he (i : Fin 3) : f (X i) = g (X i) := by
    change g (MvPolynomial.map (algebraMap L (RatFunc L)) (X i)) = _
    rw [map_X]
  have ht' : Generates E fun i => f (X i) := by simp_rw [he]; exact ht
  have hd' := slope_trdeg p hd
  have hdim := model_trdeg _ hd' g hk ht
  have ha := model_degree p hd f hf ht' (X 0)
  rw [he] at ha
  have hb := model_degree _ hd' g hk ht (X 1 + C RatFunc.X * X 2)
  refine ⟨ha, le_trans ?_ hb⟩
  apply finsum_le_finsum (finite_max (finite_pole hdim _) (finite_pole hdim _))
    (finite_pole hdim _)
  intro w
  let u := algebraMap (RatFunc L) E RatFunc.X
  have hu : Transcendental L u :=
    (transcendental_algebraMap_iff (algebraMap (RatFunc L) E).injective).mpr
      RatFunc.transcendental_X
  obtain ⟨j, hj⟩ := map_generic p f hf
  have hw := pole_linear_combination w hd j hu (genericPoint p (X 1)) (genericPoint p (X 2))
  rw [hj, hj, he, he] at hw
  rw [map_add, map_mul, ← algebraMap_eq, g.commutes,
    IsScalarTower.algebraMap_apply (RatFunc L) E F]
  exact hw

private lemma slope_model_bound {L : Type*} [Field L]
    [Algebra (RatFunc L) E] [Algebra (RatFunc L) F] [IsScalarTower (RatFunc L) E F]
    [IsAlgClosed E] [Algebra.IsAlgebraic (RatFunc L) E] [Algebra.EssFiniteType E F]
    (p : Ideal (MvPolynomial (Fin 3) L)) [p.IsPrime] (hd : Algebra.trdeg L (Frac3 p) ≤ 1)
    (g : MvPolynomial (Fin 3) (RatFunc L) →ₐ[RatFunc L] F)
    (hk : RingHom.ker g = ratFuncMapIdeal p) (ht : Generates E fun i => g (X i))
    (D : MvPolynomial (Fin 3) L) (hD : D ∉ p) :
    (ratZeros p D).Finite ∧
      (ratZeros p D).ncard ≤ degY3 D * degA p + degBC3 D * degB p := by
  have hdim := model_trdeg _ (slope_trdeg p hd) g hk ht
  have hne : g (extendPoly L D) ≠ 0 := by
    intro h
    have hm : extendPoly L D ∈ RingHom.ker g := h
    rw [hk] at hm
    exact hD ((slope_contract p).le hm)
  obtain ⟨hfin, hcard⟩ := card_zeros_le_bidegree_poles hdim g _ hne
  rw [hk] at hfin hcard
  obtain ⟨hfin', hle⟩ := zeros_extend p D hfin
  obtain ⟨ha, hb⟩ := projection_pole_bounds p hd g hk ht
  have hdD : degY3 (extendPoly L D) = degY3 D ∧ degBC3 (extendPoly L D) = degBC3 D := by
    simp only [degY3, degBC3, degreeOf_eq_sup, extendPoly,
      support_map_of_injective D (algebraMap L (RatFunc L)).injective, and_self]
  rw [hdD.1, hdD.2] at hcard
  exact ⟨hfin', (hle.trans hcard).trans (Nat.add_le_add (Nat.mul_le_mul_left _ ha)
    (Nat.mul_le_mul_left _ hb))⟩

/-- The rational zero bound over an arbitrary field, for a prime of dimension at most one. -/
theorem card_zeros_le_degA_degB {L : Type u} [Field L]
    (p : Ideal (MvPolynomial (Fin 3) L)) [p.IsPrime]
    (hd : Algebra.trdeg L (FractionRing (MvPolynomial (Fin 3) L ⧸ p)) ≤ 1)
    (D : MvPolynomial (Fin 3) L) (hD : D ∉ p) :
    (ratZeros p D).Finite ∧
      (ratZeros p D).ncard ≤ degY3 D * degA p + degBC3 D * degB p := by
  apply with_model (ratFuncMapIdeal p)
  intro E F _ _ _ _ _ _ _ _ _ g hk ht
  exact slope_model_bound p hd g hk ht D hD

section MatrixCurve

variable {K : Type*} [Field K]

/-- Multiplicity of the pole divisor of the homogeneous tuple (a,w,c,1). -/
@[expose] def matrixPole (v : CurvePlace E F) (a w c : F) : ℕ :=
  max (pole v a) (max (pole v w) (pole v c))

variable (q : Ideal (MvPolynomial (Fin 3) K)) [q.IsPrime]

/-- Degree of the complete matrix curve in the affine chart (a,w,c). -/
@[expose] def constCurveDegree : ℕ :=
  ∑ᶠ v : CurvePlace K (Frac3 q), matrixPole v
    (genericPoint q (X 0)) (genericPoint q (X 1)) (genericPoint q (X 2))

private def matchPlane (r : K × K) : MvPolynomial (Fin 3) K :=
  X 0 * C r.1 + X 1 - C r.2 * (C r.1 - X 2)

private lemma pole_add (x y : F) : pole v (x + y) ≤ max (pole v x) (pole v y) := by
  apply (pole_le_iff v _ _).mpr
  exact (v.val.map_add _ _).trans (max_le ((pole_le_iff v _ _).mp (le_max_left _ _))
    ((pole_le_iff v _ _).mp (le_max_right _ _)))

private lemma pole_sub (x y : F) : pole v (x - y) ≤ max (pole v x) (pole v y) := by
  apply (pole_le_iff v _ _).mpr
  exact v.val.map_sub_le ((pole_le_iff v _ _).mp (le_max_left _ _))
    ((pole_le_iff v _ _).mp (le_max_right _ _))

private lemma matrix_finite [IsAlgClosed E] [Algebra.EssFiniteType E F]
    (hd : Algebra.trdeg E F ≤ 1) (a b c : F) :
    (Function.support fun w : CurvePlace E F => matrixPole w a b c).Finite :=
  finite_max (finite_pole hd a) (finite_max (finite_pole hd b) (finite_pole hd c))

private lemma pole_match (a b c : F) (r : E × E) :
    pole v (a * algebraMap E F r.1 + b - algebraMap E F r.2 * (algebraMap E F r.1 - c)) ≤
      matrixPole v a b c := by
  refine (pole_sub v _ _).trans (max_le ((pole_add v _ _).trans (max_le
    ((pole_mul v _ _).trans ?_) ?_)) ((pole_mul v _ _).trans ?_))
  · rw [show pole v (algebraMap E F r.1) = 0 by simp [pole, ord_algebraMap_eq_zero], add_zero]
    exact le_max_left _ _
  · exact le_max_of_le_right (le_max_left _ _)
  · have h := pole_sub v (algebraMap E F r.1) c
    simp only [pole, ord_algebraMap_eq_zero, neg_zero, Int.toNat_zero, zero_add,
      zero_le, max_eq_right] at h ⊢
    exact h.trans (le_max_of_le_right (le_max_right _ _))

variable [IsAlgClosed K]

private lemma plane_count (hd : Algebra.trdeg K (Frac3 q) ≤ 1) {r : K × K}
    (hr : matchPlane r ∉ q) :
    (ratZeros q (matchPlane r)).Finite ∧
      (ratZeros q (matchPlane r)).ncard ≤ constCurveDegree q := by
  have hn : genericPoint q (matchPlane r) ≠ 0 := fun h =>
    hr (generic_ker q ▸ (show matchPlane r ∈ RingHom.ker (genericPoint q) from h))
  have h := card_zeros_le_poles hd (genericPoint q) _ hn
  rw [generic_ker] at h
  refine ⟨h.1, h.2.trans (finsum_le_finsum (finite_pole hd _)
    (matrix_finite hd _ _ _) fun w => ?_)⟩
  simp only [matchPlane, map_sub, map_mul, map_add, ← algebraMap_eq, AlgHom.commutes]
  exact pole_match w _ _ _ r

private lemma nonconstant (hd : Algebra.trdeg K (Frac3 q) = 1) :
    ∃ i, Transcendental K (genericPoint q (X i)) := by
  by_contra h
  have ht : (algebraMap K (Frac3 q)).fieldRange = ⊤ :=
    generic_generates q _ (fun c => ⟨c, rfl⟩) fun i =>
      constant_of_algebraic (by_contra fun hi => h ⟨i, hi⟩)
  have : Algebra.IsAlgebraic K (Frac3 q) := by
    constructor
    intro x
    obtain ⟨c, rfl⟩ := show x ∈ (algebraMap K (Frac3 q)).fieldRange from by rw [ht]; trivial
    exact isAlgebraic_algebraMap _
  exact zero_ne_one ((trdeg_eq_zero_iff.mpr this).symm.trans hd)

private lemma exception_count (hd : Algebra.trdeg K (Frac3 q) = 1)
    (hb : X 1 + X 0 * X 2 ∉ q) (P : Finset (K × K))
    (a b c : K) (hb' : b ≠ 0)
    (h : ∀ r ∈ P, matchPlane r ∈ q ∧ (r.2 - a) * (r.1 - c) = b) :
    P.card ≤ 2 := by
  let A := genericPoint q (X 0)
  let W := genericPoint q (X 1)
  let T := genericPoint q (X 2)
  let B := W + A * T
  let j := algebraMap K (Frac3 q)
  have hn : B ≠ 0 := by
    intro hz
    apply hb
    have hm : X 1 + X 0 * X 2 ∈ RingHom.ker (genericPoint q) := by
      rw [RingHom.mem_ker, map_add, map_mul]
      exact hz
    rwa [generic_ker] at hm
  have hn' := (map_ne_zero_iff j j.injective).mpr hb'
  have he (r : K × K) (hr : r ∈ P) :
      affineMobius A B T hn • affinePt (j r.1) =
        affineMobius (j a) (j b) (j c) hn' • affinePt (j r.1) := by
    have hm := (h r hr).1
    rw [← generic_ker q, RingHom.mem_ker] at hm
    simp only [matchPlane, map_sub, map_add, map_mul, ← algebraMap_eq, AlgHom.commutes] at hm
    have h1 : (j r.2 - A) * (j r.1 - T) = B := by
      unfold B A T W j
      linear_combination -hm
    have h2 : (j r.2 - j a) * (j r.1 - j c) = j b := by
      rw [← map_sub, ← map_sub, ← map_mul, (h r hr).2]
    exact ((affineMobius_smul_affinePt_iff _ _ _ _ _ _).mpr
      ⟨fun e => hn (by rw [← h1, e, sub_self, mul_zero]), h1⟩).trans
        ((affineMobius_smul_affinePt_iff _ _ _ _ _ _).mpr
          ⟨fun e => hn' (by rw [← h2, e, sub_self, mul_zero]), h2⟩).symm
  have hi (r s : K × K) (hr : r ∈ P) (hs : s ∈ P) (hne : r ≠ s) :
      affinePt (j r.1) ≠ affinePt (j s.1) := by
    intro e
    have heq := j.injective (affinePt_injective e)
    have hr' := (h r hr).2
    have hnz : r.1 - c ≠ 0 := right_ne_zero_of_mul (hr'.trans_ne hb')
    apply hne
    refine Prod.ext heq (sub_left_injective (b := a) ?_)
    exact mul_right_cancel₀ hnz (hr'.trans (by rw [heq]; exact (h s hs).2.symm))
  by_contra! hcard
  obtain ⟨r, s, t, hr, hs, ht, hrs, hrt, hst⟩ := Finset.two_lt_card_iff.mp hcard
  obtain ⟨ha, hB, hc⟩ := affineMobius_injective (pgl2_eq_of_smul_eq_three
    (hi _ _ hr hs hrs) (hi _ _ hr ht hrt) (hi _ _ hs ht hst) (he r hr) (he s hs) (he t ht))
  have hw : W = j (b - a * c) := by rw [map_sub, map_mul, ← ha, ← hc, ← hB]; unfold B; ring
  obtain ⟨i, hi'⟩ := nonconstant q hd
  apply hi'
  fin_cases i
  · change IsAlgebraic K A
    rw [ha]; exact isAlgebraic_algebraMap _
  · change IsAlgebraic K W
    rw [hw]; exact isAlgebraic_algebraMap _
  · change IsAlgebraic K T
    rw [hc]; exact isAlgebraic_algebraMap _

end MatrixCurve

section Rich

variable {K : Type*} [Field K] [IsAlgClosed K]

private def matrixCoords (t : K × K × K) : Fin 3 → K :=
  ![t.1, t.2.1 - t.1 * t.2.2, t.2.2]

omit [IsAlgClosed K] in
private lemma coords_injective : Function.Injective (matrixCoords (K := K)) := by
  rintro ⟨a, b, c⟩ ⟨a', b', c'⟩ h
  have ha : a = a' := congrFun h 0
  have hc : c = c' := congrFun h 2
  have hb : b - a * c = b' - a' * c' := congrFun h 1
  simp_all

private lemma rich_degree [DecidableEq K] (q : Ideal (MvPolynomial (Fin 3) K))
    [q.IsPrime] (hd : Algebra.trdeg K (Frac3 q) = 1) (hb : X 1 + X 0 * X 2 ∉ q)
    (P : Finset (K × K)) (G : Finset (K × K × K)) (k : ℕ)
    (h : ∀ t ∈ G, t.2.1 ≠ 0 ∧ (∀ f ∈ q, eval (matrixCoords t) f = 0) ∧
      k ≤ (P.filter fun r => r.1 ≠ t.2.2 ∧ (r.2 - t.1) * (r.1 - t.2.2) = t.2.1).card) :
    (k - 2) * G.card ≤ P.card * constCurveDegree q := by
  classical
  let R := fun (t : K × K × K) (r : K × K) =>
    r.1 ≠ t.2.2 ∧ (r.2 - t.1) * (r.1 - t.2.2) = t.2.1
  let S := fun t r => R t r ∧ matchPlane r ∉ q
  rw [mul_comm]
  refine Finset.card_nsmul_le_card_nsmul S (s := G) (t := P) (R := ℕ) ?_ ?_
  · intro t ht
    let M := P.filter (R t)
    have hm : k ≤ M.card := (h t ht).2.2
    have hn : (M.filter fun r => matchPlane r ∈ q).card ≤ 2 := by
      apply exception_count q hd hb _ t.1 t.2.1 t.2.2 (h t ht).1
      intro r hr
      obtain ⟨hr, hq⟩ := Finset.mem_filter.mp hr
      exact ⟨hq, (Finset.mem_filter.mp hr).2.2⟩
    have he : P.bipartiteAbove S t = M.filter fun r => matchPlane r ∉ q := by
      ext
      simp [Finset.bipartiteAbove, S, M, and_assoc]
    rw [he, Nat.cast_id]
    have := Finset.card_filter_add_card_filter_not (s := M) fun r => matchPlane r ∈ q
    omega
  · intro r _
    rw [Nat.cast_id]
    by_cases hr : matchPlane r ∈ q
    · simp [Finset.bipartiteBelow, S, hr]
    obtain ⟨hf, hc⟩ := plane_count q hd.le hr
    refine le_trans ?_ hc
    rw [← Set.ncard_coe_finset]
    apply Set.ncard_le_ncard_of_injOn matrixCoords _ coords_injective.injOn hf
    intro t ht
    obtain ⟨ht, htr, _⟩ := Finset.mem_filter.mp ht
    refine ⟨(h t ht).2.1, ?_⟩
    simp [matchPlane, matrixCoords]
    linear_combination -htr.2

end Rich

section PoleSpaces

variable [IsAlgClosed E] [Algebra.EssFiniteType E F] (hd : Algebra.trdeg E F ≤ 1)

include hd in
private lemma leading_term {x : F} (hx : v.val x ≤ 1) :
    ∃ c : E, v.val (x - algebraMap E F c) < 1 := by
  by_contra! h
  have hu (c : E) : v.val (x - algebraMap E F c) = 1 :=
    le_antisymm (v.val.map_sub_le hx (v.property.2 _)) (h c)
  have hr (r : Polynomial E) (hn : r ≠ 0) : v.val (Polynomial.aeval x r) = 1 := by
    rw [(IsAlgClosed.splits r).eq_prod_roots, map_mul, Polynomial.aeval_C, map_mul,
      val_const _ (Polynomial.leadingCoeff_ne_zero.mpr hn), one_mul,
      map_multiset_prod, map_multiset_prod]
    apply Multiset.prod_eq_one
    simp [hu, Multiset.mem_replicate]
  have ht : Transcendental E x := by
    rintro ⟨r, hn, he⟩
    simpa [he] using hr r hn
  have := finite_adjoin hd ht
  have hb (a : E⟮x⟯) : v.val (algebraMap E⟮x⟯ F a) ≤ 1 := by
    obtain ⟨r, s, he⟩ := (IntermediateField.mem_adjoin_simple_iff E _).mp a.property
    change v.val a.val ≤ 1
    rw [he, map_div₀]
    by_cases hs : s = 0
    · simp [hs]
    rw [hr s hs, div_one]
    by_cases hr' : r = 0
    · simp [hr']
    exact (hr r hr').le
  obtain ⟨y, hy⟩ := v.property.1 (WithZero.exp (1 : ℤ))
  have hle := val_integral v.val hb (IsIntegral.of_finite E⟮x⟯ y)
  simp [hy] at hle

include hd in
private lemma order_budget {d : CurvePlace E F → ℕ} (hf : (Function.support d).Finite)
    {x : F} (hx : ∀ w, pole w x ≤ d w) :
    d v + ord_v v x ≤ ((∑ᶠ w, d w : ℕ) : ℤ) := by
  classical
  let s := insert v (hf.toFinset ∪ (ord_finite_support hd x).toFinset)
  have h1 : Function.support d ⊆ (s : Set _) := fun _ h =>
    Finset.mem_insert_of_mem (Finset.mem_union_left _ (hf.mem_toFinset.mpr h))
  have h2 : Function.support (fun w : CurvePlace E F => ord_v w x) ⊆ (s : Set _) :=
    fun _ h => Finset.mem_insert_of_mem (Finset.mem_union_right _
      ((ord_finite_support hd x).mem_toFinset.mpr h))
  have he := product_formula hd x
  rw [finsum_eq_sum_of_support_subset _ h2] at he
  rw [finsum_eq_sum_of_support_subset _ h1, Nat.cast_sum]
  calc
    _ ≤ ∑ w ∈ s, ((d w : ℤ) + ord_v w x) := by
      refine Finset.single_le_sum (f := fun w => (d w : ℤ) + ord_v w x)
        (fun w _ => ?_) (show v ∈ s by simp [s])
      have h := hx w
      unfold pole at h
      omega
    _ = _ := by rw [Finset.sum_add_distrib, he, add_zero]

omit [IsAlgClosed E] [Algebra.EssFiniteType E F] in
private lemma cancel_lead {x y : F} {c : E} (w : CurvePlace E F) :
    pole w (x + c • y) ≤ max (pole w x) (pole w y) := by
  rw [Algebra.smul_def]
  refine (pole_add w _ _).trans (max_le_max le_rfl ((pole_mul w _ _).trans ?_))
  simp [pole, ord_algebraMap_eq_zero]

include hd in
private lemma pole_space_aux {d : CurvePlace E F → ℕ} (hf : (Function.support d).Finite)
    {ι : Type*} [Fintype ι] (b : ι → F) (hb : LinearIndependent E b)
    (hp : ∀ i w, pole w (b i) ≤ d w) (n : ℕ)
    (hn : ∀ i, (n : ℤ) ≤ d v + ord_v v (b i)) :
    Fintype.card ι ≤ (∑ᶠ w, d w) + 1 - n := by
  classical
  cases isEmpty_or_nonempty ι with
  | inl h => simp
  | inr h =>
    obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ (fun j => v.val (b j))
      Finset.univ_nonempty
    have hvi : 0 < v.val (b i) := pos_of_ne_zero (by simpa using hb.ne_zero i)
    have h (j : ι) : ∃ c : E, v.val (b j + c • b i) < v.val (b i) := by
      obtain ⟨a, ha⟩ := leading_term v hd (x := b j / b i) (by
        rw [map_div₀, div_le_one₀ hvi]; exact hi j (Finset.mem_univ _))
      refine ⟨-a, ?_⟩
      rw [Algebra.smul_def, map_neg, neg_mul, ← sub_eq_add_neg,
        show b j - algebraMap E F a * b i = (b j / b i - algebraMap E F a) * b i by
          rw [sub_mul, div_mul_cancel₀ _ (hb.ne_zero i)], map_mul]
      simpa using mul_lt_mul_of_pos_right ha hvi
    choose c hc using h
    let t := fun j => if j = i then 0 else c j
    let f := b + fun j => t j • b i
    have hl : LinearIndependent E f := (linearIndependent_add_smul_iff (i := i)
      (c := t) (by simp [t])).mpr hb
    let J := {j : ι // j ≠ i}
    have hJ : Fintype.card J = Fintype.card ι - 1 := by
      change Fintype.card {j : ι // ¬j = i} = _
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
    have hlt : Fintype.card J < Fintype.card ι := by
      rw [hJ]; have := Fintype.card_pos (α := ι); omega
    have hstep (j : J) : ((n + 1 : ℕ) : ℤ) ≤ d v + ord_v v (f j.val) := by
      have h' : v.val (f j.val) < v.val (b i) := by simpa [f, t, j.property] using hc j.val
      have hu := (WithZero.log_lt_log (by simpa using hl.ne_zero j.val) hvi.ne').mpr h'
      have := hn i
      unfold ord_v at *
      omega
    have hrec := pole_space_aux hf (fun j : J => f j.val)
      (hl.comp _ Subtype.val_injective)
      (fun j w => (cancel_lead (x := b j.val) (y := b i) (c := t j.val) w).trans
        (max_le (hp _ _) (hp _ _))) (n + 1) hstep
    have hbound := (hn i).trans (order_budget v hd hf (hp i))
    omega
termination_by Fintype.card ι

end PoleSpaces


section Pencil

private def heightVal (a b c : F) : ℤᵐ⁰ :=
  max 1 (max (v.val a) (max (v.val b) (v.val c)))

private lemma height_exp (a b c : F) :
    WithZero.exp (matrixPole v a b c : ℤ) = heightVal v a b c := by
  have hm : Monotone (WithZero.exp (M := ℤ)) := fun _ _ h => WithZero.exp_le_exp.mpr h
  have h (x : F) : WithZero.exp (pole v x : ℤ) = max 1 (v.val x) := by
    by_cases hx : x = 0
    · simp [hx, pole, ord_v]
    have hn : v.val x ≠ 0 := by simpa using hx
    rw [pole, ord_v, neg_neg, Int.toNat_eq_max, hm.map_max, WithZero.exp_log hn,
      WithZero.exp_zero, max_comm]
  unfold matrixPole heightVal
  simp only [Nat.cast_max, hm.map_max, h]
  simp only [max_left_comm, max_comm]
  rw [← max_assoc, max_self, ← max_assoc, max_self]

private lemma two_small {s t : E} (hne : s ≠ t) {a b : F} {M : ℤᵐ⁰}
    (hs : v.val (a * algebraMap E F s + b) < M)
    (ht : v.val (a * algebraMap E F t + b) < M) :
    v.val a < M ∧ v.val b < M := by
  have ha := v.val.map_sub_lt hs ht
  rw [add_sub_add_right_eq_sub, ← mul_sub, ← map_sub, map_mul,
    val_const v (sub_ne_zero.mpr hne), mul_one] at ha
  have has : v.val (a * algebraMap E F s) < M := by
    rw [map_mul]
    exact (mul_le_of_le_one_right zero_le (v.property.2 _)).trans_lt ha
  exact ⟨ha, by simpa using v.val.map_sub_lt hs has⟩

private def badSlope (a b c : F) : Set E :=
  {s | v.val (a * algebraMap E F s + b) < heightVal v a b c ∧
    v.val (algebraMap E F s - c) < heightVal v a b c}

private lemma bad_unique (a b c : F) : (badSlope v a b c).Subsingleton := by
  intro s hs t ht
  by_contra h
  obtain ⟨ha, hb⟩ := two_small v h hs.1 ht.1
  have h' (u) (hu : u ∈ badSlope v a b c) :
      v.val (1 * algebraMap E F u + -c) < heightVal v a b c := by
    rw [one_mul, ← sub_eq_add_neg]; exact hu.2
  obtain ⟨h1, hc⟩ := two_small v h (h' s hs) (h' t ht)
  rw [map_one] at h1
  rw [v.val.map_neg] at hc
  exact (lt_irrefl (heightVal v a b c)) (max_lt h1 (max_lt ha (max_lt hb hc)))

private lemma pencil_val (a b c : F) (s : E) (hs : s ∉ badSlope v a b c) :
    max (v.val (a * algebraMap E F s + b)) (v.val (algebraMap E F s - c)) =
      heightVal v a b c := by
  refine le_antisymm (max_le ?_ ?_) (le_of_not_gt (fun h => hs (max_lt_iff.mp h)))
  · refine (v.val.map_add _ _).trans (max_le ?_ ?_)
    · rw [map_mul]
      exact (mul_le_of_le_one_right zero_le (v.property.2 _)).trans
        (le_max_of_le_right (le_max_left _ _))
    · exact le_max_of_le_right (le_max_of_le_right (le_max_left _ _))
  · exact v.val.map_sub_le ((v.property.2 _).trans (le_max_left _ _))
      (le_max_of_le_right (le_max_of_le_right (le_max_right _ _)))

private lemma quotient_height {x y : F} (hy : y ≠ 0) (n : ℕ)
    (h : max (v.val x) (v.val y) = WithZero.exp (n : ℤ)) :
    (pole v (x / y) : ℤ) = n + ord_v v y := by
  have hn : v.val y ≠ 0 := by simpa using hy
  by_cases hxy : v.val x ≤ v.val y
  · rw [max_eq_right hxy] at h
    have he : pole v (x / y) ≤ 0 := by
      rw [pole_le_iff, map_div₀, Nat.cast_zero, WithZero.exp_zero]
      exact (div_le_one₀ (pos_of_ne_zero hn)).mpr hxy
    rw [Nat.eq_zero_of_le_zero he, ord_v, h, WithZero.log_exp]
    simp
  · rw [max_eq_left (le_of_not_ge hxy)] at h
    have hx : v.val x ≠ 0 := (lt_of_le_of_lt zero_le (lt_of_not_ge hxy)).ne'
    have hh := (WithZero.log_le_log hn hx).mpr (le_of_not_ge hxy)
    rw [pole, ord_v, neg_neg, map_div₀, WithZero.log_div hx hn,
      Int.toNat_of_nonneg (sub_nonneg.mpr hh), h, WithZero.log_exp, ord_v, sub_eq_add_neg]

variable [IsAlgClosed E] [Algebra.EssFiniteType E F] (hd : Algebra.trdeg E F ≤ 1)

include hd in
private lemma sum_eq_of_balance (x y : F) (d : CurvePlace E F → ℕ)
    (hf : (Function.support d).Finite) (h : ∀ w, (pole w x : ℤ) = d w + ord_v w y) :
    (∑ᶠ w : CurvePlace E F, pole w x) = ∑ᶠ w, d w := by
  classical
  let s := hf.toFinset ∪ (ord_finite_support hd y).toFinset ∪ (finite_pole hd x).toFinset
  have h1 : Function.support d ⊆ (s : Set _) := fun _ h =>
    Finset.mem_union_left _ (Finset.mem_union_left _ (hf.mem_toFinset.mpr h))
  have h2 : Function.support (fun w : CurvePlace E F => ord_v w y) ⊆ (s : Set _) :=
    fun _ h => Finset.mem_union_left _ (Finset.mem_union_right _
      ((ord_finite_support hd y).mem_toFinset.mpr h))
  have h3 : Function.support (fun w : CurvePlace E F => pole w x) ⊆ (s : Set _) :=
    fun _ h => Finset.mem_union_right _ ((finite_pole hd x).mem_toFinset.mpr h)
  have he := product_formula hd y
  rw [finsum_eq_sum_of_support_subset _ h2] at he
  rw [finsum_eq_sum_of_support_subset _ h3, finsum_eq_sum_of_support_subset _ h1]
  apply Int.ofNat_inj.mp
  simp only [Nat.cast_sum, h, Finset.sum_add_distrib, he, add_zero]

include hd in
private lemma pencil_specialization (a b c : F) (hb : b + a * c ≠ 0) :
    ∃ t : E, algebraMap E F t - c ≠ 0 ∧
      (∑ᶠ w : CurvePlace E F, pole w ((a * algebraMap E F t + b) / (algebraMap E F t - c))) =
        ∑ᶠ w : CurvePlace E F, matrixPole w a b c := by
  classical
  let S := Function.support (fun w : CurvePlace E F => matrixPole w a b c) ∪
    Function.support (fun w : CurvePlace E F => ord_v w (b + a * c))
  have hs : S.Finite := (matrix_finite hd a b c).union (ord_finite_support hd _)
  have he : {t : E | algebraMap E F t = c}.Subsingleton :=
    fun _ hx _ hy => (algebraMap E F).injective (Eq.trans hx (Eq.symm hy))
  obtain ⟨t, ht⟩ := ((hs.biUnion (fun w _ => (bad_unique w a b c).finite)).union
    he.finite).exists_notMem
  have hy : algebraMap E F t - c ≠ 0 := sub_ne_zero.mpr fun h => ht (.inr h)
  let y := algebraMap E F t - c
  let x := a * algebraMap E F t + b
  have hg (w : CurvePlace E F) : t ∉ badSlope w a b c := by
    intro h
    by_cases hw : w ∈ S
    · exact ht (.inl (Set.mem_biUnion hw h))
    have hd0 : matrixPole w a b c = 0 := by_contra fun h => hw (.inl h)
    have ho : ord_v w (b + a * c) = 0 := by_contra fun h => hw (.inr h)
    have hm : heightVal w a b c = 1 := by rw [← height_exp, hd0]; simp
    have ha : w.val a ≤ 1 := (le_max_of_le_right (le_max_left _ _)).trans hm.le
    have hx : w.val x < 1 := h.1.trans_eq hm
    have hyy : w.val (a * y) < 1 := by
      rw [map_mul]
      exact (mul_le_of_le_one_left zero_le ha).trans_lt (h.2.trans_eq hm)
    have hl := w.val.map_sub_lt hx hyy
    rw [show x - a * y = b + a * c by unfold x y; ring] at hl
    have := (WithZero.log_lt_log (by simpa using hb) one_ne_zero).mpr hl
    rw [WithZero.log_one] at this
    unfold ord_v at ho
    omega
  have hl (w : CurvePlace E F) : (pole w (x / y) : ℤ) =
      matrixPole w a b c + ord_v w y :=
    quotient_height w hy _ ((pencil_val w a b c t (hg w)).trans (height_exp w a b c).symm)
  refine ⟨t, hy, ?_⟩
  exact sum_eq_of_balance hd (x / y) y _ (matrix_finite hd a b c) hl

end Pencil

section Independent

variable {ι : Type*}

private lemma mul_independent {b : ι → F} (h : LinearIndependent E b)
    {x : F} (hx : x ≠ 0) : LinearIndependent E (fun i => b i * x) := by
  rw [linearIndependent_iff']
  intro s g hg i hi
  simp only [← smul_mul_assoc, ← Finset.sum_mul] at hg
  exact linearIndependent_iff'.mp h s g ((mul_eq_zero.mp hg).resolve_right hx) i hi

private lemma independent_powers {z : F} (hz : Transcendental E z) {b : ι → F}
    (hb : LinearIndependent E⟮z⟯ b) (n : ℕ) :
    LinearIndependent E (fun i : Fin n × ι => z ^ i.1.val * b i.2) := by
  let y : E⟮z⟯ := ⟨z, IntermediateField.mem_adjoin_simple_self E z⟩
  have hy : Transcendental E y := fun h => hz (IntermediateField.isAlgebraic_iff.mp h)
  have h := (Polynomial.basisMonomials E).linearIndependent.map'
    (Polynomial.aeval y).toLinearMap (LinearMap.ker_eq_bot.mpr
      (transcendental_iff_injective.mp hy))
  have he : LinearIndependent E (fun i : Fin n => y ^ i.val) := by
    simpa [Function.comp_def, Polynomial.coe_basisMonomials,
      Polynomial.monomial_one_right_eq_X_pow] using h.comp Fin.val Fin.val_injective
  simpa only [Algebra.smul_def, map_pow, show algebraMap E⟮z⟯ F y = z from rfl] using
    linearIndependent_smul he hb

private lemma of_independent_powers [Finite ι] [Nonempty ι] (z : F) (b : ι → F)
    (h : ∀ n : ℕ, LinearIndependent E (fun i : Fin n × ι => z ^ i.1.val * b i.2)) :
    Transcendental E z ∧ LinearIndependent E⟮z⟯ b := by
  classical
  let _ := Fintype.ofFinite ι
  have aux (r : ι → Polynomial E) (hr : ∑ i, Polynomial.aeval z (r i) * b i = 0) :
      ∀ i, r i = 0 := by
    let n := Finset.univ.sup fun i => (r i).natDegree + 1
    have hn (i) : (r i).natDegree + 1 ≤ n :=
      Finset.le_sup (f := fun j => (r j).natDegree + 1) (Finset.mem_univ i)
    let c := fun i : Fin n × ι => (r i.2).coeff i.1.val
    have hc : ∑ i : Fin n × ι, c i • (z ^ i.1.val * b i.2) = 0 := by
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) hr
      rw [Polynomial.aeval_eq_sum_range, Finset.sum_mul]
      simp only [c, smul_mul_assoc]
      rw [Fin.sum_univ_eq_sum_range (fun j => (r i).coeff j • (z ^ j * b i))]
      symm
      apply Finset.sum_subset (Finset.range_mono (hn i))
      intro j _ hj
      simp only [Finset.mem_range] at hj
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), zero_smul]
    intro i
    ext j
    rw [Polynomial.coeff_zero]
    by_cases hj : j < n
    · exact Fintype.linearIndependent_iff.mp (h n) c hc (⟨j, hj⟩, i)
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (by have := hn i; omega)
  have hz : Transcendental E z := by
    rintro ⟨r, hr, he⟩
    exact hr (aux (fun _ => r) (by simp [he]) (Classical.arbitrary ι))
  refine ⟨hz, ?_⟩
  let _ := (Polynomial.aeval (R := E) z).toRingHom.toAlgebra
  obtain ⟨alg, ht, hq⟩ := at_coordinate hz
  rw [← LinearIndependent.iff_fractionRing (Polynomial E) E⟮z⟯, Fintype.linearIndependent_iff]
  intro r hr
  simp only [Algebra.smul_def] at hr
  exact aux r hr

-- Divide a putative relation by the largest common power of X - t.
private lemma specialize_independent [Fintype ι] (p : ι → Polynomial F) (t : E)
    (h : LinearIndependent E fun i => (p i).eval (algebraMap E F t))
    (c : ι → Polynomial E)
    (hc : ∑ i, (c i).map (algebraMap E F) * p i = 0)
    (j : ι) : c j = 0 := by
  by_contra hj
  have he (i) : (c i).eval t = 0 := by
    apply Fintype.linearIndependent_iff.mp h (fun k => (c k).eval t) _ i
    have := congrArg (Polynomial.eval (algebraMap E F t)) hc
    simpa only [Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_zero,
      Polynomial.eval_map, Polynomial.eval₂_at_apply, Algebra.smul_def] using this
  choose d hd using fun i => Polynomial.dvd_iff_isRoot.mpr
    (show (c i).IsRoot t from he i)
  have hdj : d j ≠ 0 := fun e => hj (by rw [hd, e, mul_zero])
  have hlt : (d j).natDegree < (c j).natDegree := by
    rw [hd, Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero t) hdj,
      Polynomial.natDegree_X_sub_C]
    omega
  have hs : ∑ i, (d i).map (algebraMap E F) * p i = 0 := by
    simp only [hd, Polynomial.map_mul, mul_assoc, ← Finset.mul_sum] at hc
    exact (mul_eq_zero.mp hc).resolve_left
      (by rw [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
          exact Polynomial.X_sub_C_ne_zero _)
  exact hdj (specialize_independent p t h d hs j)
termination_by (c j).natDegree

end Independent

section Parameter

variable {ι : Type*}

/-- The canonical inclusion of rational function fields under extension of scalars. -/
@[expose] def extendConstants (E F : Type*) [Field E] [Field F] [Algebra E F] :
    RatFunc E →ₐ[E] RatFunc F :=
  E⟮(RatFunc.X : RatFunc F)⟯.val.comp
    (RatFunc.algEquivOfTranscendental _ (RatFunc.transcendental_X.of_tower_top E)).toAlgHom

private lemma extendConstants_X :
    extendConstants E F RatFunc.X = RatFunc.X :=
  RatFunc.algEquivOfTranscendental_X _ _

private lemma extendConstants_poly (r : Polynomial E) :
    extendConstants E F (algebraMap (Polynomial E) (RatFunc E) r) =
      algebraMap (Polynomial F) (RatFunc F) (r.map (algebraMap E F)) := by
  rw [← RatFunc.aeval_X_left_eq_algebraMap, ← RatFunc.aeval_X_left_eq_algebraMap,
    Polynomial.aeval_map_algebraMap, ← Polynomial.aeval_algHom_apply, extendConstants_X]

private abbrev paramAlgebra : Algebra (RatFunc E) (RatFunc F) :=
  (extendConstants E F).toRingHom.toAlgebra

attribute [local instance] paramAlgebra

private theorem paramTower : IsScalarTower E (RatFunc E) (RatFunc F) :=
  .of_algebraMap_eq fun c => ((extendConstants E F).commutes c).symm

attribute [local instance] paramTower

private lemma generic_independent [Finite ι] (p : ι → Polynomial F) (t : E)
    (h : LinearIndependent E fun i => (p i).eval (algebraMap E F t)) :
    LinearIndependent (RatFunc E) fun i => algebraMap (Polynomial F) (RatFunc F) (p i) := by
  let _ := Fintype.ofFinite ι
  let _ : Algebra (Polynomial E) (RatFunc F) :=
    ((algebraMap (RatFunc E) (RatFunc F)).comp
      (algebraMap (Polynomial E) (RatFunc E))).toAlgebra
  have : IsScalarTower (Polynomial E) (RatFunc E) (RatFunc F) :=
    .of_algebraMap_eq fun _ => rfl
  rw [← LinearIndependent.iff_fractionRing (Polynomial E) (RatFunc E),
    Fintype.linearIndependent_iff]
  intro c hc
  apply specialize_independent p t h c
  apply IsFractionRing.injective (Polynomial F) (RatFunc F)
  have he (r : Polynomial E) : algebraMap (Polynomial E) (RatFunc F) r =
      algebraMap (Polynomial F) (RatFunc F) (r.map (algebraMap E F)) :=
    extendConstants_poly (F := F) r
  simp only [map_sum, map_mul, map_zero, ← he, ← Algebra.smul_def]
  exact hc

private lemma homogenize (x y : F) (hy : y ≠ 0) (n j : ℕ) (hj : j ≤ n) :
    (x / y) ^ j * y ^ n = x ^ j * y ^ (n - j) := by
  rw [div_pow, div_mul_eq_mul_div, div_eq_iff (pow_ne_zero _ hy), mul_assoc,
    ← pow_add, Nat.sub_add_cancel hj]

private lemma hom_indep {x y : F} (hy : y ≠ 0) (b : ι → F) (n : ℕ) :
    (LinearIndependent E fun i : Fin n × ι => (x / y) ^ i.1.val * b i.2) ↔
    LinearIndependent E fun i : Fin n × ι => x ^ i.1.val * y ^ (n - i.1.val) * b i.2 := by
  have he (j : Fin n) (r : F) :
      (x / y) ^ j.val * r * y ^ n = x ^ j.val * y ^ (n - j.val) * r := by
    rw [mul_right_comm, homogenize _ _ hy _ _ j.isLt.le]
  constructor
  · intro h
    simpa only [he] using mul_independent h (pow_ne_zero n hy)
  · intro h
    simp_rw [← he] at h
    have h' := mul_independent h (inv_ne_zero (pow_ne_zero n hy))
    simpa only [mul_inv_cancel_right₀ (pow_ne_zero n hy)] using h'

private lemma lift_powers [Finite ι] [Nonempty ι] (P Q : Polynomial F) (t : E)
    (hQ : Q.eval (algebraMap E F t) ≠ 0) (b : ι → F)
    (ht : Transcendental E (P.eval (algebraMap E F t) / Q.eval (algebraMap E F t)))
    (hb : LinearIndependent E⟮P.eval (algebraMap E F t) / Q.eval (algebraMap E F t)⟯ b) :
    let g := algebraMap (Polynomial F) (RatFunc F)
    Transcendental (RatFunc E) (g P / g Q) ∧
    LinearIndependent (RatFunc E)⟮g P / g Q⟯ (fun i => g (Polynomial.C (b i))) := by
  intro g
  have hq : g Q ≠ 0 := (map_ne_zero_iff g (IsFractionRing.injective _ _)).mpr
    (fun h => hQ (by simp [h]))
  apply of_independent_powers
  intro n
  apply (hom_indep hq (fun i => g (Polynomial.C (b i))) n).mpr
  let r := fun i : Fin n × ι => P ^ i.1.val * Q ^ (n - i.1.val) * Polynomial.C (b i.2)
  have hi : LinearIndependent E fun i => (r i).eval (algebraMap E F t) := by
    simp only [r, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C]
    exact (hom_indep hQ b n).mp (independent_powers ht hb n)
  simpa only [g, r, map_mul, map_pow] using generic_independent r t hi

end Parameter


section Coefficients

attribute [local instance] paramAlgebra paramTower

variable {ι : Type*}

private def coeffSet (p : ι → Polynomial F) : Set F :=
  ⋃ i, (p i).coeff '' (p i).support

private lemma coeff_finite [Finite ι] (p : ι → Polynomial F) : (coeffSet p).Finite :=
  Set.finite_iUnion fun i => (p i).support.finite_toSet.image _

private lemma coeff_in_span (p : ι → Polynomial F) (s : Set F)
    (hs : Submodule.span E s = Submodule.span E (coeffSet p)) :
    Set.range (fun i => algebraMap (Polynomial F) (RatFunc F) (p i)) ⊆
      Submodule.span (RatFunc E) (RatFunc.C '' s) := by
  let S := Submodule.span (RatFunc E) (RatFunc.C '' s)
  have hc (x : F) (hx : x ∈ Submodule.span E s) : RatFunc.C x ∈ S := by
    induction hx using Submodule.span_induction with
    | mem a ha => exact Submodule.subset_span ⟨a, ha, rfl⟩
    | zero => rw [map_zero]; exact S.zero_mem
    | add _ _ _ _ ha hb => rw [map_add]; exact S.add_mem ha hb
    | smul a b _ hb =>
      change algebraMap F (RatFunc F) (a • b) ∈ S
      rw [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply,
        IsScalarTower.algebraMap_apply E (RatFunc E) (RatFunc F), ← Algebra.smul_def]
      exact S.smul_mem _ hb
  rintro _ ⟨i, rfl⟩
  change algebraMap (Polynomial F) (RatFunc F) (p i) ∈ S
  rw [(p i).as_sum_support_C_mul_X_pow, map_sum]
  apply S.sum_mem
  intro j hj
  have h := hc ((p i).coeff j) (by
    rw [hs]
    exact Submodule.subset_span (Set.mem_iUnion.mpr ⟨i, j, hj, rfl⟩))
  rw [map_mul, map_pow, RatFunc.algebraMap_C, RatFunc.algebraMap_X, mul_comm]
  have he : algebraMap (RatFunc E) (RatFunc F) RatFunc.X = RatFunc.X :=
    extendConstants_X
  rw [← he, ← map_pow, ← Algebra.smul_def]
  exact S.smul_mem _ h

include v in
private lemma coeff_rank [Fintype ι] [IsAlgClosed E] [Algebra.EssFiniteType E F]
    (hd : Algebra.trdeg E F ≤ 1) (p : ι → Polynomial F)
    (hi : LinearIndependent (RatFunc E) fun i => algebraMap (Polynomial F) (RatFunc F) (p i))
    (d : CurvePlace E F → ℕ) (hf : (Function.support d).Finite)
    (hp : ∀ i j w, pole w ((p i).coeff j) ≤ d w) :
    Fintype.card ι ≤ (∑ᶠ w, d w) + 1 := by
  obtain ⟨s, hs, he, hl⟩ := exists_linearIndependent E (coeffSet p)
  have hfin := (coeff_finite p).subset hs
  let _ := hfin.fintype
  have hbd (x : s) (w : CurvePlace E F) : pole w x.val ≤ d w := by
    obtain ⟨i, j, _, hj⟩ := Set.mem_iUnion.mp (hs x.property)
    rw [← hj]
    exact hp _ _ _
  have hm := pole_space_aux v hd hf _ hl hbd 0 (by
    intro x
    have h := hbd x v
    unfold pole at h
    omega)
  have := Module.Finite.span_of_finite (RatFunc E) (hfin.image RatFunc.C)
  rw [← finrank_span_eq_card hi]
  refine (Submodule.finrank_mono (Submodule.span_le.mpr (coeff_in_span p s he))).trans
    ((finrank_span_le_ncard _ (hfin.image _)).trans ((Set.ncard_image_le hfin).trans ?_))
  rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  exact hm

private def PolyBound (w : CurvePlace E F) (P : Polynomial F) (n : ℕ) : Prop :=
  ∀ i, pole w (P.coeff i) ≤ n

private lemma PolyBound.mul {w : CurvePlace E F} {P Q : Polynomial F} {m n : ℕ}
    (h : PolyBound w P m) (g : PolyBound w Q n) : PolyBound w (P * Q) (m + n) := by
  intro i
  rw [Polynomial.coeff_mul]
  apply pole_sum
  intro x _
  exact (pole_mul _ _ _).trans (Nat.add_le_add (h _) (g _))

private lemma PolyBound.pow {w : CurvePlace E F} {P : Polynomial F} {m : ℕ}
    (h : PolyBound w P m) (n : ℕ) : PolyBound w (P ^ n) (n * m) := by
  induction n with
  | zero =>
    intro i
    simp [Polynomial.coeff_one, pole, ord_v]
    split <;> simp
  | succ n ih =>
    rw [pow_succ, Nat.succ_mul]
    exact ih.mul h

private lemma coeff_budget [IsAlgClosed E] [Algebra.EssFiniteType E F]
    (hd : Algebra.trdeg E F ≤ 1) [Finite ι] (p : ι → Polynomial F) :
    ∃ d : CurvePlace E F → ℕ, (Function.support d).Finite ∧ ∀ i w, PolyBound w (p i) (d w) := by
  classical
  let s := (coeff_finite p).toFinset
  let d := fun w : CurvePlace E F => s.sup (pole w)
  refine ⟨d, ?_, ?_⟩
  · apply ((s.finite_toSet).biUnion fun x _ => finite_pole hd x).subset
    intro w hw
    by_contra h
    apply hw
    apply Nat.eq_zero_of_le_zero
    exact Finset.sup_le fun x hx => Nat.le_zero.mpr (by_contra fun h' =>
      h (Set.mem_biUnion hx h'))
  · intro i w j
    by_cases hj : j ∈ (p i).support
    · exact Finset.le_sup (f := pole w) ((coeff_finite p).mem_toFinset.mpr
        (Set.mem_iUnion.mpr ⟨i, j, hj, rfl⟩))
    rw [Polynomial.notMem_support_iff.mp hj]
    simp [pole, ord_v]

end Coefficients


section GenericDegree

attribute [local instance] paramAlgebra paramTower

private lemma rat_generates (B : Subfield (RatFunc F)) (hc : ∀ a : F, RatFunc.C a ∈ B)
    (hx : RatFunc.X ∈ B) : B = ⊤ := by
  have h (p : Polynomial F) : algebraMap (Polynomial F) (RatFunc F) p ∈ B := by
    rw [p.as_sum_support_C_mul_X_pow, map_sum]
    apply B.sum_mem
    intro i _
    rw [map_mul, map_pow, RatFunc.algebraMap_X, RatFunc.algebraMap_C]
    exact B.mul_mem (hc _) (B.pow_mem hx _)
  apply top_unique
  intro x _
  rw [← RatFunc.num_div_denom x]
  exact B.div_mem (h _) (h _)

variable [Algebra.EssFiniteType E F] (hd : Algebra.trdeg E F ≤ 1)

include hd in
private lemma param_finite {y : RatFunc F} (hy : Transcendental (RatFunc E) y) :
    FiniteDimensional (RatFunc E)⟮y⟯ (RatFunc F) := by
  have : Algebra.EssFiniteType F (RatFunc F) := IntermediateField.fg_top_iff.mp
    (by
      rw [← RatFunc.adjoin_X]
      exact IntermediateField.fg_adjoin_of_finite (Set.finite_singleton _))
  have := Algebra.EssFiniteType.comp E F (RatFunc F)
  have := Algebra.EssFiniteType.of_comp E (RatFunc E) (RatFunc F)
  apply finite_adjoin _ hy
  apply dim_change hd (algebraMap F (RatFunc F))
  · intro c
    exact ⟨algebraMap E (RatFunc E) c, (IsScalarTower.algebraMap_apply E F (RatFunc F) c).symm.trans
      (IsScalarTower.algebraMap_apply E (RatFunc E) (RatFunc F) c)⟩
  · intro B hB hF
    apply rat_generates B hF
    exact (extendConstants_X (E := E) (F := F)) ▸
      (show extendConstants E F RatFunc.X ∈ B from hB _)

variable [IsAlgClosed E]

include hd v in
private lemma degree_upper (P Q : Polynomial F) (hQ : Q ≠ 0)
    (d : CurvePlace E F → ℕ) (hf : (Function.support d).Finite)
    (hp : ∀ w, PolyBound w P (d w)) (hq : ∀ w, PolyBound w Q (d w))
    (hy : Transcendental (RatFunc E) (algebraMap (Polynomial F) (RatFunc F) P /
      algebraMap (Polynomial F) (RatFunc F) Q)) :
    let g := algebraMap (Polynomial F) (RatFunc F)
    Module.finrank (RatFunc E)⟮g P / g Q⟯ (RatFunc F) ≤ ∑ᶠ w, d w := by
  classical
  intro g
  let y := g P / g Q
  let M := (RatFunc E)⟮y⟯
  have := param_finite hd hy
  let m := Module.finrank M (RatFunc F)
  let b : Fin m → RatFunc F := Module.finBasis M (RatFunc F)
  have hb : LinearIndependent M b := (Module.finBasis M (RatFunc F)).linearIndependent
  obtain ⟨r, hr⟩ := IsLocalization.exist_integer_multiples_of_finite
    (nonZeroDivisors (Polynomial F)) b
  choose p h using hr
  obtain ⟨e, he, hep⟩ := coeff_budget hd p
  let n := (∑ᶠ w, e w) + 2
  let R := fun i : Fin n × Fin m => P ^ i.1.val * Q ^ (n - i.1.val) * p i.2
  have hgr : g r.val ≠ 0 := (IsLocalization.map_units (RatFunc F) r).ne_zero
  have hgq : g Q ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hQ
  have hi : LinearIndependent (RatFunc E) fun i => g (R i) := by
    have hb' := (hom_indep hgq b n).mp (independent_powers hy hb n)
    have h' (i) : g (p i) = b i * g r.val := by
      rw [mul_comm]
      exact (h i).trans (Algebra.smul_def _ _)
    simp only [R, map_mul, map_pow, h', ← mul_assoc]
    exact mul_independent hb' hgr
  have hf' : (Function.support fun w => n * d w).Finite :=
    hf.subset (Function.support_mul_subset_right (fun _ => n) d)
  have H := coeff_rank v hd R hi (fun w => n * d w + e w)
    ((hf'.union he).subset (Function.support_add _ _)) (by
      intro i j w
      have hmul := ((hp w).pow i.1.val).mul ((hq w).pow (n - i.1.val))
      rw [← add_mul, Nat.add_sub_of_le i.1.isLt.le] at hmul
      exact (hmul.mul (hep i.2 w)) j)
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, finsum_add_distrib hf' he,
    ← mul_finsum] at H
  change m ≤ _
  by_contra! hm
  have hl := Nat.mul_le_mul_left n (Nat.succ_le_of_lt hm)
  rw [Nat.mul_succ] at hl
  unfold n at *
  omega

private def linNum (a b : F) := Polynomial.C a * Polynomial.X + Polynomial.C b
private def linDen (c : F) := Polynomial.X - Polynomial.C c

omit [Algebra.EssFiniteType E F] [IsAlgClosed E] in
private lemma linear_bounds (a b c : F) :
    PolyBound v (linNum a b) (matrixPole v a b c) ∧
      PolyBound v (linDen c) (matrixPole v a b c) := by
  constructor
  · intro i
    rw [linNum, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X,
      Polynomial.coeff_C]
    split_ifs <;> simp [matrixPole, pole, ord_v]
    omega
  · intro i
    rw [linDen, Polynomial.coeff_sub, Polynomial.coeff_X, Polynomial.coeff_C]
    split_ifs <;> simp [matrixPole, pole, ord_v]
    omega

include hd in
private lemma pencil_degree (a b c : F) (hb : b + a * c ≠ 0)
    (hpos : 0 < ∑ᶠ w : CurvePlace E F, matrixPole w a b c) :
    let g := algebraMap (Polynomial F) (RatFunc F)
    let y := g (linNum a b) / g (linDen c)
    Transcendental (RatFunc E) y ∧
      Module.finrank (RatFunc E)⟮y⟯ (RatFunc F) =
        ∑ᶠ w : CurvePlace E F, matrixPole w a b c := by
  intro g y
  obtain ⟨t, ht, he⟩ := pencil_specialization hd a b c hb
  let x := algebraMap E F t
  let z := (linNum a b).eval x / (linDen c).eval x
  have he' : (∑ᶠ w : CurvePlace E F, pole w z) = ∑ᶠ w : CurvePlace E F, matrixPole w a b c := by
    simpa [z, x, linNum, linDen] using he
  have hz : Transcendental E z := by
    intro h
    obtain ⟨r, hr⟩ := constant_of_algebraic h
    rw [← he', ← hr] at hpos
    simp [pole, ord_algebraMap_eq_zero] at hpos
  have := finite_adjoin hd hz
  have heq := he'.symm.trans (pole_degree hz)
  have hq : (linDen c).eval x ≠ 0 := by simpa [linDen, x] using ht
  let m := Module.finrank E⟮z⟯ F
  have : NeZero m := ⟨Module.finrank_pos.ne'⟩
  obtain ⟨hy, hi⟩ := lift_powers _ _ t hq _ hz (Module.finBasis E⟮z⟯ F).linearIndependent
  have := param_finite hd hy
  have hnon : Nonempty (CurvePlace E F) := by
    by_contra h
    exact hpos.ne' (finsum_eq_zero_of_forall_eq_zero fun w => (h ⟨w⟩).elim)
  obtain ⟨w⟩ := hnon
  refine ⟨hy, le_antisymm (degree_upper w hd _ _ (Polynomial.X_sub_C_ne_zero c) _
    (matrix_finite hd a b c) (fun w => (linear_bounds w a b c).1)
    (fun w => (linear_bounds w a b c).2) hy) ?_⟩
  rw [heq]
  simpa only [Fintype.card_fin] using hi.fintype_card_le_finrank

end GenericDegree

section Chart

variable {K : Type*} [Field K]

private lemma finrank_map_coordinate {M : Type*} [Field M] [Algebra E M]
    (f : M →ₐ[E] F) (hs : Function.Surjective f) (z : M) :
    Module.finrank E⟮z⟯ M = Module.finrank E⟮f z⟯ F := by
  have h := IntermediateField.relfinrank_map_map E⟮z⟯ ⊤ f
  rw [IntermediateField.adjoin_map, Set.image_singleton, IntermediateField.map_top,
    AlgHom.fieldRange_eq_top.mpr hs, IntermediateField.relfinrank_top_right,
    IntermediateField.relfinrank_top_right] at h
  exact h.symm

private lemma degA_generic (p : Ideal (MvPolynomial (Fin 3) E)) [p.IsPrime]
    (g : MvPolynomial (Fin 3) E →ₐ[E] F) (hk : RingHom.ker g = p)
    (ht : Generates E fun i => g (X i)) (hy : Transcendental E (g (X 0))) :
    degA p = Module.finrank E⟮g (X 0)⟯ F := by
  obtain ⟨f, hf⟩ := map_generic p g hk
  have hs : Function.Surjective f := by
    apply AlgHom.fieldRange_eq_top.mp
    apply IntermediateField.toSubfield_injective
    refine ht f.fieldRange.toSubfield f.fieldRange.algebraMap_mem ?_
    exact fun i => ⟨_, hf (X i)⟩
  have h : Transcendental E (genericPoint p (X 0)) := by
    intro ha
    have he := ha.algHom f
    rw [hf] at he
    exact hy he
  rw [degA, projection_eq_adjoin p _ h, finrank_map_coordinate f hs, hf]

private lemma degA_constant (p : Ideal (MvPolynomial (Fin 3) E)) [p.IsPrime]
    (g : MvPolynomial (Fin 3) E →ₐ[E] F) (hk : RingHom.ker g = p)
    (h : ∃ c : E, g (X 0) = algebraMap E F c) : degA p = 0 := by
  classical
  obtain ⟨f, hf⟩ := map_generic p g hk
  obtain ⟨c, hc⟩ := h
  have he : genericPoint p (X 0) = algebraMap E (Frac3 p) c :=
    f.injective ((hf _).trans (hc.trans (f.commutes _).symm))
  unfold degA projectionDegree
  dsimp only
  apply dite_eq_right
  intro hi
  apply Polynomial.X_sub_C_ne_zero c
  apply hi
  change genericPoint p (Polynomial.aeval (R := E) (X 0) _) =
    genericPoint p (Polynomial.aeval (R := E) (X 0) _)
  rw [map_sub, Polynomial.aeval_X, Polynomial.aeval_C, map_sub, AlgHom.commutes,
    he, sub_self, map_zero, map_zero]

variable (q : Ideal (MvPolynomial (Fin 3) K)) [q.IsPrime]

/-- Generic evaluation of the matrix parameters. The three outputs are Y, b and c. -/
@[expose] def constCurveCoords : Fin 3 → RatFunc (Frac3 q) :=
  let a := RatFunc.C (genericPoint q (X 0))
  let w := RatFunc.C (genericPoint q (X 1))
  let c := RatFunc.C (genericPoint q (X 2))
  ![(a * RatFunc.X + w) / (RatFunc.X - c), w + a * c, c]

/-- The prime of the constant family in the trajectory chart. -/
@[expose] def constCurvePrime : Ideal (MvPolynomial (Fin 3) (RatFunc K)) :=
  RingHom.ker (eval₂Hom (extendConstants K (Frac3 q)).toRingHom (constCurveCoords q))

instance isPrime_constCurvePrime : (constCurvePrime q).IsPrime :=
  RingHom.ker_isPrime _

attribute [local instance] paramAlgebra paramTower

private lemma chart_kernel :
    RingHom.ker (aeval (R := RatFunc K) (constCurveCoords q)) = constCurvePrime q := by
  rfl

private lemma chart_generates : Generates (RatFunc K) (constCurveCoords q) := by
  let A := RatFunc.C (genericPoint q (X 0))
  let W := RatFunc.C (genericPoint q (X 1))
  let T := RatFunc.C (genericPoint q (X 2))
  let U := (RatFunc.X : RatFunc (Frac3 q))
  have hn : U - T ≠ 0 := by
    intro h
    have he := sub_eq_zero.mp h
    apply (show Transcendental (Frac3 q) U from RatFunc.transcendental_X)
    rw [he]
    exact isAlgebraic_algebraMap _
  intro B hc hx
  have hu : U ∈ B := by
    have h : extendConstants K (Frac3 q) RatFunc.X ∈ B := hc _
    rwa [extendConstants_X] at h
  have ht : T ∈ B := hx 2
  have hb : W + A * T ∈ B := hx 1
  have hy : (A * U + W) / (U - T) ∈ B := hx 0
  have ha : A ∈ B := by
    have he : (A * U + W) / (U - T) - (W + A * T) / (U - T) = A := by
      rw [← sub_div, div_eq_iff hn]; ring
    rw [← he]
    exact B.sub_mem hy (B.div_mem hb (B.sub_mem hu ht))
  have hw : W ∈ B := by simpa using B.sub_mem hb (B.mul_mem ha ht)
  apply rat_generates B _ hu
  have hB : B.comap RatFunc.C = (⊤ : Subfield (Frac3 q)) := by
    apply generic_generates q
    · intro c
      change algebraMap (Frac3 q) (RatFunc (Frac3 q)) (algebraMap K (Frac3 q) c) ∈ B
      rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply K (RatFunc K)]
      exact hc _
    · intro i
      fin_cases i
      · exact ha
      · exact hw
      · exact ht
  intro a
  change a ∈ B.comap RatFunc.C
  rw [hB]
  trivial

end Chart


section DegreeIdentity

variable {K : Type*} [Field K] [IsAlgClosed K]
    (q : Ideal (MvPolynomial (Fin 3) K)) [q.IsPrime]

attribute [local instance] paramAlgebra paramTower

private lemma degree_positive (hd : Algebra.trdeg K (Frac3 q) ≤ 1)
    (i : Fin 3) (hi : Transcendental K (genericPoint q (X i))) :
    0 < constCurveDegree q := by
  have := finite_adjoin hd hi
  refine lt_of_lt_of_le (Module.finrank_pos (R := K⟮genericPoint q (X i)⟯) (M := Frac3 q)) ?_
  rw [← pole_degree hi]
  apply finsum_le_finsum (finite_pole hd _) (matrix_finite hd _ _ _)
  intro w
  fin_cases i
  · exact le_max_left _ _
  · exact le_max_of_le_right (le_max_left _ _)
  · exact le_max_of_le_right (le_max_right _ _)

omit [IsAlgClosed K] in
private lemma degree_zero (hc : ∀ i, ∃ a : K, algebraMap K (Frac3 q) a = genericPoint q (X i)) :
    constCurveDegree q = degA (constCurvePrime q) := by
  choose t ht using hc
  have h0 : constCurveDegree q = 0 := by
    unfold constCurveDegree
    simp [matrixPole, ← ht, pole, ord_algebraMap_eq_zero]
  rw [h0]
  symm
  apply degA_constant _ _ (chart_kernel q)
  let j := algebraMap (RatFunc K) (RatFunc (Frac3 q))
  have hc' (r : K) : RatFunc.C (algebraMap K (Frac3 q) r) = j (RatFunc.C r) := by
    change algebraMap (Frac3 q) (RatFunc (Frac3 q)) _ =
      algebraMap (RatFunc K) (RatFunc (Frac3 q)) (algebraMap K (RatFunc K) r)
    rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
  refine ⟨(RatFunc.C (t 0) * RatFunc.X + RatFunc.C (t 1)) / (RatFunc.X - RatFunc.C (t 2)), ?_⟩
  rw [aeval_X]
  have hu : j RatFunc.X = RatFunc.X := extendConstants_X
  simp only [constCurveCoords, Matrix.cons_val_zero, ← ht, hc', map_div₀, map_add,
    map_mul, map_sub]
  simp only [j] at hu ⊢
  rw [hu]

private lemma degree_identity (hd : Algebra.trdeg K (Frac3 q) ≤ 1)
    (hb : X 1 + X 0 * X 2 ∉ q) : constCurveDegree q = degA (constCurvePrime q) := by
  by_cases h : ∃ i, Transcendental K (genericPoint q (X i))
  · obtain ⟨i, hi⟩ := h
    let a := genericPoint q (X 0)
    let b := genericPoint q (X 1)
    let c := genericPoint q (X 2)
    have hn : b + a * c ≠ 0 := by
      intro hz
      apply hb
      have hm : X 1 + X 0 * X 2 ∈ RingHom.ker (genericPoint q) := by
        rw [RingHom.mem_ker, map_add, map_mul]
        exact hz
      rwa [generic_ker] at hm
    let g := aeval (R := RatFunc K) (constCurveCoords q)
    have ht : Generates (RatFunc K) (fun i => g (X i)) := by
      simp only [g, aeval_X]
      exact chart_generates q
    have hp : Transcendental (RatFunc K) (g (X 0)) ∧
        Module.finrank (RatFunc K)⟮g (X 0)⟯ (RatFunc (Frac3 q)) = constCurveDegree q := by
      have he := pencil_degree hd a b c hn (degree_positive q hd i hi)
      have hy : g (X 0) = algebraMap (Polynomial (Frac3 q)) (RatFunc (Frac3 q)) (linNum a b) /
          algebraMap (Polynomial (Frac3 q)) (RatFunc (Frac3 q)) (linDen c) := by
        rw [show g (X 0) = constCurveCoords q 0 from aeval_X _ _]
        simp only [linNum, linDen, map_add, map_mul, map_sub,
          RatFunc.algebraMap_C, RatFunc.algebraMap_X]
        rfl
      rw [hy]
      exact he
    exact hp.2.symm.trans (degA_generic _ g (chart_kernel q) ht hp.1).symm
  · exact degree_zero q fun i => constant_of_algebraic (by_contra fun hi => h ⟨i, hi⟩)

/-- The degree of the matrix curve equals the degree of its generic evaluation.
Here p is the kernel of substitution of the three chart coordinates. -/
theorem constCurve_deg_eq_degA (hd : Algebra.trdeg K (Frac3 q) ≤ 1)
    (hb : X 1 + X 0 * X 2 ∉ q)
    (p : Ideal (MvPolynomial (Fin 3) (RatFunc K))) [p.IsPrime]
    (hp : p = constCurvePrime q) : constCurveDegree q = degA p := by
  subst p
  exact degree_identity q hd hb

/-- At most two match planes contain a one-dimensional family.
The remaining matches are counted on plane sections of the matrix curve. -/
theorem card_rich_on_constCurve_le [DecidableEq K] (hd : Algebra.trdeg K (Frac3 q) = 1)
    (hb : X 1 + X 0 * X 2 ∉ q)
    (p : Ideal (MvPolynomial (Fin 3) (RatFunc K))) [p.IsPrime]
    (hp : p = constCurvePrime q)
    (P : Finset (K × K)) (G : Finset (K × K × K)) (k : ℕ) (_hk : 3 ≤ k)
    (h : ∀ t ∈ G, t.2.1 ≠ 0 ∧
      (∀ f ∈ q, eval ![t.1, t.2.1 - t.1 * t.2.2, t.2.2] f = 0) ∧
      k ≤ (P.filter fun r => r.1 ≠ t.2.2 ∧ (r.2 - t.1) * (r.1 - t.2.2) = t.2.1).card) :
    (k - 2) * G.card ≤ P.card * degA p := by
  rw [← constCurve_deg_eq_degA q hd.le hb p hp]
  exact rich_degree q hd hb P G k h

end DegreeIdentity

end
end Paley.Incidence
end
