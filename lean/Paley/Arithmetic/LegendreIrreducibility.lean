/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.GeneralKummerAndMellinSheaf
import WeilConjectures.WeilSheaf.BaseChangeField.Cohomology
import WeilConjectures.WeilSheaf.BaseChangeField.Stalk
import WeilConjectures.WeilSheaf.FrobeniusTwistSubobject
import WeilConjectures.WeilSheaf.StalkAtPurity

/-!
# Geometric irreducibility of the Legendre sheaf

Some irreducible geometric subobject descends to a finite extension of the field of constants.
Write q for the size of that field and Q = q^(2m) for the size of an even extension.
The second moment and the determinant give a sum of local traces of Frobenius squared
equal to -Q² + 2Q - 3.

If the subobject and quotient both had rank one, their tensor squares would account for
this sum. By the trace formula, the term -Q² would force a Frobenius eigenvalue of
absolute value q² in the first compactly supported cohomology of one of the two squares.
Weil II bounds these eigenvalues by q^(3/2).

The first moment over the same extensions then determines the Euler characteristic.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

noncomputable section

open AlgebraicGeometry CategoryTheory Limits

universe u

namespace Paley.Arithmetic.LegendreIrred

open LegendreSheaf LegendreSymPower TameCurveBound MellinSheaf

section ChangeField

variable (k K : Type u) [Field k] [Field K] [Algebra k K]

local notation "ι₀" => puncturedAffineLineIncl k (punctures k)
local notation "ι₁" => puncturedAffineLineIncl K (punctures K)
local notation "σ" => Spec.map (CommRingCat.ofHom (algebraMap k K))
local notation "π₀" => (legendreBase k ↘ Spec (CommRingCat.of k))
local notation "π₁" => (legendreBase K ↘ Spec (CommRingCat.of K))

private lemma preimage_base :
    (AffineSpace.map PUnit.{u + 1} σ) ⁻¹ᵁ puncturedAffineLineOpen k (punctures k) =
      puncturedAffineLineOpen K (punctures K) := by
  unfold puncturedAffineLineOpen
  rw [Scheme.preimage_basicOpen_top]
  congr 1
  simp [puncturePolynomial, punctures, Finset.prod_cons, AffineSpace.map_appTop_coord]

private def baseMap : legendreBase K ⟶ legendreBase k :=
  ((affineLine K).isoOfEq (preimage_base k K)).inv ≫
    (AffineSpace.map PUnit.{u + 1} σ ∣_ puncturedAffineLineOpen k (punctures k))

private lemma baseMap_sq : IsPullback (baseMap k K) ι₁ ι₀ (AffineSpace.map PUnit σ) := by
  refine (isPullback_morphismRestrict _ _).of_iso
    ((affineLine K).isoOfEq (preimage_base k K)) (Iso.refl _) (Iso.refl _) (Iso.refl _)
    ?_ ?_ ?_ ?_
  · exact (Category.comp_id _).trans (Iso.hom_inv_id_assoc _ _).symm
  · exact (Category.comp_id _).trans (Scheme.isoOfEq_hom_ι _ _).symm
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · simp

private lemma baseMap_pullback : IsPullback (baseMap k K) π₁ π₀ σ :=
  (baseMap_sq k K).paste_vert (AffineSpace.isPullback_map _)

private lemma baseMap_parameter : (baseMap k K).appTop (parameter k) = parameter K := by
  unfold parameter
  rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, (baseMap_sq k K).w,
    Scheme.Hom.comp_appTop, CommRingCat.comp_apply, AffineSpace.map_appTop_coord]

private def familyMap : legendreFamily K ⟶ legendreFamily k :=
  Chart.mapCurve (parameter k) (baseMap k K).appTop.hom (parameter K)
    (baseMap_parameter k K) (isUnit_parameter k) (isUnit_parameter K)

private lemma familyMap_sq :
    IsPullback (familyMap k K) (legendreProj K) (legendreProj k) (baseMap k K) := by
  have h := Chart.curve_pullback (parameter k) (baseMap k K).appTop.hom (parameter K)
    (baseMap_parameter k K) (isUnit_parameter k) (isUnit_parameter K)
  refine h.of_iso (Iso.refl _) (Iso.refl _) (legendreBase K).isoSpec.symm
    (legendreBase k).isoSpec.symm ?_ ?_ ?_ ?_
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · exact (Category.id_comp _).symm
  · exact (Category.id_comp _).symm
  · rw [Iso.symm_hom, Iso.symm_hom, Iso.comp_inv_eq, Category.assoc,
      Scheme.isoSpec_hom, Scheme.toSpecΓ_naturality, ← Scheme.isoSpec_hom, Iso.inv_hom_id_assoc]
    rfl

variable [Finite k] [Finite K] (l : ℕ) [Fact l.Prime] [Fact (ringChar k ≠ l)]
  [Fact (ringChar K ≠ l)]

-- Identify the sheaf over K with the transport of the sheaf over k using the family square.
open Scheme.Hom ProEtaleWeilSheaf in
private theorem transport_legendre :
    Nonempty (legendreSheaf K l ≅
      (WeilSheaf.transport (geometricFiberBaseChangeIso (baseMap_pullback k K))
        (Module.finrank k K) (geometricFiberBaseChangeIso_hom_comp_geometricGaloisFrobenius
          (baseMap_pullback k K) _ Module.natCard_eq_pow_finrank)).obj
            (legendreSheaf k l)) := by
  let r := Module.finrank k K
  have hr : Nat.card K = Nat.card k ^ r := Module.natCard_eq_pow_finrank
  have hg : IsPullback (familyMap k K) (legendreFamily K ↘ Spec (CommRingCat.of K))
      (legendreFamily k ↘ Spec (CommRingCat.of k)) σ :=
    (familyMap_sq k K).paste_vert (baseMap_pullback k K)
  let θ := geometricFiberBaseChangeIso hg
  let θY := geometricFiberBaseChangeIso (baseMap_pullback k K)
  have hθ := geometricFiberBaseChangeIso_hom_comp_geometricGaloisFrobenius hg r hr
  have hθY := geometricFiberBaseChangeIso_hom_comp_geometricGaloisFrobenius
    (baseMap_pullback k K) r hr
  have hsq := geometricFiberBaseChangeIso_hom_comp_geometricFiberMap hg (baseMap_pullback k K)
    (φ := legendreProj k) (comp_over _ _) (φ' := legendreProj K) (comp_over _ _)
    (familyMap_sq k K).w.symm
  let T := transport (l := l) θ r hθ
  let TY := transport (l := l) θY r hθY
  unfold legendreSheaf
  rw [WeilSheaf.higherLowerStar_obj, WeilSheaf.higherLowerStar_obj]
  refine ⟨ObjectProperty.isoMk _ ?_⟩
  exact (DerivedCategory.homologyFunctor _ (↑(1 : ℕ))).mapIso
    ((ProEtaleWeilSheaf.lowerStar K l (legendreProj K)).rightDerivedFunctor.mapIso
      (eqToIso (by rfl) ≪≫
        (DerivedCategory.singleFunctor _ 0).mapIso (adicConstantTransportIso θ r hθ) ≪≫
        (T.mapDerivedCategorySingleFunctor 0).symm.app _) ≪≫
      (transportRightDerivedLowerStarIso θ r hθ θY hθY _ _ hsq).app _) ≪≫
    (TY.mapDerivedCategoryHomologyFunctorIso _).symm.app _

open Scheme.Hom WeilSheaf in
private theorem charpoly_change (x : (legendreBase k).finitePoints)
    (y : (legendreBase K).finitePoints) (hxy : x.val = baseMap k K y.val)
    (hy : (π₁).degreeOver y.val = 1) {n : ℕ} (hn : Module.finrank k K = n)
    (hd : (π₀).degreeOver x.val ∣ n) :
    (((legendreSheaf k l).stalk x).frobeniusEnd ^
      (n / (π₀).degreeOver x.val)).charpoly =
      ((legendreSheaf K l).stalk y).frobeniusEnd.charpoly := by
  subst n
  let θ := geometricFiberBaseChangeIso (baseMap_pullback k K)
  have hθ := geometricFiberBaseChangeIso_hom_comp_geometricGaloisFrobenius
    (baseMap_pullback k K) (Module.finrank k K) Module.natCard_eq_pow_finrank
  let φ := (algebraicClosureAlgEquiv k K).symm.toAlgHom
  let Θ := specAlgHomAlgebraicClosureIso φ
  let s' := (π₁).geometricFiberPointOfFinitePoint y
  let s := Θ.inv ≫ s' ≫ θ.inv
  have hsq : Θ.hom ≫ s = s' ≫ θ.inv := Iso.hom_inv_id_assoc _ _
  have hs' := (π₁).geometricFiberPointOfFinitePoint_comp_geometricGaloisFrobenius_pow y
  have hs := comp_geometricGaloisFrobenius_pow_mul_of_comp_eq _
    (symm_hom_comp_geometricGaloisFrobenius_pow hθ) rfl φ hsq.symm hs'
  have hΘ := specGeometricFrobenius_pow_hom_comp_spec_map_algHom φ ((π₁).degreeOver y.val)
  obtain ⟨e⟩ := nonempty_equiv_stalkAt_transport hθ Module.finrank_pos (legendreSheaf k l)
    Θ hsq hΘ hs' hs
  obtain ⟨d⟩ := transport_legendre k K l
  obtain ⟨e'⟩ := nonempty_equiv_stalkAt_of_iso _ _ hs' d
  have hb := (π₀).geometricFiberPointOfFinitePoint_comp_geometricFiberProj_base x
  have hp : θ.inv ≫ (π₀).geometricFiberProj = (π₁).geometricFiberProj ≫ baseMap k K :=
    geometricFiberBaseChangeInv_comp_geometricFiberProj (baseMap_pullback k K)
  have hbase : ((π₀).geometricFiberPointOfFinitePoint x ≫ (π₀).geometricFiberProj)
      (IsLocalRing.closedPoint (AlgebraicClosure k)) =
      (s ≫ (π₀).geometricFiberProj) (IsLocalRing.closedPoint (AlgebraicClosure k)) := by
    unfold s
    rw [hb, hxy, Category.assoc, Category.assoc, hp, ← Category.assoc s']
    change baseMap k K y.val = baseMap k K ((s' ≫ (π₁).geometricFiberProj)
      (Θ.inv (IsLocalRing.closedPoint (AlgebraicClosure k))))
    have hy' := (π₁).geometricFiberPointOfFinitePoint_comp_geometricFiberProj_base y
    exact congrArg (baseMap k K).base (hy'.symm.trans
      (congrArg (s' ≫ (π₁).geometricFiberProj).base (Subsingleton.elim _ _)))
  have hd' : (π₀).degreeOver x.val ∣ Module.finrank k K * (π₁).degreeOver y.val := by
    rwa [hy, mul_one]
  have hc := (legendreSheaf k l).charpoly_frobeniusEnd_stalkAt_of_dvd _ _ hbase
    (hb ▸ x.property) hd'
    ((π₀).geometricFiberPointOfFinitePoint_comp_geometricGaloisFrobenius_pow x) hs
  have he := hc.symm.trans (e.charpoly_frobeniusEnd.symm.trans e'.charpoly_frobeniusEnd)
  change (((legendreSheaf k l).stalk x).frobeniusEnd ^
    (Module.finrank k K * (π₁).degreeOver y.val / (π₀).degreeOver x.val)).charpoly =
    ((legendreSheaf K l).stalk y).frobeniusEnd.charpoly at he
  rw [hy, mul_one] at he
  exact he

end ChangeField

section Extension

variable (k : Type u) [Field k] [Finite k] (l : ℕ) [Fact l.Prime] [Fact (ringChar k ≠ l)]
  {n : ℕ}

local notation "K" => FiniteField.galoisExtension k n
local notation "P" => (legendreBase k ↘ Spec (CommRingCat.of k))

private def point (a : K) (h₀ : a ≠ 0) (h₁ : a ≠ 1) : (P).fieldPoints K :=
  (puncturedAffineLinePointsEquiv k (punctures k) K).symm
    ⟨a, by simp [punctures, h₀, h₁]⟩

omit [Finite k] in
private lemma point_eq (a : K) (h₀ : a ≠ 0) (h₁ : a ≠ 1) :
    (point k a h₀ h₁).val = baseSection a h₀ h₁ ≫ baseMap k K := by
  have hp : baseSection a h₀ h₁ ≫ baseMap k K ≫ P =
      Spec.map (CommRingCat.ofHom (algebraMap k K)) := by
    rw [(baseMap_pullback k K).w, ← Category.assoc, comp_over]
    exact Category.id_comp _
  suffices point k a h₀ h₁ =
      (⟨baseSection a h₀ h₁ ≫ baseMap k K, (Category.assoc _ _ _).trans hp⟩ :
        (P).fieldPoints K) from congrArg Subtype.val this
  apply (puncturedAffineLinePointsEquiv k (punctures k) K).injective
  rw [point, Equiv.apply_symm_apply]
  apply Subtype.ext
  change a = (Scheme.ΓSpecIso (.of K)).hom.hom
    ((baseSection a h₀ h₁ ≫ baseMap k K).appTop (parameter k))
  rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, baseMap_parameter, section_parameter]

private lemma section_base {L : Type u} [Field L] [Finite L] (a : L) (h₀ : a ≠ 0) (h₁ : a ≠ 1)
    (z : Spec (.of L)) :
    baseSection a h₀ h₁ z = (parameterPoint a h₀ h₁).val := by
  unfold parameterPoint
  rw [← extensionPoint_one]
  apply congrArg (baseSection a h₀ h₁).base
  exact Subsingleton.elim _ _

private lemma point_base (a : K) (h₀ : a ≠ 0) (h₁ : a ≠ 1) [Finite K] :
    (WeilSheaf.finitePointOfFieldPoint (point k a h₀ h₁)).val =
      baseMap k K (parameterPoint a h₀ h₁).val := by
  let z : Spec (.of K) := IsLocalRing.closedPoint K
  exact (congrArg (fun f : Spec (.of K) ⟶ legendreBase k ↦ f z)
    (point_eq k a h₀ h₁)).trans ((Scheme.Hom.comp_apply _ _ z).trans
      (congrArg (baseMap k K).base (section_base a h₀ h₁ z)))

-- The parameter may lie outside k. Compare its Frobenius with a power at the closed point.
private lemma point_charpoly (hn : n ≠ 0) (a : K) (h₀ : a ≠ 0) (h₁ : a ≠ 1)
    [Finite K] [Fact (ringChar K ≠ l)] :
    let x := WeilSheaf.finitePointOfFieldPoint (point k a h₀ h₁)
    (((legendreSheaf k l).stalk x).frobeniusEnd ^ (n / (P).degreeOver x.val)).charpoly =
      ((legendreSheaf K l).stalk (parameterPoint a h₀ h₁)).frobeniusEnd.charpoly := by
  intro x
  have hxy := point_base k a h₀ h₁
  have hd := WeilSheaf.degreeOver_finitePointOfFieldPoint_dvd (point k a h₀ h₁)
  exact charpoly_change k K l x _ hxy (degree_parameterPoint a h₀ h₁)
    (FiniteField.finrank_galoisExtension k n hn) hd

end Extension

section PowerSums

variable {E : Type*} [Field E] [CharZero E]

private def powers (S : Multiset E) (m : ℕ) := (S.map (· ^ m)).sum

-- Multiplying the interpolating polynomial by X lets us use only positive powers.
open Polynomial in
private theorem count_eq_of_powers [DecidableEq E] {S T : Multiset E}
    (he : ∀ m : ℕ, 0 < m → powers S m = powers T m) {x : E} (hx : x ≠ 0) :
    S.count x = T.count x := by
  have hp (p : E[X]) :
      (S.map fun z ↦ p.eval z * z).sum = (T.map fun z ↦ p.eval z * z).sum := by
    induction p using Polynomial.induction_on' with
    | add p q h₁ h₂ => simp only [eval_add, add_mul, Multiset.sum_map_add, h₁, h₂]
    | monomial n c =>
      simp only [eval_monomial, mul_assoc, ← pow_succ, Multiset.sum_map_mul_left]
      exact congrArg (c * ·) (he _ n.succ_pos)
  let U := (S + T).toFinset.erase x
  let p : E[X] := ∏ a ∈ U, (X - C a)
  have hn : p.eval x ≠ 0 := by
    simp only [p, eval_prod, eval_sub, eval_X, eval_C]
    exact Finset.prod_ne_zero_iff.mpr fun a ha ↦
      sub_ne_zero.mpr (Finset.mem_erase.mp ha).1.symm
  have hz (z : E) (hz : z ≠ x) (hm : z ∈ S + T) : p.eval z * z = 0 := by
    have hU : z ∈ U := Finset.mem_erase.mpr ⟨hz, Multiset.mem_toFinset.mpr hm⟩
    simp only [p, eval_prod, eval_sub, eval_X, eval_C]
    rw [Finset.prod_eq_zero hU (sub_self z), zero_mul]
  have h := hp p
  rw [Multiset.sum_map_eq_nsmul_single x (fun z h₁ h₂ ↦ hz z h₁
      (Multiset.mem_add.mpr (.inl h₂))),
    Multiset.sum_map_eq_nsmul_single (m := T) x (fun z h₁ h₂ ↦ hz z h₁
      (Multiset.mem_add.mpr (.inr h₂))), nsmul_eq_mul, nsmul_eq_mul] at h
  exact Nat.cast_injective (R := E) (mul_right_cancel₀ (mul_ne_zero hn hx) h)

variable [IsAlgClosed E]

private def squares (M : FrobeniusModule.{u} E) : Multiset E :=
  M.frobeniusEnd.charpoly.roots.map (· ^ 2)

omit [CharZero E] in
private lemma powers_squares (M : FrobeniusModule.{u} E) (m : ℕ) :
    powers (squares M) m = LinearMap.trace E _ (M.frobeniusEnd ^ (2 * m)) := by
  rw [LinearMap.trace_pow_eq_sum_pow_roots_charpoly]
  simp only [powers, squares, Multiset.map_map, Function.comp_def, pow_mul]

omit [CharZero E] [IsAlgClosed E] in
private lemma squares_ne_zero (M : FrobeniusModule.{u} E) : 0 ∉ squares M := by
  intro h
  obtain ⟨a, ha, h0⟩ := Multiset.mem_map.mp h
  exact pow_ne_zero 2 (FrobeniusModule.ne_zero_of_hasEigenvalue
    ((Module.End.hasEigenvalue_iff_isRoot_charpoly _ _).mpr
      (Polynomial.isRoot_of_mem_roots ha))) h0

private lemma rank_two_of_even_traces (M : FrobeniusModule.{u} E)
    (h : ∀ m : ℕ, 0 < m → LinearMap.trace E _ (M.frobeniusEnd ^ (2 * m)) = 2) :
    Module.finrank E M.carrier = 2 := by
  classical
  have hp (m : ℕ) (hm : 0 < m) : powers (squares M) m = powers {1, 1} m := by
    rw [powers_squares, h m hm]
    simp [powers, one_add_one_eq_two]
  have he : squares M = {1, 1} := by
    apply Multiset.ext.mpr
    intro a
    by_cases ha : a = 0
    · subst a
      simp [Multiset.count_eq_zero_of_notMem (squares_ne_zero M)]
    exact count_eq_of_powers hp ha
  simpa [squares, LinearMap.card_roots_charpoly] using congrArg Multiset.card he

end PowerSums

section Moments

variable {K : Type u} [Field K] [Fintype K] [DecidableEq K]

private def cubic (a : K) : ℤ := ∑ t : K, quadraticChar K (t * (t - 1) * (t - a))

private def good (K : Type u) [Field K] [Fintype K] [DecidableEq K] :=
  (Finset.univ.erase (0 : K)).erase 1

private lemma puncture (f : K → ℤ) :
    ∑ t, f t = f 0 + (f 1 + ∑ t ∈ good K, f t) := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : K)),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨one_ne_zero, Finset.mem_univ (1 : K)⟩)]
  rfl

private lemma good_card :
    ((good K).card : ℤ) = Fintype.card K - 2 := by
  have h := Fintype.one_lt_card (α := K)
  rw [good, Finset.card_erase_of_mem (Finset.mem_erase.mpr
    ⟨one_ne_zero, Finset.mem_univ (1 : K)⟩), Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
  simp only [Nat.cast_one]
  ring

-- Convolve twice with the quadratic character, then remove the parameters 0 and 1.
open Basic in
private theorem moments (hq : Fintype.card K % 4 = 1) :
    (∑ a ∈ good K, cubic a) = 2 ∧
    (∑ a ∈ good K, cubic a ^ 2) = (Fintype.card K : ℤ) ^ 2 - 2 * Fintype.card K - 3 := by
  let χ := quadraticChar K
  let v (t : K) := χ (t - 0) * χ (t - 1)
  have hf (a : K) : cubic a = ∑ t : K, v t * χ (t - a) := by
    simp [cubic, v, χ, map_mul]
  have hs (a : K) : ∑ t, χ (t - a) = 0 :=
    (Equiv.subRight a).sum_comp χ |>.trans
      (quadraticChar_sum_zero (ringChar_ne_two_of_card_mod_four hq))
  have hd (a b : K) : ∑ t, χ (t - a) * χ (t - b) =
      (if a = b then (Fintype.card K : ℤ) else 0) - 1 := by
    by_cases h : a = b
    · subst b
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
      have he (t : K) (ht : t ∈ Finset.univ.erase a) : χ (t - a) * χ (t - a) = 1 :=
        (sq _).symm.trans (quadraticChar_sq_one (sub_ne_zero.mpr (Finset.mem_erase.mp ht).1))
      rw [Finset.sum_congr rfl he, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ a)]
      simp [χ, Nat.cast_sub (show 1 ≤ Fintype.card K from Fintype.card_pos)]
    rw [ite_eq_right h, zero_sub]
    simpa only [quadraticChar_sub_comm hq a] using sum_quadraticChar_mul_sub hq h
  have hv : ∑ t, v t = -1 := by simpa [v] using hd 0 1
  have hvs : ∑ t, v t ^ 2 = (Fintype.card K : ℤ) - 2 := by
    have he (t : K) (ht : t ∈ good K) : v t ^ 2 = 1 := by
      obtain ⟨h₁, ht⟩ := Finset.mem_erase.mp ht
      unfold v χ
      rw [mul_pow, quadraticChar_sq_one (sub_ne_zero.mpr (Finset.mem_erase.mp ht).1),
        quadraticChar_sq_one (sub_ne_zero.mpr h₁), one_mul]
    rw [puncture, Finset.sum_congr rfl he, Finset.sum_const, nsmul_eq_mul, good_card]
    simp [v, χ]
  have hb (a b : K) (hm : χ (a - b) = 1) : ∑ t, χ (t - a) * χ (t - b) * χ (t - a) = -1 := by
    have hh := hs b
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)] at hh ⊢
    have he (t : K) (ht : t ∈ Finset.univ.erase a) :
        χ (t - a) * χ (t - b) * χ (t - a) = χ (t - b) := by
      rw [mul_right_comm, ← sq, quadraticChar_sq_one
        (sub_ne_zero.mpr (Finset.mem_erase.mp ht).1), one_mul]
    rw [Finset.sum_congr rfl he]
    rw [hm] at hh
    simp only [sub_self, show χ 0 = 0 from quadraticChar_zero, zero_mul, mul_zero, zero_add]
    omega
  have h₀ : cubic (0 : K) = -1 := by
    rw [hf]
    exact hb 0 1 (by rw [zero_sub]; exact quadraticChar_neg_one_of_card_mod_four hq)
  have h₁ : cubic (1 : K) = -1 := by
    rw [hf]
    simpa only [v, mul_comm (χ (_ - 1)) (χ (_ - 0))] using hb 1 0 (by simp)
  have hc (t : K) : ∑ a, χ (t - a) * cubic a = v t * Fintype.card K - ∑ s, v s := by
    simp_rw [hf, Finset.mul_sum]
    rw [Finset.sum_comm]
    have he (s : K) : ∑ a, χ (t - a) * (v s * χ (s - a)) =
        (if t = s then v s * (Fintype.card K : ℤ) else 0) - v s := by
      simp_rw [mul_left_comm (χ (t - _)) (v s), ← Finset.mul_sum]
      have ht (a : K) : χ (t - a) = χ (a - t) := quadraticChar_sub_comm hq _ _
      have hu (a : K) : χ (s - a) = χ (a - s) := quadraticChar_sub_comm hq _ _
      simp_rw [ht, hu, hd, mul_sub, mul_ite, mul_zero, mul_one]
    simp_rw [he, Finset.sum_sub_distrib]
    simp
  have hsum : ∑ a : K, cubic a = 0 := by
    simp_rw [hf]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun t _ ↦ ?_
    rw [← Finset.mul_sum]
    exact mul_eq_zero_of_right _ ((Equiv.subLeft t).sum_comp χ |>.trans
      (quadraticChar_sum_zero (ringChar_ne_two_of_card_mod_four hq)))
  have hsq : ∑ a : K, cubic a ^ 2 = ((Fintype.card K : ℤ) - 2) * Fintype.card K - 1 := by
    simp_rw [sq]
    conv_lhs => arg 2; ext a; lhs; rw [hf]
    simp_rw [Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, hc, mul_sub, ← mul_assoc, ← sq, Finset.sum_sub_distrib,
      ← Finset.sum_mul, hvs, hv]
    ring
  rw [puncture, h₀, h₁] at hsum hsq
  constructor <;> linarith

end Moments

section Traces

variable (k : Type u) [Field k] [Finite k] (l : ℕ) [Fact l.Prime] [Fact (ringChar k ≠ l)]
  {n : ℕ}

local notation "K" => FiniteField.galoisExtension k n
local notation "P" => (legendreBase k ↘ Spec (CommRingCat.of k))

-- Square the local Frobenius before taking its trace.
private def traceSq (n : ℕ) (y : (P).fieldPoints (FiniteField.galoisExtension k n)) :=
  let x := WeilSheaf.finitePointOfFieldPoint y
  LinearMap.trace (PadicAlgCl l) _
    ((((legendreSheaf k l).stalk x).frobeniusEnd ^ (n / (P).degreeOver x.val)) ^ 2)

omit [Finite k] in
private lemma sum_coords [Fintype K] [DecidableEq K] {E : Type*} [AddCommMonoid E]
    (f : (P).fieldPoints K → E) (g : K → E)
    (h : ∀ a h₀ h₁, f (point k a h₀ h₁) = g a) :
    ∑ᶠ y, f y = ∑ a ∈ good K, g a := by
  classical
  rw [← finsum_comp_equiv (puncturedAffineLinePointsEquiv k (punctures k) K).symm,
    finsum_eq_sum_of_fintype, Finset.sum_subtype _ (p := fun x ↦
      ∀ s ∈ punctures k, x ≠ algebraMap k K s) (by simp [good, punctures, and_comm])]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have ha : a.val ≠ 0 ∧ a.val ≠ 1 := by simpa [punctures] using a.property
  exact h _ ha.1 ha.2

variable [Fact (ringChar k ≠ 2)]

private lemma rational_traces [Fintype K] [DecidableEq K] (hn : n ≠ 0)
    (a : K) (h₀ : a ≠ 0) (h₁ : a ≠ 1) :
    (legendreSheaf k l).traceFunction n (point k a h₀ h₁) = -(cubic a : PadicAlgCl l) ∧
    traceSq k l n (point k a h₀ h₁) =
      (cubic a : PadicAlgCl l) ^ 2 - 2 * (Fintype.card K : PadicAlgCl l) := by
  have : Fact (ringChar K ≠ 2) := ⟨by rw [← Algebra.ringChar_eq k K]; exact Fact.out⟩
  have : Fact (ringChar K ≠ l) := ⟨by rw [← Algebra.ringChar_eq k K]; exact Fact.out⟩
  let x := parameterPoint a h₀ h₁
  let M := (legendreSheaf K l).stalk x
  have hr : Module.finrank (PadicAlgCl l) M.carrier = 2 := finrank_stalk_legendreSheaf K l x
  have ht : LinearMap.trace (PadicAlgCl l) _ M.frobeniusEnd = -(cubic a : PadicAlgCl l) := by
    rw [← traceFunction_one a h₀ h₁, traceFunction_legendreSheaf, cubic, Int.cast_sum]
  have hc := point_charpoly k l hn a h₀ h₁
  constructor
  · rw [WeilSheaf.traceFunction_eq_trace, ← ht]
    simpa only [pow_one] using LinearMap.trace_pow_eq_of_charpoly_eq hc 1
  · refine (LinearMap.trace_pow_eq_of_charpoly_eq hc 2).trans ?_
    have h := LinearMap.trace_pow_add_two_of_finrank_eq_two hr M.frobeniusEnd 0
    have hd : M.frobeniusEnd.det = (Fintype.card K : PadicAlgCl l) := by
      rw [← Nat.card_eq_fintype_card]
      exact det_frob_legendreSheaf a h₀ h₁
    rw [pow_one, pow_zero, LinearMap.trace_one, hr, ht, hd] at h
    push_cast at h
    exact h.trans (by ring)

private theorem trace_moments (m : ℕ) (hm : 0 < m) :
    (∑ᶠ y, (legendreSheaf k l).traceFunction (2 * m) y) = -2 ∧
    (∑ᶠ y, traceSq k l (2 * m) y) =
      -((Nat.card k : PadicAlgCl l) ^ 4) ^ m + 2 * ((Nat.card k : PadicAlgCl l) ^ 2) ^ m - 3 := by
  classical
  let L := FiniteField.galoisExtension k (2 * m)
  let : Finite L := Module.finite_of_finite k
  let : Fintype L := Fintype.ofFinite L
  have hn : 2 * m ≠ 0 := by omega
  have hc : Fintype.card L = Nat.card k ^ (2 * m) := by
    rw [← Nat.card_eq_fintype_card]
    exact FiniteField.nat_card_galoisExtension k _ hn
  have hq : Nat.card k % 2 = 1 := by
    let := Fintype.ofFinite k
    rw [Nat.card_eq_fintype_card]
    exact FiniteField.odd_card_of_char_ne_two Fact.out
  have hL : Fintype.card L % 4 = 1 := by
    rw [hc, pow_mul, Nat.pow_mod, show Nat.card k ^ 2 % 4 = 1 by
      rw [Nat.pow_mod]
      have h : Nat.card k % 4 = 1 ∨ Nat.card k % 4 = 3 := by omega
      rcases h with h | h <;> rw [h]]
    simp
  obtain ⟨hs, ht⟩ := moments hL
  constructor
  · rw [sum_coords k _ (fun a : L ↦ -(cubic a : PadicAlgCl l))
        (fun a h₀ h₁ ↦ (rational_traces k l hn a h₀ h₁).1),
      Finset.sum_neg_distrib, ← Int.cast_sum, hs]
    norm_num
  · rw [sum_coords k _ (fun a : L ↦
        (cubic a : PadicAlgCl l) ^ 2 - 2 * (Fintype.card L : PadicAlgCl l))
        (fun a h₀ h₁ ↦ (rational_traces k l hn a h₀ h₁).2), Finset.sum_sub_distrib,
      Finset.sum_const, nsmul_eq_mul]
    have ht' := congrArg (Int.cast : ℤ → PadicAlgCl l) ht
    have hc' := congrArg (Int.cast : ℤ → PadicAlgCl l) (good_card («K» := L))
    push_cast at ht' hc'
    rw [ht', hc', hc, Nat.cast_pow]
    ring

end Traces

section Constituents

open WeilSheaf

variable {k : Type u} [Field k] [Finite k] {l : ℕ} [Fact l.Prime] [Fact (ringChar k ≠ l)]
  {A B F : WeilSheaf k l (legendreBase k)}

private lemma trace_line (M : FrobeniusModule.{u} (PadicAlgCl l))
    (h : Module.finrank (PadicAlgCl l) M.carrier = 1) (m : ℕ) :
    LinearMap.trace (PadicAlgCl l) _ (M.frobeniusEnd ^ m) ^ 2 =
    LinearMap.trace (PadicAlgCl l) _ ((M.frobeniusEnd ^ m) ^ 2) := by
  obtain ⟨x, hx⟩ := Multiset.card_eq_one.mp ((LinearMap.card_roots_charpoly
    (M.frobeniusEnd ^ m)).trans h)
  have ht := LinearMap.trace_pow_eq_sum_pow_roots_charpoly (M.frobeniusEnd ^ m) 1
  rw [pow_one, hx, Multiset.map_singleton, Multiset.sum_singleton, pow_one] at ht
  rw [ht, LinearMap.trace_pow_eq_sum_pow_roots_charpoly, hx]
  simp

private lemma trace_of_exact {M N R : FrobeniusModule.{u} (PadicAlgCl l)}
    (f : M.carrier →ₗ[PadicAlgCl l] N.carrier) (g : N.carrier →ₗ[PadicAlgCl l] R.carrier)
    (hf : ∀ z, f (M.frobenius z) = N.frobenius (f z))
    (hg : ∀ z, g (N.frobenius z) = R.frobenius (g z))
    (hi : Function.Injective f) (hs : Function.Surjective g)
    (he : LinearMap.range f = LinearMap.ker g) (m : ℕ) :
    LinearMap.trace (PadicAlgCl l) _ (M.frobeniusEnd ^ m) +
      LinearMap.trace (PadicAlgCl l) _ (R.frobeniusEnd ^ m) =
      LinearMap.trace (PadicAlgCl l) _ (N.frobeniusEnd ^ m) := by
  have hc := FrobeniusModule.charpoly_frobeniusEnd_eq_mul f g hf hg hi hs
    (LinearMap.exact_iff.mpr he.symm)
  rw [LinearMap.trace_pow_eq_sum_pow_roots_charpoly,
    LinearMap.trace_pow_eq_sum_pow_roots_charpoly, LinearMap.trace_pow_eq_sum_pow_roots_charpoly,
    hc, Polynomial.roots_mul (mul_ne_zero M.frobeniusEnd.charpoly_monic.ne_zero
      R.frobeniusEnd.charpoly_monic.ne_zero), Multiset.map_add, Multiset.sum_add]

private lemma trace_exact {X : Scheme.{u}} [X.Over (Spec (.of k))]
    [LocallyOfFiniteType (X ↘ Spec (.of k))] {S : ShortComplex (WeilSheaf k l X)}
    (h : S.ShortExact) (x : X.finitePoints) (m : ℕ) :
    LinearMap.trace (PadicAlgCl l) _ ((S.X₁.stalk x).frobeniusEnd ^ m) +
      LinearMap.trace (PadicAlgCl l) _ ((S.X₃.stalk x).frobeniusEnd ^ m) =
      LinearMap.trace (PadicAlgCl l) _ ((S.X₂.stalk x).frobeniusEnd ^ m) := by
  let p := X ↘ Spec (.of k)
  let s := p.geometricFiberPointOfFinitePoint x
  let d := p.degreeOver x.val
  have hs := p.geometricFiberPointOfFinitePoint_comp_geometricGaloisFrobenius_pow x
  have := h.mono_f
  have := h.epi_g
  exact trace_of_exact (M := S.X₁.stalkAt s d hs) (N := S.X₂.stalkAt s d hs)
    (R := S.X₃.stalkAt s d hs) (stalkAtMap s d hs S.f) (stalkAtMap s d hs S.g)
    (stalkAtMap_frobenius s d hs S.f) (stalkAtMap_frobenius s d hs S.g)
    (injective_stalkAtMap s d hs S.f) (surjective_stalkAtMap s d hs S.g)
    (range_stalkAtMap_eq_ker h.exact s d hs) m

private lemma trace_curve (hF : F.IsLisse) {n : ℕ} (hn : n ≠ 0) :
    ∑ᶠ y, F.traceFunction n y =
      LinearMap.trace (PadicAlgCl l) _ ((F.compactlySupportedCohomology 2).frobeniusEnd ^ n) -
      LinearMap.trace (PadicAlgCl l) _ ((F.compactlySupportedCohomology 1).frobeniusEnd ^ n) := by
  have h := WeilComplex.sum_trace_compactlySupportedCohomology_eq_sum_traceFunction
    (WeilSheaf.toComplex.obj F) hn
  change (∑ᶠ i : ℤ, (i.negOnePow : ℤ) • LinearMap.trace (PadicAlgCl l) _
    ((F.compactlySupportedCohomology i).frobeniusEnd ^ n)) = _ at h
  simp_rw [WeilComplex.traceFunction_toComplex] at h
  rw [← h, finsum_eq_sum_of_support_subset _ (s := {1, 2})]
  · simp [sub_eq_neg_add]
  intro i hi
  by_contra h
  have := F.subsingleton_compactlySupportedCohomology_of_notMem hF h
  exact hi (by simp only [LinearMap.trace_eq_zero_of_subsingleton, smul_zero])

private lemma no_weight_four {ι : PadicAlgCl l →+* ℂ}
    (hw : F.IsPunctuallyPureOfWeight ι (1 + 1)) :
    (Nat.card k : PadicAlgCl l) ^ 4 ∉ squares (F.compactlySupportedCohomology 1) := by
  intro h
  obtain ⟨a, ha, hq⟩ := Multiset.mem_map.mp h
  have he := (Module.End.hasEigenvalue_iff_isRoot_charpoly _ _).mpr
    (Polynomial.isRoot_of_mem_roots ha)
  have ht := (isMixedOfWeightsAtMost_toComplex_of_isPunctuallyPureOfWeight hw
    ).hasWeightsAtMostOver_compactlySupportedCohomology 1 a he
  have hn := congrArg (fun z ↦ ‖ι z‖) hq
  simp only [map_pow, map_natCast, norm_pow, Complex.norm_natCast] at hn
  have hq' : 1 < (Nat.card k : ℝ) := by exact_mod_cast Finite.one_lt_card
  have hlt : ‖ι a‖ < (Nat.card k : ℝ) ^ 2 := by
    refine lt_of_le_of_lt ht ?_
    rw [← Real.rpow_natCast]
    exact Real.rpow_lt_rpow_of_exponent_lt hq' (by norm_num)
  have hh := pow_lt_pow_left₀ hlt (norm_nonneg _) (by decide : (2 : ℕ) ≠ 0)
  rw [← pow_mul, hn] at hh
  exact lt_irrefl _ hh

end Constituents

section Obstruction

open WeilSheaf

variable {k : Type u} [Field k] [Finite k] {l : ℕ} [Fact l.Prime] [Fact (ringChar k ≠ l)]
  {A B : WeilSheaf k l (legendreBase k)}

private lemma obstruction (hA : A.IsLisse) (hB : B.IsLisse)
    {ι : PadicAlgCl l →+* ℂ} (hw : A.IsPunctuallyPureOfWeight ι (1 + 1))
    (hw' : B.IsPunctuallyPureOfWeight ι (1 + 1))
    (h : ∀ m : ℕ, 0 < m →
      (∑ᶠ y, A.traceFunction (2 * m) y) + (∑ᶠ y, B.traceFunction (2 * m) y) =
        -((Nat.card k : PadicAlgCl l) ^ 4) ^ m + 2 * ((Nat.card k : PadicAlgCl l) ^ 2) ^ m - 3) :
    False := by
  classical
  let q : PadicAlgCl l := Nat.card k
  let H (G : WeilSheaf k l (legendreBase k)) (i : ℤ) :=
    squares (G.compactlySupportedCohomology i)
  -- Move the negative terms across the trace identity and compare power sums.
  let S := H A 2 + H B 2 + {q ^ 4, 1, 1, 1}
  let T := H A 1 + H B 1 + {q ^ 2, q ^ 2}
  have hp (m : ℕ) (hm : 0 < m) : powers S m = powers T m := by
    have hm' : 2 * m ≠ 0 := by omega
    have hh := h m hm
    rw [trace_curve hA hm', trace_curve hB hm'] at hh
    have hplus (U V : Multiset (PadicAlgCl l)) :
        powers (U + V) m = powers U m + powers V m := by
      simp only [powers, Multiset.map_add, Multiset.sum_add]
    simp only [S, T, H, hplus, powers_squares]
    simp [powers, q]
    linear_combination hh
  have hq : q ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have he := count_eq_of_powers hp (pow_ne_zero 4 hq)
  have hs : q ^ 4 ∈ S := by simp [S]
  have ht := Multiset.count_pos.mp ((Multiset.count_pos.mpr hs).trans_eq he)
  have hne : q ^ 4 ≠ q ^ 2 := by
    intro e
    unfold q at e
    have he : Nat.card k ^ 4 = Nat.card k ^ 2 := by exact_mod_cast e
    exact (Nat.pow_lt_pow_right Finite.one_lt_card (by decide : 2 < 4)).ne he.symm
  have ha : q ^ 4 ∉ H A 1 := no_weight_four hw
  have hb : q ^ 4 ∉ H B 1 := no_weight_four hw'
  simp [T, ha, hb, hne] at ht

variable [Fact (ringChar k ≠ 2)]

private lemma exact_cokernel {C : Type*} [Category* C] [Abelian C] {X Y Z : C}
    (f : X ⟶ Y) [Mono f] (g : Y ⟶ Z) [Epi g] (w : f ≫ g = 0)
    (hp : IsColimit (CokernelCofork.ofπ g w)) : (ShortComplex.mk f g w).ShortExact :=
  ShortComplex.ShortExact.mk' (ShortComplex.exact_of_g_is_cokernel _ hp)
    inferInstance inferInstance

private theorem no_line (hA : A.IsLisse) (f : A ⟶ legendreSheaf k l) [Mono f]
    (hr : ∀ x, Module.finrank (PadicAlgCl l) (A.stalk x).carrier = 1) : False := by
  let B := cokernel f
  let S := ShortComplex.mk f (cokernel.π f) (cokernel.condition f)
  have hS : S.ShortExact :=
    exact_cokernel f (cokernel.π f) (cokernel.condition f) (cokernelIsCokernel f)
  have hB : B.IsLisse := (hA.kernel_cokernel (isLisse_legendreSheaf k l) f).2
  have hr' (x : (legendreBase k).finitePoints) :
      Module.finrank (PadicAlgCl l) (B.stalk x).carrier = 1 := by
    have h := stalkRank_add (fun _ : Fin 1 ↦
      (legendreBase k ↘ Spec (.of k)).geometricFiberPointOfFinitePoint x) f
    simp only [stalkRank, Fin.sum_univ_one] at h
    have he : Module.finrank (PadicAlgCl l) ((legendreSheaf k l).stalk x).carrier =
        Module.finrank (PadicAlgCl l) (A.stalk x).carrier +
        Module.finrank (PadicAlgCl l) (B.stalk x).carrier := h
    rw [finrank_stalk_legendreSheaf, hr] at he
    omega
  obtain ⟨ι⟩ := PadicAlgCl.nonempty_ringHom_complex l
  have hw := isPunctuallyPureOfWeight_legendreSheaf k l ι
  have ha := hw.of_mono f
  have hb : B.IsPunctuallyPureOfWeight ι 1 := hw.of_epi (cokernel.π f)
  apply obstruction (hA.tensorObj hA) (hB.tensorObj hB)
    (ha.tensorObj hA ha) (hb.tensorObj hB hb)
  intro m hm
  let : Finite (FiniteField.galoisExtension k (2 * m)) := Module.finite_of_finite k
  refine Eq.trans ?_ (trace_moments k l m hm).2
  rw [← finsum_add_distrib (Set.toFinite _) (Set.toFinite _)]
  refine finsum_congr fun y ↦ ?_
  let x := finitePointOfFieldPoint y
  let d := 2 * m / (legendreBase k ↘ Spec (.of k)).degreeOver x.val
  rw [traceFunction_tensorObj, traceFunction_tensorObj, ← sq, ← sq,
    traceFunction_eq_trace, traceFunction_eq_trace, trace_line _ (hr x), trace_line _ (hr' x)]
  have he := trace_exact hS x (d * 2)
  rw [pow_mul, pow_mul, pow_mul] at he
  exact he

end Obstruction

section Descent

open ProEtale Endofunctor

variable (k K : Type u) [Field k] [Field K] [Algebra k K] [Finite k] [Finite K]
  (l : ℕ) [Fact l.Prime] [Fact (ringChar k ≠ l)] [Fact (ringChar K ≠ l)]

local notation "L" => legendreSheaf k l
local notation "L'" => legendreSheaf K l

-- Frobenius stability gives P a Weil structure over K. The transport equivalence
-- reflects isomorphisms, so it suffices to test the resulting inclusion over K.
private lemma descent (P : Subobject (L).obj.carrier)
    (hP : IsIrreducibleAdicLocalSystem (Subobject.underlying.obj P))
    (hs : (⇑(L).frobeniusTwist)^[Module.finrank k K] P = P)
    (h : ∀ (G : WeilSheaf K l (legendreBase K)) (i : G ⟶ L'), Mono i →
      G.IsGeometricallyIrreducible → IsIso i.hom.hom.f) :
    (L).IsGeometricallyIrreducible := by
  let r := Module.finrank k K
  let θ := Scheme.Hom.geometricFiberBaseChangeIso (baseMap_pullback k K)
  have hθ := Scheme.Hom.geometricFiberBaseChangeIso_hom_comp_geometricGaloisFrobenius
    (baseMap_pullback k K) r Module.natCard_eq_pow_finrank
  let T := IsoAlgebra.mapOfNatIso (ProEtaleWeilSheaf.transportCommIso (l := l) θ r hθ)
  let E := adicLowerStarEquivalence l θ
  have hi := hP.adicLowerStar_of_iso θ
  let G : WeilSheaf K l (legendreBase K) :=
    ⟨T.obj ((L).stableIsoAlgebra P hs), hi.1.isAdicConstructibleSheaf⟩
  have hm : (ProEtaleWeilSheaf.powFunctor k l (legendreBase k) r).obj (L).obj =
      (L).powIsoAlgebra r := by
    unfold WeilSheaf.powIsoAlgebra
    rw [WeilSheaf.frobeniusPowIso_eq]
    rfl
  let u : (L).stableIsoAlgebra P hs ⟶
      (ProEtaleWeilSheaf.powFunctor k l (legendreBase k) r).obj (L).obj :=
    (L).stableIsoAlgebraι P hs ≫ eqToHom hm.symm
  have hu : u.hom.f = P.arrow := by
    have hu' : (eqToHom hm.symm).hom.f = 𝟙 (L).obj.carrier := by
      change (IsoAlgebra.forget _).map (eqToHom hm.symm) = _
      rw [eqToHom_map]
      rfl
    change P.arrow ≫ (eqToHom hm.symm).hom.f = P.arrow
    rw [hu']
    exact Category.comp_id _
  let j : G ⟶ (WeilSheaf.transport θ r hθ).obj (L) := ObjectProperty.homMk (T.map u)
  have hj : j.hom.hom.f = E.functor.map P.arrow :=
    congrArg E.functor.map hu
  have hjm : Mono j.hom.hom.f := hj.symm ▸ inferInstanceAs (Mono (E.functor.map P.arrow))
  have : Mono j := (WeilSheaf.carrierFunctor K l _).mono_of_mono_map hjm
  obtain ⟨e⟩ := transport_legendre k K l
  have hi' := h G (j ≫ e.inv) inferInstance hi
  have : IsIso j.hom.hom.f := by
    have : IsIso ((WeilSheaf.carrierFunctor K l _).map (j ≫ e.inv)) := hi'
    rw [Functor.map_comp] at this
    let R := WeilSheaf.carrierFunctor K l (legendreBase K)
    have : IsIso (R.map e.inv) := R.map_isIso e.inv
    exact IsIso.of_isIso_comp_right (R.map j) (R.map e.inv)
  have : IsIso (E.functor.map P.arrow) := hj ▸ this
  have : IsIso P.arrow := isIso_of_reflects_iso _ E.functor
  exact hP.of_iso (asIso P.arrow)

end Descent

section Results

open ProEtale

variable (k₀ : Type u) [Field k₀] [Finite k₀] [Fact (ringChar k₀ ≠ 2)]
  (l : ℕ) [Fact l.Prime] [Fact (ringChar k₀ ≠ l)]

local notation "L" => legendreSheaf k₀ l
local notation "p₀" => (legendreBase k₀ ↘ Spec (CommRingCat.of k₀))

private def minusOne : (legendreBase k₀).finitePoints :=
  parameterPoint (-1 : k₀) (neg_ne_zero.mpr one_ne_zero) (fun h ↦
    Ring.two_ne_zero (Fact.out : ringChar k₀ ≠ 2)
      (by rw [← one_add_one_eq_two, ← neg_eq_iff_add_eq_zero]; exact h))

private lemma irreducible_base : IrreducibleSpace (p₀).geometricFiber := by
  let := Fintype.ofFinite k₀
  exact (NecklaceMC.puncturedDatum _ _ (isLisse_legendreSheaf k₀ 2)).irreducibleSpace_geometricFiber

private theorem full_constituent (G : WeilSheaf k₀ l (legendreBase k₀)) (i : G ⟶ L)
    (hi : Mono i) (hG : G.IsGeometricallyIrreducible) : IsIso i.hom.hom.f := by
  have := irreducible_base k₀
  have : Mono i.hom.hom.f := (WeilSheaf.carrierFunctor k₀ l _).map_mono i
  have hF : IsAdicLisseSheaf (L).obj.carrier := isLisse_legendreSheaf k₀ l
  by_contra hn
  refine no_line hG.1 i fun x ↦ ?_
  let s := (p₀).geometricFiberPointOfFinitePoint x
  have hle := finrank_geometricStalkFunctor_le_of_mono (A := G.obj.carrier) hF i.hom.hom.f s
  have hr : Module.finrank (PadicAlgCl l) ((WeilCoefficients.toModuleCat l).obj
      ((geometricStalkFunctor l s).obj (L).obj.carrier)) = 2 :=
    finrank_stalkObj_legendreSheaf (l := l) s
  have hne := mt (hG.1.isZero_iff_finrank_geometricStalkFunctor_eq_zero s).mpr hG.2.1
  have hlt := mt (hG.1.isIso_of_mono_of_finrank_eq hF i.hom.hom.f s) hn
  change Module.finrank (PadicAlgCl l) ((WeilCoefficients.toModuleCat l).obj
    ((geometricStalkFunctor l s).obj G.obj.carrier)) = 1
  omega

/-- The Legendre local system is geometrically irreducible in odd characteristic. -/
theorem isGeometricallyIrreducible_legendreSheaf : (L).IsGeometricallyIrreducible := by
  have := irreducible_base k₀
  let p := p₀
  have : Smooth p.geometricFiberToAlgebraicClosure :=
    MorphismProperty.of_isPullback (P := @Smooth) (IsPullback.of_hasPullback _ _)
      (SmoothOfRelativeDimension.smooth 1 (p₀))
  have := IsRegular.of_smooth p.geometricFiberToAlgebraicClosure
  have : CompactSpace p.geometricFiber := inferInstanceAs (CompactSpace (p₀).geometricFiber)
  have hF := isLisse_legendreSheaf k₀ l
  have hn : ¬ IsZero (L) := by
    intro hz
    let s := p.geometricFiberPointOfFinitePoint (minusOne k₀)
    have h : IsAdicLisseSheaf (L).obj.carrier := hF
    have h₀ := (h.isZero_iff_finrank_geometricStalkFunctor_eq_zero s).mp
      (WeilSheaf.isZero_iff_isZero_carrier.mp hz)
    exact absurd (h₀.symm.trans (finrank_stalkObj_legendreSheaf (l := l) s)) (by decide)
  obtain ⟨P, hP, n, hn, hs⟩ :=
    (L).exists_isIrreducibleAdicLocalSystem_frobeniusTwist_iterate_eq hF hn
  let K := FiniteField.galoisExtension k₀ n
  let : Finite K := Module.finite_of_finite k₀
  have : Fact (ringChar K ≠ 2) := ⟨by rw [← Algebra.ringChar_eq k₀ K]; exact Fact.out⟩
  have : Fact (ringChar K ≠ l) := ⟨by rw [← Algebra.ringChar_eq k₀ K]; exact Fact.out⟩
  exact descent k₀ K l P hP (by rwa [FiniteField.finrank_galoisExtension k₀ n hn.ne'])
    (full_constituent K l)

/-- Every Mellin twist of the Legendre sheaf has zero geometric coinvariants. -/
theorem subsingleton_geometricCoinvariants_mellinLegendreSheaf_unconditional
    (η : MulChar k₀ (PadicAlgCl l)) :
    Subsingleton ((mellinLegendreSheaf k₀ l η).geometricCoinvariants
      (isLisse_mellinLegendreSheaf k₀ l η)).carrier :=
  subsingleton_geometricCoinvariants_mellinLegendreSheaf k₀ η
    (isGeometricallyIrreducible_legendreSheaf k₀ l)

/-- The compactly supported Euler characteristic of the Legendre sheaf is -2. -/
theorem eulerChar_legendreSheaf : compactlySupportedEulerChar (L) = -2 := by
  have := irreducible_base k₀
  have hi := isGeometricallyIrreducible_legendreSheaf k₀ l
  have hc :=
    NecklaceMC.subsingleton_geometricCoinvariants_of_geometricallyIrreducible_of_two_le_finrank
      hi (finrank_stalk_legendreSheaf k₀ l (minusOne k₀)).ge
  have := subsingleton_compactlySupportedCohomology_two_of_subsingleton_coinvariants hi.1 hc
  have hr := rank_two_of_even_traces ((L).compactlySupportedCohomology 1) fun m hm ↦ by
    have h := (trace_moments k₀ l m hm).1
    rw [sum_traceFunction_eq_neg_trace_h1 hi.1 hc (by omega), neg_inj] at h
    exact h
  rw [compactlySupportedEulerChar_curve hi.1, Module.finrank_zero_of_subsingleton, hr]
  norm_num

end Results

/-- It suffices to compute the Euler characteristic of the twists at coefficient prime two. -/
theorem mellinUniformBound_of_eulerChar_mellinLegendreSheaf_two
    (he : ∀ (p : ℕ) [Fact p.Prime] (_ : p % 4 = 1) [Fact (ringChar (ZMod p) ≠ 2)]
      (η : MulChar (ZMod p) (PadicAlgCl 2)),
      compactlySupportedEulerChar (mellinLegendreSheaf (ZMod p) 2 η) = -2) :
    Quartet.MellinUniformBound :=
  mellinUniformBound_of_legendre_irred_and_eulerChar
    (fun p _ _ _ ↦ isGeometricallyIrreducible_legendreSheaf (ZMod p) 2) he

end Paley.Arithmetic.LegendreIrred
