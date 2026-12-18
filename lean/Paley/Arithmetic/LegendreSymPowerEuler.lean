/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.GeneralKummerAndMellinSheaf
public import Paley.Arithmetic.LegendreSymPower
import all Paley.Arithmetic.MellinModTwoEuler

/-!
# Euler characteristics of the symmetric powers of the Legendre sheaf

Over a field of size `Q`, replace every nonzero quadratic character value by one.
The Legendre trace becomes `-(Q - 3)`, and the determinant stays `Q`. Each nonsquare
radicand contributes two to the increase in the corresponding character sum.
We count points on the complement of a quadratic cover to get an integral recurrence
and use Frobenius orbits to prove divisibility at multiples of powers of two.

The symmetric trace recurrence carries both properties from moments to symmetric
powers. At exponent zero the resulting trace is `symTrace 2 1 k = k + 1`.
A factor `(1 - a)^(j + 1)` in the cover excludes the puncture even in degree zero.
Taking `j = 1` gives the ordinary sum and `j = 0` gives the quadratic twist.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry WeilSheaf

namespace Paley.Arithmetic.LegendreSymEuler

open TameCurveBound QuadraticKummer MellinSheaf LegendreSheaf LegendreSymPower
open MellinModTwoEuler

local notation "E" => PadicAlgCl 2

section LocalTrace

open Scheme.Hom

variable (k : Type u) [Field k] [Finite k] [Fact (ringChar k ≠ 2)]

local notation "L" n:max => FiniteField.galoisExtension k n
local notation "Y" k:max => legendreBase k
local notation:max "B" k:max => Spec (CommRingCat.of k)

private theorem det_legendre {n : ℕ} (hn : n ≠ 0) [Finite (L n)]
    (a : L n) (ha : ∀ s ∈ punctures k, a ≠ algebraMap k (L n) s) :
    let y := (puncturedAffineLinePointsEquiv k (punctures k) (L n)).symm ⟨a, ha⟩
    let x := finitePointOfFieldPoint y
    let r := n / (Y k ↘ B k).degreeOver x.val
    LinearMap.det (((legendreSheaf k 2).stalk x).frobeniusEnd ^ r) = (Nat.card (L n) : E) := by
  dsimp only
  have : Fact (ringChar (L n) ≠ 2) := ⟨by rw [← Algebra.ringChar_eq k (L n)]; exact Fact.out⟩
  have h₀ : a ≠ 0 := by simpa using ha 0 (by simp [punctures])
  have h₁ : a ≠ 1 := by simpa using ha 1 (by simp [punctures])
  let x' := parameterPoint a h₀ h₁
  let y := (puncturedAffineLinePointsEquiv k (punctures k) (L n)).symm ⟨a, ha⟩
  let x := finitePointOfFieldPoint y
  let F := legendreSheaf k 2
  have hc := FiniteField.nat_card_galoisExtension k n hn
  have hθ := geometricFiberBaseChangeIso_hom_comp_geometricGaloisFrobenius
    (base_square k (L n)) n hc
  let θ := geometricFiberBaseChangeIso (base_square k (L n))
  let Θ := specAlgHomAlgebraicClosureIso (algebraicClosureAlgEquiv k (L n)).symm.toAlgHom
  let f := Y k ↘ B k
  let g := Y (L n) ↘ B (L n)
  let s' := g.geometricFiberPointOfFinitePoint x'
  let s := Θ.inv ≫ s' ≫ θ.inv
  have hsq : Θ.hom ≫ s = s' ≫ θ.inv := Iso.hom_inv_id_assoc _ _
  have hs' := geometricFiberPointOfFinitePoint_comp_geometricGaloisFrobenius_pow g x'
  have hs := comp_geometricGaloisFrobenius_pow_mul_of_comp_eq _
    (symm_hom_comp_geometricGaloisFrobenius_pow hθ)
    (FiniteField.finrank_galoisExtension k n hn).symm
    (algebraicClosureAlgEquiv k (L n)).symm.toAlgHom hsq.symm hs'
  have hΘ := specGeometricFrobenius_pow_hom_comp_spec_map_algHom
    (algebraicClosureAlgEquiv k (L n)).symm.toAlgHom (g.degreeOver x'.val)
  rw [FiniteField.finrank_galoisExtension k n hn] at hΘ
  obtain ⟨e⟩ := nonempty_equiv_stalkAt_transport hθ (Nat.one_le_iff_ne_zero.mpr hn)
    F _ hsq hΘ hs' hs
  have hb₀ := geometricFiberPointOfFinitePoint_comp_geometricFiberProj_base f x
  have hb : (f.geometricFiberPointOfFinitePoint x ≫ f.geometricFiberProj).base
      (IsLocalRing.closedPoint _) = (s ≫ f.geometricFiberProj).base
        (IsLocalRing.closedPoint _) := by
    have hp : θ.inv ≫ f.geometricFiberProj = g.geometricFiberProj ≫ changeBase k (L n) :=
      geometricFiberBaseChangeInv_comp_geometricFiberProj (base_square k (L n))
    rw [hb₀, point_image k a ha h₀ h₁, show s = Θ.inv ≫ s' ≫ θ.inv from rfl,
      Category.assoc, Category.assoc, hp, ← Category.assoc s']
    exact congrArg (changeBase k (L n)).base
      ((geometricFiberPointOfFinitePoint_comp_geometricFiberProj_base g x').symm.trans
        (congrArg (s' ≫ g.geometricFiberProj).base
          (Subsingleton.elim _ (Θ.inv (IsLocalRing.closedPoint _)))))
  have hd : g.degreeOver x'.val = 1 := degree_parameterPoint _ _ _
  have hdvd : f.degreeOver x.val ∣ n * g.degreeOver x'.val := by
    rw [hd, mul_one]
    exact degreeOver_finitePointOfFieldPoint_dvd y
  have hp := F.charpoly_frobeniusEnd_stalkAt_of_dvd _ _ hb (hb₀ ▸ x.property) hdvd
    (geometricFiberPointOfFinitePoint_comp_geometricGaloisFrobenius_pow f x) hs
  obtain ⟨i⟩ := legendre_transport k (L n) n hc
  obtain ⟨j⟩ := nonempty_equiv_stalk_of_iso i x'
  have he := j.charpoly_frobeniusEnd.symm.trans (e.charpoly_frobeniusEnd.trans hp)
  rw [hd, mul_one] at he
  rw [← det_frob_legendreSheaf (l := 2) a h₀ h₁, LinearMap.det_eq_sign_charpoly_coeff,
    LinearMap.det_eq_sign_charpoly_coeff, finrank_stalk_legendreSheaf,
    finrank_stalk_legendreSheaf]
  exact congrArg (fun p : Polynomial E ↦ (-1) ^ 2 * p.coeff 0) he.symm

private def cubic {R : Type*} [CommRing R] (a t : R) : R := t * (t - 1) * (t - a)

private def legSum {K : Type*} [Field K] [Fintype K] [DecidableEq K] (a : K) : ℤ :=
  ∑ t : K, quadraticChar K (cubic a t)

private theorem trace_sym (s : ℕ) {n : ℕ} (hn : n ≠ 0) [Fintype (L n)] [DecidableEq (L n)]
    (a : L n) (ha : ∀ t ∈ punctures k, a ≠ algebraMap k (L n) t) :
    (legendreSymPower k 2 s).traceFunction n
      ((puncturedAffineLinePointsEquiv k (punctures k) (L n)).symm ⟨a, ha⟩) =
      symTrace (-(legSum a : E)) (Fintype.card (L n)) s := by
  rw [legendreSymPower, traceFunction_symPowerSheaf_rankTwo _ s n _
    (finrank_stalk_legendreSheaf k 2 _), trace_legendre k hn, det_legendre k hn,
    Nat.card_eq_fintype_card, legSum, Int.cast_sum]
  rfl

end LocalTrace

section Cover

private def radicand {R : Type*} [CommRing R] {d : ℕ} (j : ℕ) (a : R) (t : Fin d → R) : R :=
  (1 - a) ^ (j + 1) * ∏ i, cubic a (t i)

variable (k : Type u) [Field k] (r j d : ℕ)

private abbrev Coords (d : ℕ) := ULift.{u} (Option (Option (Fin d)))

local notation "B" => Spec (CommRingCat.of k)
local notation "A" => 𝔸(Coords d; B)

private def equation {R : Type*} [CommRing R] (v : Coords.{u} d → R) : R :=
  let z := v ⟨none⟩
  let y := v ⟨some none⟩
  let t := fun i ↦ v ⟨some (some i)⟩
  z * (y ^ 2 - radicand j (z ^ r) t)

private def coverOpen : (A).Opens :=
  (A).basicOpen (equation r j d (AffineSpace.coord B))

private abbrev complement := (coverOpen k r j d).toScheme

private instance : IsAffine (complement k r j d) :=
  (isAffineOpen_top (A)).basicOpen _

private instance : QuasiCompact (complement k r j d ↘ B) :=
  (quasiCompact_iff_compactSpace _).mpr inferInstance

private instance : LocallyOfFiniteType (complement k r j d ↘ B) :=
  inferInstanceAs (LocallyOfFiniteType ((coverOpen k r j d).ι ≫ (A) ↘ B))

private instance : IsSeparated (complement k r j d ↘ B) :=
  inferInstanceAs (IsSeparated ((coverOpen k r j d).ι ≫ (A) ↘ B))

variable (K : Type u) [Field K]

private def coordinates : (Coords.{u} d → K) ≃ K × (Fin d → K) × K where
  toFun v := (v ⟨none⟩, fun i ↦ v ⟨some (some i)⟩, v ⟨some none⟩)
  invFun x
    | ⟨none⟩ => x.1
    | ⟨some none⟩ => x.2.2
    | ⟨some (some i)⟩ => x.2.1 i
  left_inv v := by
    funext i
    rcases i with ⟨_ | _ | i⟩ <;> rfl
  right_inv _ := rfl

private def coverPoints [Algebra k K] :
    (complement k r j d ↘ B).fieldPoints K ≃
      {x : K × (Fin d → K) × K // x.1 ≠ 0 ∧ x.2.2 ^ 2 ≠ radicand j (x.1 ^ r) x.2.1} := by
  refine ((A ↘ B).fieldPointsOpensEquiv (coverOpen k r j d) K).trans
    (((AffineSpace.fieldPointsEquivPi (Coords d) k K).trans (coordinates d K)).subtypeEquiv ?_)
  intro x
  let p := equation r j d (AffineSpace.coord B)
  have h : x.val default ∈ coverOpen k r j d ↔ IsUnit (x.val.appTop p) := by
    rw [← Scheme.Hom.mem_preimage, show coverOpen k r j d = (A).basicOpen p from rfl,
      Scheme.preimage_basicOpen_top]
    refine ⟨fun hx ↦ Scheme.isUnit_of_le_basicOpen ?_, fun hu ↦ ?_⟩
    · intro w _
      rwa [Unique.eq_default w]
    · rw [Scheme.basicOpen_of_isUnit _ hu]
      trivial
  rw [h, ← MulEquiv.isUnit_map (Scheme.ΓSpecIso (.of K)).commRingCatIsoToRingEquiv]
  change IsUnit ((Scheme.ΓSpecIso (.of K)).hom.hom _) ↔ _
  simp only [isUnit_iff_ne_zero, p, equation, radicand, cubic, map_mul, map_sub, map_one,
    map_pow, map_prod, mul_ne_zero_iff, sub_ne_zero]
  rfl

variable [Fintype K] [DecidableEq K]

private def moment (r j d : ℕ) : ℤ :=
  ∑ z : Kˣ, ∑ t : Fin d → K, quadraticChar K (radicand j ((z : K) ^ r) t)

/-- For fixed `z` and `t`, the complement has `Q - 1 - χ(radicand)` choices of `y`.
This also counts tuples on which a cubic vanishes. -/
private theorem cover_count [Algebra k K] (hk : ringChar K ≠ 2) :
    (Nat.card ((complement k r j d ↘ B).fieldPoints K) : ℤ) =
      (Fintype.card K - 1 : ℤ) * Fintype.card K ^ d * (Fintype.card K - 1) -
        moment K r j d := by
  rw [Nat.card_congr (coverPoints k r j d K), Nat.card_eq_fintype_card, ← sum_indicator,
    Fintype.sum_prod_type]
  have h (v : K) : (∑ y : K, if y ^ 2 ≠ v then (1 : ℤ) else 0) =
      Fintype.card K - 1 - quadraticChar K v := by
    have he : (Fintype.card {s : K // s ^ 2 = v} : ℤ) = quadraticChar K v + 1 := by
      simpa only [Set.toFinset_card] using! quadraticChar_card_sqrts hk v
    rw [sum_indicator, Fintype.card_subtype_compl (fun y : K ↦ y ^ 2 = v), Nat.cast_sub
      (Fintype.card_subtype_le _), he]
    ring
  simp only [Fintype.sum_prod_type, ite_and, ← Finset.ite_sum_zero, h]
  rw [sum_units]
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Fintype.card_units, Nat.cast_sub Fintype.one_lt_card.le, Nat.cast_one, moment,
    Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
  ring

end Cover

section Orbits

variable {K : Type u} [Field K] {r j d : ℕ}

private abbrev Nonsquares (K : Type u) [Field K] (r j d : ℕ) :=
  {x : Kˣ × (Fin d → K) // ¬IsSquare (radicand j ((x.1 : K) ^ r) x.2)}

private def value (x : Nonsquares K r j d) : K :=
  radicand j ((x.val.1 : K) ^ r) x.val.2

private def permute (e : K ≃+* K) : Equiv.Perm (Nonsquares K r j d) :=
  ((Units.mapEquiv e.toMulEquiv).toEquiv.prodCongr
    (Equiv.piCongrRight fun _ : Fin d ↦ e.toEquiv)).subtypeEquiv fun x ↦ by
      change (¬IsSquare (radicand j ((x.1 : K) ^ r) x.2)) ↔
        ¬IsSquare (radicand j (e (x.1 : K) ^ r) (fun i ↦ e (x.2 i)))
      rw [show radicand j (e (x.1 : K) ^ r) (fun i ↦ e (x.2 i)) =
          e (radicand j ((x.1 : K) ^ r) x.2) by simp [radicand, cubic, map_prod]]
      exact not_congr ⟨IsSquare.map e, fun h ↦ by simpa using h.map e.symm⟩

private theorem permute_pow (e : K ≃+* K) (x : Nonsquares K r j d) (m : ℕ) :
    (((permute e ^ m) x).val.1 : K) = e^[m] (x.val.1 : K) ∧
      (∀ i, ((permute e ^ m) x).val.2 i = e^[m] (x.val.2 i)) ∧
      value ((permute e ^ m) x) = e^[m] (value x) := by
  have hv (y : Nonsquares K r j d) : value (permute e y) = e (value y) := by
    change radicand j (e (y.val.1 : K) ^ r) (fun i ↦ e (y.val.2 i)) = _
    simp [value, radicand, cubic, map_prod]
  induction m with
  | zero => exact ⟨rfl, fun _ ↦ rfl, rfl⟩
  | succ m ih =>
    rw [pow_succ', Function.iterate_succ']
    refine ⟨congrArg e ih.1, fun i ↦ congrArg e (ih.2.1 i), ?_⟩
    exact (hv _).trans (congrArg e ih.2.2)

open FiniteField in
private theorem nonsquares_dvd [Fintype K] (k : Type u) [Field k] [Fintype k] [Algebra k K]
    (hk : ringChar k ≠ 2) (r j d m b : ℕ)
    (h : Fintype.card K = Fintype.card k ^ (b * 2 ^ (m + 1))) :
    2 ^ (m + 1) ∣ Nat.card (Nonsquares K r j d) := by
  classical
  let e := (frobeniusAlgEquivOfAlgebraic k K).toRingEquiv
  let σ : Equiv.Perm (Nonsquares K r j d) := permute e
  have hs (x : Nonsquares K r j d) (i : ℕ) :
      (((σ ^ i) x).val.1 : K) = (x.val.1 : K) ^ (Fintype.card k ^ i) ∧
        (∀ l, ((σ ^ i) x).val.2 l = x.val.2 l ^ (Fintype.card k ^ i)) ∧
        value ((σ ^ i) x) = value x ^ (Fintype.card k ^ i) := by
    simpa only [e, AlgEquiv.coe_toRingEquiv, coe_frobeniusAlgEquivOfAlgebraic_iterate]
      using permute_pow e x i
  rw [Nat.card_eq_fintype_card]
  apply card_multiple (σ ^ b) m
  · rw [← pow_mul]
    apply Equiv.ext
    intro x
    have hh := hs x (b * 2 ^ (m + 1))
    simp only [← h, pow_card] at hh
    exact Subtype.ext (Prod.ext (Units.ext hh.1) (funext hh.2.1))
  · intro x hx
    rw [← pow_mul] at hx
    let Q := Fintype.card k ^ (b * 2 ^ m)
    have hq : Odd Q := (Nat.odd_iff.mpr (odd_card_of_char_ne_two hk)).pow
    have hc : Fintype.card K = Q ^ 2 := by rw [h, pow_succ, ← mul_assoc, pow_mul]
    have hK : ringChar K ≠ 2 := by rw [← Algebra.ringChar_eq k K]; exact hk
    have hh := (hs x (b * 2 ^ m)).2.2
    rw [hx] at hh
    exact x.property (square_of_fixed hK Q hq hc hh.symm)

end Orbits

section Moments

variable {K : Type u} [Field K] [Fintype K] [DecidableEq K]

private theorem sum_radicand (a : K) (j d e : ℕ) :
    (∑ t : Fin d → K, quadraticChar K (radicand j a t) ^ e) =
      quadraticChar K ((1 - a) ^ (j + 1)) ^ e *
        (∑ t : K, quadraticChar K (cubic a t) ^ e) ^ d := by
  have h := Fintype.prod_sum (fun (_ : Fin d) (t : K) ↦ quadraticChar K (cubic a t) ^ e)
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h
  rw [h, Finset.mul_sum]
  exact Finset.sum_congr rfl fun t _ ↦ by
    rw [radicand, map_mul, mul_pow, map_prod, Finset.prod_pow]

private theorem sum_cubic_sq (a : Kˣ) (ha : a ≠ 1) :
    (∑ t : K, quadraticChar K (cubic (a : K) t) ^ 2) = (Fintype.card K : ℤ) - 3 := by
  have ha' : (a : K) ≠ 1 := fun e ↦ ha (Units.ext e)
  have h (t : K) : quadraticChar K (cubic (a : K) t) ^ 2 =
      1 - (if t = 0 then 1 else 0) - (if t = 1 then 1 else 0) -
        (if t = (a : K) then 1 else 0) := by
    by_cases ht : t = 0
    · simp [ht, cubic, Ne.symm a.ne_zero]
    by_cases hu : t = 1
    · simp [hu, cubic, Ne.symm ha']
    by_cases hv : t = (a : K)
    · simp [hv, cubic, ha']
    rw [quadraticChar_sq_one (by simp [cubic, ht, sub_ne_zero.mpr hu, sub_ne_zero.mpr hv])]
    simp [ht, hu, hv]
  simp_rw [h]
  simp [Finset.sum_sub_distrib]
  ring

private theorem sum_radicand_sq (a : Kˣ) (j d : ℕ) :
    (∑ t : Fin d → K, quadraticChar K (radicand j (a : K) t) ^ 2) =
      ((1 : ℤ) - if a = 1 then 1 else 0) * (Fintype.card K - 3) ^ d := by
  rw [sum_radicand]
  by_cases ha : a = 1
  · simp [ha]
  have h : 1 - (a : K) ≠ 0 := sub_ne_zero.mpr (fun e ↦ ha (Units.ext e.symm))
  rw [quadraticChar_sq_one (pow_ne_zero _ h), sum_cubic_sq a ha, ite_eq_right ha, sub_zero]

/-- Squaring the character removes its sign. Each nonsquare contributes two to the change. -/
private theorem moment_eq (j d : ℕ) {r : ℕ} (hr : r ∣ Fintype.card Kˣ) :
    moment K r j d + 2 * Nat.card (Nonsquares K r j d) =
      ((Fintype.card K : ℤ) - 1 - r) * (Fintype.card K - 3) ^ d := by
  classical
  have h (x : K) : quadraticChar K x + 2 * (if ¬IsSquare x then (1 : ℤ) else 0) =
      quadraticChar K x ^ 2 := by
    by_cases hx : x = 0
    · simp [hx]
    by_cases hs : IsSquare x
    · simp [hs, (quadraticChar_one_iff_isSquare hx).mpr hs]
    · norm_num [hs, quadraticChar_neg_one_iff_not_isSquare.mpr hs]
  rw [Nat.card_eq_fintype_card, ← sum_indicator, Fintype.sum_prod_type,
    Finset.mul_sum, moment, ← Finset.sum_add_distrib]
  simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib, h, ← Units.val_pow_eq_pow_val,
    sum_radicand_sq]
  rw [← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_const, sum_indicator,
    card_kernel hr, Finset.card_univ, nsmul_one, Fintype.card_units,
    Nat.cast_sub Fintype.one_lt_card.le, Nat.cast_one]

end Moments

section Series

variable {f g : ℕ → E}

private theorem series_mul_term (hf : Series integers f) (c x : E)
    (hx : x ≠ 0) (hi : x⁻¹ ∈ integers) :
    Series integers fun n ↦ c * x ^ n * f n := by
  obtain ⟨s, hs, he⟩ := hf
  refine ⟨s.map (fun a ↦ (c * a.1, x * a.2)), ?_, ?_⟩
  · intro b hb
    obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hb
    exact ⟨mul_ne_zero hx (hs a ha).1, by
      rw [mul_inv]
      exact integers.mul_mem hi (hs a ha).2⟩
  · intro n
    dsimp only
    rw [he, ← Multiset.sum_map_mul_left]
    simp only [Multiset.map_map, Function.comp_apply, mul_pow]
    congr 2
    funext a
    ring

private theorem series_mul (hf : Series integers f) (hg : Series integers g) :
    Series integers fun n ↦ f n * g n := by
  obtain ⟨s, hs, he⟩ := hf
  simp_rw [he]
  clear he
  induction s using Multiset.induction_on with
  | empty => simpa using (Series.zero (R := integers))
  | cons a s ih =>
    obtain ⟨hx, hi⟩ := hs a (Multiset.mem_cons_self _ _)
    simp only [Multiset.map_cons, Multiset.sum_cons, add_mul]
    exact (series_mul_term hg _ _ hx hi).add (ih (fun b hb ↦ hs b (Multiset.mem_cons_of_mem hb)))

private theorem series_const (c : E) : Series integers (fun _ ↦ c) := by
  simpa using Series.term (R := integers) c (x := 1) one_ne_zero (by simp)

private theorem series_pow (hf : Series integers f) (d : ℕ) :
    Series integers fun n ↦ (f n) ^ d := by
  induction d with
  | zero => simpa using series_const 1
  | succ d ih =>
    simp_rw [pow_succ]
    exact series_mul ih hf

private theorem series_Q {q : ℕ} (hq : Odd q) : Series integers fun n ↦ (q : E) ^ n := by
  simpa using series_card hq 1 1

end Series

section Interpolation

private def expected (q r : ℕ) (P : E → E → E) (n : ℕ) : E :=
  let Q := (q : E) ^ n
  (Q - 1 - r) * P (Q - 3) Q

private def observed (K : Type u) [Field K] [Fintype K] [DecidableEq K]
    (r j : ℕ) (P : E → E → E) : E :=
  ∑ z : Kˣ,
    let a := (z : K) ^ r
    (quadraticChar K ((1 - a) ^ (j + 1)) : E) * P (legSum a) (Fintype.card K)

private theorem observed_pow (K : Type u) [Field K] [Fintype K] [DecidableEq K]
    (r j d : ℕ) :
    observed K r j (fun S _ ↦ S ^ d) = (moment K r j d : E) := by
  rw [observed, moment, Int.cast_sum]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  have h := sum_radicand ((z : K) ^ r) j d 1
  simp only [pow_one] at h
  rw [h, Int.cast_mul, Int.cast_pow]
  rfl

variable (k : Type u) [Field k] [Fintype k]

local notation "L" n:max => FiniteField.galoisExtension k n
local notation "q" => Fintype.card k

private lemma card_extension {n : ℕ} (hn : n ≠ 0) [Fintype (L n)] :
    Fintype.card (L n) = q ^ n := by
  simpa only [Nat.card_eq_fintype_card] using FiniteField.nat_card_galoisExtension k n hn

/-- Interpolate both the predicted count and the error. Only the error needs to
satisfy the divisibility condition, and only positive degrees are prescribed. -/
private def Interpolates (r j : ℕ) (P : E → E → E) : Prop :=
  Series integers (expected q r P) ∧
    ∃ f : ℕ → E, Series integers f ∧
      (∀ n : ℕ, n ≠ 0 → ∀ [Fintype (L n)] [DecidableEq (L n)],
        f n = observed (L n) r j P - expected q r P n) ∧
      ∀ m b : ℕ, b ≠ 0 → ∃ z : ℤ, f (2 ^ (m + 1) * b) = 2 ^ (m + 1) * (z : E)

variable {k} {r j : ℕ} {P R : E → E → E}

private theorem interpolates_zero : Interpolates k r j (fun _ _ ↦ 0) := by
  refine ⟨?_, _, Series.zero, ?_, ?_⟩
  · convert Series.zero (R := integers) using 1
    funext n
    simp [expected]
  · intros
    simp [observed, expected]
  · exact fun _ _ _ ↦ ⟨0, by simp⟩

private theorem Interpolates.sub (hp : Interpolates k r j P) (hr : Interpolates k r j R) :
    Interpolates k r j (fun S Q ↦ P S Q - R S Q) := by
  obtain ⟨ep, f, hf, ef, df⟩ := hp
  obtain ⟨er, g, hg, eg, dg⟩ := hr
  refine ⟨?_, _, hf.sub hg, ?_, ?_⟩
  · convert ep.sub er using 1
    funext n
    exact mul_sub _ _ _
  · intro n hn _ _
    simp only [ef n hn, eg n hn, observed, expected, mul_sub, Finset.sum_sub_distrib]
    ring
  · intro m b hb
    obtain ⟨x, hx⟩ := df m b hb
    obtain ⟨y, hy⟩ := dg m b hb
    exact ⟨x - y, by simp only [hx, hy, Int.cast_sub, mul_sub]⟩

private theorem Interpolates.neg (hp : Interpolates k r j P) :
    Interpolates k r j (fun S Q ↦ -P S Q) := by
  simpa only [zero_sub] using interpolates_zero.sub hp

variable [Fact (ringChar k ≠ 2)]

private lemma odd_card (k : Type u) [Field k] [Fintype k] [Fact (ringChar k ≠ 2)] :
    Odd (Fintype.card k) :=
  Nat.odd_iff.mpr (FiniteField.odd_card_of_char_ne_two (Fact.out : ringChar k ≠ 2))

private theorem Interpolates.mul_card (hp : Interpolates k r j P) :
    Interpolates k r j (fun S Q ↦ Q * P S Q) := by
  obtain ⟨ep, f, hf, ef, df⟩ := hp
  have hq := series_Q (odd_card k)
  refine ⟨?_, _, series_mul hq hf, ?_, ?_⟩
  · convert series_mul hq ep using 1
    funext n
    exact mul_left_comm _ _ _
  · intro n hn _ _
    rw [ef n hn, mul_sub]
    congr 1
    · unfold observed
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      simp only [card_extension k hn, Nat.cast_pow]
      exact mul_left_comm _ _ _
    · exact mul_left_comm _ _ _
  · intro m b hb
    obtain ⟨z, hz⟩ := df m b hb
    refine ⟨(q : ℤ) ^ (2 ^ (m + 1) * b) * z, ?_⟩
    simp only [hz, Int.cast_mul, Int.cast_pow, Int.cast_natCast]
    exact mul_left_comm _ _ _

variable (k) (η : MulChar k E)

local notation "D" => orderOf η

private theorem interpolates_pow (j d : ℕ) :
    Interpolates k D j (fun S _ ↦ S ^ d) := by
  classical
  have hq := series_Q (odd_card k)
  have h1 := hq.sub (series_const 1)
  have hp : Series integers (expected q D (fun S _ ↦ S ^ d)) :=
    series_mul (h1.sub (series_const D)) (series_pow (hq.sub (series_const 3)) d)
  obtain ⟨f, hf, ef⟩ := count_series k (complement k D j d)
  let g (n : ℕ) := ((q : E) ^ n - 1) * ((q : E) ^ n) ^ d * ((q : E) ^ n - 1) - f n
  have hg : Series integers g := (series_mul (series_mul h1 (series_pow hq d)) h1).sub hf
  have eg {n : ℕ} (hn : n ≠ 0) [Fintype (L n)] [DecidableEq (L n)] :
      g n = (moment (L n) D j d : E) := by
    have hk : ringChar (L n) ≠ 2 := by rw [← Algebra.ringChar_eq k (L n)]; exact Fact.out
    have he := congrArg (Int.cast : ℤ → E) (cover_count k D j d (L n) hk)
    rw [card_extension k hn] at he
    push_cast at he
    unfold g
    rw [ef n hn, Scheme.Hom.pointCount, he, sub_sub_cancel]
  refine ⟨hp, _, hg.sub hp, ?_, ?_⟩
  · intro n hn _ _
    rw [observed_pow, eg hn]
  · intro m b hb
    let n := 2 ^ (m + 1) * b
    have hn : n ≠ 0 := by unfold n; positivity
    have : Finite (L n) := Module.finite_of_finite k
    let := Fintype.ofFinite (L n)
    obtain ⟨z, hz⟩ := nonsquares_dvd k (K := L n) Fact.out D j d m b
      (by rw [card_extension k hn, mul_comm b])
    have ht := congrArg (Int.cast : ℤ → E) (moment_eq (K := L n) j d (degree_dvd k η))
    rw [card_extension k hn, hz] at ht
    push_cast at ht
    refine ⟨-2 * (z : ℤ), ?_⟩
    change g n - ((q : E) ^ n - 1 - D) * ((q : E) ^ n - 3) ^ d = _
    rw [eg hn, ← ht]
    push_cast
    ring

/-- Keep the extra factor `S ^ d` in the induction. Multiplication by the trace
`-S` then just raises the moment degree by one and reverses the sign. -/
private theorem interpolates_sym_mul (j s d : ℕ) :
    Interpolates k D j (fun S Q ↦ S ^ d * symTrace (-S) Q s) := by
  induction s using Nat.twoStepInduction generalizing d with
  | zero => simpa only [symTrace, mul_one] using interpolates_pow k η j d
  | one =>
    convert (interpolates_pow k η j (d + 1)).neg using 1
    funext S Q
    rw [symTrace, pow_succ, mul_neg]
  | more s h₀ h₁ =>
    convert (h₁ (d + 1)).neg.sub (h₀ d).mul_card using 1
    funext S Q
    rw [symTrace, pow_succ]
    ring

private theorem interpolates_sym (j s : ℕ) :
    Interpolates k D j (fun S Q ↦ symTrace (-S) Q s) := by
  simpa only [pow_zero, one_mul] using interpolates_sym_mul k η j s 0

end Interpolation

section Specialization

private theorem symTrace_two (s : ℕ) : symTrace (2 : E) 1 s = s + 1 := by
  simpa [twoSum, one_add_one_eq_two] using symTrace_eq_twoSum (1 : E) 1 s

variable (k : Type u) [Field k] [Finite k] [Fact (ringChar k ≠ 2)]
  (η : MulChar k E)

local notation "L" n:max => FiniteField.galoisExtension k n
local notation "D" => orderOf η

/-- Agreement with the symmetric trace on positive degrees determines the value
at zero. The coefficient of the rank is minus the degree of the power map. -/
private theorem specialize (j s : ℕ) {A : ℕ → E} (hA : Series ⊤ A) {c : ℤ} (hc : A 0 = c)
    (h : ∀ n : ℕ, n ≠ 0 → ∀ [Fintype (L n)] [DecidableEq (L n)],
      A n = observed (L n) D j (fun S Q ↦ symTrace (-S) Q s)) :
    c + (D : ℤ) * (s + 1) = 0 := by
  classical
  let := Fintype.ofFinite k
  obtain ⟨hp, f, hf, ef, df⟩ := interpolates_sym k η j s
  have h₀ := hf.forget.eq_zero (hA.sub hp.forget) (by
    intro n hn
    have : Finite (L n) := Module.finite_of_finite k
    let := Fintype.ofFinite (L n)
    rw [ef n hn, h n hn])
  refine zero_by_congruences hf ?_ df
  rw [h₀, hc, expected]
  simp only [pow_zero, show -((1 : E) - 3) = 2 by norm_num, symTrace_two]
  push_cast
  ring

end Specialization

section Ordinary

variable (k₀ : Type u) [Field k₀] [Finite k₀] [Fact (ringChar k₀ ≠ 2)]

local notation "L" n:max => FiniteField.galoisExtension k₀ n

private theorem sum_on_units (F : WeilSheaf k₀ 2 (legendreBase k₀))
    {n : ℕ} (hn : n ≠ 0) [Fintype (L n)] [DecidableEq (L n)] (f : L n → E) (h₁ : f 1 = 0)
    (hf : ∀ a : L n, ∀ ha : ∀ s ∈ punctures k₀, a ≠ algebraMap k₀ (L n) s,
      F.traceFunction n ((puncturedAffineLinePointsEquiv k₀ (punctures k₀) (L n)).symm
        ⟨a, ha⟩) = f a) :
    altTrace F n = ∑ z : (L n)ˣ, f z := by
  classical
  let e := puncturedAffineLinePointsEquiv k₀ (punctures k₀) (L n)
  rw [altTrace_pos _ hn, ← finsum_comp_equiv e.symm, finsum_eq_sum_of_fintype]
  have he (x : {x : L n // ∀ s ∈ punctures k₀, x ≠ algebraMap k₀ (L n) s}) :
      F.traceFunction n (e.symm x) = f x.val := hf x.val x.property
  simp_rw [he]
  rw [← Finset.sum_subtype
    (Finset.univ.filter (fun x : L n ↦ ∀ s ∈ punctures k₀, x ≠ algebraMap k₀ (L n) s))
    (by simp) f, Finset.sum_filter, ← sum_units]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hx : x = 1
  · simp [hx, h₁]
  simp [punctures, hx]

private theorem ordinary_sum (k : ℕ) {n : ℕ} (hn : n ≠ 0)
    [Fintype (L n)] [DecidableEq (L n)] :
    altTrace (legendreSymPower k₀ 2 k) n =
      observed (L n) 1 1 (fun S Q ↦ symTrace (-S) Q k) := by
  let f (a : L n) := (quadraticChar (L n) ((1 - a) ^ 2) : E) *
    symTrace (-(legSum a : E)) (Fintype.card (L n)) k
  have h : f 1 = 0 := by simp [f]
  rw [sum_on_units k₀ (legendreSymPower k₀ 2 k) hn f h]
  · simp only [observed, pow_one, one_add_one_eq_two, f]
  intro a ha
  have h₁ : a ≠ 1 := by simpa using ha 1 (by simp [punctures])
  unfold f
  rw [trace_sym k₀ k hn, quadraticChar_sq_one' (sub_ne_zero.mpr h₁.symm), Int.cast_one,
    one_mul]

/-- The compactly supported Euler characteristic of every Legendre symmetric power
at the coefficient prime two, including the constant sheaf in degree zero. -/
theorem eulerChar_legendreSymPower_two (k : ℕ) :
    compactlySupportedEulerChar (legendreSymPower k₀ 2 k) = -((k : ℤ) + 1) := by
  have h := specialize k₀ (1 : MulChar k₀ E) 1 k
    (geometric_series (legendreSymPower k₀ 2 k)) (altTrace_zero _) (by
      intro n hn _ _
      rw [orderOf_one, ordinary_sum k₀ k hn])
  simpa using eq_neg_of_add_eq_zero_left h

end Ordinary

open Polynomial Chebyshev in
/-- Geometric irreducibility in positive degree suffices for the Chebyshev sum bound. -/
theorem norm_sum_legendreV_of_symPower_irred (k₀ : Type u) [Field k₀] [Fintype k₀]
    [DecidableEq k₀] [Fact (ringChar k₀ ≠ 2)] (k : ℕ)
    (hk : 1 ≤ k) (hi : (legendreSymPower k₀ 2 k).IsGeometricallyIrreducible) :
    |∑ a ∈ (Finset.univ.erase (0 : k₀)).erase 1, (U ℝ k).eval (legendreV k₀ a / 2)| ≤
      (k + 1 : ℝ) * Real.sqrt (Fintype.card k₀) := by
  have hc := subsingleton_geometricCoinvariants_legendreSymPower k₀ 2 k hk hi
  apply norm_sum_legendreV_of_symPower_cohomology k hc
  have hr := finrank_h1_eq_of_eulerChar (b := 3) (r := k + 1)
    (isLisse_legendreSymPower k₀ 2 k) hc (by decide) (by
      rw [eulerChar_legendreSymPower_two]
      push_cast
      ring)
  simpa using hr.le

section Mellin

variable (k₀ : Type u) [Field k₀] [Finite k₀] [Fact (ringChar k₀ ≠ 2)]

/-- The symmetric power twisted by the character of the parameter and the
quadratic character of its complement. -/
def mellinLegendreSymPower (l : ℕ) [Fact l.Prime] [Fact (ringChar k₀ ≠ l)]
    (η : MulChar k₀ (PadicAlgCl l)) (k : ℕ) : WeilSheaf k₀ l (legendreBase k₀) :=
  (parameterLine k₀ l η).tensorObj
    (KatzMC.kummerTwist (complementMap k₀) (legendreSymPower k₀ l k))
    (isLisse_parameterLine k₀ l η)

variable (η : MulChar k₀ E) (k : ℕ)

local notation "L" n:max => FiniteField.galoisExtension k₀ n
local notation "M" ξ:max => mellinLegendreSymPower k₀ 2 ξ k

private def signedTrace {K : Type u} [Field K] [Fintype K] [DecidableEq K]
    (k : ℕ) (a : K) : E :=
  (quadraticChar K (1 - a) : E) * symTrace (-(legSum a : E)) (Fintype.card K) k

private theorem mellin_sum {n : ℕ} (hn : n ≠ 0) [Fintype (L n)] [DecidableEq (L n)] :
    altTrace (M η) n =
      ∑ z : (L n)ˣ, η (Algebra.norm k₀ (z : L n)) * signedTrace k (z : L n) := by
  refine sum_on_units k₀ (M η) hn (fun a ↦ η (Algebra.norm k₀ a) * signedTrace k a)
    (by simp [signedTrace]) ?_
  intro a ha
  let e := puncturedAffineLinePointsEquiv k₀ (punctures k₀) (L n)
  have hx : (Scheme.ΓSpecIso (.of (L n))).hom.hom
      ((e.symm ⟨a, ha⟩).val.appTop (parameter k₀)) = a :=
    congrArg Subtype.val (e.apply_symm_apply ⟨a, ha⟩)
  rw [mellinLegendreSymPower, traceFunction_tensorObj, KatzMC.traceFunction_kummerTwist,
    parameterLine, traceFunction_upperStar, kummer_value k₀ η hn,
    traceFunction_quadraticKummerPullback _ _ hn, trace_sym k₀ k hn, gmPointsEquiv_val,
    gmPointsEquiv_val, Scheme.Hom.mapFieldPoints_coe, Scheme.Hom.mapFieldPoints_coe,
    Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
    CommRingCat.comp_apply, parameterMap, complementMap, gmOfUnit_coord, gmOfUnit_coord,
    map_sub, map_one, map_sub, map_one, hx, mul_comm]
  rfl

private theorem mellin_average :
    (∑ i ∈ Finset.range (orderOf η), (compactlySupportedEulerChar (M (η ^ i)) +
      ((k : ℤ) + 1))) = 0 := by
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  refine specialize k₀ η 0 k (Series.sum (Finset.range (orderOf η))
    (fun i ↦ altTrace (M (η ^ i))) (fun _ ↦ geometric_series _)) ?_ ?_
  · simp only [altTrace_zero, Int.cast_sum]
  · intro n hn _ _
    simp_rw [mellin_sum k₀ _ k hn]
    rw [← sum_power k₀ η (signedTrace k)]
    simp only [observed, Nat.zero_add, pow_one, signedTrace]

private theorem aut_symTrace (σ : E ≃+* E) (S Q : E) (s : ℕ) :
    σ (symTrace S Q s) = symTrace (σ S) (σ Q) s := by
  induction s using Nat.twoStepInduction with
  | zero => simp [symTrace]
  | one => simp [symTrace]
  | more s h₀ h₁ => rw [symTrace, map_sub, map_mul, map_mul, h₀, h₁, symTrace]

private theorem mellin_conjugate (ξ : MulChar k₀ E) (h : orderOf ξ = orderOf η) :
    compactlySupportedEulerChar (M η) = compactlySupportedEulerChar (M ξ) := by
  classical
  obtain ⟨σ, hσ⟩ := conjugate_chars k₀ η ξ h
  have he := ((geometric_series (M η)).map σ).eq_zero (geometric_series (M ξ)) (by
    intro n hn
    have : Finite (L n) := Module.finite_of_finite k₀
    let := Fintype.ofFinite (L n)
    rw [mellin_sum k₀ η k hn, mellin_sum k₀ ξ k hn]
    simp only [map_sum, map_mul, hσ, signedTrace, aut_symTrace, map_neg, map_intCast,
      map_natCast])
  rw [altTrace_zero, altTrace_zero, map_intCast] at he
  exact Int.cast_injective he

/-- All signed Mellin twists have the same Euler characteristic as the symmetric power. -/
theorem eulerChar_mellinLegendreSymPower_two :
    compactlySupportedEulerChar (mellinLegendreSymPower k₀ 2 η k) = -((k : ℤ) + 1) := by
  classical
  let D (ξ : MulChar k₀ E) := compactlySupportedEulerChar (M ξ) + ((k : ℤ) + 1)
  suffices D η = 0 from eq_neg_of_add_eq_zero_left this
  have hw : WellFounded (fun a b : MulChar k₀ E ↦ orderOf a < orderOf b) :=
    (measure orderOf).wf
  induction η using hw.induction with
  | h η ih =>
    let s := Finset.range (orderOf η)
    let t := s.filter fun i ↦ orderOf (η ^ i) = orderOf η
    have ht : t.Nonempty := by
      refine ⟨1 % orderOf η, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
        (Nat.mod_lt _ η.orderOf_pos), ?_⟩⟩
      rw [pow_mod_orderOf, pow_one]
    have he : (t.card : ℤ) * D η = 0 := by
      calc
        _ = ∑ _i ∈ t, D η := by rw [Finset.sum_const, nsmul_eq_mul]
        _ = ∑ i ∈ t, D (η ^ i) := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          unfold D
          rw [mellin_conjugate k₀ η k _ (Finset.mem_filter.mp hi).2]
        _ = ∑ i ∈ s, D (η ^ i) := by
          apply Finset.sum_subset (Finset.filter_subset _ _)
          intro i hi hni
          have hne : orderOf (η ^ i) ≠ orderOf η :=
            fun e ↦ hni (Finset.mem_filter.mpr ⟨hi, e⟩)
          exact ih (η ^ i) (lt_of_le_of_ne
            (Nat.le_of_dvd η.orderOf_pos (orderOf_pow_dvd i)) hne)
        _ = 0 := mellin_average k₀ η k
    exact (mul_eq_zero.mp he).resolve_left (Int.natCast_ne_zero.mpr ht.card_pos.ne')

end Mellin

end Paley.Arithmetic.LegendreSymEuler
