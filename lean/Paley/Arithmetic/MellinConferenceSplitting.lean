/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.MellinConferencePunctual
import all Paley.Arithmetic.MellinPhaseAndMixed
import all Paley.Arithmetic.NecklaceLocalFourier
import all Paley.Arithmetic.NecklaceTwistedOrigin
import all Paley.Arithmetic.NecklaceKatzSealing
import all Paley.Arithmetic.MellinModTwoEuler
import all Paley.Arithmetic.FourierGeometricIrred
import WeilConjectures.WeilSheaf.ExtensionByZeroAdjunction
import WeilConjectures.WeilSheaf.StalkExtensionByZero
import WeilConjectures.DeligneLaumon.AffineLine.CurvePunctualPart
import Mathlib.Tactic

/-!
Rank tests on a splitting field

Once every coordinate over a given closed point is defined over the same
field, extending by a multiple of the characteristic kills the additive
phase. Even degrees kill quadratic signs. Equality along such a tower
can be read at exponent zero, where the traces are stalk ranks.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Arithmetic.MellinByConference.Curve

open AlgebraicGeometry CategoryTheory WeilSheaf FiniteField
open QuadraticKummer NecklaceMC NecklaceSealing FourierGeom MellinMultConv
open NecklaceTwistedOrigin MellinModTwoEuler

noncomputable section

variable {K : Type} [Field K] [Fintype K] [Fact (ringChar K ≠ 2)]
attribute [local instance] extensionFintype extensionDecidableEq

local notation "E" => PadicAlgCl 2
local notation "L" n:max => galoisExtension K n
local notation "W" => LisseOnDenseOpen K 2
local notation "pt" => Spec (CommRingCat.of K)
local notation "Y" => affineLine K
local notation "i∞" => ProjectiveLine.infinityChart pt

local notation "q" => Fintype.card K
variable {ι : E →+* ℂ}
open Filter Topology

open NecklaceLocalFourier
local notation "π₀" => Y ↘ pt
local notation "p" => ringChar K

variable {d : ℕ}

omit [Fact (ringChar K ≠ 2)] in
theorem locus_base (a : K) (n : ℕ) : locus (algebraMap K (L n) a) = linePoint a :=
  NecklaceSealing.point_eq a n

omit [Fact (ringChar K ≠ 2)] in
private theorem locus_lift (hd : d ≠ 0) (x : L d) (n : ℕ) (hn : n ≠ 0) :
    locus (liftPoint hd x n) = locus x := by
  rw [liftPoint, dite_eq_left hn]
  exact image_point x n (tower hd n hn) (tower_base hd n hn)

omit [Fact (ringChar K ≠ 2)] in
private theorem lift_inj (hd : d ≠ 0) (n : ℕ) (hn : n ≠ 0) :
    Function.Injective (fun x : L d ↦ liftPoint hd x n) := by
  intro x y he
  have h := congrArg (tower hd n hn) he
  simp only [tower_lift] at h
  exact (algebraMap _ _).injective h

open scoped Classical in
private def above (z : (Y).finitePoints) (n : ℕ) : Finset (L n) :=
  Finset.univ.filter fun t ↦ locus t = z

omit [Fact (ringChar K ≠ 2)] in
private theorem above_mem (z : (Y).finitePoints) {n : ℕ} (t : L n) :
    t ∈ above z n ↔ locus t = z := by simp [above]

omit [Fact (ringChar K ≠ 2)] in
private theorem above_le (z : (Y).finitePoints) (n : ℕ) :
    (above z n).card ≤ (π₀).degreeOver z.val := by
  classical
  have h := card_above (k₀ := K) (n := n) {z}
  rw [Finset.sum_singleton] at h
  exact le_trans (Finset.card_le_card fun t ht ↦ Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, Finset.mem_singleton.mpr ((above_mem z t).mp ht)⟩) h

private def Splits (z : (Y).finitePoints) (hd : d ≠ 0) : Prop :=
  ∀ (n : ℕ), n ≠ 0 → ∀ x : L(d * n), locus x = z → ∃ t : L d, liftPoint hd t n = x

omit [Fact (ringChar K ≠ 2)] in
private theorem split_exists (z : (Y).finitePoints) {m : ℕ} (hm : m ≠ 0) :
    ∃ (d : ℕ) (hd : d ≠ 0), m ∣ d ∧ Splits (K := K) z hd := by
  classical
  let S := {r : ℕ | ∃ n : ℕ, n ≠ 0 ∧ m ∣ n ∧ (above z n).card = r}
  have hs : S.Nonempty := ⟨_, m, hm, dvd_refl _, rfl⟩
  have hb : BddAbove S := ⟨(π₀).degreeOver z.val, by
    rintro _ ⟨n, -, -, rfl⟩
    exact above_le z n⟩
  obtain ⟨d, hd, hmd, he⟩ := Nat.sSup_mem hs hb
  refine ⟨d, hd, hmd, fun n hn x hx ↦ ?_⟩
  have e : (above z d).image (fun t ↦ liftPoint hd t n) = above z (d * n) := by
    apply Finset.eq_of_subset_of_card_le
    · intro y hy
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hy
      simpa only [above_mem, locus_lift hd _ n hn] using ht
    rw [Finset.card_image_of_injective _ (lift_inj hd n hn), he]
    exact le_csSup hb ⟨_, mul_ne_zero hd hn, dvd_mul_of_dvd_left hmd _, rfl⟩
  have hu := (above_mem z x).mpr hx
  rw [← e] at hu
  obtain ⟨t, -, he⟩ := Finset.mem_image.mp hu
  exact ⟨t, he⟩

omit [Fact (ringChar K ≠ 2)] [Fintype K] in
private theorem coord_exists [Finite K] (z : (Y).finitePoints) (hd : d ≠ 0)
    (hz : (π₀).degreeOver z.val ∣ d) : ∃ x : L d, locus x = z := by
  obtain ⟨y, hy⟩ := (π₀).exists_fieldPoints_base_eq_of_degreeOver_dvd hd z.property hz
  refine ⟨AffineSpace.fieldPointsEquiv K (L d) y, ?_⟩
  rw [locus, Equiv.symm_apply_apply]
  exact Subtype.ext hy

omit [Fintype K] in
theorem exists_full [Finite K] (D : W) (S : Finset (Y).finitePoints) :
    ∃ y : (Y).finitePoints, y ∉ S ∧
      Module.finrank E (D.directImage.stalk y).carrier = rk D := by
  classical
  let := Fintype.ofFinite K
  let B := S ∪ (finite_setOf_notMem_of_dense (k₀ := K) D.j.isOpenMap.isOpen_range
    D.j.denseRange).toFinset
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (∑ z ∈ B, (π₀).degreeOver z.val)
    (show 1 < Nat.card K from Finite.one_lt_card)
  let d := n + 1
  have hc : (∑ z ∈ B, (π₀).degreeOver z.val) < Fintype.card (L d) := by
    rw [← Nat.card_eq_fintype_card, nat_card_galoisExtension K d (Nat.succ_ne_zero _)]
    exact hn.trans_le (Nat.pow_le_pow_right Nat.card_pos (Nat.le_succ n))
  obtain ⟨x, -, hx⟩ := Finset.exists_mem_notMem_of_card_lt_card
    ((card_above (k₀ := K) (n := d) B).trans_lt (hc.trans_eq Finset.card_univ.symm))
  rw [Finset.mem_filter, and_iff_right (Finset.mem_univ _)] at hx
  change locus x ∉ B at hx
  unfold B at hx
  rw [Finset.mem_union, not_or, Set.Finite.mem_toFinset] at hx
  exact ⟨locus x, hx.1, NecklaceLocalFourier.rank_on_open D _ (not_not.mp hx.2) (basePoint D)⟩

private lemma rank_difference (D : W) (hd : d ≠ 0) (x y : L d) {m : ℕ} (hm : m ≠ 0)
    (he : ∀ n, n ≠ 0 → values D (d * (m * n)) (liftPoint hd x (m * n)) =
      values D (d * (m * n)) (liftPoint hd y (m * n))) :
    Module.finrank E (D.directImage.stalk (locus x)).carrier =
      Module.finrank E (D.directImage.stalk (locus y)).carrier := by
  obtain ⟨s, hs, h0, es⟩ := series_point (P := D) hd x
  obtain ⟨t, ht, h1, et⟩ := series_point (P := D) hd y
  have h := (hs.dilate m).eq_zero (ht.dilate m) (fun n hn ↦ by
    rw [es _ (mul_ne_zero hm hn), et _ (mul_ne_zero hm hn)]
    exact he n hn)
  rw [mul_zero, h0, h1] at h
  exact Nat.cast_injective h

/-- Compare a stalk with the generic one by lifting a pair of points. -/
private lemma rank_test (D : W) (z : (Y).finitePoints) (m : ℕ) (hm : m ≠ 0)
    (he : ∀ (d : ℕ) (hd : d ≠ 0), Splits (K := K) z hd → ∀ x y : L d, locus x ≠ z →
      locus y ≠ z → ∀ n, n ≠ 0 → values D (d * (m * n)) (liftPoint hd x (m * n)) =
      values D (d * (m * n)) (liftPoint hd y (m * n))) :
    ∀ w : (Y).finitePoints, w ≠ z → Module.finrank E (D.directImage.stalk w).carrier = rk D := by
  classical
  intro w hw
  obtain ⟨v, hv, hv'⟩ := exists_full D {z}
  obtain ⟨d, hd, hm, hs⟩ := split_exists z
    (mul_ne_zero ((π₀).degreeOver_ne_zero w.property) ((π₀).degreeOver_ne_zero v.property))
  obtain ⟨x, rfl⟩ := coord_exists w hd (dvd_trans (dvd_mul_right _ _) hm)
  obtain ⟨y, rfl⟩ := coord_exists v hd (dvd_trans (dvd_mul_left _ _) hm)
  rw [Finset.mem_singleton] at hv
  exact (rank_difference D hd x y (m := m) ‹m ≠ 0› (he d hd hs x y hw hv)).trans hv'

omit [Fact (ringChar K ≠ 2)] in
private lemma kill_phase (hd : d ≠ 0) (a x : L d) (n : ℕ) (hn : n ≠ 0) :
    Algebra.trace K (L(d * (p * n))) (liftPoint hd a (p * n) * liftPoint hd x (p * n)) = 0 := by
  have h := NecklaceLocalFourier.phase hd (a * x) 1 1 n hn
  rw [map_one, one_mul, one_mul] at h
  have he : liftPoint hd (a * x) (p * n) = liftPoint hd a (p * n) * liftPoint hd x (p * n) := by
    apply (tower hd (p * n) (mul_ne_zero (char_ne_zero K) hn)).injective
    rw [map_mul, tower_lift, tower_lift, tower_lift, map_mul]
  rwa [he] at h

private lemma kill_sign (hd : d ≠ 0) (a x : L d) (ha : x ≠ a) (n : ℕ) (hn : n ≠ 0) :
    chi E (liftPoint hd x (2 * n) - liftPoint hd a (2 * n)) = 1 := by
  have hm : 2 * n ≠ 0 := mul_ne_zero two_ne_zero hn
  let u := liftPoint hd x (2 * n) - liftPoint hd a (2 * n)
  have he : tower hd (2 * n) hm u = algebraMap (L d) _ (x - a) := by
    unfold u
    rw [map_sub, tower_lift, tower_lift, map_sub]
  have ht := sign_equiv (tower hd (2 * n) hm) u
  have h₂ : ringChar (L d) ≠ 2 := by rw [← Algebra.ringChar_eq K]; exact Fact.out
  rw [he, signAt, quadratic_scalar h₂, finrank_galoisExtension _ _ hm, pow_mul,
    quadraticChar_sq_one (sub_ne_zero.mpr ha), one_pow, Int.cast_one] at ht
  exact ht.symm

omit [Fact (ringChar K ≠ 2)] in
theorem chi_base [DecidableEq K] {n : ℕ} (hn : n ≠ 0) (hK : ringChar K ≠ 2) (a : K) :
    chi E (algebraMap K (L n) a) = chi E a ^ n := by
  rw [chi, chi, quadratic_scalar hK, finrank_galoisExtension _ _ hn, Int.cast_pow]

section Obstruction

variable {D : LisseOnDenseOpen K 2} {ψ : AddChar K E}

omit [Fintype K] in
theorem full_of_fourier_supported [Finite K] (D : W) (hψ : ψ ≠ 1)
    {z : (Y).finitePoints}
    (hs : Supported (K := K) z (fun n ↦ FiniteField.fourierTransform ψ (values D n))) :
    ∀ w : (Y).finitePoints, Module.finrank E (D.directImage.stalk w).carrier = rk D := by
  intro w
  let := Fintype.ofFinite K
  classical
  obtain ⟨v, hv, hv'⟩ := exists_full D {z}
  obtain ⟨d, hd, hm, hsplit⟩ := split_exists z
    (mul_ne_zero ((π₀).degreeOver_ne_zero w.property) ((π₀).degreeOver_ne_zero v.property))
  obtain ⟨x, rfl⟩ := coord_exists w hd (dvd_trans (dvd_mul_right _ _) hm)
  obtain ⟨y, rfl⟩ := coord_exists v hd (dvd_trans (dvd_mul_left _ _) hm)
  refine (rank_difference D hd x y (char_ne_zero K) ?_).trans hv'
  intro n hn
  let j := d * (p * n)
  have hj : j ≠ 0 := mul_ne_zero hd (mul_ne_zero (char_ne_zero K) hn)
  apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero :
    (Fintype.card (L j) : E) ≠ 0)
  rw [← fourierTransform_inv_fourierTransform hψ, ← fourierTransform_inv_fourierTransform hψ]
  unfold FiniteField.fourierTransform
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  by_cases ht : locus t = z
  · obtain ⟨a, rfl⟩ := hsplit (p * n) (mul_ne_zero (char_ne_zero K) hn) t ht
    rw [kill_phase hd a x n hn, kill_phase hd a y n hn]
  have h0 := hs _ hj t ht
  dsimp only [FiniteField.fourierTransform, j] at h0 ⊢
  rw [h0, zero_mul, zero_mul]

/-- A constant conference transform away from one closed point forces full rank
everywhere else, without a hypothesis on geometric irreducibility. -/
theorem full_of_conference_supported (D : W) (hq : q % 4 = 1)
    {z : (Y).finitePoints} {b c : ℕ → E}
    (hb : ∀ n : ℕ, n ≠ 0 → b n ^ 2 * Fintype.card (L n) = 1)
    (hs : Supported (K := K) z (fun n ↦ H (b n) (values D n) - fun _ ↦ c n)) :
    ∀ w : (Y).finitePoints, w ≠ z → Module.finrank E (D.directImage.stalk w).carrier = rk D := by
  apply rank_test D z 2 two_ne_zero
  intro d hd hsplit x y hx hy n hn
  let j := d * (2 * n)
  have hm := mul_ne_zero two_ne_zero hn
  have hj : j ≠ 0 := mul_ne_zero hd hm
  let f := H (b j) (values D j) - fun _ ↦ c j
  have he : H (b j) f (liftPoint hd x (2 * n)) = H (b j) f (liftPoint hd y (2 * n)) := by
    rw [H, H]
    congr 1
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    by_cases ht : locus t = z
    · obtain ⟨a, rfl⟩ := hsplit (2 * n) hm t ht
      have hax : x ≠ a := by rintro rfl; exact hx ((locus_lift hd _ _ hm).symm.trans ht)
      have hay : y ≠ a := by rintro rfl; exact hy ((locus_lift hd _ _ hm).symm.trans ht)
      rw [kill_sign hd _ _ hax n hn, kill_sign hd _ _ hay n hn]
    have h0 : f t = 0 := hs j hj t ht
    rw [h0, mul_zero, mul_zero]
  unfold f at he
  rw [H_sub, H_const (extension_card hq hj), sub_zero, H_H (extension_card hq hj) (hb j hj),
    H_H (extension_card hq hj) (hb j hj), sub_left_inj] at he
  exact he

end Obstruction

end

end Paley.Arithmetic.MellinByConference.Curve
