/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.MellinConferenceEverywhere
import all Paley.Arithmetic.MellinPhaseAndMixed
import all Paley.Arithmetic.NecklaceLocalFourier
import all Paley.Arithmetic.NecklaceTwistedOrigin
import all Paley.Arithmetic.NecklaceKatzSealing
import all Paley.Arithmetic.MellinModTwoEuler
import all Paley.Arithmetic.FourierGeometricIrred
import WeilConjectures.WeilSheaf.ExtensionByZeroAdjunction
import WeilConjectures.WeilSheaf.StalkExtensionByZero
import all Paley.Arithmetic.MellinConferenceFourier
import all Paley.Arithmetic.MellinParityAndKatzMonodromy
import WeilConjectures.EtaleCohomology.Purity.RealSheaves.BoundaryStalkInvariantsUnconditional
import WeilConjectures.RepresentationTheory.WeilGroupBoundedExtension
import WeilConjectures.WeilSheaf.RealPurity
import WeilConjectures.WeilSheaf.BaseChangeField.Stalk
import WeilConjectures.WeilSheaf.BaseChangeField.Comparison
import WeilConjectures.WeilSheaf.FrobeniusTwistSubobject
import WeilConjectures.WeilSheaf.GeometricConstituentMono
import WeilConjectures.WeilSheaf.LisseFiltration
import WeilConjectures.WeilSheaf.CondensedModelWeil
import all Paley.Arithmetic.MellinConferenceGerms
import all Paley.Arithmetic.MellinConferenceSplitting
import all Paley.Arithmetic.MellinMixedMiddle
import all Paley.Arithmetic.MellinUniformRankBounds
import all Paley.Arithmetic.MellinRawCurvePerversity
import all Paley.Arithmetic.MellinMultConv
import all Paley.Arithmetic.LegendreIrreducibility
import WeilConjectures.DeligneLaumon.Reduction.QuasiFiniteMixed
import Mathlib.Tactic

/-!
Weighted sums over Frobenius orbits of nonsquares.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Arithmetic.MellinByConference.Curve.Convolution

open AlgebraicGeometry CategoryTheory WeilSheaf FiniteField
open QuadraticKummer NecklaceMC NecklaceSealing FourierGeom MellinMultConv
open NecklaceTwistedOrigin MellinModTwoEuler

noncomputable section

local notation "E" => PadicAlgCl 2

open Equiv.Perm
open LegendreSecondMoment
open MellinByConference

theorem weighted_cycles {α : Type} [Fintype α] (σ : Equiv.Perm α) (m : ℕ)
    (h : σ ^ (2 ^ (m + 1)) = 1) (hf : ∀ x, (σ ^ (2 ^ m)) x ≠ x)
    (F : α → E) (hi : ∀ x, F (σ x) = F x) (hb : ∀ x, F x ∈ ball) :
    ((2 : E) ^ (m + 1))⁻¹ * ∑ x, F x ∈ ball := by
  classical
  let r := Set.range F
  let g : α → r := Set.rangeFactorization F
  have : Fintype r := (Set.finite_range F).fintype
  rw [← Fintype.sum_fiberwise g F, Finset.mul_sum]
  refine ball.sum_mem fun y _ ↦ ?_
  let τ : Equiv.Perm {x // g x = y} :=
    σ.subtypeEquiv (fun x ↦ by rw [show g (σ x) = g x from Subtype.ext (hi x)])
  have he (x : {x // g x = y}) (n : ℕ) : ((τ ^ n) x).val = (σ ^ n) x.val := by
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ', pow_succ']; exact congrArg σ ih
  have hp : τ ^ (2 ^ (m + 1)) = 1 := by
    ext x
    rw [he, h]; rfl
  have ht (x : {x // g x = y}) : (τ ^ (2 ^ m)) x ≠ x :=
    fun a ↦ hf x.val ((he x _).symm.trans (congrArg Subtype.val a))
  obtain ⟨j, hj⟩ := card_multiple τ m hp ht
  have he' (x : {x // g x = y}) : F x.val = y.val := congrArg Subtype.val x.property
  have hy : y.val ∈ ball := by obtain ⟨z, hz⟩ := y.property; rw [← hz]; exact hb z
  simp only [he', Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hj,
    Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_assoc, inv_mul_cancel_left₀ (by positivity :
      (2 : E) ^ (m + 1) ≠ 0)]
  exact ball.mul_mem (natCast_mem ball j) hy

theorem weighted_orbits {α : Type} [Fintype α] (σ : Equiv.Perm α) (m k : ℕ)
    (h : σ ^ (k * 2 ^ (m + 1)) = 1) (hf : ∀ x, (σ ^ (k * 2 ^ m)) x ≠ x)
    (F : α → E) (hi : ∀ x, F (σ x) = F x) (hb : ∀ x, F x ∈ ball) :
    ((2 : E) ^ (m + 1))⁻¹ * ∑ x, F x ∈ ball := by
  refine weighted_cycles (σ ^ k) m (by rwa [← pow_mul]) (by rwa [← pow_mul]) F ?_ hb
  intro x
  clear hf h
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ', mul_apply, hi, ih]

open Classical in
private theorem weighted_bad {K k : Type} [Field K] [Field k] [Fintype k] [Fintype K] [Algebra k K]
    (hk : ringChar k ≠ 2) (d m b : ℕ)
    (h : Fintype.card K = Fintype.card k ^ (b * 2 ^ (m + 1)))
    (F : Bad K d → E)
    (hi : ∀ x, F (MellinModTwoEuler.move d
      (frobeniusAlgEquivOfAlgebraic k K).toRingEquiv x) = F x)
    (hb : ∀ x, F x ∈ ball) :
    ((2 : E) ^ (m + 1))⁻¹ * ∑ x, F x ∈ ball := by
  let e := (frobeniusAlgEquivOfAlgebraic k K).toRingEquiv
  let σ := MellinModTwoEuler.move d e
  have hs (x : Bad K d) (i : ℕ) :
      (((σ ^ i) x).val.1 : K) = (x.val.1 : K) ^ (Fintype.card k ^ i) ∧
        ((σ ^ i) x).val.2 = x.val.2 ^ (Fintype.card k ^ i) := by
    simpa only [e, AlgEquiv.coe_toRingEquiv, coe_frobeniusAlgEquivOfAlgebraic_iterate]
      using move_pow d e x i
  refine weighted_orbits σ m b ?_ ?_ F hi hb
  · ext x
    all_goals
      have hh := hs x (b * 2 ^ (m + 1))
      rw [← h, pow_card, pow_card] at hh
      first | exact hh.1 | exact hh.2
  · intro x hx
    let Q := Fintype.card k ^ (b * 2 ^ m)
    have hq : Odd Q := (Nat.odd_iff.mpr (odd_card_of_char_ne_two hk)).pow
    have hc : Fintype.card K = Q ^ 2 := by rw [h, pow_succ, ← mul_assoc, pow_mul]
    have hK : ringChar K ≠ 2 := by rw [← Algebra.ringChar_eq k K]; exact hk
    apply x.property
    apply square_of_fixed hK Q hq hc
    let f := frobeniusAlgEquivOfAlgebraic k K ^ (b * 2 ^ m)
    have hf (a : K) : f a = a ^ Q := by
      have he (j : ℕ) : (frobeniusAlgEquivOfAlgebraic k K ^ j) a =
          a ^ (Fintype.card k ^ j) := by
        induction j with
        | zero => simp
        | succ j ih =>
          rw [pow_succ', AlgEquiv.mul_apply, ih, coe_frobeniusAlgEquivOfAlgebraic,
            pow_succ, pow_mul]
      exact he _
    have hh := hs x (b * 2 ^ m)
    rw [hx] at hh
    have h1 : f (x.val.1 : K) = (x.val.1 : K) := (hf _).trans hh.1.symm
    have h2 : f x.val.2 = x.val.2 := (hf _).trans hh.2.symm
    rw [← hf]
    simp [MellinModTwoEuler.branch, h1, h2]

section Indicator

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
local notation "q" => Fintype.card K

open Classical in
private theorem indicator (z : Kˣ) :
    MellinByConference.signed E (z : K) +
        2 * ∑ t : K, (if ¬IsSquare (MellinModTwoEuler.branch (z : K) t) then (1 : E) else 0) =
      ((1 : E) - if z = 1 then 1 else 0) * (q - 3) := by
  have h : (∑ t : K, quadraticChar K (MellinModTwoEuler.branch (z : K) t)) +
          2 * ∑ t : K, (if ¬IsSquare (MellinModTwoEuler.branch (z : K) t) then (1 : ℤ) else 0) =
        ((1 : ℤ) - if z = 1 then 1 else 0) * (Fintype.card K - 3) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    simp_rw [indicator_branch]
    by_cases he : z = 1
    · simp [he]
    simp [he, Finset.sum_sub_distrib]
    ring
  have e (t : K) : quadraticChar K (MellinModTwoEuler.branch (z : K) t) =
      quadraticChar K (1 - (z : K)) * quadraticChar K (t * (t - 1) * (t - ↑z)) :=
    map_mul _ _ _
  simp only [e, ← Finset.mul_sum] at h
  have h' := congrArg (Int.cast (R := E)) h
  simp only [Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_sum, Int.cast_natCast,
    Int.cast_ofNat, Int.cast_one, Int.cast_ite, Int.cast_zero] at h'
  simpa only [MellinByConference.signed, chi, legendreTraceSum, Int.cast_sum] using h'

open Classical in
private theorem signed_total (F : Kˣ → E) :
    (∑ z, MellinByConference.signed E (z : Kˣ).val * F z) +
      2 * ∑ x : Bad K 1, F x.val.1 =
    (q - (3 : E)) * ((∑ z, F z) - F 1) := by
  let p (x : Kˣ × K) := ¬IsSquare (MellinModTwoEuler.branch ((x.1 : K) ^ 1) x.2)
  have he := Finset.sum_subtype (Finset.univ.filter p) (p := p)
    (F := inferInstanceAs (Fintype (Bad K 1)))
    (fun x ↦ by simp) (fun x ↦ F x.1)
  rw [← he, Finset.sum_filter, Fintype.sum_prod_type, Finset.mul_sum, ← Finset.sum_add_distrib]
  have ha (z : Kˣ) : MellinByConference.signed E (z : K) * F z +
      2 * ∑ t : K, (if p (z,t) then F z else 0) =
      (q - (3 : E)) * (F z - if z = 1 then F z else 0) := by
    have h := congrArg (· * F z) (indicator z)
    rw [add_mul, mul_assoc (2 : E), Finset.sum_mul] at h
    simp only [p, pow_one, ite_mul, one_mul, zero_mul] at h ⊢
    rw [h, mul_comm _ (q - (3 : E)), mul_assoc, sub_mul (1 : E),
      one_mul, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_congr rfl (fun z _ ↦ ha z), ← Finset.mul_sum, Finset.sum_sub_distrib]
  simp

end Indicator

attribute [local instance] extensionFintype extensionDecidableEq

section Symmetry

variable {K : Type} [Field K] [Finite K] [Fact (ringChar K ≠ 2)]
local notation "L" n:max => galoisExtension K n
local notation "W" => LisseOnDenseOpen K 2

omit [Fact (ringChar K ≠ 2)] in
theorem same_place {d : ℕ} (a : L d) (e : L d ≃ₐ[K] L d) :
    locus (e a) = locus a := by
  let φ := e.toRingEquiv.toRingHom
  let p := (AffineSpace.fieldPointsEquiv K (L d)).symm a
  let q := Spec.map (CommRingCat.ofHom φ)
  have hφ : φ.comp (algebraMap K (L d)) = algebraMap K (L d) := by
    ext t
    exact e.commutes t
  let y : (affineLine K ↘ Spec (.of K)).fieldPoints (L d) :=
    ⟨q ≫ p.val, by
      rw [Category.assoc, p.property]
      unfold q
      rw [← Spec.map_comp]
      exact congrArg (fun f ↦ Spec.map (CommRingCat.ofHom f)) hφ⟩
  have hy : AffineSpace.fieldPointsEquiv K _ y = φ a := by
    have hp := (AffineSpace.fieldPointsEquiv K (L d)).apply_symm_apply a
    rw [← hp, AffineSpace.fieldPointsEquiv_apply, AffineSpace.fieldPointsEquiv_apply]
    change (Scheme.ΓSpecIso _).hom.hom ((q ≫ p.val).appTop _) = _
    rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
    unfold q
    rw [← CommRingCat.comp_apply, Scheme.ΓSpecIso_naturality, CommRingCat.comp_apply]
    rfl
  rw [locus, show e a = φ a from rfl, ← hy, Equiv.symm_apply_apply]
  exact Subtype.ext (congrArg p.val.base (Subsingleton.elim (q.base _) _))

theorem values_aut (D : W) {d : ℕ} (a : L d) (e : L d ≃ₐ[K] L d) :
    values D d (e a) = values D d a :=
  D.directImage.traceFunction_eq_of_base_eq d (congrArg Subtype.val (same_place a e))

theorem scaled_value {D : LisseOnDenseOpen K 2} {u : Eˣ}
    (hd : Slope D.directImage ‖(u : E)‖) (n : ℕ) (z : L n) :
    (u : E)⁻¹ ^ n * values D n z ∈ ball := by
  change ‖(u : E)⁻¹ ^ n * values D n z‖ ≤ 1
  rw [norm_mul, norm_pow, norm_inv, inv_pow,
    inv_mul_le_iff₀ (pow_pos (norm_pos_iff.mpr u.ne_zero) _), mul_one]
  exact hd.trace_bound (norm_nonneg _) n ((AffineSpace.fieldPointsEquiv K _).symm z)

end Symmetry

section Comparison

variable {K : Type} [Field K] [Fintype K] [Fact (ringChar K ≠ 2)]
local notation "L" n:max => galoisExtension K n
variable {D : LisseOnDenseOpen K 2} {u : Eˣ} (ι : E →+* ℂ)
local notation "s" => (halfTwist K 2 ι : E)
local notation "A" n:max => algebraMap K (galoisExtension K n)

theorem signed_congruent (hd : Slope D.directImage ‖(u : E)‖)
    (m k n : ℕ) (hk : k ≠ 0) (hn : n = 2 ^ (m + 1) * k) (a : K) (ha : a ≠ 0) :
    ((2 : E) ^ (m + 1))⁻¹ * ((u : E)⁻¹ ^ n *
      (C (s ^ n) (values D n) ((A n) a) - (1 - 3 * (s ^ n) ^ 2) *
        ((∑ z : (L n)ˣ, values D n z.val) - values D n ((A n) a)))) ∈ ball := by
  classical
  have hn' : n ≠ 0 := by rw [hn]; positivity
  let t := Units.mk0 ((A n) a) (map_ne_zero_iff _ (algebraMap K (L n)).injective |>.mpr ha)
  let f (z : (L n)ˣ) := (u : E)⁻¹ ^ n * values D n (↑t / z.val)
  let F (x : Bad (L n) 1) := f x.val.1
  have hc : Fintype.card (L n) = Fintype.card K ^ (k * 2 ^ (m + 1)) := by
    rw [mul_comm k, ← hn, ← Nat.card_eq_fintype_card, nat_card_galoisExtension _ _ hn',
      Nat.card_eq_fintype_card]
  have hi (x : Bad (L n) 1) : F (MellinModTwoEuler.move 1
      (frobeniusAlgEquivOfAlgebraic K (L n)).toRingEquiv x) = F x := by
    let e := frobeniusAlgEquivOfAlgebraic K (L n)
    change (u : E)⁻¹ ^ n * values D n ((A n) a / e x.val.1.val) = _
    rw [← e.commutes a, ← map_div₀, values_aut D _ e]
    rfl
  have H (z : L n) : (u : E)⁻¹ ^ n * values D n z ∈ ball :=
    scaled_value (K := K) (u := u) (D := D) hd n z
  have hb (x : Bad (L n) 1) : F x ∈ ball := by
    dsimp only [F, f]
    exact H _
  have he := weighted_bad (K := L n) (k := K) (Fact.out (p := ringChar K ≠ 2)) 1 m k hc F hi hb
  have hs : (s ^ n) ^ 2 ∈ ball := by
    change ‖_‖ ≤ (1 : ℝ)
    simp only [norm_pow, norm_half K ι, one_pow, le_refl]
  have h₂ := ball.neg_mem (ball.mul_mem hs (ball.mul_mem (natCast_mem ball 2) he))
  rw [Nat.cast_ofNat] at h₂
  let e := ((Equiv.inv (L n)ˣ).trans (Equiv.mulLeft t))
  have ht (x : (L n)ˣ) : (e x).val = ↑t / x.val := by
    simp [e, div_eq_mul_inv]
  have ht' (x : (L n)ˣ) : t * (e x)⁻¹ = x := by
    simp [e, mul_left_comm t]
  have eq₁ : (∑ z, f z) = (u : E)⁻¹ ^ n * ∑ z : (L n)ˣ, values D n z.val := by
    rw [Finset.mul_sum]
    exact Fintype.sum_equiv e _ _ fun x ↦ by rw [ht]
  have eq₂ : (s ^ n) ^ 2 * ∑ z, MellinByConference.signed E (z : (L n)ˣ).val * f z =
      (u : E)⁻¹ ^ n * C (s ^ n) (values D n) t.val := by
    rw [C_units, Finset.mul_sum, Finset.mul_sum]
    refine Fintype.sum_equiv e _ _ fun z ↦ ?_
    rw [ht', ht]
    dsimp only [f]
    ring
  have eq₃ : f 1 = (u : E)⁻¹ ^ n * values D n t.val := by simp [f]
  have hi' := congrArg ((s ^ n) ^ 2 * ·) (signed_total f)
  rw [mul_add, eq₂, eq₁, eq₃, ← mul_assoc ((s ^ n) ^ 2) (_ - (3 : E)),
    mul_sub ((s ^ n) ^ 2) _ (3 : E), half_pow_sq (K := K) ι hn'] at hi'
  change ((2 : E) ^ (m + 1))⁻¹ * ((u : E)⁻¹ ^ n *
      (C (s ^ n) (values D n) t.val - (1 - 3 * (s ^ n) ^ 2) *
        ((∑ z : (L n)ˣ, values D n z.val) - values D n t.val))) ∈ ball
  refine Eq.mpr (congrArg (fun x : E ↦ x ∈ ball) ?_) h₂
  dsimp [F]
  linear_combination ((2 : E) ^ (m + 1))⁻¹ * hi'

def adjusted (D : LisseOnDenseOpen K 2) (n : ℕ) (x : L n) :=
  C (s ^ n) (values D n) x + (1 - 3 * (s ^ n) ^ 2) * values D n x

/-- The adjusted sum is constant modulo the two-part of the degree after
normalizing the input to have unit 2-adic radius. -/
theorem adjusted_congruent (hd : Slope D.directImage ‖(u : E)‖)
    (m k n : ℕ) (hk : k ≠ 0) (hn : n = 2 ^ (m + 1) * k)
    {a c : K} (ha : a ≠ 0) (hc : c ≠ 0) :
    ((2 : E) ^ (m + 1))⁻¹ * ((u : E)⁻¹ ^ n *
      (adjusted ι D n ((A n) a) - adjusted ι D n ((A n) c))) ∈ ball := by
  have he := ball.sub_mem (signed_congruent ι hd m k n hk hn a ha)
    (signed_congruent ι hd m k n hk hn c hc)
  refine Eq.mpr (congrArg (fun x : E ↦ x ∈ ball) ?_) he
  rw [adjusted, adjusted]
  ring

end Comparison

end

end Paley.Arithmetic.MellinByConference.Curve.Convolution
