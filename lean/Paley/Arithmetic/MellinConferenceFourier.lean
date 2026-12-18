/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.MellinConferenceJacobi
public import Paley.Arithmetic.MellinPhaseAndMixed
public import Paley.Arithmetic.NecklaceTwistedOrigin
import all Paley.Arithmetic.MellinPhaseAndMixed
import all Paley.Arithmetic.NecklaceTwistedOrigin
import all Paley.Arithmetic.NecklaceLocalFourier
import Mathlib.Tactic

/-!
# The conference transform over every extension

The intermediate quadratic twist agrees with pointwise multiplication
at every nonzero coordinate, even at a singular point.
The only correction is a constant coming from the origin.
The Gauss normalization is a power of a single scalar over the base field.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Arithmetic.MellinByConference.Curve

open AlgebraicGeometry CategoryTheory WeilSheaf FiniteField
open QuadraticKummer NecklaceMC NecklaceSealing FourierGeom MellinMultConv QuadraticGauss
open NecklaceTwistedOrigin MellinModTwoEuler

noncomputable section

variable {K : Type} [Field K] [Fintype K] [Fact (ringChar K ≠ 2)]

attribute [local instance] extensionFintype extensionDecidableEq

local notation "q" => Fintype.card K
local notation "E" => PadicAlgCl 2
local notation "L" n:max => galoisExtension K n
local notation "W" => LisseOnDenseOpen K 2

variable (ι : E →+* ℂ)

abbrev val (D : W) (n : ℕ) : L n → E := D.directImage.affineLineTraceFunction n

omit [Fintype K] in
private theorem twist_restricted [Finite K] (P : W) {n : ℕ}
    (f : P.U ⟶ gmScheme K) [f.IsOver (Spec (.of K))] (he : f ≫ (gmOpen K).ι = P.j)
    (y : (gmScheme K ↘ Spec (.of K)).fieldPoints (L n)) :
    ((directImage P.j).obj (KatzMC.kummerTwist f P.sheaf)).traceFunction n
        ((gmOpen K).ι.mapFieldPoints _ y) =
      (quadraticKummerSheaf K 2).traceFunction n y *
        P.directImage.traceFunction n ((gmOpen K).ι.mapFieldPoints _ y) := by
  have : IsOpenImmersion (f ≫ (gmOpen K).ι) := he.symm ▸ inferInstance
  have : IsOpenImmersion f := IsOpenImmersion.of_comp _ (gmOpen K).ι
  have : QuasiCompact f := by
    have : QuasiCompact (f ≫ (gmOpen K).ι) := he.symm ▸ inferInstance
    exact QuasiCompact.of_comp f (gmOpen K).ι
  have : LocallyOfFiniteType (gmScheme K ↘ Spec (.of K)) := (gmOpen K).locallyOfFiniteType
  obtain ⟨e⟩ := KatzMC.nonempty_iso_tensorSquare_quadraticKummerSheaf K 2
  exact (restrict_composite he _ n y).trans
    ((twist_on_open f _ (isLisse_quadraticKummerSheaf K 2) e P.sheaf n y).trans
      (congrArg (_ * ·) (restrict_composite he P.sheaf n y).symm))

theorem twist_nonzero (P : W) {n : ℕ} (hn : n ≠ 0) (t : (L n)ˣ) :
    val P.kummerTwist n t.val = chi E t.val * val P n t.val := by
  let i := (gmOpen K).ι
  let y := gmPoint K n t
  have hy : (AffineSpace.fieldPointsEquiv K (L n)).symm t.val =
      i.mapFieldPoints _ y := by
    apply (Equiv.symm_apply_eq _).mpr
    exact (congrArg Units.val ((gmPointsEquiv K (L n)).apply_symm_apply t)).symm
  rw [val, val, affineLineTraceFunction, affineLineTraceFunction, hy, chi,
    ← traceFunction_quadraticKummerSheaf K 2 hn t]
  obtain ⟨e⟩ := NecklaceLocalFourier.restrict_image P
  rw [traceFunction_eq_of_iso e]
  exact twist_restricted P.restrictToGm (KatzMC.puncturedCoordinate P)
    (KatzMC.puncturedCoordinate_ι P) y

variable {D P B : LisseOnDenseOpen K 2} {ψ : AddChar K E}

theorem transform (hp : D.IsFourierPartner ψ P) (hr : P.kummerTwist.IsFourierPartner ψ⁻¹ B)
    {n : ℕ} (hn : n ≠ 0) (z : L n) :
    val B n z = quadGaussSum (ψ.compTrace (L n))⁻¹ *
      (∑ t, chi E (z - t) * val D n t) - val (K := K) P.kummerTwist n 0 := by
  let f := fun t : L n => chi E t * FiniteField.fourierTransform ψ (val D n) t
  have he : FiniteField.fourierTransform ψ⁻¹ (val P.kummerTwist n) z =
      val P.kummerTwist n 0 - FiniteField.fourierTransform ψ⁻¹ f z := by
    have ht (x : (L n)ˣ) : val P.kummerTwist n x.val = -f x.val := by
      rw [twist_nonzero P hn]
      unfold f val
      rw [KatzMC.affineLineTraceFunction_fourierPartner hp hn, mul_neg]
    have h0 : f 0 = 0 := by simp [f]
    unfold FiniteField.fourierTransform
    rw [sum_split, sum_split (fun t => f t * ψ⁻¹ (Algebra.trace K (L n) (t * z)))]
    simp only [ht, h0, zero_mul, map_zero, AddChar.map_zero_eq_one, mul_one, zero_add, neg_mul,
      Finset.sum_neg_distrib, sub_eq_add_neg]
  have h : val B n z = -FiniteField.fourierTransform ψ⁻¹ (val P.kummerTwist n) z :=
    KatzMC.affineLineTraceFunction_fourierPartner hr hn z
  rw [h, he, neg_sub]
  unfold f chi
  rw [fourierTransform_mul_quadraticChar_fourierTransform_galoisExtension Fact.out]
  simp only [mul_comm (val D n _)]

omit [Fact (ringChar K ≠ 2)] in
theorem half_sq : (halfTwist K 2 ι : E) ^ 2 * q = 1 := by
  apply ι.injective
  rw [map_mul, map_pow, map_halfTwist, inv_pow, ← Complex.ofReal_pow,
    Real.sq_sqrt (by positivity), Complex.ofReal_natCast, map_natCast, map_one,
    inv_mul_cancel₀ (by exact_mod_cast Fintype.card_ne_zero)]

omit [Fact (ringChar K ≠ 2)] in
theorem half_pow_sq {n : ℕ} (hn : n ≠ 0) :
    ((halfTwist K 2 ι : E) ^ n) ^ 2 * Fintype.card (L n) = 1 := by
  rw [← Nat.card_eq_fintype_card, nat_card_galoisExtension K n hn, Nat.card_eq_fintype_card,
    Nat.cast_pow, pow_right_comm, ← mul_pow, half_sq, one_pow]

theorem val_constantTwist (D : W) (a : Eˣ) (n : ℕ) (t : L n) :
    val (D.constantTwist a) n t = (a : E) ^ n * val D n t := by
  have he : (D.constantTwist a).directImage ≅ D.directImage.constantTwist a :=
    directImageConstantTwistIso D.j D.sheaf a
  rw [val, val, affineLineTraceFunction, affineLineTraceFunction,
    traceFunction_eq_of_iso he, traceFunction_constantTwist]

private theorem gauss_scalar (hq : q % 4 = 1) (hψ : ψ ≠ 1) :
    ∃ a : Eˣ, ‖ι a‖ = (q : ℝ)⁻¹ ∧ ∀ n : ℕ, n ≠ 0 →
      (a : E) ^ n * quadGaussSum (ψ.compTrace (L n))⁻¹ = -(halfTwist K 2 ι : E) ^ n := by
  obtain ⟨g, hg⟩ := gauss_data ι hq hψ
  have hn : -g 1 ≠ 0 := neg_ne_zero.mpr (by simpa using hg.ne hq one_ne_zero 1)
  refine ⟨halfTwist K 2 ι / Units.mk0 (-g 1) hn, ?_, fun n h => ?_⟩
  · rw [Units.val_div_eq_div_val, Units.val_mk0, map_div₀, map_neg, norm_div, norm_neg,
      gauss_norm ι hq hg, map_halfTwist, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), div_eq_mul_inv, ← mul_inv, ← sq,
      Real.sq_sqrt (by positivity)]
  · rw [Units.val_div_eq_div_val, Units.val_mk0, div_pow, ← hg.eqn n h, ← hg.powers n]
    have hgn : g n ≠ 0 := by simpa using hg.ne hq h 1
    field_simp

/-- The correction is represented by a single Frobenius module.
The bound on its weights is one full step below the output. -/
def Conference (D G : W) : Prop :=
  ∃ M : FrobeniusModule.{1} E, M.HasWeightsAtMost ι q (-1) ∧ ∀ n : ℕ, n ≠ 0 →
    H ((halfTwist K 2 ι : E) ^ n) (val D n) = val G n + fun _ => tr M n

omit [Fact (ringChar K ≠ 2)] in
private theorem weight_a {a : Eˣ} (ha : ‖ι a‖ = (q : ℝ)⁻¹) :
    2 * Real.logb (Nat.card K) ‖ι a‖ = -2 := by
  have hq : 1 < (q : ℝ) := by exact_mod_cast Fintype.one_lt_card
  rw [ha, Nat.card_eq_fintype_card, Real.logb_inv, Real.logb_self_eq_one hq]
  norm_num

theorem of_partners (hq : q % 4 = 1) (hψ : ψ ≠ 1)
    (hi : D.sheaf.IsIrreducibleLisse) (hw : D.sheaf.IsPunctuallyPureOfWeight ι 0)
    (hp : D.IsFourierPartner ψ P) (hr : P.kummerTwist.IsFourierPartner ψ⁻¹ B) :
    ∃ G : W, G.sheaf.IsIrreducibleLisse ∧ G.sheaf.IsPunctuallyPureOfWeight ι 0 ∧
      (D.sheaf.IsGeometricallyIrreducible → G.sheaf.IsGeometricallyIrreducible) ∧
      Conference ι D G := by
  obtain ⟨a, ha, he⟩ := gauss_scalar ι hq hψ
  have h₁ := KatzMC.isIrreducibleLisse_kummerTwist_sheaf P
    (KatzMC.isIrreducibleLisse_fourierPartner hψ hi hp)
  have w₁ := KatzMC.isPunctuallyPureOfWeight_kummerTwist_sheaf P
    (pure_fourierPartner hψ hi hw hp)
  have h₂ := KatzMC.isIrreducibleLisse_fourierPartner (inv_ne_one.mpr hψ) h₁ hr
  have w₂ := pure_fourierPartner (inv_ne_one.mpr hψ) h₁ w₁ hr
  refine ⟨B.constantTwist a, h₂.constantTwist a, ?_, ?_, ?_⟩
  · have hw' := w₂.constantTwist (b := a) (weight_a ι ha)
    norm_num at hw'
    exact hw'
  · exact fun hD => (isGeometricallyIrreducible_middleConvolution hψ hD ⟨P, hp, hr⟩).1
  have w₃ : (P.kummerTwist.constantTwist a).sheaf.IsPunctuallyPureOfWeight ι (-1) := by
    have hw' := w₁.constantTwist (b := a) (weight_a ι ha)
    norm_num at hw'
    exact hw'
  obtain ⟨M, hwM, ht⟩ := controlled_point ι w₃ 0
  refine ⟨M, hwM, fun n hn => ?_⟩
  have htr : tr M n = (a : E) ^ n * val P.kummerTwist n 0 := by
    have hh : val (P.kummerTwist.constantTwist a) n (algebraMap K (L n) 0) = tr M n := ht n
    rw [map_zero, val_constantTwist] at hh
    exact hh.symm
  funext z
  rw [H, Pi.add_apply, htr, val_constantTwist, transform hp hr hn, mul_sub, sub_add_cancel,
    ← mul_assoc, he n hn]

/-- The normalized conference transform exists for every geometrically irreducible
input of rank at least two. The input need not be tame. -/
theorem exists_conference (hq : q % 4 = 1) (hi : D.sheaf.IsGeometricallyIrreducible)
    (hw : D.sheaf.IsPunctuallyPureOfWeight ι 0) {x : D.U.finitePoints}
    (hr : 2 ≤ Module.finrank E (D.sheaf.stalk x).carrier) :
    ∃ G : W, G.sheaf.IsGeometricallyIrreducible ∧ G.sheaf.IsPunctuallyPureOfWeight ι 0 ∧
      Conference ι D G := by
  obtain ⟨ψ, hψ⟩ := AddChar.exists_ne_one_of_isAlgClosed K E (by
    rw [ringChar.eq_zero]
    exact (CharP.char_is_prime K (ringChar K)).ne_zero.symm)
  obtain ⟨P, B, hp, _, _, _, _, ht, _⟩ :=
    exists_middleConvolution_geometricallyIrreducible hψ hi hr hw
  obtain ⟨G, _, hwG, hgG, he⟩ := of_partners ι hq hψ
    (isIrreducibleLisse_of_geometricallyIrreducible hi) hw hp ht
  exact ⟨G, hgG hi, hwG, he⟩

variable {ι} {G : LisseOnDenseOpen K 2}

/-- The inverse correction is the negative full mean of the original column. -/
theorem Conference.reverse (h : Conference ι D G) (hq : q % 4 = 1)
    {n : ℕ} (hn : n ≠ 0) :
    H ((halfTwist K 2 ι : E) ^ n) (val G n) = val D n + fun _ =>
      -(((halfTwist K 2 ι : E) ^ n) ^ 2 * ∑ x, val D n x) := by
  obtain ⟨_, _, he⟩ := h
  exact H_reverse (MellinMultConv.extension_card hq hn) (half_pow_sq ι hn) _ _ _ (he n hn)

/-- At infinity the inverse correction consists of parabolic cohomology and
the old stalk at infinity, both with the same Tate normalization. -/
theorem Conference.reverse_spectrum (h : Conference ι D G) (hq : q % 4 = 1)
    (hi : D.sheaf.IsGeometricallyIrreducible) (hw : D.sheaf.IsPunctuallyPureOfWeight ι 0)
    (hc : Subsingleton (D.sheaf.geometricCoinvariants hi.1).carrier) :
    ∃ M : FrobeniusModule.{1} E, M.IsPureOfWeight ι q 1 ∧ ∀ n : ℕ, n ≠ 0 →
      H ((halfTwist K 2 ι : E) ^ n) (val G n) = val D n + fun _ =>
        ((halfTwist K 2 ι : E) ^ n) ^ 2 * (tr M n + tr (atInfinity D) n) := by
  obtain ⟨M, hwM, hm⟩ := complete_sum hi hw hc
  rw [Nat.card_eq_fintype_card] at hwM
  refine ⟨M, hwM, fun n hn => ?_⟩
  have he : (∑ x, val D n x) + tr (atInfinity D) n = -tr M n := hm n hn
  rw [h.reverse hq hn]
  funext t
  rw [Pi.add_apply, Pi.add_apply, add_right_inj]
  linear_combination -((halfTwist K 2 ι : E) ^ n) ^ 2 * he


end

end Paley.Arithmetic.MellinByConference.Curve
