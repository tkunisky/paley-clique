/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.QuadraticKummerSheaf
public import Paley.Arithmetic.TameCurveBound
public import Paley.Arithmetic.NecklaceRankInduction
public import WeilConjectures.FourierTransform.Classical
public import WeilConjectures.WeilSheaf.FourierTrace
public import WeilConjectures.WeilSheaf.IhomLisse.UpperStarDual
public import WeilConjectures.WeilSheaf.MiddleExtension
public import WeilConjectures.WeilSheaf.StalkRationalPoint
public import WeilConjectures.DeligneLaumon.AffineLine.MiddleExtension
public import WeilConjectures.DeligneLaumon.AffineLine.LinearCharacters
import WeilConjectures.Mathlib.NumberTheory.Padics.Complex

/-!
# Quadratic Gauss sums and Kummer sheaves on punctured lines

With the unnormalized Fourier transform, inversion gives the product of the two Gauss
sums at opposite additive characters. The factor at minus one appears in the square.
On the geometric side the same quadratic character is the trace of the sign line
pulled back by a translation or a product of linear factors.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

noncomputable section

universe u

open CategoryTheory
open Paley.Arithmetic.QuadraticKummer Paley.Arithmetic.TameCurveBound

namespace Paley.Arithmetic.QuadraticGauss

section Sums

open FiniteField

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] {R : Type*} [CommRing R]

/-- The quadratic Gauss sum, with the quadratic character extended by zero. -/
def quadGaussSum (ψ : AddChar K R) : R := ∑ x, (quadraticChar K x : R) * ψ x

/-- Scaling by zero uses the vanishing of the complete quadratic character sum. -/
theorem quadGaussSum_mul_left (hK : ringChar K ≠ 2) (ψ : AddChar K R) (a : K) :
    ∑ x, (quadraticChar K x : R) * ψ (a * x) =
      (quadraticChar K a : R) * quadGaussSum ψ := by
  by_cases ha : a = 0
  · subst a
    simp only [zero_mul, AddChar.map_zero_eq_one, mul_one, quadraticChar_zero,
      Int.cast_zero, ← Int.cast_sum, quadraticChar_sum_zero hK]
  rw [quadGaussSum, Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.mulLeft₀ a ha) _ _ fun x ↦ ?_
  change _ = (quadraticChar K a : R) * ((quadraticChar K (a * x) : R) * ψ (a * x))
  rw [map_mul (quadraticChar K), Int.cast_mul, ← mul_assoc, ← mul_assoc, ← pow_two, ← Int.cast_pow,
    quadraticChar_sq_one ha, Int.cast_one, one_mul]

theorem fourierTransform_quadraticChar (hK : ringChar K ≠ 2) (ψ : AddChar K R) (a : K) :
    fourierTransform ψ (fun x ↦ (quadraticChar K x : R)) a =
      (quadraticChar K a : R) * quadGaussSum ψ := by
  simpa only [fourierTransform, Algebra.trace_self_apply, mul_comm a] using
    quadGaussSum_mul_left hK ψ a

theorem quadGaussSum_inv (hK : ringChar K ≠ 2) (ψ : AddChar K R) :
    quadGaussSum ψ⁻¹ = (quadraticChar K (-1) : R) * quadGaussSum ψ := by
  rw [← quadGaussSum_mul_left hK]
  simp only [quadGaussSum, AddChar.inv_apply, neg_one_mul]

variable [IsDomain R] {ψ : AddChar K R}

/-- Fourier inversion at one. Both signs of the additive character occur. -/
theorem quadGaussSum_mul_inv (hK : ringChar K ≠ 2) (hψ : ψ ≠ 1) :
    quadGaussSum ψ * quadGaussSum ψ⁻¹ = (Fintype.card K : R) := by
  have h := fourierTransform_inv_fourierTransform hψ (fun x ↦ (quadraticChar K x : R)) 1
  have hs : fourierTransform ψ (fun x ↦ (quadraticChar K x : R)) =
      fun a ↦ (quadraticChar K a : R) * quadGaussSum ψ :=
    funext (fourierTransform_quadraticChar hK ψ)
  rw [hs, map_one, Int.cast_one, mul_one] at h
  rw [← h, fourierTransform, quadGaussSum, quadGaussSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [mul_one, Algebra.trace_self_apply]
  ac_rfl

theorem quadGaussSum_sq (hK : ringChar K ≠ 2) (hψ : ψ ≠ 1) :
    quadGaussSum ψ ^ 2 = (quadraticChar K (-1) : R) * (Fintype.card K : R) := by
  rw [← quadGaussSum_mul_inv hK hψ, ← mul_assoc, ← quadGaussSum_inv hK,
    ← pow_two, quadGaussSum_inv hK, mul_pow, ← Int.cast_pow,
    quadraticChar_sq_one (neg_ne_zero.mpr one_ne_zero), Int.cast_one, one_mul]

private lemma quadraticChar_neg_one_of_card_mod_four (hq : Fintype.card K % 4 = 1) :
    quadraticChar K (-1) = 1 :=
  (quadraticChar_one_iff_isSquare (neg_ne_zero.mpr one_ne_zero)).mpr
    (FiniteField.isSquare_neg_one_iff.mpr (by omega))

theorem quadGaussSum_sq_of_card_mod_four (hq : Fintype.card K % 4 = 1) (hψ : ψ ≠ 1) :
    quadGaussSum ψ ^ 2 = (Fintype.card K : R) := by
  rw [quadGaussSum_sq (char_ne_two_of_card_mod_four K hq) hψ,
    quadraticChar_neg_one_of_card_mod_four hq, Int.cast_one, one_mul]

theorem quadGaussSum_mul_inv_of_card_mod_four (hq : Fintype.card K % 4 = 1) (hψ : ψ ≠ 1) :
    quadGaussSum ψ * quadGaussSum ψ⁻¹ = (quadraticChar K (-1) : R) * (Fintype.card K : R) := by
  rw [quadGaussSum_mul_inv (char_ne_two_of_card_mod_four K hq) hψ,
    quadraticChar_neg_one_of_card_mod_four hq, Int.cast_one, one_mul]

/-- In characteristic-zero coefficients the signed product formula holds precisely
in the Paley congruence class. -/
theorem quadGaussSum_mul_inv_eq_signed_iff [CharZero R] (hK : ringChar K ≠ 2) (hψ : ψ ≠ 1) :
    quadGaussSum ψ * quadGaussSum ψ⁻¹ = (quadraticChar K (-1) : R) * (Fintype.card K : R) ↔
      Fintype.card K % 4 = 1 := by
  refine ⟨fun he ↦ ?_, fun hq ↦ quadGaussSum_mul_inv_of_card_mod_four hq hψ⟩
  rw [quadGaussSum_mul_inv hK hψ] at he
  have hq : (Fintype.card K : R) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hc : (quadraticChar K (-1) : R) = 1 :=
    mul_right_cancel₀ hq (he.symm.trans (one_mul _).symm)
  have hc' : quadraticChar K (-1) = 1 := by exact_mod_cast hc
  have hs := FiniteField.isSquare_neg_one_iff.mp
    ((quadraticChar_one_iff_isSquare (neg_ne_zero.mpr one_ne_zero)).mp hc')
  have ho := FiniteField.odd_card_of_char_ne_two hK
  omega

theorem quadGaussSum_ne_zero [CharZero R] (hK : ringChar K ≠ 2) (hψ : ψ ≠ 1) :
    quadGaussSum ψ ≠ 0 := by
  intro h
  have he := quadGaussSum_mul_inv hK hψ
  rw [h, zero_mul] at he
  exact (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) he.symm

theorem norm_quadGaussSum (hK : ringChar K ≠ 2) (hψ : ψ ≠ 1) (ι : R →+* ℂ) :
    ‖ι (quadGaussSum ψ)‖ = Real.sqrt (Fintype.card K : ℝ) := by
  rw [← Real.sqrt_sq (norm_nonneg _), ← norm_pow, ← map_pow, quadGaussSum_sq hK hψ]
  rcases quadraticChar_dichotomy (neg_ne_zero.mpr (one_ne_zero' K)) with h | h <;> simp [h]

end Sums

section Convolution

open FiniteField

variable {K L R : Type*} [Field K] [Field L] [Algebra K L] [Fintype L] [DecidableEq L]
  [CommRing R]

/-- The pairing contributes `ψ(Tr((t - x)y))`, so the inverse character pairs with `x - t`. -/
theorem fourierTransform_mul_quadraticChar_fourierTransform_compTrace
    (hK : ringChar K ≠ 2) (ψ : AddChar K R) (f : L → R) (x : L) :
    fourierTransform ψ⁻¹ (fun y ↦ (quadraticChar L y : R) * fourierTransform ψ f y) x =
      quadGaussSum (ψ.compTrace L)⁻¹ * ∑ t, f t * (quadraticChar L (x - t) : R) := by
  have hL : ringChar L ≠ 2 := by rwa [← Algebra.ringChar_eq K L]
  simp only [fourierTransform, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [mul_comm (quadGaussSum _), mul_assoc, ← quadGaussSum_mul_left hL, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [AddChar.inv_apply, AddChar.inv_apply, AddChar.compTrace_apply,
    show -((x - t) * y) = t * y + -(y * x) by ring, map_add (Algebra.trace K L),
    map_neg (Algebra.trace K L), AddChar.map_add_eq_mul]
  ring

theorem fourierTransform_mul_quadraticChar_fourierTransform
    (hL : ringChar L ≠ 2) (ψ : AddChar L R) (f : L → R) (x : L) :
    fourierTransform ψ⁻¹ (fun y ↦ (quadraticChar L y : R) * fourierTransform ψ f y) x =
      quadGaussSum ψ⁻¹ * ∑ t, f t * (quadraticChar L (x - t) : R) := by
  have h : ψ.compTrace L = ψ := by
    ext
    exact congrArg ψ (Algebra.trace_self_apply _)
  rw [fourierTransform_mul_quadraticChar_fourierTransform_compTrace hL, h]

variable {k₀ : Type u} [Field k₀] [Finite k₀] {n : ℕ}
  [Fintype (galoisExtension k₀ n)] [DecidableEq (galoisExtension k₀ n)]

local notation "Lₙ" => galoisExtension k₀ n

omit [Finite k₀] in
theorem fourierTransform_mul_quadraticChar_fourierTransform_galoisExtension
    (hK : ringChar k₀ ≠ 2) (ψ : AddChar k₀ R) (f : Lₙ → R) (x : Lₙ) :
    fourierTransform ψ⁻¹ (fun y ↦ (quadraticChar Lₙ y : R) * fourierTransform ψ f y) x =
      quadGaussSum (ψ.compTrace Lₙ)⁻¹ * ∑ t, f t * (quadraticChar Lₙ (x - t) : R) :=
  fourierTransform_mul_quadraticChar_fourierTransform_compTrace hK ψ f x

open AlgebraicGeometry in
/-- The shift in the Fourier–Deligne transform contributes one minus sign. -/
theorem fourierTransform_mul_quadraticChar_traceFunction_fourierTransform
    {l : ℕ} [Fact l.Prime] [Fact (ringChar k₀ ≠ l)] (hK : ringChar k₀ ≠ 2)
    (ψ : AddChar k₀ (PadicAlgCl l)) (F : WeilComplex k₀ l (affineLine k₀))
    (hn : n ≠ 0) (x : Lₙ) :
    FiniteField.fourierTransform ψ⁻¹ (fun y ↦ (quadraticChar Lₙ y : PadicAlgCl l) *
      ((AlgebraicGeometry.fourierTransform ψ).obj F).affineLineTraceFunction n y) x =
      -(quadGaussSum (ψ.compTrace Lₙ)⁻¹ *
        ∑ t, F.affineLineTraceFunction n t * (quadraticChar Lₙ (x - t) : PadicAlgCl l)) := by
  simp_rw [WeilComplex.traceFunction_fourierTransform ψ F hn, mul_neg]
  rw [fourierTransform_neg]
  exact congrArg Neg.neg (fourierTransform_mul_quadraticChar_fourierTransform_compTrace hK ψ _ x)

end Convolution

open AlgebraicGeometry Polynomial

section Opens

variable (k₀ : Type u) [Field k₀] (S Z : Finset k₀) (hZ : Z ⊆ S) (y : k₀) (hy : y ∈ S)

theorem polySection_maskPoly : polySection (maskPoly S) = puncturePolynomial k₀ S := by
  let c := (affineLine k₀ ↘ Spec (.of k₀)).appTop.hom.comp (Scheme.ΓSpecIso (.of k₀)).inv.hom
  let t := AffineSpace.coord (Spec (.of k₀)) PUnit.unit
  change eval₂RingHom c t (maskPoly S) = _
  rw [maskPoly, map_prod]
  exact Finset.prod_congr rfl fun z _ ↦ by
    rw [map_sub, coe_eval₂RingHom, eval₂_X, eval₂_C]
    rfl

theorem polyOpen_maskPoly : polyOpen (maskPoly S) = puncturedAffineLineOpen k₀ S := by
  rw [polyOpen, polySection_maskPoly]
  rfl

theorem polyOpen_shift : polyOpen (X - C y) = puncturedAffineLineOpen k₀ {y} := by
  simpa only [maskPoly, Finset.prod_singleton] using polyOpen_maskPoly k₀ {y}

include hZ in
theorem puncturedAffineLineOpen_antitone :
    puncturedAffineLineOpen k₀ S ≤ puncturedAffineLineOpen k₀ Z := by
  have hd : puncturePolynomial k₀ Z ∣ puncturePolynomial k₀ S :=
    Finset.prod_dvd_prod_of_subset Z S _ hZ
  obtain ⟨r, hr⟩ := hd
  rw [puncturedAffineLineOpen, puncturedAffineLineOpen, hr, Scheme.basicOpen_mul]
  exact inf_le_left

include hy in
theorem le_polyOpen_shift : puncturedAffineLineOpen k₀ S ≤ polyOpen (X - C y) := by
  rw [polyOpen_shift]
  exact puncturedAffineLineOpen_antitone k₀ S {y} (Finset.singleton_subset_iff.mpr hy)

include hZ in
theorem le_polyOpen_mask : puncturedAffineLineOpen k₀ S ≤ polyOpen (maskPoly Z) := by
  rw [polyOpen_maskPoly]
  exact puncturedAffineLineOpen_antitone k₀ S Z hZ

/-- Translation by `-y`, with the zero of the translated coordinate removed. -/
def shiftToGm : puncturedAffineLine k₀ S ⟶ gmScheme k₀ :=
  gmOfUnitPoly _ _ (isUnit_polySection _ _ (le_polyOpen_shift k₀ S y hy))

/-- The product of the coordinates translated by the points of the mask. -/
def maskToGm : puncturedAffineLine k₀ S ⟶ gmScheme k₀ :=
  gmOfUnitPoly _ _ (isUnit_polySection _ _ (le_polyOpen_mask k₀ S Z hZ))

instance : (shiftToGm k₀ S y hy).IsOver (Spec (.of k₀)) := by
  exact inferInstanceAs ((gmOfUnitPoly _ _ (isUnit_polySection _ _
    (le_polyOpen_shift k₀ S y hy))).IsOver (Spec (.of k₀)))

instance : (maskToGm k₀ S Z hZ).IsOver (Spec (.of k₀)) := by
  exact inferInstanceAs ((gmOfUnitPoly _ _ (isUnit_polySection _ _
    (le_polyOpen_mask k₀ S Z hZ))).IsOver (Spec (.of k₀)))

theorem shiftToGm_coord :
    (shiftToGm k₀ S y hy).appTop (gmCoord k₀) =
      (puncturedAffineLineIncl k₀ S).appTop (polySection (X - C y)) :=
  gmOfUnit_coord k₀ _ (isUnit_polySection _ _ (le_polyOpen_shift k₀ S y hy))

theorem maskToGm_coord :
    (maskToGm k₀ S Z hZ).appTop (gmCoord k₀) =
      (puncturedAffineLineIncl k₀ S).appTop (puncturePolynomial k₀ Z) := by
  rw [← polySection_maskPoly]
  exact gmOfUnit_coord k₀ _ (isUnit_polySection _ _ (le_polyOpen_mask k₀ S Z hZ))

theorem shiftToGm_ι :
    shiftToGm k₀ S y hy ≫ (gmOpen k₀).ι =
      puncturedAffineLineIncl k₀ S ≫ affineLine.translation k₀ (-y) := by
  refine AffineSpace.hom_ext ?_ fun _ ↦ ?_
  · rw [Category.assoc, Category.assoc, comp_over, comp_over]
    rw [comp_over, comp_over]
  · rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
      CommRingCat.comp_apply]
    change (shiftToGm k₀ S y hy).appTop (gmCoord k₀) = _
    rw [shiftToGm_coord, affineLine.translation, AffineSpace.translation_appTop_coord,
      polySection, eval₂_sub, eval₂_X, eval₂_C, map_neg, map_neg, sub_eq_add_neg]
    rfl

instance : IsOpenImmersion (shiftToGm k₀ S y hy) := by
  have : IsIso (affineLine.translation k₀ (-y)) :=
    inferInstanceAs (IsIso (affineLine.translationIso k₀ (-y)).hom)
  have : IsOpenImmersion (shiftToGm k₀ S y hy ≫ (gmOpen k₀).ι) := by
    rw [shiftToGm_ι]
    infer_instance
  exact IsOpenImmersion.of_comp _ (gmOpen k₀).ι

instance : QuasiCompact (shiftToGm k₀ S y hy) :=
  (quasiCompact_iff_compactSpace _).2 inferInstance

theorem dense_shiftToGm : Dense (Set.range (shiftToGm k₀ S y hy).base) :=
  (shiftToGm k₀ S y hy).isOpenMap.isOpen_range.dense (Set.range_nonempty _)

end Opens

section Sheaves

variable (k₀ : Type u) [Field k₀] [Finite k₀] (l : ℕ) [Fact l.Prime] [Fact (ringChar k₀ ≠ l)]
  (S : Finset k₀) (y : k₀) (hy : y ∈ S) (Z : Finset k₀) (hZ : Z ⊆ S)

/-- The translated sign line on the common open. -/
def shiftKummerOnPunctured : WeilSheaf k₀ l (puncturedAffineLine k₀ S) :=
  quadraticKummerPullback l (shiftToGm k₀ S y hy)

/-- The sign line of the product of linear factors on the common open. -/
def maskKummerOnPunctured : WeilSheaf k₀ l (puncturedAffineLine k₀ S) :=
  quadraticKummerPullback l (maskToGm k₀ S Z hZ)

local notation "Fₛ" => shiftKummerOnPunctured k₀ l S y hy
local notation "Fₘ" => maskKummerOnPunctured k₀ l S Z hZ

/-- The canonical inclusion from the common open into the domain of a polynomial. -/
def puncturedToPolyOpen (P : k₀[X]) (h : puncturedAffineLineOpen k₀ S ≤ polyOpen P) :
    puncturedAffineLine k₀ S ⟶ (polyOpen P).toScheme :=
  (affineLine k₀).homOfLE h

omit [Finite k₀] in
theorem puncturedToPolyOpen_ι (P : k₀[X]) (h : puncturedAffineLineOpen k₀ S ≤ polyOpen P) :
    puncturedToPolyOpen k₀ S P h ≫ (polyOpen P).ι = puncturedAffineLineIncl k₀ S :=
  (affineLine k₀).homOfLE_ι h

instance (P : k₀[X]) (h : puncturedAffineLineOpen k₀ S ≤ polyOpen P) :
    (puncturedToPolyOpen k₀ S P h).IsOver (Spec (.of k₀)) := by
  constructor
  change _ ≫ (polyOpen P).ι ≫ affineLine k₀ ↘ Spec (.of k₀) = _
  rw [← Category.assoc, puncturedToPolyOpen_ι, comp_over]

-- Compare the input sheaves before taking pullbacks to keep the kernel from unfolding
-- the entire pullback functor when it checks the polynomial presentations.
private theorem iso_pullback_of_comp {U V : Scheme.{u}}
    [U.Over (Spec (.of k₀))] [V.Over (Spec (.of k₀))]
    (j : U ⟶ V) [j.IsOver (Spec (.of k₀))]
    (g : V ⟶ gmScheme k₀) [g.IsOver (Spec (.of k₀))]
    (f : U ⟶ gmScheme k₀) [f.IsOver (Spec (.of k₀))] (h : j ≫ g = f)
    (F : WeilSheaf k₀ l V) (G : WeilSheaf k₀ l U)
    (hF : F = quadraticKummerPullback l g)
    (hG : G = quadraticKummerPullback l f) :
    Nonempty ((WeilSheaf.upperStar j).obj F ≅ G) := by
  rw [hF, hG, quadraticKummerPullback, quadraticKummerPullback]
  exact WeilSheaf.nonempty_iso_upperStar_obj_upperStar_obj j g f h _

omit [Finite k₀] in
private theorem puncturedToPolyOpen_comp (P : k₀[X])
    (h : puncturedAffineLineOpen k₀ S ≤ polyOpen P)
    (f : puncturedAffineLine k₀ S ⟶ gmScheme k₀) [f.IsOver (Spec (.of k₀))]
    (hf : f.appTop (gmCoord k₀) = (puncturedAffineLineIncl k₀ S).appTop (polySection P)) :
    puncturedToPolyOpen k₀ S P h ≫
      gmOfUnitPoly (polyOpen P) P (isUnit_polySection _ _ le_rfl) = f := by
  apply gm_ext k₀
  · rw [comp_over, comp_over]
  · rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, gmOfUnitPoly, gmOfUnit_coord, hf,
      ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, puncturedToPolyOpen_ι]

theorem nonempty_iso_restrict_quadraticKummerShift :
    Nonempty ((WeilSheaf.upperStar
      (puncturedToPolyOpen k₀ S _ (le_polyOpen_shift k₀ S y hy))).obj
        (quadraticKummerShift l y) ≅ Fₛ) :=
  iso_pullback_of_comp k₀ l _ _ _ (puncturedToPolyOpen_comp k₀ S _
    (le_polyOpen_shift k₀ S y hy) (shiftToGm k₀ S y hy) (shiftToGm_coord k₀ S y hy))
    (quadraticKummerShift l y) Fₛ rfl rfl

theorem nonempty_iso_restrict_quadraticKummerMask :
    Nonempty ((WeilSheaf.upperStar
      (puncturedToPolyOpen k₀ S _ (le_polyOpen_mask k₀ S Z hZ))).obj
        (quadraticKummerMask l Z) ≅ Fₘ) :=
  iso_pullback_of_comp k₀ l _ _ _ (puncturedToPolyOpen_comp k₀ S _
    (le_polyOpen_mask k₀ S Z hZ) (maskToGm k₀ S Z hZ)
    (by rw [maskToGm_coord, polySection_maskPoly]))
    (quadraticKummerMask l Z) Fₘ rfl rfl

variable [Fact (ringChar k₀ ≠ 2)]

theorem isLisse_shiftKummerOnPunctured : (Fₛ).IsLisse :=
  isLisse_quadraticKummerPullback l (shiftToGm k₀ S y hy)

theorem isLisse_maskKummerOnPunctured : (Fₘ).IsLisse :=
  isLisse_quadraticKummerPullback l (maskToGm k₀ S Z hZ)

theorem finrank_stalk_shiftKummerOnPunctured (x : (puncturedAffineLine k₀ S).finitePoints) :
    Module.finrank (PadicAlgCl l) ((Fₛ).stalk x).carrier = 1 :=
  finrank_stalk_quadraticKummerPullback l (shiftToGm k₀ S y hy) x

theorem finrank_stalk_maskKummerOnPunctured (x : (puncturedAffineLine k₀ S).finitePoints) :
    Module.finrank (PadicAlgCl l) ((Fₘ).stalk x).carrier = 1 :=
  finrank_stalk_quadraticKummerPullback l (maskToGm k₀ S Z hZ) x

theorem isPunctuallyPureOfWeight_shiftKummerOnPunctured (ι : PadicAlgCl l →+* ℂ) :
    (Fₛ).IsPunctuallyPureOfWeight ι 0 :=
  isPunctuallyPureOfWeight_quadraticKummerPullback l (shiftToGm k₀ S y hy) ι

theorem isPunctuallyPureOfWeight_maskKummerOnPunctured (ι : PadicAlgCl l →+* ℂ) :
    (Fₘ).IsPunctuallyPureOfWeight ι 0 :=
  isPunctuallyPureOfWeight_quadraticKummerPullback l (maskToGm k₀ S Z hZ) ι

theorem nonempty_iso_dual_quadraticKummerPullback {U : Scheme.{u}}
    [U.Over (Spec (.of k₀))] [LocallyOfFiniteType (U ↘ Spec (.of k₀))]
    (f : U ⟶ gmScheme k₀) [f.IsOver (Spec (.of k₀))] :
    Nonempty ((quadraticKummerPullback l f).dual (isLisse_quadraticKummerPullback l f) ≅
      quadraticKummerPullback l f) := by
  obtain ⟨e⟩ := nonempty_iso_dual_quadraticKummerSheaf k₀ l
  exact ⟨WeilSheaf.upperStarDualIso f _ (isLisse_quadraticKummerSheaf k₀ l) ≪≫
    (WeilSheaf.upperStar f).mapIso e⟩

theorem nonempty_iso_dual_shiftKummerOnPunctured :
    Nonempty ((Fₛ).dual (isLisse_shiftKummerOnPunctured k₀ l S y hy) ≅ Fₛ) :=
  nonempty_iso_dual_quadraticKummerPullback k₀ l (shiftToGm k₀ S y hy)

theorem nonempty_iso_dual_maskKummerOnPunctured :
    Nonempty ((Fₘ).dual (isLisse_maskKummerOnPunctured k₀ l S Z hZ) ≅ Fₘ) :=
  nonempty_iso_dual_quadraticKummerPullback k₀ l (maskToGm k₀ S Z hZ)

theorem subsingleton_globalSections_shiftKummer : Subsingleton (Fₛ).globalSections.carrier := by
  have : SmoothOfRelativeDimension 1 (gmScheme k₀ ↘ Spec (.of k₀)) :=
    AffineSpace.smoothOfRelativeDimension_one_of_isOpenImmersion (gmOpen k₀).ι
  obtain ⟨e⟩ := (isLisse_quadraticKummerSheaf k₀ l).nonempty_iso_directImage_upperStar
    (shiftToGm k₀ S y hy) (dense_shiftToGm k₀ S y hy)
  have := subsingleton_globalSections_quadraticKummerSheaf k₀ l
  let a := WeilSheaf.globalSectionsLowerStarEquiv (shiftToGm k₀ S y hy) Fₛ
  exact ((WeilSheaf.globalSectionsEquivOfIso e).trans a).symm.toLinearEquiv.injective.subsingleton

theorem subsingleton_geometricCoinvariants_shiftKummer :
    Subsingleton ((Fₛ).geometricCoinvariants
      (isLisse_shiftKummerOnPunctured k₀ l S y hy)).carrier := by
  obtain ⟨e⟩ := nonempty_iso_dual_shiftKummerOnPunctured k₀ l S y hy
  have := subsingleton_globalSections_shiftKummer k₀ l S y hy
  let G := (Fₛ).dual (isLisse_shiftKummerOnPunctured k₀ l S y hy)
  have : Subsingleton G.globalSections.carrier :=
    (WeilSheaf.globalSectionsEquivOfIso e).toLinearEquiv.injective.subsingleton
  change Subsingleton (Module.Dual (PadicAlgCl l) G.globalSections.carrier)
  infer_instance

end Sheaves

section Trace

variable (k₀ : Type u) [Field k₀] [Finite k₀] (l : ℕ) [Fact l.Prime] [Fact (ringChar k₀ ≠ l)]
  (S : Finset k₀) (y : k₀) (hy : y ∈ S) (Z : Finset k₀) (hZ : Z ⊆ S)
  [Fact (ringChar k₀ ≠ 2)]

local notation "Fₛ" => shiftKummerOnPunctured k₀ l S y hy
local notation "Fₘ" => maskKummerOnPunctured k₀ l S Z hZ
local notation "Lₙ" n => FiniteField.galoisExtension k₀ n

theorem traceFunction_shiftKummerOnPunctured_extension {n : ℕ} (hn : n ≠ 0)
    [Fintype (Lₙ n)] [DecidableEq (Lₙ n)]
    (x : (puncturedAffineLine k₀ S ↘ Spec (.of k₀)).fieldPoints (Lₙ n)) :
    (Fₛ).traceFunction n x = (quadraticChar (Lₙ n)
      ((puncturedAffineLinePointsEquiv k₀ S _ x).val - algebraMap k₀ _ y) : PadicAlgCl l) := by
  have h := traceFunction_quadraticKummerPoly _ _ l hn (le_polyOpen_shift k₀ S y hy) x
  rw [map_sub, aeval_X, aeval_C] at h
  exact h

theorem traceFunction_maskKummerOnPunctured_extension {n : ℕ} (hn : n ≠ 0)
    [Fintype (Lₙ n)] [DecidableEq (Lₙ n)]
    (x : (puncturedAffineLine k₀ S ↘ Spec (.of k₀)).fieldPoints (Lₙ n)) :
    (Fₘ).traceFunction n x = ∏ z ∈ Z, (quadraticChar (Lₙ n)
      ((puncturedAffineLinePointsEquiv k₀ S _ x).val - algebraMap k₀ _ z) : PadicAlgCl l) := by
  have h := traceFunction_quadraticKummerPoly _ _ l hn (le_polyOpen_mask k₀ S Z hZ) x
  simp only [maskPoly, map_prod, map_sub, aeval_X, aeval_C, Int.cast_prod] at h
  exact h

variable [Fintype k₀] [DecidableEq k₀]

omit [Fact (ringChar k₀ ≠ 2)] in
private lemma quadraticChar_one_extension [Fintype (Lₙ 1)] [DecidableEq (Lₙ 1)]
    (x : k₀) (hx : x ∉ S) (a : k₀) :
    quadraticChar (Lₙ 1) ((puncturedAffineLinePointsEquiv k₀ S _
      (puncturedAffineLinePoint k₀ S x hx)).val - algebraMap k₀ _ a) =
        quadraticChar k₀ (x - a) := by
  have h : (puncturedAffineLinePointsEquiv k₀ S _ (puncturedAffineLinePoint k₀ S x hx)).val =
      algebraMap k₀ (Lₙ 1) x := fieldPointsEquiv_puncturedAffineLinePoint k₀ S x hx
  let e := RingEquiv.ofBijective (algebraMap k₀ (Lₙ 1))
    (Algebra.finrank_eq_one_iff_bijective_algebraMap.mp
      (FiniteField.finrank_galoisExtension k₀ 1 one_ne_zero))
  rw [h, ← map_sub]
  change quadraticChar (Lₙ 1) (e (x - a)) = _
  simp only [quadraticChar_apply, quadraticCharFun, map_eq_zero_iff e e.injective,
    IsSquare.map_iff e]

theorem traceFunction_shiftKummerOnPunctured (x : k₀) (hx : x ∉ S) :
    (Fₛ).traceFunction 1 (puncturedAffineLinePoint k₀ S x hx) =
      (quadraticChar k₀ (x - y) : PadicAlgCl l) := by
  classical
  have : Finite (Lₙ 1) := Module.finite_of_finite k₀
  let := Fintype.ofFinite (Lₙ 1)
  rw [traceFunction_shiftKummerOnPunctured_extension k₀ l S y hy one_ne_zero,
    quadraticChar_one_extension]

theorem traceFunction_maskKummerOnPunctured (x : k₀) (hx : x ∉ S) :
    (Fₘ).traceFunction 1 (puncturedAffineLinePoint k₀ S x hx) =
      ∏ z ∈ Z, (quadraticChar k₀ (x - z) : PadicAlgCl l) := by
  classical
  have : Finite (Lₙ 1) := Module.finite_of_finite k₀
  let := Fintype.ofFinite (Lₙ 1)
  rw [traceFunction_maskKummerOnPunctured_extension k₀ l S Z hZ one_ne_zero]
  exact Finset.prod_congr rfl fun z _ ↦ congrArg Int.cast (quadraticChar_one_extension k₀ S x hx z)

theorem map_traceFunction_maskKummerOnPunctured (ι : PadicAlgCl l →+* ℂ)
    (x : k₀) (hx : x ∉ S) :
    ι ((Fₘ).traceFunction 1 (puncturedAffineLinePoint k₀ S x hx)) = (mask Z x : ℂ) := by
  simp only [traceFunction_maskKummerOnPunctured, mask, map_prod, map_intCast,
    Complex.ofReal_prod, Complex.ofReal_intCast]

theorem norm_sum_quadraticChar_shift_le_finrank_h1 (ι : PadicAlgCl l →+* ℂ) :
    ‖∑ x ∈ Finset.univ.filter (· ∉ S), (quadraticChar k₀ (x - y) : ℂ)‖ ≤
      (Module.finrank (PadicAlgCl l) ((Fₛ).compactlySupportedCohomology 1).carrier : ℝ) *
        Real.sqrt (Fintype.card k₀ : ℝ) := by
  have h := norm_sum_puncturedAffineLine_le_finrank_h1 (isLisse_shiftKummerOnPunctured k₀ l S y hy)
    (subsingleton_geometricCoinvariants_shiftKummer k₀ l S y hy)
    (isPunctuallyPureOfWeight_shiftKummerOnPunctured k₀ l S y hy ι)
  rw [Nat.card_eq_fintype_card, zero_add, ← Real.sqrt_eq_rpow] at h
  refine le_trans (le_of_eq (congrArg norm (Finset.sum_congr rfl ?_))) h
  intro x hx
  rw [dite_eq_left (Finset.mem_filter.mp hx).2, traceFunction_shiftKummerOnPunctured, map_intCast]

end Trace

section Rank

variable (k₀ : Type u) [Field k₀] [Finite k₀] (l : ℕ) [Fact l.Prime] [Fact (ringChar k₀ ≠ l)]
  (S : Finset k₀) (y : k₀) (hy : y ∈ S) [Fact (ringChar k₀ ≠ 2)]

local notation "Fₛ" => shiftKummerOnPunctured k₀ l S y hy
local notation "B" => Spec (CommRingCat.of k₀)

theorem finrank_stalkObj_quadraticKummerPullback {U : Scheme.{u}} [U.Over (Spec (.of k₀))]
    (f : U ⟶ gmScheme k₀) [f.IsOver (Spec (.of k₀))]
    (s : Spec (.of (AlgebraicClosure k₀)) ⟶ (U ↘ B).geometricFiber) :
    Module.finrank (PadicAlgCl l) ((WeilCoefficients.toModuleCat l).obj
      ((quadraticKummerPullback l f).stalkObj s)) = 1 :=
  (ProEtale.finrank_geometricStalkFunctor_upperStar
    (Scheme.Hom.geometricFiberMap f (comp_over f B))
    (quadraticKummerSheaf k₀ l).obj.carrier s).trans
      (finrank_stalkObj_quadraticKummerSheaf k₀ l _)

/-- The datum for the affine-line Fourier transform. -/
def shiftKummerDenseOpen : WeilSheaf.LisseOnDenseOpen k₀ l where
  U := puncturedAffineLine k₀ S
  j := puncturedAffineLineIncl k₀ S
  sheaf := Fₛ
  lisse := isLisse_shiftKummerOnPunctured k₀ l S y hy

theorem isGeometricallyIrreducible_shiftKummer : (Fₛ).IsGeometricallyIrreducible := by
  have : IrreducibleSpace (puncturedAffineLine k₀ S ↘ B).geometricFiber :=
    (shiftKummerDenseOpen k₀ l S y hy).irreducibleSpace_geometricFiber
  obtain ⟨N, s, hs⟩ := WeilSheaf.exists_geometricPoints_specializes k₀ (puncturedAffineLine k₀ S)
  obtain ⟨_, i, _⟩ := hs (Classical.arbitrary _)
  exact ProEtale.IsAdicLisseSheaf.isIrreducibleAdicLocalSystem_of_finrank_eq_one
    (isLisse_shiftKummerOnPunctured k₀ l S y hy) (s i)
    (finrank_stalkObj_quadraticKummerPullback k₀ l (shiftToGm k₀ S y hy) (s i))

theorem isIrreducibleLisse_shiftKummer : (Fₛ).IsIrreducibleLisse := by
  have h := isGeometricallyIrreducible_shiftKummer k₀ l S y hy
  refine ⟨h.1, fun h₀ ↦ h.2.1 (WeilSheaf.isZero_iff_isZero_carrier.mp h₀), fun G i _ hG ↦ ?_⟩
  have : Mono i.hom.hom.f := (WeilSheaf.carrierFunctor k₀ l _).map_mono i
  rcases h.2.2 _ i.hom.hom.f this hG with hz | hi
  · exact Or.inl (WeilSheaf.isZero_iff_isZero_carrier.mpr hz)
  · exact Or.inr (WeilSheaf.isIso_of_isIso_hom_hom_f i)

open Limits ProEtale in
theorem not_isGeometricallyConstant_shiftKummer : ¬ (Fₛ).IsGeometricallyConstant := by
  have : IrreducibleSpace (puncturedAffineLine k₀ S ↘ B).geometricFiber :=
    (shiftKummerDenseOpen k₀ l S y hy).irreducibleSpace_geometricFiber
  intro hc
  obtain ⟨n, ⟨e⟩⟩ := hc.exists_iso_biproduct_unit
  have hn : 0 < n := by
    refine Nat.pos_of_ne_zero fun hn ↦
      (isGeometricallyIrreducible_shiftKummer k₀ l S y hy).2.1 ?_
    subst n
    exact ((IsZero.iff_id_eq_zero _).mpr (biproduct.hom_ext _ _ fun j ↦ j.elim0)).of_iso e
  let U := AdicSheaf.unit l (puncturedAffineLine k₀ S ↘ B).geometricFiber
  let v : U ⟶ (Fₛ).obj.carrier := biproduct.ι (fun _ : Fin n ↦ U) ⟨0, hn⟩ ≫ e.inv
  have := subsingleton_globalSections_shiftKummer k₀ l S y hy
  have hv : v = 0 := (bijective_globalSectionOfModHom (Fₛ).obj.carrier).1
    (Subsingleton.elim (α := (Fₛ).globalSections.carrier) _ _)
  have he : v ≫ e.hom ≫ biproduct.π _ ⟨0, hn⟩ = 𝟙 U := by
    unfold v
    rw [Category.assoc, Iso.inv_hom_id_assoc]
    exact biproduct.ι_π_self _ _
  rw [hv, Limits.zero_comp] at he
  exact (isIrreducibleAdicLocalSystem_unit (l := l)
    (Y := (puncturedAffineLine k₀ S ↘ B).geometricFiber)).2.1
      ((IsZero.iff_id_eq_zero _).mpr he.symm)

end Rank

section Euler

open Limits

attribute [local instance 1100] CategoryTheory.instOverClass

variable (k₀ : Type u) [Field k₀] [Finite k₀] (l : ℕ) [Fact l.Prime] [Fact (ringChar k₀ ≠ l)]
  (S : Finset k₀) (y : k₀) (hy : y ∈ S) [Fact (ringChar k₀ ≠ 2)]

local notation "B" => Spec (CommRingCat.of k₀)
local notation "Fₛ" => shiftKummerOnPunctured k₀ l S y hy

/-- On the once-punctured line all positive Frobenius powers have trace zero on
`H¹_c`, since over every extension the complete quadratic character sum vanishes. -/
theorem finrank_h1_shiftKummer_singleton (h : y ∈ ({y} : Finset k₀)) :
    Module.finrank (PadicAlgCl l)
      ((shiftKummerOnPunctured k₀ l {y} y h).compactlySupportedCohomology 1).carrier = 0 := by
  classical
  let F := shiftKummerOnPunctured k₀ l {y} y h
  let H := F.compactlySupportedCohomology 1
  refine LinearMap.finrank_eq_zero_of_trace_pow_eq_zero H.frobeniusEnd
    (LinearEquiv.isUnit_det' H.frobenius) fun n hn ↦ ?_
  let L := FiniteField.galoisExtension k₀ n
  have : Finite L := Module.finite_of_finite k₀
  let := Fintype.ofFinite L
  have hL : ringChar L ≠ 2 := by
    rw [← Algebra.ringChar_eq k₀ L]
    exact Fact.out
  have ht := sum_traceFunction_eq_neg_trace_h1 (isLisse_shiftKummerOnPunctured k₀ l {y} y h)
    (subsingleton_geometricCoinvariants_shiftKummer k₀ l {y} y h) hn
  apply neg_eq_zero.mp
  refine ht.symm.trans ?_
  let e := puncturedAffineLinePointsEquiv k₀ {y} L
  rw [← finsum_comp_equiv e.symm, finsum_eq_sum_of_fintype]
  let g := fun x : L ↦ (quadraticChar L (x - algebraMap k₀ L y) : PadicAlgCl l)
  calc
    _ = ∑ x : {x : L // ∀ a ∈ ({y} : Finset k₀), x ≠ algebraMap k₀ L a}, g x.val := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [traceFunction_shiftKummerOnPunctured_extension k₀ l {y} y h hn, e.apply_symm_apply]
    _ = ∑ x : L, g x := by
      rw [← Finset.sum_subtype (Finset.univ.filter
        (fun x : L ↦ ∀ a ∈ ({y} : Finset k₀), x ≠ algebraMap k₀ L a)) (by simp)]
      refine Finset.sum_filter_of_ne fun x _ hx a ha ↦ ?_
      rw [Finset.mem_singleton.mp ha]
      exact fun he ↦ hx (by simp only [g, he, sub_self, quadraticChar_zero, Int.cast_zero])
    _ = 0 := by
      refine (Equiv.sum_comp (Equiv.subRight (algebraMap k₀ L y))
        (fun x : L ↦ (quadraticChar L x : PadicAlgCl l))).trans ?_
      rw [← Int.cast_sum, quadraticChar_sum_zero hL, Int.cast_zero]

/-- Each rational point of the common open contributes one to the Euler characteristic. -/
private theorem eulerChar_point (i : B ⟶ puncturedAffineLine k₀ S) [i.IsOver B] :
    compactlySupportedEulerChar ((WeilSheaf.upperStar i).obj Fₛ) = 1 := by
  have : IsIso (B ↘ B) := inferInstanceAs (IsIso (𝟙 _))
  have : IsIso (B ↘ B).geometricFiberToAlgebraicClosure :=
    pullback_snd_iso_of_left_iso _ _
  let s := inv (B ↘ B).geometricFiberToAlgebraicClosure
  let G := (WeilSheaf.upperStar i).obj Fₛ
  have h : Module.finrank (PadicAlgCl l) G.globalSections.carrier = 1 := by
    refine (WeilCoefficients.linearEquivOfIso
      (asIso (G.globalSectionsToStalkObj s))).finrank_eq.trans ?_
    refine (ProEtale.finrank_geometricStalkFunctor_upperStar
      (Scheme.Hom.geometricFiberMap i (comp_over i B)) (Fₛ).obj.carrier s).trans ?_
    exact finrank_stalkObj_quadraticKummerPullback k₀ l (shiftToGm k₀ S y hy) _
  rw [compactlySupportedEulerChar_spec, h, Nat.cast_one]

/-- Removing one additional rational point subtracts its stalk rank. -/
private theorem eulerChar_insert [DecidableEq k₀] (a : k₀) (ha : a ∉ S)
    (hy' : y ∈ insert a S) :
    compactlySupportedEulerChar Fₛ =
      compactlySupportedEulerChar (shiftKummerOnPunctured k₀ l (insert a S) y hy') + 1 := by
  obtain ⟨j, i, hj, _, _, _, _, _, hij⟩ := exists_puncturedAffineLine_insert k₀ ha
  have heq : j ≫ shiftToGm k₀ S y hy = shiftToGm k₀ (insert a S) y hy' := by
    apply (cancel_mono (gmOpen k₀).ι).mp
    rw [Category.assoc, shiftToGm_ι, ← Category.assoc, hj, shiftToGm_ι]
  obtain ⟨e⟩ : Nonempty ((WeilSheaf.upperStar j).obj Fₛ ≅
      shiftKummerOnPunctured k₀ l (insert a S) y hy') :=
    iso_pullback_of_comp k₀ l j
      (shiftToGm k₀ S y hy) (shiftToGm k₀ (insert a S) y hy') heq Fₛ
      (shiftKummerOnPunctured k₀ l (insert a S) y hy') rfl rfl
  rw [compactlySupportedEulerChar_openClosed j i hij Fₛ, compactlySupportedEulerChar_congr e,
    eulerChar_point]

theorem compactlySupportedEulerChar_shiftKummer :
    compactlySupportedEulerChar Fₛ = 1 - (S.card : ℤ) := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases h : S = {y}
    · subst S
      have := subsingleton_compactlySupportedCohomology_two_of_subsingleton_coinvariants
        (isLisse_shiftKummerOnPunctured k₀ l {y} y hy)
        (subsingleton_geometricCoinvariants_shiftKummer k₀ l {y} y hy)
      rw [compactlySupportedEulerChar_curve (isLisse_shiftKummerOnPunctured k₀ l {y} y hy),
        Module.finrank_zero_of_subsingleton, finrank_h1_shiftKummer_singleton,
        Finset.card_singleton, Nat.cast_one, Nat.cast_zero, sub_self, sub_self]
    obtain ⟨a, ha, hay⟩ : ∃ a ∈ S, a ≠ y := by
      by_contra! he
      exact h (Finset.Subset.antisymm (fun a ha ↦ Finset.mem_singleton.mpr (he a ha))
        (Finset.singleton_subset_iff.mpr hy))
    have hy' := Finset.mem_erase.mpr ⟨hay.symm, hy⟩
    have hrec := ih (S.erase a) (Finset.erase_ssubset ha) hy'
    generalize hT : S.erase a = T at hy' hrec
    have ha' : a ∉ T := by
      rw [← hT]
      exact Finset.notMem_erase _ _
    have hS : S = insert a T := by rw [← hT, Finset.insert_erase ha]
    clear ih hT
    subst S
    have he := eulerChar_insert k₀ l T y hy' a ha' hy
    rw [Finset.card_insert_of_notMem ha']
    omega

theorem finrank_h1_shiftKummer_eq :
    Module.finrank (PadicAlgCl l) ((Fₛ).compactlySupportedCohomology 1).carrier = S.card - 1 := by
  have := subsingleton_compactlySupportedCohomology_two_of_subsingleton_coinvariants
    (isLisse_shiftKummerOnPunctured k₀ l S y hy)
    (subsingleton_geometricCoinvariants_shiftKummer k₀ l S y hy)
  have he := compactlySupportedEulerChar_shiftKummer k₀ l S y hy
  rw [compactlySupportedEulerChar_curve (isLisse_shiftKummerOnPunctured k₀ l S y hy),
    Module.finrank_zero_of_subsingleton, Nat.cast_zero] at he
  omega

end Euler

section Bound

variable (k₀ : Type u) [Field k₀] [Fintype k₀] [DecidableEq k₀]
  (S : Finset k₀) (y : k₀) (hy : y ∈ S)

include hy in
/-- The Weil II bound, with the first Betti number computed by excision. -/
theorem norm_sum_quadraticChar_shift_le_of_embedding
    (l : ℕ) [Fact l.Prime] [Fact (ringChar k₀ ≠ l)] [Fact (ringChar k₀ ≠ 2)]
    (ι : PadicAlgCl l →+* ℂ) :
    ‖∑ x ∈ Finset.univ.filter (· ∉ S), (quadraticChar k₀ (x - y) : ℂ)‖ ≤
      ((S.card - 1 : ℕ) : ℝ) * Real.sqrt (Fintype.card k₀ : ℝ) := by
  have h := norm_sum_quadraticChar_shift_le_finrank_h1 k₀ l S y hy ι
  rwa [finrank_h1_shiftKummer_eq] at h

include hy in
/-- Odd characteristic permits the auxiliary prime two. The estimate therefore needs
no choice of coefficients or embedding in its statement. -/
theorem norm_sum_quadraticChar_shift_le (hK : ringChar k₀ ≠ 2) :
    ‖∑ x ∈ Finset.univ.filter (· ∉ S), (quadraticChar k₀ (x - y) : ℂ)‖ ≤
      ((S.card - 1 : ℕ) : ℝ) * Real.sqrt (Fintype.card k₀ : ℝ) := by
  have : Fact (ringChar k₀ ≠ 2) := ⟨hK⟩
  obtain ⟨ι⟩ := PadicAlgCl.nonempty_ringHom_complex 2
  exact norm_sum_quadraticChar_shift_le_of_embedding k₀ S y hy 2 ι

end Bound

section Nonexceptional

open ProEtale Limits

variable {k₀ : Type u} [Field k₀] [Finite k₀] {l : ℕ} [Fact l.Prime] [Fact (ringChar k₀ ≠ l)]
  (D : WeilSheaf.LisseOnDenseOpen k₀ l) (ψ : AddChar k₀ (PadicAlgCl l))

/-- For a geometrically irreducible sheaf a linear constituent is the entire sheaf. -/
private theorem iso_linearCharacter (hG : D.sheaf.IsGeometricallyIrreducible)
    (a : AlgebraicClosure k₀) (h : D.sheaf.HasLinearArtinSchreierConstituent ψ a D.j) :
    Nonempty (D.sheaf.obj.carrier ≅ D.linearCharacter ψ a) := by
  have := D.irreducibleSpace_geometricFiber
  have hM : IsIrreducibleAdicLocalSystem D.sheaf.obj.carrier := hG
  have hA := D.isIrreducibleAdicLocalSystem_linearCharacter ψ a
  obtain ⟨N, i, p, hN, hi, hp⟩ := h
  have hp' : p ≠ 0 := fun he ↦ hA.2.1 (IsZero.of_epi_eq_zero p he)
  have := hM.isIso_of_mono hN (fun hz ↦ hp' (hz.eq_of_src _ _)) i
  have := (hM.of_iso (asIso i).symm).isIso_of_ne_zero hA p hp'
  exact ⟨(asIso i).symm ≪≫ asIso p⟩

/-- A self-dual linear character has slope killed by two. -/
private theorem add_self_eq_zero_of_iso_linearCharacter (hψ : ψ ≠ 1)
    (hG : D.sheaf.IsGeometricallyIrreducible) (d : D.sheaf.dual D.lisse ≅ D.sheaf)
    (a : AlgebraicClosure k₀) (e : D.sheaf.obj.carrier ≅ D.linearCharacter ψ a) :
    a + a = 0 := by
  have := D.irreducibleSpace_geometricFiber
  let M := D.sheaf.obj.carrier
  let U := AdicSheaf.unit l (D.U ↘ Spec (.of k₀)).geometricFiber
  let b : M ≅ (AdicSheaf.ihom M).obj U :=
    (WeilSheaf.carrierFunctor k₀ l D.U).mapIso d.symm
  have : Nontrivial (M ⟶ (AdicSheaf.ihom M).obj U) :=
    ⟨b.hom, 0, fun hz ↦ hG.2.1 (IsZero.of_mono_eq_zero b.hom hz)⟩
  have : Nontrivial ((Mod.tensorLeft M).obj M ⟶ U) :=
    ((Mod.ihomAdjunction M).homEquiv M U).nontrivial
  let t : (Mod.tensorLeft M).obj M ≅ D.linearCharacter ψ (a + a) :=
    (Mod.tensorLeftMapIso e).app M ≪≫ (Mod.tensorLeft _).mapIso e ≪≫
      D.tensorLeftLinearCharacterIso ψ a a
  obtain ⟨z⟩ := D.nonempty_iso_geometricConstituent_zero ψ
  obtain ⟨f, hf⟩ := exists_ne (0 : (Mod.tensorLeft M).obj M ⟶ U)
  have ht := (D.isIrreducibleAdicLocalSystem_linearCharacter ψ (a + a)).of_iso t.symm
  have := ht.isIso_of_ne_zero ((D.isIrreducibleAdicLocalSystem_linearCharacter ψ 0).of_iso z) f hf
  by_contra ha
  exact (D.isEmpty_iso_linearCharacter ψ hψ ha).false (t.symm ≪≫ asIso f ≪≫ z.symm)

/-- In odd characteristic a self-dual, geometrically irreducible nonconstant sheaf
cannot have a geometric linear Artin–Schreier constituent. -/
theorem isNonexceptional_of_selfDual (hK : ringChar k₀ ≠ 2) (hψ : ψ ≠ 1)
    (hI : D.sheaf.IsIrreducibleLisse) (hG : D.sheaf.IsGeometricallyIrreducible)
    (hc : ¬ D.IsGeometricallyConstant) (d : D.sheaf.dual D.lisse ≅ D.sheaf) :
    D.sheaf.IsNonexceptional ψ D.j := by
  intro a h
  obtain ⟨e⟩ := iso_linearCharacter D ψ hG a h
  have h2 := add_self_eq_zero_of_iso_linearCharacter D ψ hψ hG d a e
  have hchar : ringChar (AlgebraicClosure k₀) ≠ 2 := by
    rwa [← Algebra.ringChar_eq k₀ (AlgebraicClosure k₀)]
  have ha := (Ring.eq_self_iff_eq_zero_of_char_ne_two hchar).mp (neg_eq_iff_add_eq_zero.mpr h2)
  subst a
  exact hc (D.isGeometricallyConstant_of_hasLinearArtinSchreierConstituent_zero ψ hI h)

variable (k₀ l) [Fact (ringChar k₀ ≠ 2)] (S : Finset k₀) (y : k₀) (hy : y ∈ S)
  {ψ : AddChar k₀ (PadicAlgCl l)}

theorem isNonexceptional_shiftKummer (hψ : ψ ≠ 1) :
    (shiftKummerOnPunctured k₀ l S y hy).IsNonexceptional ψ (puncturedAffineLineIncl k₀ S) :=
  isNonexceptional_of_selfDual (shiftKummerDenseOpen k₀ l S y hy) ψ Fact.out hψ
    (isIrreducibleLisse_shiftKummer k₀ l S y hy)
    (isGeometricallyIrreducible_shiftKummer k₀ l S y hy)
    (not_isGeometricallyConstant_shiftKummer k₀ l S y hy)
    (nonempty_iso_dual_shiftKummerOnPunctured k₀ l S y hy).some

theorem isFourierNonexceptional_shiftKummer (hψ : ψ ≠ 1) :
    (shiftKummerDenseOpen k₀ l S y hy).IsFourierNonexceptional ψ :=
  (shiftKummerDenseOpen k₀ l S y hy).isFourierNonexceptional_of_isNonexceptional ψ
    (isIrreducibleLisse_shiftKummer k₀ l S y hy) (isNonexceptional_shiftKummer k₀ l S y hy hψ)

end Nonexceptional

end Paley.Arithmetic.QuadraticGauss
