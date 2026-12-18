/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.QuadraticKummerSheaf
public import Paley.Arithmetic.LegendreSymPower
public import Paley.Quartet.PairChartMixed
public import WeilConjectures.WeilSheaf.ArtinSchreierTrace
public import WeilConjectures.WeilSheaf.StalkOpenImmersion
public import WeilConjectures.WeilSheaf.UpperStarId
public import WeilConjectures.WeilSheaf.ArtinSchreierMul
public import WeilConjectures.SixFunctors.ProEtale.Adic.IrreducibleLisseQuotients

/-!
# Multiplicative Kummer lines and the signed Mellin sum

We split the Lang cover of the multiplicative group by the ratio of the two coordinates.
The deck character determines the Frobenius action via the norm of the parameter.
On the Legendre base the two character factors give the signed Mellin observable.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry Polynomial
open scoped ProEtale

namespace Paley.Arithmetic.MellinSheaf

open QuadraticKummer

variable (k₀ : Type u) [Field k₀] [Finite k₀]

local notation "base₀" => Spec (CommRingCat.of k₀)
local notation "affCoord" => AffineSpace.coord base₀ PUnit.unit
local notation "deg₀" => (Nat.card k₀ - 1)

lemma degree_pos : 0 < deg₀ := by
  let := Fintype.ofFinite k₀
  rw [Nat.card_eq_fintype_card]
  exact Nat.sub_pos_of_lt Fintype.one_lt_card

lemma degree_ne_zero : (↑deg₀ : k₀) ≠ 0 := by
  let := Fintype.ofFinite k₀
  rw [Nat.card_eq_fintype_card, Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr Fintype.card_ne_zero),
    FiniteField.cast_card_eq_zero, Nat.cast_one, zero_sub]
  exact neg_ne_zero.mpr one_ne_zero

/-- The Lang cover of the multiplicative group. -/
def gmPow : gmScheme k₀ ⟶ gmScheme k₀ :=
  gmOfUnit k₀ (gmCoord k₀ ^ deg₀) ((gmCoord_unit k₀).pow deg₀)

instance : (gmPow k₀).IsOver base₀ := by unfold gmPow; infer_instance

omit [Finite k₀] in
@[simp]
lemma gmPow_coord : (gmPow k₀).appTop (gmCoord k₀) = gmCoord k₀ ^ deg₀ :=
  gmOfUnit_coord _ _ _

omit [Finite k₀] in
private lemma polynomialMap_pow_coord :
    (affineLine.polynomialMap (X ^ deg₀ : k₀[X])).appTop affCoord = affCoord ^ deg₀ := by
  let e := affineLine.isoSpecPolynomial k₀
  have hinj : Function.Injective e.inv.appTop := by
    intro x y h
    have h' := congrArg (fun z ↦ e.hom.appTop z) h
    simpa only [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, e.hom_inv_id,
      Scheme.Hom.id_appTop, CommRingCat.id_apply] using h'
  apply hinj
  rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, map_pow]
  simp only [e, affineLine.polynomialMap, Iso.inv_hom_id_assoc]
  rw [affineLine.isoSpecPolynomial_inv, Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop,
    CommRingCat.comp_apply, CommRingCat.comp_apply, AffineSpace.SpecIso_inv_appTop_coord,
    ← CommRingCat.comp_apply, ← CommRingCat.comp_apply,
    ← Scheme.ΓSpecIso_inv_naturality, ← Scheme.ΓSpecIso_inv_naturality]
  rw [CommRingCat.comp_apply, CommRingCat.comp_apply]
  change (Scheme.ΓSpecIso (.of k₀[X])).inv
      (MvPolynomial.aeval (R := k₀) (fun _ : PUnit.{u + 1} ↦ X ^ deg₀ : _ → k₀[X])
        (MvPolynomial.X PUnit.unit)) =
    (Scheme.ΓSpecIso (.of k₀[X])).inv
      (MvPolynomial.uniqueAlgEquiv k₀ PUnit.{u + 1} (MvPolynomial.X PUnit.unit)) ^ deg₀
  simp

lemma gmPow_pullback :
    IsPullback (gmPow k₀) (gmOpen k₀).ι (gmOpen k₀).ι
      (affineLine.polynomialMap (X ^ deg₀ : k₀[X])) := by
  apply IsOpenImmersion.isPullback
  · refine AffineSpace.hom_ext (by simp only [comp_over]) fun _ ↦ ?_
    rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, polynomialMap_pow_coord,
      map_pow, Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
    exact (gmPow_coord k₀).symm
  · rw [Scheme.Opens.opensRange_ι, gmOpen, Scheme.preimage_basicOpen_top,
      polynomialMap_pow_coord, Scheme.basicOpen_pow _ _ (degree_pos k₀)]

instance isFinite_gmPow : IsFinite (gmPow k₀) :=
  MorphismProperty.of_isPullback (gmPow_pullback k₀).flip
    (affineLine.isFinite_polynomialMap (monic_X_pow deg₀) (by simpa using (degree_pos k₀)))

instance etale_gmPow : Etale (gmPow k₀) := by
  let p := affineLine.polynomialMap (X ^ deg₀ : k₀[X])
  have : Etale (p ∣_ gmOpen k₀) := by
    refine affineLine.etale_morphismRestrict_polynomialMap (monic_X_pow deg₀)
      (by simpa using (degree_pos k₀)) ?_
    intro x hx
    rw [Scheme.Hom.mem_preimage, gmOpen, affineLine.polynomialMap_mem_basicOpen_iff] at hx
    change derivative (X ^ deg₀ : k₀[X]) ∉ ((affineLine.isoSpecPolynomial k₀).hom x).asIdeal
    rw [derivative_X_pow]
    have hu : IsUnit (C (↑deg₀ : k₀)) := by
      exact (isUnit_iff_ne_zero.mpr (degree_ne_zero k₀)).map (C : k₀ →+* k₀[X])
    intro h
    apply hx
    rw [← Nat.sub_add_cancel (degree_pos k₀), pow_succ']
    exact Ideal.mul_mem_left _ _ ((Ideal.unit_mul_mem_iff_mem _ hu).mp (by simpa using h))
  rw [← IsPullback.isoIsPullback_hom_fst _ _ (gmPow_pullback k₀)
    (isPullback_morphismRestrict p (gmOpen k₀))]
  infer_instance

instance surjective_gmPow : Surjective (gmPow k₀) := by
  have : IrreducibleSpace (gmScheme k₀) :=
    GeometricallyIrreducible.irreducibleSpace (gmScheme k₀ ↘ base₀) (gmScheme k₀ ↘ base₀).isOpenMap
  exact ⟨Set.range_eq_univ.mp (IsClopen.eq_univ
    ⟨(gmPow k₀).isClosedMap.isClosed_range, (gmPow k₀).isOpenMap.isOpen_range⟩
    (Set.range_nonempty _))⟩

section DeckMaps

omit [Finite k₀]

/-- The units, written additively for the split torsor API. -/
abbrev Gal := Additive k₀ˣ

/-- The constant function with value `c`. -/
def scalar : k₀ →+* Γ(gmScheme k₀, ⊤) :=
  (gmScheme k₀ ↘ base₀).appTop.hom.comp (Scheme.ΓSpecIso (.of k₀)).inv.hom

/-- Multiplication by a unit on the punctured line. -/
def dilate (g : Gal k₀) : gmScheme k₀ ⟶ gmScheme k₀ :=
  gmOfUnit k₀ (scalar k₀ g.toMul * gmCoord k₀)
    ((g.toMul.isUnit.map (scalar k₀)).mul (gmCoord_unit k₀))

instance (g : Gal k₀) : (dilate k₀ g).IsOver base₀ := by unfold dilate; infer_instance

lemma dilate_coord (g : Gal k₀) :
    (dilate k₀ g).appTop (gmCoord k₀) = scalar k₀ g.toMul * gmCoord k₀ :=
  gmOfUnit_coord _ _ _

lemma dilate_scalar (g : Gal k₀) (c : k₀) :
    (dilate k₀ g).appTop (scalar k₀ c) = scalar k₀ c := by
  unfold scalar
  simp only [RingHom.comp_apply, ← CommRingCat.comp_apply,
    ← Scheme.Hom.comp_appTop, comp_over]

lemma dilate_add (g h : Gal k₀) : dilate k₀ (g + h) = dilate k₀ g ≫ dilate k₀ h := by
  apply gm_ext k₀ (by simp only [comp_over])
  rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, dilate_coord, dilate_coord,
    map_mul, dilate_scalar, dilate_coord,
    show (g + h).toMul = g.toMul * h.toMul from rfl, Units.val_mul, map_mul]
  ring

lemma dilate_zero : dilate k₀ 0 = 𝟙 _ := by
  apply gm_ext k₀ (by simp only [comp_over])
  simp [dilate_coord]

/-- The automorphism of the cover indexed by a unit. -/
def deck (g : Gal k₀) : gmScheme k₀ ≅ gmScheme k₀ where
  hom := dilate k₀ g
  inv := dilate k₀ (-g)
  hom_inv_id := by rw [← dilate_add, add_neg_cancel, dilate_zero]
  inv_hom_id := by rw [← dilate_add, neg_add_cancel, dilate_zero]

instance (g : Gal k₀) : (deck k₀ g).hom.IsOver base₀ :=
  inferInstanceAs ((dilate k₀ g).IsOver base₀)

lemma deck_add (g h : Gal k₀) :
    (deck k₀ (g + h)).hom = (deck k₀ g).hom ≫ (deck k₀ h).hom := dilate_add k₀ g h

end DeckMaps

lemma deck_comp (g : Gal k₀) : (deck k₀ g).hom ≫ gmPow k₀ = gmPow k₀ := by
  let := Fintype.ofFinite k₀
  apply gm_ext k₀ (by simp only [comp_over])
  rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, gmPow_coord, map_pow]
  change (dilate k₀ g).appTop (gmCoord k₀) ^ deg₀ = _
  rw [dilate_coord, mul_pow, ← map_pow, Nat.card_eq_fintype_card,
    FiniteField.pow_card_sub_one_eq_one _ g.toMul.ne_zero, map_one, one_mul]

/-- The ratio of the two lifts is a unit fixed by the field Frobenius. Its Lagrange
idempotents split the fiber product into the graphs of the deck transformations. -/
theorem isTorsorSplit_gmPow :
    ProEtale.IsTorsorSplit (gmPow k₀) (deck k₀) (deck_comp k₀) := by
  classical
  let := Fintype.ofFinite k₀
  let p := gmPow k₀
  let W := pullback p p
  let f := pullback.fst p p
  let j := pullback.snd p p
  let a : Γ(W, ⊤) := f.appTop (gmCoord k₀)
  let b : Γ(W, ⊤) := j.appTop (gmCoord k₀)
  have ha : IsUnit a := (gmCoord_unit k₀).map f.appTop.hom
  have hb : IsUnit b := (gmCoord_unit k₀).map j.appTop.hom
  let r : Γ(W, ⊤) := b * ↑ha.unit⁻¹
  have hr : r * a = b := by rw [show a = ha.unit.val from rfl, mul_assoc,
    Units.inv_mul, mul_one]
  have hrq : r ^ Fintype.card k₀ = r := by
    have h := congrArg (fun z ↦ z.appTop (gmCoord k₀))
      (pullback.condition (f := gmPow k₀) (g := gmPow k₀))
    rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
      CommRingCat.comp_apply, gmPow_coord, map_pow, map_pow] at h
    have h1 : r ^ deg₀ = 1 := (ha.pow deg₀).mul_right_cancel (by
      rw [← mul_pow, hr, one_mul]; exact h.symm)
    rw [Nat.card_eq_fintype_card] at h1
    conv_lhs => arg 2; rw [← Nat.sub_add_cancel (show 1 ≤ Fintype.card k₀ from Fintype.card_pos)]
    rw [pow_succ, h1, one_mul]
  let ψ := f.appTop.hom.comp (scalar k₀)
  let E := FiniteField.lagrangeAt ψ r
  let s (g : Gal k₀) : gmScheme k₀ ⟶ W :=
    pullback.lift (𝟙 _) (deck k₀ g).hom (by simp [p, deck_comp])
  have sf (g) : s g ≫ f = 𝟙 _ := pullback.lift_fst _ _ _
  have sj (g) : s g ≫ j = dilate k₀ g := pullback.lift_snd _ _ _
  have key (g : Gal k₀) : IsOpenImmersion (s g) ∧
      Set.range (s g) = W.basicOpen (E g.toMul) := by
    refine isOpenImmersion_and_range_eq_of_section f _ (sf g) _ ?_ ?_
    · have hψ : (s g).appTop.hom.comp ψ = scalar k₀ := by
        ext c
        change (s g).appTop (f.appTop (scalar k₀ c)) = _
        rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, sf,
          Scheme.Hom.id_appTop, CommRingCat.id_apply]
      have hrg : (s g).appTop r = scalar k₀ g.toMul := by
        have h := congrArg (s g).appTop hr
        unfold a b at h
        rw [map_mul, ← CommRingCat.comp_apply, ← CommRingCat.comp_apply,
          ← Scheme.Hom.comp_appTop, ← Scheme.Hom.comp_appTop, sf, sj,
          Scheme.Hom.id_appTop, CommRingCat.id_apply, dilate_coord] at h
        exact (gmCoord_unit k₀).mul_right_cancel h
      rw [Scheme.preimage_basicOpen_top]
      unfold E
      rw [FiniteField.map_lagrangeAt, hψ, hrg, FiniteField.lagrangeAt_self, Scheme.basicOpen_one]
    · apply pullback.hom_ext
      · rw [Category.assoc, Category.assoc, sf, Category.comp_id]
      rw [Category.assoc, Category.assoc, sj]
      apply gm_ext k₀
      · have hfj : f ≫ gmScheme k₀ ↘ base₀ = j ≫ gmScheme k₀ ↘ base₀ := by
          rw [← comp_over p base₀, ← Category.assoc, ← Category.assoc, pullback.condition]
        rw [Category.assoc, Category.assoc, comp_over, hfj, Category.assoc]
      let i := (W.basicOpen (E g.toMul)).ι
      have hz := congrArg i.appTop (FiniteField.lagrangeAt_mul_sub ψ hrq g.toMul)
      rw [map_mul, map_zero] at hz
      have hu : IsUnit (i.appTop (E g.toMul)) := Scheme.isUnit_ι_appTop_basicOpen _ _
      have he := hu.mul_right_eq_zero.mp hz
      rw [map_sub, sub_eq_zero] at he
      simp only [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, dilate_coord, map_mul]
      change i.appTop (ψ g.toMul) * i.appTop a = i.appTop b
      rw [← he, ← map_mul, hr]
  have := fun g ↦ (key g).1
  have hR (g : Gal k₀) : (s g).opensRange = W.basicOpen (E g.toMul) :=
    TopologicalSpace.Opens.ext (by rw [Scheme.Hom.coe_opensRange, (key g).2])
  have hc : (⨆ g, (s g).opensRange) = ⊤ := by
    simp_rw [hR]
    apply top_unique
    refine (Scheme.iSup_basicOpen_eq_top_of_sum_eq_one E
      (FiniteField.sum_lagrangeAt ψ r)).symm.le.trans ?_
    refine iSup_le fun c ↦ ?_
    by_cases h : c = 0
    · subst c
      have he := FiniteField.lagrangeAt_mul_sub ψ hrq 0
      rw [map_zero, sub_zero] at he
      have hru : IsUnit r := hb.mul (ha.unit⁻¹).isUnit
      rw [show E 0 = 0 from hru.mul_left_eq_zero.mp he, Scheme.basicOpen_zero]
      exact bot_le
    · exact le_iSup (fun g : Gal k₀ ↦ W.basicOpen (E g.toMul)) (Additive.ofMul (Units.mk0 c h))
  have h := nonempty_isColimit_cofanMk_of s hc (by
    intro g h hne
    simp only [Function.onFun, hR, disjoint_iff, ← Scheme.basicOpen_mul, E]
    rw [FiniteField.lagrangeAt_mul_lagrangeAt ψ hrq
      (c := (g.toMul : k₀)) (c' := (h.toMul : k₀))
      (fun he ↦ hne (congrArg Additive.ofMul (Units.ext he))), Scheme.basicOpen_zero])
  rw [Cofan.nonempty_isColimit_iff_isIso_sigmaDesc, cofan_mk_inj] at h
  exact h

section Lines

variable (l : ℕ) [Fact l.Prime]

local notation "π₀" => gmPow k₀
local notation "πg" => Scheme.Hom.geometricFiberMap π₀ (comp_over π₀ base₀)
local notation "τg" => geometricTorsorAut k₀ (deck k₀)
local notation "hτg" => geometricTorsorAut_comp k₀ π₀ (deck k₀) (deck_comp k₀)

omit [Finite k₀] in
private lemma geometric_add (g h : (Gal k₀)) :
    (τg (g + h)).hom = (τg g).hom ≫ (τg h).hom := by
  simp only [Scheme.Hom.geometricFiberMapIso_hom]
  rw [← Scheme.Hom.geometricFiberMap_comp]
  exact Scheme.Hom.geometricFiberMap_congr (deck_add k₀ g h) _ _

local instance etale_geom : Etale πg :=
  Scheme.Hom.geometricFiberMap_of_isStableUnderBaseChange (P := @Etale) π₀ _
    (etale_gmPow k₀)

local instance surj_geom : Surjective πg :=
  Scheme.Hom.geometricFiberMap_of_isStableUnderBaseChange (P := @Surjective) π₀ _
    (surjective_gmPow k₀)

local instance finite_geom : IsFinite πg :=
  Scheme.Hom.geometricFiberMap_of_isStableUnderBaseChange (P := @IsFinite) π₀ _
    (isFinite_gmPow k₀)

private lemma geometric_split : ProEtale.IsTorsorSplit πg τg hτg :=
  (isTorsorSplit_gmPow k₀).of_isPullback (Scheme.Hom.isPullback_geometricFiberMap π₀ _).flip
    _ hτg fun g ↦ Scheme.Hom.geometricFiberMap_comp_geometricFiberProj _
      (comp_over (deck k₀ g).hom _)

open ProEtaleWeilSheaf

/-- The action of a deck transformation on the pushforward of the constant sheaf. -/
abbrev deckMap (g : (Gal k₀)) :=
  ProEtaleWeilSheaf.torsorTranslation (k₀ := k₀) (l := l) π₀ (deck k₀) (deck_comp k₀) g

lemma deckMap_comp (g h : (Gal k₀)) :
    deckMap k₀ l g ≫ deckMap k₀ l h = deckMap k₀ l (g + h) :=
  Endofunctor.IsoAlgebra.hom_ext
    (ProEtale.torsorTranslation_comp πg τg hτg (geometric_add k₀) g h)

private lemma gal_card_ne : (Nat.card (Gal k₀) : PadicAlgCl l) ≠ 0 :=
  Nat.cast_ne_zero.mpr Nat.card_pos.ne'

/-- Restriction of a multiplicative character to the deck group. -/
def character (η : MulChar k₀ (PadicAlgCl l)) : AddChar (Gal k₀) (PadicAlgCl l) where
  toFun g := η g.toMul
  map_zero_eq_one' := η.map_one
  map_add_eq_mul' g h := map_mul η (g.toMul : k₀) (h.toMul : k₀)

variable (η : MulChar k₀ (PadicAlgCl l))

local notation "A₀" => ProEtaleWeilSheaf.torsorPushforward k₀ l π₀
local notation "χ₀" => character k₀ l η
local notation "e₀" => ProEtaleWeilSheaf.torsorIdempotent (k₀ := k₀) (l := l) π₀
  (deck k₀) (deck_comp k₀) χ₀

private lemma projector_deck (g : Gal k₀) :
    e₀ ≫ deckMap k₀ l g = smulEnd (χ₀ g) _ ≫ e₀ := by
  let := Fintype.ofFinite (Gal k₀)
  rw [torsorIdempotent, Preadditive.sum_comp, Preadditive.comp_sum]
  refine Fintype.sum_equiv (Equiv.addRight g) _ _ fun h ↦ ?_
  rw [Equiv.coe_addRight, Category.assoc, deckMap_comp, ← Category.assoc, smulEnd_smulEnd,
    mul_assoc, ← AddChar.map_add_eq_mul, neg_add, add_assoc,
    neg_add_cancel, add_zero]

variable [Fact (ringChar k₀ ≠ l)]

/-- Pushforward of the constant sheaf under the Lang cover. -/
abbrev langPushforward : WeilSheaf k₀ l (gmScheme k₀) :=
  (WeilSheaf.lowerStar π₀).obj (WeilSheaf.adicConstant k₀ l _)

local notation "P₀" => langPushforward k₀ l

/-- The character projector on the pushforward. -/
def kummerProjector : P₀ ⟶ P₀ := ObjectProperty.homMk e₀

lemma kummerProjector_comp :
    kummerProjector k₀ l η ≫ kummerProjector k₀ l η = kummerProjector k₀ l η :=
  ObjectProperty.hom_ext _ (comp_torsorIdempotent π₀ (deck k₀) (deck_comp k₀)
    χ₀ (gal_card_ne k₀ l) e₀ (projector_deck k₀ l η))

/-- The Kummer line attached to a multiplicative character. -/
def kummerSheaf : WeilSheaf k₀ l (gmScheme k₀) := image (kummerProjector k₀ l η)

local notation "K₀" => kummerSheaf k₀ l η

/-- Inclusion of the character summand. -/
def inclusion : K₀ ⟶ P₀ := image.ι (kummerProjector k₀ l η)

/-- Projection onto the character summand. -/
def projection : P₀ ⟶ K₀ := factorThruImage (kummerProjector k₀ l η)

@[reassoc]
lemma projection_inclusion :
    projection k₀ l η ≫ inclusion k₀ l η = kummerProjector k₀ l η := image.fac _

@[reassoc]
lemma inclusion_projection : inclusion k₀ l η ≫ projection k₀ l η = 𝟙 _ := by
  unfold inclusion projection kummerSheaf
  rw [← cancel_epi (factorThruImage (kummerProjector k₀ l η)),
    ← cancel_mono (image.ι (kummerProjector k₀ l η)), Category.comp_id, ← Category.assoc,
    image.fac, Category.assoc, image.fac, kummerProjector_comp]

theorem isLisse_kummerSheaf : (K₀).IsLisse := by
  have h : (P₀).IsLisse := WeilSheaf.IsLisse.lowerStar_of_finite_etale π₀
    (WeilSheaf.isLisse_adicConstant k₀ l _)
  exact ProEtale.IsAdicLisseSheaf.of_retract
    ⟨(inclusion k₀ l η).hom.hom.f, (projection k₀ l η).hom.hom.f,
      congrArg (fun f ↦ f.hom.hom.f) (inclusion_projection k₀ l η)⟩ h

theorem inclusion_deck (g : Gal k₀) :
    (inclusion k₀ l η).hom ≫ deckMap k₀ l g =
      smulEnd (χ₀ g) _ ≫ (inclusion k₀ l η).hom := by
  let i : (K₀).obj ⟶ A₀ := (inclusion k₀ l η).hom
  have hi : i ≫ e₀ = i := by
    have h : inclusion k₀ l η ≫ kummerProjector k₀ l η = inclusion k₀ l η := by
      rw [← projection_inclusion, ← Category.assoc, inclusion_projection, Category.id_comp]
    exact congrArg (fun f ↦ f.hom) h
  change i ≫ _ = _ ≫ i
  conv_lhs => rw [← hi, Category.assoc, projector_deck, ← Category.assoc,
    ← smulEnd_comp, Category.assoc, hi]

open ProEtale Opposite

section Nonzero

variable {Z W : Scheme.{u}} (π : W ⟶ Z) {G : Type u} [AddCommGroup G] [Finite G]
  (τ : G → (W ≅ W)) (ht : ∀ g, (τ g).hom ≫ π = π)

omit [AddCommGroup G] in
private lemma locallyConstant_index (split : IsTorsorSplit π τ ht) :
    IsLocallyConstant (torsorIndex π τ ht (𝟙 W) split) := by
  refine IsLocallyConstant.comp_continuous ?_
    (torsorHomeomorph π τ ht (𝟙 W) split).symm.continuous
  refine IsLocallyConstant.iff_isOpen_fiber.2 fun c ↦ ?_
  convert isOpen_range_sigmaMk (σ := fun _ : G ↦ W) (i := c)
  ext ⟨d, x⟩
  simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_range]
  constructor
  · rintro rfl
    exact ⟨x, rfl⟩
  · rintro ⟨y, hy⟩
    exact (congrArg Sigma.fst hy).symm

set_option maxHeartbeats 800000 in
-- Evaluating a section unfolds the localized pullback and the lifted function module.
/-- Test the projector on the characteristic function of the identity sheet. -/
private lemma torsor_projector_ne_zero [WeaklyEtale π] [Nonempty W]
    (split : IsTorsorSplit π τ ht) (h0 : (τ 0).hom = 𝟙 _)
    (χ : AddChar G (PadicAlgCl l)) : ProEtale.torsorIdempotent l π τ ht χ ≠ 0 := by
  classical
  let := Fintype.ofFinite G
  let V := Scheme.ProEt.mk (𝟙 W ≫ π)
  let d (g : G) : PadicAlgCl l := if g = 0 then 1 else 0
  let r := torsorIndex π τ ht (𝟙 W) split
  have hr := (locallyConstant_index π τ ht split).comp d
  let f : PadicAlgCl.locallyFiniteFunctions l (pullback (𝟙 W ≫ π) π : Scheme.{u}) :=
    ⟨⟨d ∘ r, hr.continuous⟩, fun z ↦ by
      refine ⟨Set.univ, Filter.univ_mem, ?_⟩
      apply Module.Finite.span_of_finite
      exact (Set.finite_range d).subset (by rintro _ ⟨x, -, rfl⟩; exact ⟨r x, rfl⟩)⟩
  let x := Classical.arbitrary W
  let z := torsorSection π τ ht (𝟙 W) 0 x
  have hsum {M B : AdicSheaf l Z} (s : Finset G) (a : G → (M ⟶ B)) (U) :
      (∑ g ∈ s, a g).hom.hom.app U = ∑ g ∈ s, (a g).hom.hom.app U := by
    induction s using Finset.induction_on with
    | empty => rfl
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]; rfl
  have hdown {M : Type u} [AddCommMonoid M] (s : Finset G) (a : G → ULift.{u + 1} M) :
      (∑ g ∈ s, a g).down = ∑ g ∈ s, (a g).down := map_sum AddEquiv.ulift a s
  intro he
  have h := congrArg (fun e : (π)_*ᵃ[l].obj (AdicSheaf.unit l W) ⟶
      (π)_*ᵃ[l].obj (AdicSheaf.unit l W) ↦
    (ModuleCat.Hom.hom (e.hom.hom.app (op V))
    (ULift.up f)).down.val z) he
  dsimp only [ProEtale.torsorIdempotent] at h
  erw [hsum, ModuleCat.hom_sum, LinearMap.sum_apply, hdown, AddSubmonoidClass.coe_finsetSum,
    FunLike.coe_sum, Finset.sum_apply] at h
  have hg (g : G) (b : PadicAlgCl l) :
      (ModuleCat.Hom.hom ((AdicSheaf.smul (ULift.up b) _ ≫
        ProEtale.torsorTranslation l π τ ht g).hom.hom.app (op V))
        (ULift.up f)).down.val z = b * d g := by
    change (ModuleCat.Hom.hom ((ProEtale.torsorTranslation l π τ ht g).hom.hom.app (op V))
      (ULift.up.{u + 1} b • ULift.up f)).down.val z = _
    rw [ProEtale.torsorTranslation_hom_app]
    let m := pullback.map (𝟙 W ≫ π) π (𝟙 W ≫ π) π (𝟙 _) (τ g).hom (𝟙 _)
      (by simp) (by simp [ht])
    have hm : torsorSection π τ ht (𝟙 W) 0 ≫ m = torsorSection π τ ht (𝟙 W) g := by
      apply pullback.hom_ext <;> simp [m, torsorSection, h0]
    change b * d (r (m z)) = _
    unfold z r
    rw [← Scheme.Hom.comp_apply, hm, torsorIndex_torsorSection]
  simp_rw [hg] at h
  change ∑ g : G, (Nat.card G : PadicAlgCl l)⁻¹ * χ (-g) * d g = 0 at h
  simp [d] at h

end Nonzero

theorem kummerSheaf_ne_zero : ¬ IsZero (K₀) := by
  intro h
  have hz : kummerProjector k₀ l η = 0 := by
    rw [← projection_inclusion, h.eq_of_tgt (projection k₀ l η) 0, Limits.zero_comp]
  have he : (e₀).hom.f = 0 := congrArg (fun f ↦ f.hom.hom.f) hz
  rw [torsorIdempotent_hom_f] at he
  refine torsor_projector_ne_zero l πg τg hτg (geometric_split k₀) ?_ χ₀ he
  apply Scheme.Hom.geometricFiber_hom_ext
  · rw [Scheme.Hom.geometricFiberMapIso_hom, Scheme.Hom.geometricFiberMap_comp_geometricFiberProj,
      Category.id_comp]
    change _ ≫ dilate k₀ 0 = _
    rw [dilate_zero, Category.comp_id]
  · simp

local notation "C₀" => WeilSheaf.adicConstant k₀ l (gmScheme k₀)

local notation "U₀" => AdicSheaf.unit l (Scheme.Hom.geometricFiber (gmScheme k₀ ↘ base₀))
local notation "ε₀" =>
  NatTrans.app (Adjunction.counit (adicUpperStarLowerStarAdjunction l πg)) U₀

omit [Fact (ringChar k₀ ≠ l)] in
/-- On an eigensheaf, evaluation on one sheet determines all evaluations. -/
private lemma mono_eval {M : AdicSheaf l (gmScheme k₀ ↘ base₀).geometricFiber}
    (i : M ⟶ (πg)_*ᵃ[l].obj U₀) [Mono i]
    (he : ∀ g, i ≫ ProEtale.torsorTranslation l πg τg hτg g =
      AdicSheaf.smul (ULift.up (χ₀ g)) _ ≫ i) :
    Mono ((πg)^*ᵃ[l].map i ≫ ε₀) := by
  have hev (g : (Gal k₀)) : (πg)^*ᵃ[l].map i ≫ torsorEval l πg τg hτg g =
      ((πg)^*ᵃ[l].map i ≫ ε₀) ≫ AdicSheaf.smul (ULift.up (χ₀ g)) U₀ := by
    rw [torsorEval, ← Functor.map_comp_assoc, he, Functor.map_comp,
      AdicSheaf.adicUpperStar_map_smul, Category.assoc, AdicSheaf.smul_comp]
  constructor
  intro T f g h
  apply (cancel_mono ((πg)^*ᵃ[l].map i)).mp
  refine Mod.hom_ext _ _ (torsorEval_hom_ext πg τg hτg (geometric_split k₀) fun c ↦ ?_)
  rw [← Mod.comp_hom', ← Mod.comp_hom', Category.assoc, Category.assoc g, hev,
    ← Category.assoc, ← Category.assoc g, h]

private lemma mono_kummerAdjoint :
    Mono ((πg)^*ᵃ[l].map (inclusion k₀ l η).hom.hom.f ≫ ε₀) := by
  let i : (K₀).obj.carrier ⟶ (πg)_*ᵃ[l].obj U₀ := (inclusion k₀ l η).hom.hom.f
  have hi : Mono i :=
    (IsSplitMono.mk' ⟨(projection k₀ l η).hom.hom.f,
      congrArg (fun f ↦ f.hom.hom.f) (inclusion_projection k₀ l η)⟩).mono
  exact mono_eval k₀ l η i fun g ↦
    congrArg (fun f ↦ f.hom.f) (inclusion_deck k₀ l η g)

theorem isIso_kummerAdjoint :
    IsIso ((πg)^*ᵃ[l].map (inclusion k₀ l η).hom.hom.f ≫ ε₀) := by
  have := mono_kummerAdjoint k₀ l η
  refine isIrreducibleAdicLocalSystem_unit.isIso_of_mono
    (IsAdicLisseSheaf.upperStar πg (isLisse_kummerSheaf k₀ l η)) ?_ _
  intro h
  apply kummerSheaf_ne_zero k₀ l η
  apply WeilSheaf.isZero_iff_isZero_carrier.mpr
  rw [IsZero.iff_id_eq_zero]
  exact AdicSheaf.eq_zero_of_upperStar_map_eq_zero πg _ (h.eq_of_src _ _)

/-- The covering trivializes the sheaf, including its Weil structure. -/
theorem nonempty_iso_upperStar_gmPow :
    Nonempty ((WeilSheaf.upperStar π₀).obj K₀ ≅ C₀) := by
  let θ := ((ProEtaleWeilSheaf.upperStarLowerStarAdjunction k₀ l π₀).homEquiv
    (K₀).obj (C₀).obj).symm (inclusion k₀ l η).hom
  have : IsIso θ.hom.f := by
    unfold θ
    erw [ProEtaleWeilSheaf.homEquiv_symm_hom_f]
    exact isIso_kummerAdjoint k₀ l η
  have : IsIso θ := Endofunctor.IsoAlgebra.isIso_of_isIso_hom_f' θ
  let e := asIso θ
  exact ⟨ObjectProperty.isoMk _ e⟩

theorem finrank_stalkObj_kummerSheaf (s : Spec (.of (AlgebraicClosure k₀)) ⟶
    (gmScheme k₀ ↘ base₀).geometricFiber) :
    Module.finrank (PadicAlgCl l) ((WeilCoefficients.toModuleCat l).obj
      ((K₀).stalkObj s)) = 1 := by
  obtain ⟨z, rfl⟩ := exists_comp_eq_of_weaklyEtale πg s ((πg).surjective _)
  have := isIso_kummerAdjoint k₀ l η
  let e : (πg)^*ᵃ[l].obj (K₀).obj.carrier ≅ U₀ :=
    asIso ((πg)^*ᵃ[l].map (inclusion k₀ l η).hom.hom.f ≫ ε₀)
  refine (WeilCoefficients.linearEquivOfIso ((Sheaf.Γ _ _).mapIso
    ((ProEtale.upperStarComp _ z πg).app (K₀).obj.carrier.X ≪≫
      (z)^*[_].mapIso ((AdicSheaf.forget _).mapIso e)))).finrank_eq.trans ?_
  exact finrank_globalSections_upperStar_adicConstantSheaf (l := l) z

theorem finrank_stalk_kummerSheaf (x : (gmScheme k₀).finitePoints) :
    Module.finrank (PadicAlgCl l) ((K₀).stalk x).carrier = 1 :=
  finrank_stalkObj_kummerSheaf k₀ l η _

section Transport

-- The transport calculation follows WeilConjectures.WeilSheaf.ArtinSchreierTrace.
-- Here evaluation is the adjoint of the inclusion, and the deck group is multiplicative.
private abbrev counitHom :=
  (ProEtale.upperStarLowerStarAdjunction (WeilCoefficients.{u} l) πg).counit.app
    (ProEtale.adicConstantSheaf l _)

private def translationHom (c : Gal k₀) :
    (πg)_*[WeilCoefficients.{u} l].obj (adicConstantSheaf l _) ⟶
      (πg)_*[WeilCoefficients.{u} l].obj (adicConstantSheaf l _) :=
  (πg)_*[WeilCoefficients.{u} l].map (adicConstantSheafToLowerStar l (τg c).hom) ≫
    (ProEtale.lowerStarComp _ (τg c).hom πg).hom.app (adicConstantSheaf l _) ≫
    (ProEtale.lowerStarCongr _ (hτg c)).hom.app (adicConstantSheaf l _)

omit [Fact (ringChar k₀ ≠ l)] in
private lemma counit_deck (c : Gal k₀) :
    (ProEtale.upperStarComp _ (τg c).hom πg).hom.app
        ((πg)_*[WeilCoefficients.{u} l].obj (ProEtale.adicConstantSheaf l _)) ≫
        ((τg c).hom)^*[WeilCoefficients.{u} l].map
          (counitHom k₀ l) ≫
        ProEtale.upperStarAdicConstantSheafHom l (τg c).hom =
      (ProEtale.upperStarCongr _
          (hτg c)).hom.app
          ((πg)_*[WeilCoefficients.{u} l].obj (ProEtale.adicConstantSheaf l _)) ≫
        (πg)^*[WeilCoefficients.{u} l].map (translationHom k₀ l c) ≫
        counitHom k₀ l := by
  apply ((ProEtale.upperStarLowerStarAdjunction (WeilCoefficients.{u} l)
    ((τg c).hom ≫ πg)).homEquiv _ _).injective
  have h₁ : ProEtale.upperStarAdicConstantSheafHom l (τg c).hom =
      ((τg c).hom)^*[WeilCoefficients.{u} l].map
        (ProEtale.adicConstantSheafToLowerStar l (τg c).hom) ≫
        (ProEtale.upperStarLowerStarAdjunction _
          (τg c).hom).counit.app _ :=
    Adjunction.homEquiv_counit _ _ _ _
  have e₁ := ProEtale.homEquiv_upperStarFactor_hom_app_comp_counit
    (rfl : (τg c).hom ≫ πg = _)
    ((πg)_*[WeilCoefficients.{u} l].obj (ProEtale.adicConstantSheaf l _))
    (ProEtale.adicConstantSheaf l _)
    (counitHom k₀ l ≫
      ProEtale.adicConstantSheafToLowerStar l (τg c).hom)
  rw [ProEtale.upperStarFactor_rfl, Functor.map_comp, Category.assoc, ← h₁] at e₁
  simp only [Functor.id_obj] at e₁
  rw [e₁, ProEtale.homEquiv_upperStarCongr_hom_app_comp]
  rw [Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_unit]
  have tri : (ProEtale.upperStarLowerStarAdjunction (WeilCoefficients.{u} l) πg).unit.app _ ≫
      (πg)_*[WeilCoefficients.{u} l].map (counitHom k₀ l) = 𝟙 _ :=
    (ProEtale.upperStarLowerStarAdjunction (WeilCoefficients.{u} l) πg).right_triangle_components _
  rw [Functor.map_comp, Category.assoc, reassoc_of% tri, tri]
  simp only [Functor.id_obj, Category.comp_id, translationHom, Category.assoc,
    ProEtale.lowerStarCongr,
    eqToIso.hom, eqToHom_app, eqToHom_trans,
    eqToHom_refl]
  rw [← ProEtale.lowerStarComp_trans_lowerStarCongr, ProEtale.lowerStarCongr_rfl, Iso.trans_refl]

private abbrev inclusionHom :
    (K₀).obj.carrier.X ⟶ (πg)_*[WeilCoefficients.{u} l].obj (adicConstantSheaf l _) :=
  (inclusion k₀ l η).hom.hom.f.hom

private def evalHom :
    (πg)^*[WeilCoefficients.{u} l].obj (K₀).obj.carrier.X ⟶ adicConstantSheaf l _ :=
  (πg)^*[_].map (inclusionHom k₀ l η) ≫ counitHom k₀ l

private lemma evalHom_frobenius :
    (ProEtale.upperStarComp _
      (gmScheme k₀ ↘ base₀).geometricGaloisFrobenius.asIso.hom
      πg).hom.app (K₀).obj.carrier.X ≫
        ((gmScheme k₀ ↘ base₀).geometricGaloisFrobenius.asIso.hom)^*[_].map
          (evalHom k₀ l η) ≫
        (WeilSheaf.adicConstant k₀ l (gmScheme k₀)).frobeniusStr =
      (ProEtale.upperStarCongr _ (Scheme.Hom.geometricFiberMap_comp_geometricGaloisFrobenius
          (π₀) (comp_over _ _)).symm).hom.app
          (K₀).obj.carrier.X ≫
        (ProEtale.upperStarComp _ πg
          (gmScheme k₀ ↘ base₀).geometricGaloisFrobenius.asIso.hom).hom.app
          (K₀).obj.carrier.X ≫
        (πg)^*[_].map (K₀).frobeniusStr ≫
        evalHom k₀ l η := by
  have : LocallyOfFiniteType (gmScheme k₀ ↘ base₀) := (gmOpen k₀).locallyOfFiniteType
  exact WeilSheaf.map_comp_lowerStar_counit_frobeniusStr_compatible π₀ (F := C₀) (G := K₀)
    (inclusionHom k₀ l η) (WeilSheaf.frobeniusStr_naturality (inclusion k₀ l η))

set_option maxHeartbeats 700000 in
-- Compare pullback on modules and on their underlying sheaves.
private lemma evalHom_deck (c : Gal k₀) :
    (ProEtale.upperStarComp _ (τg c).hom πg).hom.app
        (K₀).obj.carrier.X ≫
        ((τg c).hom)^*[_].map
          (evalHom k₀ l η) ≫
        ProEtale.upperStarAdicConstantSheafHom l (τg c).hom =
      (ProEtale.upperStarCongr _
          (hτg c)).hom.app
          (K₀).obj.carrier.X ≫
        evalHom k₀ l η ≫ (ULift.up (χ₀ c) • 𝟙 _) := by
  let i : (K₀).obj.carrier ⟶ (πg)_*ᵃ[l].obj U₀ := (inclusion k₀ l η).hom.hom.f
  let j : (K₀).obj.carrier.X ⟶ (πg)_*[WeilCoefficients.{u} l].obj
      (ProEtale.adicConstantSheaf l _) := i.hom
  have n₁ := ProEtale.upperStarComp_hom_app_comp_map_map (A := WeilCoefficients.{u} l)
    (τg c).hom πg j
  have n₂ := ProEtale.upperStarCongr_hom_app_comp_map (A := WeilCoefficients.{u} l)
    (hτg c)
    j
  have he : i ≫ ProEtale.torsorTranslation l πg τg hτg c =
      AdicSheaf.smul (ULift.up (χ₀ c)) _ ≫ i :=
    congrArg (fun f ↦ f.hom.f) (inclusion_deck k₀ l η c)
  have hd : (πg)^*ᵃ[l].map i ≫ torsorEval l πg τg hτg c =
      ((πg)^*ᵃ[l].map i ≫ ε₀) ≫ AdicSheaf.smul (ULift.up (χ₀ c)) U₀ := by
    rw [torsorEval, ← Functor.map_comp_assoc, he, Functor.map_comp,
      AdicSheaf.adicUpperStar_map_smul, Category.assoc, AdicSheaf.smul_comp]
  have hd' := congrArg (fun f ↦ f.hom) hd
  rw [Mod.comp_hom', Mod.comp_hom', AdicSheaf.smul_hom, adicUpperStar_map_hom,
    torsorEval, Mod.comp_hom', adicUpperStar_map_hom,
    adicUpperStarLowerStarAdjunction_counit_app_hom_eq] at hd'
  have e : evalHom k₀ l η = (πg)^*[WeilCoefficients.{u} l].map j ≫ counitHom k₀ l := rfl
  rw [e, Functor.map_comp, Category.assoc, reassoc_of% n₁, counit_deck,
    ← reassoc_of% n₂]
  rw [adjoint_hom πg i, ProEtale.torsorTranslation_hom,
    ProEtale.adicConstantSheafLowerStarIso_inv] at hd'
  exact congrArg (fun m ↦ (ProEtale.upperStarCongr (WeilCoefficients.{u} l)
    (hτg c)).hom.app (K₀).obj.carrier.X ≫ m) hd'

private lemma cancel_transport {C : Type*} [Category* C] {A B D E : C}
    {a : A ⟶ B} {b : B ⟶ D} {c : A ⟶ E} {d : E ⟶ D} {e : D ⟶ E}
    {f : A ⟶ A} {g : E ⟶ E} {p : B = A} {q : A = B}
    (h₁ : a ≫ b = c ≫ d) (h₂ : b ≫ e = eqToHom p ≫ c ≫ g)
    (h₃ : d ≫ e = 𝟙 _) (h₄ : f ≫ eqToHom q = a) : f ≫ c ≫ g = c := by
  have k := h₁ =≫ e
  rw [Category.assoc, Category.assoc, h₃, Category.comp_id, h₂, ← h₄, Category.assoc,
    eqToHom_trans_assoc, eqToHom_refl, Category.id_comp] at k
  exact k

private lemma cancel_factor {C : Type*} [Category* C] {A B : C}
    {f : A ⟶ A} {i : A ⟶ B} {g h : B ⟶ B}
    (h₁ : f ≫ i ≫ g = i) (h₂ : g ≫ h = 𝟙 _) : f ≫ i = i ≫ h := by
  have k := h₁ =≫ h
  rwa [Category.assoc, Category.assoc, h₂, Category.comp_id] at k

private theorem local_frobenius {n : ℕ} (hn : 1 ≤ n)
    (t : Spec (.of (AlgebraicClosure k₀)) ⟶
      (gmScheme k₀ ↘ base₀).geometricFiber) (d : Gal k₀)
    (hX : (specGeometricFrobenius k₀ ^ n).asIso.hom ≫ t =
      (t ≫ (τg d).hom) ≫
        ((gmScheme k₀ ↘ base₀).geometricGaloisFrobenius ^ n).asIso.hom)
    (hs : (t ≫ πg) ≫
        ((gmScheme k₀ ↘ base₀).geometricGaloisFrobenius ^ n).asIso.hom =
      (specGeometricFrobenius k₀ ^ n).asIso.hom ≫ (t ≫ πg)) :
    ((K₀).stalkAt (t ≫ πg) n hs).frobeniusEnd =
        χ₀ (-d) • LinearMap.id ∧
      Module.finrank (PadicAlgCl l)
        ((K₀).stalkAt (t ≫ πg) n hs).carrier = 1 := by
  have hiso : IsIso (evalHom k₀ l η) := by
    have hi := isIso_kummerAdjoint k₀ l η
    have he : evalHom k₀ l η = ((πg)^*ᵃ[l].map (inclusion k₀ l η).hom.hom.f ≫ ε₀).hom :=
      (adjoint_hom πg (inclusion k₀ l η).hom.hom.f).symm
    rw [he]
    exact (AdicSheaf.forget _).map_isIso ((πg)^*ᵃ[l].map (inclusion k₀ l η).hom.hom.f ≫ ε₀)
  -- the Frobenius, through the trivialisation
  have hY : (specGeometricFrobenius k₀ ^ n).asIso.hom ≫ (t ≫ πg) =
      ((t ≫ (τg d).hom) ≫ πg) ≫
        ((gmScheme k₀ ↘ base₀).geometricGaloisFrobenius ^ n).asIso.hom := by
    rw [Category.assoc t, hτg d, hs]
  have h₁ := WeilSheaf.globalSectionsTransport_frobeniusPowStr_comp_stalkObjHomOfUpperStar
    (φ := π₀) (G := WeilSheaf.adicConstant k₀ l (gmScheme k₀))
    (θ := evalHom k₀ l η)
    (evalHom_frobenius k₀ l η) n hn hX hY
  -- moving back along the translation `σ̄_d`
  have hR : 𝟙 _ ≫ (t ≫ (τg d).hom) =
      t ≫ (τg d).hom := Category.id_comp _
  have p' : (t ≫ (τg d).hom) ≫ πg = t ≫ πg := by
    rw [Category.assoc, hτg d]
  have h'' : (𝟙 _ ≫ (Iso.refl (Spec (.of (AlgebraicClosure k₀)))).hom) ≫
      ((t ≫ (τg d).hom) ≫ πg) =
      t ≫ ((τg d).hom ≫ πg) := by
    simp
  have hτ : 𝟙 _ ≫ (Iso.refl (Spec (.of (AlgebraicClosure k₀)))).hom =
      (Iso.refl (Spec (.of (AlgebraicClosure k₀)))).hom := Category.id_comp _
  have h₂ : WeilSheaf.stalkObjHomOfUpperStar (π₀)
      (C₀) (evalHom k₀ l η)
      (t ≫ (τg d).hom) ≫
      ProEtale.globalSectionsTransport _ hR (ProEtale.upperStarAdicConstantSheafHom l
        (τg d).hom) =
      eqToHom (congrArg (fun s ↦ (Sheaf.Γ _ _).obj ((s)^*[WeilCoefficients.{u} l].obj
        (K₀).obj.carrier.X)) p') ≫
        WeilSheaf.stalkObjHomOfUpperStar (π₀)
          (C₀) (evalHom k₀ l η) t ≫
          (ULift.up (χ₀ d) • 𝟙 _) := by
    refine (ProEtale.globalSectionsTransport_comp _ _ hR h'' (evalHom k₀ l η)
      (ProEtale.upperStarAdicConstantSheafHom l (τg d).hom)).trans ?_
    rw [ProEtale.globalSectionsTransport_congr _ _
        (hτg d) _ _
        (evalHom_deck k₀ l η d),
      ProEtale.globalSectionsTransport_congr_left _ _ hτ,
      ← ProEtale.eqToHom_comp_globalSectionsTransport _ (Category.id_comp (t ≫ πg)) p']
    exact congrArg (_ ≫ ·) (WeilSheaf.globalSectionsTransport_comp_smul
      (X := gmScheme k₀) (N := (C₀).obj.carrier)
      (Category.id_comp (t ≫ πg)) (evalHom k₀ l η) (ULift.up (χ₀ d)))
  -- the Frobenius of the stalks of `ℚ̄_ℓ` is trivial
  have h₃ : ProEtale.globalSectionsTransport _ hX
      ((C₀).frobeniusPowStr n) ≫
      ProEtale.globalSectionsTransport _ hR (ProEtale.upperStarAdicConstantSheafHom l
        (τg d).hom) = 𝟙 _ := by
    rw [WeilSheaf.frobeniusPowStr_adicConstant k₀ l (gmScheme k₀) n hn]
    exact ProEtale.globalSectionsTransport_comp_globalSectionsTransport_eq_id hX hR
  have p : t ≫ πg = (t ≫ (τg d).hom) ≫ πg := p'.symm
  have h₄ := ProEtale.globalSectionsTransport_comp_eqToHom hs.symm hY p
    ((K₀).frobeniusPowStr n)
  set st := WeilSheaf.stalkObjHomOfUpperStar (π₀)
    (C₀) (evalHom k₀ l η) t
  have : IsIso st :=
    @WeilSheaf.isIso_stalkObjHomOfUpperStar k₀ _ _ l _ _ _ _ _ _
      π₀ _ K₀ C₀ (evalHom k₀ l η) hiso t
  have key : ProEtale.globalSectionsTransport _ hs.symm
      ((K₀).frobeniusPowStr n) ≫ st ≫
        (ULift.up (χ₀ d) • 𝟙 _) = st := by
    exact cancel_transport h₁ h₂ h₃ h₄
  have hc : (ULift.up (χ₀ d) • 𝟙 ((C₀).stalkObj t)) ≫
      (ULift.up (χ₀ (-d)) • 𝟙 _) = 𝟙 _ := by
    have h1 : ULift.up (χ₀ d) * ULift.up (χ₀ (-d)) = (1 : ULift.{u + 1} (PadicAlgCl l)) :=
      ULift.ext ((AddChar.map_add_eq_mul χ₀ d (-d)).symm.trans
        (by rw [add_neg_cancel, AddChar.map_zero_eq_one]; rfl))
    rw [Linear.smul_comp, Linear.comp_smul, Category.comp_id, smul_smul, h1, one_smul]
  have e₁ := cancel_factor key hc
  have hT : ProEtale.globalSectionsTransport _ hs.symm
      ((K₀).frobeniusPowStr n) =
      ULift.up (χ₀ (-d)) • 𝟙 _ :=
    (cancel_mono st).1 (e₁.trans (by
      erw [Linear.comp_smul, Linear.smul_comp, Category.comp_id]))
  refine ⟨?_, ?_⟩
  · rw [WeilSheaf.frobeniusEnd_stalkAt, hT]
    rfl
  · exact (WeilCoefficients.linearEquivOfIso (asIso st)).finrank_eq.trans
      (ProEtale.finrank_globalSections_upperStar_adicConstantSheaf t)

private theorem local_trace {n : ℕ} (hn : 1 ≤ n)
    {s : Spec (.of (AlgebraicClosure k₀)) ⟶
      (gmScheme k₀ ↘ base₀).geometricFiber}
    (hs : s ≫ ((gmScheme k₀ ↘ base₀).geometricGaloisFrobenius ^ n).asIso.hom =
      (specGeometricFrobenius k₀ ^ n).asIso.hom ≫ s)
    (t : Spec (.of (AlgebraicClosure k₀)) ⟶
      (gmScheme k₀ ↘ base₀).geometricFiber) (ht : t ≫ πg = s) (d : Gal k₀)
    (hX : (specGeometricFrobenius k₀ ^ n).asIso.hom ≫ t =
      (t ≫ (τg d).hom) ≫
        ((gmScheme k₀ ↘ base₀).geometricGaloisFrobenius ^ n).asIso.hom) :
    LinearMap.trace (PadicAlgCl l) _
      ((K₀).stalkAt s n hs).frobeniusEnd = χ₀ (-d) := by
  subst ht
  obtain ⟨h₁, h₂⟩ := local_frobenius k₀ l η hn t d hX hs
  rw [h₁, map_smul, LinearMap.trace_id, h₂, Nat.cast_one, smul_eq_mul, mul_one]

end Transport

section Points

local notation "Lₙ" n => FiniteField.galoisExtension k₀ n

private lemma frobenius_root {n : ℕ} {y w : AlgebraicClosure k₀} (h : y ^ deg₀ = w)
    (c : k₀ˣ)
    (hw : ∏ i ∈ Finset.range n, w ^ (Nat.card k₀ ^ i) =
      algebraMap k₀ (AlgebraicClosure k₀) c) :
    letI := Fintype.ofFinite k₀
    (FiniteField.geometricFrobeniusAlgEquivOfAlgebraic k₀ (AlgebraicClosure k₀) ^ n) y =
      algebraMap k₀ (AlgebraicClosure k₀) (↑c⁻¹ : k₀) * y := by
  let := Fintype.ofFinite k₀
  set F := FiniteField.frobeniusAlgEquivOfAlgebraic k₀ (AlgebraicClosure k₀)
  have hF (z : AlgebraicClosure k₀) : F z = z ^ Nat.card k₀ := by
    rw [FiniteField.coe_frobeniusAlgEquivOfAlgebraic, Nat.card_eq_fintype_card]
  have hy : F y = w * y := by
    rw [hF, ← h, ← pow_succ, Nat.sub_add_cancel (Nat.card_pos (α := k₀))]
  have key (m : ℕ) : (F ^ m) y = (∏ i ∈ Finset.range m, w ^ (Nat.card k₀ ^ i)) * y := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', AlgEquiv.mul_apply, ih, map_mul, map_prod, Finset.prod_range_succ',
        pow_zero, pow_one, hy]
      simp only [hF, ← pow_mul, ← pow_succ]
      ring
  have e := congrArg (fun z ↦ (F ^ n).symm z) (key n)
  simp only [hw, AlgEquiv.symm_apply_apply, map_mul, AlgEquiv.commutes] at e
  rw [FiniteField.geometricFrobeniusAlgEquivOfAlgebraic_eq_inv, inv_pow, AlgEquiv.aut_inv]
  conv_rhs => rw [e, ← mul_assoc, ← map_mul, Units.inv_mul, map_one, one_mul]

private def coord {Ω : Type u} [Field Ω] (x : Spec (.of Ω) ⟶ gmScheme k₀) : Ω :=
  (Scheme.ΓSpecIso (.of Ω)).hom.hom (x.appTop (gmCoord k₀))

omit [Finite k₀] in
private lemma coord_spec {Ω Ω' : Type u} [Field Ω] [Field Ω'] (φ : Ω →+* Ω')
    (x : Spec (.of Ω) ⟶ gmScheme k₀) :
    coord k₀ (Spec.map (CommRingCat.ofHom φ) ≫ x) = φ (coord k₀ x) := by
  rw [coord, coord, Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
    ← CommRingCat.comp_apply, Scheme.ΓSpecIso_naturality]
  rfl

omit [Finite k₀] in
private lemma coord_dilate {Ω : Type u} [Field Ω] [Algebra k₀ Ω]
    (x : Spec (.of Ω) ⟶ gmScheme k₀)
    (hx : x ≫ gmScheme k₀ ↘ base₀ = Spec.map (CommRingCat.ofHom (algebraMap k₀ Ω)))
    (c : Gal k₀) :
    coord k₀ (x ≫ (deck k₀ c).hom) = algebraMap k₀ Ω c.toMul * coord k₀ x := by
  change coord k₀ (x ≫ dilate k₀ c) = _
  rw [coord, Scheme.Hom.comp_appTop, CommRingCat.comp_apply, dilate_coord, map_mul, map_mul]
  refine congrArg (· * coord k₀ x) ?_
  unfold scalar
  rw [RingHom.comp_apply, ← CommRingCat.comp_apply (gmScheme k₀ ↘ base₀).appTop x.appTop,
    ← Scheme.Hom.comp_appTop, hx, ← CommRingCat.comp_apply,
    ← CommRingCat.comp_apply, Scheme.ΓSpecIso_naturality, Iso.inv_hom_id_assoc]
  rfl

private lemma point_lift {n : ℕ} (hn : n ≠ 0)
    (ι : (Lₙ n) →ₐ[k₀] AlgebraicClosure k₀)
    (x : (gmScheme k₀ ↘ base₀).fieldPoints (Lₙ n)) :
    ∃ t : Spec (.of (AlgebraicClosure k₀)) ⟶ (gmScheme k₀ ↘ base₀).geometricFiber,
      t ≫ πg = (gmScheme k₀ ↘ base₀).geometricFiberPoint ι x.val x.property ∧
      (specGeometricFrobenius k₀ ^ n).asIso.hom ≫ t =
        (t ≫ (τg (-Additive.ofMul (Units.map (Algebra.norm k₀)
          (gmPointsEquiv k₀ (Lₙ n) x)))).hom) ≫
          ((gmScheme k₀ ↘ base₀).geometricGaloisFrobenius ^ n).asIso.hom := by
  have : Finite (Lₙ n) := Module.finite_of_finite k₀
  let := Fintype.ofFinite k₀
  set s := (gmScheme k₀ ↘ base₀).geometricFiberPoint ι x.val x.property
  obtain ⟨t, ht⟩ := exists_comp_eq_of_weaklyEtale πg s ((πg).surjective _)
  let t₀ := t ≫ (gmScheme k₀ ↘ base₀).geometricFiberProj
  let c := Units.map (Algebra.norm k₀) (gmPointsEquiv k₀ (Lₙ n) x)
  have ht₀ : t₀ ≫ π₀ = s ≫ (gmScheme k₀ ↘ base₀).geometricFiberProj := by
    rw [← ht, Category.assoc t πg, Scheme.Hom.geometricFiberMap_comp_geometricFiberProj]
    exact Category.assoc _ _ _
  have hta : t ≫ (gmScheme k₀ ↘ base₀).geometricFiberToAlgebraicClosure = 𝟙 _ := by
    have h := congrArg (· ≫ (gmScheme k₀ ↘ base₀).geometricFiberToAlgebraicClosure) ht
    rw [Category.assoc, Scheme.Hom.geometricFiberMap_comp_geometricFiberToAlgebraicClosure,
      Scheme.Hom.geometricFiberPoint_comp_geometricFiberToAlgebraicClosure] at h
    exact h
  have hstr : t₀ ≫ gmScheme k₀ ↘ base₀ =
      Spec.map (CommRingCat.ofHom (algebraMap k₀ (AlgebraicClosure k₀))) := by
    unfold t₀
    rw [Category.assoc, Scheme.Hom.geometricFiber_condition]
    erw [← Category.assoc, hta, Category.id_comp]
    rfl
  have hy : coord k₀ t₀ ^ deg₀ = ι (coord k₀ x.val) := by
    have h := congrArg (coord k₀) ht₀
    rw [Scheme.Hom.geometricFiberPoint_comp_geometricFiberProj, coord_spec] at h
    rw [← show coord k₀ (t₀ ≫ π₀) = ι (coord k₀ x.val) from h]
    conv_rhs => rw [coord, Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
      gmPow_coord, map_pow, map_pow]
    rfl
  have hφ := frobenius_root k₀ (n := n) hy c (by
    change _ = algebraMap k₀ _ (Algebra.norm k₀ (gmPointsEquiv k₀ (Lₙ n) x).val)
    rw [gmPointsEquiv_val, ← ι.commutes, FiniteField.algebraMap_norm_eq_prod_pow,
      FiniteField.finrank_galoisExtension k₀ n hn, map_prod]
    simp only [map_pow, coord])
  have hinj : Function.Injective (Scheme.ΓSpecIso (.of (AlgebraicClosure k₀))).hom.hom :=
    fun a b h ↦ by simpa using congrArg (Scheme.ΓSpecIso (.of (AlgebraicClosure k₀))).inv.hom h
  have h₀ : (specGeometricFrobenius k₀ ^ n).asIso.hom ≫ t₀ =
      t₀ ≫ (deck k₀ (-Additive.ofMul c)).hom := by
    refine gm_ext k₀ ?_ (hinj ?_)
    · rw [Category.assoc, hstr, Category.assoc, comp_over, hstr, specGeometricFrobenius_pow_hom,
        ← Spec.map_comp]
      congr 1
      ext a
      simp
    rw [specGeometricFrobenius_pow_hom]
    exact (coord_spec k₀ _ t₀).trans (hφ.trans (coord_dilate k₀ t₀ hstr _).symm)
  refine ⟨t, ht, Scheme.Hom.geometricFiber_hom_ext _ ?_ ?_⟩
  · rw [Category.assoc, Category.assoc, Category.assoc,
      Scheme.Hom.geometricGaloisFrobenius_pow_hom_comp_geometricFiberProj,
      Scheme.Hom.geometricFiberMapIso_hom, Scheme.Hom.geometricFiberMap_comp_geometricFiberProj]
    exact h₀.trans (Category.assoc _ _ _)
  · rw [Category.assoc, hta, Category.assoc, Category.assoc,
      Scheme.Hom.geometricGaloisFrobenius_pow_hom_comp_geometricFiberToAlgebraicClosure,
      Scheme.Hom.geometricFiberMapIso_hom,
      Scheme.Hom.geometricFiberMap_comp_geometricFiberToAlgebraicClosure_assoc, reassoc_of% hta,
      Category.comp_id]

/-- Over an extension the trace is the character of the norm. -/
theorem traceFunction_kummerSheaf_extension {n : ℕ} (hn : n ≠ 0) (x : (Lₙ n)ˣ) :
    (K₀).traceFunction n (gmPoint k₀ n x) = η (Algebra.norm k₀ (x : Lₙ n)) := by
  have : Finite (Lₙ n) := Module.finite_of_finite k₀
  rw [WeilSheaf.traceFunction]
  obtain ⟨t, ht, hX⟩ := point_lift k₀ hn IsAlgClosed.lift (gmPoint k₀ n x)
  rw [local_trace k₀ l η (Nat.one_le_iff_ne_zero.mpr hn) _ t ht _ hX, neg_neg,
    gmPoint, Equiv.apply_symm_apply]
  rfl

/-- Degree-one trace with the coordinate in the ground field. -/
theorem traceFunction_kummerSheaf (x : k₀ˣ) :
    (K₀).traceFunction 1 (gmBasePoint k₀ x) = η x := by
  rw [gmBasePoint, traceFunction_kummerSheaf_extension _ _ _ one_ne_zero]
  change η (Algebra.norm k₀ (algebraMap k₀ (Lₙ 1) x.val)) = _
  rw [Algebra.norm_algebraMap, FiniteField.finrank_galoisExtension _ _ one_ne_zero, pow_one]

theorem isPunctuallyPureOfWeight_kummerSheaf (ι : PadicAlgCl l →+* ℂ) :
    (K₀).IsPunctuallyPureOfWeight ι 0 := by
  classical
  intro x α hα
  obtain ⟨v, hv⟩ := hα.exists_hasEigenvector
  rw [Module.End.hasEigenvector_iff, Module.End.mem_eigenspace_iff] at hv
  let p := gmScheme k₀ ↘ base₀
  let d := p.degreeOver x.val
  have hd : d ≠ 0 := p.degreeOver_ne_zero x.property
  have : Finite (Lₙ d) := Module.finite_of_finite k₀
  let := Fintype.ofFinite k₀
  obtain ⟨y, hy⟩ := p.exists_fieldPoints_base_eq_of_degreeOver_dvd hd x.property dvd_rfl
  obtain ⟨z, rfl⟩ := (gmPointsEquiv k₀ (Lₙ d)).symm.surjective y
  have h := WeilSheaf.traceFunction_eq_trace_frobeniusEnd_stalk_pow (K₀) d
    (gmPoint k₀ d z) x hy
  rw [Nat.div_self (Nat.pos_of_ne_zero hd), pow_one, traceFunction_kummerSheaf_extension _ _ _ hd]
    at h
  rw [LinearMap.eq_trace_smul_id_of_finrank_eq_one
    (finrank_stalk_kummerSheaf k₀ l η x) ((K₀).stalk x).frobeniusEnd, ← h] at hv
  have he : α = η (Algebra.norm k₀ (z : Lₙ d)) :=
    smul_left_injective _ hv.2 (by simpa using hv.1.symm)
  have hu := Complex.norm_eq_one_of_mem_rootsOfUnity
    ((η.ringHomComp ι).apply_mem_rootsOfUnity (Units.map (Algebra.norm k₀) z))
  rw [he]
  simpa using hu

end Points

section Pairings

local notation "u₀" => ProEtaleWeilSheaf.unitToLowerStar k₀ l π₀

/-- An equivariant inclusion with invertible adjoint realizes the Kummer line. -/
private theorem identify {B : WeilSheaf k₀ l (gmScheme k₀)}
    (j : B.obj ⟶ A₀)
    (hj : ∀ g, j ≫ deckMap k₀ l g = smulEnd (χ₀ g) _ ≫ j)
    (hθ : IsIso ((πg)^*ᵃ[l].map j.hom.f ≫ ε₀)) :
    Nonempty (K₀ ≅ B) := by
  have hφ (g : Gal k₀) :
      j.hom.f ≫ ProEtale.torsorTranslation l πg τg hτg g =
        AdicSheaf.smul (ULift.up (χ₀ g)) _ ≫ j.hom.f :=
    congrArg (fun f ↦ f.hom.f) (hj g)
  obtain ⟨r, hr, hr'⟩ := ProEtale.exists_retraction_of_isotypic πg τg hτg
    (geometric_add k₀) (geometric_split k₀) χ₀ (gal_card_ne k₀ l) j.hom.f hφ hθ
  have he : r ≫ j.hom.f = (e₀).hom.f := hr'.trans (torsorIdempotent_hom_f _ _ _ _).symm
  have : Mono j.hom.f := (IsSplitMono.mk' ⟨r, hr⟩).mono
  let v : A₀ ⟶ B.obj := ObjectProperty.homMk ⟨r, by
    erw [← cancel_mono j.hom.f, Category.assoc, ← j.hom.h, ← Functor.map_comp_assoc, he,
      (e₀).hom.h, ← he]
    exact (Category.assoc _ _ _).symm⟩
  let i : B ⟶ P₀ := ObjectProperty.homMk j
  let p : P₀ ⟶ B := ObjectProperty.homMk v
  have hip : i ≫ p = 𝟙 _ := ObjectProperty.hom_ext _ (Endofunctor.IsoAlgebra.hom_ext hr)
  have hpi : p ≫ i = kummerProjector k₀ l η :=
    ObjectProperty.hom_ext _ (Endofunctor.IsoAlgebra.hom_ext he)
  refine ⟨⟨inclusion k₀ l η ≫ p, i ≫ projection k₀ l η, ?_, ?_⟩⟩
  · rw [Category.assoc, ← Category.assoc p, hpi, ← projection_inclusion,
      Category.assoc, inclusion_projection, Category.comp_id, inclusion_projection]
  · rw [Category.assoc, ← Category.assoc (projection k₀ l η), projection_inclusion,
      ← hpi, Category.assoc, hip, Category.comp_id, hip]

omit [Fact (ringChar k₀ ≠ l)] in
private lemma unit_adjoint_iso :
    IsIso ((πg)^*ᵃ[l].map (u₀).hom.f ≫ ε₀) := by
  have h : IsIso (((ProEtale.adicUpperStarLowerStarAdjunction l πg).homEquiv
      (AdicSheaf.unit l _) (AdicSheaf.unit l _)).symm
      (ProEtale.adicUnitToLowerStar l πg)) := inferInstance
  rw [Adjunction.homEquiv_counit] at h
  rw [unitToLowerStar_hom_f]
  exact h

theorem nonempty_iso_kummerSheaf_one :
    Nonempty (kummerSheaf k₀ l 1 ≅ C₀) := by
  refine identify k₀ l 1 u₀ (fun g ↦ ?_) (unit_adjoint_iso k₀ l)
  erw [show character k₀ l 1 g = 1 from MulChar.one_apply_coe _, smulEnd_one, Category.id_comp]
  exact unitToLowerStar_comp_torsorTranslation _ _ _ _

theorem nonempty_iso_dual_kummerSheaf :
    Nonempty ((K₀).dual (isLisse_kummerSheaf k₀ l η) ≅ kummerSheaf k₀ l η⁻¹) := by
  obtain ⟨e⟩ := ProEtaleWeilSheaf.nonempty_iso_ihom_of_isotypic π₀ (deck k₀)
    (deck_comp k₀) (deck_add k₀) (isTorsorSplit_gmPow k₀) (character k₀ l η⁻¹) χ₀
    (gal_card_ne k₀ l) (inclusion k₀ l η⁻¹).hom (inclusion k₀ l η).hom u₀
    (inclusion_deck k₀ l η⁻¹) (inclusion_deck k₀ l η)
    (fun g ↦ by
      have h : (character k₀ l η⁻¹ * χ₀) g = 1 := by
        change (η⁻¹ * η) g.toMul = 1
        rw [inv_mul_cancel, MulChar.one_apply_coe]
      rw [h, smulEnd_one, Category.id_comp]
      exact unitToLowerStar_comp_torsorTranslation _ _ _ _)
    (isIso_kummerAdjoint k₀ l η⁻¹) (isIso_kummerAdjoint k₀ l η) (unit_adjoint_iso k₀ l)
  exact ⟨ObjectProperty.isoMk _ e.symm⟩

theorem nonempty_iso_kummerSheaf_mul (ξ : MulChar k₀ (PadicAlgCl l)) :
    Nonempty ((K₀).tensorObj (kummerSheaf k₀ l ξ) (isLisse_kummerSheaf k₀ l η) ≅
      kummerSheaf k₀ l (η * ξ)) := by
  obtain ⟨e⟩ := ProEtaleWeilSheaf.nonempty_iso_ihom_of_isotypic π₀ (deck k₀)
    (deck_comp k₀) (deck_add k₀) (isTorsorSplit_gmPow k₀) (character k₀ l (η * ξ))
    (character k₀ l η⁻¹) (gal_card_ne k₀ l) (inclusion k₀ l (η * ξ)).hom
    (inclusion k₀ l η⁻¹).hom (inclusion k₀ l ξ).hom
    (inclusion_deck k₀ l (η * ξ)) (inclusion_deck k₀ l η⁻¹)
    (fun g ↦ by
      have h : (character k₀ l (η * ξ) * character k₀ l η⁻¹) g = character k₀ l ξ g := by
        change (η * ξ * η⁻¹) g.toMul = ξ g.toMul
        rw [mul_comm η ξ, mul_inv_cancel_right]
      rw [h]
      exact inclusion_deck k₀ l ξ g)
    (isIso_kummerAdjoint k₀ l (η * ξ)) (isIso_kummerAdjoint k₀ l η⁻¹)
    (isIso_kummerAdjoint k₀ l ξ)
  obtain ⟨d⟩ := nonempty_iso_dual_kummerSheaf k₀ l η
  exact ⟨ObjectProperty.isoMk _
    (ihomMapIsoLeft ((ObjectProperty.ι _).mapIso d.symm) (kummerSheaf k₀ l ξ).obj ≪≫ e.symm)⟩

end Pairings

section Vanishing

theorem isGeometricallyIrreducible_kummerSheaf : (K₀).IsGeometricallyIrreducible := by
  let x := gmBasePoint k₀ 1
  let s := (gmScheme k₀ ↘ base₀).geometricFiberPoint IsAlgClosed.lift x.val x.property
  exact IsAdicLisseSheaf.isIrreducibleAdicLocalSystem_of_finrank_eq_one
    (isLisse_kummerSheaf k₀ l η) s (finrank_stalkObj_kummerSheaf k₀ l η s)

theorem subsingleton_geometricCoinvariants_kummerSheaf (hne : η ≠ 1) :
    Subsingleton ((K₀).geometricCoinvariants (isLisse_kummerSheaf k₀ l η)).carrier := by
  have : LocallyOfFiniteType (gmScheme k₀ ↘ base₀) := (gmOpen k₀).locallyOfFiniteType
  have h : IsIrreducibleAdicLocalSystem (K₀).obj.carrier :=
    isGeometricallyIrreducible_kummerSheaf k₀ l η
  have : Subsingleton ((K₀).obj.carrier ⟶ U₀) := by
    refine subsingleton_of_forall_eq 0 fun f ↦ ?_
    by_contra hf
    have := h.isIso_of_ne_zero isIrreducibleAdicLocalSystem_unit f hf
    obtain ⟨b, ⟨e⟩⟩ := WeilSheaf.exists_iso_constantTwist_of_iso_unit (F := K₀) (asIso f)
    have he (x : k₀ˣ) : η x = b.val := by
      rw [← traceFunction_kummerSheaf, WeilSheaf.traceFunction_eq_of_iso e,
        WeilSheaf.traceFunction_constantTwist, WeilSheaf.traceFunction_adicConstant, pow_one,
        mul_one]
    apply hne
    ext1 x
    rw [MulChar.one_apply_coe, he, ← he 1, Units.val_one, map_one]
  let G := (K₀).dual (isLisse_kummerSheaf k₀ l η)
  have : Subsingleton (U₀ ⟶ G.obj.carrier) := by
    let e : (U₀ ⟶ (Mod.ihom (K₀).obj.carrier).obj U₀) ≃ ((K₀).obj.carrier ⟶ U₀) :=
      Mod.transposeEquiv.trans (Iso.homCongr (Iso.refl _) (Mod.ihomRegularIso.app U₀))
    exact e.injective.subsingleton
  have : Subsingleton G.globalSections.carrier :=
    (bijective_globalSectionOfModHom G.obj.carrier).surjective.subsingleton
  change Subsingleton (Module.Dual (PadicAlgCl l) G.globalSections.carrier)
  infer_instance

theorem subsingleton_compactlySupportedCohomology_two_kummerSheaf (hne : η ≠ 1) :
    Subsingleton ((K₀).compactlySupportedCohomology 2).carrier := by
  have : SmoothOfRelativeDimension 1 (gmScheme k₀ ↘ base₀) :=
    AffineSpace.smoothOfRelativeDimension_one_of_isOpenImmersion (gmOpen k₀).ι
  obtain ⟨e⟩ := WeilSheaf.nonempty_equiv_compactlySupportedCohomology_two K₀
    (isLisse_kummerSheaf k₀ l η)
  exact @Function.Injective.subsingleton _ _ _ e.toLinearEquiv.injective
    (subsingleton_geometricCoinvariants_kummerSheaf k₀ l η hne)

end Vanishing

end Lines

section Quadratic

variable {K : Type u} [Field K] [Fintype K] [DecidableEq K] [Fact (ringChar K ≠ 2)]
  (l : ℕ) [Fact l.Prime] [Fact (ringChar K ≠ l)]

local notation "D" => (Fintype.card K / 2)
local notation "χ" => MulChar.ringHomComp (quadraticChar K) (Int.castRingHom (PadicAlgCl l))

/-- The Lang cover factors through the square cover. -/
private def halfPower (K : Type u) [Field K] [Fintype K] : gmScheme K ⟶ gmScheme K :=
  gmOfUnit K (gmCoord K ^ (Fintype.card K / 2))
    ((gmCoord_unit K).pow _)

private instance : (halfPower K).IsOver (Spec (.of K)) := by unfold halfPower; infer_instance

omit [DecidableEq K] in
private lemma halfPower_sq : halfPower K ≫ gmSq K = gmPow K ≫ 𝟙 _ := by
  have h := FiniteField.odd_card_of_char_ne_two (Fact.out : ringChar K ≠ 2)
  rw [Category.comp_id]
  apply gm_ext K (by simp only [comp_over])
  rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, gmSq_coord, map_pow,
    halfPower, gmOfUnit_coord, ← pow_mul, gmPow_coord, Nat.card_eq_fintype_card,
    show D * 2 = Fintype.card K - 1 by omega]

private def signIndex (g : Gal K) : Deck.{u} := if quadraticChar K g.toMul = 1 then 0 else 1

private lemma halfPower_equivariant (g : Gal K) :
    (deck K g).hom ≫ halfPower K = halfPower K ≫ (gmDeck K (signIndex g)).hom := by
  have h := quadraticChar_eq_pow_of_char_ne_two' (Fact.out : ringChar K ≠ 2) g.toMul
  apply gm_ext K (by simp only [comp_over])
  change (dilate K g ≫ halfPower K).appTop _ = _
  rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, halfPower, gmOfUnit_coord, map_pow,
    dilate_coord, mul_pow, ← map_pow, ← h, Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
  rcases quadraticChar_dichotomy g.toMul.ne_zero with he | he
  · simp only [signIndex, he, ite_true, gmDeck_zero, Iso.refl_hom, Scheme.Hom.id_appTop,
      CommRingCat.id_apply, gmOfUnit_coord, Int.cast_one, map_one, one_mul]
  · simp [signIndex, he, gmNeg_coord]

omit [Fact (ringChar K ≠ 2)] [Fact (ringChar K ≠ l)] in
private lemma signIndex_character (g : Gal K) :
    signChar l (signIndex g) = character K l χ g := by
  change _ = (quadraticChar K g.toMul : PadicAlgCl l)
  rcases quadraticChar_dichotomy g.toMul.ne_zero with he | he <;> simp [signIndex, he]

private lemma compare_square (B : WeilSheaf K l (gmScheme K))
    (j : B.obj ⟶ ProEtaleWeilSheaf.torsorPushforward K l (gmSq K))
    (he : ∀ g, j ≫ deckAction K l g = ProEtaleWeilSheaf.smulEnd (signChar l g) B.obj ≫ j)
    [IsIso (((ProEtaleWeilSheaf.upperStarLowerStarAdjunction K l (gmSq K)).homEquiv
      _ _).symm j)] : Nonempty (kummerSheaf K l χ ≅ B) := by
  let F := (WeilSheaf.upperStar (𝟙 (gmScheme K))).obj B
  let i := ProEtaleWeilSheaf.isotypicPullback (halfPower_sq (K := K)) j
  have hi : Nonempty (kummerSheaf K l χ ≅ F) := by
    refine identify K l χ (B := F) i (fun g ↦ ?_)
      (ProEtaleWeilSheaf.isIso_geometricFiberMap_adjoint (gmPow K) i
        (ProEtaleWeilSheaf.isIso_homEquiv_symm_isotypicPullback halfPower_sq j))
    rw [← signIndex_character]
    exact ProEtaleWeilSheaf.isotypicPullback_comp_torsorTranslation
      (deck K) (deck_comp K) (gmDeck K) (gmDeck_comp K) halfPower_sq j
      (signChar l) he signIndex halfPower_equivariant g
  exact ⟨hi.some ≪≫ (WeilSheaf.upperStarIdIso _).app _⟩

/-- For the quadratic character the Lang projector recovers the sign line. -/
theorem nonempty_iso_kummerSheaf_quadratic :
    Nonempty (kummerSheaf K l χ ≅ quadraticKummerSheaf K l) := by
  let j : (quadraticKummerSheaf K l).obj ⟶ ProEtaleWeilSheaf.torsorPushforward K l (gmSq K) :=
    (signInclusion K l).hom
  have : IsIso (((ProEtaleWeilSheaf.upperStarLowerStarAdjunction K l (gmSq K)).homEquiv
      _ _).symm j) := by
    refine @Endofunctor.IsoAlgebra.isIso_of_isIso_hom_f' _ _ _ _ _ _ ?_
    rw [ProEtaleWeilSheaf.homEquiv_symm_hom_f]
    exact isIso_signAdjoint K l
  exact compare_square l _ j (signInclusion_deckAction K l)

end Quadratic

section Mellin

open LegendreSheaf LegendreSymPower TameCurveBound

/-- Every complex character lifts uniquely, by counting the characters on each side. -/
theorem exists_lift_mulChar {l : ℕ} [Fact l.Prime] (ι : PadicAlgCl l →+* ℂ)
    (ξ : MulChar k₀ ℂ) : ∃! η : MulChar k₀ (PadicAlgCl l), η.ringHomComp ι = ξ := by
  have h : Function.Bijective (fun η : MulChar k₀ (PadicAlgCl l) ↦ η.ringHomComp ι) := by
    apply (Nat.bijective_iff_injective_and_card _).mpr
    exact ⟨MulChar.injective_ringHomComp ι.injective,
      (MulChar.card_eq_card_units_of_hasEnoughRootsOfUnity k₀ (PadicAlgCl l)).trans
        (MulChar.card_eq_card_units_of_hasEnoughRootsOfUnity k₀ ℂ).symm⟩
  obtain ⟨η, he⟩ := h.2 ξ
  exact ⟨η, he, fun _ ha ↦ h.1 (ha.trans he.symm)⟩

/-- The parameter map to the multiplicative group. -/
def parameterMap : legendreBase k₀ ⟶ gmScheme k₀ :=
  gmOfUnit k₀ (parameter k₀) (isUnit_parameter k₀)

/-- The complementary parameter on the same open curve. -/
def complementMap : legendreBase k₀ ⟶ gmScheme k₀ :=
  gmOfUnit k₀ (1 - parameter k₀) (by
    rw [← neg_sub]
    exact (isUnit_parameter_sub_one k₀).neg)

instance : (parameterMap k₀).IsOver base₀ := by unfold parameterMap; infer_instance
instance : (complementMap k₀).IsOver base₀ := by unfold complementMap; infer_instance

local notation "L₁" => FiniteField.galoisExtension k₀ 1

private lemma parameter_value (a : k₀) (h₀ : a ≠ 0) (h₁ : a ≠ 1) :
    (Scheme.ΓSpecIso (.of (L₁))).hom.hom
      ((legendreBasePoint k₀ a h₀ h₁).val.appTop (parameter k₀)) = algebraMap k₀ (L₁) a := by
  have h := fieldPointsEquiv_puncturedAffineLinePoint k₀ (punctures k₀) a
    (by simp [punctures, h₀, h₁])
  rw [AffineSpace.fieldPointsEquiv_apply, Scheme.Hom.mapFieldPoints_coe,
    Scheme.Hom.comp_appTop, CommRingCat.comp_apply] at h
  exact h

lemma parameterMap_point (a : k₀) (h₀ : a ≠ 0) (h₁ : a ≠ 1) :
    (parameterMap k₀).mapFieldPoints (L₁) (legendreBasePoint k₀ a h₀ h₁) =
      gmBasePoint k₀ (Units.mk0 a h₀) := by
  apply (gmPointsEquiv k₀ (L₁)).injective
  rw [gmBasePoint, gmPoint, Equiv.apply_symm_apply]
  apply Units.ext
  rw [gmPointsEquiv_val, Scheme.Hom.mapFieldPoints_coe, Scheme.Hom.comp_appTop,
    CommRingCat.comp_apply, parameterMap, gmOfUnit_coord, parameter_value]
  rfl

lemma complementMap_point (a : k₀) (h₀ : a ≠ 0) (h₁ : a ≠ 1) :
    (complementMap k₀).mapFieldPoints (L₁) (legendreBasePoint k₀ a h₀ h₁) =
      gmBasePoint k₀ (Units.mk0 (1 - a) (sub_ne_zero.mpr h₁.symm)) := by
  apply (gmPointsEquiv k₀ (L₁)).injective
  rw [gmBasePoint, gmPoint, Equiv.apply_symm_apply]
  apply Units.ext
  rw [gmPointsEquiv_val, Scheme.Hom.mapFieldPoints_coe, Scheme.Hom.comp_appTop,
    CommRingCat.comp_apply, complementMap, gmOfUnit_coord, map_sub, map_one, map_sub,
    map_one, parameter_value, ← map_one (algebraMap k₀ (L₁)), ← map_sub]
  rfl

variable (l : ℕ) [Fact l.Prime] [Fact (ringChar k₀ ≠ l)]
  (η : MulChar k₀ (PadicAlgCl l))

/-- The Kummer factor evaluated at the Legendre parameter. -/
def parameterLine : WeilSheaf k₀ l (legendreBase k₀) :=
  (WeilSheaf.upperStar (parameterMap k₀)).obj (kummerSheaf k₀ l η)

theorem isLisse_parameterLine : (parameterLine k₀ l η).IsLisse :=
  (isLisse_kummerSheaf k₀ l η).upperStar _

variable [Fact (ringChar k₀ ≠ 2)]

/-- The Legendre family twisted by `η(x)` and the quadratic character of `1 - x`. -/
def mellinLegendreSheaf : WeilSheaf k₀ l (legendreBase k₀) :=
  (parameterLine k₀ l η).tensorObj
    (KatzMC.kummerTwist (complementMap k₀) (legendreSheaf k₀ l))
    (isLisse_parameterLine k₀ l η)

local notation "M₀" => mellinLegendreSheaf k₀ l η

theorem isLisse_mellinLegendreSheaf : (M₀).IsLisse :=
  (isLisse_parameterLine k₀ l η).tensorObj
    (KatzMC.isLisse_kummerTwist _ (isLisse_legendreSheaf k₀ l))

theorem finrank_stalk_mellinLegendreSheaf (x : (legendreBase k₀).finitePoints) :
    Module.finrank (PadicAlgCl l) ((M₀).stalk x).carrier = 2 := by
  rw [mellinLegendreSheaf, KatzMC.finrank_stalk_tensorObj, KatzMC.finrank_stalk_kummerTwist,
    finrank_stalk_legendreSheaf, parameterLine, WeilSheaf.finrank_stalk_upperStar,
    finrank_stalk_kummerSheaf, one_mul]

private def minusOnePoint : (legendreBase k₀).finitePoints :=
  parameterPoint (-1 : k₀) (neg_ne_zero.mpr one_ne_zero) (fun h ↦
    Ring.two_ne_zero (Fact.out : ringChar k₀ ≠ 2)
      (by rw [← one_add_one_eq_two, ← neg_eq_iff_add_eq_zero]; exact h))

theorem finrank_stalkObj_mellinLegendreSheaf
    (s : Spec (.of (AlgebraicClosure k₀)) ⟶ (legendreBase k₀ ↘ base₀).geometricFiber) :
    Module.finrank (PadicAlgCl l) ((WeilCoefficients.toModuleCat l).obj
      ((M₀).stalkObj s)) = 2 := by
  let := Fintype.ofFinite k₀
  have hF := isLisse_mellinLegendreSheaf k₀ l η
  have : IrreducibleSpace (legendreBase k₀ ↘ base₀).geometricFiber :=
    (NecklaceMC.puncturedDatum _ _ hF).irreducibleSpace_geometricFiber
  let x := minusOnePoint k₀
  exact (ProEtale.IsAdicLisseSheaf.finrank_geometricStalkFunctor_eq hF s
    ((legendreBase k₀ ↘ base₀).geometricFiberPointOfFinitePoint x)).trans
      (finrank_stalk_mellinLegendreSheaf k₀ l η x)

theorem isPunctuallyPureOfWeight_mellinLegendreSheaf (ι : PadicAlgCl l →+* ℂ) :
    (M₀).IsPunctuallyPureOfWeight ι 1 := by
  have h : (parameterLine k₀ l η).IsPunctuallyPureOfWeight ι 0 :=
    (isPunctuallyPureOfWeight_kummerSheaf k₀ l η ι).upperStar _
  simpa only [zero_add, mellinLegendreSheaf] using
    WeilSheaf.IsPunctuallyPureOfWeight.tensorObj (isLisse_parameterLine k₀ l η) h
      (KatzMC.isPunctuallyPureOfWeight_kummerTwist (complementMap k₀)
        (isPunctuallyPureOfWeight_legendreSheaf k₀ l ι))

end Mellin

open LegendreSheaf LegendreSymPower TameCurveBound

section Irreducibility

open ProEtale

variable {l : ℕ} [Fact l.Prime]

/-- On the geometric fiber the inverse line undoes the twist on every sheaf. -/
private def inverseIso {Y : Scheme.{u}} {L R : AdicSheaf l Y}
    (h : IsAdicLisseSheaf ((AdicSheaf.ihom L).obj (AdicSheaf.unit l Y)))
    (e : (AdicSheaf.ihom ((AdicSheaf.ihom L).obj (AdicSheaf.unit l Y))).obj R ≅
      AdicSheaf.unit l Y) :
    AdicSheaf.ihom ((AdicSheaf.ihom R).obj (AdicSheaf.unit l Y)) ⋙
      AdicSheaf.ihom ((AdicSheaf.ihom L).obj (AdicSheaf.unit l Y)) ≅ 𝟭 _ := by
  let A := AdicSheaf.unit l Y
  let M := (AdicSheaf.ihom L).obj A
  let d : (AdicSheaf.ihom ((AdicSheaf.ihom M).obj R)).obj A ≅ A :=
    (Mod.ihomMapIso e.symm).app A ≪≫ Mod.ihomRegularIso.app A
  let a : AdicSheaf.ihom ((AdicSheaf.ihom ((AdicSheaf.ihom M).obj R)).obj A) ≅
      AdicSheaf.ihom ((AdicSheaf.ihom R).obj A) ⋙ AdicSheaf.ihom M :=
    NatIso.ofComponents (fun G ↦
      have := h.isIso_ihomIhomComparison R A G
      asIso (Mod.ihomIhomComparison M R A G))
      (fun f ↦ Mod.ihomIhomComparison_naturality_right M R A f)
  exact a.symm ≪≫ Mod.ihomMapIso d.symm ≪≫ Mod.ihomRegularIso

private theorem irreducible_of_inverse {Y : Scheme.{u}}
    (T R : AdicSheaf l Y ⥤ AdicSheaf l Y) (e : T ⋙ R ≅ 𝟭 _) (d : R ⋙ T ≅ 𝟭 _)
    (hl : ∀ G, IsAdicLisseSheaf G → IsAdicLisseSheaf (T.obj G))
    (hr : ∀ G, IsAdicLisseSheaf G → IsAdicLisseSheaf (R.obj G))
    {G : AdicSheaf l Y} (hG : IsIrreducibleAdicLocalSystem G) :
    IsIrreducibleAdicLocalSystem (T.obj G) := by
  let E := CategoryTheory.Equivalence.mk T R e.symm d
  have : T.IsEquivalence := E.isEquivalence_functor
  have : R.IsEquivalence := E.isEquivalence_inverse
  refine ⟨hl _ hG.1, fun hz ↦ hG.2.1 ((R.map_isZero hz).of_iso (e.app G).symm), ?_⟩
  intro H i hi hH
  have hm := R.map_mono i
  rcases (hG.of_iso (e.app G).symm).2.2 _ (R.map i) hm (hr _ hH) with hz | hiso
  · exact Or.inl ((T.map_isZero hz).of_iso (d.app H).symm)
  · exact Or.inr (isIso_of_reflects_iso i R)

variable [Fact (ringChar k₀ ≠ l)] (η : MulChar k₀ (PadicAlgCl l))

theorem nonempty_iso_parameterLine_mul (ξ : MulChar k₀ (PadicAlgCl l)) (h : η * ξ = 1) :
    Nonempty ((parameterLine k₀ l η).tensorObj (parameterLine k₀ l ξ)
      (isLisse_parameterLine k₀ l η) ≅ WeilSheaf.adicConstant k₀ l (legendreBase k₀)) := by
  have : LocallyOfFiniteType (gmScheme k₀ ↘ base₀) := (gmOpen k₀).locallyOfFiniteType
  have hm := nonempty_iso_kummerSheaf_mul k₀ l η ξ
  rw [h] at hm
  obtain ⟨e⟩ := hm
  obtain ⟨d⟩ := nonempty_iso_kummerSheaf_one k₀ l
  exact ⟨(WeilSheaf.upperStarTensorObjIso (parameterMap k₀) _ _
    (isLisse_kummerSheaf k₀ l η)).symm ≪≫ (WeilSheaf.upperStar (parameterMap k₀)).mapIso
      (e ≪≫ d) ≪≫ WeilSheaf.upperStarAdicConstantIso _⟩

variable [Fact (ringChar k₀ ≠ 2)]

/-- A single geometric stalk suffices to test for rank-one local systems.
The source line and the morphism need no Frobenius structure. -/
theorem isGeometricallyIrreducible_legendreSheaf_iff
    (s : Spec (.of (AlgebraicClosure k₀)) ⟶ (legendreBase k₀ ↘ base₀).geometricFiber) :
    (legendreSheaf k₀ l).IsGeometricallyIrreducible ↔
      ∀ L : AdicSheaf l (legendreBase k₀ ↘ base₀).geometricFiber, IsAdicLisseSheaf L →
        Module.finrank (PadicAlgCl l)
          ((WeilCoefficients.toModuleCat l).obj ((geometricStalkFunctor l s).obj L)) = 1 →
        Subsingleton (L ⟶ (legendreSheaf k₀ l).obj.carrier) := by
  let := Fintype.ofFinite k₀
  have hF : IsAdicLisseSheaf (legendreSheaf k₀ l).obj.carrier := isLisse_legendreSheaf k₀ l
  have : IrreducibleSpace (legendreBase k₀ ↘ base₀).geometricFiber :=
    (NecklaceMC.puncturedDatum _ _ (isLisse_legendreSheaf k₀ l)).irreducibleSpace_geometricFiber
  have h₂ : Module.finrank (PadicAlgCl l) ((WeilCoefficients.toModuleCat l).obj
      ((geometricStalkFunctor l s).obj (legendreSheaf k₀ l).obj.carrier)) = 2 :=
    finrank_stalkObj_legendreSheaf (l := l) s
  constructor
  · intro hi L hL h₁
    refine subsingleton_of_forall_eq 0 fun i ↦ ?_
    by_contra h
    have := (hL.isIrreducibleAdicLocalSystem_of_finrank_eq_one s h₁).isIso_of_ne_zero hi i h
    have e := ((geometricStalkFunctor l s ⋙ WeilCoefficients.toModuleCat l).mapIso
      (asIso i)).toLinearEquiv.finrank_eq
    exact absurd (h₁.symm.trans (e.trans h₂)) (by decide)
  · intro h
    refine ⟨hF, fun hz ↦ ?_, fun L i hi hL ↦ ?_⟩
    · rw [(hF.isZero_iff_finrank_geometricStalkFunctor_eq_zero s).mp hz] at h₂
      contradiction
    have hle := finrank_geometricStalkFunctor_le_of_mono hF i s
    rw [h₂] at hle
    by_cases hz : IsZero L
    · exact Or.inl hz
    have hn := mt (hL.isZero_iff_finrank_geometricStalkFunctor_eq_zero s).mpr hz
    have hne : i ≠ 0 := by
      intro he
      exact hz ((IsZero.iff_id_eq_zero _).mpr ((cancel_mono i).mp (by simp [he])))
    exact Or.inr (hL.isIso_of_mono_of_finrank_eq hF i s (by
      rw [h₂]
      by_contra hlt
      exact hne ((h L hL (by omega)).elim i 0)))

theorem isGeometricallyIrreducible_mellinLegendreSheaf
    (hi : (legendreSheaf k₀ l).IsGeometricallyIrreducible) :
    (mellinLegendreSheaf k₀ l η).IsGeometricallyIrreducible := by
  obtain ⟨e⟩ := nonempty_iso_parameterLine_mul k₀ η η⁻¹ (mul_inv_cancel _)
  obtain ⟨d⟩ := nonempty_iso_parameterLine_mul k₀ η⁻¹ η (inv_mul_cancel _)
  have hL := (isLisse_parameterLine k₀ l η).dual
  have hR := (isLisse_parameterLine k₀ l η⁻¹).dual
  let a := inverseIso (L := (parameterLine k₀ l η).obj.carrier)
    (R := (parameterLine k₀ l η⁻¹).obj.carrier) hL
    ((WeilSheaf.carrierFunctor k₀ l _).mapIso e)
  let b := inverseIso (L := (parameterLine k₀ l η⁻¹).obj.carrier)
    (R := (parameterLine k₀ l η).obj.carrier) hR
    ((WeilSheaf.carrierFunctor k₀ l _).mapIso d)
  exact irreducible_of_inverse _ _ b a (fun _ hG ↦ IsAdicLisseSheaf.ihom hL hG)
    (fun _ hG ↦ IsAdicLisseSheaf.ihom hR hG)
    (NecklaceMC.isGeometricallyIrreducible_kummerTwist (complementMap k₀) hi)

theorem subsingleton_geometricCoinvariants_mellinLegendreSheaf
    (hi : (legendreSheaf k₀ l).IsGeometricallyIrreducible) :
    Subsingleton ((mellinLegendreSheaf k₀ l η).geometricCoinvariants
      (isLisse_mellinLegendreSheaf k₀ l η)).carrier := by
  let := Fintype.ofFinite k₀
  have : IrreducibleSpace (legendreBase k₀ ↘ base₀).geometricFiber :=
    (NecklaceMC.puncturedDatum _ _ (isLisse_legendreSheaf k₀ l)).irreducibleSpace_geometricFiber
  let x := minusOnePoint k₀
  exact NecklaceMC.subsingleton_geometricCoinvariants_of_geometricallyIrreducible_of_two_le_finrank
    (isGeometricallyIrreducible_mellinLegendreSheaf k₀ η hi)
    (finrank_stalk_mellinLegendreSheaf k₀ l η x).ge

end Irreducibility

section Sums

variable {K : Type u} [Field K] [Fintype K] [DecidableEq K]
  [Fact (ringChar K ≠ 2)] {l : ℕ} [Fact l.Prime] [Fact (ringChar K ≠ l)]
  (η : MulChar K (PadicAlgCl l))

local notation "M₀" => mellinLegendreSheaf K l η

theorem traceFunction_mellinLegendreSheaf (a : K) (h₀ : a ≠ 0) (h₁ : a ≠ 1) :
    (M₀).traceFunction 1 (legendreBasePoint K a h₀ h₁) =
      η a * (quadraticChar K (1 - a) : PadicAlgCl l) *
        (legendreSheaf K l).traceFunction 1 (legendreBasePoint K a h₀ h₁) := by
  rw [mellinLegendreSheaf, WeilSheaf.traceFunction_tensorObj,
    KatzMC.traceFunction_kummerTwist, parameterLine, WeilSheaf.traceFunction_upperStar,
    parameterMap_point, traceFunction_kummerSheaf, quadraticKummerPullback,
    WeilSheaf.traceFunction_upperStar, complementMap_point,
    traceFunction_quadraticKummerSheaf_one, mul_comm, ← mul_assoc]
  rfl

variable (ι : PadicAlgCl l →+* ℂ) (hq : Fintype.card K % 4 = 1)
  (ξ : MulChar K ℂ) (hξ : η.ringHomComp ι = ξ)
include hξ

/-- The minus sign converts the trace of first cohomology to the positive cubic sum. -/
theorem mellinSignedSum_eq_sum_mellinLegendreSheaf :
    mellinSignedSum K hq ξ = -(Fintype.card K : ℂ)⁻¹ *
      ∑ a ∈ Finset.univ.filter (· ∉ punctures K),
        if ha : a ∉ punctures K then
          ι ((M₀).traceFunction 1 (puncturedAffineLinePoint K (punctures K) a ha)) else 0 := by
  have e : Finset.univ.filter (· ∉ punctures K) =
      (Finset.univ.erase (0 : K)).erase 1 := by
    ext a
    simp [punctures, and_comm]
  rw [mellinSignedSum, ← e, neg_mul, ← mul_neg, ← Finset.sum_neg_distrib, ← hξ]
  refine congrArg (_ * ·) (Finset.sum_congr rfl fun a ha ↦ ?_)
  have h := (Finset.mem_filter.mp ha).2
  rw [dite_eq_left h]
  simp only [punctures, Finset.mem_cons, Finset.mem_singleton, not_or] at h
  rw [show puncturedAffineLinePoint K (punctures K) a _ = legendreBasePoint K a h.1 h.2
    from rfl, traceFunction_mellinLegendreSheaf, map_mul, map_mul, map_intCast,
    map_traceFunction_legendreSheaf, mul_neg, neg_neg]
  rfl

/-- The weight-one curve bound cancels the normalization exactly. -/
theorem norm_mellinSignedSum_le_finrank_h1
    (hc : Subsingleton ((M₀).geometricCoinvariants (isLisse_mellinLegendreSheaf K l η)).carrier) :
    ‖mellinSignedSum K hq ξ‖ ≤
      (Module.finrank (PadicAlgCl l) ((M₀).compactlySupportedCohomology 1).carrier : ℝ) := by
  have h := norm_sum_puncturedAffineLine_le_finrank_h1 (S := punctures K)
    (isLisse_mellinLegendreSheaf K l η) hc (isPunctuallyPureOfWeight_mellinLegendreSheaf K l η ι)
  rw [show ((1 : ℝ) + 1) / 2 = 1 by norm_num, Real.rpow_one, Nat.card_eq_fintype_card,
    mul_comm] at h
  rw [mellinSignedSum_eq_sum_mellinLegendreSheaf η ι hq ξ hξ, norm_mul, norm_neg,
    norm_inv, Complex.norm_natCast]
  exact (inv_mul_le_iff₀ (by positivity : (0 : ℝ) < Fintype.card K)).mpr h

/-- Geometric irreducibility kills the top cohomology. The tame Euler characteristic
then fixes the dimension of the first cohomology at two. -/
theorem norm_mellinSignedSum_le_two_of_tame_eulerChar
    (hi : (legendreSheaf K l).IsGeometricallyIrreducible)
    (he : compactlySupportedEulerChar (M₀) = -2) :
    ‖mellinSignedSum K hq ξ‖ ≤ 2 := by
  have hc := subsingleton_geometricCoinvariants_mellinLegendreSheaf K η hi
  have hr := finrank_h1_eq_of_eulerChar (b := 3) (r := 2)
    (isLisse_mellinLegendreSheaf K l η) hc (by decide) (by norm_num; exact he)
  exact (norm_mellinSignedSum_le_finrank_h1 η ι hq ξ hξ hc).trans_eq (by rw [hr]; norm_num)

omit hξ [Fact (ringChar K ≠ 2)] in
/-- Both exceptional characters have elementary bounds. -/
theorem norm_mellinSignedSum_le_two_of_degenerate
    (h : ξ = 1 ∨ ξ = (quadraticChar K).ringHomComp (Int.castRingHom ℂ)) :
    ‖mellinSignedSum K hq ξ‖ ≤ 2 := by
  rcases h with rfl | rfl
  · exact norm_mellinSignedSum_one_le hq
  · exact norm_mellinSignedSum_quad_le hq

end Sums

/-- The coefficient prime can be fixed at two for every prime in the uniform bound. -/
theorem mellinUniformBound_of_legendre_irred_and_eulerChar
    (hi : ∀ (p : ℕ) [Fact p.Prime] (_ : p % 4 = 1) [Fact (ringChar (ZMod p) ≠ 2)],
      (legendreSheaf (ZMod p) 2).IsGeometricallyIrreducible)
    (he : ∀ (p : ℕ) [Fact p.Prime] (_ : p % 4 = 1) [Fact (ringChar (ZMod p) ≠ 2)]
      (η : MulChar (ZMod p) (PadicAlgCl 2)),
      compactlySupportedEulerChar (mellinLegendreSheaf (ZMod p) 2 η) = -2) :
    Quartet.MellinUniformBound := by
  intro p hp hp4 hq ξ
  have : Fact (ringChar (ZMod p) ≠ 2) := ⟨char_ne_two_of_card_mod_four _ hq⟩
  obtain ⟨ι⟩ := PadicAlgCl.nonempty_ringHom_complex 2
  obtain ⟨η, hη, -⟩ := exists_lift_mulChar (ZMod p) ι ξ
  exact norm_mellinSignedSum_le_two_of_tame_eulerChar η ι hq ξ hη (hi p hp4) (he p hp4 η)

end Paley.Arithmetic.MellinSheaf
