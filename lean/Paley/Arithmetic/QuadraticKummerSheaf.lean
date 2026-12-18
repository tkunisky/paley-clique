/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import WeilConjectures.AlgebraicGeometry.AffineSpace.Line
public import WeilConjectures.AlgebraicGeometry.GeometricFrobenius.Irreducible
public import WeilConjectures.AlgebraicGeometry.AffineSpace.PolynomialMap
public import WeilConjectures.WeilSheaf.ArtinSchreierPurity
public import WeilConjectures.WeilSheaf.ArtinSchreierIsotypic
public import WeilConjectures.WeilSheaf.CurveTopCohomology
public import WeilConjectures.WeilSheaf.Dual
public import WeilConjectures.WeilSheaf.GeometricallyConstant
public import WeilConjectures.WeilSheaf.LisseFiltration
public import WeilConjectures.WeilSheaf.TraceFunctionVanishing
public import WeilConjectures.WeilSheaf.FiniteEtaleLisse
public import WeilConjectures.WeilSheaf.FiniteLeray
public import WeilConjectures.WeilSheaf.FiniteLowerStar
public import WeilConjectures.WeilSheaf.TraceFunctionSquaring
public import WeilConjectures.WeilSheaf.TraceFunction
public import WeilConjectures.SixFunctors.ProEtale.Adic.IrreducibleLisse

/-!
# The quadratic Kummer sheaf

The squaring map on the punctured affine line splits after pullback to itself.
We take the sign summand of the pushforward and compute its trace by counting square roots.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry Polynomial
open scoped ProEtale

namespace Paley.Arithmetic.QuadraticKummer

variable (k₀ : Type u) [Field k₀]

local notation "S" => Spec (CommRingCat.of k₀)
local notation "t" => AffineSpace.coord S PUnit.unit

/-- The open subscheme of the affine line where its coordinate is invertible. -/
def gmOpen : (affineLine k₀).Opens := (affineLine k₀).basicOpen t

/-- The multiplicative group over the ground field. -/
abbrev gmScheme : Scheme.{u} := (gmOpen k₀).toScheme

instance : QuasiCompact (gmScheme k₀ ↘ S) := by
  change QuasiCompact ((gmOpen k₀).ι ≫ affineLine k₀ ↘ S)
  unfold gmOpen
  infer_instance

instance : IsSeparated (gmScheme k₀ ↘ S) :=
  inferInstanceAs (IsSeparated ((gmOpen k₀).ι ≫ affineLine k₀ ↘ S))

/-- The coordinate on the punctured line. -/
def gmCoord : Γ(gmScheme k₀, ⊤) := (gmOpen k₀).ι.appTop t

lemma gmCoord_unit : IsUnit (gmCoord k₀) :=
  Scheme.isUnit_ι_appTop_basicOpen _ _

section Functions

variable {U : Scheme.{u}} [U.Over (Spec (CommRingCat.of k₀))]

/-- The map to the punctured line represented by an invertible regular function. -/
def gmOfUnit (a : Γ(U, ⊤)) (ha : IsUnit a) : U ⟶ gmScheme k₀ :=
  IsOpenImmersion.lift (gmOpen k₀).ι (affineLine.homOfSection k₀ a) (by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨x, rfl⟩
    change x ∈ (affineLine.homOfSection k₀ a) ⁻¹ᵁ (affineLine k₀).basicOpen t
    rw [Scheme.preimage_basicOpen_top, affineLine.homOfSection,
      AffineSpace.homOfVector_appTop_coord, Scheme.basicOpen_of_isUnit _ ha]
    exact trivial)

@[reassoc]
lemma gmOfUnit_ι (a : Γ(U, ⊤)) (ha : IsUnit a) :
    gmOfUnit k₀ a ha ≫ (gmOpen k₀).ι = affineLine.homOfSection k₀ a :=
  IsOpenImmersion.lift_fac _ _ _

instance (a : Γ(U, ⊤)) (ha : IsUnit a) : (gmOfUnit k₀ a ha).IsOver S := by
  constructor
  change _ ≫ (gmOpen k₀).ι ≫ affineLine k₀ ↘ S = _
  rw [gmOfUnit_ι_assoc, comp_over]

@[simp]
lemma gmOfUnit_coord (a : Γ(U, ⊤)) (ha : IsUnit a) :
    (gmOfUnit k₀ a ha).appTop (gmCoord k₀) = a := by
  rw [gmCoord, ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, gmOfUnit_ι,
    affineLine.homOfSection, AffineSpace.homOfVector_appTop_coord]

end Functions

lemma gm_ext {U : Scheme.{u}} {f g : U ⟶ gmScheme k₀}
    (h₁ : f ≫ gmScheme k₀ ↘ S = g ≫ gmScheme k₀ ↘ S)
    (h₂ : f.appTop (gmCoord k₀) = g.appTop (gmCoord k₀)) : f = g := by
  apply (cancel_mono (gmOpen k₀).ι).mp
  refine AffineSpace.hom_ext ?_ fun _ ↦ ?_
  · rw [Category.assoc, Category.assoc]
    exact h₁
  · rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop]
    exact h₂

instance : Nonempty (gmScheme k₀) :=
  ⟨gmOfUnit k₀ (1 : Γ(S, ⊤)) isUnit_one (IsLocalRing.closedPoint k₀)⟩

instance : GeometricallyIrreducible (gmScheme k₀ ↘ S) :=
  GeometricallyIrreducible.comp_of_isOpenImmersion (gmOpen k₀).ι (affineLine k₀ ↘ S)

instance : UniversallyOpen (gmScheme k₀ ↘ S) :=
  inferInstanceAs (UniversallyOpen ((gmOpen k₀).ι ≫ affineLine k₀ ↘ S))

instance : IrreducibleSpace (gmScheme k₀ ↘ S).geometricFiber :=
  Scheme.Hom.irreducibleSpace_geometricFiber _

/-- The squaring cover. -/
def gmSq : gmScheme k₀ ⟶ gmScheme k₀ :=
  gmOfUnit k₀ (gmCoord k₀ ^ 2) ((gmCoord_unit k₀).pow 2)

instance : (gmSq k₀).IsOver S := by unfold gmSq; infer_instance

@[simp]
lemma gmSq_coord : (gmSq k₀).appTop (gmCoord k₀) = gmCoord k₀ ^ 2 :=
  gmOfUnit_coord _ _ _

private lemma polynomialMap_sq_coord :
    (affineLine.polynomialMap (X ^ 2 : k₀[X])).appTop t = t ^ 2 := by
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
      (MvPolynomial.aeval (R := k₀) (fun _ : PUnit.{u + 1} ↦ X ^ 2 : _ → k₀[X])
        (MvPolynomial.X PUnit.unit)) =
    (Scheme.ΓSpecIso (.of k₀[X])).inv
      (MvPolynomial.uniqueAlgEquiv k₀ PUnit.{u + 1} (MvPolynomial.X PUnit.unit)) ^ 2
  simp

lemma gmSq_pullback :
    IsPullback (gmSq k₀) (gmOpen k₀).ι (gmOpen k₀).ι
      (affineLine.polynomialMap (X ^ 2 : k₀[X])) := by
  apply IsOpenImmersion.isPullback
  · refine AffineSpace.hom_ext (by simp only [comp_over]) fun _ ↦ ?_
    rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, polynomialMap_sq_coord,
      map_pow, Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
    exact (gmSq_coord k₀).symm
  · rw [Scheme.Opens.opensRange_ι, gmOpen, Scheme.preimage_basicOpen_top,
      polynomialMap_sq_coord, Scheme.basicOpen_pow _ _ (by decide)]

instance isFinite_gmSq : IsFinite (gmSq k₀) :=
  MorphismProperty.of_isPullback (gmSq_pullback k₀).flip
    (affineLine.isFinite_polynomialMap (monic_X_pow 2) (by simp))

/-- The congruence used for Paley graphs implies odd characteristic. -/
lemma char_ne_two_of_card_mod_four [Fintype k₀] (h : Fintype.card k₀ % 4 = 1) :
    ringChar k₀ ≠ 2 := by
  rw [Ne, FiniteField.even_card_iff_char_two]
  omega

section Etale

variable [Fact (ringChar k₀ ≠ 2)]

instance etale_gmSq : Etale (gmSq k₀) := by
  let p := affineLine.polynomialMap (X ^ 2 : k₀[X])
  have : Etale (p ∣_ gmOpen k₀) := by
    refine affineLine.etale_morphismRestrict_polynomialMap (monic_X_pow 2) (by simp) ?_
    intro x hx
    rw [Scheme.Hom.mem_preimage, gmOpen, affineLine.polynomialMap_mem_basicOpen_iff] at hx
    change derivative (X ^ 2 : k₀[X]) ∉ ((affineLine.isoSpecPolynomial k₀).hom x).asIdeal
    rw [derivative_X_pow]
    have hu : IsUnit (C (2 : k₀)) := by
      exact (isUnit_iff_ne_zero.mpr (Ring.two_ne_zero
        (show ringChar k₀ ≠ 2 from Fact.out))).map (C : k₀ →+* k₀[X])
    intro h
    apply hx
    rw [sq]
    exact Ideal.mul_mem_left _ _ ((Ideal.unit_mul_mem_iff_mem _ hu).mp (by simpa using h))
  rw [← IsPullback.isoIsPullback_hom_fst _ _ (gmSq_pullback k₀)
    (isPullback_morphismRestrict p (gmOpen k₀))]
  infer_instance

instance surjective_gmSq : Surjective (gmSq k₀) := by
  have : IrreducibleSpace (gmScheme k₀) :=
    GeometricallyIrreducible.irreducibleSpace (gmScheme k₀ ↘ S) (gmScheme k₀ ↘ S).isOpenMap
  exact ⟨Set.range_eq_univ.mp (IsClopen.eq_univ
    ⟨(gmSq k₀).isClosedMap.isClosed_range, (gmSq k₀).isOpenMap.isOpen_range⟩
    (Set.range_nonempty _))⟩

end Etale

/-- Negation on the punctured line. -/
def gmNeg : gmScheme k₀ ≅ gmScheme k₀ where
  hom := gmOfUnit k₀ (-gmCoord k₀) (gmCoord_unit k₀).neg
  inv := gmOfUnit k₀ (-gmCoord k₀) (gmCoord_unit k₀).neg
  hom_inv_id := by
    apply gm_ext k₀ (by simp only [comp_over])
    rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, gmOfUnit_coord, map_neg,
      gmOfUnit_coord, neg_neg, Scheme.Hom.id_appTop, CommRingCat.id_apply]
  inv_hom_id := by
    apply gm_ext k₀ (by simp only [comp_over])
    rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, gmOfUnit_coord, map_neg,
      gmOfUnit_coord, neg_neg, Scheme.Hom.id_appTop, CommRingCat.id_apply]

instance : (gmNeg k₀).hom.IsOver S := by unfold gmNeg; infer_instance

@[simp]
lemma gmNeg_coord : (gmNeg k₀).hom.appTop (gmCoord k₀) = -gmCoord k₀ :=
  gmOfUnit_coord _ _ (gmCoord_unit k₀).neg

@[simp]
lemma gmNeg_sq : (gmNeg k₀).hom ≫ (gmNeg k₀).hom = 𝟙 _ := (gmNeg k₀).hom_inv_id

@[reassoc (attr := simp)]
lemma gmNeg_gmSq : (gmNeg k₀).hom ≫ gmSq k₀ = gmSq k₀ := by
  apply gm_ext k₀ (by simp only [comp_over])
  rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, gmSq_coord, map_pow, gmNeg_coord, neg_sq]

/-- The split torsor API takes the group in the same universe as the scheme. -/
abbrev Deck := ULift.{u} (ZMod 2)

private lemma deck_cases (g : Deck.{u}) : g = 0 ∨ g = 1 := by
  have h : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  exact (h g.down).imp (fun e ↦ ULift.ext e) (fun e ↦ ULift.ext e)

private lemma deck_add : (1 : Deck.{u}) + 1 = 0 := ULift.ext (by decide)

/-- The deck action of the cyclic group of order two. -/
def gmDeck (g : Deck.{u}) : gmScheme k₀ ≅ gmScheme k₀ :=
  if g = 0 then Iso.refl _ else gmNeg k₀

@[simp] lemma gmDeck_zero : gmDeck k₀ 0 = Iso.refl _ := by simp [gmDeck]

@[simp] lemma gmDeck_one : gmDeck k₀ 1 = gmNeg k₀ := by simp [gmDeck]

instance (g : Deck.{u}) : (gmDeck k₀ g).hom.IsOver S := by
  constructor
  rcases deck_cases g with rfl | rfl <;> simp [comp_over]

lemma gmDeck_comp (g : Deck.{u}) : (gmDeck k₀ g).hom ≫ gmSq k₀ = gmSq k₀ := by
  rcases deck_cases g with rfl | rfl <;> simp

lemma gmDeck_add (g h : Deck.{u}) :
    (gmDeck k₀ (g + h)).hom = (gmDeck k₀ g).hom ≫ (gmDeck k₀ h).hom := by
  rcases deck_cases g with rfl | rfl <;> rcases deck_cases h with rfl | rfl <;> simp [deck_add]

/-- The action with the ordinary small group as index. -/
def gmDeckZMod (g : ZMod 2) := gmDeck k₀ (ULift.up g)

@[simp]
lemma gmDeckZMod_zero : gmDeckZMod k₀ 0 = Iso.refl _ := gmDeck_zero k₀

@[simp]
lemma gmDeckZMod_one : gmDeckZMod k₀ 1 = gmNeg k₀ := gmDeck_one k₀

lemma gmDeckZMod_comp (g : ZMod 2) : (gmDeckZMod k₀ g).hom ≫ gmSq k₀ = gmSq k₀ :=
  gmDeck_comp k₀ (ULift.up g)

lemma gmDeckZMod_add (g h : ZMod 2) :
    (gmDeckZMod k₀ (g + h)).hom = (gmDeckZMod k₀ g).hom ≫ (gmDeckZMod k₀ h).hom :=
  gmDeck_add k₀ (ULift.up g) (ULift.up h)

section Torsor

variable [Fact (ringChar k₀ ≠ 2)]

private lemma two_unit {U : Scheme.{u}} (f : U ⟶ S) : IsUnit (2 : Γ(U, ⊤)) := by
  have h := (isUnit_iff_ne_zero.mpr (Ring.two_ne_zero
    (show ringChar k₀ ≠ 2 from Fact.out))).map
    (f.appTop.hom.comp (Scheme.ΓSpecIso (.of k₀)).inv.hom)
  rwa [map_ofNat] at h

/-- The deck transformation is nontrivial in odd characteristic. -/
lemma gmNeg_ne_id : (gmNeg k₀).hom ≠ 𝟙 _ := by
  intro h
  have e := gmNeg_coord k₀
  rw [h, Scheme.Hom.id_appTop, CommRingCat.id_apply] at e
  have hu := (two_unit k₀ (gmScheme k₀ ↘ S)).mul (gmCoord_unit k₀)
  apply hu.ne_zero
  rw [two_mul, ← eq_neg_iff_add_eq_zero]
  exact e

/-- On the fiber product with coordinates `a,b`, the two graphs are the disjoint
basic opens `D(a+b)` and `D(a-b)`. Their union is `D(2a)`. -/
theorem isTorsorSplit_gmSq :
    ProEtale.IsTorsorSplit (gmSq k₀) (gmDeck k₀) (gmDeck_comp k₀) := by
  let p := gmSq k₀
  let W := pullback p p
  let f := pullback.fst p p
  let j := pullback.snd p p
  let a : Γ(W, ⊤) := f.appTop (gmCoord k₀)
  let b : Γ(W, ⊤) := j.appTop (gmCoord k₀)
  have hfj : f ≫ gmScheme k₀ ↘ S = j ≫ gmScheme k₀ ↘ S := by
    rw [← comp_over p S, ← Category.assoc, ← Category.assoc, pullback.condition]
  have hab : (a + b) * (a - b) = 0 := by
    rw [← sq_sub_sq, sub_eq_zero]
    have h := congrArg (fun z ↦ z.appTop (gmCoord k₀))
      (pullback.condition (f := gmSq k₀) (g := gmSq k₀))
    rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
      CommRingCat.comp_apply, gmSq_coord, map_pow, map_pow] at h
    exact h
  let d (g : Deck.{u}) := if g = 0 then a + b else a - b
  have d₀ : d 0 = a + b := by simp [d]
  have d₁ : d 1 = a - b := by simp [d]
  let s (g : Deck.{u}) : gmScheme k₀ ⟶ W :=
    pullback.lift (𝟙 _) (gmDeck k₀ g).hom (by simp [p, gmDeck_comp])
  have sf (g) : s g ≫ f = 𝟙 _ := pullback.lift_fst _ _ _
  have sj (g) : s g ≫ j = (gmDeck k₀ g).hom := pullback.lift_snd _ _ _
  have key (g : Deck.{u}) : IsOpenImmersion (s g) ∧
      Set.range (s g) = W.basicOpen (d g) := by
    refine isOpenImmersion_and_range_eq_of_section f _ (sf g) _ ?_ ?_
    · have ha : (s g).appTop a = gmCoord k₀ := by
        unfold a
        rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop,
          sf, Scheme.Hom.id_appTop, CommRingCat.id_apply]
      have hb : (s g).appTop b = (gmDeck k₀ g).hom.appTop (gmCoord k₀) := by
        unfold b
        rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, sj]
      rw [Scheme.preimage_basicOpen_top]
      apply Scheme.basicOpen_of_isUnit
      have h := (two_unit k₀ (gmScheme k₀ ↘ S)).mul (gmCoord_unit k₀)
      rcases deck_cases g with rfl | rfl
      · rw [d₀, map_add, ha, hb, gmDeck_zero, Iso.refl_hom, Scheme.Hom.id_appTop,
          CommRingCat.id_apply, ← two_mul]
        exact h
      · rw [d₁, map_sub, ha, hb, gmDeck_one, gmNeg_coord, sub_neg_eq_add, ← two_mul]
        exact h
    · apply pullback.hom_ext
      · rw [Category.assoc, Category.assoc, sf, Category.comp_id]
      rw [Category.assoc, Category.assoc, sj]
      apply gm_ext k₀
      · rw [Category.assoc, Category.assoc, comp_over, hfj, Category.assoc]
      let i := (W.basicOpen (d g)).ι
      have hz := congrArg (fun z ↦ i.appTop z) hab
      rw [map_mul, map_zero] at hz
      have hu : IsUnit (i.appTop (d g)) := Scheme.isUnit_ι_appTop_basicOpen _ _
      rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, Scheme.Hom.comp_appTop,
        CommRingCat.comp_apply, Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
      rcases deck_cases g with rfl | rfl
      · have hu : IsUnit (i.appTop (a + b)) := hu
        rw [gmDeck_zero, Iso.refl_hom, Scheme.Hom.id_appTop, CommRingCat.id_apply]
        have h := hu.mul_right_eq_zero.mp hz
        rw [map_sub, sub_eq_zero] at h
        exact h
      · have hu : IsUnit (i.appTop (a - b)) := hu
        rw [gmDeck_one, gmNeg_coord, map_neg, map_neg]
        rw [mul_comm] at hz
        have h := hu.mul_right_eq_zero.mp hz
        rw [map_add, add_eq_zero_iff_neg_eq] at h
        exact h
  have := fun g ↦ (key g).1
  have hr (g) : (s g).opensRange = W.basicOpen (d g) :=
    TopologicalSpace.Opens.ext (by rw [Scheme.Hom.coe_opensRange, (key g).2])
  have hc : (⨆ g, (s g).opensRange) = ⊤ := by
    simp_rw [hr]
    have hu : IsUnit ((a + b) + (a - b)) := by
      rw [show (a + b) + (a - b) = 2 * a by ring]
      exact (two_unit k₀ (f ≫ gmScheme k₀ ↘ S)).mul ((gmCoord_unit k₀).map f.appTop.hom)
    apply top_unique
    refine (W.basicOpen_of_isUnit hu).symm.le.trans ?_
    refine (W.basicOpen_add_le _ _).trans (sup_le ?_ ?_)
    · exact le_iSup (fun g ↦ W.basicOpen (d g)) 0
    · exact le_iSup (fun g ↦ W.basicOpen (d g)) 1
  have h := nonempty_isColimit_cofanMk_of s hc (by
    intro g h hne
    simp only [Function.onFun, hr, disjoint_iff, ← Scheme.basicOpen_mul]
    rcases deck_cases g with rfl | rfl <;> rcases deck_cases h with rfl | rfl
    · exact (hne rfl).elim
    · rw [d₀, d₁, hab, Scheme.basicOpen_zero]
    · rw [d₀, d₁, mul_comm, hab, Scheme.basicOpen_zero]
    · exact (hne rfl).elim)
  rw [Cofan.nonempty_isColimit_iff_isIso_sigmaDesc, cofan_mk_inj] at h
  exact h

/-- The same splitting indexed by `ZMod 2`, without a universe lift. -/
theorem isIso_sigmaDesc_gmDeckZMod :
    IsIso (Sigma.desc fun g : ZMod 2 ↦ pullback.lift (f := gmSq k₀) (g := gmSq k₀)
      (𝟙 _) (gmDeckZMod k₀ g).hom (by simp [gmDeckZMod_comp]) :
        ∐ (fun _ : ZMod 2 ↦ gmScheme k₀) ⟶ _) := by
  let s (g : ZMod 2) := pullback.lift (f := gmSq k₀) (g := gmSq k₀) (𝟙 _)
    (gmDeckZMod k₀ g).hom (by simp [gmDeckZMod_comp])
  let F := fun _ : ZMod 2 ↦ gmScheme k₀
  have h : IsIso (Sigma.desc (fun g : Deck.{u} ↦ s g.down) :
      ∐ (F ∘ (Equiv.ulift : Deck.{u} ≃ ZMod 2)) ⟶ _) := isTorsorSplit_gmSq k₀
  change IsIso (Sigma.desc s : ∐ F ⟶ _)
  have he : (Sigma.desc s : ∐ F ⟶ _) =
      (Sigma.reindex (Equiv.ulift : Deck.{u} ≃ ZMod 2) F).inv ≫
        Sigma.desc (fun g : Deck.{u} ↦ s g.down) := by
    refine Sigma.hom_ext _ _ fun g ↦ ?_
    have hι := Sigma.ι_reindex_inv_assoc (Equiv.ulift : Deck.{u} ≃ ZMod 2) F (ULift.up g)
      (Sigma.desc (fun a : Deck.{u} ↦ s a.down))
    exact (Sigma.ι_comp_desc _ _).trans (hι.trans (Sigma.ι_comp_desc _ _)).symm
  rw [he]
  infer_instance

end Torsor

section Points

variable (L : Type u) [Field L] [Algebra k₀ L]

/-- The coordinate identifies field-valued points of the punctured line with units. -/
def gmPointsEquiv : (gmScheme k₀ ↘ S).fieldPoints L ≃ Lˣ := by
  let E := AffineSpace.fieldPointsEquiv k₀ L
  let coePt := (gmOpen k₀).ι.mapFieldPoints (k₀ := k₀) L
  have hu (x : (gmScheme k₀ ↘ S).fieldPoints L) : IsUnit (E (coePt x)) := by
    rw [AffineSpace.fieldPointsEquiv_apply, Scheme.Hom.mapFieldPoints_coe,
      Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
    exact ((gmCoord_unit k₀).map x.val.appTop.hom).map (Scheme.ΓSpecIso (.of L)).hom.hom
  refine Equiv.ofBijective (fun x ↦ (hu x).unit) ⟨?_, ?_⟩
  · intro x y h
    exact Subtype.ext ((cancel_mono (gmOpen k₀).ι).mp
      (congrArg Subtype.val (E.injective (congrArg Units.val h))))
  · intro a
    let x := E.symm a.val
    have hx : IsUnit (x.val.appTop t) := by
      have h : E x = a.val := E.apply_symm_apply _
      rw [AffineSpace.fieldPointsEquiv_apply] at h
      have h' := (h.symm ▸ a.isUnit : IsUnit ((Scheme.ΓSpecIso (.of L)).hom.hom
        (x.val.appTop t))).map (Scheme.ΓSpecIso (.of L)).inv.hom
      simpa using h'
    have hr : Set.range x.val ⊆ Set.range (gmOpen k₀).ι := by
      rw [Scheme.Opens.range_ι]
      rintro _ ⟨z, rfl⟩
      change z ∈ x.val ⁻¹ᵁ (affineLine k₀).basicOpen t
      rw [Scheme.preimage_basicOpen_top, Scheme.basicOpen_of_isUnit _ hx]
      exact trivial
    let y : (gmScheme k₀ ↘ S).fieldPoints L :=
      ⟨IsOpenImmersion.lift _ _ hr, by
        change _ ≫ (gmOpen k₀).ι ≫ affineLine k₀ ↘ S = _
        rw [← Category.assoc, IsOpenImmersion.lift_fac]
        exact x.property⟩
    refine ⟨y, Units.ext ?_⟩
    change E (coePt y) = a.val
    rw [show coePt y = x from Subtype.ext (IsOpenImmersion.lift_fac _ _ hr)]
    exact E.apply_symm_apply _

lemma gmPointsEquiv_val (x : (gmScheme k₀ ↘ S).fieldPoints L) :
    (gmPointsEquiv k₀ L x).val =
      (Scheme.ΓSpecIso (.of L)).hom.hom (x.val.appTop (gmCoord k₀)) := by
  change AffineSpace.fieldPointsEquiv k₀ L ((gmOpen k₀).ι.mapFieldPoints L x) = _
  rw [AffineSpace.fieldPointsEquiv_apply, Scheme.Hom.mapFieldPoints_coe,
    Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
  rfl

lemma gmPointsEquiv_sq (x : (gmScheme k₀ ↘ S).fieldPoints L) :
    gmPointsEquiv k₀ L ((gmSq k₀).mapFieldPoints L x) = (gmPointsEquiv k₀ L x) ^ 2 := by
  apply Units.ext
  rw [Units.val_pow_eq_pow_val, gmPointsEquiv_val, gmPointsEquiv_val,
    Scheme.Hom.mapFieldPoints_coe, Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
    gmSq_coord, map_pow, map_pow]

variable [Finite k₀]

/-- The point with given nonzero coordinate over the extension of degree `n`. -/
def gmPoint (n : ℕ) (x : (FiniteField.galoisExtension k₀ n)ˣ) :
    (gmScheme k₀ ↘ S).fieldPoints (FiniteField.galoisExtension k₀ n) :=
  (gmPointsEquiv k₀ _).symm x

end Points

section Sheaf

variable [Finite k₀] (l : ℕ) [Fact l.Prime]

local notation "π₀" => gmSq k₀
local notation "πg" => Scheme.Hom.geometricFiberMap π₀ (comp_over π₀ S)
local notation "τg" => geometricTorsorAut k₀ (gmDeck k₀)
local notation "hτg" => geometricTorsorAut_comp k₀ π₀ (gmDeck k₀) (gmDeck_comp k₀)

omit [Finite k₀] in
private lemma geometric_add (g h : Deck.{u}) :
    (τg (g + h)).hom = (τg g).hom ≫ (τg h).hom := by
  simp only [Scheme.Hom.geometricFiberMapIso_hom]
  rw [← Scheme.Hom.geometricFiberMap_comp]
  exact Scheme.Hom.geometricFiberMap_congr (gmDeck_add k₀ g h) _ _

private lemma deck_card : Nat.card Deck.{u} = 2 := by
  rw [Nat.card_congr Equiv.ulift, Nat.card_eq_fintype_card, ZMod.card]

private lemma deck_sum {A : Type*} [AddCommMonoid A] [Fintype Deck.{u}] (f : Deck.{u} → A) :
    ∑ g, f g = f 0 + f 1 := by
  have h : (Finset.univ : Finset Deck.{u}) = {0, 1} := by
    ext g
    simp [deck_cases g]
  rw [h, Finset.sum_pair zero_ne_one]

/-- The nontrivial character of the deck group. -/
def signChar : AddChar Deck.{u} (PadicAlgCl l) where
  toFun g := if g = 0 then 1 else -1
  map_zero_eq_one' := by simp
  map_add_eq_mul' g h := by
    rcases deck_cases g with rfl | rfl <;> rcases deck_cases h with rfl | rfl <;>
      simp [deck_add]

@[simp]
lemma signChar_one : signChar.{u} l 1 = -1 := by simp [signChar]

lemma signChar_mul (g : Deck.{u}) : (signChar l * signChar l) g = 1 := by
  rcases deck_cases g with rfl | rfl <;> simp

open ProEtaleWeilSheaf

/-- The action of a deck transformation on the pushforward of the constant sheaf. -/
abbrev deckAction (g : Deck.{u}) :=
  ProEtaleWeilSheaf.torsorTranslation (k₀ := k₀) (l := l) π₀ (gmDeck k₀) (gmDeck_comp k₀) g

lemma deckAction_comp (g h : Deck.{u}) :
    deckAction k₀ l g ≫ deckAction k₀ l h = deckAction k₀ l (g + h) :=
  Endofunctor.IsoAlgebra.hom_ext
    (ProEtale.torsorTranslation_comp πg τg hτg (geometric_add k₀) g h)

@[simp]
lemma deckAction_zero : deckAction k₀ l 0 = 𝟙 _ := by
  apply Endofunctor.IsoAlgebra.hom_ext
  rw [torsorTranslation_hom_f]
  refine Mod.hom_ext _ _ ?_
  ext ⟨V⟩ : 3
  rw [ProEtale.torsorTranslation_hom_app]
  have h : (pullback.map V.hom πg V.hom πg (𝟙 _) (τg 0).hom
      (𝟙 _) (by simp) (by simp) : pullback V.hom πg ⟶ pullback V.hom πg) = 𝟙 _ := by
    apply pullback.hom_ext <;> simp
  rw [h, op_id, CategoryTheory.Functor.map_id]
  rfl

@[simp]
lemma deckAction_sq : deckAction k₀ l 1 ≫ deckAction k₀ l 1 = 𝟙 _ := by
  rw [deckAction_comp, deck_add, deckAction_zero]

local notation "A₀" => ProEtaleWeilSheaf.torsorPushforward k₀ l π₀
local notation "u₀" => ProEtaleWeilSheaf.unitToLowerStar k₀ l π₀
local notation "e₀" => ProEtaleWeilSheaf.torsorIdempotent (k₀ := k₀) (l := l) π₀
  (gmDeck k₀) (gmDeck_comp k₀) 1

private lemma invariant_eq :
    e₀ = smulEnd (2 : PadicAlgCl l)⁻¹ A₀ ≫ (𝟙 _ + deckAction k₀ l 1) := by
  let := Fintype.ofFinite Deck.{u}
  unfold ProEtaleWeilSheaf.torsorIdempotent
  rw [deck_sum, deck_card]
  simp only [Nat.cast_ofNat, one_apply, mul_one, Preadditive.comp_add, Category.comp_id]
  have h := deckAction_zero k₀ l
  unfold deckAction at h
  rw [h, Category.comp_id]

private lemma invariant_add : e₀ + e₀ = 𝟙 _ + deckAction k₀ l 1 := by
  rw [invariant_eq, ← Preadditive.add_comp, ← smulEnd_add,
    show (2 : PadicAlgCl l)⁻¹ + 2⁻¹ = 1 by norm_num, smulEnd_one, Category.id_comp]

variable [Fact (ringChar k₀ ≠ 2)]

local instance etale_geom : Etale πg :=
  Scheme.Hom.geometricFiberMap_of_isStableUnderBaseChange (P := @Etale) π₀ _
    (etale_gmSq k₀)

local instance surj_geom : Surjective πg :=
  Scheme.Hom.geometricFiberMap_of_isStableUnderBaseChange (P := @Surjective) π₀ _
    (surjective_gmSq k₀)

local instance finite_geom : IsFinite πg :=
  Scheme.Hom.geometricFiberMap_of_isStableUnderBaseChange (P := @IsFinite) π₀ _
    (isFinite_gmSq k₀)

omit [Finite k₀] in
private lemma geometric_split : ProEtale.IsTorsorSplit πg τg hτg :=
  (isTorsorSplit_gmSq k₀).of_isPullback (Scheme.Hom.isPullback_geometricFiberMap π₀ _).flip
    _ hτg fun g ↦ Scheme.Hom.geometricFiberMap_comp_geometricFiberProj _
      (comp_over (gmDeck k₀ g).hom _)

private lemma deck_card_ne : (Nat.card Deck.{u} : PadicAlgCl l) ≠ 0 := by
  rw [deck_card]
  norm_num

omit [Fact (ringChar k₀ ≠ 2)] in
private lemma unit_adjoint_iso :
    IsIso ((πg)^*ᵃ[l].map (u₀).hom.f ≫ (ProEtale.adicUpperStarLowerStarAdjunction l πg).counit.app
      (ProEtale.AdicSheaf.unit l _)) := by
  have h : IsIso (((ProEtale.adicUpperStarLowerStarAdjunction l πg).homEquiv
      (ProEtale.AdicSheaf.unit l _) (ProEtale.AdicSheaf.unit l _)).symm
      (ProEtale.adicUnitToLowerStar l πg)) := inferInstance
  rw [Adjunction.homEquiv_counit] at h
  rw [unitToLowerStar_hom_f]
  exact h

set_option maxHeartbeats 1000000 in
-- The comparison unfolds the two forgetful functors on Weil sheaves.
/-- Averaging over the two sheets retracts the inclusion of constant functions. -/
private theorem exists_average :
    ∃ r : A₀ ⟶ ProEtaleWeilSheaf.adicConstant k₀ l (gmScheme k₀),
      u₀ ≫ r = 𝟙 _ ∧ r ≫ u₀ = e₀ := by
  have hφ (g : Deck.{u}) :
      (u₀).hom.f ≫ ProEtale.torsorTranslation l πg τg hτg g =
        ProEtale.AdicSheaf.smul (ULift.up ((1 : AddChar Deck.{u} (PadicAlgCl l)) g)) _ ≫
          (u₀).hom.f := by
    rw [one_apply, show (ULift.up (1 : PadicAlgCl l) : ULift.{u+1} _) = 1 from rfl,
      ProEtale.AdicSheaf.smul_one, Category.id_comp]
    exact congrArg (fun f ↦ f.hom.f)
      (unitToLowerStar_comp_torsorTranslation (k₀ := k₀) (l := l) π₀ (gmDeck k₀)
        (gmDeck_comp k₀) g)
  obtain ⟨r, hr, hr'⟩ := ProEtale.exists_retraction_of_isotypic πg τg hτg
    (geometric_add k₀) (geometric_split k₀) 1 (deck_card_ne l) (u₀).hom.f hφ
    (unit_adjoint_iso k₀ l)
  have he : r ≫ (u₀).hom.f = (e₀).hom.f := hr'.trans (torsorIdempotent_hom_f _ _ _ _).symm
  have : Mono (u₀).hom.f := (IsSplitMono.mk' ⟨r, hr⟩).mono
  refine ⟨ObjectProperty.homMk ⟨r, ?_⟩, Endofunctor.IsoAlgebra.hom_ext hr,
    Endofunctor.IsoAlgebra.hom_ext he⟩
  erw [← cancel_mono (u₀).hom.f, Category.assoc, ← (u₀).hom.h, ← Functor.map_comp_assoc, he,
    (e₀).hom.h, ← he]
  exact (Category.assoc _ _ _).symm

variable [Fact (ringChar k₀ ≠ l)]

/-- The two-dimensional permutation sheaf. -/
abbrev squarePushforward : WeilSheaf k₀ l (gmScheme k₀) :=
  (WeilSheaf.lowerStar π₀).obj (WeilSheaf.adicConstant k₀ l _)

local notation "P₀" => squarePushforward k₀ l
local notation "C₀" => WeilSheaf.adicConstant k₀ l (gmScheme k₀)

/-- The projection onto the complement of the invariant functions. -/
def quadraticIdempotent : P₀ ⟶ P₀ :=
  ObjectProperty.homMk (𝟙 A₀ - e₀)

omit [Fact (ringChar k₀ ≠ 2)] in
lemma quadraticIdempotent_formula :
    (quadraticIdempotent k₀ l).hom =
      smulEnd (2 : PadicAlgCl l)⁻¹ A₀ ≫ (𝟙 _ - deckAction k₀ l 1) := by
  change 𝟙 A₀ - e₀ = _
  erw [invariant_eq, Preadditive.comp_add, Preadditive.comp_sub, Category.comp_id]
  have h : smulEnd (2 : PadicAlgCl l)⁻¹ A₀ + smulEnd (2 : PadicAlgCl l)⁻¹ A₀ = 𝟙 _ := by
    rw [← smulEnd_add, show (2 : PadicAlgCl l)⁻¹ + 2⁻¹ = 1 by norm_num, smulEnd_one]
  erw [sub_add_eq_sub_sub, sub_eq_iff_eq_add.mpr h.symm]
  rfl

private lemma splitting :
    ∃ (i : C₀ ⟶ P₀) (r : P₀ ⟶ C₀), i ≫ r = 𝟙 _ ∧
      quadraticIdempotent k₀ l = 𝟙 _ - r ≫ i := by
  obtain ⟨r, h, h'⟩ := exists_average k₀ l
  refine ⟨ObjectProperty.homMk u₀, ObjectProperty.homMk r,
    ObjectProperty.hom_ext _ h, ObjectProperty.hom_ext _ ?_⟩
  change 𝟙 A₀ - e₀ = 𝟙 A₀ - r ≫ u₀
  rw [h']

@[reassoc]
lemma quadraticIdempotent_comp :
    quadraticIdempotent k₀ l ≫ quadraticIdempotent k₀ l = quadraticIdempotent k₀ l := by
  obtain ⟨i, r, hi, he⟩ := splitting k₀ l
  rw [he, Preadditive.sub_comp, Category.id_comp, Category.assoc, Preadditive.comp_sub,
    Category.comp_id, ← Category.assoc i, hi, Category.id_comp, sub_self,
    Limits.comp_zero, sub_zero]

/-- The quadratic Kummer Weil sheaf, the image of the sign projector. -/
def quadraticKummerSheaf : WeilSheaf k₀ l (gmScheme k₀) :=
  image (quadraticIdempotent k₀ l)

local notation "K₀" => quadraticKummerSheaf k₀ l

/-- The inclusion of the sign summand. -/
def signInclusion : K₀ ⟶ P₀ := image.ι (quadraticIdempotent k₀ l)

/-- The projection onto the sign summand. -/
def signProjection : P₀ ⟶ K₀ := factorThruImage (quadraticIdempotent k₀ l)

omit [Fact (ringChar k₀ ≠ 2)] in
@[reassoc]
lemma projection_inclusion :
    signProjection k₀ l ≫ signInclusion k₀ l = quadraticIdempotent k₀ l :=
  image.fac _

@[reassoc]
lemma inclusion_projection :
    signInclusion k₀ l ≫ signProjection k₀ l = 𝟙 _ := by
  have : Mono (signInclusion k₀ l) :=
    inferInstanceAs (Mono (image.ι (quadraticIdempotent k₀ l)))
  have : Epi (signProjection k₀ l) :=
    inferInstanceAs (Epi (factorThruImage (quadraticIdempotent k₀ l)))
  rw [← cancel_epi (signProjection k₀ l), ← cancel_mono (signInclusion k₀ l),
    Category.comp_id, ← Category.assoc, projection_inclusion, Category.assoc,
    projection_inclusion, quadraticIdempotent_comp]

theorem isLisse_quadraticKummerSheaf : (K₀).IsLisse := by
  have h : (P₀).IsLisse := WeilSheaf.IsLisse.lowerStar_of_finite_etale π₀
    (WeilSheaf.isLisse_adicConstant k₀ l _)
  exact ProEtale.IsAdicLisseSheaf.of_retract
    ⟨(signInclusion k₀ l).hom.hom.f, (signProjection k₀ l).hom.hom.f,
      congrArg (fun f ↦ f.hom.hom.f) (inclusion_projection k₀ l)⟩ h

/-- The constant line and the sign line exhaust the pushforward. -/
theorem nonempty_iso_squarePushforward :
    Nonempty (P₀ ≅ C₀ ⊞ K₀) := by
  obtain ⟨i, r, hi, he⟩ := splitting k₀ l
  have hf := (projection_inclusion k₀ l).trans he
  have h₁ : i ≫ signProjection k₀ l = 0 := by
    rw [← Category.comp_id (i ≫ _), ← inclusion_projection k₀ l, ← Category.assoc,
      Category.assoc i, hf, Preadditive.comp_sub, Category.comp_id,
      ← Category.assoc, hi, Category.id_comp, sub_self, Limits.zero_comp]
  have h₂ : signInclusion k₀ l ≫ r = 0 := by
    rw [← Category.id_comp (signInclusion _ _ ≫ r), ← inclusion_projection k₀ l,
      Category.assoc, ← Category.assoc (signProjection _ _), hf, Preadditive.sub_comp,
      Category.id_comp, Category.assoc r, hi, Category.comp_id, sub_self, Limits.comp_zero]
  refine ⟨⟨biprod.lift r (signProjection k₀ l), biprod.desc i (signInclusion k₀ l), ?_, ?_⟩⟩
  · rw [biprod.lift_desc, hf, add_sub_cancel]
  · apply biprod.hom_ext <;> apply biprod.hom_ext'
    all_goals simp [hi, h₁, h₂, inclusion_projection]

/-- Finite pushforward is exact, so its derived functor on this sheaf is in degree zero. -/
private def derivedSquareIso :
    (WeilComplex.derivedLowerShriek k₀ l π₀).obj (WeilSheaf.toComplex.obj C₀) ≅
      WeilSheaf.toComplex.obj P₀ := by
  let F := ProEtaleWeilSheaf.lowerStar k₀ l π₀
  have : PreservesFiniteColimits F :=
    ProEtaleWeilSheaf.preservesFiniteColimits_lowerStar_of_isFinite k₀ l π₀
  refine WeilComplex.derivedLowerShriekObjIsoDerivedLowerStar _ _ ≪≫ ObjectProperty.isoMk _ ?_
  exact F.rightDerivedFunctorIsoMapDerivedCategory.app _ ≪≫
    (F.mapDerivedCategorySingleFunctor 0).app (C₀).obj

section Trace

private def rootsEquiv {L : Type u} [Field L] (x : Lˣ) :
    {z : Lˣ // z ^ 2 = x} ≃ {z : L // z ^ 2 = x.val} where
  toFun z := ⟨z.val.val, by rw [← Units.val_pow_eq_pow_val, z.property]⟩
  invFun z := ⟨Units.mk0 z.val (by
    intro h
    have e := z.property
    rw [h, zero_pow (by decide)] at e
    exact x.ne_zero e.symm), Units.ext (by rw [Units.val_pow_eq_pow_val]; exact z.property)⟩
  left_inv _ := Subtype.ext (Units.ext rfl)
  right_inv _ := Subtype.ext rfl

local notation "Lₙ" n => FiniteField.galoisExtension k₀ n

/-- The trace of the permutation sheaf counts the rational square roots. -/
theorem traceFunction_squarePushforward {n : ℕ} (hn : n ≠ 0)
    [Fintype (Lₙ n)] [DecidableEq (Lₙ n)] (x : (Lₙ n)ˣ) :
    (squarePushforward k₀ l).traceFunction n (gmPoint k₀ n x) =
      1 + (quadraticChar (Lₙ n) (x : Lₙ n) : PadicAlgCl l) := by
  classical
  have hL : ringChar (Lₙ n) ≠ 2 := by
    rw [← Algebra.ringChar_eq k₀ (Lₙ n)]
    exact Fact.out
  rw [← WeilComplex.traceFunction_toComplex,
    ← WeilComplex.traceFunction_congr (derivedSquareIso k₀ l),
    WeilComplex.traceFunction_derivedLowerShriek _ _ hn]
  simp_rw [WeilComplex.traceFunction_toComplex, WeilSheaf.traceFunction_adicConstant]
  let E := gmPointsEquiv k₀ (Lₙ n)
  let e : {z // (gmSq k₀).mapFieldPoints _ z = gmPoint k₀ n x} ≃
      {a : (Lₙ n)ˣ // a ^ 2 = x} :=
    E.subtypeEquiv fun z ↦ by
      change _ ↔ (gmPointsEquiv k₀ (Lₙ n) z) ^ 2 = x
      rw [← gmPointsEquiv_sq, gmPoint, Equiv.eq_symm_apply]
  let e' := e.trans (rootsEquiv x)
  have : Finite {z // (gmSq k₀).mapFieldPoints _ z = gmPoint k₀ n x} := .of_equiv _ e'.symm
  let := Fintype.ofFinite {z // (gmSq k₀).mapFieldPoints _ z = gmPoint k₀ n x}
  rw [finsum_eq_sum_of_fintype, Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card,
    Nat.card_congr e', nsmul_one]
  exact_mod_cast quadraticChar_natCard_sq_eq hL x.val

/-- At all extension points the trace of the sign summand is the quadratic character. -/
theorem traceFunction_quadraticKummerSheaf {n : ℕ} (hn : n ≠ 0)
    [Fintype (Lₙ n)] [DecidableEq (Lₙ n)] (x : (Lₙ n)ˣ) :
    (quadraticKummerSheaf k₀ l).traceFunction n (gmPoint k₀ n x) =
      (quadraticChar (Lₙ n) (x : Lₙ n) : PadicAlgCl l) := by
  obtain ⟨e⟩ := nonempty_iso_squarePushforward k₀ l
  have h := traceFunction_squarePushforward k₀ l hn x
  rw [WeilSheaf.traceFunction_eq_of_iso e, WeilSheaf.traceFunction_biprod,
    WeilSheaf.traceFunction_adicConstant] at h
  exact add_left_cancel h

/-- The degree-one point of the extension used by `traceFunction`. -/
def gmBasePoint (x : k₀ˣ) : (gmScheme k₀ ↘ S).fieldPoints (Lₙ 1) :=
  gmPoint k₀ 1 (Units.map (algebraMap k₀ (Lₙ 1) : k₀ →* Lₙ 1) x)

/-- Over the ground field, Frobenius has trace `1` on squares and `-1` on nonsquares. -/
theorem traceFunction_quadraticKummerSheaf_one [Fintype k₀] [DecidableEq k₀] (x : k₀ˣ) :
    (quadraticKummerSheaf k₀ l).traceFunction 1 (gmBasePoint k₀ x) =
      (quadraticChar k₀ (x : k₀) : PadicAlgCl l) := by
  classical
  have : Finite (Lₙ 1) := Module.finite_of_finite k₀
  let := Fintype.ofFinite (Lₙ 1)
  let e := RingEquiv.ofBijective (algebraMap k₀ (Lₙ 1))
    ((Nat.bijective_iff_injective_and_card _).mpr ⟨(algebraMap k₀ (Lₙ 1)).injective,
      by rw [FiniteField.nat_card_galoisExtension k₀ 1 one_ne_zero, pow_one]⟩)
  rw [gmBasePoint, traceFunction_quadraticKummerSheaf _ _ one_ne_zero]
  change (quadraticChar (Lₙ 1) (e x.val) : PadicAlgCl l) = _
  by_cases h : IsSquare (x : k₀)
  · rw [(quadraticChar_one_iff_isSquare ((_root_.map_ne_zero e).mpr x.ne_zero)).mpr
      ((IsSquare.map_iff e).mpr h), (quadraticChar_one_iff_isSquare x.ne_zero).mpr h]
  · rw [quadraticChar_neg_one_iff_not_isSquare.mpr (mt (IsSquare.map_iff e).mp h),
      quadraticChar_neg_one_iff_not_isSquare.mpr h]

theorem quadraticKummerSheaf_ne_zero : ¬ IsZero (quadraticKummerSheaf k₀ l) := by
  classical
  let := Fintype.ofFinite k₀
  intro hz
  have h := WeilSheaf.traceFunction_eq_zero_of_isZero _ hz 1 (gmBasePoint k₀ 1)
  rw [traceFunction_quadraticKummerSheaf_one, Units.val_one, map_one, Int.cast_one] at h
  exact one_ne_zero h

end Trace

/-- The inclusion into the permutation sheaf transforms by the sign character. -/
theorem signInclusion_deckAction (g : Deck.{u}) :
    (signInclusion k₀ l).hom ≫ deckAction k₀ l g =
      smulEnd (signChar l g) (K₀).obj ≫ (signInclusion k₀ l).hom := by
  let i : (K₀).obj ⟶ A₀ := (signInclusion k₀ l).hom
  change i ≫ _ = _ ≫ i
  rcases deck_cases g with rfl | rfl
  · rw [deckAction_zero, AddChar.map_zero_eq_one, smulEnd_one, Category.id_comp,
      Category.comp_id]
  have hfix : signInclusion k₀ l ≫ quadraticIdempotent k₀ l = signInclusion k₀ l := by
    rw [← projection_inclusion, ← Category.assoc, inclusion_projection, Category.id_comp]
  have h : i ≫ (𝟙 A₀ - e₀) = i := congrArg (fun f ↦ f.hom) hfix
  rw [Preadditive.comp_sub, Category.comp_id, sub_eq_self] at h
  have hz : smulEnd 0 (K₀).obj = 0 := by
    have h' := smulEnd_add 0 0 (K₀).obj
    rw [zero_add] at h'
    exact (add_left_cancel (h'.symm.trans (add_zero _).symm))
  rw [signChar_one, ← add_left_cancel_iff (a := i)]
  calc
    _ = i ≫ (𝟙 _ + deckAction k₀ l 1) := by rw [Preadditive.comp_add, Category.comp_id]
    _ = 0 := by rw [← invariant_add, Preadditive.comp_add, h, zero_add]
    _ = _ := by
      have h' := smulEnd_add 1 (-1) (K₀).obj
      rw [add_neg_cancel, hz, smulEnd_one] at h'
      exact (show i + _ = 0 by
        simpa only [Preadditive.add_comp, Category.id_comp, Limits.zero_comp] using
          congrArg (fun f ↦ f ≫ i) h'.symm).symm

open ProEtale

local notation "U₀" => AdicSheaf.unit l (Scheme.Hom.geometricFiber (gmScheme k₀ ↘ S))
local notation "ε₀" =>
  NatTrans.app (Adjunction.counit (adicUpperStarLowerStarAdjunction l πg)) U₀

omit [Fact (ringChar k₀ ≠ l)] [Finite k₀] in
/-- On an eigensheaf, evaluation on one sheet determines all evaluations. -/
private lemma mono_eval {M : AdicSheaf l (gmScheme k₀ ↘ S).geometricFiber}
    (i : M ⟶ (πg)_*ᵃ[l].obj U₀) [Mono i]
    (he : ∀ g, i ≫ ProEtale.torsorTranslation l πg τg hτg g =
      AdicSheaf.smul (ULift.up (signChar l g)) _ ≫ i) :
    Mono ((πg)^*ᵃ[l].map i ≫ ε₀) := by
  have hev (g : Deck.{u}) : (πg)^*ᵃ[l].map i ≫ torsorEval l πg τg hτg g =
      ((πg)^*ᵃ[l].map i ≫ ε₀) ≫ AdicSheaf.smul (ULift.up (signChar l g)) U₀ := by
    rw [torsorEval, ← Functor.map_comp_assoc, he, Functor.map_comp,
      AdicSheaf.adicUpperStar_map_smul, Category.assoc, AdicSheaf.smul_comp]
  constructor
  intro T f g h
  apply (cancel_mono ((πg)^*ᵃ[l].map i)).mp
  refine Mod.hom_ext _ _ (torsorEval_hom_ext πg τg hτg (geometric_split k₀) fun c ↦ ?_)
  rw [← Mod.comp_hom', ← Mod.comp_hom', Category.assoc, Category.assoc g, hev,
    ← Category.assoc, ← Category.assoc g, h]

private lemma mono_signAdjoint :
    Mono ((πg)^*ᵃ[l].map (signInclusion k₀ l).hom.hom.f ≫ ε₀) := by
  let i : (K₀).obj.carrier ⟶ (πg)_*ᵃ[l].obj U₀ := (signInclusion k₀ l).hom.hom.f
  have hi : Mono i :=
    (IsSplitMono.mk' ⟨(signProjection k₀ l).hom.hom.f,
      congrArg (fun f ↦ f.hom.hom.f) (inclusion_projection k₀ l)⟩).mono
  exact mono_eval k₀ l i fun g ↦
    congrArg (fun f ↦ f.hom.f) (signInclusion_deckAction k₀ l g)

theorem isIso_signAdjoint :
    IsIso ((πg)^*ᵃ[l].map (signInclusion k₀ l).hom.hom.f ≫ ε₀) := by
  have := mono_signAdjoint k₀ l
  refine isIrreducibleAdicLocalSystem_unit.isIso_of_mono
    (IsAdicLisseSheaf.upperStar πg (isLisse_quadraticKummerSheaf k₀ l)) ?_ _
  intro h
  apply quadraticKummerSheaf_ne_zero k₀ l
  apply WeilSheaf.isZero_iff_isZero_carrier.mpr
  rw [IsZero.iff_id_eq_zero]
  exact AdicSheaf.eq_zero_of_upperStar_map_eq_zero πg _ (h.eq_of_src _ _)

/-- The covering trivializes the sheaf, including its Weil structure. -/
theorem nonempty_iso_upperStar_gmSq :
    Nonempty ((WeilSheaf.upperStar π₀).obj K₀ ≅ C₀) := by
  let θ := ((ProEtaleWeilSheaf.upperStarLowerStarAdjunction k₀ l π₀).homEquiv
    (K₀).obj (C₀).obj).symm (signInclusion k₀ l).hom
  have : IsIso θ.hom.f := by
    unfold θ
    erw [ProEtaleWeilSheaf.homEquiv_symm_hom_f]
    exact isIso_signAdjoint k₀ l
  have : IsIso θ := Endofunctor.IsoAlgebra.isIso_of_isIso_hom_f' θ
  let e := asIso θ
  exact ⟨ObjectProperty.isoMk _ e⟩

theorem finrank_stalkObj_quadraticKummerSheaf (s : Spec (.of (AlgebraicClosure k₀)) ⟶
    (gmScheme k₀ ↘ S).geometricFiber) :
    Module.finrank (PadicAlgCl l) ((WeilCoefficients.toModuleCat l).obj
      ((K₀).stalkObj s)) = 1 := by
  obtain ⟨z, rfl⟩ := exists_comp_eq_of_weaklyEtale πg s ((πg).surjective _)
  have := isIso_signAdjoint k₀ l
  let e : (πg)^*ᵃ[l].obj (K₀).obj.carrier ≅ U₀ :=
    asIso ((πg)^*ᵃ[l].map (signInclusion k₀ l).hom.hom.f ≫ ε₀)
  refine (WeilCoefficients.linearEquivOfIso ((Sheaf.Γ _ _).mapIso
    ((ProEtale.upperStarComp _ z πg).app (K₀).obj.carrier.X ≪≫
      (z)^*[_].mapIso ((AdicSheaf.forget _).mapIso e)))).finrank_eq.trans ?_
  exact finrank_globalSections_upperStar_adicConstantSheaf (l := l) z

theorem finrank_stalk_quadraticKummerSheaf (x : (gmScheme k₀).finitePoints) :
    Module.finrank (PadicAlgCl l) ((K₀).stalk x).carrier = 1 :=
  finrank_stalkObj_quadraticKummerSheaf k₀ l _

/-- Multiplication pairs the sign summand perfectly with itself. -/
theorem nonempty_iso_dual_quadraticKummerSheaf :
    Nonempty ((K₀).dual (isLisse_quadraticKummerSheaf k₀ l) ≅ K₀) := by
  obtain ⟨e⟩ := ProEtaleWeilSheaf.nonempty_iso_ihom_of_isotypic π₀ (gmDeck k₀)
    (gmDeck_comp k₀) (gmDeck_add k₀) (isTorsorSplit_gmSq k₀) (signChar l) (signChar l)
    (deck_card_ne l) (signInclusion k₀ l).hom (signInclusion k₀ l).hom u₀
    (signInclusion_deckAction k₀ l) (signInclusion_deckAction k₀ l)
    (fun g ↦ by
      rw [signChar_mul, smulEnd_one, Category.id_comp]
      exact unitToLowerStar_comp_torsorTranslation _ _ _ _)
    (isIso_signAdjoint k₀ l) (isIso_signAdjoint k₀ l) (unit_adjoint_iso k₀ l)
  exact ⟨ObjectProperty.isoMk _ e.symm⟩

/-- Closed-point Frobenius on the line has eigenvalue `1` or `-1`. -/
theorem frobeniusEnd_stalk_quadraticKummerSheaf (x : (gmScheme k₀).finitePoints) :
    ((K₀).stalk x).frobeniusEnd = LinearMap.id ∨
    ((K₀).stalk x).frobeniusEnd = -LinearMap.id := by
  classical
  let p := gmScheme k₀ ↘ S
  let d := p.degreeOver x.val
  have hd : d ≠ 0 := p.degreeOver_ne_zero x.property
  have : Finite (FiniteField.galoisExtension k₀ d) := Module.finite_of_finite k₀
  let := Fintype.ofFinite (FiniteField.galoisExtension k₀ d)
  obtain ⟨y, hy⟩ := p.exists_fieldPoints_base_eq_of_degreeOver_dvd hd x.property dvd_rfl
  obtain ⟨z, rfl⟩ := (gmPointsEquiv k₀ (FiniteField.galoisExtension k₀ d)).symm.surjective y
  have h := WeilSheaf.traceFunction_eq_trace_frobeniusEnd_stalk_pow (K₀) d
    (gmPoint k₀ d z) x hy
  rw [Nat.div_self (Nat.pos_of_ne_zero hd), pow_one,
    traceFunction_quadraticKummerSheaf k₀ l hd] at h
  rw [LinearMap.eq_trace_smul_id_of_finrank_eq_one
    (finrank_stalk_quadraticKummerSheaf k₀ l x) ((K₀).stalk x).frobeniusEnd, ← h]
  rcases quadraticChar_dichotomy z.ne_zero with hz | hz <;> simp [hz]

theorem isPunctuallyPureOfWeight_quadraticKummerSheaf (ι : PadicAlgCl l →+* ℂ) :
    (K₀).IsPunctuallyPureOfWeight ι 0 := by
  intro x α hα
  obtain ⟨v, hv⟩ := hα.exists_hasEigenvector
  rw [Module.End.hasEigenvector_iff, Module.End.mem_eigenspace_iff] at hv
  have h : α = 1 ∨ α = -1 := by
    rcases frobeniusEnd_stalk_quadraticKummerSheaf k₀ l x with he | he
    · left
      exact smul_left_injective _ hv.2 (by simpa [he] using hv.1.symm)
    · right
      exact smul_left_injective _ hv.2 (by simpa [he] using hv.1.symm)
  rcases h with rfl | rfl <;> simp

omit [Fact (ringChar k₀ ≠ 2)] in
/-- Global sections commute with this direct sum. -/
private lemma finrank_sections_biprod (F G : WeilSheaf k₀ l (gmScheme k₀)) :
    Module.finrank (PadicAlgCl l) (F ⊞ G).globalSections.carrier =
      Module.finrank (PadicAlgCl l) F.globalSections.carrier +
      Module.finrank (PadicAlgCl l) G.globalSections.carrier := by
  let Y := (gmScheme k₀ ↘ S).geometricFiber
  have : (Sheaf.Γ (Scheme.ProEt.topology Y) (WeilCoefficients.{u} l)).Additive :=
    Functor.additive_of_preserves_binary_products _
  let T := WeilSheaf.carrierFunctor k₀ l (gmScheme k₀) ⋙ AdicSheaf.forget Y ⋙
    Sheaf.Γ _ (WeilCoefficients.{u} l)
  have := preservesBinaryBiproducts_of_preservesBinaryProducts T
  let e : (F ⊞ G).globalSections.carrier ≃ₗ[PadicAlgCl l]
      F.globalSections.carrier × G.globalSections.carrier :=
    WeilCoefficients.linearEquivOfIso (T.mapBiprod F G ≪≫ ModuleCat.biprodIsoProd _ _)
  exact e.finrank_eq.trans Module.finrank_prod

/-- All global sections of the pushforward already come from the constant line. -/
theorem subsingleton_globalSections_quadraticKummerSheaf :
    Subsingleton (K₀).globalSections.carrier := by
  obtain ⟨e⟩ := nonempty_iso_squarePushforward k₀ l
  have h := ((WeilSheaf.globalSectionsEquivOfIso e).symm.trans
    (WeilSheaf.globalSectionsLowerStarEquiv π₀ C₀)).toLinearEquiv.finrank_eq
  rw [finrank_sections_biprod] at h
  exact (Module.finrank_zero_iff (R := PadicAlgCl l)).mp (Nat.add_left_cancel
    (h.trans (Nat.add_zero _).symm))

theorem subsingleton_geometricCoinvariants_quadraticKummerSheaf :
    Subsingleton ((K₀).geometricCoinvariants (isLisse_quadraticKummerSheaf k₀ l)).carrier := by
  obtain ⟨e⟩ := nonempty_iso_dual_quadraticKummerSheaf k₀ l
  have := subsingleton_globalSections_quadraticKummerSheaf k₀ l
  have : Subsingleton ((K₀).dual (isLisse_quadraticKummerSheaf k₀ l)).globalSections.carrier :=
    (WeilSheaf.globalSectionsEquivOfIso e).toLinearEquiv.injective.subsingleton
  change Subsingleton (Module.Dual (PadicAlgCl l)
    ((K₀).dual (isLisse_quadraticKummerSheaf k₀ l)).globalSections.carrier)
  infer_instance

/-- A nonzero geometrically constant sheaf on this connected scheme has a nonzero
global section. The sign line therefore cannot be geometrically constant. -/
theorem not_isGeometricallyConstant_quadraticKummerSheaf :
    ¬ (K₀).IsGeometricallyConstant := by
  intro hc
  have := subsingleton_globalSections_quadraticKummerSheaf k₀ l
  obtain ⟨n, ⟨e⟩⟩ := hc.exists_iso_biproduct_unit
  have hn : 0 < n := by
    refine Nat.pos_of_ne_zero fun hn ↦ quadraticKummerSheaf_ne_zero k₀ l
      (WeilSheaf.isZero_iff_isZero_carrier.mpr ?_)
    subst n
    exact ((IsZero.iff_id_eq_zero _).mpr (biproduct.hom_ext _ _ fun j ↦ j.elim0)).of_iso e
  let v : U₀ ⟶ (K₀).obj.carrier :=
    biproduct.ι (fun _ : Fin n ↦ U₀) ⟨0, hn⟩ ≫ e.inv
  have hv : v = 0 := (bijective_globalSectionOfModHom (K₀).obj.carrier).1
    (Subsingleton.elim (α := (K₀).globalSections.carrier) _ _)
  have h : v ≫ e.hom ≫ biproduct.π _ ⟨0, hn⟩ = 𝟙 U₀ := by
    unfold v
    rw [Category.assoc, Iso.inv_hom_id_assoc]
    exact biproduct.ι_π_self _ _
  rw [hv, Limits.zero_comp] at h
  exact (isIrreducibleAdicLocalSystem_unit (Y := (gmScheme k₀ ↘ S).geometricFiber)
    (l := l)).2.1 ((IsZero.iff_id_eq_zero _).mpr h.symm)

/-- The compactly supported top cohomology of the Kummer line vanishes. -/
theorem subsingleton_compactlySupportedCohomology_two_quadraticKummerSheaf :
    Subsingleton ((K₀).compactlySupportedCohomology 2).carrier := by
  have : SmoothOfRelativeDimension 1 (gmScheme k₀ ↘ S) :=
    AffineSpace.smoothOfRelativeDimension_one_of_isOpenImmersion (gmOpen k₀).ι
  obtain ⟨e⟩ := WeilSheaf.nonempty_equiv_compactlySupportedCohomology_two K₀
    (isLisse_quadraticKummerSheaf k₀ l)
  exact @Function.Injective.subsingleton _ _ _ e.toLinearEquiv.injective
    (subsingleton_geometricCoinvariants_quadraticKummerSheaf k₀ l)

end Sheaf

section Pullback

variable {k₀} [Finite k₀] (l : ℕ) [Fact l.Prime] [Fact (ringChar k₀ ≠ l)]
  {U : Scheme.{u}} [U.Over (Spec (CommRingCat.of k₀))]
  (f : U ⟶ gmScheme k₀) [f.IsOver (Spec (CommRingCat.of k₀))]

/-- The quadratic character sheaf of an invertible function. -/
def quadraticKummerPullback : WeilSheaf k₀ l U :=
  (WeilSheaf.upperStar f).obj (quadraticKummerSheaf k₀ l)

variable [Fact (ringChar k₀ ≠ 2)]

theorem isLisse_quadraticKummerPullback : (quadraticKummerPullback l f).IsLisse :=
  (isLisse_quadraticKummerSheaf k₀ l).upperStar f

theorem finrank_stalk_quadraticKummerPullback (x : U.finitePoints) :
    Module.finrank (PadicAlgCl l) ((quadraticKummerPullback l f).stalk x).carrier = 1 :=
  (WeilSheaf.finrank_stalk_upperStar f _ x).trans (finrank_stalk_quadraticKummerSheaf k₀ l _)

theorem isPunctuallyPureOfWeight_quadraticKummerPullback (ι : PadicAlgCl l →+* ℂ) :
    (quadraticKummerPullback l f).IsPunctuallyPureOfWeight ι 0 :=
  (isPunctuallyPureOfWeight_quadraticKummerSheaf k₀ l ι).upperStar f

local notation "Lₙ" n => FiniteField.galoisExtension k₀ n

/-- Evaluate the function in the field of the point, then take its quadratic character. -/
theorem traceFunction_quadraticKummerPullback {n : ℕ} (hn : n ≠ 0)
    [Fintype (Lₙ n)] [DecidableEq (Lₙ n)] (x : (U ↘ S).fieldPoints (Lₙ n)) :
    (quadraticKummerPullback l f).traceFunction n x =
      (quadraticChar (Lₙ n) (gmPointsEquiv k₀ _ (f.mapFieldPoints _ x)).val : PadicAlgCl l) := by
  rw [quadraticKummerPullback, WeilSheaf.traceFunction_upperStar]
  exact (congrArg ((quadraticKummerSheaf k₀ l).traceFunction n)
    ((gmPointsEquiv k₀ _).symm_apply_apply (f.mapFieldPoints _ x)).symm).trans
      (traceFunction_quadraticKummerSheaf k₀ l hn _)

end Pullback

section Polynomials

variable {k₀}

/-- The regular function `P(t)` on the affine line. -/
def polySection (P : k₀[X]) : Γ(affineLine k₀, ⊤) :=
  P.eval₂ ((affineLine k₀ ↘ S).appTop.hom.comp (Scheme.ΓSpecIso (.of k₀)).inv.hom) t

/-- The principal open `D(P)`. -/
def polyOpen (P : k₀[X]) : (affineLine k₀).Opens := (affineLine k₀).basicOpen (polySection P)

variable (U : (affineLine k₀).Opens) (P : k₀[X])

lemma isUnit_polySection (h : U ≤ polyOpen P) : IsUnit (U.ι.appTop (polySection P)) := by
  rw [← (affineLine k₀).homOfLE_ι h, Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
  exact ((affineLine k₀).isUnit_ι_appTop_basicOpen _).map
    ((affineLine k₀).homOfLE h).appTop.hom

/-- A polynomial invertible on `U` defines a morphism from `U` to the punctured line. -/
def gmOfUnitPoly (h : IsUnit (U.ι.appTop (polySection P))) : U.toScheme ⟶ gmScheme k₀ :=
  gmOfUnit k₀ _ h

instance (h : IsUnit (U.ι.appTop (polySection P))) : (gmOfUnitPoly U P h).IsOver S := by
  unfold gmOfUnitPoly
  infer_instance

/-- The coordinate of a field-valued point of an open in the line. -/
def lineValue {L : Type u} [Field L] [Algebra k₀ L] (x : (U.toScheme ↘ S).fieldPoints L) : L :=
  AffineSpace.fieldPointsEquiv k₀ L (U.ι.mapFieldPoints L x)

lemma gmOfUnitPoly_value (h : IsUnit (U.ι.appTop (polySection P)))
    {L : Type u} [Field L] [Algebra k₀ L] (x : (U.toScheme ↘ S).fieldPoints L) :
    (gmPointsEquiv k₀ _ ((gmOfUnitPoly U P h).mapFieldPoints L x)).val =
      aeval (lineValue U x) P := by
  rw [gmPointsEquiv_val, Scheme.Hom.mapFieldPoints_coe, Scheme.Hom.comp_appTop,
    CommRingCat.comp_apply, gmOfUnitPoly, gmOfUnit_coord]
  let y := U.ι.mapFieldPoints (k₀ := k₀) L x
  let f := (Scheme.ΓSpecIso (.of L)).hom.hom.comp y.val.appTop.hom
  change f (polySection P) = aeval (lineValue U x) P
  rw [polySection, Polynomial.hom_eval₂, aeval_def]
  have he : f.comp ((affineLine k₀ ↘ S).appTop.hom.comp (Scheme.ΓSpecIso (.of k₀)).inv.hom) =
      algebraMap k₀ L := RingHom.ext (affineLine.appTop_structure_apply y.val y.property)
  rw [he]
  rfl

variable [Finite k₀] (l : ℕ) [Fact l.Prime] [Fact (ringChar k₀ ≠ l)]

/-- The Kummer sheaf of `P` on any open contained in `D(P)`. -/
def quadraticKummerPoly (h : U ≤ polyOpen P) : WeilSheaf k₀ l U.toScheme :=
  quadraticKummerPullback l (gmOfUnitPoly U P (isUnit_polySection U P h))

/-- The single-shift sheaf on the complement of `y`. -/
abbrev quadraticKummerShift (y : k₀) :=
  quadraticKummerPoly (polyOpen (X - C y)) (X - C y) l le_rfl

/-- The product of the linear factors indexed by a mask. -/
def maskPoly (Z : Finset k₀) : k₀[X] := ∏ z ∈ Z, (X - C z)

/-- The mask sheaf on the complement of the zeros of its linear factors. -/
abbrev quadraticKummerMask (Z : Finset k₀) :=
  quadraticKummerPoly (polyOpen (maskPoly Z)) (maskPoly Z) l le_rfl

local notation "Lₙ" n => FiniteField.galoisExtension k₀ n

variable [Fact (ringChar k₀ ≠ 2)] {n : ℕ} (hn : n ≠ 0)
  [Fintype (FiniteField.galoisExtension k₀ n)] [DecidableEq (FiniteField.galoisExtension k₀ n)]

include hn in
theorem traceFunction_quadraticKummerPoly (h : U ≤ polyOpen P)
    (x : (U.toScheme ↘ S).fieldPoints (Lₙ n)) :
    (quadraticKummerPoly U P l h).traceFunction n x =
      (quadraticChar (Lₙ n) (aeval (lineValue U x) P) : PadicAlgCl l) := by
  rw [quadraticKummerPoly, traceFunction_quadraticKummerPullback l _ hn, gmOfUnitPoly_value]

include hn in
theorem traceFunction_quadraticKummerShift (y : k₀)
    (x : ((polyOpen (X - C y)).toScheme ↘ S).fieldPoints (Lₙ n)) :
    (quadraticKummerShift l y).traceFunction n x =
      (quadraticChar (Lₙ n) (lineValue _ x - algebraMap k₀ _ y) : PadicAlgCl l) := by
  rw [quadraticKummerShift, traceFunction_quadraticKummerPoly _ _ l hn, map_sub, aeval_X,
    aeval_C]

include hn in
theorem traceFunction_quadraticKummerMask (Z : Finset k₀)
    (x : ((polyOpen (maskPoly Z)).toScheme ↘ S).fieldPoints (Lₙ n)) :
    (quadraticKummerMask l Z).traceFunction n x =
      (quadraticChar (Lₙ n) (∏ z ∈ Z, (lineValue _ x - algebraMap k₀ _ z)) : PadicAlgCl l) := by
  rw [quadraticKummerMask, traceFunction_quadraticKummerPoly _ _ l hn]
  simp only [maskPoly, map_prod, map_sub, aeval_X, aeval_C]

end Polynomials

end Paley.Arithmetic.QuadraticKummer
