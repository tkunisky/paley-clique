/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.QuadraticKummerSheaf
public import Paley.Arithmetic.TameCurveBound
public import WeilConjectures.DeligneLaumon.AffineLine.FourierWeight
public import WeilConjectures.DeligneLaumon.AffineLine.ZeroExtension
public import WeilConjectures.WeilSheaf.DenseOpen
public import WeilConjectures.WeilSheaf.FourierInversion.TensorLisse
public import WeilConjectures.WeilSheaf.FourierTrace
public import WeilConjectures.WeilSheaf.LisseDualExact
public import WeilConjectures.WeilSheaf.StalkTensorTrace
public import WeilConjectures.WeilSheaf.TraceEnergyOpenImmersion
public import WeilConjectures.WeilSheaf.TraceTriangleAdditivity

/-!
# Quadratic middle convolution on the affine line

We use the two unnormalized Fourier transforms. Each increases the weight by one.
We keep the intermediate open explicit because the trace comparison involves both
its boundary and the boundary after twisting on the punctured line.

The existence theorem excludes linear Artin–Schreier constituents after geometric
base change. For the weaker test on the entire geometric sheaf,
`exists_middleConvolution_pure_or_linearConstituent` identifies the extra possibility.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Limits
open scoped ProEtale
open Paley.Arithmetic.QuadraticKummer

namespace Paley.Arithmetic.KatzMC

variable {k₀ : Type u} [Field k₀] [Finite k₀] {l : ℕ} [Fact l.Prime]
  [Fact (ringChar k₀ ≠ l)]

local notation "S" => Spec (CommRingCat.of k₀)
local notation "Lₙ" n => FiniteField.galoisExtension k₀ n

section Tensor

variable {U : Scheme.{u}} [U.Over (Spec (.of k₀))]
  {L : WeilSheaf k₀ l U} (hL : L.IsLisse)

/-- A trivialization of the tensor square gives a natural involution on Weil sheaves. -/
def tensorLeftSquareIso (e : L.tensorObj L hL ≅ WeilSheaf.adicConstant k₀ l U) :
    L.tensorLeft hL ⋙ L.tensorLeft hL ≅ 𝟭 (WeilSheaf k₀ l U) := by
  let d := WeilSheaf.dualIsoOfIso e (hL.tensorObj hL) (WeilSheaf.isLisse_adicConstant k₀ l U)
  let φ := (WeilSheaf.objectProperty k₀ l U).ι.mapIso (d ≪≫ WeilSheaf.dualAdicConstantIso)
  let a := ProEtaleWeilSheaf.ihomFunctorDualCompIhomFunctorDualIso L L hL hL ≪≫
    ProEtaleWeilSheaf.ihomFunctorMapIsoLeft φ.symm ≪≫
    ProEtaleWeilSheaf.ihomFunctorAdicConstantIso k₀ l U
  exact NatIso.ofComponents (fun M ↦ ObjectProperty.isoMk _ (a.app M.obj))
    fun f ↦ ObjectProperty.hom_ext _ (a.hom.naturality f.hom)

/-- The tensor functor with square-trivial lisse factor is its own quasi-inverse. -/
def tensorLeftEquivalence (e : L.tensorObj L hL ≅ WeilSheaf.adicConstant k₀ l U) :
    WeilSheaf k₀ l U ≌ WeilSheaf k₀ l U :=
  CategoryTheory.Equivalence.mk (L.tensorLeft hL) (L.tensorLeft hL)
    (tensorLeftSquareIso hL e).symm (tensorLeftSquareIso hL e)

theorem isIrreducibleLisse_tensorObj (e : L.tensorObj L hL ≅ WeilSheaf.adicConstant k₀ l U)
    {M : WeilSheaf k₀ l U} (hM : M.IsIrreducibleLisse) :
    (L.tensorObj M hL).IsIrreducibleLisse := by
  refine hM.map_equivalence (tensorLeftEquivalence hL e) fun G ↦ ?_
  change (L.tensorObj G hL).IsLisse ↔ G.IsLisse
  exact ⟨fun h ↦ (hL.tensorObj h).of_iso ((tensorLeftSquareIso hL e).app G), hL.tensorObj⟩

/-- The dimension formula for a stalk of the sheaf tensor product. -/
theorem finrank_stalk_tensorObj (M : WeilSheaf k₀ l U) (x : U.finitePoints) :
    Module.finrank (PadicAlgCl l) ((L.tensorObj M hL).stalk x).carrier =
      Module.finrank (PadicAlgCl l) (L.stalk x).carrier *
        Module.finrank (PadicAlgCl l) (M.stalk x).carrier :=
  (WeilSheaf.stalkTensorObjEquiv L M hL x).toLinearEquiv.finrank_eq.trans
    Module.finrank_tensorProduct

/-- Triviality of the tensor square forces rank one at every closed point. -/
theorem finrank_stalk_of_tensorSquare (e : L.tensorObj L hL ≅ WeilSheaf.adicConstant k₀ l U)
    (x : U.finitePoints) : Module.finrank (PadicAlgCl l) (L.stalk x).carrier = 1 := by
  obtain ⟨a⟩ := WeilSheaf.nonempty_equiv_stalk_of_iso e x
  have h := a.toLinearEquiv.finrank_eq.trans (WeilSheaf.finrank_stalkAt_adicConstant k₀ l _ _ _)
  rw [finrank_stalk_tensorObj] at h
  exact Nat.eq_one_of_mul_eq_one_left h

/-- The Frobenius eigenvalues of a lisse sheaf with trivial tensor square are signs. -/
theorem isPunctuallyPureOfWeight_zero_of_tensorSquare
    (e : L.tensorObj L hL ≅ WeilSheaf.adicConstant k₀ l U) (ι : PadicAlgCl l →+* ℂ) :
    L.IsPunctuallyPureOfWeight ι 0 := by
  intro x α hα
  obtain ⟨a⟩ := WeilSheaf.nonempty_equiv_stalk_of_iso e x
  have h : α * α = 1 := (WeilSheaf.hasEigenvalue_stalkAt_adicConstant_iff _ _ _).1
    (a.hasEigenvalue (WeilSheaf.hasEigenvalue_stalk_tensorObj hL hα hα))
  rcases mul_self_eq_one_iff.mp h with rfl | rfl <;> simp

theorem isPunctuallyPureOfWeight_tensorObj (e : L.tensorObj L hL ≅ WeilSheaf.adicConstant k₀ l U)
    {ι : PadicAlgCl l →+* ℂ} {w : ℝ} {M : WeilSheaf k₀ l U}
    (hw : M.IsPunctuallyPureOfWeight ι w) : (L.tensorObj M hL).IsPunctuallyPureOfWeight ι w := by
  simpa only [zero_add] using WeilSheaf.IsPunctuallyPureOfWeight.tensorObj hL
    (isPunctuallyPureOfWeight_zero_of_tensorSquare hL e ι) hw

end Tensor

section Square

open ProEtaleWeilSheaf

variable (k₀ l) [Fact (ringChar k₀ ≠ 2)]

local notation "π₀" => gmSq k₀
local notation "πg" => Scheme.Hom.geometricFiberMap π₀ (comp_over π₀ S)
local notation "u₀" => ProEtaleWeilSheaf.unitToLowerStar k₀ l π₀
local notation "K₀" => quadraticKummerSheaf k₀ l

/-- Multiplying constant functions by sign functions identifies the constant line
with the internal endomorphisms of the sign line. Self-duality gives the tensor square. -/
theorem nonempty_iso_tensorSquare_quadraticKummerSheaf :
    Nonempty ((K₀).tensorObj K₀ (isLisse_quadraticKummerSheaf k₀ l) ≅
      WeilSheaf.adicConstant k₀ l (gmScheme k₀)) := by
  have hc : (Nat.card Deck.{u} : PadicAlgCl l) ≠ 0 := by
    rw [Nat.card_congr Equiv.ulift, Nat.card_eq_fintype_card, ZMod.card]
    norm_num
  have hu : IsIso ((πg)^*ᵃ[l].map (u₀).hom.f ≫
      (ProEtale.adicUpperStarLowerStarAdjunction l πg).counit.app
        (ProEtale.AdicSheaf.unit l _)) := by
    have h : IsIso (((ProEtale.adicUpperStarLowerStarAdjunction l πg).homEquiv
        (ProEtale.AdicSheaf.unit l _) (ProEtale.AdicSheaf.unit l _)).symm
        (ProEtale.adicUnitToLowerStar l πg)) := inferInstance
    rw [Adjunction.homEquiv_counit] at h
    rw [unitToLowerStar_hom_f]
    exact h
  obtain ⟨e⟩ := ProEtaleWeilSheaf.nonempty_iso_ihom_of_isotypic π₀ (gmDeck k₀)
    (gmDeck_comp k₀) (gmDeck_add k₀) (isTorsorSplit_gmSq k₀) 1 (signChar l) hc
    u₀ (signInclusion k₀ l).hom (signInclusion k₀ l).hom
    (fun g ↦ by
      rw [one_apply, smulEnd_one, Category.id_comp]
      exact unitToLowerStar_comp_torsorTranslation _ _ _ _)
    (signInclusion_deckAction k₀ l)
    (by rw [one_mul]; exact signInclusion_deckAction k₀ l)
    hu (isIso_signAdjoint k₀ l) (isIso_signAdjoint k₀ l)
  obtain ⟨d⟩ := nonempty_iso_dual_quadraticKummerSheaf k₀ l
  exact ⟨ObjectProperty.isoMk _
    (ihomMapIsoLeft ((ObjectProperty.ι _).mapIso d.symm) (K₀).obj ≪≫ e.symm)⟩

end Square

section Twist

variable [Fact (ringChar k₀ ≠ 2)] {U : Scheme.{u}} [U.Over (Spec (.of k₀))]
  (f : U ⟶ gmScheme k₀) [f.IsOver (Spec (.of k₀))]
  {M : WeilSheaf k₀ l U}

/-- Tensor with the quadratic line of the unit given by `f`. -/
def kummerTwist (M : WeilSheaf k₀ l U) : WeilSheaf k₀ l U :=
  (quadraticKummerPullback l f).tensorObj M (isLisse_quadraticKummerPullback l f)

theorem isLisse_kummerTwist (hM : M.IsLisse) : (kummerTwist f M).IsLisse :=
  (isLisse_quadraticKummerPullback l f).tensorObj hM

theorem isPunctuallyPureOfWeight_kummerTwist {ι : PadicAlgCl l →+* ℂ} {w : ℝ}
    (hM : M.IsPunctuallyPureOfWeight ι w) :
    (kummerTwist f M).IsPunctuallyPureOfWeight ι w := by
  simpa only [zero_add, kummerTwist] using WeilSheaf.IsPunctuallyPureOfWeight.tensorObj
    (isLisse_quadraticKummerPullback l f)
    (isPunctuallyPureOfWeight_quadraticKummerPullback l f ι) hM

theorem traceFunction_kummerTwist (M : WeilSheaf k₀ l U) (n : ℕ)
    (x : (U ↘ S).fieldPoints (Lₙ n)) :
    (kummerTwist f M).traceFunction n x =
      (quadraticKummerPullback l f).traceFunction n x * M.traceFunction n x := by
  rw [kummerTwist, WeilSheaf.traceFunction_tensorObj, mul_comm]

theorem finrank_stalk_kummerTwist (M : WeilSheaf k₀ l U) (x : U.finitePoints) :
    Module.finrank (PadicAlgCl l) ((kummerTwist f M).stalk x).carrier =
      Module.finrank (PadicAlgCl l) (M.stalk x).carrier := by
  rw [kummerTwist, finrank_stalk_tensorObj, finrank_stalk_quadraticKummerPullback, one_mul]

variable [LocallyOfFiniteType (U ↘ Spec (.of k₀))]

theorem nonempty_iso_dual_quadraticKummerPullback (l : ℕ) [Fact l.Prime]
    [Fact (ringChar k₀ ≠ l)] :
    Nonempty ((quadraticKummerPullback l f).dual (isLisse_quadraticKummerPullback l f) ≅
      quadraticKummerPullback l f) := by
  have : LocallyOfFiniteType (gmScheme k₀ ↘ S) := (gmOpen k₀).locallyOfFiniteType
  obtain ⟨e⟩ := nonempty_iso_dual_quadraticKummerSheaf k₀ l
  exact ⟨WeilSheaf.upperStarDualIso f _ (isLisse_quadraticKummerSheaf k₀ l) ≪≫
    (WeilSheaf.upperStar f).mapIso e⟩

theorem nonempty_iso_tensorSquare_quadraticKummerPullback (l : ℕ) [Fact l.Prime]
    [Fact (ringChar k₀ ≠ l)] :
    Nonempty (kummerTwist f (quadraticKummerPullback l f) ≅ WeilSheaf.adicConstant k₀ l U) := by
  have : LocallyOfFiniteType (gmScheme k₀ ↘ S) := (gmOpen k₀).locallyOfFiniteType
  obtain ⟨e⟩ := nonempty_iso_tensorSquare_quadraticKummerSheaf k₀ l
  exact ⟨(WeilSheaf.upperStarTensorObjIso f _ _ (isLisse_quadraticKummerSheaf k₀ l)).symm ≪≫
    (WeilSheaf.upperStar f).mapIso e ≪≫ WeilSheaf.upperStarAdicConstantIso f⟩

theorem kummerTwist_involutive (M : WeilSheaf k₀ l U) :
    Nonempty (kummerTwist f (kummerTwist f M) ≅ M) := by
  obtain ⟨e⟩ := nonempty_iso_tensorSquare_quadraticKummerPullback f l
  exact ⟨(tensorLeftSquareIso (isLisse_quadraticKummerPullback l f) e).app M⟩

theorem isIrreducibleLisse_kummerTwist (hM : M.IsIrreducibleLisse) :
    (kummerTwist f M).IsIrreducibleLisse := by
  obtain ⟨e⟩ := nonempty_iso_tensorSquare_quadraticKummerPullback f l
  exact isIrreducibleLisse_tensorObj (isLisse_quadraticKummerPullback l f) e hM

end Twist

open WeilSheaf (LisseOnDenseOpen)

variable {ι : PadicAlgCl l →+* ℂ} {w : ℝ}

section Restriction

variable (D : LisseOnDenseOpen k₀ l)

/-- The inverse image in the lisse locus of the punctured line. -/
def puncturedOpen : D.U.Opens := D.j ⁻¹ᵁ gmOpen k₀

theorem isDominant_puncturedOpen : IsDominant (puncturedOpen D).ι := by
  apply D.isDominant_opens_ι
  obtain ⟨x⟩ := (inferInstance : Nonempty (gmScheme k₀))
  exact D.j.denseRange.exists_mem_open (gmOpen k₀).isOpen ⟨x.val, x.property⟩

/-- Pull a datum back along a dense open immersion of its lisse locus. -/
def restrictAlong {V : Scheme.{u}} [V.Over (Spec (.of k₀))] (i : V ⟶ D.U)
    [IsOpenImmersion i] [QuasiCompact i] [IsDominant i] [i.IsOver (Spec (.of k₀))] :
    LisseOnDenseOpen k₀ l where
  U := V
  j := i ≫ D.j
  sheaf := (WeilSheaf.upperStar i).obj D.sheaf
  lisse := D.lisse.upperStar i

section

variable {V : Scheme.{u}} [V.Over (Spec (.of k₀))] (i : V ⟶ D.U) [IsOpenImmersion i]
  [QuasiCompact i] [IsDominant i] [i.IsOver (Spec (.of k₀))]

theorem isIrreducibleLisse_restrictAlong (hD : D.sheaf.IsIrreducibleLisse) :
    (restrictAlong D i).sheaf.IsIrreducibleLisse :=
  hD.upperStar_of_isDominant i

theorem isPunctuallyPureOfWeight_restrictAlong (hw : D.sheaf.IsPunctuallyPureOfWeight ι w) :
    (restrictAlong D i).sheaf.IsPunctuallyPureOfWeight ι w :=
  hw.upperStar i

theorem traceFunction_extensionByZero_restrictAlong (n : ℕ)
    (x : ((restrictAlong D i).U ↘ S).fieldPoints (Lₙ n)) :
    D.extensionByZero.traceFunction n ((restrictAlong D i).j.mapFieldPoints _ x) =
      (restrictAlong D i).sheaf.traceFunction n x := by
  let y : (V ↘ S).fieldPoints (Lₙ n) := x
  have he : (i ≫ D.j).mapFieldPoints (Lₙ n) y =
      D.j.mapFieldPoints _ (i.mapFieldPoints (Lₙ n) y) :=
    Subtype.ext (Category.assoc y.val i D.j).symm
  change D.extensionByZero.traceFunction n ((i ≫ D.j).mapFieldPoints _ y) = _
  rw [he, LisseOnDenseOpen.extensionByZero,
    WeilSheaf.traceFunction_extensionByZero_mapFieldPoints]
  exact (WeilSheaf.traceFunction_upperStar i D.sheaf n y).symm

end

/-- Restrict the datum to the intersection with the punctured line. -/
def _root_.AlgebraicGeometry.WeilSheaf.LisseOnDenseOpen.restrictToGm :
    LisseOnDenseOpen k₀ l :=
  have := isDominant_puncturedOpen D
  restrictAlong D (puncturedOpen D).ι

theorem range_restrictToGm :
    Set.range D.restrictToGm.j.base = Set.range D.j.base ∩ (gmOpen k₀ : Set _) := by
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨⟨(puncturedOpen D).ι x, rfl⟩, x.property⟩
  · rintro ⟨⟨x, rfl⟩, hx⟩
    exact ⟨⟨x, hx⟩, rfl⟩

/-- The coordinate on the intersection, regarded as an invertible function. -/
def puncturedCoordinate : D.restrictToGm.U ⟶ gmScheme k₀ :=
  IsOpenImmersion.lift (gmOpen k₀).ι D.restrictToGm.j (by
    rw [Scheme.Opens.range_ι, range_restrictToGm]
    exact Set.inter_subset_right)

@[reassoc]
theorem puncturedCoordinate_ι :
    puncturedCoordinate D ≫ (gmOpen k₀).ι = D.restrictToGm.j :=
  IsOpenImmersion.lift_fac _ _ _

instance : (puncturedCoordinate D).IsOver S := by
  constructor
  change _ ≫ (gmOpen k₀).ι ≫ affineLine k₀ ↘ S = _
  rw [puncturedCoordinate_ι_assoc, comp_over]

theorem isIrreducibleLisse_restrictToGm (hD : D.sheaf.IsIrreducibleLisse) :
    D.restrictToGm.sheaf.IsIrreducibleLisse := by
  have := isDominant_puncturedOpen D
  exact isIrreducibleLisse_restrictAlong D (puncturedOpen D).ι hD

theorem isPunctuallyPureOfWeight_restrictToGm (hw : D.sheaf.IsPunctuallyPureOfWeight ι w) :
    D.restrictToGm.sheaf.IsPunctuallyPureOfWeight ι w :=
  have := isDominant_puncturedOpen D
  isPunctuallyPureOfWeight_restrictAlong D (puncturedOpen D).ι hw

variable [Fact (ringChar k₀ ≠ 2)]

/-- Restriction followed by tensoring with the quadratic character of the coordinate. -/
def _root_.AlgebraicGeometry.WeilSheaf.LisseOnDenseOpen.kummerTwist :
    LisseOnDenseOpen k₀ l :=
  { D.restrictToGm with
    sheaf := Paley.Arithmetic.KatzMC.kummerTwist (puncturedCoordinate D) D.restrictToGm.sheaf
    lisse := isLisse_kummerTwist (puncturedCoordinate D) D.restrictToGm.lisse }

theorem isIrreducibleLisse_kummerTwist_sheaf (hD : D.sheaf.IsIrreducibleLisse) :
    D.kummerTwist.sheaf.IsIrreducibleLisse :=
  isIrreducibleLisse_kummerTwist (puncturedCoordinate D) (isIrreducibleLisse_restrictToGm D hD)

theorem isPunctuallyPureOfWeight_kummerTwist_sheaf (hw : D.sheaf.IsPunctuallyPureOfWeight ι w) :
    D.kummerTwist.sheaf.IsPunctuallyPureOfWeight ι w :=
  isPunctuallyPureOfWeight_kummerTwist (puncturedCoordinate D)
    (isPunctuallyPureOfWeight_restrictToGm D hw)

end Restriction

section Convolution

variable [Fact (ringChar k₀ ≠ 2)] {ψ : AddChar k₀ (PadicAlgCl l)}
  {D D' D'' : LisseOnDenseOpen k₀ l}

/-- The two Fourier identifications defining the unnormalized quadratic middle convolution.
The second transform uses the inverse character with no Tate twist. -/
def IsMiddleConvolutionPartner (ψ : AddChar k₀ (PadicAlgCl l))
    (D D'' : LisseOnDenseOpen k₀ l) : Prop :=
  ∃ D' : LisseOnDenseOpen k₀ l,
    D.IsFourierPartner ψ D' ∧ D'.kummerTwist.IsFourierPartner ψ⁻¹ D''

/-- One Tate twist cancels the two Fourier weight increments. -/
def normalize (D : LisseOnDenseOpen k₀ l) : LisseOnDenseOpen k₀ l :=
  D.constantTwist (WeilSheaf.cyclotomicUnit k₀ l)

omit [Fact (ringChar k₀ ≠ 2)] in
theorem isIrreducibleLisse_normalize (hD : D.sheaf.IsIrreducibleLisse) :
    (normalize D).sheaf.IsIrreducibleLisse :=
  hD.constantTwist _

omit [Fact (ringChar k₀ ≠ 2)] in
theorem isPunctuallyPureOfWeight_normalize (hw : D.sheaf.IsPunctuallyPureOfWeight ι (w + 2)) :
    (normalize D).sheaf.IsPunctuallyPureOfWeight ι w := by
  have hq : (1 : ℝ) < Nat.card k₀ := by exact_mod_cast Finite.one_lt_card
  have h := hw.constantTwist (b := WeilSheaf.cyclotomicUnit k₀ l) (c := -2) (by
    rw [WeilSheaf.cyclotomicUnit_eq, map_inv₀, map_natCast, norm_inv, Complex.norm_natCast,
      Real.logb_inv, Real.logb_self_eq_one hq]
    norm_num)
  rw [add_neg_cancel_right] at h
  exact h

/-- A fixed intermediate partner produces the output once the twisted sheaf has no
linear Artin–Schreier constituent. -/
theorem exists_inverseFourierPartner_pure (hψ : ψ ≠ 1) (hFT : D.IsFourierPartner ψ D')
    (hD' : D'.sheaf.IsIrreducibleLisse) (hw' : D'.sheaf.IsPunctuallyPureOfWeight ι (w + 1))
    (hne' : D'.kummerTwist.sheaf.IsNonexceptional ψ⁻¹ D'.kummerTwist.j) :
    ∃ D'' : LisseOnDenseOpen k₀ l, D'.kummerTwist.IsFourierPartner ψ⁻¹ D'' ∧
      IsMiddleConvolutionPartner ψ D D'' ∧ D''.sheaf.IsIrreducibleLisse ∧
      D''.sheaf.IsPunctuallyPureOfWeight ι (w + 2) ∧
      (normalize D'').sheaf.IsIrreducibleLisse ∧
      (normalize D'').sheaf.IsPunctuallyPureOfWeight ι w := by
  obtain ⟨E, hE, he, hwe⟩ := exists_isFourierPartner_isPunctuallyPureOfWeight_add_one
    ψ⁻¹ ι (inv_ne_one.mpr hψ) D'.kummerTwist (isIrreducibleLisse_kummerTwist_sheaf D' hD')
    hne' (isPunctuallyPureOfWeight_kummerTwist_sheaf D' hw')
  rw [add_assoc, one_add_one_eq_two] at hwe
  exact ⟨E, he, ⟨D', hFT, he⟩, hE, hwe, isIrreducibleLisse_normalize hE,
    isPunctuallyPureOfWeight_normalize hwe⟩

/-- Two Fourier transforms raise the weight by two. Nonexceptionality is tested
on geometric constituents, first on the input and then after the Kummer twist. -/
theorem exists_middleConvolution_pure (hψ : ψ ≠ 1) (hD : D.sheaf.IsIrreducibleLisse)
    (hne : D.sheaf.IsNonexceptional ψ D.j) (hw : D.sheaf.IsPunctuallyPureOfWeight ι w) :
    ∃ D' : LisseOnDenseOpen k₀ l, D.IsFourierPartner ψ D' ∧ D'.sheaf.IsIrreducibleLisse ∧
      D'.sheaf.IsPunctuallyPureOfWeight ι (w + 1) ∧ D'.kummerTwist.sheaf.IsIrreducibleLisse ∧
      D'.kummerTwist.sheaf.IsPunctuallyPureOfWeight ι (w + 1) ∧
      (D'.kummerTwist.sheaf.IsNonexceptional ψ⁻¹ D'.kummerTwist.j →
        ∃ D'' : LisseOnDenseOpen k₀ l, D'.kummerTwist.IsFourierPartner ψ⁻¹ D'' ∧
          IsMiddleConvolutionPartner ψ D D'' ∧ D''.sheaf.IsIrreducibleLisse ∧
          D''.sheaf.IsPunctuallyPureOfWeight ι (w + 2) ∧
          (normalize D'').sheaf.IsIrreducibleLisse ∧
          (normalize D'').sheaf.IsPunctuallyPureOfWeight ι w) := by
  obtain ⟨E, hE, he, hwe⟩ :=
    exists_isFourierPartner_isPunctuallyPureOfWeight_add_one ψ ι hψ D hD hne hw
  exact ⟨E, he, hE, hwe, isIrreducibleLisse_kummerTwist_sheaf E hE,
    isPunctuallyPureOfWeight_kummerTwist_sheaf E hwe,
    exists_inverseFourierPartner_pure hψ he hE hwe⟩

omit [Fact (ringChar k₀ ≠ 2)] in
/-- For a Weil-irreducible input passing the whole-sheaf test, the only remaining
obstruction to the constituent test is a nonzero slope in a reducible geometric sheaf. -/
theorem isNonexceptional_iff_of_isFourierNonexceptional (hD : D.sheaf.IsIrreducibleLisse)
    (hne : D.IsFourierNonexceptional ψ) :
    D.sheaf.IsNonexceptional ψ D.j ↔
      ¬ (¬ D.sheaf.IsGeometricallyIrreducible ∧ ∃ a : AlgebraicClosure k₀, a ≠ 0 ∧
        D.sheaf.HasLinearArtinSchreierConstituent ψ a D.j) := by
  constructor
  · rintro h ⟨_, a, _, ha⟩
    exact h a ha
  intro h a ha
  have ha₀ : a ≠ 0 := by
    rintro rfl
    exact hne.1 (D.isGeometricallyConstant_of_hasLinearArtinSchreierConstituent_zero ψ hD ha)
  exact h ⟨fun hg ↦ hne.2 a ⟨hg, ha⟩, a, ha₀, ha⟩

/-- The alternative under the whole-sheaf tests alone. At either stage we can
exhibit a proper linear geometric constituent or produce the desired partner. -/
theorem exists_middleConvolution_pure_or_linearConstituent (hψ : ψ ≠ 1)
    (hD : D.sheaf.IsIrreducibleLisse) (hne : D.IsFourierNonexceptional ψ)
    (hw : D.sheaf.IsPunctuallyPureOfWeight ι w) :
    (¬ D.sheaf.IsGeometricallyIrreducible ∧ ∃ a : AlgebraicClosure k₀, a ≠ 0 ∧
      D.sheaf.HasLinearArtinSchreierConstituent ψ a D.j) ∨
    ∃ D' : LisseOnDenseOpen k₀ l, D.IsFourierPartner ψ D' ∧ D'.sheaf.IsIrreducibleLisse ∧
      D'.sheaf.IsPunctuallyPureOfWeight ι (w + 1) ∧ D'.kummerTwist.sheaf.IsIrreducibleLisse ∧
      D'.kummerTwist.sheaf.IsPunctuallyPureOfWeight ι (w + 1) ∧
      (D'.kummerTwist.IsFourierNonexceptional ψ⁻¹ →
        (¬ D'.kummerTwist.sheaf.IsGeometricallyIrreducible ∧
          ∃ a : AlgebraicClosure k₀, a ≠ 0 ∧
            D'.kummerTwist.sheaf.HasLinearArtinSchreierConstituent ψ⁻¹ a D'.kummerTwist.j) ∨
        ∃ D'' : LisseOnDenseOpen k₀ l, D'.kummerTwist.IsFourierPartner ψ⁻¹ D'' ∧
          IsMiddleConvolutionPartner ψ D D'' ∧ D''.sheaf.IsIrreducibleLisse ∧
          D''.sheaf.IsPunctuallyPureOfWeight ι (w + 2) ∧
          (normalize D'').sheaf.IsIrreducibleLisse ∧
          (normalize D'').sheaf.IsPunctuallyPureOfWeight ι w) := by
  apply or_iff_not_imp_left.mpr
  intro h
  obtain ⟨E, he, hE, hwe, ht, hwt, hnext⟩ := exists_middleConvolution_pure hψ hD
    ((isNonexceptional_iff_of_isFourierNonexceptional hD hne).2 h) hw
  refine ⟨E, he, hE, hwe, ht, hwt, fun hne' ↦ or_iff_not_imp_left.mpr fun h' ↦ ?_⟩
  exact hnext ((isNonexceptional_iff_of_isFourierNonexceptional ht hne').2 h')

/-- For geometrically irreducible inputs to each transform, testing the entire geometric
sheaf for Fourier exceptionality suffices. -/
theorem exists_middleConvolution_pure_of_isFourierNonexceptional (hψ : ψ ≠ 1)
    (hD : D.sheaf.IsIrreducibleLisse) (hg : D.sheaf.IsGeometricallyIrreducible)
    (hne : D.IsFourierNonexceptional ψ) (hw : D.sheaf.IsPunctuallyPureOfWeight ι w) :
    ∃ D' : LisseOnDenseOpen k₀ l, D.IsFourierPartner ψ D' ∧ D'.sheaf.IsIrreducibleLisse ∧
      D'.sheaf.IsPunctuallyPureOfWeight ι (w + 1) ∧ D'.kummerTwist.sheaf.IsIrreducibleLisse ∧
      D'.kummerTwist.sheaf.IsPunctuallyPureOfWeight ι (w + 1) ∧
      (D'.kummerTwist.sheaf.IsGeometricallyIrreducible →
        D'.kummerTwist.IsFourierNonexceptional ψ⁻¹ →
        ∃ D'' : LisseOnDenseOpen k₀ l, D'.kummerTwist.IsFourierPartner ψ⁻¹ D'' ∧
          IsMiddleConvolutionPartner ψ D D'' ∧ D''.sheaf.IsIrreducibleLisse ∧
          D''.sheaf.IsPunctuallyPureOfWeight ι (w + 2) ∧
          (normalize D'').sheaf.IsIrreducibleLisse ∧
          (normalize D'').sheaf.IsPunctuallyPureOfWeight ι w) := by
  obtain ⟨E, he, hE, hwe, ht, hwt, hnext⟩ := exists_middleConvolution_pure hψ hD
    ((D.isNonexceptional_iff_isFourierNonexceptional ψ hD hg).2 hne) hw
  exact ⟨E, he, hE, hwe, ht, hwt, fun hg' hne' ↦ hnext
    ((E.kummerTwist.isNonexceptional_iff_isFourierNonexceptional ψ⁻¹ ht hg').2 hne')⟩

omit [Fact (ringChar k₀ ≠ 2)] in
/-- On the normalized lisse locus the curve trace estimate uses the input weight. -/
theorem norm_sum_traceFunction_normalize_le (hw : D.sheaf.IsPunctuallyPureOfWeight ι (w + 2))
    (hcoinv : Subsingleton
      ((normalize D).sheaf.geometricCoinvariants (normalize D).lisse).carrier)
    {n : ℕ} (hn : n ≠ 0) :
    ‖ι (∑ᶠ x : ((normalize D).U ↘ S).fieldPoints (Lₙ n),
      (normalize D).sheaf.traceFunction n x)‖ ≤
      (Module.finrank (PadicAlgCl l)
        ((normalize D).sheaf.compactlySupportedCohomology 1).carrier : ℝ) *
        ((Nat.card k₀ : ℝ) ^ ((w + 1) / 2)) ^ n :=
  TameCurveBound.norm_sum_traceFunction_le_finrank_h1_of_isPunctuallyPureOfWeight
    (normalize D).lisse hcoinv (isPunctuallyPureOfWeight_normalize hw) hn

end Convolution

section Partners

open WeilComplex Pretriangulated

variable {ψ : AddChar k₀ (PadicAlgCl l)} {D E : LisseOnDenseOpen k₀ l}

/-- For a fixed presentation of a simple middle extension, the given local system is
irreducible. A lisse subsheaf induces a perverse subobject since the cokernel on the
line has no punctual subsheaf. -/
theorem isIrreducibleLisse_of_simple_middleExtension (D : LisseOnDenseOpen k₀ l)
    (hs : Simple (⟨D.middleExtension, D.isCurvePerverse_middleExtension⟩ :
      curvePerverse.FullSubcategory)) :
    D.sheaf.IsIrreducibleLisse := by
  let P : curvePerverse.FullSubcategory :=
    ⟨D.middleExtension, D.isCurvePerverse_middleExtension⟩
  have : Simple P := hs
  refine ⟨D.lisse, fun hz ↦ Simple.not_isZero P ?_, fun N i _ hN ↦ ?_⟩
  · have hj : IsZero D.directImage := (WeilSheaf.lowerStar D.j).map_isZero hz
    exact IsZero.of_full_of_faithful_of_isZero (ObjectProperty.ι _) P
      ((shiftFunctor _ (1 : ℤ)).map_isZero (WeilSheaf.toComplex.map_isZero hj))
  let f := (WeilSheaf.lowerStar D.j).map i
  have : Mono f := (WeilSheaf.lowerStar D.j).map_mono i
  have hseq : (ShortComplex.mk f (cokernel.π f) (cokernel.condition f)).ShortExact :=
    { exact := ShortComplex.exact_cokernel f }
  have hT := rot_of_distTriang _ (rot_of_distTriang _ (rot_of_distTriang _
    (WeilSheaf.singleTriangle_distinguished hseq)))
  let A : LisseOnDenseOpen k₀ l := { D with sheaf := N, lisse := hN }
  let Q : curvePerverse.FullSubcategory :=
    ⟨A.middleExtension, A.isCurvePerverse_middleExtension⟩
  have hm := mono_homMk_of_distinguished (Q := Q) (P := P) _ _ _ hT
    (isCurvePerverse_shift_one_toComplex _ fun G g _ hG ↦
      D.isZero_of_mono_cokernel_lowerStar_map i hN G g hG).2
  obtain hz | hi := @isZero_or_isIso_of_mono_of_simple _ _ _ _ _ _ _ _ _ _ hm
  · exact .inl (D.isZero_of_isZero_lowerStar (isZero_of_isZero_shift_one_toComplex
      ((ObjectProperty.ι _).map_isZero hz)))
  · have h₃ := (Triangle.isZero₃_iff_isIso₁ _ hT).2
      (@isIso_hom_of_isIso _ _ _ _ _ _ _ _ _ hi)
    have : Epi f := Preadditive.epi_of_isZero_cokernel f (isZero_of_isZero_shift_one_toComplex h₃)
    have hb (C : Type (u + 2)) [Category.{u + 1} C] [Abelian C] : CategoryTheory.Balanced C :=
      inferInstance
    have := hb (WeilSheaf k₀ l (affineLine k₀))
    exact .inr (D.isIso_of_isIso_lowerStar_map i (isIso_of_mono_of_epi f))

/-- Every lisse presentation of a Fourier partner is irreducible when the input is. -/
theorem isIrreducibleLisse_fourierPartner (hψ : ψ ≠ 1) (hD : D.sheaf.IsIrreducibleLisse)
    (hFT : D.IsFourierPartner ψ E) : E.sheaf.IsIrreducibleLisse := by
  obtain ⟨e⟩ := hFT
  have := D.simple_middleExtension hD
  let P : curvePerverse.FullSubcategory := ⟨(fourierTransform ψ).obj D.middleExtension,
    (isCurvePerverse_fourierTransform_obj_iff ψ hψ _).2 D.isCurvePerverse_middleExtension⟩
  have : Simple P := simple_fourierTransform_obj ψ hψ
    ⟨D.middleExtension, D.isCurvePerverse_middleExtension⟩
  exact isIrreducibleLisse_of_simple_middleExtension E
    (Simple.of_iso (ObjectProperty.isoMk _ e.symm : _ ≅ P))

variable [Fact (ringChar k₀ ≠ 2)]

/-- Once the two transforms are middle extensions, irreducibility needs no additional
nonexceptionality hypothesis. -/
theorem IsMiddleConvolutionPartner.isIrreducibleLisse (h : IsMiddleConvolutionPartner ψ D E)
    (hψ : ψ ≠ 1) (hD : D.sheaf.IsIrreducibleLisse) : E.sheaf.IsIrreducibleLisse := by
  obtain ⟨D', hFT, hInv⟩ := h
  exact isIrreducibleLisse_fourierPartner (inv_ne_one.mpr hψ)
    (isIrreducibleLisse_kummerTwist_sheaf D' (isIrreducibleLisse_fourierPartner hψ hD hFT)) hInv

/-- The weight of any given pair of successive Fourier partners. -/
theorem isPunctuallyPureOfWeight_middleConvolution {D' : LisseOnDenseOpen k₀ l}
    (hψ : ψ ≠ 1) (hD : D.sheaf.IsIrreducibleLisse) (hw : D.sheaf.IsPunctuallyPureOfWeight ι w)
    (hne : D.sheaf.IsNonexceptional ψ D.j) (hFT : D.IsFourierPartner ψ D')
    (hne' : D'.kummerTwist.sheaf.IsNonexceptional ψ⁻¹ D'.kummerTwist.j)
    (hInv : D'.kummerTwist.IsFourierPartner ψ⁻¹ E) :
    E.sheaf.IsPunctuallyPureOfWeight ι (w + 2) := by
  have hD' := isIrreducibleLisse_fourierPartner hψ hD hFT
  have hw' := isPunctuallyPureOfWeight_add_one_of_isFourierPartner ψ ι hψ D D' hD hne hw hFT
  have h := isPunctuallyPureOfWeight_add_one_of_isFourierPartner ψ⁻¹ ι (inv_ne_one.mpr hψ)
    D'.kummerTwist E (isIrreducibleLisse_kummerTwist_sheaf D' hD') hne'
    (isPunctuallyPureOfWeight_kummerTwist_sheaf D' hw') hInv
  rwa [add_assoc, one_add_one_eq_two] at h

end Partners

section Traces

/-- The trace of a Weil sheaf in affine coordinates. -/
def _root_.AlgebraicGeometry.WeilSheaf.affineLineTraceFunction
    (F : WeilSheaf k₀ l (affineLine k₀)) (n : ℕ) (t : Lₙ n) : PadicAlgCl l :=
  F.traceFunction n ((AffineSpace.fieldPointsEquiv k₀ _).symm t)

variable {ψ : AddChar k₀ (PadicAlgCl l)} {D D' D'' : LisseOnDenseOpen k₀ l} {n : ℕ}

theorem affineLineTraceFunction_middleExtension (D : LisseOnDenseOpen k₀ l) (n : ℕ) :
    D.middleExtension.affineLineTraceFunction n =
      fun t ↦ -D.directImage.affineLineTraceFunction n t :=
  funext fun _ ↦ WeilSheaf.traceFunction_shift_toComplex D.directImage n _

/-- The shifts on the two middle extensions agree. The Fourier shift gives one minus sign. -/
theorem affineLineTraceFunction_fourierPartner (hFT : D.IsFourierPartner ψ D')
    (hn : n ≠ 0) [Fintype (Lₙ n)] (y : Lₙ n) :
    D'.directImage.affineLineTraceFunction n y =
      -FiniteField.fourierTransform ψ (D.directImage.affineLineTraceFunction n) y := by
  obtain ⟨e⟩ := hFT
  have h : D'.middleExtension.affineLineTraceFunction n y =
      -FiniteField.fourierTransform ψ (D.middleExtension.affineLineTraceFunction n) y :=
    (WeilComplex.traceFunction_congr e.symm n _).trans
      (WeilComplex.traceFunction_fourierTransform ψ D.middleExtension hn y)
  rw [affineLineTraceFunction_middleExtension, affineLineTraceFunction_middleExtension,
    FiniteField.fourierTransform_neg] at h
  exact neg_injective h

theorem affineLineTraceFunction_normalize (D : LisseOnDenseOpen k₀ l) (n : ℕ) (t : Lₙ n) :
    (normalize D).directImage.affineLineTraceFunction n t =
      (Nat.card k₀ : PadicAlgCl l)⁻¹ ^ n * D.directImage.affineLineTraceFunction n t := by
  let e : (normalize D).directImage ≅ D.directImage.constantTwist (WeilSheaf.cyclotomicUnit k₀ l) :=
    WeilSheaf.directImageConstantTwistIso D.j D.sheaf _
  rw [WeilSheaf.affineLineTraceFunction, WeilSheaf.traceFunction_eq_of_iso e,
    WeilSheaf.traceFunction_constantTwist, WeilSheaf.cyclotomicUnit_eq]
  rfl

/-- Trace additivity for the exact sequence from zero extension to direct image. -/
theorem traceFunction_directImage_eq_add (D : LisseOnDenseOpen k₀ l) (n : ℕ)
    (y : (affineLine k₀ ↘ S).fieldPoints (Lₙ n)) :
    D.directImage.traceFunction n y =
      D.extensionByZero.traceFunction n y + D.boundarySheaf.traceFunction n y := by
  have h := WeilComplex.traceFunction_eq_add_of_distTriang _
    (WeilSheaf.singleTriangle_distinguished D.shortExact_boundaryShortComplex) n y
  change (WeilSheaf.toComplex.obj D.directImage).traceFunction n y =
    (WeilSheaf.toComplex.obj D.extensionByZero).traceFunction n y +
      (WeilSheaf.toComplex.obj D.boundarySheaf).traceFunction n y at h
  simpa only [WeilComplex.traceFunction_toComplex] using h

/-- The finite set of closed points omitted by the punctured lisse locus. -/
def boundaryPoints (D : LisseOnDenseOpen k₀ l) : Set (affineLine k₀).finitePoints :=
  {x | x.val ∉ Set.range D.j.base ∩ (gmOpen k₀ : Set _)}

theorem finite_boundaryPoints (D : LisseOnDenseOpen k₀ l) : (boundaryPoints D).Finite := by
  have := D.restrictToGm.nonempty_U
  unfold boundaryPoints
  rw [← range_restrictToGm]
  exact affineLine.finite_setOf_notMem D.restrictToGm.j.isOpenEmbedding.isOpen_range
    (Set.range_nonempty _)

omit [Finite k₀] in
/-- Nonzero coordinates give points of the punctured line over every extension. -/
private theorem mem_gmOpen_of_ne_zero {K : Type u} [Field K] [Algebra k₀ K]
    (y : (affineLine k₀ ↘ S).fieldPoints K) (hy : AffineSpace.fieldPointsEquiv k₀ K y ≠ 0) :
    y.val.base (IsLocalRing.closedPoint _) ∈ gmOpen k₀ := by
  let u := Units.mk0 _ hy
  let x := (gmPointsEquiv k₀ K).symm u
  have h : (gmOpen k₀).ι.mapFieldPoints K x = y :=
    (AffineSpace.fieldPointsEquiv k₀ K).injective
      (congrArg Units.val ((gmPointsEquiv k₀ K).apply_symm_apply u))
  rw [← h]
  exact (x.val (IsLocalRing.closedPoint _)).property

variable [Fact (ringChar k₀ ≠ 2)]

/-- The inverse Fourier step, with the intermediate datum specified. -/
theorem affineLineTraceFunction_middleConvolution
    (hFT : D'.kummerTwist.IsFourierPartner ψ⁻¹ D'') (hn : n ≠ 0)
    [Fintype (Lₙ n)] (y : Lₙ n) :
    D''.directImage.affineLineTraceFunction n y =
      -FiniteField.fourierTransform ψ⁻¹ (D'.kummerTwist.directImage.affineLineTraceFunction n) y :=
  affineLineTraceFunction_fourierPartner hFT hn y

omit [Fact (ringChar k₀ ≠ 2)] in
private theorem coordinate_mapFieldPoints (D : LisseOnDenseOpen k₀ l)
    {K : Type u} [Field K] [Algebra k₀ K] (x : (D.restrictToGm.U ↘ S).fieldPoints K) :
    (gmPointsEquiv k₀ K ((puncturedCoordinate D).mapFieldPoints _ x)).val =
      AffineSpace.fieldPointsEquiv k₀ K (D.restrictToGm.j.mapFieldPoints _ x) := by
  change AffineSpace.fieldPointsEquiv k₀ K
    ((gmOpen k₀).ι.mapFieldPoints K ((puncturedCoordinate D).mapFieldPoints K x)) = _
  apply congrArg (AffineSpace.fieldPointsEquiv k₀ K)
  apply Subtype.ext
  rw [Scheme.Hom.mapFieldPoints_coe, Scheme.Hom.mapFieldPoints_coe,
    Scheme.Hom.mapFieldPoints_coe, Category.assoc, puncturedCoordinate_ι]

/-- The trace of the twist on the common open. -/
theorem traceFunction_kummerTwist_mapFieldPoints (D : LisseOnDenseOpen k₀ l)
    (hn : n ≠ 0) [Fintype (Lₙ n)] [DecidableEq (Lₙ n)]
    (x : (D.restrictToGm.U ↘ S).fieldPoints (Lₙ n)) :
    D.kummerTwist.sheaf.traceFunction n x =
      (quadraticChar (Lₙ n) (AffineSpace.fieldPointsEquiv k₀ _
        (D.restrictToGm.j.mapFieldPoints _ x)) : PadicAlgCl l) *
          D.restrictToGm.sheaf.traceFunction n x := by
  change (kummerTwist (puncturedCoordinate D) D.restrictToGm.sheaf).traceFunction n x = _
  rw [traceFunction_kummerTwist, traceFunction_quadraticKummerPullback _ _ hn,
    coordinate_mapFieldPoints]

omit [Fact (ringChar k₀ ≠ 2)] in
private theorem traceFunction_extensionByZero_restrict (D : LisseOnDenseOpen k₀ l)
    (x : (D.restrictToGm.U ↘ S).fieldPoints (Lₙ n)) :
    D.extensionByZero.traceFunction n (D.restrictToGm.j.mapFieldPoints _ x) =
      D.restrictToGm.sheaf.traceFunction n x := by
  have := isDominant_puncturedOpen D
  exact traceFunction_extensionByZero_restrictAlong D (puncturedOpen D).ι n x

omit [Fact (ringChar k₀ ≠ 2)] in
private theorem traceFunction_extensionByZero_map (D : LisseOnDenseOpen k₀ l)
    (x : (D.U ↘ S).fieldPoints (Lₙ n)) :
    D.extensionByZero.traceFunction n (D.j.mapFieldPoints _ x) = D.sheaf.traceFunction n x :=
  WeilSheaf.traceFunction_extensionByZero_mapFieldPoints D.j D.sheaf n x

/-- On the whole line the zero extension is multiplied by the quadratic character.
At the origin this uses the convention that the character vanishes there. -/
theorem traceFunction_extensionByZero_kummerTwist (D : LisseOnDenseOpen k₀ l)
    (hn : n ≠ 0) [Fintype (Lₙ n)] [DecidableEq (Lₙ n)]
    (y : (affineLine k₀ ↘ S).fieldPoints (Lₙ n)) :
    D.kummerTwist.extensionByZero.traceFunction n y =
      (quadraticChar (Lₙ n) (AffineSpace.fieldPointsEquiv k₀ _ y) : PadicAlgCl l) *
        D.extensionByZero.traceFunction n y := by
  by_cases hy : y.val.base (IsLocalRing.closedPoint _) ∈ Set.range D.restrictToGm.j.base
  · obtain ⟨x, rfl⟩ := (D.restrictToGm.mem_range_mapFieldPoints_iff n y).2 hy
    rw [traceFunction_extensionByZero_restrict D,
      ← traceFunction_kummerTwist_mapFieldPoints D hn]
    exact traceFunction_extensionByZero_map D.kummerTwist x
  have hz : D.kummerTwist.extensionByZero.traceFunction n y = 0 :=
    WeilSheaf.traceFunction_extensionByZero_of_notMem D.kummerTwist.j D.kummerTwist.sheaf n y hy
  rw [hz]
  by_cases ht : AffineSpace.fieldPointsEquiv k₀ _ y = 0
  · simp [ht]
  have ho : y.val.base (IsLocalRing.closedPoint _) ∉ Set.range D.j.base := by
    rw [range_restrictToGm] at hy
    exact fun h ↦ hy ⟨h, mem_gmOpen_of_ne_zero y ht⟩
  rw [LisseOnDenseOpen.extensionByZero,
    WeilSheaf.traceFunction_extensionByZero_of_notMem _ _ _ _ ho, mul_zero]

/-- The discrepancy is the new boundary trace minus the old one times the character. -/
def boundaryCorrection (D : LisseOnDenseOpen k₀ l) (n : ℕ)
    [Fintype (Lₙ n)] [DecidableEq (Lₙ n)] (t : Lₙ n) : PadicAlgCl l :=
  D.kummerTwist.boundarySheaf.affineLineTraceFunction n t -
    (quadraticChar (Lₙ n) t : PadicAlgCl l) * D.boundarySheaf.affineLineTraceFunction n t

theorem affineLineTraceFunction_kummerTwist_sub (D : LisseOnDenseOpen k₀ l)
    (hn : n ≠ 0) [Fintype (Lₙ n)] [DecidableEq (Lₙ n)] (t : Lₙ n) :
    D.kummerTwist.directImage.affineLineTraceFunction n t -
        (quadraticChar (Lₙ n) t : PadicAlgCl l) * D.directImage.affineLineTraceFunction n t =
      boundaryCorrection D n t := by
  unfold boundaryCorrection WeilSheaf.affineLineTraceFunction
  rw [traceFunction_directImage_eq_add, traceFunction_directImage_eq_add,
    traceFunction_extensionByZero_kummerTwist D hn, Equiv.apply_symm_apply, mul_add,
    add_sub_add_left_eq_sub]

/-- The support lies over the same finite set of closed points for all extension degrees. -/
theorem support_boundaryCorrection (D : LisseOnDenseOpen k₀ l) (n : ℕ)
    [Fintype (Lₙ n)] [DecidableEq (Lₙ n)] :
    Function.support (boundaryCorrection D n) ⊆
      {t | WeilSheaf.finitePointOfFieldPoint ((AffineSpace.fieldPointsEquiv k₀ _).symm t) ∈
        boundaryPoints D} := by
  intro t ht
  let y := (AffineSpace.fieldPointsEquiv k₀ (Lₙ n)).symm t
  change y.val.base (IsLocalRing.closedPoint _) ∉ Set.range D.j.base ∩ (gmOpen k₀ : Set _)
  intro h
  have h' : y.val.base (IsLocalRing.closedPoint _) ∈ Set.range D.restrictToGm.j.base := by
    rwa [range_restrictToGm]
  apply ht
  change D.kummerTwist.boundarySheaf.traceFunction n y -
    (quadraticChar (Lₙ n) t : PadicAlgCl l) * D.boundarySheaf.traceFunction n y = 0
  rw [D.kummerTwist.traceFunction_boundarySheaf_eq_zero y h',
    D.traceFunction_boundarySheaf_eq_zero y h.1, mul_zero, sub_zero]

/-- Both boundary sheaves in the correction have the intermediate upper weight bound. -/
theorem hasWeightsAtMost_boundarySheaves (hw : D.sheaf.IsPunctuallyPureOfWeight ι w) :
    D.kummerTwist.boundarySheaf.HasWeightsAtMost ι w ∧
      D.boundarySheaf.HasWeightsAtMost ι w :=
  ⟨D.kummerTwist.hasWeightsAtMost_boundarySheaf
    (isPunctuallyPureOfWeight_kummerTwist_sheaf D hw).hasWeightsAtMost,
    D.hasWeightsAtMost_boundarySheaf hw.hasWeightsAtMost⟩

/-- In the middle convolution the two boundary weights are at most `w + 1`. -/
theorem hasWeightsAtMost_boundarySheaves_of_isFourierPartner (hψ : ψ ≠ 1)
    (hD : D.sheaf.IsIrreducibleLisse) (hne : D.sheaf.IsNonexceptional ψ D.j)
    (hw : D.sheaf.IsPunctuallyPureOfWeight ι w) (hFT : D.IsFourierPartner ψ D') :
    D'.kummerTwist.boundarySheaf.HasWeightsAtMost ι (w + 1) ∧
      D'.boundarySheaf.HasWeightsAtMost ι (w + 1) :=
  hasWeightsAtMost_boundarySheaves
    (isPunctuallyPureOfWeight_add_one_of_isFourierPartner ψ ι hψ D D' hD hne hw hFT)

/-- The local error is bounded by the sum of the two boundary ranks times the
weight factor. No factor depending on the extension degree enters the ranks. -/
theorem norm_boundaryCorrection_le (hw : D.sheaf.IsPunctuallyPureOfWeight ι w)
    (n : ℕ) [Fintype (Lₙ n)] [DecidableEq (Lₙ n)] (t : Lₙ n) :
    let x := WeilSheaf.finitePointOfFieldPoint ((AffineSpace.fieldPointsEquiv k₀ _).symm t)
    ‖ι (boundaryCorrection D n t)‖ ≤
      ((Module.finrank (PadicAlgCl l) (D.kummerTwist.boundarySheaf.stalk x).carrier : ℝ) +
        Module.finrank (PadicAlgCl l) (D.boundarySheaf.stalk x).carrier) *
        ((Nat.card k₀ : ℝ) ^ (w / 2)) ^ n := by
  intro x
  let y := (AffineSpace.fieldPointsEquiv k₀ (Lₙ n)).symm t
  obtain ⟨h₁, h₂⟩ := hasWeightsAtMost_boundarySheaves hw
  have hχ : ‖ι (quadraticChar (Lₙ n) t : PadicAlgCl l)‖ ≤ 1 := by
    rcases quadraticChar_isQuadratic (Lₙ n) t with h | h | h <;> simp [h]
  rw [boundaryCorrection, map_sub, map_mul, add_mul]
  refine (norm_sub_le _ _).trans (add_le_add (WeilSheaf.norm_map_traceFunction_le h₁ n y) ?_)
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) hχ).trans
    (WeilSheaf.norm_map_traceFunction_le h₂ n y)

/-- Substitution of the two Fourier trace formulas. The main term has positive sign.
The correction is subtracted because it passes only through the inverse transform. -/
theorem affineLineTraceFunction_middleConvolution_eq_sub
    (hFT : D.IsFourierPartner ψ D') (hInv : D'.kummerTwist.IsFourierPartner ψ⁻¹ D'')
    (hn : n ≠ 0) [Fintype (Lₙ n)] [DecidableEq (Lₙ n)] (y : Lₙ n) :
    D''.directImage.affineLineTraceFunction n y =
      FiniteField.fourierTransform ψ⁻¹ (fun t ↦ (quadraticChar (Lₙ n) t : PadicAlgCl l) *
        FiniteField.fourierTransform ψ (D.directImage.affineLineTraceFunction n) t) y -
      FiniteField.fourierTransform ψ⁻¹ (boundaryCorrection D' n) y := by
  rw [affineLineTraceFunction_middleConvolution hInv hn]
  unfold FiniteField.fourierTransform
  rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [← neg_mul, ← sub_mul]
  apply congrArg (· * _)
  have h := affineLineTraceFunction_kummerTwist_sub D' hn t
  rw [affineLineTraceFunction_fourierPartner hFT hn, mul_neg, sub_neg_eq_add] at h
  rw [← h, add_comm]
  simp only [FiniteField.fourierTransform, sub_add_cancel_left]

/-- The normalized trace formula for a middle convolution partner, with a single
intermediate datum valid over every finite extension. -/
theorem IsMiddleConvolutionPartner.traceFormula (h : IsMiddleConvolutionPartner ψ D D'') :
    ∃ D' : LisseOnDenseOpen k₀ l, D.IsFourierPartner ψ D' ∧
      D'.kummerTwist.IsFourierPartner ψ⁻¹ D'' ∧
      ∀ (n : ℕ) (_ : n ≠ 0) [Fintype (Lₙ n)] [DecidableEq (Lₙ n)] (y : Lₙ n),
        (normalize D'').directImage.affineLineTraceFunction n y =
          (Nat.card k₀ : PadicAlgCl l)⁻¹ ^ n *
            (FiniteField.fourierTransform ψ⁻¹ (fun t ↦ (quadraticChar (Lₙ n) t : PadicAlgCl l) *
              FiniteField.fourierTransform ψ (D.directImage.affineLineTraceFunction n) t) y -
            FiniteField.fourierTransform ψ⁻¹ (boundaryCorrection D' n) y) := by
  obtain ⟨E, he, he'⟩ := h
  refine ⟨E, he, he', fun n hn _ _ y ↦ ?_⟩
  rw [affineLineTraceFunction_normalize,
    affineLineTraceFunction_middleConvolution_eq_sub he he' hn]

end Traces

end Paley.Arithmetic.KatzMC
