/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.MellinConferenceSpectrum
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
import Mathlib.Tactic

/-!
The 2-adic norm at all stalks of a simple middle extension

Use the Weil representation on the open and the inertia invariants
at the boundary in a single equivalence. The same constant twist
makes every local eigenvalue a 2-adic unit.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Arithmetic.MellinByConference.Curve

open AlgebraicGeometry CategoryTheory WeilSheaf FiniteField
open QuadraticKummer NecklaceMC NecklaceSealing FourierGeom MellinMultConv
open NecklaceTwistedOrigin MellinModTwoEuler

noncomputable section

variable {K : Type} [Field K] [Finite K] [Fact (ringChar K ≠ 2)]
attribute [local instance] extensionFintype extensionDecidableEq

local notation "E" => PadicAlgCl 2
local notation "L" n:max => galoisExtension K n
local notation "W" => LisseOnDenseOpen K 2
local notation "pt" => Spec (CommRingCat.of K)
local notation "Y" => affineLine K
local notation "i∞" => ProjectiveLine.infinityChart pt

open PreGaloisCategory Scheme Scheme.FiniteEtale WeilGroup

universe v

/-- All eigenvalues have the indicated 2-adic norm. -/
def Radius (M : FrobeniusModule.{v} E) (r : ℝ) : Prop :=
  ∀ x, M.frobeniusEnd.HasEigenvalue x → ‖x‖ = r

theorem Radius.of_equiv {X M : FrobeniusModule.{1} E} {r : ℝ}
    (h : Radius X r) (e : X.Equiv M) : Radius M r :=
  fun x hx ↦ h x (e.symm.hasEigenvalue hx)

section Curves

variable {U C : Scheme} [U.Over (Spec (.of K))] [C.Over (Spec (.of K))]

/-- A single radius per degree, including at the missing points. -/
def Slope (F : WeilSheaf K 2 U) (r : ℝ) : Prop :=
  ∀ x : U.finitePoints, Radius (F.stalk x) (r ^ (U ↘ (Spec (.of K))).degreeOver x.val)

variable [IsCurve (U ↘ (Spec (.of K)))] [GeometricallyConnected (U ↘ (Spec (.of K)))]
  [ConnectedSpace U]
  [IsCurve (C ↘ (Spec (.of K)))] [GeometricallyConnected (C ↘ (Spec (.of K)))]
  [ConnectedSpace C] [IsIntegral C] [SmoothOfRelativeDimension 1 (C ↘ (Spec (.of K)))]
  [Smooth (C ↘ (Spec (.of K)))]

omit [Fact (ringChar K ≠ 2)] [GeometricallyConnected (U ↘ pt)] [ConnectedSpace U] in
private theorem rep_radius {B : WeilGroup (U ↘ pt)}
    (R : (B.isLisseRep 2).FullSubcategory)
    [Simple R] : ∃ u : Eˣ, ∀ (g : B.carrier) (d : ℕ),
      B.deg g = Multiplicative.ofAdd (d : ℤ) →
      ∀ x, Module.End.HasEigenvalue (R.obj.ρ g) x → ‖x‖ = ‖(u : E)‖ ^ d := by
  have := R.property.1
  have := isLisseRep.isIrreducible_of_simple R
  have hb : R.obj.ρ.IsBoundedOn B.deg.ker := by
    intro v φ
    obtain ⟨c, hc⟩ := (isCompact_range (R.property.2.continuous_apply φ v)).isBounded
      |>.exists_norm_le
    refine ⟨c, ?_⟩
    rintro _ ⟨g, hg, rfl⟩
    exact hc _ ⟨⟨g, hg⟩, rfl⟩
  obtain ⟨u, hu⟩ := R.obj.ρ.exists_norm_eq_zpow_of_hasEigenvalue B.deg_surjective hb
  refine ⟨u, fun g d hd x hx ↦ ?_⟩
  rw [hu _ _ hx, hd]
  exact zpow_natCast _ _

private theorem radius_of_embedding {V : Type*} [AddCommGroup V] [Module E V]
    {M : FrobeniusModule.{1} E} {L' : Module.End E V} {r : ℝ}
    (h : ∀ x, L'.HasEigenvalue x → ‖x‖ = r)
    (i : M.carrier →ₗ[E] V) (hi : Function.Injective i)
    (he : ∀ v, i (M.frobenius v) = L' (i v)) :
    Radius M r := by
  intro x hx
  apply h
  obtain ⟨v, hv⟩ := hx.exists_hasEigenvector
  rw [Module.End.hasEigenvector_iff, Module.End.mem_eigenspace_iff] at hv
  apply Module.End.hasEigenvalue_of_hasEigenvector (x := i v)
  rw [Module.End.hasEigenvector_iff, Module.End.mem_eigenspace_iff]
  exact ⟨(he v).symm.trans ((congrArg i hv.1).trans (map_smul i _ _)),
    fun hz ↦ hv.2 (hi (hz.trans (map_zero i).symm))⟩

omit [GeometricallyConnected (U ↘ pt)] [GeometricallyConnected (C ↘ pt)]
  [ConnectedSpace C] [IsIntegral C] [SmoothOfRelativeDimension 1 (C ↘ pt)]
  [Smooth (C ↘ pt)] in
private theorem from_inertia (j : U ⟶ C) [IsOpenImmersion j] [QuasiCompact j] [j.IsOver pt]
    {B : WeilGroup (U ↘ pt)} {B' : WeilGroup (C ↘ pt)} (I : BoundaryDatum j B B')
    (R : (B.isLisseRep 2).FullSubcategory) [Simple R]
    (F : ObjectProperty.FullSubcategory (fun F : WeilSheaf K 2 U ↦ F.IsLisse))
    (hi : ∀ x : U.finitePoints,
      ∃ f : (F.obj.stalk x).carrier ≃ₗ[E] R.obj.V,
        ∀ v, f ((F.obj.stalk x).frobenius v) = R.obj.ρ (B.frobenius x) (f v))
    (ho : ∀ (z : ↥((Set.range j.base)ᶜ)) (x : C.finitePoints), x.val = z.val →
      ∃ f : (((directImage j).obj F.obj).stalk x).carrier ≃ₗ[E]
          I.boundaryStalk 2 R.obj.ρ z,
        ∀ v, (f ((((directImage j).obj F.obj).stalk x).frobenius v) : R.obj.V) =
          R.obj.ρ (I.residueFrobenius z) (f v)) :
    ∃ u : Eˣ, Slope F.obj ‖(u : E)‖ ∧ Slope ((directImage j).obj F.obj) ‖(u : E)‖ := by
  obtain ⟨u, hu⟩ := rep_radius (B := B) R
  have h : Slope F.obj ‖(u : E)‖ := by
    intro x
    obtain ⟨f, he⟩ := hi x
    exact radius_of_embedding (hu _ _ (B.deg_frobenius x)) f.toLinearMap f.injective he
  refine ⟨u, h, fun x ↦ ?_⟩
  by_cases hx : x.val ∈ Set.range j.base
  · obtain ⟨z, hz⟩ := hx
    let y : U.finitePoints := ⟨z, (Scheme.Hom.mem_finitePoints_iff_of_isIso j z).mp
      (hz ▸ x.property)⟩
    obtain ⟨f⟩ := nonempty_equiv_stalk_directImage j F.obj y x hz
    have hd : (U ↘ pt).degreeOver y.val = (C ↘ pt).degreeOver x.val :=
      (degreeOver_eq_of_isOpenImmersion j z).trans (congrArg _ hz)
    rw [← hd]
    exact (h y).of_equiv f.symm
  let z : ↥((Set.range j.base)ᶜ) := ⟨x.val, hx⟩
  obtain ⟨f, he⟩ := ho z x rfl
  let i := (I.boundaryStalk 2 R.obj.ρ z).subtype.comp f.toLinearMap
  exact radius_of_embedding (hu _ _ (I.deg_residueFrobenius z)) i
    (Subtype.val_injective.comp f.injective) he

theorem slope_simple (j : U ⟶ C) [IsOpenImmersion j] [QuasiCompact j] [j.IsOver pt]
    {F : WeilSheaf K 2 U} (hf : F.IsIrreducibleLisse) :
    ∃ u : Eˣ, Slope F ‖(u : E)‖ ∧ Slope ((directImage j).obj F) ‖(u : E)‖ := by
  obtain ⟨s⟩ := (U ↘ pt).nonempty_algebraicClosure_point
  obtain ⟨G, _, _⟩ := exists_isFundamentalGroup s
  obtain ⟨T, _, _⟩ := exists_isFundamentalGroup (s ≫ j)
  obtain ⟨e, hi, ho⟩ :=
    exists_equivalence_isLisse_stalk_directImage_boundaryStalk_eq_invariants
      (l := 2) (sC := s ≫ j) j s G (Iso.refl _) T
  let A : ObjectProperty.FullSubcategory (fun F : WeilSheaf K 2 U ↦ F.IsLisse) := ⟨F, hf.1⟩
  have : Simple A := hf.simple
  have : Simple (e.functor.obj A) := simple_obj e.functor A
  let I := boundaryDatum (p := C ↘ pt) j s G (comp_over j _) (sC := s ≫ j) (Iso.refl _) T
  exact from_inertia j I (e.functor.obj A) A (hi A) (ho A)

end Curves

/-- The same normalization on the open, the affine chart and the point at infinity. -/
structure Normal (D : W) (r : ℝ) : Prop where
  lisse : Slope D.sheaf r
  line : Slope D.directImage r
  infinity : Radius (atInfinity D) r

theorem Slope.pull {U C : Scheme} [U.Over pt] [C.Over pt] (j : U ⟶ C)
    [IsOpenImmersion j] [j.IsOver pt] {F : WeilSheaf K 2 C} {r : ℝ} (h : Slope F r) :
    Slope ((upperStar j).obj F) r := by
  intro x
  let y : C.finitePoints := ⟨j.base x.val, Scheme.Hom.map_mem_finitePoints j x.property⟩
  have hd : (U ↘ pt).degreeOver x.val = (C ↘ pt).degreeOver y.val :=
    degreeOver_eq_of_isOpenImmersion j x.val
  have e := nonempty_equiv_stalk_upperStar j F x y rfl hd
  rw [hd]
  exact (h y).of_equiv e.some.symm

theorem Slope.of_iso {U : Scheme} [U.Over pt] {F G : WeilSheaf K 2 U}
    {r : ℝ} (h : Slope F r) (e : F ≅ G) : Slope G r :=
  fun x ↦ (h x).of_equiv (nonempty_equiv_stalk_of_iso e x).some

theorem exists_normal {D : W} (h : D.sheaf.IsIrreducibleLisse) :
    ∃ u : Eˣ, Normal D ‖(u : E)‖ := by
  let C := ProjectiveLine pt
  let p := C ↘ pt
  let q := D.U ↘ pt
  have : GeometricallyConnected p := GeometricallyConnected.of_geometricallyIrreducible _
  have : ConnectedSpace C := GeometricallyConnected.connectedSpace_of_subsingleton p
  have : IsCurve p :=
    { krullDim_le_one := by
        exact_mod_cast topologicalKrullDim_le_of_smoothOfRelativeDimension p 1 }
  have : IsCurve q :=
    { krullDim_le_one := by
        exact_mod_cast topologicalKrullDim_le_of_smoothOfRelativeDimension q 1 }
  have : Smooth p := SmoothOfRelativeDimension.smooth 1 _
  obtain ⟨u, hu, he⟩ := slope_simple (D.j ≫ chart K) h
  refine ⟨u, hu, ?_, ?_⟩
  · have hA : (directImage (D.j ≫ chart K)).obj D.sheaf =
        (lowerStar (D.j ≫ chart K)).obj D.sheaf := rfl
    have hD : D.directImage = (lowerStar D.j).obj D.sheaf := rfl
    rw [hA] at he
    rw [hD]
    exact (he.pull (chart K)).of_iso (NecklaceTwistedOrigin.restrict D.j (chart K) D.sheaf).some
  have hi := he (infinity K)
  rw [degree_infinity, pow_one] at hi
  exact hi

end

end Paley.Arithmetic.MellinByConference.Curve
