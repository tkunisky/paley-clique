/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.MellinConferenceCorrection
import all Paley.Arithmetic.MellinPhaseAndMixed
import all Paley.Arithmetic.NecklaceLocalFourier
import all Paley.Arithmetic.NecklaceTwistedOrigin
import all Paley.Arithmetic.NecklaceKatzSealing
import all Paley.Arithmetic.MellinModTwoEuler
import all Paley.Arithmetic.FourierGeometricIrred
import WeilConjectures.WeilSheaf.ExtensionByZeroAdjunction
import WeilConjectures.WeilSheaf.StalkExtensionByZero
import Mathlib.Tactic

/-!
Simple punctual sheaves and Fourier obstructions

On a connected smooth curve a simple sheaf cannot have two distinct closed
points in its support if this support is finite.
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

open scoped ProEtale
open Limits

local notation "A" => WeilSheaf K 2 (affineLine K)

section Support

variable {X : Scheme} [X.Over (Spec (.of K))] [LocallyOfFiniteType (X ↘ Spec (.of K))]
  {U : Scheme} [U.Over (Spec (.of K))] (j : U ⟶ X) [IsOpenImmersion j] [QuasiCompact j]
  [j.IsOver (Spec (.of K))]

private lemma counit_nonzero {C D : Type*} [Category* C] [Category* D]
    [HasZeroMorphisms C] [HasZeroMorphisms D] {L₁ : C ⥤ D} {R₁ : D ⥤ C}
    [R₁.PreservesZeroMorphisms] (a : L₁ ⊣ R₁) (G : D) (hn : ¬ IsZero (R₁.obj G)) :
    ∃ f : L₁.obj (R₁.obj G) ⟶ G, f ≠ 0 := by
  refine ⟨a.counit.app G, fun hf ↦ hn ((IsZero.iff_id_eq_zero _).mpr ?_)⟩
  rw [← a.right_triangle_components G, hf, Functor.map_zero, comp_zero]

private def openAdj : extensionByZero (k₀ := K) (l := 2) j ⊣ upperStar j := by
  unfold extensionByZero upperStar
  exact ObjectProperty.liftFullSubcategoryAdjunction
    (ProEtaleWeilSheaf.extensionByZeroUpperStarAdjunction K 2 j) _ _

omit [LocallyOfFiniteType (X ↘ Spec (.of K))] in
private lemma open_map (G : WeilSheaf K 2 X) (hn : ¬ IsZero ((upperStar j).obj G)) :
    ∃ f : (extensionByZero j).obj ((upperStar j).obj G) ⟶ G, f ≠ 0 :=
  counit_nonzero (openAdj j) G hn

theorem support_in_open (G : WeilSheaf K 2 X) [Simple G]
    (hn : ¬ IsZero ((upperStar j).obj G)) {x : X.finitePoints} (hx : x ∈ G.support) :
    x.val ∈ Set.range j := by
  obtain ⟨f, hf⟩ := open_map j G hn
  have := epi_of_ne_zero_to_simple hf
  by_contra hy
  have hs := subsingleton_stalk_extensionByZero j ((upperStar j).obj G) x hy
  have he := surjective_stalkAtMap _ _
    (Scheme.Hom.geometricFiberPointOfFinitePoint_comp_geometricGaloisFrobenius_pow (X ↘ pt) x) f
  have ht : Subsingleton (G.stalk x).carrier := @Function.Surjective.subsingleton _ _ _ hs he
  exact (not_nontrivial _) hx

theorem simple_support (G : WeilSheaf K 2 X) [Simple G] [IsNoetherian X] :
    G.support.Subsingleton := by
  intro x hx y hy
  by_contra hne
  have hx' : IsClosed ({x.val} : Set X) := by
    change x.val ∈ closedPoints X
    rw [← (X ↘ pt).finitePoints_eq_closedPoints]
    exact x.property
  let V : X.Opens := ⟨{x.val}ᶜ, hx'.isOpen_compl⟩
  have hy' : y.val ∈ Set.range V.ι := by
    rw [Scheme.Opens.range_ι]
    exact fun he ↦ hne (Subtype.ext (Eq.symm he))
  have hn : ¬ IsZero ((upperStar V.ι).obj G) := by
    obtain ⟨z, hz⟩ := hy'
    let w : V.toScheme.finitePoints :=
      ⟨z, Scheme.Hom.mem_finitePoints_of_isOpenImmersion V.ι (hz ▸ y.property)⟩
    have he := finrank_stalk_upperStar V.ι G w
    change _ = Module.finrank E (G.stalk (V.ι.mapFinitePoints w)).carrier at he
    rw [show V.ι.mapFinitePoints w = y from Subtype.ext hz] at he
    have : Nontrivial (G.stalk y).carrier := hy
    have hw := Module.finrank_pos_iff.mp (by rw [he]; exact Module.finrank_pos :
      0 < Module.finrank E (((upperStar V.ι).obj G).stalk w).carrier)
    exact fun h ↦ Set.eq_empty_iff_forall_notMem.mp (support_eq_empty_of_isZero h) w hw
  have hh := support_in_open V.ι G hn hx
  rw [Scheme.Opens.range_ι] at hh
  exact hh rfl

end Support

/-- The closed point corresponding to an extension coordinate. -/
def locus {n : ℕ} (x : L n) : (Y).finitePoints :=
  finitePointOfFieldPoint ((AffineSpace.fieldPointsEquiv K _).symm x)

def Supported (z : (Y).finitePoints) (f : ∀ n : ℕ, L n → E) : Prop :=
  ∀ n, n ≠ 0 → ∀ x, locus x ≠ z → f n x = 0

theorem supported_simple (G : A) [Simple G] :
    ∃ z, Supported (K := K) z G.affineLineTraceFunction := by
  have : IsNoetherian Y := isNoetherian_of_locallyOfFiniteType (Y ↘ pt)
  obtain ⟨z, hz⟩ := G.exists_nontrivial_stalk_of_not_isZero (Simple.not_isZero G)
  refine ⟨z, fun n _ x hx ↦ ?_⟩
  have hu : Subsingleton (G.stalk (locus x)).carrier := by
    by_contra! hn
    exact hx (simple_support G hn hz)
  rw [affineLineTraceFunction, traceFunction_eq_trace]
  unfold locus at hu
  exact LinearMap.trace_eq_zero_of_subsingleton _

open WeilComplex in
/-- The obstruction is supported at just one closed point.
This includes closed points of degree greater than one. -/
theorem partner_or_point {ψ : AddChar K E} (hψ : ψ ≠ 1)
    {D : W} (hd : D.sheaf.IsIrreducibleLisse) :
    (∃ P, D.IsFourierPartner ψ P) ∨
      ∃ z, Supported (K := K) z (fun n ↦ FiniteField.fourierTransform ψ (values D n)) := by
  have := D.simple_middleExtension hd
  let P : curvePerverse.FullSubcategory := ⟨(AlgebraicGeometry.fourierTransform ψ).obj
    D.middleExtension, (isCurvePerverse_fourierTransform_obj_iff ψ hψ _).2
      D.isCurvePerverse_middleExtension⟩
  have hs : Simple P := simple_fourierTransform_obj ψ hψ
    ⟨D.middleExtension, D.isCurvePerverse_middleExtension⟩
  rcases (WeilComplex.simple_iff P).mp hs with ⟨G, hg, -, ⟨e⟩⟩ | ⟨B, -, he⟩
  · obtain ⟨z, hz⟩ := supported_simple G
    refine .inr ⟨z, fun n hn x hx ↦ ?_⟩
    have h : (toComplex.obj G).affineLineTraceFunction n x =
        -FiniteField.fourierTransform ψ (D.middleExtension.affineLineTraceFunction n) x :=
      (WeilComplex.traceFunction_congr e.symm n _).trans
        (WeilComplex.traceFunction_fourierTransform ψ D.middleExtension hn x)
    rw [KatzMC.affineLineTraceFunction_middleExtension, FiniteField.fourierTransform_neg,
      neg_neg] at h
    exact (h.symm.trans (WeilComplex.traceFunction_toComplex G n _)).trans (hz _ hn x hx)
  exact .inl ⟨B, he⟩

end

end Paley.Arithmetic.MellinByConference.Curve
