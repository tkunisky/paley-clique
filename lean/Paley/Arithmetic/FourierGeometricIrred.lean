/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.NecklaceMiddleConvStep
public import Paley.Arithmetic.TameRiemannHurwitz
public import WeilConjectures.DeligneLaumon.AffineLine.DegreeOne
import WeilConjectures.DeligneLaumon.AffineLine.ConstantTwist
import WeilConjectures.Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import WeilConjectures.Mathlib.RepresentationTheory.Semisimple
import WeilConjectures.WeilSheaf.LSeries
import WeilConjectures.WeilSheaf.WeilDescentRepresentation

/-!
# Geometric irreducibility and ranks in quadratic middle convolution

A nontrivial constant self-twist detects geometric reducibility of an irreducible
Weil sheaf. Fourier equivalence preserves these twists. A punctual inverse
after the quadratic twist forces rank at most one by a Gauss sum estimate on
all finite extensions. This gives existence in rank at least two. The quadratic
Kummer line itself is a counterexample in rank one.

The Euler characteristic of the initial collision follows by removing square
factors in trace functions. At the dual origin Fourier inversion computes the
correction rank from the Euler characteristic of the output.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

open AlgebraicGeometry CategoryTheory Limits
open scoped ProEtale
open ProEtale WeilSheaf
open Paley.Arithmetic.TameCurveBound Paley.Arithmetic.QuadraticKummer
open Paley.Arithmetic.NecklaceMC

universe u

namespace Paley.Arithmetic.FourierGeom

section Clifford

open Representation

variable {K W V : Type*} [Field K] [Group W] [AddCommGroup V] [Module K V]

/-- Trace-zero endomorphisms of the restriction to the normal subgroup. -/
private def traceless (ρ : Representation K W V) (N : Subgroup W) :
    Submodule K (Module.End K V) where
  carrier := {f | LinearMap.trace K V f = 0 ∧ ∀ g ∈ N, ∀ v, f (ρ g v) = ρ g (f v)}
  zero_mem' := by simp
  add_mem' := by
    rintro f g ⟨hf, h⟩ ⟨hg, h'⟩
    exact ⟨by rw [map_add, hf, hg, add_zero], fun a ha v ↦ by
      rw [LinearMap.add_apply, h a ha, h' a ha, LinearMap.add_apply, map_add]⟩
  smul_mem' := by
    rintro c f ⟨hf, h⟩
    exact ⟨by rw [map_smul, hf, smul_zero], fun a ha v ↦ by
      rw [LinearMap.smul_apply, h a ha, LinearMap.smul_apply, map_smul]⟩

private lemma traceless_stable (ρ : Representation K W V) (N : Subgroup W) [N.Normal]
    (g : W) (f : Module.End K V) (hf : f ∈ traceless ρ N) :
    ρ g * (f * ρ g⁻¹) ∈ traceless ρ N := by
  refine ⟨?_, fun a ha v ↦ ?_⟩
  · rw [LinearMap.trace_mul_comm, mul_assoc, ← map_mul, inv_mul_cancel, map_one, mul_one]
    exact hf.1
  have hc : g⁻¹ * a * g ∈ N := by simpa using ‹N.Normal›.conj_mem a ha g⁻¹
  have he := hf.2 _ hc (ρ g⁻¹ v)
  rw [map_mul, map_mul, mul_apply_eq_comp, ρ.self_inv_apply, mul_apply_eq_comp] at he
  simp only [mul_apply_eq_comp, he, ρ.self_inv_apply]

variable [FiniteDimensional K V]

/-- Clifford's theorem supplies a stable complement. Its projection, minus the
scalar with the same trace, detects any proper nonzero subrepresentation. -/
private lemma irreducible_of_traceless_eq_bot [CharZero K] (ρ : Representation K W V)
    [ρ.IsIrreducible] (N : Subgroup W) [N.Normal] (hz : traceless ρ N = ⊥) :
    Representation.IsIrreducible (ρ.comp N.subtype) := by
  have := (inferInstance : ρ.IsIrreducible).nontrivial
  refine isIrreducible_iff.2 ⟨this, fun U hU ↦ ?_⟩
  let S : Subrepresentation (ρ.comp N.subtype) := ⟨U, fun g v hv ↦ hU g v hv⟩
  obtain ⟨T, hT⟩ := exists_isCompl S
  have h : IsCompl U T.toSubmodule := by
    constructor
    · rw [disjoint_iff]
      exact (Subrepresentation.toSubmodule_inf S T).symm.trans
        (congrArg Subrepresentation.toSubmodule hT.inf_eq_bot)
    · rw [codisjoint_iff]
      exact (Subrepresentation.toSubmodule_sup S T).symm.trans
        (congrArg Subrepresentation.toSubmodule hT.sup_eq_top)
  let P := U.projection T.toSubmodule h
  have hp (a : W) (ha : a ∈ N) (v : V) : P (ρ a v) = ρ a (P v) := by
    obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.mp (show v ∈ U ⊔ T.toSubmodule by
      rw [h.sup_eq_top]; trivial)
    have hx' : ρ a x ∈ U := hU ⟨a, ha⟩ x hx
    have hy' : ρ a y ∈ T.toSubmodule := T.apply_mem_toSubmodule ⟨a, ha⟩ hy
    simp only [P, map_add, Submodule.projection_apply_of_mem_left h hx,
      Submodule.projection_apply_of_mem_left h hx', Submodule.projection_apply_of_mem_right h hy,
      Submodule.projection_apply_of_mem_right h hy', map_zero]
  let c := LinearMap.trace K V P / (Module.finrank K V : K)
  have hd : (Module.finrank K V : K) ≠ 0 := Nat.cast_ne_zero.mpr Module.finrank_pos.ne'
  have hf : P - c • LinearMap.id ∈ traceless ρ N := by
    refine ⟨?_, fun a ha v ↦ ?_⟩
    · rw [map_sub, map_smul, LinearMap.trace_id, smul_eq_mul, div_mul_cancel₀ _ hd, sub_self]
    · simp only [LinearMap.sub_apply, hp a ha, LinearMap.smul_apply, LinearMap.id_apply,
        map_sub, map_smul]
  have he := sub_eq_zero.mp ((Submodule.eq_bot_iff _).mp hz _ hf)
  rw [← Submodule.range_projection h, show U.projection T.toSubmodule h = _ from he]
  by_cases hc : c = 0
  · left
    rw [hc, zero_smul, LinearMap.range_zero]
  · right
    rw [LinearMap.range_smul _ _ hc, LinearMap.range_id]

end Clifford

variable {k₀ : Type u} [Field k₀] [Finite k₀] {l : ℕ} [Fact l.Prime]

section WeilGroup

open Representation

variable {X : Scheme.{u}} [X.Over (Spec (.of k₀))] {B : FrobeniusBasePoint k₀ X}
  {W V : Type*} [Group W] [AddCommGroup V] [Module (PadicAlgCl l) V]
  [FiniteDimensional (PadicAlgCl l) V]

/-- Conjugation by the Frobenius lift on the traceless geometric endomorphisms. -/
private def conjugate (ρ : Representation (PadicAlgCl l) W V) (N : Subgroup W) [N.Normal]
    (g : W) : Module.End (PadicAlgCl l) (traceless ρ N) where
  toFun f := ⟨_, traceless_stable ρ N g f f.property⟩
  map_add' f h := Subtype.ext (by simp only [Submodule.coe_add, add_mul, mul_add])
  map_smul' a f := Subtype.ext (by simp only [Submodule.coe_smul_of_tower, RingHom.id_apply,
    smul_mul_assoc, mul_smul_comm])

/-- An eigenvector gives an isomorphism from a constant twist. The eigenvalue
cannot be one by Schur's lemma and the trace condition. -/
private lemma irreducible_kernel_of_no_twist (d : B.WeilData W)
    (ρ : Representation (PadicAlgCl l) W V) [hρ : ρ.IsIrreducible]
    (ht : ∀ b : (PadicAlgCl l)ˣ, ∀ e : V ≃ₗ[PadicAlgCl l] V,
      (∀ w v, e (ρ.twist (degreeCharacter d.deg b) w v) = ρ w (e v)) → b = 1) :
    Representation.IsIrreducible (ρ.comp d.deg.ker.subtype) := by
  apply irreducible_of_traceless_eq_bot
  by_contra h
  have : Nontrivial (traceless ρ d.deg.ker) := Submodule.nontrivial_iff_ne_bot.mpr h
  obtain ⟨a, ha⟩ := Module.End.exists_eigenvalue (conjugate ρ d.deg.ker d.frobLift)
  obtain ⟨f, hf⟩ := ha.exists_hasEigenvector
  rw [Module.End.hasEigenvector_iff, Module.End.mem_eigenspace_iff] at hf
  let T := f.val
  have hn : T ≠ 0 := fun h₀ ↦ hf.2 (Subtype.ext h₀)
  have hc : ρ d.frobLift * (T * ρ d.frobLift⁻¹) = a • T := congrArg Subtype.val hf.1
  have he (v : V) : ρ d.frobLift (T v) = a • T (ρ d.frobLift v) := by
    have he' := LinearMap.congr_fun hc (ρ d.frobLift v)
    rwa [mul_apply_eq_comp, mul_apply_eq_comp, ρ.inv_self_apply, LinearMap.smul_apply] at he'
  have ha₀ : a ≠ 0 := by
    intro h₀
    apply hn
    ext v
    rw [← ρ.inv_self_apply d.frobLift (T v), he, h₀, zero_smul, map_zero]
    rfl
  let b := Units.mk0 a ha₀
  have hi : ∀ w v, T (ρ.twist (degreeCharacter d.deg b) w v) = ρ w (T v) := by
    apply d.intertwines_of_geometric_frobLift
    · intro u hu v
      rw [twist_apply, degreeCharacter_apply, MonoidHom.mem_ker.mp hu,
        toAdd_one, zpow_zero, Units.val_one, one_smul]
      exact f.property.2 u hu v
    · intro v
      rw [twist_apply, degreeCharacter_apply, d.deg_frobLift, toAdd_ofAdd,
        zpow_one, LinearMap.smul_apply, map_smul, he]
      rfl
  let i : IntertwiningMap (ρ.twist (degreeCharacter d.deg b)) ρ :=
    ⟨T, fun w ↦ LinearMap.ext (hi w)⟩
  have := IsIrreducible.twist (ρ := ρ) (degreeCharacter d.deg b)
  have hb : Function.Bijective T := (IsIrreducible.bijective_or_eq_zero i).resolve_right
    fun h₀ ↦ hn (congrArg IntertwiningMap.toLinearMap h₀)
  have hb₁ := ht b (LinearEquiv.ofBijective T hb) hi
  have ht' : ∀ w, T ∘ₗ ρ w = ρ w ∘ₗ T := by
    intro w
    refine LinearMap.ext fun v ↦ ?_
    simpa only [LinearMap.comp_apply, hb₁, twist_apply, degreeCharacter_apply,
      one_zpow, Units.val_one, one_smul]
      using hi w v
  obtain ⟨c, hc, -⟩ := hρ.existsUnique_eq_smul_id T ht'
  have := hρ.nontrivial
  have htr : LinearMap.trace (PadicAlgCl l) V T = 0 := f.property.1
  rw [hc, map_smul, LinearMap.trace_id, smul_eq_mul] at htr
  have hc₀ := (mul_eq_zero.mp htr).resolve_right (Nat.cast_ne_zero.mpr Module.finrank_pos.ne')
  exact hn (by rw [hc, hc₀, zero_smul])

end WeilGroup

variable [Fact (ringChar k₀ ≠ l)] {D E : LisseOnDenseOpen k₀ l}
  {ψ : AddChar k₀ (PadicAlgCl l)} {ι : PadicAlgCl l →+* ℂ} {w : ℝ}

section Fourier

open FrobeniusBasePoint

private lemma self_twist_eq_one (B : FrobeniusBasePoint k₀ D.U)
    (M : LisseMonodromy l (D.U ↘ Spec (.of k₀)).geometricFiber k₀)
    (hM : M.IsEquivalenceAt B.t) [IsLocallyNoetherian (D.U ↘ Spec (.of k₀)).geometricFiber]
    (hg : D.sheaf.IsGeometricallyIrreducible)
    (b : (PadicAlgCl l)ˣ) (e : D.sheaf.constantTwist b ≅ D.sheaf) : b = 1 := by
  let F := D.sheaf
  let V := LisseMonodromy.StalkSpace B.t (F.toLisse D.lisse)
  have : FiniteDimensional (PadicAlgCl l) V := F.finiteDimensional_stalkObj B.t
  have hir := (hM.isIrreducibleAdicLocalSystem_iff (F.toLisse D.lisse)).mp hg
  let T : Module.End (PadicAlgCl l) V := B.stalkMap e.hom D.lisse.constantTwist D.lisse
  have hinj : Function.Injective T := by
    have hl : B.stalkMap e.inv D.lisse D.lisse.constantTwist ∘ₗ T = LinearMap.id := by
      have h := B.stalkMap_comp e.hom e.inv D.lisse.constantTwist D.lisse D.lisse.constantTwist
      rw [e.hom_inv_id, B.stalkMap_id] at h
      exact h.symm
    exact Function.LeftInverse.injective (g := B.stalkMap e.inv D.lisse D.lisse.constantTwist)
      (fun v ↦ LinearMap.congr_fun hl v)
  obtain ⟨c, hc, -⟩ := hir.existsUnique_eq_smul_id T fun g ↦ LinearMap.ext
    (B.stalkMap_rep M e.hom D.lisse.constantTwist D.lisse g)
  have := hir.nontrivial
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  have h := B.stalkMap_frobStalk M e.hom D.lisse.constantTwist D.lisse v
  have h' : T ((b : PadicAlgCl l) • frobStalk M B F D.lisse v) =
      frobStalk M B F D.lisse (T v) :=
    (congrArg T (frobStalk_constantTwist M B F D.lisse b v).symm).trans h
  have he : T ((b : PadicAlgCl l) • frobStalk M B F D.lisse v) =
      T (frobStalk M B F D.lisse v) := by
    rw [h', hc, LinearMap.smul_apply, LinearMap.id_apply, map_smul]
    rfl
  apply Units.ext
  exact smul_left_injective (PadicAlgCl l)
    ((map_ne_zero_iff _ (frobStalk M B F D.lisse).injective).mpr hv)
    ((hinj he).trans (one_smul _ _).symm)

/-- For an irreducible lisse Weil sheaf, geometric irreducibility is equivalent
to the absence of nontrivial constant self-twists. -/
theorem isGeometricallyIrreducible_iff_no_constantTwist (hD : D.sheaf.IsIrreducibleLisse) :
    D.sheaf.IsGeometricallyIrreducible ↔
      ∀ b : (PadicAlgCl l)ˣ, (D.sheaf.constantTwist b ≅ D.sheaf) → b = 1 := by
  have hs : Smooth (D.U ↘ Spec (.of k₀)) := SmoothOfRelativeDimension.smooth 1 _
  have : Smooth (D.U ↘ Spec (.of k₀)).geometricFiberToAlgebraicClosure :=
    inferInstanceAs (Smooth (Limits.pullback.snd (D.U ↘ Spec (.of k₀))
      (Scheme.specAlgebraicClosure k₀).hom))
  have := LocallyOfFiniteType.isLocallyNoetherian
    (D.U ↘ Spec (.of k₀)).geometricFiberToAlgebraicClosure
  obtain ⟨t, -⟩ :=
    (D.U ↘ Spec (.of k₀)).geometricFiberToAlgebraicClosure.exists_comp_eq_id_of_isAlgClosed
  obtain ⟨M, B, -, hM, -⟩ :=
    exists_lisseMonodromy_isBoundedOn_twist_fundamentalRep_of_smooth (l := l)
      (X := D.U) (K := k₀) t
  refine ⟨self_twist_eq_one B M hM, fun ht ↦ ?_⟩
  have : FiniteDimensional (PadicAlgCl l)
      (LisseMonodromy.StalkSpace B.t (D.sheaf.toLisse hD.1)) :=
    D.sheaf.finiteDimensional_stalkObj B.t
  have := B.weilData.isIrreducible_fundamentalRep M hM hD
  have hi := irreducible_kernel_of_no_twist B.weilData
    (B.weilData.fundamentalRep M D.sheaf hD.1) fun b e he ↦ ht b
      (B.weilData.nonempty_constantTwist_iso_of_linearEquiv M hM hD.1 hD.1 b e he).some
  apply (hM.isIrreducibleAdicLocalSystem_iff (D.sheaf.toLisse hD.1)).mpr
  obtain ⟨hv, hu⟩ := Representation.isIrreducible_iff.mp hi
  refine Representation.isIrreducible_iff.mpr ⟨hv, fun U hU ↦ hu U fun g v h ↦ ?_⟩
  rw [MonoidHom.comp_apply, Subgroup.coe_subtype, B.weilData.fundamentalRep_geometric]
  exact hU _ _ h

private lemma twist_middleExtension (b : (PadicAlgCl l)ˣ)
    (e : D.sheaf.constantTwist b ≅ D.sheaf) :
    Nonempty ((D.constantTwist b).middleExtension ≅ D.middleExtension) := by
  let u := (WeilSheaf.directImage (k₀ := k₀) (l := l) D.j).mapIso e
  exact ⟨toShiftedComplex.mapIso u⟩

private lemma reflect_middleExtension {D' E' : LisseOnDenseOpen k₀ l}
    (hψ : ψ ≠ 1) (hFT : D.IsFourierPartner ψ E) (hFT' : D'.IsFourierPartner ψ E')
    (i : E.middleExtension ≅ E'.middleExtension) :
    Nonempty (D.directImage ≅ D'.directImage) := by
  have := isEquivalence_fourierTransform ψ hψ
  let r : D.middleExtension ≅ D'.middleExtension :=
    (fourierTransform ψ).preimageIso (hFT.some ≪≫ i ≪≫ hFT'.some.symm)
  exact ⟨(toShiftedComplex (X := affineLine k₀) (l := l) (k₀ := k₀)).preimageIso r⟩

private lemma reflect_directImage {U : Scheme.{u}} [U.Over (Spec (.of k₀))]
    (j : U ⟶ affineLine k₀) [IsOpenImmersion j] [QuasiCompact j] [j.IsOver (Spec (.of k₀))]
    (F G : WeilSheaf k₀ l U)
    (e : (directImage j).obj F ≅ (directImage j).obj G) : Nonempty (F ≅ G) := by
  obtain ⟨u⟩ := WeilSheaf.nonempty_upperStar_directImage_iso j F
  obtain ⟨v⟩ := WeilSheaf.nonempty_upperStar_directImage_iso j G
  exact ⟨u.symm ≪≫ (WeilSheaf.upperStar j).mapIso e ≪≫ v⟩

/-- Fourier partners preserve geometric irreducibility without a weight assumption. -/
theorem isGeometricallyIrreducible_fourierPartner (hψ : ψ ≠ 1)
    (hg : D.sheaf.IsGeometricallyIrreducible) (hFT : D.IsFourierPartner ψ E) :
    E.sheaf.IsGeometricallyIrreducible := by
  have hD := isIrreducibleLisse_of_geometricallyIrreducible hg
  have hE := KatzMC.isIrreducibleLisse_fourierPartner hψ hD hFT
  apply (isGeometricallyIrreducible_iff_no_constantTwist hE).mpr
  intro b e
  obtain ⟨i⟩ := twist_middleExtension (D := E) b e
  obtain ⟨j⟩ := reflect_middleExtension hψ (hFT.constantTwist b) hFT i
  exact (isGeometricallyIrreducible_iff_no_constantTwist hD).mp hg b
    (reflect_directImage D.j (D.sheaf.constantTwist b) D.sheaf j).some

end Fourier

section MiddleConvolution

/-- Geometric irreducibility survives restriction to the invertible coordinates. -/
theorem isGeometricallyIrreducible_restrictToGm (hg : D.sheaf.IsGeometricallyIrreducible) :
    D.restrictToGm.sheaf.IsGeometricallyIrreducible := by
  have hs : Smooth (D.U ↘ Spec (.of k₀)) := SmoothOfRelativeDimension.smooth 1 _
  have : Smooth (D.U ↘ Spec (.of k₀)).geometricFiberToAlgebraicClosure :=
    inferInstanceAs (Smooth (Limits.pullback.snd (D.U ↘ Spec (.of k₀))
      (Scheme.specAlgebraicClosure k₀).hom))
  have := IsRegular.of_smooth (D.U ↘ Spec (.of k₀)).geometricFiberToAlgebraicClosure
  have := KatzMC.isDominant_puncturedOpen D
  let i := (KatzMC.puncturedOpen D).ι
  exact IsIrreducibleAdicLocalSystem.adicUpperStar
    (Scheme.Hom.geometricFiberMap i (comp_over i (Spec (.of k₀))))
    (Scheme.Hom.dense_range_geometricFiberMap i i.denseRange) hg

variable [Fact (ringChar k₀ ≠ 2)]

/-- The geometric input for the inverse transform. -/
theorem isGeometricallyIrreducible_kummerTwist_sheaf
    (hg : D.sheaf.IsGeometricallyIrreducible) : D.kummerTwist.sheaf.IsGeometricallyIrreducible :=
  isGeometricallyIrreducible_kummerTwist (KatzMC.puncturedCoordinate D)
    (isGeometricallyIrreducible_restrictToGm hg)

/-- Both versions of the convolution have the same irreducible geometric sheaf. -/
theorem isGeometricallyIrreducible_middleConvolution (hψ : ψ ≠ 1)
    (hg : D.sheaf.IsGeometricallyIrreducible) (h : KatzMC.IsMiddleConvolutionPartner ψ D E) :
    E.sheaf.IsGeometricallyIrreducible ∧
      (KatzMC.normalize E).sheaf.IsGeometricallyIrreducible := by
  obtain ⟨P, hp, he⟩ := h
  have hP := isGeometricallyIrreducible_fourierPartner hψ hg hp
  have hE := isGeometricallyIrreducible_fourierPartner (inv_ne_one.mpr hψ)
    (isGeometricallyIrreducible_kummerTwist_sheaf hP) he
  exact ⟨hE, hE⟩

/-- The first nonexceptionality test constructs the intermediate partner.
For the second transform it suffices to test the twisted sheaf for exceptionality. -/
theorem exists_middleConvolution_of_isFourierNonexceptional (hψ : ψ ≠ 1)
    (hg : D.sheaf.IsGeometricallyIrreducible) (hne : D.IsFourierNonexceptional ψ)
    (hw : D.sheaf.IsPunctuallyPureOfWeight ι w) :
    ∃ P : LisseOnDenseOpen k₀ l, D.IsFourierPartner ψ P ∧
      P.sheaf.IsGeometricallyIrreducible ∧ P.sheaf.IsPunctuallyPureOfWeight ι (w + 1) ∧
      P.kummerTwist.sheaf.IsGeometricallyIrreducible ∧
      P.kummerTwist.sheaf.IsPunctuallyPureOfWeight ι (w + 1) ∧
      (P.kummerTwist.IsFourierNonexceptional ψ⁻¹ →
        ∃ E : LisseOnDenseOpen k₀ l, P.kummerTwist.IsFourierPartner ψ⁻¹ E ∧
          KatzMC.IsMiddleConvolutionPartner ψ D E ∧ E.sheaf.IsGeometricallyIrreducible ∧
          E.sheaf.IsPunctuallyPureOfWeight ι (w + 2) ∧
          (KatzMC.normalize E).sheaf.IsGeometricallyIrreducible ∧
          (KatzMC.normalize E).sheaf.IsPunctuallyPureOfWeight ι w) := by
  obtain ⟨P, hp, -, hwP, -, ht, h⟩ :=
    KatzMC.exists_middleConvolution_pure_of_isFourierNonexceptional hψ
      (isIrreducibleLisse_of_geometricallyIrreducible hg) hg hne hw
  have hP := isGeometricallyIrreducible_fourierPartner hψ hg hp
  have hT := isGeometricallyIrreducible_kummerTwist_sheaf hP
  refine ⟨P, hp, hP, hwP, hT, ht, fun hne' ↦ ?_⟩
  obtain ⟨E, he, hmc, -, hwE, -, hwN⟩ := h hT hne'
  obtain ⟨hE, hN⟩ := isGeometricallyIrreducible_middleConvolution hψ hg hmc
  exact ⟨E, he, hmc, hE, hwE, hN, hwN⟩

end MiddleConvolution

section Fibers

/-- Frobenius identifies the stalk at the origin with the first compactly
supported cohomology of the input direct image. -/
theorem finrank_stalk_fourierPartner_origin (hFT : D.IsFourierPartner ψ E) :
    Module.finrank (PadicAlgCl l) (E.directImage.stalk (affineLine.origin k₀)).carrier =
      Module.finrank (PadicAlgCl l) (D.directImage.compactlySupportedCohomology 1).carrier :=
  (D.nonempty_equiv_stalk_origin_of_isFourierPartner ψ E hFT).1.some.toLinearEquiv.finrank_eq.symm

private lemma single_degree_euler (G : WeilSheaf k₀ l (affineLine k₀))
    (h : ∀ i : ℤ, i ≠ 1 → Subsingleton (G.compactlySupportedCohomology i).carrier) :
    compactlySupportedEulerChar G =
      -(Module.finrank (PadicAlgCl l) (G.compactlySupportedCohomology 1).carrier : ℤ) := by
  rw [compactlySupportedEulerChar, finsum_eq_single _ 1]
  · simp
  intro i hi
  have := h i hi
  rw [Module.finrank_zero_of_subsingleton, Nat.cast_zero, mul_zero]

/-- The existence of the partner forces vanishing in every degree other than one. -/
theorem eulerChar_directImage_fourierPartner (hFT : D.IsFourierPartner ψ E) :
    compactlySupportedEulerChar D.directImage =
      -(Module.finrank (PadicAlgCl l)
        (E.directImage.stalk (affineLine.origin k₀)).carrier : ℤ) := by
  rw [finrank_stalk_fourierPartner_origin hFT]
  apply single_degree_euler
  intro i hi
  have : SmoothOfRelativeDimension 1 (affineLine k₀ ↘ Spec (.of k₀)) := by
    simpa using AffineSpace.smoothOfRelativeDimension_over PUnit.{u + 1} (Spec (.of k₀))
  have : GeometricallyConnected (affineLine k₀ ↘ Spec (.of k₀)) :=
    GeometricallyConnected.of_geometricallyIrreducible _
  by_cases h₀ : i = 0
  · subst i
    exact subsingleton_compactlySupportedCohomology_directImage_zero D.j D.sheaf D.lisse
  by_cases h₂ : i = 2
  · subst i
    exact (D.nonempty_equiv_stalk_origin_of_isFourierPartner ψ E hFT).2
  exact subsingleton_compactlySupportedCohomology_directImage D.j D.sheaf D.lisse (by omega)

private lemma fiber_equiv (D : LisseOnDenseOpen k₀ l) (ψ : AddChar k₀ (PadicAlgCl l))
    (a : k₀) (r i : ℤ) (hi : r + 2 = i) :
    Nonempty ((((WeilComplex.homologySheaf r).obj
      ((fourierTransform ψ).obj D.middleExtension)).stalk (affineLine.rationalPoint k₀ a)).Equiv
        (((artinSchreier ψ a).tensorObj D.directImage
          (isLisse_artinSchreier ψ a)).compactlySupportedCohomology i)) := by
  let L := artinSchreier ψ a
  let hL := isLisse_artinSchreier ψ a
  let T := WeilComplex.tensorLisse L hL
  let e : T.obj D.middleExtension ≅ (toComplex.obj (L.tensorObj D.directImage hL))⟦(1 : ℤ)⟧ :=
    (T.commShiftIso (1 : ℤ)).app (toComplex.obj D.directImage) ≪≫
      (shiftFunctor _ (1 : ℤ)).mapIso (WeilComplex.tensorLisseObjToComplexIso L hL D.directImage)
  obtain ⟨f⟩ := nonempty_equiv_stalk_homologySheaf_fourierTransform_rationalPoint ψ
    D.middleExtension a r
  exact ⟨f.trans ((WeilComplex.compactlySupportedCohomologyEquivOfIso e (r + 1)).trans
    (WeilComplex.compactlySupportedCohomologyShiftEquiv _ 1 (r + 1) i (by omega)))⟩

/-- The signed Euler formula at any rational frequency, including singular ones. -/
theorem eulerChar_tensor_artinSchreier_fourierPartner (hFT : D.IsFourierPartner ψ E) (a : k₀) :
    compactlySupportedEulerChar
        ((artinSchreier ψ a).tensorObj D.directImage (isLisse_artinSchreier ψ a)) =
      -(Module.finrank (PadicAlgCl l)
        (E.directImage.stalk (affineLine.rationalPoint k₀ a)).carrier : ℤ) := by
  have hv (i : ℤ) (hi : i ≠ 1) := by
    have hz : IsZero ((WeilComplex.homologySheaf (i - 2)).obj
        ((fourierTransform ψ).obj D.middleExtension)) :=
      (isZero_homologySheaf_shift_toComplex E.directImage (n := 1) (a := i - 2)
        (by omega)).of_iso ((WeilComplex.homologySheaf (i - 2)).mapIso hFT.some)
    have := subsingleton_stalk_of_isZero hz (affineLine.rationalPoint k₀ a)
    exact (fiber_equiv D ψ a (i - 2) i (by omega)).some.symm.toLinearEquiv.toEquiv.subsingleton
  obtain ⟨e⟩ := nonempty_equiv_stalk_of_iso ((WeilComplex.homologySheaf (-1)).mapIso hFT.some ≪≫
    E.directImage.homologySheafShiftToComplexIso 1) (affineLine.rationalPoint k₀ a)
  rw [single_degree_euler _ hv, ← e.toLinearEquiv.finrank_eq,
    (fiber_equiv D ψ a (-1) 1 (by norm_num)).some.toLinearEquiv.finrank_eq]

/-- On the partner's lisse locus this computes the generic rank. -/
theorem finrank_stalk_fourierPartner (hFT : D.IsFourierPartner ψ E)
    (a : k₀) (z : E.U.finitePoints) (hz : E.j.base z.val = (affineLine.rationalPoint k₀ a).val) :
    (Module.finrank (PadicAlgCl l) (E.sheaf.stalk z).carrier : ℤ) =
      -compactlySupportedEulerChar
        ((artinSchreier ψ a).tensorObj D.directImage (isLisse_artinSchreier ψ a)) := by
  obtain ⟨e⟩ := nonempty_equiv_stalk_directImage E.j E.sheaf z (affineLine.rationalPoint k₀ a) hz
  rw [eulerChar_tensor_artinSchreier_fourierPartner hFT a, neg_neg]
  exact congrArg Nat.cast e.toLinearEquiv.finrank_eq.symm

/-- Fourier inversion, with the Tate twist presented as a constant twist. -/
theorem isFourierPartner_inverse (hψ : ψ ≠ 1) (hFT : D.IsFourierPartner ψ E) :
    E.IsFourierPartner ψ⁻¹ (D.constantTwist (cyclotomicUnit k₀ l ^ (-1 : ℤ))) := by
  obtain ⟨e⟩ := nonempty_fourierTransform_comp_fourierTransform_inv_iso ψ hψ
  let b := cyclotomicUnit k₀ l ^ (-1 : ℤ)
  let Q := WeilComplex.objectProperty k₀ l (affineLine k₀)
  let j : (WeilComplex.tateTwist k₀ l (affineLine k₀) (-1)).obj D.middleExtension ≅
      (D.constantTwist b).middleExtension := Q.fullyFaithfulι.preimageIso
        (((WeilComplex.tateTwistCompιIso (-1)).app D.middleExtension) ≪≫
          (D.middleExtensionConstantTwistObjIso b).symm)
  exact ⟨(fourierTransform ψ⁻¹).mapIso hFT.some.symm ≪≫ e.app D.middleExtension ≪≫ j⟩

private lemma rank_twist (D : LisseOnDenseOpen k₀ l) (b : (PadicAlgCl l)ˣ)
    (x : (affineLine k₀).finitePoints) :
    Module.finrank (PadicAlgCl l) ((D.constantTwist b).directImage.stalk x).carrier =
      Module.finrank (PadicAlgCl l) (D.directImage.stalk x).carrier := by
  obtain ⟨e⟩ := nonempty_equiv_stalk_of_iso (directImageConstantTwistIso D.j D.sheaf b) x
  obtain ⟨e'⟩ := D.directImage.nonempty_equiv_stalk_constantTwist b x
  exact e.toLinearEquiv.finrank_eq.trans e'.toLinearEquiv.finrank_eq

/-- The input stalk at zero also determines the Euler characteristic of the partner. -/
theorem eulerChar_directImage_inverse (hψ : ψ ≠ 1) (hFT : D.IsFourierPartner ψ E) :
    compactlySupportedEulerChar E.directImage =
      -(Module.finrank (PadicAlgCl l)
        (D.directImage.stalk (affineLine.origin k₀)).carrier : ℤ) := by
  rw [eulerChar_directImage_fourierPartner (isFourierPartner_inverse hψ hFT), rank_twist]

private lemma euler_gm (F : WeilSheaf k₀ l (affineLine k₀)) :
    compactlySupportedEulerChar F =
      compactlySupportedEulerChar ((WeilSheaf.upperStar (gmOpen k₀).ι).obj F) +
        (rationalStalkRank F 0 : ℤ) := by
  have hi : Set.range (affineLineSection k₀ 0) = (Set.range (gmOpen k₀).ι)ᶜ := by
    rw [range_affineLineSection, Scheme.Opens.range_ι]
    simp [gmOpen, puncturedAffineLineOpen, puncturePolynomial]
  rw [compactlySupportedEulerChar_openClosed (gmOpen k₀).ι (affineLineSection k₀ 0) hi F,
    compactlySupportedEulerChar_spec]
  rfl

/-- The two origin ranks split the negative Euler characteristic of the
restriction to the multiplicative group. -/
theorem origin_ranks_sum (hFT : D.IsFourierPartner ψ E) :
    (rationalStalkRank D.directImage 0 : ℤ) +
      Module.finrank (PadicAlgCl l) (E.directImage.stalk (affineLine.origin k₀)).carrier =
        -compactlySupportedEulerChar ((WeilSheaf.upperStar (gmOpen k₀).ι).obj D.directImage) := by
  have h := euler_gm D.directImage
  rw [eulerChar_directImage_fourierPartner hFT] at h
  omega

end Fibers

section Traces

open Polynomial

/-- The positive power sums of nonzero eigenvalues also determine the zeroth
power sum. Interpolate on their union, keeping zero outside the support. -/
private lemma card_eq_of_power_sums {K : Type*} [Field K] [CharZero K]
    (S T : Multiset K) (hs : 0 ∉ S) (ht : 0 ∉ T)
    (h : ∀ n : ℕ, n ≠ 0 → (S.map (· ^ n)).sum = (T.map (· ^ n)).sum) :
    S.card = T.card := by
  classical
  have he (p : K[X]) :
      (S.map fun z ↦ p.eval z - p.eval 0).sum = (T.map fun z ↦ p.eval z - p.eval 0).sum := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      simp only [eval_add, add_sub_add_comm, Multiset.sum_map_add, hp, hq]
    | monomial n c =>
      by_cases hn : n = 0
      · simp [hn]
      simp only [eval_monomial, zero_pow hn, mul_zero, sub_zero, Multiset.sum_map_mul_left, h n hn]
  let p : K[X] := ∏ z ∈ (S + T).toFinset, (X - C z)
  have h₀ : p.eval 0 ≠ 0 := by
    simp only [p, eval_prod, eval_sub, eval_X, eval_C, zero_sub]
    apply Finset.prod_ne_zero_iff.mpr
    intro z hz
    exact neg_ne_zero.mpr (by rintro rfl; simp [hs, ht] at hz)
  have hz (U : Multiset K) (hu : U ≤ S + T) :
      (U.map fun z ↦ p.eval z - p.eval 0).sum = (U.card : K) * (-p.eval 0) := by
    have hmap : (U.map fun z ↦ p.eval z - p.eval 0) = U.map (fun _ ↦ -p.eval 0) := by
      apply Multiset.map_congr rfl
      intro z hzu
      have hm := Multiset.mem_toFinset.mpr (Multiset.mem_of_le hu hzu)
      have hp : p.eval z = 0 := by
        simp only [p, eval_prod, eval_sub, eval_X, eval_C]
        exact Finset.prod_eq_zero hm (sub_self z)
      rw [hp, zero_sub]
    rw [hmap, Multiset.map_const', Multiset.sum_replicate, nsmul_eq_mul]
  have hh := he p
  rw [hz S (Multiset.le_add_right _ _), hz T (Multiset.le_add_left _ _)] at hh
  exact Nat.cast_injective (R := K) (mul_right_cancel₀ (neg_ne_zero.mpr h₀) hh)

end Traces

section Quadratic

open QuadraticGauss

variable {S : Finset k₀}

omit [Field k₀] [Finite k₀] [Fact (ringChar k₀ ≠ l)] in
/-- Reduce multiplicities modulo two, uniformly over extension fields. -/
private lemma reduce_factors (R : Multiset k₀) (hr : ∀ a ∈ R, a ∈ S) :
    ∃ T : Finset k₀, T ⊆ S ∧ ∀ f : k₀ → PadicAlgCl l,
      (∀ a ∈ S, f a ^ 2 = 1) → (R.map f).prod = ∏ a ∈ T, f a := by
  classical
  induction R using Multiset.induction_on with
  | empty => exact ⟨∅, Finset.empty_subset _, by simp⟩
  | cons a R ih =>
    have ha := hr a (Multiset.mem_cons_self _ _)
    obtain ⟨T, ht, he⟩ := ih fun b hb ↦ hr b (Multiset.mem_cons_of_mem hb)
    by_cases h : a ∈ T
    · refine ⟨T.erase a, (Finset.erase_subset _ _).trans ht, fun f hf ↦ ?_⟩
      rw [Multiset.map_cons, Multiset.prod_cons, he f hf, ← Finset.mul_prod_erase T f h,
        ← mul_assoc, ← pow_two, hf a ha, one_mul]
    · refine ⟨insert a T, Finset.insert_subset ha ht, fun f hf ↦ ?_⟩
      rw [Multiset.map_cons, Multiset.prod_cons, he f hf, Finset.prod_insert h]

variable [Fact (ringChar k₀ ≠ 2)]

private lemma euler_mask (T : Finset k₀) (hT : T ⊆ S) :
    compactlySupportedEulerChar (maskKummerOnPunctured k₀ l S T hT) = 1 - (S.card : ℤ) := by
  classical
  rcases T.eq_empty_or_nonempty with h | h
  · subst T
    rw [← compactlySupportedEulerChar_adicConstant_puncturedAffineLine k₀ l S]
    refine TameRH.eulerChar_galois_congr _ _ (RingEquiv.refl _) fun n hn x ↦ ?_
    rw [RingEquiv.refl_apply]
    have : Finite (FiniteField.galoisExtension k₀ n) := Module.finite_of_finite k₀
    let := Fintype.ofFinite (FiniteField.galoisExtension k₀ n)
    rw [traceFunction_maskKummerOnPunctured_extension _ _ _ _ _ hn, Finset.prod_empty,
      traceFunction_adicConstant]
  exact TameEulerChar.eulerChar_maskKummer k₀ l S T hT h

local notation "Lₙ" n => FiniteField.galoisExtension k₀ n

private lemma euler_factors {F : WeilSheaf k₀ l (puncturedAffineLine k₀ S)}
    (R : Multiset k₀) (hr : ∀ a ∈ R, a ∈ S) (b : (PadicAlgCl l)ˣ)
    (h : ∀ (n : ℕ), n ≠ 0 → ∀ [Fintype (Lₙ n)] [DecidableEq (Lₙ n)], ∀ x,
      F.traceFunction n x = (b : PadicAlgCl l) ^ n *
        (R.map fun a ↦ (quadraticChar (Lₙ n)
          ((puncturedAffineLinePointsEquiv k₀ S _ x).val - algebraMap k₀ _ a) :
            PadicAlgCl l)).prod) :
    compactlySupportedEulerChar F = 1 - (S.card : ℤ) := by
  classical
  obtain ⟨T, hT, he⟩ := reduce_factors (l := l) R hr
  let M := maskKummerOnPunctured k₀ l S T hT
  refine (TameRH.eulerChar_galois_congr F (M.constantTwist b) (RingEquiv.refl _) ?_).trans
      ((TameEulerChar.eulerChar_constantTwist M b).trans (euler_mask T hT))
  intro n hn x
  have : Finite (Lₙ n) := Module.finite_of_finite k₀
  let := Fintype.ofFinite (Lₙ n)
  rw [RingEquiv.refl_apply, h n hn x, traceFunction_constantTwist,
    traceFunction_maskKummerOnPunctured_extension _ _ _ _ _ hn]
  apply congrArg (_ * ·)
  refine he _ fun a ha ↦ ?_
  rw [← Int.cast_pow, quadraticChar_sq_one
    (sub_ne_zero.mpr ((puncturedAffineLinePointsEquiv k₀ S _ x).property a ha)), Int.cast_one]

variable [Fintype k₀] [DecidableEq k₀] {B Z : Finset k₀} {x y : k₀}

omit [DecidableEq k₀] in
/-- Stage zero with an arbitrary presentation of the initial sheaf. Even if
the two shifts cancel, repeated factors contribute no Euler correction. -/
theorem eulerChar_collisionTwist_initial {F : WeilSheaf k₀ l (puncturedAffineLine k₀ S)}
    (hZ : Z ⊆ S) (hx : x ∈ S) (hy : y ∈ S) (e : shiftKummerOnPunctured k₀ l S y hy ≅ F) :
    compactlySupportedEulerChar (collisionTwist S Z hZ x hx F) = 1 - (S.card : ℤ) := by
  refine euler_factors (x ::ₘ y ::ₘ Z.val) ?_ 1 ?_
  · intro a ha
    simp only [Multiset.mem_cons, Finset.mem_val] at ha
    rcases ha with rfl | rfl | h
    · exact hx
    · exact hy
    · exact hZ h
  intro n hn _ _ pt
  unfold collisionTwist maskTwistOnPunctured
  rw [KatzMC.traceFunction_kummerTwist, KatzMC.traceFunction_kummerTwist,
    ← traceFunction_eq_of_iso e]
  change (shiftKummerOnPunctured k₀ l S x hx).traceFunction _ pt *
    ((maskKummerOnPunctured k₀ l S Z hZ).traceFunction _ pt * _) = _
  rw [traceFunction_shiftKummerOnPunctured_extension _ _ _ _ _ hn,
    traceFunction_maskKummerOnPunctured_extension _ _ _ _ _ hn,
    traceFunction_shiftKummerOnPunctured_extension _ _ _ _ _ hn,
    Units.val_one, one_pow, one_mul, Multiset.map_cons, Multiset.prod_cons, Multiset.map_cons,
    Multiset.prod_cons, mul_comm (∏ _ ∈ Z, _)]
  rfl

/-- The initial collision formula for the necklace on the common punctured line. -/
theorem eulerChar_collisionTwist_shiftKummer (hy : y ∉ B) (hZ : Z ⊆ insert y B)
    (hx : x ∈ insert y B) :
    compactlySupportedEulerChar (collisionTwist _ Z hZ x hx
      (shiftKummerOnPunctured k₀ l (insert y B) y (Finset.mem_insert_self _ _))) =
        -(B.card : ℤ) := by
  rw [eulerChar_collisionTwist_initial hZ hx (Finset.mem_insert_self y B) (Iso.refl _),
    Finset.card_insert_of_notMem hy]
  omega

end Quadratic

section Polynomials

open Polynomial

variable {S : Finset k₀} {P : k₀[X]}

omit [Finite k₀] in
private lemma polynomial_nonzero (h : puncturedAffineLineOpen k₀ S ≤ polyOpen P)
    {K : Type u} [Field K] [Algebra k₀ K] (t : K) (ht : ∀ a ∈ S, t ≠ algebraMap k₀ K a) :
    aeval t P ≠ 0 := by
  let x := (puncturedAffineLinePointsEquiv k₀ S K).symm ⟨t, ht⟩
  have hx : QuadraticKummer.lineValue (puncturedAffineLineOpen k₀ S) x = t :=
    congrArg Subtype.val ((puncturedAffineLinePointsEquiv k₀ S K).apply_symm_apply ⟨t, ht⟩)
  have he := gmOfUnitPoly_value _ _ (isUnit_polySection _ _ h) x
  rw [← hx]
  exact ne_of_eq_of_ne he.symm (Units.ne_zero _)

omit [Finite k₀] in
private lemma polynomial_factors (h : puncturedAffineLineOpen k₀ S ≤ polyOpen P) :
    P ≠ 0 ∧ P.Splits ∧ ∀ a ∈ P.roots, a ∈ S := by
  let K := AlgebraicClosure k₀
  obtain ⟨t, ht⟩ := (S.finite_toSet.image (algebraMap k₀ K)).exists_notMem
  have ht' := polynomial_nonzero h t (fun s hs he ↦ ht ⟨s, hs, he.symm⟩)
  refine ⟨fun hp ↦ ht' (by rw [hp, map_zero]), ?_, ?_⟩
  · refine Splits.of_splits_map (algebraMap k₀ K) (IsAlgClosed.splits _) fun a ha ↦ ?_
    by_contra hn
    apply polynomial_nonzero h a (fun z _ hz ↦ hn ⟨z, hz.symm⟩)
    rw [← eval_map_algebraMap]
    exact isRoot_of_mem_roots ha
  · intro a ha
    by_contra hn
    apply polynomial_nonzero h a (fun z hz he ↦ hn ((show a = z from he).symm ▸ hz))
    simpa only [coe_aeval_eq_eval] using (show P.eval a = 0 from isRoot_of_mem_roots ha)

private lemma quadratic_scalar {K L : Type u} [Field K] [Field L] [Fintype K] [Fintype L]
    [DecidableEq K] [DecidableEq L] [Algebra K L] (hk : ringChar K ≠ 2) (a : K) :
    quadraticChar L (algebraMap K L a) = quadraticChar K a ^ Module.finrank K L := by
  have hL : ringChar L ≠ 2 := (Algebra.ringChar_eq K L) ▸ hk
  rw [← map_pow, ← Algebra.norm_algebraMap (S := L)]
  symm
  apply (quadraticChar_isQuadratic K).eq_of_eq_coe (quadraticChar_isQuadratic L) hL
  rw [← map_intCast (algebraMap K L), quadraticChar_eq_pow_of_char_ne_two' hk,
    quadraticChar_eq_pow_of_char_ne_two' hL, map_pow, FiniteField.algebraMap_norm_eq_pow,
    Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← pow_mul]
  have hd : Fintype.card K - 1 ∣ Fintype.card L - 1 := by
    rw [Module.card_eq_pow_finrank (K := K) (V := L)]
    exact Nat.sub_one_dvd_pow_sub_one _ _
  congr 1
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
  rw [mul_left_comm, Nat.two_mul_odd_div_two (FiniteField.odd_card_of_char_ne_two hk),
    Nat.div_mul_cancel hd, Nat.two_mul_odd_div_two (FiniteField.odd_card_of_char_ne_two hL)]

variable [Fact (ringChar k₀ ≠ 2)]

/-- Every polynomial invertible on the punctured line gives a quadratic Kummer
sheaf of Euler characteristic one minus the number of punctures. This includes
constants, squares, repeated roots and punctures outside the zero locus. -/
theorem eulerChar_quadraticKummerPullback_puncturedAffineLine (l : ℕ) [Fact l.Prime]
    [Fact (ringChar k₀ ≠ l)] (h : puncturedAffineLineOpen k₀ S ≤ polyOpen P) :
    compactlySupportedEulerChar (show WeilSheaf k₀ l (puncturedAffineLine k₀ S) from
      quadraticKummerPoly (puncturedAffineLineOpen k₀ S) P l h) = 1 - (S.card : ℤ) := by
  classical
  let := Fintype.ofFinite k₀
  obtain ⟨hp, hs, hr⟩ := polynomial_factors h
  have hn : (quadraticChar k₀ P.leadingCoeff : PadicAlgCl l) ≠ 0 := by
    rcases quadraticChar_dichotomy (leadingCoeff_ne_zero.mpr hp) with h | h <;> simp [h]
  let F : WeilSheaf k₀ l (puncturedAffineLine k₀ S) :=
    quadraticKummerPoly (puncturedAffineLineOpen k₀ S) P l h
  refine euler_factors (F := F) P.roots hr (Units.mk0 _ hn) ?_
  intro n hn' _ _ x
  let L := FiniteField.galoisExtension k₀ n
  let t := (puncturedAffineLinePointsEquiv k₀ S L x).val
  have he : aeval t P = algebraMap k₀ L P.leadingCoeff *
      (P.roots.map fun a ↦ t - algebraMap k₀ L a).prod := by
    rw [← eval_map_algebraMap, (hs.map _).eval_eq_prod_roots, leadingCoeff_map,
      hs.roots_map, Multiset.map_map]
    rfl
  have ht : F.traceFunction n x = (quadraticChar L (aeval t P) : PadicAlgCl l) :=
    traceFunction_quadraticKummerPoly _ _ _ hn' h x
  rw [ht, he, map_mul, quadratic_scalar Fact.out, FiniteField.finrank_galoisExtension _ _ hn',
    map_multiset_prod, Int.cast_mul, Int.cast_pow, Int.cast_multiset_prod, Units.val_mk0]
  simp only [Multiset.map_map, Function.comp_def]
  rfl

end Polynomials

section Boundary

private lemma complement_gm (k₀ : Type u) [Field k₀] [Finite k₀] :
    (gmOpen k₀ : Set (affineLine k₀))ᶜ = {(affineLine.origin k₀).val} := by
  have hopen : gmOpen k₀ = puncturedAffineLineOpen k₀ {0} := by
    simp [gmOpen, puncturedAffineLineOpen, puncturePolynomial]
  rw [hopen, ← range_affineLineSection]
  have hv : (fun _ ↦ (Scheme.ΓSpecIso (.of k₀)).inv.hom 0 :
      PUnit.{u + 1} → Γ(Spec (CommRingCat.of k₀), ⊤)) = 0 := funext fun _ ↦ map_zero _
  rw [affineLineSection, hv]
  apply Set.range_eq_singleton
  intro x
  rw [Subsingleton.elim x (IsLocalRing.closedPoint k₀)]
  rfl

/-- If the chosen presentation includes the punctured dual line, its only
possible correction point over any finite extension is the origin. -/
theorem boundaryPoints_eq_singleton_origin
    (h : (gmOpen k₀ : Set _) ⊆ Set.range D.j.base) :
    KatzMC.boundaryPoints D = {affineLine.origin k₀} := by
  ext x
  change x.val ∈ (Set.range D.j.base ∩ (gmOpen k₀ : Set _))ᶜ ↔ _
  rw [Set.inter_eq_self_of_subset_right h, complement_gm]
  exact Subtype.ext_iff.symm

private lemma boundary_rank_zero (D : LisseOnDenseOpen k₀ l)
    (x : (affineLine k₀).finitePoints) (hx : x.val ∈ Set.range D.j.base) :
    Module.finrank (PadicAlgCl l) (D.boundarySheaf.stalk x).carrier = 0 := by
  obtain ⟨u, hu⟩ := hx
  let a : D.U.finitePoints :=
    ⟨u, (Scheme.Hom.mem_finitePoints_iff_of_isIso D.j u).mp (hu ▸ x.property)⟩
  have := subsingleton_stalk_of_isZero D.isZero_upperStar_boundarySheaf a
  have he := finrank_stalk_upperStar D.j D.boundarySheaf a
  rw [show (⟨D.j.base a.val, Scheme.Hom.map_mem_finitePoints D.j a.property⟩ :
    (affineLine k₀).finitePoints) = x from Subtype.ext hu] at he
  exact he.symm.trans Module.finrank_zero_of_subsingleton

/-- At an omitted point the boundary stalk has the whole direct image rank. -/
theorem finrank_stalk_boundarySheaf_of_notMem (D : LisseOnDenseOpen k₀ l)
    (x : (affineLine k₀).finitePoints) (hx : x.val ∉ Set.range D.j.base) :
    Module.finrank (PadicAlgCl l) (D.boundarySheaf.stalk x).carrier =
      Module.finrank (PadicAlgCl l) (D.directImage.stalk x).carrier := by
  let s := (affineLine k₀ ↘ Spec (.of k₀)).geometricFiberPointOfFinitePoint x
  have he := stalkRank_add (fun _ : Fin 1 ↦ s) ((extensionByZeroToDirectImage D.j).app D.sheaf)
  simp only [stalkRank, Finset.univ_unique, Finset.sum_singleton] at he
  change Module.finrank (PadicAlgCl l) (D.directImage.stalk x).carrier =
    Module.finrank (PadicAlgCl l) (D.extensionByZero.stalk x).carrier +
      Module.finrank (PadicAlgCl l) (D.boundarySheaf.stalk x).carrier at he
  have : Subsingleton (D.extensionByZero.stalk x).carrier :=
    subsingleton_stalk_extensionByZero D.j D.sheaf x hx
  have hz : Module.finrank (PadicAlgCl l) (D.extensionByZero.stalk x).carrier = 0 :=
    Module.finrank_zero_of_subsingleton
  rwa [hz, zero_add, eq_comm] at he

variable [Fintype k₀] [DecidableEq k₀]

omit [DecidableEq k₀] [Finite k₀] in
private lemma linePoint_mem_gm_iff (t : k₀) : (linePoint t).val ∈ gmOpen k₀ ↔ t ≠ 0 := by
  let L := FiniteField.galoisExtension k₀ 1
  let y := (AffineSpace.fieldPointsEquiv k₀ L).symm (algebraMap k₀ L t)
  have hopen : gmOpen k₀ = puncturedAffineLineOpen k₀ {0} := by
    simp [gmOpen, puncturedAffineLineOpen, puncturePolynomial]
  change y.val (IsLocalRing.closedPoint L) ∈ gmOpen k₀ ↔ _
  rw [hopen, Subsingleton.elim (IsLocalRing.closedPoint L) (default : Spec (.of L))]
  refine (mem_puncturedAffineLineOpen_iff k₀ {0} L y).trans ?_
  simp [y, (algebraMap k₀ L).injective.eq_iff]

variable [Fact (ringChar k₀ ≠ 2)]

omit [DecidableEq k₀] in
/-- The untwisted boundary term at zero is multiplied by the zero character
value. Thus just the twisted stalk, with coefficient one, remains. -/
theorem correctionRank_eq_finrank_origin (h : (gmOpen k₀ : Set _) ⊆ Set.range D.j.base) :
    correctionRank D = Module.finrank (PadicAlgCl l)
      (D.kummerTwist.directImage.stalk (affineLine.origin k₀)).carrier := by
  classical
  have hz : linePoint (0 : k₀) = affineLine.origin k₀ := by
    have hm : (linePoint (0 : k₀)).val ∈ (gmOpen k₀ : Set _)ᶜ :=
      fun h₀ ↦ (linePoint_mem_gm_iff 0).mp h₀ rfl
    rw [complement_gm] at hm
    exact Subtype.ext hm
  have hr : Set.range D.kummerTwist.j.base = (gmOpen k₀ : Set _) :=
    (KatzMC.range_restrictToGm D).trans (Set.inter_eq_self_of_subset_right h)
  rw [correctionRank, Finset.sum_eq_single (0 : k₀)]
  · rw [ite_eq_left rfl, add_zero, hz, finrank_stalk_boundarySheaf_of_notMem]
    rw [hr]
    exact show (affineLine.origin k₀).val ∈ (gmOpen k₀ : Set _)ᶜ by
      rw [complement_gm]; exact Set.mem_singleton _
  · intro t _ ht
    have hm := (linePoint_mem_gm_iff t).mpr ht
    rw [ite_eq_right ht, boundary_rank_zero D _ (h hm),
      boundary_rank_zero D.kummerTwist _ (hr ▸ hm), zero_add]
  · simp

omit [DecidableEq k₀] in
/-- The correction rank is at most the generic rank of the intermediate partner. -/
theorem correctionRank_le_finrank (h : (gmOpen k₀ : Set _) ⊆ Set.range D.j.base)
    (a : D.restrictToGm.U.finitePoints) :
    correctionRank D ≤ Module.finrank (PadicAlgCl l) (D.restrictToGm.sheaf.stalk a).carrier := by
  rw [correctionRank_eq_finrank_origin h]
  exact (finrank_stalk_directImage_le D.kummerTwist a _).trans_eq
    (KatzMC.finrank_stalk_kummerTwist (KatzMC.puncturedCoordinate D) D.restrictToGm.sheaf a)

omit [DecidableEq k₀] in
/-- At a convolution step the correction rank is the negative Euler
characteristic of the output direct image. -/
theorem correctionRank_eq_neg_eulerChar (h : (gmOpen k₀ : Set _) ⊆ Set.range D.j.base)
    (hψ : ψ ≠ 1) (hi : D.kummerTwist.IsFourierPartner ψ E) :
    (correctionRank D : ℤ) = -compactlySupportedEulerChar E.directImage := by
  rw [correctionRank_eq_finrank_origin h, eulerChar_directImage_inverse hψ hi, neg_neg]

end Boundary

/-- On the prescribed output open the correction subtracts every invariant
stalk from the negative Euler characteristic of the lisse restriction. -/
theorem correctionRank_eq_of_puncturedDatum [Fintype k₀] [Fact (ringChar k₀ ≠ 2)]
    {S : Finset k₀} {F : WeilSheaf k₀ l (puncturedAffineLine k₀ S)} {hF : F.IsLisse}
    (hψ : ψ ≠ 1) (h : (gmOpen k₀ : Set _) ⊆ Set.range D.j.base)
    (hi : D.kummerTwist.IsFourierPartner ψ⁻¹ (puncturedDatum S F hF)) :
    (correctionRank D : ℤ) = -compactlySupportedEulerChar F -
      ∑ x ∈ S, (rationalStalkRank (puncturedDatum S F hF).directImage x : ℤ) := by
  have he : compactlySupportedEulerChar F =
      compactlySupportedEulerChar (puncturedDatum S F hF).directImage -
        ∑ x ∈ S, (rationalStalkRank (puncturedDatum S F hF).directImage x : ℤ) :=
    compactlySupportedEulerChar_puncturedAffineLine F
  rw [correctionRank_eq_neg_eulerChar h (inv_ne_one.mpr hψ) hi, he]
  omega

section Chain

open QuadraticGauss

variable [Fintype k₀] [Fact (ringChar k₀ ≠ 2)]

/-- A step propagates geometric irreducibility through the mask and normalization. -/
theorem isGeometricallyIrreducible_necklaceKatzStep {S Z : Finset k₀} {hZ : Z ⊆ S}
    {F G : WeilSheaf k₀ l (puncturedAffineLine k₀ S)} {hF : F.IsLisse} {r : ℕ}
    (hψ : ψ ≠ 1) (hg : F.IsGeometricallyIrreducible)
    (s : NecklaceKatzStep ψ S Z hZ F G hF r) : G.IsGeometricallyIrreducible := by
  have h : IsIrreducibleAdicLocalSystem s.output.obj.carrier :=
    (isGeometricallyIrreducible_middleConvolution (D := maskedDatum S Z hZ F hF)
      hψ (isGeometricallyIrreducible_maskTwistOnPunctured S Z hZ hg) s.partner).1
  exact h.of_iso ((WeilSheaf.carrierFunctor k₀ l _).mapIso s.normalized.some)

variable [DecidableEq k₀] {B : Finset k₀} {k : ℕ} {hk : 2 ≤ k} {Z : Fin k → Finset k₀}
  {y : k₀} {hy : y ∉ B} {hZ : ∀ i, (Z i).Nonempty ∧ Z i ⊆ B}

/-- Assemble a chain using only positive-stage rank and Euler data. The steps
may use geometric irreducibility of their inputs, which follows by induction. -/
def necklaceKatzChainOfSteps (hψ : ψ ≠ 1)
    (stage : (j : ℕ) → j + 2 ≤ k → WeilSheaf k₀ l (puncturedAffineLine k₀ (insert y B)))
    (initial : Nonempty (shiftKummerOnPunctured k₀ l (insert y B) y (Finset.mem_insert_self _ _) ≅
      stage 0 hk))
    (rank : ∀ j hj, 1 ≤ j → ∃ a, Module.finrank (PadicAlgCl l) ((stage j hj).stalk a).carrier =
      necklaceRank B y hy Z hZ j hj)
    (step : ∀ j (hj : j + 3 ≤ k) (hg : (stage j (by omega)).IsGeometricallyIrreducible),
      NecklaceKatzStep ψ (insert y B) _ (nextMask_subset y hZ j (by omega))
        (stage j (by omega)) (stage (j + 1) hj) hg.1 (necklaceRank B y hy Z hZ j (by omega)))
    (euler : ∀ j hj, 1 ≤ j → ∀ x (hx : x ∈ insert y B), j + 3 ≤ k ∨ x = y →
      compactlySupportedEulerChar
        (collisionTwist _ _ (nextMask_subset y hZ j hj) x hx (stage j hj)) =
          -(B.card : ℤ) * necklaceRank B y hy Z hZ j hj) :
    NecklaceKatzChain ψ B hk Z y hy hZ := by
  have geo (j : ℕ) (hj : j + 2 ≤ k) : (stage j hj).IsGeometricallyIrreducible := by
    induction j with
    | zero => exact geometric_of_shift_iso (Finset.mem_insert_self _ _) initial.some
    | succ j ih =>
      have hg := ih (by omega)
      exact isGeometricallyIrreducible_necklaceKatzStep hψ hg (step j hj hg)
  refine ⟨stage, initial, fun j hj _ ↦ geo j hj, rank, fun j hj ↦ step j hj (geo j (by omega)),
    fun j hj x hx hx' ↦ ?_⟩
  cases j with
  | zero =>
    rw [eulerChar_collisionTwist_initial _ hx (Finset.mem_insert_self y B) initial.some,
      necklaceRank_zero, Finset.card_insert_of_notMem hy]
    simp
  | succ j => exact euler _ hj (by omega) x hx hx'

end Chain

section Existence

variable [Fact (ringChar k₀ ≠ 2)]

omit [Fact (ringChar k₀ ≠ 2)] in
private lemma rank_open (D : LisseOnDenseOpen k₀ l)
    {V : Scheme.{u}} [V.Over (Spec (.of k₀))] (i : V ⟶ D.U)
    [IsOpenImmersion i] [QuasiCompact i] [IsDominant i] [i.IsOver (Spec (.of k₀))]
    (a : V.finitePoints) (x : (affineLine k₀).finitePoints) :
    Module.finrank (PadicAlgCl l) (D.directImage.stalk x).carrier ≤
      Module.finrank (PadicAlgCl l) ((KatzMC.restrictAlong D i).sheaf.stalk a).carrier :=
  (finrank_stalk_directImage_le D _ x).trans_eq (finrank_stalk_upperStar i D.sheaf a).symm

omit [Fact (ringChar k₀ ≠ 2)] in
private lemma rank_restrict (D : LisseOnDenseOpen k₀ l)
    (a : D.restrictToGm.U.finitePoints) (x : (affineLine k₀).finitePoints) :
    Module.finrank (PadicAlgCl l) (D.directImage.stalk x).carrier ≤
      Module.finrank (PadicAlgCl l) (D.restrictToGm.sheaf.stalk a).carrier :=
  have := KatzMC.isDominant_puncturedOpen D
  rank_open D (KatzMC.puncturedOpen D).ι a x

/-- Any stalk of the direct image gives a lower bound for the rank after twisting. -/
theorem finrank_stalk_directImage_le_kummerTwist (D : LisseOnDenseOpen k₀ l)
    (a : D.kummerTwist.U.finitePoints) (x : (affineLine k₀).finitePoints) :
    Module.finrank (PadicAlgCl l) (D.directImage.stalk x).carrier ≤
      Module.finrank (PadicAlgCl l) (D.kummerTwist.sheaf.stalk a).carrier := by
  exact (rank_restrict D a x).trans_eq (KatzMC.finrank_stalk_kummerTwist
    (KatzMC.puncturedCoordinate D) D.restrictToGm.sheaf a).symm

/-- A single frequency with Euler characteristic at most minus two suffices
for both transforms, with no hypotheses about the intermediate partner. -/
theorem exists_middleConvolution_of_eulerChar_le (hψ : ψ ≠ 1)
    (hg : D.sheaf.IsGeometricallyIrreducible) (hne : D.IsFourierNonexceptional ψ)
    (hw : D.sheaf.IsPunctuallyPureOfWeight ι w)
    (hχ : compactlySupportedEulerChar D.directImage ≤ -2 ∨ ∃ a : k₀,
      compactlySupportedEulerChar
        ((artinSchreier ψ a).tensorObj D.directImage (isLisse_artinSchreier ψ a)) ≤ -2) :
    ∃ P E : LisseOnDenseOpen k₀ l, D.IsFourierPartner ψ P ∧
      P.sheaf.IsGeometricallyIrreducible ∧ P.sheaf.IsPunctuallyPureOfWeight ι (w + 1) ∧
      P.kummerTwist.IsFourierPartner ψ⁻¹ E ∧ KatzMC.IsMiddleConvolutionPartner ψ D E ∧
      E.sheaf.IsGeometricallyIrreducible ∧ E.sheaf.IsPunctuallyPureOfWeight ι (w + 2) ∧
      (KatzMC.normalize E).sheaf.IsGeometricallyIrreducible ∧
      (KatzMC.normalize E).sheaf.IsPunctuallyPureOfWeight ι w := by
  obtain ⟨P, hp, hP, hwP, hT, -, h⟩ :=
    exists_middleConvolution_of_isFourierNonexceptional hψ hg hne hw
  obtain ⟨x, -⟩ := P.kummerTwist.sheaf.exists_nontrivial_stalk_of_not_isZero
    (isIrreducibleLisse_of_geometricallyIrreducible hT).2.1
  have hr : 2 ≤ Module.finrank (PadicAlgCl l) (P.kummerTwist.sheaf.stalk x).carrier := by
    rcases hχ with hχ | ⟨a, hχ⟩
    · rw [eulerChar_directImage_fourierPartner hp] at hχ
      exact le_trans (by omega)
        (finrank_stalk_directImage_le_kummerTwist P x (affineLine.origin k₀))
    · rw [eulerChar_tensor_artinSchreier_fourierPartner hp] at hχ
      exact le_trans (by omega)
        (finrank_stalk_directImage_le_kummerTwist P x (affineLine.rationalPoint k₀ a))
  obtain ⟨E, he⟩ := h (isFourierNonexceptional_of_geometricallyIrreducible_of_two_le_finrank
    (D := P.kummerTwist) hT hr _)
  exact ⟨P, E, hp, hP, hwP, he⟩

end Existence

section Punctual

local notation "𝔸" => affineLine k₀
local notation "π₀" => (affineLine k₀ ↘ Spec (CommRingCat.of k₀))
local notation "Λ" => PadicAlgCl l

private lemma sum_support (G : WeilSheaf k₀ l 𝔸) (hG : G.support.Finite)
    (n : ℕ) (hn : n ≠ 0) (hd : ∀ x ∈ hG.toFinset, (π₀).degreeOver x.val ∣ n) :
    ∑ᶠ y, G.traceFunction n y = ∑ x ∈ hG.toFinset,
      ((π₀).degreeOver x.val : Λ) * LinearMap.trace Λ _
        ((G.stalk x).frobeniusEnd ^ (n / (π₀).degreeOver x.val)) := by
  classical
  let T := ((π₀).finite_setOf_degreeOver_le n).toFinset
  have ht (x : (𝔸).finitePoints) (h : (π₀).degreeOver x.val ∣ n) : x ∈ T :=
    Set.Finite.mem_toFinset _ |>.mpr (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) h)
  rw [sum_traceFunction_eq_sum G hn ht]
  symm
  refine Finset.sum_subset (fun x hx ↦ Finset.mem_filter.mpr ⟨ht x (hd x hx), hd x hx⟩) ?_
  intro x _ hx
  have : Subsingleton (G.stalk x).carrier :=
    not_nontrivial_iff_subsingleton.mp fun h ↦ hx (hG.mem_toFinset.mpr h)
  rw [LinearMap.trace_eq_zero_of_subsingleton, mul_zero]

private lemma rank_sum_powers {K α : Type*} [Field K] [CharZero K] [IsAlgClosed K]
    (A : FrobeniusModule.{u} K) (I : Finset α) (d b : α → ℕ)
    (M : α → FrobeniusModule.{u} K)
    (h : ∀ n : ℕ, n ≠ 0 → LinearMap.trace K _ (A.frobeniusEnd ^ n) =
      ∑ x ∈ I, (d x : K) * LinearMap.trace K _ ((M x).frobeniusEnd ^ (b x * n))) :
    Module.finrank K A.carrier = ∑ x ∈ I, d x * Module.finrank K (M x).carrier := by
  classical
  let R := fun x ↦ (M x).frobeniusEnd.charpoly.roots
  let S := fun x ↦ d x • ((R x).map (· ^ b x))
  have hz : 0 ∉ ∑ x ∈ I, S x := by
    rw [Multiset.mem_sum]
    rintro ⟨x, -, hx⟩
    obtain ⟨z, hz, he⟩ := Multiset.mem_map.mp (Multiset.mem_nsmul.mp hx).2
    exact LinearMap.zero_notMem_roots_charpoly (LinearEquiv.isUnit_det' (M x).frobenius)
      ((eq_zero_of_pow_eq_zero he) ▸ hz)
  have ht := card_eq_of_power_sums A.frobeniusEnd.charpoly.roots (∑ x ∈ I, S x)
    (LinearMap.zero_notMem_roots_charpoly (LinearEquiv.isUnit_det' A.frobenius)) hz (by
      intro n hn
      let f : Multiset K →+ K :=
        ⟨⟨fun t ↦ (t.map (· ^ n)).sum, by simp⟩, by intros; simp⟩
      change _ = f _
      rw [← LinearMap.trace_pow_eq_sum_pow_roots_charpoly, h n hn, map_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [show S x = d x • ((R x).map (· ^ b x)) from rfl, map_nsmul, nsmul_eq_mul]
      change _ = _ * (((R x).map (· ^ b x)).map (· ^ n)).sum
      simp only [Multiset.map_map, Function.comp_def, ← pow_mul, R,
        LinearMap.trace_pow_eq_sum_pow_roots_charpoly])
  simpa only [S, R, Multiset.card_sum, Multiset.card_nsmul, Multiset.card_map,
    (IsAlgClosed.splits _).natDegree_eq_card_roots.symm, LinearMap.charpoly_natDegree] using ht

/-- For a finite support sheaf, the total rank over the geometric points can
be read off from the extension-field sums of its traces. -/
theorem rank_of_finite_support (G : WeilSheaf k₀ l 𝔸) (hG : G.support.Finite)
    (A : FrobeniusModule.{u + 1} Λ)
    (h : ∀ n : ℕ, n ≠ 0 → ∑ᶠ y, G.traceFunction n y = LinearMap.trace Λ _ (A.frobeniusEnd ^ n)) :
    ∑ x ∈ hG.toFinset, (π₀).degreeOver x.val * Module.finrank Λ (G.stalk x).carrier =
      Module.finrank Λ A.carrier := by
  classical
  let d (x : (𝔸).finitePoints) := (π₀).degreeOver x.val
  let N := ∏ x ∈ hG.toFinset, d x
  have hN : N ≠ 0 := Finset.prod_ne_zero_iff.mpr fun x _ ↦ (π₀).degreeOver_ne_zero x.property
  have hd (x) (hx : x ∈ hG.toFinset) : d x ∣ N := Finset.dvd_prod_of_mem d hx
  symm
  refine rank_sum_powers (A.powFrobenius N) hG.toFinset d (fun x ↦ N / d x) G.stalk ?_
  intro n hn
  rw [FrobeniusModule.powFrobenius_frobeniusEnd]
  change LinearMap.trace Λ _ ((A.frobeniusEnd ^ N) ^ n) = _
  rw [← pow_mul, ← h _ (mul_ne_zero hN hn)]
  rw [sum_support G hG _ (mul_ne_zero hN hn) (fun x hx ↦ dvd_mul_of_dvd_left (hd x hx) _)]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  dsimp only [d]
  rw [Nat.mul_div_right_comm (hd x hx)]

open FiniteField

local notation "Lₙ" n => galoisExtension k₀ n

omit [Fact (ringChar k₀ ≠ l)] in
open scoped Classical in
private lemma card_above {n : ℕ} [Fintype (Lₙ n)] (T : Finset (affineLine k₀).finitePoints) :
    (Finset.univ.filter fun t : Lₙ n ↦
      finitePointOfFieldPoint ((AffineSpace.fieldPointsEquiv k₀ _).symm t) ∈ T).card ≤
        ∑ z ∈ T, (π₀).degreeOver z.val := by
  classical
  let p (t : Lₙ n) := finitePointOfFieldPoint ((AffineSpace.fieldPointsEquiv k₀ _).symm t)
  let S := Finset.univ.filter fun t : Lₙ n ↦ p t ∈ T
  change S.card ≤ _
  rw [Finset.card_eq_sum_card_fiberwise (s := S) (f := p) (t := T)
    fun t ht ↦ (Finset.mem_filter.mp ht).2]
  refine Finset.sum_le_sum fun z _ ↦ ?_
  refine le_trans ?_ ((π₀).card_fieldPoints_base_eq_le (Lₙ n) z.property)
  rw [← Nat.card_eq_finsetCard]
  exact Nat.card_le_card_of_injective
    (fun p ↦ ⟨(AffineSpace.fieldPointsEquiv k₀ _).symm p.val,
      congrArg Subtype.val (Finset.mem_filter.mp p.property).2⟩)
    (fun a b h ↦ Subtype.ext ((AffineSpace.fieldPointsEquiv k₀ _).symm.injective
      (congrArg Subtype.val h)))

private lemma single_trace (G : WeilSheaf k₀ l 𝔸) (hG : G.support.Finite)
    (hr : ∑ x ∈ hG.toFinset, (π₀).degreeOver x.val * Module.finrank Λ (G.stalk x).carrier ≤ 1)
    (n : ℕ) :
    ∃ t : Lₙ n, ∀ s, s ≠ t → G.affineLineTraceFunction n s = 0 := by
  classical
  have : Finite (Lₙ n) := Module.finite_of_finite k₀
  let := Fintype.ofFinite (Lₙ n)
  let p (t : Lₙ n) := finitePointOfFieldPoint ((AffineSpace.fieldPointsEquiv k₀ _).symm t)
  let S := Finset.univ.filter fun t : Lₙ n ↦ p t ∈ hG.toFinset
  have hc : S.card ≤ 1 := by
    refine (card_above (n := n) hG.toFinset).trans (le_trans ?_ hr)
    refine Finset.sum_le_sum fun x hx ↦ ?_
    have : Nontrivial (G.stalk x).carrier := hG.mem_toFinset.mp hx
    exact Nat.le_mul_of_pos_right _ Module.finrank_pos
  by_cases h : ∃ t, G.affineLineTraceFunction n t ≠ 0
  · obtain ⟨t, ht⟩ := h
    have hm (s : Lₙ n) (hs : G.affineLineTraceFunction n s ≠ 0) : s ∈ S := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hG.mem_toFinset.mpr ?_⟩
      change Nontrivial (G.stalk (p s)).carrier
      by_contra! h'
      apply hs
      rw [affineLineTraceFunction, traceFunction_eq_trace, LinearMap.trace_eq_zero_of_subsingleton]
    refine ⟨t, fun s hn ↦ ?_⟩
    by_contra hs
    exact hn (Finset.card_le_one.mp hc s (hm s hs) t (hm t ht))
  push Not at h
  exact ⟨0, fun s _ ↦ h s⟩

private lemma zero_point (n : ℕ) :
    finitePointOfFieldPoint ((AffineSpace.fieldPointsEquiv k₀ (Lₙ n)).symm 0) =
      affineLine.origin k₀ := by
  let L := Lₙ n
  let y := (AffineSpace.fieldPointsEquiv k₀ L).symm 0
  have hz : y.val (IsLocalRing.closedPoint L) ∈ (gmOpen k₀ : Set _)ᶜ := by
    have hopen : gmOpen k₀ = puncturedAffineLineOpen k₀ {0} := by
      simp [gmOpen, puncturedAffineLineOpen, puncturePolynomial]
    intro h
    rw [hopen, Subsingleton.elim (IsLocalRing.closedPoint L) (default : Spec (.of L))] at h
    have he := (mem_puncturedAffineLineOpen_iff k₀ {0} L y).mp h 0 (Finset.mem_singleton_self _)
    simp [y] at he
  rw [complement_gm] at hz
  exact Subtype.ext hz

private lemma origin_trace (F : WeilSheaf k₀ l 𝔸) (n : ℕ) :
    F.affineLineTraceFunction n 0 = LinearMap.trace Λ _
      ((F.stalk (affineLine.origin k₀)).frobeniusEnd ^ n) := by
  have hd := degreeOver_finitePointOfFieldPoint_dvd
    ((AffineSpace.fieldPointsEquiv k₀ (Lₙ 1)).symm 0)
  rw [zero_point] at hd
  rw [affineLineTraceFunction, traceFunction_eq_trace, zero_point, Nat.eq_one_of_dvd_one hd,
    Nat.div_one]

private lemma punctual_inversion (G : WeilSheaf k₀ l 𝔸) (hψ : ψ ≠ 1)
    (e : (AlgebraicGeometry.fourierTransform ψ⁻¹).obj D.middleExtension ≅ toComplex.obj G)
    (n : ℕ) (hn : n ≠ 0) [Fintype (Lₙ n)] (t : Lₙ n) :
    FiniteField.fourierTransform ψ (G.affineLineTraceFunction n) t =
      Fintype.card (Lₙ n) * D.directImage.affineLineTraceFunction n t := by
  have he : G.affineLineTraceFunction n = FiniteField.fourierTransform ψ⁻¹
      (D.directImage.affineLineTraceFunction n) := by
    funext y
    have h : (toComplex.obj G).affineLineTraceFunction n y =
        -FiniteField.fourierTransform ψ⁻¹ (D.middleExtension.affineLineTraceFunction n) y :=
      (WeilComplex.traceFunction_congr e.symm n _).trans
        (WeilComplex.traceFunction_fourierTransform ψ⁻¹ D.middleExtension hn y)
    rw [KatzMC.affineLineTraceFunction_middleExtension, FiniteField.fourierTransform_neg,
      neg_neg] at h
    exact (WeilComplex.traceFunction_toComplex G n _).symm.trans h
  rw [he]
  simpa only [inv_inv] using fourierTransform_inv_fourierTransform
    (inv_ne_one.mpr hψ) (D.directImage.affineLineTraceFunction n) t

private lemma punctual_rank (G : WeilSheaf k₀ l 𝔸) (hG : G.support.Finite) (hψ : ψ ≠ 1)
    (e : (AlgebraicGeometry.fourierTransform ψ⁻¹).obj D.middleExtension ≅ toComplex.obj G) :
    ∑ x ∈ hG.toFinset, (π₀).degreeOver x.val * Module.finrank Λ (G.stalk x).carrier =
      Module.finrank Λ (D.directImage.stalk (affineLine.origin k₀)).carrier := by
  classical
  refine rank_of_finite_support G hG
    ((D.directImage.stalk (affineLine.origin k₀)).rescale (Nat.card k₀ : Λ)) ?_
  intro n hn
  have : Finite (Lₙ n) := Module.finite_of_finite k₀
  let := Fintype.ofFinite (Lₙ n)
  let := Fintype.ofEquiv (Lₙ n) (AffineSpace.fieldPointsEquiv k₀ (Lₙ n)).symm
  have hq : (Nat.card k₀ : Λ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  rw [FrobeniusModule.trace_frobeniusEnd_rescale_pow _ hq, ← origin_trace,
    ← Nat.cast_pow, ← nat_card_galoisExtension k₀ n hn, Nat.card_eq_fintype_card,
    ← punctual_inversion G hψ e n hn, finsum_eq_sum_of_fintype]
  simp only [FiniteField.fourierTransform, mul_zero, map_zero, AddChar.map_zero_eq_one, mul_one]
  exact (Equiv.sum_comp (AffineSpace.fieldPointsEquiv k₀ (Lₙ n)).symm
    (G.traceFunction n)).symm

private lemma trace_punctual_inverse (G : WeilSheaf k₀ l 𝔸) (hG : G.support.Finite)
    (hψ : ψ ≠ 1)
    (e : (AlgebraicGeometry.fourierTransform ψ⁻¹).obj D.middleExtension ≅ toComplex.obj G)
    (hr : Module.finrank Λ (D.directImage.stalk (affineLine.origin k₀)).carrier ≤ 1)
    {n : ℕ} (hn : n ≠ 0) :
    ∃ a : Lₙ n, ∀ t, D.directImage.affineLineTraceFunction n t =
      D.directImage.affineLineTraceFunction n 0 * ψ.compTrace (Lₙ n) (a * t) := by
  classical
  have : Finite (Lₙ n) := Module.finite_of_finite k₀
  let := Fintype.ofFinite (Lₙ n)
  obtain ⟨a, ha⟩ := single_trace G hG ((punctual_rank G hG hψ e).trans_le hr) n
  have he (t : Lₙ n) :
      (Fintype.card (Lₙ n) : Λ) * D.directImage.affineLineTraceFunction n t =
        G.affineLineTraceFunction n a * ψ.compTrace (Lₙ n) (a * t) := by
    rw [← punctual_inversion G hψ e n hn, fourierTransform_eq_sum_compTrace,
      Finset.sum_eq_single_of_mem a (Finset.mem_univ _)]
    intro b _ hb
    rw [ha b hb, zero_mul]
  refine ⟨a, fun t ↦ mul_left_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero :
    (Fintype.card (Lₙ n) : Λ) ≠ 0) ?_⟩
  rw [← mul_assoc, he, he, mul_zero, AddChar.map_zero_eq_one, mul_one]

end Punctual

section Estimates

open QuadraticGauss FiniteField

local notation "Λ" => PadicAlgCl l
local notation "Lₙ" n => galoisExtension k₀ n
local notation "π₀" => (affineLine k₀ ↘ Spec (CommRingCat.of k₀))

omit [Fact (ringChar k₀ ≠ l)] in
private lemma sparse_transform {n : ℕ} [Fintype (Lₙ n)] (ι : Λ →+* ℂ) (ψ : AddChar k₀ Λ)
    (T : Finset (affineLine k₀).finitePoints) (f : (Lₙ n) → Λ)
    (hs : ∀ t, finitePointOfFieldPoint ((AffineSpace.fieldPointsEquiv k₀ _).symm t) ∉ T →
      f t = 0) (B : ℝ) (hB : 0 ≤ B) (hb : ∀ t, ‖ι (f t)‖ ≤ B) (x : Lₙ n) :
    ‖ι (FiniteField.fourierTransform ψ f x)‖ ≤
      (∑ z ∈ T, (π₀).degreeOver z.val : ℕ) * B := by
  classical
  let p (t : Lₙ n) := finitePointOfFieldPoint ((AffineSpace.fieldPointsEquiv k₀ _).symm t)
  let S := Finset.univ.filter fun t : Lₙ n ↦ p t ∈ T
  have hc : S.card ≤ ∑ z ∈ T, (π₀).degreeOver z.val := card_above (n := n) T
  rw [FiniteField.fourierTransform, ← Finset.sum_subset (Finset.subset_univ S) (by
    intro t ht h
    rw [hs t (fun h' ↦ h (Finset.mem_filter.mpr ⟨ht, h'⟩)), zero_mul]), map_sum]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ ↦ B) ?_).trans ?_)
  · intro t _
    rw [map_mul, norm_mul, AddChar.norm_map_apply_eq_one, mul_one]
    exact hb t
  rw [Finset.sum_const, nsmul_eq_mul]
  gcongr

variable [Fact (ringChar k₀ ≠ 2)]

omit [Fact (ringChar k₀ ≠ l)] in
private lemma gauss_bound {n : ℕ} [Fintype (Lₙ n)] [DecidableEq (Lₙ n)]
    (ι : Λ →+* ℂ) (hψ : ψ ≠ 1) (a x : Lₙ n) (c : Λ) :
    ‖ι (FiniteField.fourierTransform ψ⁻¹
      (fun t ↦ (quadraticChar (Lₙ n) t : Λ) * (c * ψ.compTrace (Lₙ n) (a * t))) x)‖ ≤
        Real.sqrt (Fintype.card (Lₙ n) : ℝ) * ‖ι c‖ := by
  have hK : ringChar (Lₙ n) ≠ 2 := by rw [← Algebra.ringChar_eq k₀]; exact Fact.out
  have hχ : ‖ι (quadraticChar (Lₙ n) (a - x) : Λ)‖ ≤ 1 := by
    rcases quadraticChar_isQuadratic (Lₙ n) (a - x) with h | h | h <;> simp [h]
  have he : FiniteField.fourierTransform ψ⁻¹
      (fun t ↦ (quadraticChar (Lₙ n) t : Λ) * (c * ψ.compTrace (Lₙ n) (a * t))) x =
      ((quadraticChar (Lₙ n) (a - x) : Λ) * quadGaussSum (ψ.compTrace (Lₙ n))) * c := by
    rw [← quadGaussSum_mul_left hK, Finset.sum_mul, FiniteField.fourierTransform]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [AddChar.compTrace_apply, AddChar.compTrace_apply, sub_mul, mul_comm x,
      sub_eq_add_neg, map_add, map_neg, AddChar.map_add_eq_mul, AddChar.inv_apply]
    ring
  rw [he, map_mul, map_mul, norm_mul, norm_mul,
    norm_quadGaussSum hK (AddChar.compTrace_ne_one hψ)]
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (Real.sqrt_nonneg _) hχ) (norm_nonneg _)

omit [Fact (ringChar k₀ ≠ 2)] in
private lemma rank_one_bound (P : LisseOnDenseOpen k₀ l)
    (hw : P.sheaf.IsPunctuallyPureOfWeight ι w)
    (hr : ∀ x, Module.finrank Λ (P.directImage.stalk x).carrier ≤ 1) (n : ℕ) (t : Lₙ n) :
    ‖ι (P.directImage.affineLineTraceFunction n t)‖ ≤ ((Nat.card k₀ : ℝ) ^ (w / 2)) ^ n := by
  refine (norm_map_traceFunction_le (P.hasWeightsAtMost_directImage hw.hasWeightsAtMost) n
    ((AffineSpace.fieldPointsEquiv k₀ _).symm t)).trans ?_
  exact mul_le_of_le_one_left (by positivity) (by exact_mod_cast hr _)

private lemma transform_bound (P : LisseOnDenseOpen k₀ l) (hψ : ψ ≠ 1)
    (hw : P.sheaf.IsPunctuallyPureOfWeight ι w)
    (ht : P.kummerTwist.sheaf.IsPunctuallyPureOfWeight ι w)
    (hr : ∀ x, Module.finrank Λ (P.directImage.stalk x).carrier ≤ 1)
    (hr' : ∀ x, Module.finrank Λ (P.kummerTwist.directImage.stalk x).carrier ≤ 1)
    {n : ℕ} (hn : n ≠ 0) [Fintype (Lₙ n)]
    (a : Lₙ n) (ha : ∀ t, P.kummerTwist.directImage.affineLineTraceFunction n t =
      P.kummerTwist.directImage.affineLineTraceFunction n 0 * ψ.compTrace (Lₙ n) (a * t))
    (x : Lₙ n) :
    ‖ι (FiniteField.fourierTransform ψ⁻¹ (P.directImage.affineLineTraceFunction n) x)‖ ≤
      (Real.sqrt (Fintype.card (Lₙ n) : ℝ) +
        (∑ z ∈ (KatzMC.finite_boundaryPoints P).toFinset, (π₀).degreeOver z.val : ℕ) * 2) *
        ((Nat.card k₀ : ℝ) ^ (w / 2)) ^ n := by
  classical
  let c := P.kummerTwist.directImage.affineLineTraceFunction n 0
  let f (t : Lₙ n) := (quadraticChar (Lₙ n) t : Λ) * (c * ψ.compTrace (Lₙ n) (a * t))
  let g (t : Lₙ n) := P.directImage.affineLineTraceFunction n t - f t
  let B := ((Nat.card k₀ : ℝ) ^ (w / 2)) ^ n
  have eqf (t : Lₙ n) : f t =
      (quadraticChar (Lₙ n) t : Λ) * P.kummerTwist.directImage.affineLineTraceFunction n t := by
    rw [ha]
  have hs (t : Lₙ n) (h : finitePointOfFieldPoint ((AffineSpace.fieldPointsEquiv k₀ _).symm t)
      ∉ (KatzMC.finite_boundaryPoints P).toFinset) : g t = 0 := by
    have ht' : t ≠ 0 := by
      rintro rfl
      apply h
      rw [Set.Finite.mem_toFinset, zero_point]
      intro hm
      have h₀ : (affineLine.origin k₀).val ∈ (gmOpen k₀ : Set _)ᶜ := by
        rw [complement_gm]; exact Set.mem_singleton _
      exact h₀ hm.2
    have hc : KatzMC.boundaryCorrection P n t = 0 := by
      by_contra he
      exact h ((KatzMC.finite_boundaryPoints P).mem_toFinset.mpr
        (KatzMC.support_boundaryCorrection P n he))
    rw [← KatzMC.affineLineTraceFunction_kummerTwist_sub P hn, sub_eq_zero] at hc
    rw [show g t = _ - f t from rfl, eqf, hc, ← mul_assoc, ← pow_two, ← Int.cast_pow,
      quadraticChar_sq_one ht', Int.cast_one, one_mul, sub_self]
  have hb (t : Lₙ n) : ‖ι (g t)‖ ≤ 2 * B := by
    have hχ : ‖ι (quadraticChar (Lₙ n) t : Λ)‖ ≤ 1 := by
      rcases quadraticChar_isQuadratic (Lₙ n) t with h | h | h <;> simp [h]
    rw [show g t = _ - f t from rfl, eqf, map_sub, map_mul, two_mul]
    refine (norm_sub_le _ _).trans (add_le_add (rank_one_bound P hw hr n t) ?_)
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hχ).trans
      (rank_one_bound P.kummerTwist ht hr' n t)
  have he : FiniteField.fourierTransform ψ⁻¹ (P.directImage.affineLineTraceFunction n) x =
      FiniteField.fourierTransform ψ⁻¹ f x + FiniteField.fourierTransform ψ⁻¹ g x := by
    simp only [FiniteField.fourierTransform, ← Finset.sum_add_distrib, ← add_mul, g,
      add_sub_cancel]
  rw [he, map_add, add_mul, mul_assoc _ 2]
  exact (norm_add_le _ _).trans (add_le_add
    ((gauss_bound ι hψ a x c).trans (mul_le_mul_of_nonneg_left
      (rank_one_bound P.kummerTwist ht hr' n 0) (Real.sqrt_nonneg _)))
    (sparse_transform ι ψ⁻¹ _ g hs _ (by unfold B; positivity) hb x))

end Estimates

section PowerSums

open Filter

private lemma card_le_one {α : Type*} [Fintype α] (z : α → ℂ) {R r C : ℝ}
    (hR : 0 < R) (hr : 0 ≤ r) (hr' : r < 1) (hz : ∀ i, ‖z i‖ = R)
    (h : ∀ n : ℕ, n ≠ 0 → ‖∑ i, z i ^ n‖ ≤ (1 + C * r ^ n) * R ^ n) :
    Fintype.card α ≤ 1 := by
  classical
  let v := fun i ↦ z i / (R : ℂ)
  have hv (i) : ‖v i‖ = 1 := by
    rw [show v i = _ / _ from rfl, norm_div, hz, Complex.norm_real, Real.norm_of_nonneg hR.le,
      div_self hR.ne']
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one hr hr').const_mul C
  rw [mul_zero] at ht
  obtain ⟨D, hD⟩ := eventually_atTop.mp ((eventually_ge_atTop 1).and
    (ht.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))))
  obtain ⟨L, -, φ, hφ, hlim⟩ := tendsto_subseq_of_bounded
    (Metric.isBounded_closedBall (x := (0 : α → ℂ)) (r := 1))
    (x := fun n i ↦ v i ^ n) (fun n ↦ by
      rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
      intro i
      rw [norm_pow, hv, one_pow])
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff'.mp hlim.cauchySeq (1 / 4) (by norm_num)
  have hadd := hφ.add_le_nat D N
  let d := φ (D + N) - φ N
  obtain ⟨hd, hc⟩ := hD d (by unfold d; omega)
  have hre (i) : 3 / 4 ≤ (v i ^ d).re := by
    have h₁ := hN (D + N) (by omega)
    rw [dist_eq_norm] at h₁
    have h₂ := (norm_le_pi_norm (((fun n i ↦ v i ^ n) ∘ φ) (D + N) -
      ((fun n i ↦ v i ^ n) ∘ φ) N) i).trans_lt h₁
    have he : φ (D + N) = φ N + d := by unfold d; omega
    simp only [Pi.sub_apply, Function.comp_apply, he, pow_add, ← mul_sub_one, norm_mul,
      norm_pow, hv, one_pow, one_mul] at h₂
    have h₃ := Complex.abs_re_le_norm (v i ^ d - 1)
    rw [Complex.sub_re, Complex.one_re] at h₃
    linarith [neg_abs_le ((v i ^ d).re - 1)]
  have hle : ‖∑ i, v i ^ d‖ ≤ 1 + C * r ^ d := by
    simp only [v, div_pow, ← Finset.sum_div, norm_div, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg hR.le]
    exact (div_le_iff₀ (pow_pos hR _)).mpr (h d (by omega))
  have hs := (Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ hre i).trans
    ((Complex.re_sum _ _).symm.le.trans ((Complex.re_le_norm _).trans hle))
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hs
  by_contra! hh
  have h₂ : (2 : ℝ) ≤ Fintype.card α := by exact_mod_cast (show 2 ≤ Fintype.card α by omega)
  linarith

private lemma rank_le_one_of_trace {K : Type*} [Field K] [IsAlgClosed K] (ι : K →+* ℂ)
    (A : FrobeniusModule.{u} K) {q : ℕ} (hq : 1 < (q : ℝ))
    (hw : A.IsPureOfWeight ι q w) (C : ℝ)
    (h : ∀ n : ℕ, n ≠ 0 → ‖ι (LinearMap.trace K _ (A.frobeniusEnd ^ n))‖ ≤
      (1 + C * (Real.sqrt (q : ℝ))⁻¹ ^ n) * ((q : ℝ) ^ (w / 2)) ^ n) :
    Module.finrank K A.carrier ≤ 1 := by
  classical
  let S := A.frobeniusEnd.charpoly.roots
  have ht (i : S) : ‖ι (i : K)‖ = (q : ℝ) ^ (w / 2) :=
    hw i ((Module.End.hasEigenvalue_iff_isRoot_charpoly _ _).mpr
      ((Polynomial.mem_roots (LinearMap.charpoly_monic _).ne_zero).mp
        (Multiset.count_pos.mp (Nat.zero_lt_of_lt i.snd.isLt))))
  rw [← LinearMap.charpoly_natDegree A.frobeniusEnd, (IsAlgClosed.splits _).natDegree_eq_card_roots,
    ← Multiset.card_coe]
  refine card_le_one (fun i : S ↦ ι (i : K)) (C := C) (r := (Real.sqrt (q : ℝ))⁻¹)
    (by positivity) (by positivity) ?hr ht ?_
  case hr =>
    exact inv_lt_one_of_one_lt₀ ((Real.lt_sqrt zero_le_one).mpr (by rw [one_pow]; exact hq))
  intro n hn
  have he : ∑ i : S, ι (i : K) ^ n = (S.map fun x ↦ ι x ^ n).sum := by
    rw [← Multiset.map_univ]
    rfl
  rw [he]
  simpa only [LinearMap.trace_pow_eq_sum_pow_roots_charpoly, map_multiset_sum, Multiset.map_map,
    Function.comp_def, map_pow, S] using h n hn

private lemma normalize_bound {q T C : ℝ} (hq : 0 < q) {d n : ℕ}
    (h : q ^ (n * d) * T ≤ (Real.sqrt (q ^ (n * d)) + C) *
      (q ^ ((w + 1) / 2)) ^ (n * d)) :
    T ≤ (1 + C * (Real.sqrt (q ^ d))⁻¹ ^ n) * ((q ^ d) ^ (w / 2)) ^ n := by
  have h1 : (q ^ ((w + 1) / 2)) ^ (n * d) =
      ((q ^ d) ^ (w / 2)) ^ n * Real.sqrt (q ^ (n * d)) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast_mul hq.le, ← Real.rpow_natCast_mul hq.le,
      ← Real.rpow_mul_natCast hq.le, ← Real.rpow_mul_natCast hq.le, ← Real.rpow_add hq]
    push_cast
    ring_nf
  rw [h1] at h
  apply (mul_le_mul_iff_right₀ (show 0 < q ^ (n * d) by positivity)).mp
  refine h.trans_eq ?_
  have he : Real.sqrt (q ^ d) ^ n = Real.sqrt (q ^ (n * d)) := by
    rw [mul_comm n, pow_mul, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
      ← Real.rpow_mul_natCast (by positivity), ← Real.rpow_natCast_mul (pow_pos hq d).le,
      mul_comm (1 / 2 : ℝ)]
  rw [inv_pow, he]
  generalize hq' : q ^ (n * d) = Q
  have hQ : 0 < Q := hq' ▸ pow_pos hq _
  have hs : 0 < Real.sqrt Q := Real.sqrt_pos.mpr hQ
  have hs' := Real.sq_sqrt hQ.le
  field_simp
  linear_combination (Real.sqrt Q + C) * hs'

end PowerSums

section Obstruction

open FiniteField

local notation "Λ" => PadicAlgCl l
local notation "Lₙ" n => galoisExtension k₀ n

private lemma rank_le_one_of_bound (hw : D.sheaf.IsPunctuallyPureOfWeight ι w) (C : ℝ)
    (h : ∀ n : ℕ, n ≠ 0 → ∀ t,
      (Nat.card k₀ : ℝ) ^ n * ‖ι (D.directImage.affineLineTraceFunction n t)‖ ≤
        (Real.sqrt ((Nat.card k₀ : ℝ) ^ n) + C) *
          ((Nat.card k₀ : ℝ) ^ ((w + 1) / 2)) ^ n)
    (x : D.U.finitePoints) : Module.finrank Λ (D.sheaf.stalk x).carrier ≤ 1 := by
  let d := (D.U ↘ Spec (.of k₀)).degreeOver x.val
  have hd : d ≠ 0 := Scheme.Hom.degreeOver_ne_zero _ x.property
  have hq : 1 < ((D.U ↘ Spec (.of k₀)).residueCard x.val : ℝ) := by
    rw [Scheme.Hom.residueCard]
    exact_mod_cast Nat.one_lt_pow hd Finite.one_lt_card
  refine rank_le_one_of_trace ι _ hq (hw x) C ?_
  intro n hn
  obtain ⟨y, hy⟩ := exists_fieldPoints_base_eq (k₀ := k₀) x n hn
  let t := AffineSpace.fieldPointsEquiv k₀ _ (D.j.mapFieldPoints _ y)
  have ht := h (n * d) (mul_ne_zero hn hd) t
  have he : D.directImage.affineLineTraceFunction (n * d) t =
      LinearMap.trace Λ _ ((D.sheaf.stalk x).frobeniusEnd ^ n) := by
    unfold t affineLineTraceFunction
    rw [Equiv.symm_apply_apply, LisseOnDenseOpen.directImage,
      traceFunction_directImage_mapFieldPoints, traceFunction_eq_trace,
      show finitePointOfFieldPoint y = x from Subtype.ext hy,
      Nat.mul_div_cancel _ (Nat.pos_of_ne_zero hd)]
  rw [he] at ht
  rw [Scheme.Hom.residueCard, Nat.cast_pow]
  exact normalize_bound (Nat.cast_pos.mpr Nat.card_pos) ht

variable [Fact (ringChar k₀ ≠ 2)]

/-- A punctual inverse transform after the quadratic twist forces the
original sheaf to have rank at most one. The omitted frequencies contribute
an error of relative size at most a constant times the inverse square root
of the extension cardinality. -/
theorem finrank_le_one_of_punctual_inverse {P : LisseOnDenseOpen k₀ l}
    (hψ : ψ ≠ 1) (hi : D.sheaf.IsGeometricallyIrreducible)
    (hw : D.sheaf.IsPunctuallyPureOfWeight ι w) (hp : D.IsFourierPartner ψ P)
    (G : WeilSheaf k₀ l (affineLine k₀)) (hG : G.support.Finite)
    (e : (AlgebraicGeometry.fourierTransform ψ⁻¹).obj P.kummerTwist.middleExtension ≅
      toComplex.obj G) (x : D.U.finitePoints) : Module.finrank Λ (D.sheaf.stalk x).carrier ≤ 1 := by
  classical
  have hP := pure_fourierPartner hψ (isIrreducibleLisse_of_geometricallyIrreducible hi) hw hp
  have hT := KatzMC.isPunctuallyPureOfWeight_kummerTwist_sheaf P hP
  have hg := isGeometricallyIrreducible_kummerTwist_sheaf
    (isGeometricallyIrreducible_fourierPartner hψ hi hp)
  have hiT := isIrreducibleLisse_of_geometricallyIrreducible hg
  obtain ⟨a, -⟩ := P.kummerTwist.sheaf.exists_nontrivial_stalk_of_not_isZero hiT.2.1
  have hr : Module.finrank Λ (P.kummerTwist.sheaf.stalk a).carrier ≤ 1 := by
    obtain ⟨b, hb⟩ := P.kummerTwist.exists_hasLinearArtinSchreierConstituent_of_iso
      ψ⁻¹ (inv_ne_one.mpr hψ) hiT.2.1 G hG e
    by_contra! hr
    exact isNonexceptional_of_geometricallyIrreducible_of_two_le_finrank
      (D := P.kummerTwist) hg hr ψ⁻¹ b hb
  have hrP := fun b ↦ (finrank_stalk_directImage_le_kummerTwist P a b).trans hr
  have hrT := fun b ↦ (finrank_stalk_directImage_le P.kummerTwist a b).trans hr
  let C := ((∑ z ∈ (KatzMC.finite_boundaryPoints P).toFinset,
    (affineLine k₀ ↘ Spec (.of k₀)).degreeOver z.val : ℕ) : ℝ) * 2
  refine rank_le_one_of_bound hw C ?_ x
  intro n hn t
  have : Finite (Lₙ n) := Module.finite_of_finite k₀
  let := Fintype.ofFinite (Lₙ n)
  obtain ⟨b, hb⟩ := trace_punctual_inverse G hG hψ e (hrT _) hn
  have he : P.directImage.affineLineTraceFunction n = fun y ↦
      -FiniteField.fourierTransform ψ (D.directImage.affineLineTraceFunction n) y :=
    funext (KatzMC.affineLineTraceFunction_fourierPartner hp hn)
  have h := transform_bound P hψ hP hT hrP hrT hn b hb t
  simp only [he, FiniteField.fourierTransform_neg] at h
  rw [fourierTransform_inv_fourierTransform hψ, map_neg,
    norm_neg, map_mul, map_natCast, norm_mul, Complex.norm_natCast, ← Nat.card_eq_fintype_card,
    nat_card_galoisExtension k₀ n hn, Nat.cast_pow] at h
  exact h

end Obstruction

section Partners

open WeilComplex

/-- For a simple middle extension, the only obstruction to a lisse
presentation of the transform is a sheaf supported on finitely many points. -/
theorem exists_fourierPartner_or_punctual (hψ : ψ ≠ 1) (hi : D.sheaf.IsIrreducibleLisse) :
    (∃ E : LisseOnDenseOpen k₀ l, D.IsFourierPartner ψ E) ∨
      ∃ G : WeilSheaf k₀ l (affineLine k₀), G.support.Finite ∧
        Nonempty ((fourierTransform ψ).obj D.middleExtension ≅ toComplex.obj G) := by
  have := D.simple_middleExtension hi
  let P : curvePerverse.FullSubcategory := ⟨(fourierTransform ψ).obj D.middleExtension,
    (isCurvePerverse_fourierTransform_obj_iff ψ hψ _).2 D.isCurvePerverse_middleExtension⟩
  have hs : Simple P := simple_fourierTransform_obj ψ hψ
    ⟨D.middleExtension, D.isCurvePerverse_middleExtension⟩
  rcases (WeilComplex.simple_iff P).mp hs with ⟨G, -, hf, he⟩ | ⟨E, -, he⟩
  · exact .inr ⟨G, hf, he⟩
  · exact .inl ⟨E, he⟩

variable [Fact (ringChar k₀ ≠ 2)]

/-- With input rank at least two, the inverse transform exists for every
intermediate partner, including when that partner has rank one. -/
theorem exists_inverseFourierPartner_of_two_le_finrank (hψ : ψ ≠ 1)
    (hg : D.sheaf.IsGeometricallyIrreducible) {x : D.U.finitePoints}
    (hr : 2 ≤ Module.finrank (PadicAlgCl l) (D.sheaf.stalk x).carrier)
    (hw : D.sheaf.IsPunctuallyPureOfWeight ι w) (hp : D.IsFourierPartner ψ E) :
    ∃ F : LisseOnDenseOpen k₀ l, E.kummerTwist.IsFourierPartner ψ⁻¹ F := by
  have ht := isGeometricallyIrreducible_kummerTwist_sheaf
    (isGeometricallyIrreducible_fourierPartner hψ hg hp)
  rcases exists_fourierPartner_or_punctual (D := E.kummerTwist) (inv_ne_one.mpr hψ)
    (isIrreducibleLisse_of_geometricallyIrreducible ht) with h | ⟨G, hG, ⟨e⟩⟩
  · exact h
  · have h := finrank_le_one_of_punctual_inverse hψ hg hw hp G hG e x
    omega

/-- Unconditional existence for a geometrically irreducible pure input of rank at
least two. Neither the rank nor the nonexceptionality of the intermediate
partner is assumed. Normalization restores the original weight. -/
theorem exists_middleConvolution_geometricallyIrreducible (hψ : ψ ≠ 1)
    (hg : D.sheaf.IsGeometricallyIrreducible) {x : D.U.finitePoints}
    (hr : 2 ≤ Module.finrank (PadicAlgCl l) (D.sheaf.stalk x).carrier)
    (hw : D.sheaf.IsPunctuallyPureOfWeight ι w) :
    ∃ P E : LisseOnDenseOpen k₀ l, D.IsFourierPartner ψ P ∧
      P.sheaf.IsGeometricallyIrreducible ∧ P.sheaf.IsPunctuallyPureOfWeight ι (w + 1) ∧
      P.kummerTwist.sheaf.IsGeometricallyIrreducible ∧
      P.kummerTwist.sheaf.IsPunctuallyPureOfWeight ι (w + 1) ∧
      P.kummerTwist.IsFourierPartner ψ⁻¹ E ∧ KatzMC.IsMiddleConvolutionPartner ψ D E ∧
      E.sheaf.IsGeometricallyIrreducible ∧ E.sheaf.IsPunctuallyPureOfWeight ι (w + 2) ∧
      (KatzMC.normalize E).sheaf.IsGeometricallyIrreducible ∧
      (KatzMC.normalize E).sheaf.IsPunctuallyPureOfWeight ι w := by
  have hne := isFourierNonexceptional_of_geometricallyIrreducible_of_two_le_finrank
    (D := D) hg hr ψ
  obtain ⟨P, hp, hP, hwP, hT, hwT, -⟩ :=
    exists_middleConvolution_of_isFourierNonexceptional hψ hg hne hw
  obtain ⟨E, he⟩ := exists_inverseFourierPartner_of_two_le_finrank hψ hg hr hw hp
  have hmc : KatzMC.IsMiddleConvolutionPartner ψ D E := ⟨P, hp, he⟩
  obtain ⟨hE, hN⟩ := isGeometricallyIrreducible_middleConvolution hψ hg hmc
  have hwE := pure_fourierPartner (inv_ne_one.mpr hψ)
    (isIrreducibleLisse_of_geometricallyIrreducible hT) hwT he
  rw [add_assoc, one_add_one_eq_two] at hwE
  exact ⟨P, E, hp, hP, hwP, hT, hwT, he, hmc, hE, hwE, hN,
    KatzMC.isPunctuallyPureOfWeight_normalize hwE⟩

end Partners

section Counterexample

open QuadraticGauss FiniteField

variable [Fact (ringChar k₀ ≠ 2)]

local notation "Λ" => PadicAlgCl l
local notation "Lₙ" n => galoisExtension k₀ n
local notation "D₀" => shiftKummerDenseOpen k₀ l {0} 0 (Finset.mem_singleton_self 0)

private lemma trace_zero_shift {n : ℕ} (hn : n ≠ 0) [Fintype (Lₙ n)] [DecidableEq (Lₙ n)]
    (t : Lₙ n) (ht : t ≠ 0) :
    (D₀).directImage.affineLineTraceFunction n t = (quadraticChar (Lₙ n) t : Λ) := by
  let v : {x : Lₙ n // ∀ s ∈ ({0} : Finset k₀), x ≠ algebraMap k₀ _ s} := ⟨t, by simpa⟩
  let z := (puncturedAffineLinePointsEquiv k₀ {0} (Lₙ n)).symm v
  have h : (puncturedAffineLinePointsEquiv k₀ {0} _ z).val = t := by
    exact congrArg Subtype.val ((puncturedAffineLinePointsEquiv k₀ {0} _).apply_symm_apply v)
  have he : (AffineSpace.fieldPointsEquiv k₀ (Lₙ n)).symm t =
      (puncturedAffineLineIncl k₀ {0}).mapFieldPoints _ z :=
    (Equiv.symm_apply_eq _).mpr h.symm
  rw [affineLineTraceFunction, he]
  have hv := traceFunction_shiftKummerOnPunctured_extension k₀ l {0} 0
    (Finset.mem_singleton_self _) hn z
  rw [h, map_zero, sub_zero] at hv
  exact (traceFunction_directImage_mapFieldPoints (D₀).j (D₀).sheaf n z).trans hv

private lemma complete_correlation {n : ℕ} (hn : n ≠ 0)
    [Fintype (Lₙ n)] [DecidableEq (Lₙ n)] :
    ∑ t, (D₀).directImage.affineLineTraceFunction n t * (quadraticChar (Lₙ n) (0 - t) : Λ) =
      ((Fintype.card (Lₙ n) : Λ) - 1) * (quadraticChar (Lₙ n) (-1) : Λ) := by
  have h (t : Lₙ n) : (D₀).directImage.affineLineTraceFunction n t *
      (quadraticChar (Lₙ n) (0 - t) : Λ) =
      (quadraticChar (Lₙ n) (-1) : Λ) - if t = 0 then (quadraticChar (Lₙ n) (-1) : Λ) else 0 := by
    by_cases ht : t = 0
    · simp [ht]
    rw [ite_eq_right ht, sub_zero, trace_zero_shift hn t ht, zero_sub, ← neg_one_mul t,
      map_mul (quadraticChar _), Int.cast_mul, mul_left_comm, ← pow_two, ← Int.cast_pow,
      quadraticChar_sq_one ht, Int.cast_one, mul_one]
  simp_rw [h, Finset.sum_sub_distrib]
  simp [sub_mul]

/-- Uniform bound over all extension degrees for a transformed boundary correction. -/
theorem exists_bound_fourierTransform_boundaryCorrection
    (hw : D.sheaf.IsPunctuallyPureOfWeight ι w) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ∀ [Fintype (Lₙ n)] [DecidableEq (Lₙ n)]
      (χ : AddChar k₀ Λ) (x : Lₙ n),
      ‖ι (FiniteField.fourierTransform χ (KatzMC.boundaryCorrection D n) x)‖ ≤
        C * ((Nat.card k₀ : ℝ) ^ (w / 2)) ^ n := by
  classical
  let T := (KatzMC.finite_boundaryPoints D).toFinset
  let d := ∑ z ∈ T, (affineLine k₀ ↘ Spec (.of k₀)).degreeOver z.val
  let R (z : (affineLine k₀).finitePoints) :=
    Module.finrank Λ (D.kummerTwist.boundarySheaf.stalk z).carrier +
      Module.finrank Λ (D.boundarySheaf.stalk z).carrier
  refine ⟨(d : ℝ) * T.sup R, by positivity, ?_⟩
  intro n _ _ χ x
  have hs (t : Lₙ n) (h : finitePointOfFieldPoint ((AffineSpace.fieldPointsEquiv k₀ _).symm t)
      ∉ T) : KatzMC.boundaryCorrection D n t = 0 := by
    by_contra he
    exact h ((KatzMC.finite_boundaryPoints D).mem_toFinset.mpr
      (KatzMC.support_boundaryCorrection D n he))
  rw [mul_assoc]
  refine sparse_transform ι χ T _ hs _ (by positivity) (fun t ↦ ?_) x
  by_cases ht : finitePointOfFieldPoint ((AffineSpace.fieldPointsEquiv k₀ _).symm t) ∈ T
  · refine (KatzMC.norm_boundaryCorrection_le hw n t).trans ?_
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (Finset.le_sup (f := R) ht))
      (by positivity)
  rw [hs t ht, map_zero, norm_zero]
  positivity

omit [Fact (ringChar k₀ ≠ 2)] in
private lemma large_extension (q A C : ℝ) (hq : 1 < q) (ha : 0 ≤ A) (hc : 0 ≤ C) :
    ∃ n : ℕ, n ≠ 0 ∧ A * q ^ n + C * Real.sqrt (q ^ n) <
      Real.sqrt (q ^ n) * (q ^ n - 1) := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ((A + C + 2) ^ 2) hq
  have hs := (Real.lt_sqrt (show 0 ≤ A + C + 2 by positivity)).mpr hn
  refine ⟨n, fun h ↦ ?_, ?_⟩
  · rw [h, pow_zero, Real.sqrt_one] at hs
    linarith
  let s := Real.sqrt (q ^ n)
  have he : s ^ 2 = q ^ n := Real.sq_sqrt (by positivity)
  have h₁ : 1 < s := by unfold s; linarith
  have h₂ : A + C + 2 < s := hs
  have h₃ : s < s ^ 2 := by nlinarith
  change A * q ^ n + C * s < s * (q ^ n - 1)
  rw [← he]
  nlinarith [mul_lt_mul_of_pos_right h₂ (sq_pos_of_pos (show 0 < s by linarith)),
    mul_le_mul_of_nonneg_left h₃.le hc]

private lemma obstruction_of_correlation (hψ : ψ ≠ 1)
    (hg : D.sheaf.IsGeometricallyIrreducible) (hw : D.sheaf.IsPunctuallyPureOfWeight ι 0)
    (hs : ∀ n : ℕ, n ≠ 0 → ∀ [Fintype (Lₙ n)] [DecidableEq (Lₙ n)],
      ∑ t, D.directImage.affineLineTraceFunction n t * (quadraticChar (Lₙ n) (0 - t) : Λ) =
        ((Fintype.card (Lₙ n) : Λ) - 1) * (quadraticChar (Lₙ n) (-1) : Λ)) :
    ¬ KatzMC.IsMiddleConvolutionPartner ψ D E := by
  classical
  rintro ⟨P, hp, he⟩
  have hi := isIrreducibleLisse_of_geometricallyIrreducible hg
  have hP := pure_fourierPartner hψ hi hw hp
  rw [zero_add] at hP
  have hiP := KatzMC.isIrreducibleLisse_fourierPartner hψ hi hp
  have hE := pure_fourierPartner (inv_ne_one.mpr hψ)
    (KatzMC.isIrreducibleLisse_kummerTwist_sheaf P hiP)
    (KatzMC.isPunctuallyPureOfWeight_kummerTwist_sheaf P hP) he
  rw [one_add_one_eq_two] at hE
  let A := Module.finrank Λ (E.directImage.stalk (affineLine.origin k₀)).carrier
  obtain ⟨C, hc, hC⟩ := exists_bound_fourierTransform_boundaryCorrection hP
  have hq : 1 < (Nat.card k₀ : ℝ) := by exact_mod_cast (Finite.one_lt_card (α := k₀))
  obtain ⟨n, hn, hn'⟩ := large_extension _ A C hq (by positivity) hc
  let L := Lₙ n
  have : Finite L := Module.finite_of_finite k₀
  let := Fintype.ofFinite L
  have hL : ringChar L ≠ 2 := by rw [← Algebra.ringChar_eq k₀]; exact Fact.out
  have hb := norm_map_traceFunction_le (E.hasWeightsAtMost_directImage hE.hasWeightsAtMost)
    n ((AffineSpace.fieldPointsEquiv k₀ L).symm 0)
  rw [zero_point, div_self (two_ne_zero : (2 : ℝ) ≠ 0), Real.rpow_one] at hb
  have hb' := hC n ψ⁻¹ 0
  have hroot : Real.sqrt ((Nat.card k₀ : ℝ) ^ n) = ((Nat.card k₀ : ℝ) ^ (1 / 2 : ℝ)) ^ n := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast_mul (by positivity),
      ← Real.rpow_mul_natCast (by positivity), mul_comm (n : ℝ)]
  rw [← hroot] at hb'
  have h := KatzMC.affineLineTraceFunction_middleConvolution_eq_sub hp he hn 0
  rw [fourierTransform_mul_quadraticChar_fourierTransform_galoisExtension Fact.out, hs n hn,
    eq_sub_iff_add_eq] at h
  have hχ : ‖ι (quadraticChar L (-1) : Λ)‖ = 1 := by
    rcases quadraticChar_dichotomy (neg_ne_zero.mpr (one_ne_zero' L)) with h | h <;> simp [h]
  have hm : ‖ι ((Fintype.card L : Λ) - 1)‖ = (Nat.card k₀ : ℝ) ^ n - 1 := by
    rw [map_sub, map_natCast, map_one, ← Complex.ofReal_natCast, ← Complex.ofReal_one,
      ← Complex.ofReal_sub, Complex.norm_real, Real.norm_of_nonneg (by
        exact sub_nonneg.mpr (by exact_mod_cast Fintype.card_pos (α := L))),
      ← Nat.card_eq_fintype_card, nat_card_galoisExtension k₀ n hn, Nat.cast_pow]
  have hh := (norm_add_le (ι (E.directImage.affineLineTraceFunction n 0))
    (ι (FiniteField.fourierTransform ψ⁻¹ (KatzMC.boundaryCorrection P n) 0))).trans
      (add_le_add hb hb')
  rw [← map_add, h, map_mul, norm_mul, norm_quadGaussSum hL
    (inv_ne_one.mpr (AddChar.compTrace_ne_one hψ)), map_mul, norm_mul, hχ, hm, mul_one,
    ← Nat.card_eq_fintype_card, nat_card_galoisExtension k₀ n hn, Nat.cast_pow] at hh
  exact (not_lt_of_ge hh) hn'

/-- The rank-one variant with just the first nonexceptionality test is false.
The quadratic Kummer line passes that test, but its convolution at zero
would grow too rapidly to be the trace of a weight-two middle extension. -/
theorem quadraticKummer_counterexample (hψ : ψ ≠ 1) :
    (D₀).sheaf.IsGeometricallyIrreducible ∧ (D₀).IsFourierNonexceptional ψ ∧
      (∀ x, Module.finrank Λ ((D₀).sheaf.stalk x).carrier = 1) ∧
      (∀ ι : Λ →+* ℂ, (D₀).sheaf.IsPunctuallyPureOfWeight ι 0) ∧
      ∀ E : LisseOnDenseOpen k₀ l, ¬ KatzMC.IsMiddleConvolutionPartner ψ (D₀) E := by
  have hg : (D₀).sheaf.IsGeometricallyIrreducible :=
    isGeometricallyIrreducible_shiftKummer k₀ l {0} 0 (Finset.mem_singleton_self _)
  have hw := isPunctuallyPureOfWeight_shiftKummerOnPunctured k₀ l {0} 0
    (Finset.mem_singleton_self _)
  refine ⟨hg, isFourierNonexceptional_shiftKummer k₀ l {0} 0 (Finset.mem_singleton_self _) hψ,
    finrank_stalk_shiftKummerOnPunctured k₀ l {0} 0 (Finset.mem_singleton_self _), hw, ?_⟩
  obtain ⟨ι⟩ := PadicAlgCl.nonempty_ringHom_complex l
  exact fun E ↦ obstruction_of_correlation (D := D₀) (E := E) hψ hg (hw ι)
    (fun _ hn _ _ ↦ complete_correlation hn)

end Counterexample

end Paley.Arithmetic.FourierGeom
