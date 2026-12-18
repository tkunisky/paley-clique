/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.Toolkit.TannakianAndVariation
import all Paley.Arithmetic.Toolkit.TannakianAndVariation
import all Paley.Arithmetic.Toolkit.GeometricRealization
import all Paley.Arithmetic.Toolkit.TameEulerCurve
import all Paley.Arithmetic.NecklaceSealingComplete
import all Paley.Arithmetic.NecklaceTwistedOrigin
import all Paley.Arithmetic.NecklaceKatzInertia
import all Paley.Arithmetic.NecklaceLocalFourier
import all Paley.Arithmetic.NecklaceKatzSealing
import all Paley.Arithmetic.LocalMonodromyCones
import WeilConjectures.EtaleCohomology.Purity.RealSheaves.BoundaryStalkInvariantsUnconditional
import WeilConjectures.EtaleCohomology.Purity.RealSheaves.WeilFundamentalRepresentationDual
import WeilConjectures.EtaleCohomology.Purity.RealSheaves.WeilFundamentalRepresentationFunctor
import WeilConjectures.WeilSheaf.FourierInversion.TensorLisse

/-!
# Inertia of the starting column

The two fixed roots contribute an even mask at infinity. The remaining shift
has no invariants there, as follows by completing its Euler calculation.
Self-duality then determines the character on the one-dimensional stalk.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

noncomputable section

namespace Paley.Arithmetic.AppendixAWeil

open AlgebraicGeometry CategoryTheory WeilSheaf FiniteField
open Scheme Scheme.FiniteEtale ProEtale WeilGroup
open scoped ProEtale
open MonodromyRecord StabilizerStripping AppendixACofactor AppendixAAdmissible
open AppendixAUnified AppendixAPreparation LegendreSheaf QuadraticGauss TameCurveBound
open NecklaceMC NecklaceLocalFourier NecklaceSealing NecklaceTwistedOrigin
open MellinModTwoEuler UnipotentCG QuadraticVariation

local notation "E" => PadicAlgCl 2

variable {K : Type} [Field K] [Fintype K] [Fact (ringChar K ≠ 2)]
  {S Z : Finset K} {F : WeilSheaf K 2 (puncturedAffineLine K S)}

private theorem shift_zero {y : K} (hy : y ∈ S) :
    infinityRank (shiftKummerOnPunctured K 2 S y hy) = 0 := by
  classical
  let A : Finset K := {y}
  have m : y ∈ A := Finset.mem_singleton_self _
  have h := isLisse_shiftKummerOnPunctured K 2 A y m
  have g := isGeometricallyIrreducible_shiftKummer K 2 A y m
  have c := subsingleton_geometricCoinvariants_shiftKummer K 2 A y m
  have ht := subsingleton_compactlySupportedCohomology_two_of_subsingleton_coinvariants h c
  let D := puncturedDatum A _ h
  have e := completed_euler D (degree_zero _ g c) ht
  have u := compactlySupportedEulerChar_puncturedAffineLine D.sheaf
  have v := compactlySupportedEulerChar_shiftKummer K 2 A y m
  have t : A ⊆ S := Finset.singleton_subset_iff.mpr hy
  have r := NecklaceSealingComplete.infinity_restrict t h
    (isLisse_shiftKummerOnPunctured K 2 S y hy) (first_shift t le_rfl m)
  refine r.symm.trans ?_
  change Module.finrank E (atInfinity D).carrier = 0
  change compactlySupportedEulerChar D.sheaf = compactlySupportedEulerChar D.directImage -
    ∑ a ∈ A, (rationalStalkRank D.directImage a : ℤ) at u
  rw [show compactlySupportedEulerChar D.sheaf = 1 - (A.card : ℤ) from v] at u
  simp only [A, Finset.card_singleton, Nat.cast_one, Finset.sum_singleton] at u
  omega

section Lines

variable {H : Type*} [Group H] {W : ModuleCat.{1} E} [FiniteDimensional E W]

private theorem signs (ρ : Representation E H W) (d : ρ.Equiv ρ.dual)
    (h : Module.finrank E W = 1) (g : H) : ρ g = 1 ∨ ρ g = -1 := by
  obtain ⟨c, hc, -⟩ := LinearMap.existsUnique_eq_smul_id_of_finrank_eq_one h (ρ g)
  have : Nontrivial W := Module.nontrivial_of_finrank_pos (by omega : 0 < Module.finrank E W)
  obtain ⟨v, hv⟩ := exists_ne (0 : W)
  have hd : d v ≠ 0 := d.toLinearEquiv.map_ne_zero_iff.mpr hv
  obtain ⟨w, hw⟩ : ∃ w, d v w ≠ 0 := by
    by_contra! he
    exact hd (LinearMap.ext he)
  have e : d (ρ g v) (ρ g w) = d v w := by
    rw [show d (ρ g v) = ρ.dual g (d v) from LinearMap.congr_fun (d.isIntertwining' g) v]
    change d v (ρ g⁻¹ (ρ g w)) = _
    rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one, one_apply_eq_self]
  rw [hc, LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.id_apply,
    LinearMap.id_apply] at e
  change d.toLinearEquiv (c • v) (c • w) = d.toLinearEquiv v w at e
  rw [map_smul d.toLinearEquiv, LinearMap.smul_apply, map_smul, smul_eq_mul,
    smul_eq_mul, ← mul_assoc] at e
  have ec := mul_right_cancel₀ hw (e.trans (one_mul _).symm)
  rcases sq_eq_one_iff.mp (show c ^ 2 = 1 by rw [sq, ec]) with rfl | rfl <;>
    simp [hc, Module.End.one_eq_id]

private theorem line_action (ρ : Representation E H W) (I : Subgroup H)
    (d : ρ.Equiv ρ.dual) (h : Module.finrank E W = 1) (i : Fin 3)
    (hf : Module.finrank E (Representation.invariants (ρ.comp I.subtype)) =
      if i = 2 then 0 else 1)
    (p : ℕ) (hp : Nat.Coprime p 2) :
    TameAction ρ I p 1 ⟨W, seedEigen i • 1, 2⟩ := by
  have step (g : I) (hg : ρ g = seedEigen i • 1)
      (he : ∀ x : I, ρ x = 1 ∨ ρ x = ρ g) :
      TameAction ρ I p 1 ⟨W, seedEigen i • 1, 2⟩ := by
    refine ⟨g, 2, ⟨by decide, hp, by decide⟩, by rw [hg], fun x => ?_⟩
    rcases he x with t | t
    · rw [t]
      exact ⟨one_mem _, 0, by simp⟩
    rw [t]
    exact ⟨Algebra.subset_adjoin (Set.mem_singleton _), 1, by simp⟩
  by_cases hi : i = 2
  · rw [ite_eq_left hi] at hf
    have hn : ∃ g : I, ρ g ≠ 1 := by
      by_contra! he
      have ht : (Representation.invariants (ρ.comp I.subtype)) = ⊤ := by
        apply top_unique
        intro v _ g
        change ρ g v = v
        rw [he, one_apply_eq_self]
      rw [ht, finrank_top, h] at hf
      contradiction
    obtain ⟨g, hg⟩ := hn
    have eg := (signs ρ d h g).resolve_left hg
    exact step g (by simp [seedEigen, hi, eg]) fun x => (signs ρ d h x).imp_right (·.trans eg.symm)
  rw [ite_eq_right hi] at hf
  have ht := Submodule.eq_top_of_finrank_eq (hf.trans h.symm)
  refine step 1 (by simp [seedEigen, hi]) fun x => Or.inl ?_
  ext v
  have hv : v ∈ (Representation.invariants (ρ.comp I.subtype)) := ht.symm ▸ Submodule.mem_top
  exact hv x

end Lines

local notation "U" => puncturedAffineLine K S
local notation "J" => puncturedAffineLineIncl K S

variable [DecidableEq K]

omit [DecidableEq K] in
private theorem infinity_upper (hf : F.IsLisse) : infinityRank F ≤ genericRank F := by
  let C := ProjectiveLine (Spec (.of K))
  let j := J ≫ chart K
  have : GeometricallyConnected (C ↘ Spec (.of K)) :=
    GeometricallyConnected.of_geometricallyIrreducible _
  have := SmoothOfRelativeDimension.smooth 1 (C ↘ Spec (.of K))
  have : IsCurve (C ↘ Spec (.of K)) :=
    { krullDim_le_one := by
        exact_mod_cast topologicalKrullDim_le_of_smoothOfRelativeDimension (C ↘ Spec (.of K)) 1 }
  have : IsCurve (U ↘ Spec (.of K)) :=
    { krullDim_le_one := by
        exact_mod_cast topologicalKrullDim_le_of_smoothOfRelativeDimension (U ↘ Spec (.of K)) 1 }
  have : ConnectedSpace U :=
    GeometricallyConnected.connectedSpace_of_subsingleton (U ↘ Spec (.of K))
  obtain ⟨s⟩ := (U ↘ Spec (.of K)).nonempty_algebraicClosure_point
  obtain ⟨GU, _, _⟩ := exists_isFundamentalGroup s
  obtain ⟨GC, _, _⟩ := exists_isFundamentalGroup (s ≫ j)
  have hx : (infinity K).val ∉ Set.range j.base := by
    have h : (infinity K).val ∈ Set.range (ProjectiveLine.infinity (Spec (.of K))).base :=
      ⟨_, rfl⟩
    rw [ProjectiveLine.range_infinity] at h
    rintro ⟨x, e⟩
    exact h ⟨(J).base x, e⟩
  have : Smooth (U ↘ Spec (.of K)).geometricFiberToAlgebraicClosure :=
    MorphismProperty.of_isPullback (P := @Smooth) (IsPullback.of_hasPullback _ _)
      (SmoothOfRelativeDimension.smooth 1 (U ↘ Spec (.of K)))
  have := IsRegular.of_smooth (U ↘ Spec (.of K)).geometricFiberToAlgebraicClosure
  have : IrreducibleSpace (U ↘ Spec (.of K)).geometricFiber :=
    (puncturedDatum S F hf).irreducibleSpace_geometricFiber
  obtain ⟨e, I, Φ, dim, -, -, real⟩ := NecklaceKatzInertia.simultaneous j s GU
    (Iso.refl _) GC (infinity K) hx (basePoint S)
  have := (e.functor.obj ⟨F, hf⟩).property.1
  exact (real ⟨F, hf⟩).choose.finrank_eq.trans_le
    ((Submodule.finrank_le _).trans_eq (dim ⟨F, hf⟩))

variable {ψ : AddChar K E} {y : Kˣ} {T : Finset K}

private theorem finite_roots (hψ : ψ ≠ 1) (ht : T ⊆ S) (hn : T.Nonempty)
    (hy : (y : K) ∉ S) (a : K) :
    fixedRank (seedSheaf S T ht y) a = if a ∈ insert (y : K) T then 0 else 1 := by
  have p : Prefix ψ S le_rfl (fun _ => T) y hy (fun _ => ⟨hn, ht⟩) 0 le_rfl
      (shiftKummerOnPunctured K 2 _ y (Finset.mem_insert_self _ _)) := .start
  obtain ⟨P, ho, hp, -⟩ := exists_opens p hψ
  exact first_finite hψ (ht.trans (Finset.subset_insert _ _)) hn
    (Finset.mem_insert_self _ _) (fun e => hy (ht e)) hp ho a

private theorem masked_finite (hψ : ψ ≠ 1) (ht : T ⊆ S) (hn : T.Nonempty)
    (hz : Z ⊆ S) (nz : Z.Nonempty) (hy : (y : K) ∉ S) {a : K}
    (ha : a ∈ S) (ha' : a ∉ Z) :
    fixedRank (maskTwistOnPunctured _ T (ht.trans (Finset.subset_insert _ _))
      (seedSheaf S Z hz y)) a = if a ∈ T then 0 else 1 := by
  let R := insert (y : K) S
  let m := hz.trans (Finset.subset_insert (y : K) S)
  let t := ht.trans (Finset.subset_insert (y : K) S)
  have hs := isLisse_shiftKummerOnPunctured K 2 R y (Finset.mem_insert_self _ _)
  have hd : a ≠ (y : K) := fun e => hy (e ▸ ha)
  have he : fixedRank (seedSheaf S T ht y) a = if a ∈ T then 0 else 1 := by
    rw [finite_roots hψ ht hn hy]
    simp only [Finset.mem_insert, hd, false_or]
  refine Eq.trans ?_ ((outside_mask m nz (isLisse_maskTwistOnPunctured R T t hs) ha').trans he)
  rw [fixedRank, point_rank, point_rank]
  have : SmoothOfRelativeDimension 1 (affineLine K ↘ Spec (.of K)) := by
    simpa using AffineSpace.smoothOfRelativeDimension_over PUnit.{1} (Spec (.of K))
  have := SmoothOfRelativeDimension.smooth 1 (affineLine K ↘ Spec (.of K))
  have : GeometricallyConnected (affineLine K ↘ Spec (.of K)) :=
    GeometricallyConnected.of_geometricallyIrreducible _
  have : IsCurve (affineLine K ↘ Spec (.of K)) :=
    { krullDim_le_one := by
        exact_mod_cast topologicalKrullDim_le_of_smoothOfRelativeDimension
          (affineLine K ↘ Spec (.of K)) 1 }
  have : IsCurve (puncturedAffineLine K R ↘ Spec (.of K)) :=
    { krullDim_le_one := by
        exact_mod_cast topologicalKrullDim_le_of_smoothOfRelativeDimension
          (puncturedAffineLine K R ↘ Spec (.of K)) 1 }
  have : ConnectedSpace (puncturedAffineLine K R) :=
    GeometricallyConnected.connectedSpace_of_subsingleton (puncturedAffineLine K R ↘ Spec (.of K))
  exact swap_rank (puncturedAffineLineIncl K R) (linePoint a)
    (NecklaceKatzInertia.missing (Finset.mem_insert_of_mem ha)) (basePoint R)
    (isLisse_maskKummerOnPunctured K 2 R T t) (isLisse_maskKummerOnPunctured K 2 R Z m) hs

private theorem masked_infinity (hψ : ψ ≠ 1) (ht : T ⊆ S) (hn : T.Nonempty)
    (hz : Z ⊆ S) (nz : Z.Nonempty) (ez : Even Z.card) (hy : (y : K) ∉ S) :
    infinityRank (maskTwistOnPunctured _ T (ht.trans (Finset.subset_insert _ _))
      (seedSheaf S Z hz y)) = if Odd T.card then 1 else 0 := by
  let R := insert (y : K) S
  let m := hz.trans (Finset.subset_insert (y : K) S)
  let t := ht.trans (Finset.subset_insert (y : K) S)
  have hs := isLisse_shiftKummerOnPunctured K 2 R y (Finset.mem_insert_self _ _)
  have : GeometricallyConnected (ProjectiveLine (Spec (.of K)) ↘ Spec (.of K)) :=
    GeometricallyConnected.of_geometricallyIrreducible _
  let C := ProjectiveLine (Spec (.of K))
  have := SmoothOfRelativeDimension.smooth 1 (C ↘ Spec (.of K))
  have : IsCurve (C ↘ Spec (.of K)) :=
    { krullDim_le_one := by
        exact_mod_cast topologicalKrullDim_le_of_smoothOfRelativeDimension (C ↘ Spec (.of K)) 1 }
  have : IsCurve (puncturedAffineLine K R ↘ Spec (.of K)) :=
    { krullDim_le_one := by
        exact_mod_cast topologicalKrullDim_le_of_smoothOfRelativeDimension
          (puncturedAffineLine K R ↘ Spec (.of K)) 1 }
  have : ConnectedSpace (puncturedAffineLine K R) :=
    GeometricallyConnected.connectedSpace_of_subsingleton (puncturedAffineLine K R ↘ Spec (.of K))
  have h := isLisse_maskTwistOnPunctured R T t hs
  refine (swap_rank (puncturedAffineLineIncl K R ≫ chart K) (infinity K)
    outside_chart (basePoint R) (isLisse_maskKummerOnPunctured K 2 R T t)
    (isLisse_maskKummerOnPunctured K 2 R Z m) hs).trans
    ((NecklaceSealingComplete.even_infinity hψ m nz ez h).trans ?_)
  change infinityRank (seedSheaf S T ht y) = _
  split
  next ho =>
    have hp : 0 < infinityRank (seedSheaf S T ht y) := product_pos hψ hy ht hn ho
    have hu := (infinity_upper h).trans_eq
      ((finrank_stalk_maskTwistOnPunctured R T t _ _).trans
        (finrank_stalk_shiftKummerOnPunctured K 2 R y _ _))
    exact le_antisymm hu hp
  next ho =>
    exact (NecklaceSealingComplete.even_infinity hψ t hn (Nat.not_odd_iff_even.mp ho) hs).trans
      (shift_zero (Finset.mem_insert_self _ _))

private theorem seed_dual (hz : Z ⊆ S) (hy : (y : K) ∉ S)
    (hf : (seedSheaf S Z hz y).IsLisse) :
    Nonempty ((seedSheaf S Z hz y).dual hf ≅ seedSheaf S Z hz y) := by
  let R := insert (y : K) S
  let D := insert (y : K) Z
  have ht : D ⊆ R := Finset.insert_subset_insert _ hz
  have m : (y : K) ∈ D := Finset.mem_insert_self _ _
  have he : D.erase (y : K) = Z := Finset.erase_insert (fun h => hy (hz h))
  have e : Nonempty (seedSheaf S Z hz y ≅ maskKummerOnPunctured K 2 R D ht) := by
    have aux (A : Finset K) (ha : A ⊆ R) (eq : A = Z) :
        Nonempty ((firstInput ha (ht m)).sheaf ≅ maskKummerOnPunctured K 2 R D ht) →
          Nonempty (seedSheaf S Z hz y ≅ maskKummerOnPunctured K 2 R D ht) := by
      subst A
      exact id
    exact aux _ ((Finset.erase_subset _ _).trans ht) he
      (NecklaceSealingComplete.split_root ht m _)
  have h := isLisse_maskKummerOnPunctured K 2 R D ht
  exact ⟨dualIsoOfIso e.some hf h ≪≫
    (nonempty_iso_dual_maskKummerOnPunctured K 2 R D ht).some ≪≫ e.some.symm⟩

omit [DecidableEq K] [Fintype K] in
private theorem chart_rank [Finite K] {X Y D : Scheme} [X.Over (Spec (.of K))]
    [Y.Over (Spec (.of K))] [D.Over (Spec (.of K))]
    (j : X ⟶ Y) (a : Y ⟶ D) [IsOpenImmersion a] [a.IsOver (Spec (.of K))]
    (G : WeilSheaf K 2 D) (H : WeilSheaf K 2 Y) (e : (upperStar a).obj G ≅ H)
    (x : Y.finitePoints) (hx : x.val ∉ Set.range j.base) :
    ∃ z : D.finitePoints, z.val = a x.val ∧ z.val ∉ Set.range (j ≫ a).base ∧
      Module.finrank E (G.stalk z).carrier = Module.finrank E (H.stalk x).carrier := by
  refine ⟨⟨a.base x.val, a.map_mem_finitePoints x.property⟩, rfl, ?_, ?_⟩
  · rintro ⟨u, e⟩
    exact hx ⟨u, a.isOpenEmbedding.injective e⟩
  exact (WeilSheaf.finrank_stalk_upperStar a G x).symm.trans
    (nonempty_equiv_stalk_of_iso e x).some.toLinearEquiv.finrank_eq

omit [DecidableEq K] in
private theorem mark_point (hm : punctures K ⊆ S) (i : Fin 3) :
    ∃ x : (ProjectiveLine (Spec (.of K))).finitePoints, x.val = mark K i ∧
      x.val ∉ Set.range (J ≫ chart K).base ∧
      Module.finrank E (((directImage (J ≫ chart K)).obj F).stalk x).carrier =
        markedRank F i := by
  by_cases hi : i = 2
  · refine ⟨infinity K, by simp [mark, hi], ?_, by simp [markedRank, hi, infinityRank]⟩
    have h : (infinity K).val ∈ Set.range (ProjectiveLine.infinity (Spec (.of K))).base :=
      ⟨_, rfl⟩
    rw [ProjectiveLine.range_infinity] at h
    rintro ⟨x, e⟩
    exact h ⟨(J).base x, e⟩
  let a : K := if i = 0 then 0 else 1
  have ha : a ∈ S := hm (by unfold a; split <;> simp [punctures])
  rw [mark, ite_eq_right hi, markedRank, ite_eq_right hi, fixedRank, point_rank]
  exact chart_rank J (chart K) _ _ (NecklaceTwistedOrigin.restrict J (chart K) F).some
    (linePoint a) (NecklaceKatzInertia.missing ha)

omit [DecidableEq K] in
private theorem generator_line (hm : punctures K ⊆ S) (hf : F.IsLisse)
    (hr : genericRank F = 1) (hd : Nonempty (F.dual hf ≅ F)) (i : Fin 3)
    (hi : markedRank F i = if i = 2 then 0 else 1) :
    ∃ A : LocalOperator, GeneratorAt hf i A ∧ A.exponent = 2 ∧
      A.action = seedEigen i • 1 ∧ Module.finrank E A.space = 1 ∧
      FiniteDimensional E A.space := by
  let C := ProjectiveLine (Spec (.of K))
  let p := C ↘ Spec (.of K)
  let q := U ↘ Spec (.of K)
  have : GeometricallyConnected p := GeometricallyConnected.of_geometricallyIrreducible _
  have : ConnectedSpace C := GeometricallyConnected.connectedSpace_of_subsingleton p
  have : IsCurve p :=
    { krullDim_le_one := by
        exact_mod_cast topologicalKrullDim_le_of_smoothOfRelativeDimension p 1 }
  have : IsCurve q :=
    { krullDim_le_one := by
        exact_mod_cast topologicalKrullDim_le_of_smoothOfRelativeDimension q 1 }
  have : ConnectedSpace U := GeometricallyConnected.connectedSpace_of_subsingleton q
  have : Smooth p := SmoothOfRelativeDimension.smooth 1 _
  have : Smooth q.geometricFiberToAlgebraicClosure :=
    MorphismProperty.of_isPullback (P := @Smooth) (IsPullback.of_hasPullback _ _)
      (SmoothOfRelativeDimension.smooth 1 q)
  have := IsRegular.of_smooth q.geometricFiberToAlgebraicClosure
  have : IrreducibleSpace (U ↘ Spec (.of K)).geometricFiber :=
    (puncturedDatum S F hf).irreducibleSpace_geometricFiber
  have : ConnectedSpace (U ↘ Spec (.of K)).geometricFiber := inferInstance
  let j := J ≫ chart K
  obtain ⟨x, ex, hx, rx⟩ := mark_point (F := F) hm i
  obtain ⟨s⟩ := q.nonempty_algebraicClosure_point
  obtain ⟨G, _, _⟩ := exists_isFundamentalGroup s
  obtain ⟨GC, _, _⟩ := exists_isFundamentalGroup (s ≫ j)
  let W := ofFundamentalGroup q s G
  let M := universalLisseMonodromy 2 q.geometricFiber K
  obtain ⟨B₀⟩ := nonempty_basePointData W
  obtain ⟨ξ, hξ⟩ := exists_comp_eq_of_weaklyEtale_of_surjective (UniversalCover.proj B₀.t)
    (UniversalCover.surjective_proj B₀.t) (genericGeomPoint q j)
  let B := BasePointData.ofLift j s G B₀ ξ hξ
  let z : ↥((Set.range j.base)ᶜ) := ⟨mark K i, ex ▸ hx⟩
  let I := boundaryInertia (p := p) (pU := q) j s G z
  let ρ := fundamentalRep M B.weilMonodromyData F hf
  let V₀ := LisseMonodromy.StalkSpace B.t (F.toLisse hf)
  obtain ⟨e, ho, -, -, -, he⟩ := exists_equivalence_isLisse_of_lisseMonodromy W 2 M B
    (universalLisseMonodromy_isEquivalenceAt 2 _ K B.t)
  have u := (ho ⟨F, hf⟩ (basePoint S)).choose.trans (he ⟨F, hf⟩).choose
  have dim : Module.finrank E V₀ = 1 := u.finrank_eq.symm.trans hr
  have := Module.Finite.equiv u
  let X : LisseWeilSheaf K 2 U := ⟨F, hf⟩
  let Y : LisseWeilSheaf K 2 U := ⟨F.dual hf, hf.dual⟩
  let b : X ≅ Y := ObjectProperty.isoMk _ hd.some.symm
  let d : ρ.Equiv ρ.dual :=
    (Representation.equivOfIso ((fundamentalRepFunctor M B.weilMonodromyData).mapIso b)).trans
      (nonempty_equiv_fundamentalRep_dual B.weilMonodromyData F hf).some
  obtain ⟨γ, n, hγ, ⟨N⟩⟩ := exists_boundaryNeighbourhood_conj j s G (Iso.refl _) GC z x ex
  obtain ⟨L, hL, rL, eL⟩ := exists_linearMap_stalk_directImage_fundamentalRep_conj j s G
    (Iso.refl _) GC B₀ ξ hξ F hf z x ex hγ N
  obtain ⟨a, -⟩ := Representation.exists_linearEquiv_invariants_of_conj ρ ρ
    (LinearEquiv.refl E V₀) (fun _ _ => rfl) I (⟨_, hγ⟩ : weilGroup q s G)
    (boundaryResidueFrobenius j s G (comp_over j _) (Iso.refl _) GC z) L hL rL _ eL
  have hp := (Nat.coprime_primes (CharP.char_is_prime K (ringChar K)) Nat.prime_two).mpr
    (Fact.out : ringChar K ≠ 2)
  have act := line_action (W := ModuleCat.of E V₀) ρ I d dim i
    (a.finrank_eq.symm.trans (rx.trans hi)) _ hp
  refine ⟨⟨ModuleCat.of E V₀, seedEigen i • 1, 2⟩, ?_, rfl, rfl, dim, inferInstance⟩
  exact ⟨z.property, s, G, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, B, by simpa only [hr] using act⟩

open AppendixASheaf AppendixAGeomChain AppendixAColumnL2

namespace SeedBoundaryPush

/-- Each twist selects the trivial or quadratic sector at each of the three marks. -/
theorem seed_markedRank (hz : Z ⊆ S) (y : Kˣ) (hy : (y : K) ∉ S)
    (hc : Z.card = 2) (hm : punctures K ⊆ S) (ho : Disjoint Z (punctures K))
    (m : Fin 4) (i : Fin 3) :
    markedRank (twist (hm.trans (Finset.subset_insert _ _)) (seedSheaf S Z hz y) m) i =
      if evenSign m i = (if i = 2 then 1 else 0) then 1 else 0 := by
  obtain ⟨ψ, hψ⟩ := AddChar.exists_ne_one_of_isAlgClosed K E (by
    rw [ringChar.eq_zero]
    exact (CharP.char_is_prime K (ringChar K)).ne_zero.symm)
  have nz : Z.Nonempty := Finset.card_pos.mp (by omega)
  have ez : Even Z.card := by rw [hc]; decide
  have hz' (a : K) (ha : a ∈ punctures K) : a ∉ Z := Finset.disjoint_right.mp ho ha
  have fin (a : K) (ha : a ∈ punctures K) : fixedRank (seedSheaf S Z hz y) a = 1 := by
    rw [finite_roots hψ hz nz hy, ite_eq_right]
    exact fun e => (Finset.mem_insert.mp e).elim (fun h => hy (h ▸ hm ha)) (hz' a ha)
  have ha : (0 : K) ∈ punctures K := by simp [punctures]
  have hb : (1 : K) ∈ punctures K := by simp [punctures]
  by_cases h : m = 0
  · subst m
    have inf : infinityRank (seedSheaf S Z hz y) = 0 :=
      (NecklaceSealingComplete.even_infinity hψ (hz.trans (Finset.subset_insert _ _)) nz ez
        (isLisse_shiftKummerOnPunctured K 2 _ y (Finset.mem_insert_self _ _))).trans
          (shift_zero (Finset.mem_insert_self _ _))
    rw [twist, ite_eq_left rfl]
    fin_cases i <;> simp [markedRank, evenSign, fin _ ha, fin _ hb, inf]
  have ht := (roots_sub K m).trans hm
  have hn : (roots K m).Nonempty := by
    fin_cases m
    · exact (h rfl).elim
    · exact ⟨1, Finset.mem_singleton_self _⟩
    · exact ⟨0, Finset.mem_singleton_self _⟩
    · exact ⟨0, ha⟩
  have f (a : K) := masked_finite hψ ht hn hz nz hy (a := a)
  have g := masked_infinity hψ ht hn hz nz ez hy
  have f₀ := f _ (hm ha) (hz' _ ha)
  have f₁ := f _ (hm hb) (hz' _ hb)
  rw [twist, ite_eq_right h, markedRank]
  split
  next hi =>
    rw [g]
    subst i
    fin_cases m <;> first | exact (h rfl).elim |
      simp [roots, fin4ToMask, maskSet, punctures, evenSign, Nat.odd_iff]
  next hi =>
    split
    next he =>
      rw [f₀]
      subst i
      fin_cases m <;> first | exact (h rfl).elim |
        simp [roots, fin4ToMask, maskSet, punctures, evenSign]
    next he =>
      rw [f₁, show i = 1 by omega]
      fin_cases m <;> first | exact (h rfl).elim |
        simp [roots, fin4ToMask, maskSet, punctures, evenSign]

private theorem scalar_basis (A : LocalOperator) (i : Fin 3)
    (ha : A.action = seedEigen i • 1) (hr : Module.finrank E A.space = 1)
    [FiniteDimensional E A.space] :
    ∃ b : A.space ≃ₗ[E] (Unit → V E 1),
      ∀ x a, b (A.action x) a = seedEigen i • UnipotentCG.T E 1 (b x a) := by
  obtain ⟨b⟩ := FiniteDimensional.nonempty_linearEquiv_of_finrank_eq
    (show Module.finrank E A.space = Module.finrank E (Unit → V E 1) by
      simp [hr, V, Module.finrank_pi_fintype])
  refine ⟨b, fun x a => ?_⟩
  have ht (v : V E 1) : UnipotentCG.T E 1 v = v := by
    ext j
    fin_cases j
    simp [UnipotentCG.T, N]
  rw [ha, LinearMap.smul_apply, one_apply_eq_self, map_smul, ht]
  rfl

private theorem scalar_nullity (A : LocalOperator) (i : Fin 3)
    (b : A.space ≃ₗ[E] (Unit → V E 1))
    (hb : ∀ x a, b (A.action x) a = seedEigen i • UnipotentCG.T E 1 (b x a))
    (he : A.exponent = 2) (m : Fin 4) :
    A.nullity (evenSign m i) 1 =
      if evenSign m i = (if i = 2 then 1 else 0) then 1 else 0 := by
  apply Nat.cast_injective (R := ℤ)
  have hs : ∀ _ : Unit, seedEigen i ^ A.exponent = 1 := by
    intro
    rw [he]
    unfold seedEigen
    split <;> norm_num
  rw [split_samples i A (fun _ : Unit => 0) (fun _ => seedEigen i) b hb
    (by rw [he]; decide) hs]
  have hn : (-1 : E) ≠ 1 := by norm_num
  fin_cases i <;> fin_cases m <;>
    simp [evenSign, sample, truncation, seedEigen, UnipotentCG.sector, hn]

/-- The seed has scalar inertia actions $1,1,-1$, all with common exponent two. -/
theorem seedBoundary_nonempty (hz : Z ⊆ S) (y : Kˣ) (hy : (y : K) ∉ S)
    (hc : Z.card = 2) (hm : punctures K ⊆ S) (ho : Disjoint Z (punctures K)) :
    Nonempty (SeedBoundary (hm.trans (Finset.subset_insert _ _))
      (isLisse_maskTwistOnPunctured _ Z (hz.trans (Finset.subset_insert _ _))
        (isLisse_shiftKummerOnPunctured K 2 _ y (Finset.mem_insert_self _ _)))) := by
  have hf : (seedSheaf S Z hz y).IsLisse :=
    isLisse_maskTwistOnPunctured _ _ _ (isLisse_shiftKummerOnPunctured _ _ _ _ _)
  have hr : genericRank (seedSheaf S Z hz y) = 1 :=
    (finrank_stalk_maskTwistOnPunctured _ _ _ _ _).trans
      (finrank_stalk_shiftKummerOnPunctured K 2 _ y _ _)
  have ranks := seed_markedRank hz y hy hc hm ho
  have hi (i : Fin 3) : markedRank (seedSheaf S Z hz y) i = if i = 2 then 0 else 1 := by
    have h := ranks 0 i
    rw [twist, ite_eq_left rfl] at h
    fin_cases i <;> exact h
  choose A hg he ha hd hfd using fun i => generator_line
    (hm.trans (Finset.subset_insert _ _)) hf hr (seed_dual hz hy hf) i (hi i)
  choose b hb using fun i => @scalar_basis (A i) i (ha i) (hd i) (hfd i)
  exact ⟨⟨A, fun i => ⟨hg i, fun m =>
    (scalar_nullity (A i) i (b i) (hb i) (he i) m).trans (ranks m i).symm⟩, b, hb, he⟩⟩

/-- Choose the three inertia operators on the geometric stalks of the seed. -/
def seedBoundary (hz : Z ⊆ S) (y : Kˣ) (hy : (y : K) ∉ S)
    (hc : Z.card = 2) (hm : punctures K ⊆ S) (ho : Disjoint Z (punctures K)) :
    SeedBoundary (hm.trans (Finset.subset_insert _ _))
      (isLisse_maskTwistOnPunctured _ Z (hz.trans (Finset.subset_insert _ _))
        (isLisse_shiftKummerOnPunctured K 2 _ y (Finset.mem_insert_self _ _))) :=
  Classical.choice (seedBoundary_nonempty hz y hy hc hm ho)

/-- The starting column requires no local comparison hypotheses. -/
theorem seed_column_unconditional (ι : E →+* ℂ) (hq : Fintype.card K % 4 = 1)
    {Z : Finset K} (hz : Z ⊆ S) (y : Kˣ)
    (hy : (y : K) ∉ S) (hc : Z.card = 2) (hm : punctures K ⊆ S)
    (ho : Disjoint Z (punctures K)) :
    Stage ι (seedSheaf S Z hz y) seedRecord ∧ UniformReduction (seedSheaf S Z hz y) ∧
    Prepare ι hq y (seedMatrix S Z) (S.card + 2) (1 / Fintype.card K)
      (movingTrace ι (seedSheaf S Z hz y)) :=
  seed_column ι hq hz y hy hc hm ho (seedBoundary hz y hy hc hm ho)

end SeedBoundaryPush

end Paley.Arithmetic.AppendixAWeil
