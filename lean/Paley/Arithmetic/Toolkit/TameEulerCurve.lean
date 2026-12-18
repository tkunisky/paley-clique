/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.Toolkit.WeilSheafMonodromyRecord
public import WeilConjectures.WeilSheaf.LowerShriekForget
import all Paley.Arithmetic.TameRiemannHurwitz
import all Paley.Arithmetic.Toolkit.MovingBettiControl
import all Paley.Arithmetic.TameEulerChar
import all Paley.Arithmetic.NecklaceKatzSealing
import all Paley.Arithmetic.NecklaceMiddleConvStep
import all Paley.Arithmetic.NecklaceTwistedOrigin
import all Paley.Arithmetic.MellinModTwoEuler

/-!
# Euler formulas for local systems on punctured lines

The tame specialization of Fu, Corollary 10.2.7, has coefficient
$2 - (1 + |S|)$ because the boundary includes infinity.
We work with the numerical identity itself. Its additivity requires no lissity.
For parabolic cohomology, degree zero must vanish on the completion.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

noncomputable section

namespace Paley.Arithmetic.AppendixAWeil

open AlgebraicGeometry CategoryTheory Limits WeilSheaf
open TameCurveBound TameEulerChar QuadraticGauss QuadraticKummer MellinSheaf LegendreSheaf
open NecklaceMC NecklaceSealing NecklaceTwistedOrigin MellinModTwoEuler MonodromyRecord
open scoped ProEtale
open AppendixAColumnL2 NecklaceLocalFourier

local notation "E" => PadicAlgCl 2

variable {K : Type} [Field K] [Fintype K] [Fact (ringChar K ≠ 2)] {S T : Finset K}
local notation "U" => puncturedAffineLine K S
local notation "J" => puncturedAffineLineIncl K S
variable {F G : WeilSheaf K 2 (puncturedAffineLine K S)}

theorem tameEuler_constant (S : Finset K) :
    TameEuler (adicConstant K 2 (puncturedAffineLine K S)) := by
  have hr : genericRank (adicConstant K 2 (puncturedAffineLine K S)) = 1 :=
    ProEtale.finrank_geometricStalkFunctor_unit
      ((puncturedAffineLine K S ↘ Spec (.of K)).geometricFiberPointOfFinitePoint (basePoint S))
  rw [TameEuler, hr, Nat.cast_one, mul_one,
    compactlySupportedEulerChar_adicConstant_puncturedAffineLine]

theorem tameEuler_quadratic (f : U ⟶ gmScheme K) [f.IsOver (Spec (.of K))] :
    TameEuler (quadraticKummerPullback 2 f) := by
  rw [TameEuler, genericRank, finrank_stalk_quadraticKummerPullback, Nat.cast_one, mul_one,
    eulerChar_quadraticKummerPullback_at_two,
    compactlySupportedEulerChar_adicConstant_puncturedAffineLine]

theorem tameEuler_maskLine (h : T ⊆ S) :
    TameEuler (maskKummerOnPunctured K 2 S T h) :=
  tameEuler_quadratic _

theorem tameEuler_parameter (η : MulChar K E) :
    TameEuler (S := punctures K) (parameterLine K 2 η) := by
  have hr := (finrank_stalk_upperStar (parameterMap K) (kummerSheaf K 2 η)
    (basePoint (punctures K))).trans (finrank_stalk_kummerSheaf K 2 η _)
  have h : (punctures K).card = 2 := by simp [punctures]
  unfold TameEuler genericRank parameterLine
  refine (TameRH.eulerChar_parameterLine K 2 η).trans ?_
  rw [hr, h]
  decide

theorem tameEuler_iso (e : F ≅ G) : TameEuler F ↔ TameEuler G := by
  rw [TameEuler, TameEuler, compactlySupportedEulerChar_congr e, genericRank,
    (nonempty_equiv_stalk_of_iso e (basePoint S)).some.toLinearEquiv.finrank_eq]
  rfl

theorem tameEuler_constantTwist (b : Eˣ) : TameEuler (F.constantTwist b) ↔ TameEuler F := by
  have he : compactlySupportedEulerChar (F.constantTwist b) = compactlySupportedEulerChar F :=
    eulerChar_constantTwist F b
  rw [TameEuler, TameEuler, he, genericRank,
    (nonempty_equiv_stalk_constantTwist F b (basePoint S)).some.toLinearEquiv.finrank_eq]
  rfl

theorem tameEuler_filtration (h : (ObjectProperty.filtrationClosure
    (TameEuler (K := K) (S := S))) F) : TameEuler F :=
  eulerChar_of_filtration (basePoint S) (c := 1 - (S.card : ℤ)) (fun _ ht ↦ ht) h

theorem tameEuler_quadraticFiltration (h : (quadraticFactor K 2 S).filtrationClosure F) :
    TameEuler F :=
  eulerChar_of_quadraticFiltration (basePoint S) h

private theorem third_iso {A : Type*} [Category* A] [Abelian A] {C : ShortComplex A}
    (h : C.ShortExact) : Nonempty (cokernel C.f ≅ C.X₃) :=
  ⟨(cokernelIsCokernel C.f).coconePointUniqueUpToIso h.gIsCokernel⟩

theorem genericRank_exact {C : ShortComplex (WeilSheaf K 2 (puncturedAffineLine K S))}
    (h : C.ShortExact) : genericRank C.X₂ = genericRank C.X₁ + genericRank C.X₃ := by
  have := h.mono_f
  obtain ⟨e⟩ := third_iso h
  unfold genericRank
  refine (rank_mono (basePoint S) C.f).trans (congrArg (_ + ·) ?_)
  exact (nonempty_equiv_stalk_of_iso e (basePoint S)).some.toLinearEquiv.finrank_eq

/-- The discrepancy is additive, so any two terms determine the third. -/
theorem euler_difference_exact {C : ShortComplex (WeilSheaf K 2 (puncturedAffineLine K S))}
    (h : C.ShortExact) :
    eulerChar C.X₂ - (1 - (S.card : ℤ)) * genericRank C.X₂ =
      eulerChar C.X₁ - (1 - (S.card : ℤ)) * genericRank C.X₁ +
      (eulerChar C.X₃ - (1 - (S.card : ℤ)) * genericRank C.X₃) := by
  rw [eulerChar_shortExact h, genericRank_exact h, Nat.cast_add, mul_add]
  ring

theorem tameEuler_exact {C : ShortComplex (WeilSheaf K 2 (puncturedAffineLine K S))}
    (h : C.ShortExact) (hl : TameEuler C.X₁) (hr : TameEuler C.X₃) : TameEuler C.X₂ := by
  apply sub_eq_zero.mp
  exact (euler_difference_exact h).trans (by
    rw [sub_eq_zero.mpr hl, sub_eq_zero.mpr hr, add_zero])

theorem tameEuler_quotient_iff {C : ShortComplex (WeilSheaf K 2 (puncturedAffineLine K S))}
    (h : C.ShortExact) (hl : TameEuler C.X₁) : TameEuler C.X₃ ↔ TameEuler C.X₂ := by
  have e := euler_difference_exact h
  rw [sub_eq_zero.mpr hl, zero_add] at e
  unfold eulerChar at e
  rw [TameEuler, TameEuler, ← sub_eq_zero, ← e, sub_eq_zero]

theorem tameEuler_subobject_iff {C : ShortComplex (WeilSheaf K 2 (puncturedAffineLine K S))}
    (h : C.ShortExact) (hr : TameEuler C.X₃) : TameEuler C.X₁ ↔ TameEuler C.X₂ := by
  have e := euler_difference_exact h
  rw [sub_eq_zero.mpr hr, add_zero] at e
  unfold eulerChar at e
  rw [TameEuler, TameEuler, ← sub_eq_zero, ← e, sub_eq_zero]

private theorem split_exact {A : Type*} [Category* A] [Preadditive A]
    [HasZeroObject A] [HasBinaryBiproducts A] (P : A → Prop)
    (ext : ∀ C : ShortComplex A, C.ShortExact → P C.X₁ → P C.X₃ → P C.X₂)
    {X Y : A} (hx : P X) (hy : P Y) : P (X ⊞ Y) := by
  let C := ShortComplex.mk (biprod.inl : X ⟶ X ⊞ Y) biprod.snd biprod.inl_snd
  have h : C.Splitting :=
    ⟨biprod.fst, biprod.inr, biprod.inl_fst, biprod.inr_snd, biprod.total⟩
  exact ext C h.shortExact hx hy

theorem TameEuler.biprod (hf : TameEuler F) (hg : TameEuler G) : TameEuler (F ⊞ G) :=
  split_exact TameEuler (fun _ ↦ tameEuler_exact) hf hg

theorem genericRank_pullback (f : puncturedAffineLine K T ⟶ U) [f.IsOver (Spec (.of K))]
    (hf : F.IsLisse) : genericRank ((upperStar f).obj F) = genericRank F := by
  have : IrreducibleSpace (U ↘ Spec (.of K)).geometricFiber :=
    (puncturedDatum S F hf).irreducibleSpace_geometricFiber
  unfold genericRank
  rw [finrank_stalk_upperStar]
  exact ProEtale.IsAdicLisseSheaf.finrank_geometricStalkFunctor_eq hf _ _

theorem euler_restrict (h : S ⊆ T) (hf : F.IsLisse) :
    eulerChar ((upperStar (punctureInclusion h)).obj F) =
      eulerChar F - ((T.card : ℤ) - S.card) * genericRank F := by
  rw [← genericRank_pullback (punctureInclusion h) hf]
  exact eulerChar_restrict_aux h hf (basePoint T)

theorem tameEuler_restrict (h : S ⊆ T) (hf : F.IsLisse) :
    TameEuler ((upperStar (punctureInclusion h)).obj F) ↔ TameEuler F := by
  unfold TameEuler
  rw [genericRank_pullback _ hf, show compactlySupportedEulerChar _ = _ from euler_restrict h hf,
    sub_eq_iff_eq_add]
  ring_nf

theorem tameEuler_parameter_restrict (h : punctures K ⊆ S) (η : MulChar K E) :
    TameEuler ((upperStar (punctureInclusion h)).obj (parameterLine K 2 η)) :=
  (tameEuler_restrict h (isLisse_parameterLine K 2 η)).mpr (tameEuler_parameter η)

theorem tameEuler_automorphism (f : U ⟶ U) [f.IsOver (Spec (.of K))] [IsIso f]
    (hf : F.IsLisse) : TameEuler ((upperStar f).obj F) ↔ TameEuler F := by
  rw [TameEuler, TameEuler, genericRank_pullback _ hf,
    compactlySupportedEulerChar_upperStar_of_isIso]

theorem tameEuler_perm (π : Equiv.Perm (Fin 3))
    {A : WeilSheaf K 2 (puncturedAffineLine K (punctures K))} (ha : A.IsLisse) :
    TameEuler (S := punctures K) (AppendixAS3.openPermSheaf π A) ↔ TameEuler A := by
  have : IrreducibleSpace (legendreBase K ↘ Spec (.of K)).geometricFiber :=
    (puncturedDatum (punctures K) A ha).irreducibleSpace_geometricFiber
  have hr : ∀ y, Module.finrank E (A.stalk y).carrier = genericRank A :=
    fun y ↦ ProEtale.IsAdicLisseSheaf.finrank_geometricStalkFunctor_eq ha
      ((legendreBase K ↘ Spec (.of K)).geometricFiberPointOfFinitePoint y)
      ((legendreBase K ↘ Spec (.of K)).geometricFiberPointOfFinitePoint (basePoint _))
  have h := AppendixAS3.finrank_stalk_openPermSheaf π hr (basePoint (punctures K))
  rw [TameEuler, TameEuler, genericRank, h, AppendixAS3.openPermSheaf,
    compactlySupportedEulerChar_upperStar_of_isIso (AppendixAS3.mobiusPerm K π⁻¹).asIso.hom]

open Endofunctor in
/-- Frobenius changes the action on cohomology but the geometric sheaf determines its rank. -/
theorem betti_geometric {k : Type} [Field k] [Finite k] [Fact (ringChar k ≠ 2)]
    {X : Scheme} [X.Over (Spec (.of k))] [IsSeparated (X ↘ Spec (.of k))]
    [LocallyOfFiniteType (X ↘ Spec (.of k))] [QuasiCompact (X ↘ Spec (.of k))]
    {F G : WeilSheaf k 2 X} (e : F.obj.carrier ≅ G.obj.carrier) (n : ℤ) :
    Module.finrank E (F.compactlySupportedCohomology n).carrier =
      Module.finrank E (G.compactlySupportedCohomology n).carrier := by
  let p := X ↘ Spec (.of k)
  let c := HasCompactification.compactification p (hf := hasCompactification_of_over (k₀ := k) p)
  let a := ProEtaleWeilSheaf.rightDerivedLowerShriekCompForgetIso k 2 p c
  let b := (IsoAlgebra.forget (frobeniusPullback k 2 X)).mapDerivedCategorySingleFunctor 0
  let d := (IsoAlgebra.forget (frobeniusPullback k 2 (Spec (.of k))))
    |>.mapDerivedCategoryHomologyFunctorIso n
  let R := ProEtaleWeilSheaf.geometricRightDerivedLowerShriek k 2 p c
  let t := _root_.DerivedCategory.singleFunctor (ProEtale.AdicSheaf 2 p.geometricFiber) 0
  let w := a.app (toComplex.obj F).obj ≪≫
    R.mapIso (b.app F.obj ≪≫ t.mapIso e ≪≫
      (b.app G.obj).symm) ≪≫ (a.app (toComplex.obj G).obj).symm
  let D := WeilComplex.derivedLowerShriek k 2 p
  let z := d.app (D.obj (toComplex.obj F)).obj ≪≫
    (_root_.DerivedCategory.homologyFunctor _ n).mapIso w ≪≫
    (d.app (D.obj (toComplex.obj G)).obj).symm
  exact (WeilCoefficients.linearEquivOfIso
    ((Sheaf.Γ _ _).mapIso ((ProEtale.AdicSheaf.forget _).mapIso z))).finrank_eq

theorem tameEuler_geometric (e : F.obj.carrier ≅ G.obj.carrier) : TameEuler F ↔ TameEuler G := by
  have hc : compactlySupportedEulerChar F = compactlySupportedEulerChar G :=
    finsum_congr fun n ↦ by rw [betti_geometric e n]
  have hr : genericRank F = genericRank G := rank_of_geometric_iso (basePoint S) e
  rw [TameEuler, TameEuler, hc, hr]

/-- Repeating the same quadratic mask cancels on every extension field. -/
theorem tameEuler_mask_twice (h : T ⊆ S) :
    TameEuler (maskTwistOnPunctured S T h (maskTwistOnPunctured S T h F)) ↔ TameEuler F := by
  have he : compactlySupportedEulerChar
      (maskTwistOnPunctured S T h (maskTwistOnPunctured S T h F)) =
      compactlySupportedEulerChar F := by
    apply TameRH.eulerChar_galois_congr _ _ (RingEquiv.refl _)
    intro n hn x
    rw [RingEquiv.refl_apply, maskTwistOnPunctured, KatzMC.traceFunction_kummerTwist,
      maskTwistOnPunctured, KatzMC.traceFunction_kummerTwist]
    rcases NecklaceSealing.kummer_sign (maskToGm K S T h) hn x with ht | ht <;> simp [ht]
  rw [TameEuler, TameEuler, he, genericRank, finrank_stalk_maskTwistOnPunctured,
    finrank_stalk_maskTwistOnPunctured]
  rfl

/-- A trace criterion for twisting, including infinite monodromy. -/
theorem tameEuler_mask_integral (h : T ⊆ S) (hi : IntegralTraces F)
    (hs : IntegralSeries fun n ↦ altTrace (maskTwistOnPunctured S T h F) n - altTrace F n) :
    TameEuler (maskTwistOnPunctured S T h F) ↔ TameEuler F := by
  have he := eulerChar_kummerTwist_eq_at_two (maskToGm K S T h) F hi hs
  have hr : genericRank (maskTwistOnPunctured S T h F) = genericRank F :=
    finrank_stalk_maskTwistOnPunctured _ _ _ _ _
  rw [TameEuler, TameEuler, hr]
  exact iff_of_eq (congrArg (· = (1 - (S.card : ℤ)) * genericRank F) he)

/-- Trace expansions by affine quadratic sums are stable under further masks. -/
theorem mask_of_expansion (hf : MovingExpansion F) (h : T ⊆ S) :
    MovingExpansion (maskTwistOnPunctured S T h F) ∧
      (TameEuler (maskTwistOnPunctured S T h F) ↔ TameEuler F) := by
  obtain ⟨ht, he⟩ := RegularExpansion.masked hf h
  refine ⟨ht, ?_⟩
  rw [TameEuler, TameEuler, he, genericRank, finrank_stalk_maskTwistOnPunctured]
  rfl

theorem expansion_constant (S : Finset K) :
    MovingExpansion (adicConstant K 2 (puncturedAffineLine K S)) :=
  ⟨_, Expansion.one, fun n _ x ↦ traceFunction_adicConstant _ _ _ n x⟩

attribute [local instance] extensionFintype extensionDecidableEq in
theorem expansion_maskLine (h : T ⊆ S) : MovingExpansion (maskKummerOnPunctured K 2 S T h) := by
  refine ⟨_, Expansion.one.mult_mul T, fun n hn x ↦ ?_⟩
  rw [mul_one]
  exact traceFunction_maskKummerOnPunctured_extension K 2 S T h hn x

theorem tameEuler_mask_pair {R : Finset K} (h : T ⊆ S) (g : R ⊆ S) :
    TameEuler (maskTwistOnPunctured S R g (maskKummerOnPunctured K 2 S T h)) :=
  (mask_of_expansion (expansion_maskLine h) g).2.mpr (tameEuler_maskLine h)

theorem expansion_shift (x : K) (hx : x ∈ S) :
    MovingExpansion (shiftKummerOnPunctured K 2 S x hx) :=
  RegularExpansion.initial hx

section Records

variable [DecidableEq K] {u : MonodromyRecord}

theorem SheafRecordData.tameTwists_of_expansion (h : SheafRecordData F u)
    (hf : MovingExpansion F) (he : TameEuler F) : TameTwists h := by
  intro m
  unfold twist
  split
  · exact he
  exact (mask_of_expansion hf _).2.mpr he

section Completion

attribute [local instance] extensionFintype extensionDecidableEq chart_dom

private theorem curve_concentrated {L : Type} [Field L] [Finite L] [Fact (ringChar L ≠ 2)]
    {X C : Scheme} [X.Over (Spec (.of L))] [C.Over (Spec (.of L))]
    [IsSeparated (X ↘ Spec (.of L))] [QuasiCompact (X ↘ Spec (.of L))]
    [LocallyOfFiniteType (X ↘ Spec (.of L))] [IsProper (C ↘ Spec (.of L))]
    (j : X ⟶ C) [IsOpenImmersion j] [j.IsOver (Spec (.of L))] [QuasiCompact j]
    [SmoothOfRelativeDimension 1 (X ↘ Spec (.of L))]
    [SmoothOfRelativeDimension 1 (C ↘ Spec (.of L))] [IsDominant j]
    {A : WeilSheaf L 2 X} (ha : A.IsLisse)
    (hz : Subsingleton (((directImage j).obj A).compactlySupportedCohomology 0).carrier)
    (ht : Subsingleton (A.compactlySupportedCohomology 2).carrier) (r : ℤ) (hr : r ≠ 1) :
    Subsingleton (((directImage j).obj A).compactlySupportedCohomology r).carrier := by
  by_cases h : r = 0
  · subst r
    exact hz
  rcases lt_or_ge r 0 with hn | hn
  · exact ((directImage j).obj A).subsingleton_compactlySupportedCohomology_of_neg hn
  have hu : Subsingleton (A.compactlySupportedCohomology r).carrier := by
    by_cases h₂ : r = 2
    · subst r
      exact ht
    exact subsingleton_compactlySupportedCohomology_of_isLisse ha (by omega)
  apply open_closed j ((directImage j).obj A) r h
  rw [show (directImage j).obj A = (lowerStar j).obj A from rfl]
  obtain ⟨e⟩ := nonempty_equiv_compactlySupportedCohomology_of_iso (upperStarDirectImageIso j A) r
  exact ⟨fun x y ↦ e.toLinearEquiv.injective (hu.elim _ _)⟩

private theorem completed_euler {L : Type} [Field L] [Finite L] [Fact (ringChar L ≠ 2)]
    (D : LisseOnDenseOpen L 2)
    (hz : Subsingleton ((completion D).compactlySupportedCohomology 0).carrier)
    (ht : Subsingleton (D.sheaf.compactlySupportedCohomology 2).carrier) :
    compactlySupportedEulerChar D.directImage + (Module.finrank E (atInfinity D).carrier : ℤ) =
      -(Module.finrank E ((completion D).compactlySupportedCohomology 1).carrier : ℤ) := by
  let := Fintype.ofFinite L
  classical
  have := D.irreducibleSpace_geometricFiber
  let H := (completion D).compactlySupportedCohomology 1
  have hi := Series.trace (atInfinity D) (R := ⊤) (fun _ _ ↦ trivial)
  have hs := Series.trace H (R := ⊤) (fun _ _ ↦ trivial)
  have h := (((geometric_series D.directImage).add hi).add hs).eq_zero Series.zero (by
    intro n hn
    rw [affine_sum _ hn]
    apply add_eq_zero_iff_eq_neg.mpr
    change (∑ x, D.directImage.affineLineTraceFunction n x) + tr (atInfinity D) n = -tr H n
    rw [← sum_line D hn, altTrace, finsum_eq_single _ 1]
    · simp [H, tr, completion]
    intro r hr
    have := curve_concentrated (D.j ≫ chart L) D.lisse hz ht r hr
    rw [LinearMap.trace_eq_zero_of_subsingleton, smul_zero])
  rw [altTrace_zero, pow_zero, pow_zero, LinearMap.trace_one, LinearMap.trace_one] at h
  apply eq_neg_of_add_eq_zero_left
  exact_mod_cast h

end Completion

omit [DecidableEq K] in
theorem twist_lisse (hs : punctures K ⊆ S) (hf : F.IsLisse) (m : Fin 4) :
    (twist hs F m).IsLisse := by
  unfold twist
  split
  · exact hf
  exact isLisse_maskTwistOnPunctured _ _ _ hf

omit [DecidableEq K] in
/-- Vanishing on the two ends of the localization calculation. -/
def EndsVanish (F : WeilSheaf K 2 (puncturedAffineLine K S)) : Prop :=
  Subsingleton (((directImage (J ≫ chart K)).obj F).compactlySupportedCohomology 0).carrier ∧
    Subsingleton (F.compactlySupportedCohomology 2).carrier

omit [DecidableEq K] in
theorem endsVanish_of_rank (hg : F.IsGeometricallyIrreducible) (hr : 2 ≤ genericRank F) :
    EndsVanish F := by
  have : IrreducibleSpace (U ↘ Spec (.of K)).geometricFiber :=
    (puncturedDatum S F hg.1).irreducibleSpace_geometricFiber
  have hc := coinvariants_of_hom_unit_eq_zero hg.1 (hom_unit_eq_zero (x := basePoint S) hg hr)
  exact ⟨degree_zero (J ≫ chart K) hg hc,
    subsingleton_compactlySupportedCohomology_two_of_subsingleton_coinvariants hg.1 hc⟩

theorem SheafRecordData.parabolic_of_ends (h : SheafRecordData F u)
    (m : Fin 4) (he : TameEuler (twist h.marks F m)) (hv : EndsVanish (twist h.marks F m)) :
    u.eval (Paley.Arithmetic.parabolic (evenSign m)) =
      Module.finrank E (((directImage (J ≫ chart K)).obj
        (twist h.marks F m)).compactlySupportedCohomology 1).carrier := by
  let A := twist h.marks F m
  have H : compactlySupportedEulerChar ((directImage J).obj A) + infinityRank A =
      -(Module.finrank E (((directImage (J ≫ chart K)).obj A).compactlySupportedCohomology
        1).carrier : ℤ) :=
    completed_euler (puncturedDatum S A (twist_lisse h.marks h.lisse m)) hv.1 hv.2
  unfold A at H
  rw [affine_euler h.marks he, twist_rank, twist_defect h.marks h.lisse] at H
  rw [eval_parabolic, tt, h.rank, h.extra_eq, h.fixed, h.fixed, h.fixed]
  simp only [markedRank, show (0 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 2 by decide,
    show (1 : Fin 3) ≠ 0 by decide, ↓reduceIte]
  omega

theorem SheafRecordData.physical_of_ends (h : SheafRecordData F u) (he : TameTwists h)
    (hv : ∀ m, EndsVanish (twist h.marks F m)) : Paley.Arithmetic.physical u := by
  intro j
  unfold physTest
  split
  · rw [h.parabolic_of_ends _ (he _) (hv _)]
    exact Int.natCast_nonneg _
  · apply eval_nonneg h.blocks
    intro x
    split
    · split <;> decide
    · decide

theorem SheafRecordData.physical_of_rank (h : SheafRecordData F u)
    (hg : F.IsGeometricallyIrreducible) (hr : 2 ≤ genericRank F)
    (he : TameTwists h) : Paley.Arithmetic.physical u :=
  h.physical_of_ends he fun m ↦ endsVanish_of_rank (twist_geom h.marks hg m)
    (by rw [twist_rank]; exact hr)

/-- A single open Euler calculation suffices for all four signs in this family. -/
theorem SheafRecordData.physical_of_expansion (h : SheafRecordData F u)
    (hg : F.IsGeometricallyIrreducible) (hr : 2 ≤ genericRank F)
    (hx : MovingExpansion F) (he : TameEuler F) : Paley.Arithmetic.physical u :=
  h.physical_of_rank hg hr (h.tameTwists_of_expansion hx he)

end Records

section Descent

open TameRH FiniteGaloisEulerChar
open scoped IsMulCommutative

attribute [local instance] CyclicQuotient.overZ CyclicQuotient.sep CyclicQuotient.ft
  CyclicQuotient.qc CyclicQuotient.overQ CyclicQuotient.etale CyclicQuotient.finite

/-- The representation may live on a subspace, a summand or a tensor power.
Only the dimensions in degrees zero through two are used in the descent comparison. -/
theorem tameEuler_descent {Γ : Type} [Group Γ] [Fintype Γ] {V : Scheme}
    [V.Over (Spec (.of K))] [IsSeparated (V ↘ Spec (.of K))]
    [LocallyOfFiniteType (V ↘ Spec (.of K))] [QuasiCompact (V ↘ Spec (.of K))]
    (π : GaloisCover K Γ V U) (R : ∀ g, CyclicQuotient π g)
    (ρ : ∀ i : ℤ, Γ →* Module.End E
      ((adicConstant K 2 V).compactlySupportedCohomology i).carrier)
    (hρ : ∀ g, IsDeckAction (l := 2) ρ g (R g).torsor)
    (P : ∀ g, PuncturedModel K (R g).Z) (Q : PuncturedModel K U)
    (f : ∀ g, TameCover (P g) Q) (he : ∀ g, (f g).Extends (R g).q)
    {W : Type*} [AddCommGroup W] [Module E W] [FiniteDimensional E W]
    (σ : Γ →* Module.End E W) (hr : genericRank F = Module.finrank E W)
    (hc : ∀ i : ℤ, 0 ≤ i → i ≤ 2 →
      Module.finrank E (F.compactlySupportedCohomology i).carrier =
        Module.finrank E (invariantsSubmodule (tensorRep σ (ρ i)))) : TameEuler F := by
  have hd : topologicalKrullDim U ≤ 1 := by
    simpa using topologicalKrullDim_le_of_smoothOfRelativeDimension (U ↘ Spec (.of K)) 1
  rw [TameEuler, TameRH.eulerChar_curve F hd, hc 0 le_rfl (by decide), hc 1 (by decide)
    (by decide), hc 2 (by decide) le_rfl, hr, mul_comm]
  refine twistedEulerChar_eq_rank_mul_of_cyclic_data σ (ρ 0) (ρ 1) (ρ 2) _ ?_ ?_
  · intro g ζ hζ a r h
    have e := cyclicFourier_eq_eulerChar ρ g (R g).torsor (hρ g) (R g).dim hζ
    rw [cyclicFourier_mod hζ, e, e, eulerChar_artinLine_coprime_pow g (R g).torsor hζ a r h]
  · intro g
    refine (subgroupInvariantsEulerChar_eq ρ g (R g).torsor (hρ g) (R g).dim).trans ?_
    rw [eulerChar_tame_finiteEtaleCover_eq_deg_mul 2 (R g).q (f g) (he g) (basePoint S).val,
      (R g).degree, compactlySupportedEulerChar_adicConstant_puncturedAffineLine]

/-- Tensoring two representations on the same cover requires no new ramification tests. -/
theorem tameEuler_tensor_descent {Γ : Type} [Group Γ] [Fintype Γ] {V : Scheme}
    [V.Over (Spec (.of K))] [IsSeparated (V ↘ Spec (.of K))]
    [LocallyOfFiniteType (V ↘ Spec (.of K))] [QuasiCompact (V ↘ Spec (.of K))]
    (π : GaloisCover K Γ V U) (R : ∀ g, CyclicQuotient π g)
    (ρ : ∀ i : ℤ, Γ →* Module.End E
      ((adicConstant K 2 V).compactlySupportedCohomology i).carrier)
    (hρ : ∀ g, IsDeckAction (l := 2) ρ g (R g).torsor)
    (P : ∀ g, PuncturedModel K (R g).Z) (Q : PuncturedModel K U)
    (f : ∀ g, TameCover (P g) Q) (he : ∀ g, (f g).Extends (R g).q)
    (hf : F.IsLisse)
    (σ : Γ →* Module.End E (F.stalk (basePoint S)).carrier)
    (τ : Γ →* Module.End E (G.stalk (basePoint S)).carrier)
    (hc : ∀ i : ℤ, 0 ≤ i → i ≤ 2 →
      Module.finrank E ((F.tensorObj G hf).compactlySupportedCohomology i).carrier =
        Module.finrank E (invariantsSubmodule (tensorRep (tensorRep σ τ) (ρ i)))) :
    TameEuler (F.tensorObj G hf) := by
  refine tameEuler_descent (F := F.tensorObj G hf) π R ρ hρ P Q f he (tensorRep σ τ) ?_ hc
  rw [genericRank, KatzMC.finrank_stalk_tensorObj, Module.finrank_tensorProduct]

end Descent

end Paley.Arithmetic.AppendixAWeil
