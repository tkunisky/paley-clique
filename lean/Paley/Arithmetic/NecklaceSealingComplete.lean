/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.NecklaceTwistedOrigin
public import Paley.Spectral.WeakConvergence
public import Paley.Spectral.FirstSecondMoment
import all Paley.Arithmetic.NecklaceTwistedOrigin
import all Paley.Arithmetic.NecklaceKatzInertia
import all Paley.Arithmetic.NecklaceLocalFourier
import all Paley.Arithmetic.NecklaceKatzSealing
import all Paley.Arithmetic.FourierGeometricIrred
import all Paley.Arithmetic.NecklaceMiddleConvStep
import all Paley.Arithmetic.NecklaceRankInduction

/-!
# The necklace estimate and quadratic switches

`necklace_estimate_unconditional` proves Theorem 2.1 by tracking actual stalk ranks.
An unused point in the puncture set determines the rank at infinity after a quadratic
shift. If a convolution increases the rank by $d$, each root of the next mask costs at
least $d$ finite invariants. For an even mask there are at least two roots. For an odd
mask the ordinary infinity rank already gives the stronger bound we need.
These inequalities force the next rank increase to be positive.

The unused point contributes the full rank in the Euler characteristic calculation.
This gives the growth factor $a+1$ even after adding that point to the puncture set.
If the field has no such point, the finite field contraction estimate suffices.

The exact block counts are a separate question. `switched_two` handles every finite
root of the third mask. `originCalculation_iff_cut` isolates the remaining weight
count for length five and `laterSwitches_iff_spectral` treats arbitrary lengths with
a spare puncture.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

open AlgebraicGeometry CategoryTheory Limits WeilSheaf FiniteField
open scoped ProEtale

universe u v

namespace Paley.Arithmetic.NecklaceSealingComplete

open TameCurveBound QuadraticGauss QuadraticKummer NecklaceMC FourierGeom
open MellinModTwoEuler NecklaceSealing NecklaceLocalFourier NecklaceKatzInertia
open NecklaceTwistedOrigin TameEulerChar

local notation "E" => PadicAlgCl 2

section Lines

variable {K : Type u} [Field K] [Fintype K] [DecidableEq K] [Fact (ringChar K ≠ 2)]
  {S T : Finset K} {a : K}

local notation "U" => puncturedAffineLine K S
local notation "L" n:max => galoisExtension K n

omit [Fintype K] [DecidableEq K] [Fact (ringChar K ≠ 2)] in
private lemma point_count [Finite K] (A : Finset K) {n : ℕ} (hn : n ≠ 0) :
    Nat.card K ^ n ≤ Nat.card ((puncturedAffineLine K A ↘ Spec (.of K)).fieldPoints (L n)) +
      A.card := by
  classical
  have : Finite (L n) := Module.finite_of_finite K
  let := Fintype.ofFinite (L n)
  let W := A.image (algebraMap K (L n))
  let e := (puncturedAffineLinePointsEquiv K A (L n)).trans
    (Equiv.subtypeEquivRight (q := fun x ↦ x ∈ Wᶜ) fun x ↦ by
      simp [W, eq_comm])
  rw [Nat.card_congr e, Nat.card_eq_fintype_card (α := ↥(Wᶜ)), Fintype.card_coe,
    Finset.card_compl,
    ← Nat.card_eq_fintype_card, nat_card_galoisExtension K n hn]
  have : W.card ≤ A.card := Finset.card_image_le
  omega

omit [Fintype K] [DecidableEq K] in
private lemma trivial_line [Finite K] {F : WeilSheaf K 2 U} (hg : F.IsGeometricallyIrreducible)
    {ι : E →+* ℂ} (hw : F.IsPunctuallyPureOfWeight ι 0)
    (h : ∀ n : ℕ, n ≠ 0 → ∀ x, F.traceFunction n x = 1) :
    Nonempty (F ≅ adicConstant K 2 U) := by
  classical
  let := Fintype.ofFinite K
  have : IrreducibleSpace (U ↘ Spec (.of K)).geometricFiber :=
    (puncturedDatum S F hg.1).irreducibleSpace_geometricFiber
  let r := Module.finrank E (F.compactlySupportedCohomology 1).carrier
  obtain ⟨n, hn, hn'⟩ := large_field K (r + (S.card : ℝ) + 1) (by
    simp only [le_add_iff_nonneg_left]; positivity)
  have : Finite (L n) := Module.finite_of_finite K
  have hc : (Nat.card K : ℝ) ^ n ≤
      Nat.card ((U ↘ Spec (.of K)).fieldPoints (L n)) + (S.card : ℝ) := by
    exact_mod_cast point_count S hn
  have hl : (r : ℝ) * Real.sqrt ((Nat.card K : ℝ) ^ n) <
      Nat.card ((U ↘ Spec (.of K)).fieldPoints (L n)) := by
    have hs := Real.sq_sqrt (show 0 ≤ (Nat.card K : ℝ) ^ n by positivity)
    nlinarith [Nat.cast_nonneg (α := ℝ) r, Nat.cast_nonneg (α := ℝ) S.card]
  have hv : S.card < Nat.card K ^ n := by
    suffices (S.card : ℝ) < (Nat.card K : ℝ) ^ n by exact_mod_cast this
    nlinarith [Real.sq_sqrt (show 0 ≤ (Nat.card K : ℝ) ^ n by positivity),
      Nat.cast_nonneg (α := ℝ) r]
  have hnz : ¬ Subsingleton (F.geometricCoinvariants hg.1).carrier := by
    intro hz
    let := Fintype.ofFinite ((U ↘ Spec (.of K)).fieldPoints (L n))
    have hh := norm_sum_traceFunction_le_finrank_h1_of_isPunctuallyPureOfWeight hg.1 hz hw hn
    rw [finsum_eq_sum_of_fintype, Finset.sum_congr rfl (fun x _ ↦ h n hn x),
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, map_natCast,
      Complex.norm_natCast, ← Nat.card_eq_fintype_card, zero_add, ← Real.sqrt_eq_rpow,
      ← sqrt_power (by positivity)] at hh
    exact hl.not_ge hh
  obtain ⟨f, hf⟩ := not_forall.mp (mt (coinvariants_of_hom_unit_eq_zero hg.1) hnz)
  have hi : ProEtale.IsIrreducibleAdicLocalSystem F.obj.carrier := hg
  have := hi.isIso_of_ne_zero ProEtale.isIrreducibleAdicLocalSystem_unit f hf
  obtain ⟨b, ⟨e⟩⟩ := exists_iso_constantTwist_of_iso_unit (F := F) (asIso f)
  have hb (m : ℕ) (hm : n ≤ m) : (b : E) ^ m = 1 := by
    have hq := point_count S (by omega : m ≠ 0)
    have hv' := hv.trans_le (Nat.pow_le_pow_right (Nat.card_pos (α := K)) hm)
    obtain ⟨x⟩ := (Nat.card_pos_iff.mp (show 0 <
      Nat.card ((U ↘ Spec (.of K)).fieldPoints (L m)) by omega)).1
    have he := h m (by omega) x
    rwa [traceFunction_eq_of_iso e, traceFunction_constantTwist, traceFunction_adicConstant,
      mul_one] at he
  have he := hb (n + 1) (by omega)
  rw [pow_succ, hb n le_rfl, one_mul] at he
  have he' : b = 1 := Units.ext he
  subst b
  exact ⟨e ≪≫ ObjectProperty.isoMk _ (constantTwistObjIso _ 1 ≪≫
    ProEtaleWeilSheaf.constantTwistOneObjIso _)⟩

attribute [local instance] extensionFintype extensionDecidableEq

omit [DecidableEq K] in
/-- The sign comparison on the open gives an isomorphism of the two lines. -/
private lemma line_factor {R : Finset K} (ht : T ⊆ S) (ha : a ∈ S) (h : R ⊆ S)
    (hm : ∀ n (y : L n), Good S y → mult R n y * (mult T n y * shift a n y) = 1) :
    Nonempty ((firstInput ht ha).sheaf ≅ maskKummerOnPunctured K 2 S R h) := by
  classical
  obtain ⟨ι⟩ := PadicAlgCl.nonempty_ringHom_complex 2
  let D := firstInput ht ha
  let M := maskKummerOnPunctured K 2 S R h
  let hL := isLisse_maskKummerOnPunctured K 2 S R h
  have e : Nonempty (maskTwistOnPunctured S R h D.sheaf ≅ adicConstant K 2 U) := by
    apply trivial_line (isGeometricallyIrreducible_maskTwistOnPunctured _ _ _
      (first_geometric ht ha)) (isPunctuallyPureOfWeight_maskTwistOnPunctured _ _ _
        (first_pure ht ha ι))
    intro n hn x
    let y := (puncturedAffineLinePointsEquiv K S (L n) x).val
    change (maskTwistOnPunctured S R h
      (maskTwistOnPunctured S T ht (shiftKummerOnPunctured K 2 S a ha))).traceFunction n x = _
    rw [maskTwistOnPunctured, maskTwistOnPunctured, KatzMC.traceFunction_kummerTwist,
      KatzMC.traceFunction_kummerTwist]
    change (maskKummerOnPunctured K 2 S R h).traceFunction n x *
      ((maskKummerOnPunctured K 2 S T ht).traceFunction n x * _) = _
    rw [traceFunction_maskKummerOnPunctured_extension K 2 S R h hn,
      traceFunction_maskKummerOnPunctured_extension K 2 S T ht hn,
      traceFunction_shiftKummerOnPunctured_extension K 2 S a ha hn]
    exact hm n y (puncturedAffineLinePointsEquiv K S _ x).property
  let d := KatzMC.tensorLeftSquareIso hL (mask_square h).some
  exact ⟨(d.app D.sheaf).symm ≪≫
    tensorObjIsoOfIso (Iso.refl M) (e.some ≪≫ (mask_square h).some.symm) hL hL ≪≫
    d.app M⟩

/-- Cancelling a common root of a quadratic mask and a shift gives the erased mask. -/
theorem cancel_root (ht : T ⊆ S) (ha : a ∈ T) (h : T.erase a ⊆ S) :
    Nonempty ((firstInput ht (ht ha)).sheaf ≅ maskKummerOnPunctured K 2 S (T.erase a) h) := by
  apply line_factor
  intro n y hy
  rw [mul_comm (mult T n y), ← mul_assoc, mul_comm (mult (T.erase a) n y),
    show shift a n y * mult (T.erase a) n y = mult T n y from
      Finset.mul_prod_erase T (fun b ↦ shift b n y) ha,
    ← sq]
  exact mult_good fun b hb ↦ hy b (ht hb)

/-- At a simple root the line factors into a shift and the remaining mask. -/
theorem split_root (ht : T ⊆ S) (ha : a ∈ T) (h : T.erase a ⊆ S) :
    Nonempty ((firstInput h (ht ha)).sheaf ≅ maskKummerOnPunctured K 2 S T ht) := by
  apply line_factor
  intro n y hy
  rw [mul_comm (mult (T.erase a) n y),
    show shift a n y * mult (T.erase a) n y = mult T n y from
      Finset.mul_prod_erase T (fun b ↦ shift b n y) ha,
    ← sq]
  exact mult_good fun b hb ↦ hy b (ht hb)

omit [DecidableEq K] in
private lemma mask_positive (ht : T ⊆ S) (hn : T.Nonempty) (ha : a ∉ T) :
    0 < Module.finrank E (((directImage (puncturedAffineLineIncl K S)).obj
      (maskKummerOnPunctured K 2 S T ht)).stalk (linePoint a)).carrier := by
  let z := finitePointOfFieldPoint (puncturedAffineLinePoint K T a ha)
  have he : (puncturedAffineLineIncl K T).base z.val = (linePoint a).val := by
    rw [linePoint, ← fieldPointsEquiv_puncturedAffineLinePoint K T a ha, Equiv.symm_apply_apply]
    rfl
  let v := Finset.Subset.refl T
  obtain ⟨b, hb⟩ := hn
  obtain ⟨e⟩ := nonempty_equiv_stalk_directImage (puncturedAffineLineIncl K T)
    (maskKummerOnPunctured K 2 T T v) z (linePoint a) he
  refine lt_of_lt_of_le ?_ (restrict_mono ht (isLisse_maskKummerOnPunctured K 2 T T v)
    (isLisse_maskKummerOnPunctured K 2 S T ht) (first_mask ht v hb) (linePoint a))
  exact Nat.zero_lt_one.trans_eq
    (e.toLinearEquiv.finrank_eq.trans (finrank_stalk_maskKummerOnPunctured K 2 T T v z)).symm

end Lines

section Finite

variable {K : Type u} [Field K] [Fintype K] [DecidableEq K] [Fact (ringChar K ≠ 2)]
  {S T : Finset K} {a : K} {F : WeilSheaf K 2 (puncturedAffineLine K S)}

omit [Fintype K] [DecidableEq K] in
private lemma single_eq [Finite K] (v : {a} ⊆ S) (ha : a ∈ S) :
    maskKummerOnPunctured K 2 S {a} v = shiftKummerOnPunctured K 2 S a ha := by
  have h : maskToGm K S {a} v = shiftToGm K S a ha := by
    apply gm_ext K
    · rw [comp_over, comp_over]
    rw [maskToGm_coord, shiftToGm_coord, ← polySection_maskPoly, maskPoly, Finset.prod_singleton]
  exact congrArg (fun f : {f : puncturedAffineLine K S ⟶ gmScheme K //
    f.IsOver (Spec (.of K))} ↦ by
      let := f.property
      exact quadraticKummerPullback 2 f.val)
    (show (⟨maskToGm K S {a} v, inferInstance⟩ : {f : puncturedAffineLine K S ⟶ gmScheme K //
      f.IsOver (Spec (.of K))}) = ⟨shiftToGm K S a ha, inferInstance⟩ from Subtype.ext h)

omit [DecidableEq K] in
private lemma cancel_finite (ht : T ⊆ S) (ha : a ∈ T) (v : {a} ⊆ S) (hF : F.IsLisse)
    (hn : ∃ b ∈ T, b ≠ a) :
    rationalStalkRank (maskedDatum S T ht (maskTwistOnPunctured S {a} v F)
      (isLisse_maskTwistOnPunctured _ _ _ hF)).directImage a =
      rationalStalkRank (puncturedDatum S F hF).directImage a := by
  classical
  have : SmoothOfRelativeDimension 1 (affineLine K ↘ Spec (.of K)) := by
    simpa using AffineSpace.smoothOfRelativeDimension_over PUnit.{u + 1} (Spec (.of K))
  have := SmoothOfRelativeDimension.smooth 1 (affineLine K ↘ Spec (.of K))
  have : GeometricallyConnected (affineLine K ↘ Spec (.of K)) :=
    GeometricallyConnected.of_geometricallyIrreducible _
  have : IsCurve (affineLine K ↘ Spec (.of K)) :=
    { krullDim_le_one := by
        exact_mod_cast topologicalKrullDim_le_of_smoothOfRelativeDimension
          (affineLine K ↘ Spec (.of K)) 1 }
  have : IsCurve (puncturedAffineLine K S ↘ Spec (.of K)) :=
    { krullDim_le_one := by
        exact_mod_cast topologicalKrullDim_le_of_smoothOfRelativeDimension
          (puncturedAffineLine K S ↘ Spec (.of K)) 1 }
  have : ConnectedSpace (puncturedAffineLine K S) :=
    GeometricallyConnected.connectedSpace_of_subsingleton (puncturedAffineLine K S ↘ Spec (.of K))
  let j := puncturedAffineLineIncl K S
  let H := isLisse_maskKummerOnPunctured K 2 S T ht
  let Y := isLisse_maskKummerOnPunctured K 2 S {a} v
  let X := maskKummerOnPunctured K 2 S T ht
  let A := maskKummerOnPunctured K 2 S {a} v
  obtain ⟨b, hb, hba⟩ := hn
  obtain ⟨x, hx⟩ := (puncturedAffineLine K S ↘ Spec (.of K)).exists_mem_finitePoints
  let z : (puncturedAffineLine K S).finitePoints := ⟨x, hx⟩
  have h := (Finset.erase_subset a T).trans ht
  have e : X.tensorObj A H ≅ maskKummerOnPunctured K 2 S (T.erase a) h :=
    tensorObjIsoOfIso (Iso.refl X) (eqToIso (single_eq v (ht ha))) H H ≪≫
      (cancel_root ht ha h).some
  have he := (nonempty_equiv_stalk_of_iso ((directImage j).mapIso e) (linePoint a)).some
  rw [point_rank, point_rank]
  apply product_rank j (linePoint a) (missing (ht ha)) z H Y hF
  · rw [KatzMC.finrank_stalk_tensorObj, finrank_stalk_maskKummerOnPunctured,
      finrank_stalk_maskKummerOnPunctured, one_mul]
  exact (mask_positive h ⟨b, Finset.mem_erase.mpr ⟨hba, hb⟩⟩
    (Finset.notMem_erase _ _)).trans_eq he.toLinearEquiv.finrank_eq.symm

omit [DecidableEq K] in
/-- At a mask root the switched rank depends only on that root. -/
theorem switch_singleton (ht : T ⊆ S) (ha : a ∈ T) (v : {a} ⊆ S) (hF : F.IsLisse) :
    rationalStalkRank (maskedDatum S T ht F hF).directImage a =
      rationalStalkRank (maskedDatum S {a} v F hF).directImage a := by
  by_cases hn : ∃ b ∈ T, b ≠ a
  · let G := maskTwistOnPunctured S {a} v F
    have hg := isLisse_maskTwistOnPunctured _ _ v hF
    let L := isLisse_maskKummerOnPunctured K 2 S T ht
    let M := isLisse_maskKummerOnPunctured K 2 S {a} v
    have e := (KatzMC.tensorLeftSquareIso M (mask_square v).some).app F
    have u := tensorObjIsoOfIso (Iso.refl _) e L L
    refine Eq.trans ?_ (cancel_finite ht ha v hg hn)
    rw [point_rank, point_rank]
    exact (nonempty_equiv_stalk_of_iso
      ((directImage (puncturedAffineLineIncl K S)).mapIso u.symm) _).some.toLinearEquiv.finrank_eq
  have h : T = {a} := Finset.Subset.antisymm
    (fun b hb ↦ Finset.mem_singleton.mpr (by_contra fun h ↦ hn ⟨b, hb, h⟩))
    (Finset.singleton_subset_iff.mpr ha)
  subst T
  rfl

end Finite

section Unramified

open Scheme Scheme.FiniteEtale ProEtale WeilGroup

variable {K : Type u} [Field K] [Finite K] [Fact (ringChar K ≠ 2)]
  {U C : Scheme.{u}} [U.Over (Spec (.of K))] [C.Over (Spec (.of K))]
  [IsCurve (C ↘ Spec (.of K))] [GeometricallyConnected (C ↘ Spec (.of K))]
  [ConnectedSpace C] [IsIntegral C] [SmoothOfRelativeDimension 1 (C ↘ Spec (.of K))]
  [Smooth (C ↘ Spec (.of K))]
  [IsCurve (U ↘ Spec (.of K))] [GeometricallyConnected (U ↘ Spec (.of K))]
  [ConnectedSpace U] [Nonempty U] (j : U ⟶ C) [IsOpenImmersion j] [QuasiCompact j]
  [j.IsOver (Spec (.of K))]

private lemma unramified_rank (x : C.finitePoints) (hx : x.val ∉ Set.range j.base)
    (a : U.finitePoints) {L F : WeilSheaf K 2 U} (hL : L.IsLisse) (hF : F.IsLisse)
    (hl : Module.finrank E (L.stalk a).carrier = 1)
    (hy : 0 < Module.finrank E (((directImage j).obj L).stalk x).carrier) :
    Module.finrank E (((directImage j).obj (L.tensorObj F hL)).stalk x).carrier =
      Module.finrank E (((directImage j).obj F).stalk x).carrier := by
  have hjU : j ≫ C ↘ Spec (.of K) = U ↘ Spec (.of K) := comp_over j _
  have : SmoothOfRelativeDimension 1 (U ↘ Spec (.of K)) :=
    hjU ▸ (zero_add 1) ▸ (inferInstance : SmoothOfRelativeDimension (0 + 1) (j ≫ C ↘ Spec (.of K)))
  have : Smooth (U ↘ Spec (.of K)) := SmoothOfRelativeDimension.smooth 1 _
  have : Smooth (U ↘ Spec (.of K)).geometricFiberToAlgebraicClosure :=
    MorphismProperty.of_isPullback (P := @Smooth) (IsPullback.of_hasPullback _ _)
      (SmoothOfRelativeDimension.smooth 1 (U ↘ Spec (.of K)))
  have := IsRegular.of_smooth (U ↘ Spec (.of K)).geometricFiberToAlgebraicClosure
  have : ConnectedSpace (U ↘ Spec (.of K)).geometricFiber :=
    GeometricallyConnected.geometrically_connectedSpace (f := U ↘ Spec (.of K))
      (Scheme.specAlgebraicClosure K).hom (U ↘ Spec (.of K)).geometricFiberProj
      (U ↘ Spec (.of K)).geometricFiberToAlgebraicClosure (IsPullback.of_hasPullback _ _)
  obtain ⟨s⟩ := (U ↘ Spec (.of K)).nonempty_algebraicClosure_point
  obtain ⟨GU, _, _⟩ := exists_isFundamentalGroup s
  obtain ⟨GC, _, _⟩ := exists_isFundamentalGroup (s ≫ j)
  obtain ⟨e, I, Φ, dim, _, tensor, real⟩ := simultaneous j s GU (Iso.refl _) GC x hx a
  let A := ObjectProperty.FullSubcategory (fun F : WeilSheaf K 2 U ↦ F.IsLisse)
  let l : A := ⟨L, hL⟩
  let f : A := ⟨F, hF⟩
  let ρ := (e.functor.obj f).obj.ρ
  let χ := (e.functor.obj l).obj.ρ
  have := (e.functor.obj l).property.1
  have := (e.functor.obj f).property.1
  have hu := trivial_factor χ ρ I ((dim l).trans hl) (hy.trans_eq (real l).choose.finrank_eq)
  have h := (real _).transport ((tensor l f).some.trans
    (Representation.Equiv.tprodEquivLinHomOfDual (Representation.Equiv.refl χ.dual)))
  exact h.choose.finrank_eq.trans (hu.trans (real f).choose.finrank_eq.symm)

end Unramified

section Infinity

variable {K : Type u} [Field K] [Fintype K] [DecidableEq K] [Fact (ringChar K ≠ 2)]
  {B T : Finset K} {y : K} {ψ : AddChar K E}
  {F : WeilSheaf K 2 (puncturedAffineLine K (insert y B))}

local notation "S" => insert y B
local notation "C" => ProjectiveLine (Spec (CommRingCat.of K))

omit [Fintype K] [DecidableEq K] in
private lemma even_positive [Finite K] (hψ : ψ ≠ 1) {A : Finset K} (ht : T ⊆ A) (hn : T.Nonempty)
    (he : Even T.card) :
    0 < Module.finrank E (((directImage (puncturedAffineLineIncl K A ≫ chart K)).obj
      (maskKummerOnPunctured K 2 A T ht)).stalk (infinity K)).carrier := by
  classical
  let := Fintype.ofFinite K
  obtain ⟨a, ha⟩ := hn
  have h := (Finset.erase_subset a T).trans ht
  have ho : Odd (T.erase a).card := by
    rw [Finset.card_erase_of_mem ha]
    obtain ⟨n, hn⟩ := he
    have := Finset.card_pos.mpr (show T.Nonempty from ⟨a, ha⟩)
    exact ⟨n - 1, by omega⟩
  have hu : (T.erase a).Nonempty := Finset.card_pos.mp ho.pos
  have hp : 0 < Module.finrank E (atInfinity (firstInput h (ht ha))).carrier := by
    have hv : a ∉ A.erase a := Finset.notMem_erase _ _
    have hr : T.erase a ⊆ A.erase a := Finset.erase_subset_erase a ht
    have hs := product_pos hψ hv hr hu ho
    have aux (D : Finset K) (hd : D = A) (h₁ : T.erase a ⊆ D) (h₂ : a ∈ D)
        (e : 0 < Module.finrank E (atInfinity (firstInput h₁ h₂)).carrier) :
        0 < Module.finrank E (atInfinity (firstInput h (ht ha))).carrier := by
      subst D
      exact e
    exact aux _ (Finset.insert_erase (ht ha)) _ _ hs
  have e := (directImage (k₀ := K) (l := 2) (puncturedAffineLineIncl K A ≫ chart K)).mapIso
    (split_root ht ha h).some
  exact hp.trans_eq (nonempty_equiv_stalk_of_iso e _).some.toLinearEquiv.finrank_eq

/-- An even mask leaves the ordinary inertia dimension at infinity unchanged. -/
theorem even_infinity (hψ : ψ ≠ 1) (ht : T ⊆ S) (hn : T.Nonempty) (he : Even T.card)
    (hF : F.IsLisse) :
    Module.finrank E (atInfinity (maskedDatum S T ht F hF)).carrier =
      Module.finrank E (atInfinity (puncturedDatum S F hF)).carrier := by
  let j := puncturedAffineLineIncl K S ≫ chart K
  have : GeometricallyConnected (C ↘ Spec (.of K)) :=
    GeometricallyConnected.of_geometricallyIrreducible _
  have := SmoothOfRelativeDimension.smooth 1 (C ↘ Spec (.of K))
  have : IsCurve (C ↘ Spec (.of K)) :=
    { krullDim_le_one := by
        exact_mod_cast topologicalKrullDim_le_of_smoothOfRelativeDimension (C ↘ Spec (.of K)) 1 }
  have : IsCurve (puncturedAffineLine K S ↘ Spec (.of K)) :=
    { krullDim_le_one := by
        exact_mod_cast topologicalKrullDim_le_of_smoothOfRelativeDimension
          (puncturedAffineLine K S ↘ Spec (.of K)) 1 }
  have : ConnectedSpace (puncturedAffineLine K S) :=
    GeometricallyConnected.connectedSpace_of_subsingleton (puncturedAffineLine K S ↘ Spec (.of K))
  obtain ⟨a, ha⟩ := (puncturedAffineLine K S ↘ Spec (.of K)).exists_mem_finitePoints
  let z : (puncturedAffineLine K S).finitePoints := ⟨a, ha⟩
  exact unramified_rank j (infinity K) outside_chart z
    (isLisse_maskKummerOnPunctured K 2 S T ht) hF
    (finrank_stalk_maskKummerOnPunctured K 2 S T ht z) (even_positive hψ ht hn he)

private lemma switch_infinity (hψ : ψ ≠ 1) (hy : y ∉ B) (ht : T ⊆ B) (hn : T.Nonempty)
    (hF : F.IsLisse) {b : K} (hb : b ∈ B) (t : {b} ⊆ S) (v : {y} ⊆ S) :
    let D := maskTwistOnPunctured S T (ht.trans (Finset.subset_insert y B)) F
    Module.finrank E (atInfinity (maskedDatum S _ t D
      (isLisse_maskTwistOnPunctured _ _ _ hF))).carrier =
        if Odd T.card then Module.finrank E (atInfinity (puncturedDatum _ F hF)).carrier
        else Module.finrank E (atInfinity (maskedDatum S _ v F hF)).carrier := by
  intro D
  have hd : D.IsLisse := isLisse_maskTwistOnPunctured _ _ _ hF
  refine (odd_single hψ hy (Finset.singleton_subset_iff.mpr hb)
    (Finset.singleton_nonempty _) (by simp) hd v).trans ?_
  split
  next ho => exact odd_pair hψ hy ht hn ho hF v
  next ho =>
    exact (swap_infty ht hF v).trans (even_infinity hψ _ hn (Nat.not_odd_iff_even.mp ho) _)

end Infinity

/-!
## An induction using only inequalities

The estimate needs a growing rank and a geometric upper bound. We keep the actual
generic rank and the Euler characteristic. The difference of the two origin ranks
is the increment. At each finite switch we recover at least this increment, and an
odd mask makes one more switch at infinity.
-/

attribute [local instance] extensionFintype extensionDecidableEq

section Stage

variable {K : Type u} [Field K] [Fintype K] [DecidableEq K] [Fact (ringChar K ≠ 2)]
  {B T V : Finset K} {y b : K} {ψ : AddChar K E}
  {F G : WeilSheaf K 2 (puncturedAffineLine K (insert y B))}
  {r d : ℕ} {ι : E →+* ℂ} {P : LisseOnDenseOpen K 2}

local notation "S" => insert y B
local notation "U" => puncturedAffineLine K (insert y B)

private structure Stage (ψ : AddChar K E) (ι : E →+* ℂ) (B : Finset K) (y b : K)
    (F : WeilSheaf K 2 (puncturedAffineLine K (insert y B))) (r : ℕ) : Prop where
  geom : F.IsGeometricallyIrreducible
  wt : F.IsPunctuallyPureOfWeight ι 0
  rk : ∃ z, Module.finrank E (F.stalk z).carrier = r
  exp : RegularExpansion (insert y B) F
  flat : flatLines ψ (puncturedDatum _ F geom.1).directImage.affineLineTraceFunction
  jump : Jump ψ (puncturedDatum _ F geom.1).directImage.affineLineTraceFunction r
  euler : compactlySupportedEulerChar F = -(B.card : ℤ) * r
  full : rationalStalkRank (puncturedDatum _ F geom.1).directImage b = r

private lemma Stage.mask_full (p : Stage ψ ι B y b F r) (ht : T ⊆ S) (hn : T.Nonempty)
    (hb : b ∉ T) :
    rationalStalkRank (maskedDatum _ _ ht F p.geom.1).directImage b = r :=
  (outside_mask ht hn p.geom.1 hb).trans p.full

private lemma Stage.dual (p : Stage ψ ι B y b F r) (hψ : ψ ≠ 1) (ht : T ⊆ S)
    (hp : (maskedDatum _ _ ht F p.geom.1).IsFourierPartner ψ P)
    (ho : (gmOpen K : Set _) ⊆ Set.range P.j.base) :
    (∀ x : (affineLine K).finitePoints, x.val ∈ gmOpen K →
      Module.finrank E (P.directImage.stalk x).carrier = r + originRank P) ∧
      correctionRank P ≤ 2 * r := by
  obtain ⟨z, hz⟩ := (P.U ↘ Spec (.of K)).exists_mem_finitePoints
  have hm := fun x hx ↦ rank_on_open P x (ho hx) ⟨z, hz⟩
  have e := (jump_iff hp hm).mp (Jump.masked hψ ht _ p.exp p.jump)
  refine ⟨fun x hx ↦ (hm x hx).trans e, ?_⟩
  have h := NecklaceKatzInertia.at_zero hψ ho ⟨z, hz⟩
  rw [e] at h
  rw [correctionRank_eq_finrank_origin ho]
  unfold originRank at h
  omega

omit [DecidableEq K] in
private lemma full_output {A : Finset K} {M : WeilSheaf K 2 (puncturedAffineLine K A)}
    {hM : M.IsLisse} {W : LisseOnDenseOpen K 2} (hψ : ψ ≠ 1)
    (hf : RegularExpansion A M)
    (hp : (puncturedDatum _ M hM).IsFourierPartner ψ P)
    (hi : P.kummerTwist.IsFourierPartner ψ⁻¹ W)
    (ho : (gmOpen K : Set _) ⊆ Set.range P.j.base)
    (z : (puncturedAffineLine K A).finitePoints) (a : W.U.finitePoints) :
    Module.finrank E (W.directImage.stalk ((puncturedAffineLineIncl K A).mapFinitePoints z)).carrier
      = Module.finrank E (W.sheaf.stalk a).carrier := by
  let D := puncturedDatum A M hM
  let x := D.j.mapFinitePoints z
  let t := W.j.mapFinitePoints a
  apply le_antisymm (finrank_stalk_directImage_le W a _)
  have hz := rank_balance hψ (hf.direct hM) hp hi ho x
  have ha := rank_balance hψ (hf.direct hM) hp hi ho t
  obtain ⟨e⟩ := nonempty_equiv_stalk_directImage W.j W.sheaf a t rfl
  obtain ⟨f⟩ := nonempty_equiv_stalk_directImage D.j D.sheaf z x rfl
  have hd : Module.finrank E (D.directImage.stalk t).carrier ≤
      Module.finrank E (D.directImage.stalk x).carrier :=
    (finrank_stalk_directImage_le D z _).trans_eq f.toLinearEquiv.finrank_eq.symm
  refine e.toLinearEquiv.finrank_eq.symm.le.trans ?_
  exact Nat.le_of_add_le_add_right (ha.trans_le ((Nat.add_le_add_right hd _).trans_eq hz.symm))

private lemma Stage.opens (p : Stage ψ ι B y b F r) (hψ : ψ ≠ 1) (ht : T ⊆ B)
    (hn : T.Nonempty) (hy : y ∉ B)
    (hc : F = shiftKummerOnPunctured K 2 S y (Finset.mem_insert_self _ _) ∨ 2 ≤ r) :
    let m := ht.trans (Finset.subset_insert y B)
    ∃ Q : LisseOnDenseOpen K 2, (gmOpen K : Set _) ⊆ Set.range Q.j.base ∧
      (maskedDatum _ _ m F p.geom.1).IsFourierPartner ψ Q ∧
      ∃ (A : WeilSheaf K 2 U) (ha : A.IsLisse),
        Q.kummerTwist.IsFourierPartner ψ⁻¹ (puncturedDatum S A ha) := by
  intro m
  rcases hc with rfl | hr
  · have q : Prefix ψ B le_rfl (fun _ ↦ T) y hy (fun _ ↦ ⟨hn, ht⟩) 0 le_rfl
        (shiftKummerOnPunctured K 2 S y (Finset.mem_insert_self _ _)) := .start
    exact exists_opens q hψ
  let D := maskedDatum _ _ m F p.geom.1
  have hg : D.sheaf.IsGeometricallyIrreducible :=
    isGeometricallyIrreducible_maskTwistOnPunctured _ _ m p.geom
  have hw : D.sheaf.IsPunctuallyPureOfWeight ι 0 :=
    isPunctuallyPureOfWeight_maskTwistOnPunctured _ _ m p.wt
  obtain ⟨z, hz⟩ := p.rk
  have hr' : 2 ≤ Module.finrank E (D.sheaf.stalk z).carrier :=
    hr.trans_eq (hz.symm.trans (finrank_stalk_maskTwistOnPunctured _ _ _ _ z).symm)
  obtain ⟨Q, _, hq, -⟩ := exists_middleConvolution_geometricallyIrreducible hψ hg hr' hw
  obtain ⟨w, hw'⟩ := (Q.U ↘ Spec (.of K)).exists_mem_finitePoints
  have hf := flat_masked hψ m p.geom.1 p.exp p.flat
  obtain ⟨P, ho, ⟨e⟩⟩ := exists_presentation_of_full_rank Q (gmOpen K) ⟨w, hw'⟩
    (fun x hx ↦ full_of_flat hq hf x hx _)
  have hp := change_partner hq e
  obtain ⟨W, hi⟩ := exists_inverseFourierPartner_of_two_le_finrank hψ hg hr' hw hp
  exact ⟨P, ho, hp, exists_punctured_partner hi _
    (full_output hψ (p.exp.masked m).1 hp hi ho)⟩

private def Stage.Ready (p : Stage ψ ι B y b F r) : Prop :=
  (F = shiftKummerOnPunctured K 2 S y (Finset.mem_insert_self _ _) ∧ r = 1) ∨
  (2 ≤ r ∧ ∀ T : Finset K, ∀ ht : T ⊆ B, T.Nonempty → b ∉ T →
    let m := ht.trans (Finset.subset_insert y B)
    let v : {y} ⊆ S := Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _)
    ((if Odd T.card then Module.finrank E (atInfinity (puncturedDatum _ F p.geom.1)).carrier
      else Module.finrank E (atInfinity (maskedDatum S _ v F p.geom.1)).carrier : ℕ) : ℤ) <
        -compactlySupportedEulerChar (maskedDatum S T m F p.geom.1).directImage)

private lemma Stage.gain (p : Stage ψ ι B y b F r) (hc : p.Ready)
    (hψ : ψ ≠ 1) (hy : y ∉ B) (hb : b ∈ B)
    (ht : T ⊆ B) (hn : T.Nonempty) (hbt : b ∉ T) {W : LisseOnDenseOpen K 2}
    (hp : (maskedDatum _ _ (ht.trans (Finset.subset_insert y B)) F p.geom.1).IsFourierPartner ψ P)
    (hi : P.kummerTwist.IsFourierPartner ψ⁻¹ W)
    (ho : (gmOpen K : Set _) ⊆ Set.range P.j.base) :
    originRank P.kummerTwist < originRank P := by
  let m := ht.trans (Finset.subset_insert y B)
  unfold originRank
  rcases hc with ⟨rfl, -⟩ | ⟨hr, hc⟩
  · obtain ⟨e, f⟩ := first_origins hψ m hn (Finset.mem_insert_self _ _)
      (fun h ↦ hy (ht h)) hp ho
    rw [e, f]
    have := Finset.card_pos.mpr hn
    split
    · rename_i he
      obtain ⟨n, he⟩ := he
      omega
    · omega
  let t : {b} ⊆ S := Finset.singleton_subset_iff.mpr (Finset.mem_insert_of_mem hb)
  let v : {y} ⊆ S := Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _)
  let D := maskedDatum _ T m F p.geom.1
  let A := maskedDatum S _ t D.sheaf D.lisse
  obtain ⟨z, hz⟩ := p.rk
  have hg : D.sheaf.IsGeometricallyIrreducible :=
    isGeometricallyIrreducible_maskTwistOnPunctured _ _ m p.geom
  have hw : D.sheaf.IsPunctuallyPureOfWeight ι 0 :=
    isPunctuallyPureOfWeight_maskTwistOnPunctured _ _ m p.wt
  have hd : r = Module.finrank E (D.sheaf.stalk z).carrier :=
    hz.symm.trans (finrank_stalk_maskTwistOnPunctured _ _ _ _ z).symm
  have hf := (full_pure hψ hy hb t D.lisse hw z ((p.mask_full m hn hbt).trans hd)).1
  have hl : -compactlySupportedEulerChar A.directImage ≤
      (Module.finrank E (W.directImage.stalk (linePoint b)).carrier : ℤ) +
        Module.finrank E (atInfinity A).carrier :=
    leading_bound hψ t hg z (hr.trans_eq hd) hw hp hi ho
  have he : compactlySupportedEulerChar A.directImage - rationalStalkRank A.directImage b =
      compactlySupportedEulerChar D.directImage - rationalStalkRank D.directImage b :=
    euler_change t hg.1 (p.exp.masked m).1
  rw [hf, eulerChar_directImage_fourierPartner (D := D) hp, point_rank D.directImage] at he
  have he' : (Module.finrank E (atInfinity A).carrier : ℤ) <
      -compactlySupportedEulerChar D.directImage := by
    rw [show Module.finrank E (atInfinity A).carrier = _ from
      switch_infinity hψ hy ht hn p.geom.1 hb t v]
    exact hc T ht hn hbt
  rw [eulerChar_directImage_fourierPartner (D := D) hp] at he'
  have h := rank_balance (D := D) hψ ((p.exp.masked m).1.direct D.lisse) hp hi ho (linePoint b)
  omega

private lemma Stage.cap (p : Stage ψ ι B y b F r) (hb : b ∈ B)
    (m : T ⊆ S) (hn : T.Nonempty) (hbt : b ∉ T)
    (hp : (maskedDatum _ _ m F p.geom.1).IsFourierPartner ψ P) :
    r + originRank P ≤ B.card * r := by
  let D := maskedDatum _ T m F p.geom.1
  have he : compactlySupportedEulerChar D.sheaf = compactlySupportedEulerChar D.directImage -
      ∑ a ∈ S, (rationalStalkRank D.directImage a : ℤ) :=
    compactlySupportedEulerChar_puncturedAffineLine D.sheaf
  have he' : compactlySupportedEulerChar D.sheaf = -(B.card : ℤ) * r :=
    (p.exp.masked m).2.trans p.euler
  have hl : (r : ℤ) ≤ ∑ a ∈ S, (rationalStalkRank D.directImage a : ℤ) := by
    have hf : rationalStalkRank D.directImage b = r := p.mask_full m hn hbt
    rw [← hf]
    exact Finset.single_le_sum (f := fun a ↦ (rationalStalkRank D.directImage a : ℤ))
      (fun _ _ ↦ by positivity) (Finset.mem_insert_of_mem hb)
  rw [he', neg_mul, eulerChar_directImage_fourierPartner (D := D) hp] at he
  unfold originRank
  zify
  omega

private lemma Stage.balance (p : Stage ψ ι B y b F r) (hψ : ψ ≠ 1) {m : T ⊆ S}
    (s : NecklaceKatzStep ψ S T m F G p.geom.1 r)
    (ho : (gmOpen K : Set _) ⊆ Set.range s.dualLine.j.base) (hG : G.IsLisse) (a : K) :
    rationalStalkRank (puncturedDatum _ G hG).directImage a + originRank s.dualLine.kummerTwist =
      rationalStalkRank (maskedDatum _ _ m F p.geom.1).directImage a + originRank s.dualLine := by
  rw [point_rank, point_rank, normalized_direct s.lisse hG s.normalized.some]
  exact rank_balance hψ ((p.exp.masked m).1.direct _) s.forward s.inverse ho _

private lemma Stage.next (p : Stage ψ ι B y b F r) (hψ : ψ ≠ 1) (hy : y ∉ B)
    {m : T ⊆ S} (hn : T.Nonempty) (hbt : b ∉ T)
    (s : NecklaceKatzStep ψ S T m F G p.geom.1 r)
    (ho : (gmOpen K : Set _) ⊆ Set.range s.dualLine.j.base)
    (hd : d + originRank s.dualLine.kummerTwist = r + originRank s.dualLine) :
    Stage ψ ι B y b G d := by
  have hg := isGeometricallyIrreducible_necklaceKatzStep hψ p.geom s
  obtain ⟨hm, he⟩ := p.exp.masked m
  obtain ⟨z, hz⟩ := p.rk
  have hr := NecklaceSealing.rank_open hm hψ s.forward s.inverse ho z
  rw [finrank_stalk_maskTwistOnPunctured, hz, ← hd] at hr
  have h := Nat.add_right_cancel hr
  refine ⟨hg, s.pure hψ (isIrreducibleLisse_of_geometricallyIrreducible p.geom) p.wt,
    ⟨z, (normalized_rank s.normalized.some z).trans h⟩, ?_,
    flat_next hψ hg.1 s.inverse ho s.normalized.some, ?_, ?_, ?_⟩
  · have hi := hm.direct (isLisse_maskTwistOnPunctured _ _ _ p.geom.1)
    have hv := RegularExpansion.of_direct s.lisse (hi.middle s.forward s.inverse ho)
    obtain ⟨f, hf, hu⟩ := hv.normalize (cyclotomicUnit K 2)
    exact ⟨f, hf, fun n hn x ↦ (traceFunction_eq_of_iso s.normalized.some n x).symm.trans
      (hu n hn x)⟩
  · exact jump_next hψ hg.1 s.inverse ho s.normalized.some fun x hx ↦
      ((p.dual hψ m s.forward ho).1 x hx).trans hd.symm
  · have eq : 1 - ((insert y B).card : ℤ) = -(B.card : ℤ) := by
      rw [Finset.card_insert_of_notMem hy, Nat.cast_add, Nat.cast_one]
      ring
    rw [← compactlySupportedEulerChar_congr s.normalized.some, ← h, ← eq]
    refine (TameEulerChar.eulerChar_constantTwist _ _).trans
      (propagate_euler hm hψ s.forward s.inverse ho z ?_)
    rw [he, finrank_stalk_maskTwistOnPunctured, hz, eq, p.euler]
  · have hu := p.balance hψ s ho hg.1 b
    rw [p.mask_full m hn hbt, ← hd] at hu
    exact Nat.add_right_cancel hu

private lemma Stage.direct (p : Stage ψ ι B y b F r) (hψ : ψ ≠ 1) {m : T ⊆ S}
    (s : NecklaceKatzStep ψ S T m F G p.geom.1 r) (hG : G.IsLisse) :
    compactlySupportedEulerChar (puncturedDatum S G hG).directImage =
      -(originRank s.dualLine.kummerTwist : ℤ) := by
  let W := puncturedDatum S s.output s.lisse
  have e : (puncturedDatum S G hG).directImage ≅ (KatzMC.normalize W).directImage :=
    (directImage (k₀ := K) (l := 2) W.j).mapIso s.normalized.some.symm
  rw [compactlySupportedEulerChar_congr e, normal_euler,
    eulerChar_directImage_inverse (D := s.dualLine.kummerTwist) (inv_ne_one.mpr hψ) s.inverse]
  rfl

private lemma Stage.reverse (p : Stage ψ ι B y b F r) (hψ : ψ ≠ 1) {m : T ⊆ S}
    (s : NecklaceKatzStep ψ S T m F G p.geom.1 r)
    (ho : (gmOpen K : Set _) ⊆ Set.range s.dualLine.j.base)
    (q : Stage ψ ι B y b G d) (hd : 2 ≤ d) {a : K} (t : {a} ⊆ S) :
    let A := maskedDatum _ _ t G q.geom.1
    let D := maskedDatum _ _ m F p.geom.1
    originRank s.dualLine + below ι 1 (D.directImage.stalk (linePoint a)) =
        rationalStalkRank A.directImage a + Module.finrank E (atInfinity A).carrier := by
  intro A D
  let W := puncturedDatum _ s.output s.lisse
  let H := puncturedDatum S G q.geom.1
  have e : H.directImage ≅ (KatzMC.normalize W).directImage :=
    (directImage (k₀ := K) (l := 2) W.j).mapIso s.normalized.some.symm
  have eq : H.directImage.affineLineTraceFunction =
      (KatzMC.normalize W).directImage.affineLineTraceFunction :=
    funext fun n ↦ funext fun x ↦ traceFunction_eq_of_iso e n _
  have hw : D.sheaf.IsPunctuallyPureOfWeight ι 0 :=
    isPunctuallyPureOfWeight_maskTwistOnPunctured _ _ m p.wt
  have hv := s.pure_dualLine hψ (isIrreducibleLisse_of_geometricallyIrreducible p.geom) p.wt
  rw [zero_add] at hv
  obtain ⟨z, hz⟩ := q.rk
  have hl := mass_balance (D := D) t q.geom z (hd.trans_eq hz.symm) q.wt hw
    (C := originRank s.dualLine) (fun n hn ↦ by
      unfold H at eq
      rw [eq]
      exact output_shift hψ s.forward s.inverse ho hv a hn)
  have he : compactlySupportedEulerChar A.directImage - rationalStalkRank A.directImage a =
      compactlySupportedEulerChar H.directImage - rationalStalkRank H.directImage a :=
    euler_change t q.geom.1 q.exp
  have hb : rationalStalkRank H.directImage a + originRank s.dualLine.kummerTwist =
      rationalStalkRank D.directImage a + originRank s.dualLine := p.balance hψ s ho q.geom.1 a
  rw [p.direct hψ s q.geom.1] at he
  change -compactlySupportedEulerChar A.directImage - Module.finrank E (atInfinity A).carrier +
    (below ι 1 (D.directImage.stalk (linePoint a)) : ℤ) = rationalStalkRank D.directImage a at hl
  omega

private lemma Stage.infinity_le (p : Stage ψ ι B y b F r) (hψ : ψ ≠ 1) {m : T ⊆ S}
    (s : NecklaceKatzStep ψ S T m F G p.geom.1 r) (hG : G.IsLisse) :
    Module.finrank E (atInfinity (puncturedDatum S G hG)).carrier ≤
      originRank s.dualLine.kummerTwist := by
  let D := maskedDatum S T m F p.geom.1
  let W := puncturedDatum S s.output s.lisse
  have e : completion (puncturedDatum S G hG) ≅ completion (KatzMC.normalize W) :=
    (directImage (k₀ := K) (l := 2) (W.j ≫ chart K)).mapIso s.normalized.some.symm
  have h := small_twisted_rank (D := D) hψ
    (isGeometricallyIrreducible_maskTwistOnPunctured _ _ m p.geom)
    (isPunctuallyPureOfWeight_maskTwistOnPunctured _ _ m p.wt) s.forward s.inverse
  refine (nonempty_equiv_stalk_of_iso e (infinity K)).some.toLinearEquiv
    |>.finrank_eq.trans_le (h.symm.trans_le ?_)
  exact (Multiset.card_le_card (Multiset.filter_le _ _)).trans_eq (roots_card _)

private lemma Stage.other (p : Stage ψ ι B y b F r) (hψ : ψ ≠ 1) (hy : y ∉ B)
    (hb : b ∈ B) {m : T ⊆ S} (hn : T.Nonempty) (hbt : b ∉ T)
    (s : NecklaceKatzStep ψ S T m F G p.geom.1 r)
    (ho : (gmOpen K : Set _) ⊆ Set.range s.dualLine.j.base)
    (q : Stage ψ ι B y b G d) (hd : 2 ≤ d) (v : {y} ⊆ S) :
    Module.finrank E (atInfinity (maskedDatum S _ v G q.geom.1)).carrier =
      originRank s.dualLine := by
  let t : {b} ⊆ S := Finset.singleton_subset_iff.mpr (Finset.mem_insert_of_mem hb)
  let D := maskedDatum S T m F p.geom.1
  obtain ⟨z, hz⟩ := p.rk
  obtain ⟨w, hw⟩ := q.rk
  have hw' : D.sheaf.IsPunctuallyPureOfWeight ι 0 :=
    isPunctuallyPureOfWeight_maskTwistOnPunctured _ _ m p.wt
  have hf : rationalStalkRank D.directImage b = Module.finrank E (D.sheaf.stalk z).carrier :=
    (p.mask_full m hn hbt).trans
      (hz.symm.trans (finrank_stalk_maskTwistOnPunctured _ _ _ _ z).symm)
  have e := p.reverse hψ s ho q hd t
  dsimp only at e
  have hz' : below ι 1 (D.directImage.stalk (linePoint b)) = 0 :=
    (full_pure hψ hy hb t D.lisse hw' z hf).2
  rw [hz', Nat.add_zero,
    (full_pure hψ hy hb t q.geom.1 q.wt w (q.full.trans hw.symm)).1, Nat.zero_add,
    odd_single hψ hy (Finset.singleton_subset_iff.mpr hb)
      (Finset.singleton_nonempty _) (by simp) q.geom.1 v] at e
  exact e.symm

private lemma Stage.loss (p : Stage ψ ι B y b F r) (hψ : ψ ≠ 1) (hy : y ∉ B)
    (hb : b ∈ B) {m : T ⊆ S} (hn : T.Nonempty) (hbt : b ∉ T)
    (s : NecklaceKatzStep ψ S T m F G p.geom.1 r)
    (ho : (gmOpen K : Set _) ⊆ Set.range s.dualLine.j.base)
    (q : Stage ψ ι B y b G d) (hd : 2 ≤ d) (hv : V ⊆ B) {a : K} (ha : a ∈ V) :
    rationalStalkRank (maskedDatum S _ (hv.trans (Finset.subset_insert y B)) G q.geom.1).directImage
      a ≤ rationalStalkRank (maskedDatum S T m F p.geom.1).directImage a := by
  let t : {a} ⊆ S := Finset.singleton_subset_iff.mpr (Finset.mem_insert_of_mem (hv ha))
  let v : {y} ⊆ S := Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _)
  have e := p.reverse hψ s ho q hd t
  dsimp only at e
  rw [odd_single hψ hy (Finset.singleton_subset_iff.mpr (hv ha))
    (Finset.singleton_nonempty _) (by simp) q.geom.1 v,
    p.other hψ hy hb hn hbt s ho q hd v, Nat.add_comm _ (originRank _)] at e
  rw [switch_singleton (hv.trans (Finset.subset_insert y B)) ha t q.geom.1,
    ← Nat.add_left_cancel e, point_rank]
  exact (Multiset.card_le_card (Multiset.filter_le _ _)).trans_eq (roots_card _)

private lemma Stage.margin (q : Stage ψ ι B y b G d) (hv : V ⊆ B) (hn : V.Nonempty)
    (δ : ℕ)
    (hl : ∀ a ∈ V, rationalStalkRank (maskedDatum S _ (hv.trans (Finset.subset_insert y B))
      G q.geom.1).directImage a + δ ≤
        rationalStalkRank (puncturedDatum S G q.geom.1).directImage a) :
    let A := maskedDatum S _ (hv.trans (Finset.subset_insert y B)) G q.geom.1
    let H := puncturedDatum S G q.geom.1
    (-compactlySupportedEulerChar H.directImage) + (V.card : ℤ) * δ ≤
      -compactlySupportedEulerChar A.directImage := by
  intro A H
  let m := hv.trans (Finset.subset_insert y B)
  have he : compactlySupportedEulerChar A.sheaf = compactlySupportedEulerChar A.directImage -
      ∑ a ∈ S, (rationalStalkRank A.directImage a : ℤ) :=
    compactlySupportedEulerChar_puncturedAffineLine A.sheaf
  have he' : compactlySupportedEulerChar A.sheaf = compactlySupportedEulerChar H.directImage -
      ∑ a ∈ S, (rationalStalkRank H.directImage a : ℤ) :=
    (q.exp.masked m).2.trans (compactlySupportedEulerChar_puncturedAffineLine G)
  have h : ∑ a ∈ S, ((rationalStalkRank A.directImage a : ℤ) + if a ∈ V then (δ : ℤ) else 0) ≤
      ∑ a ∈ S, (rationalStalkRank H.directImage a : ℤ) := by
    refine Finset.sum_le_sum fun a _ ↦ ?_
    split
    next ha => exact_mod_cast hl a ha
    next ha =>
      rw [add_zero]
      exact le_of_eq (congrArg Nat.cast (outside_mask m hn q.geom.1 ha))
  rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
    Finset.inter_eq_right.mpr m, Finset.sum_const, nsmul_eq_mul] at h
  omega

private lemma Stage.propagate (p : Stage ψ ι B y b F r) (hψ : ψ ≠ 1) (hy : y ∉ B)
    (hb : b ∈ B) {m : T ⊆ S} (hn : T.Nonempty) (hbt : b ∉ T)
    (s : NecklaceKatzStep ψ S T m F G p.geom.1 r)
    (ho : (gmOpen K : Set _) ⊆ Set.range s.dualLine.j.base)
    (q : Stage ψ ι B y b G d) (hd : 2 ≤ d)
    (hg : originRank s.dualLine.kummerTwist < originRank s.dualLine) : q.Ready := by
  right
  refine ⟨hd, fun V hv hn' _ ↦ ?_⟩
  let δ := originRank s.dualLine - originRank s.dualLine.kummerTwist
  have h := q.margin hv hn' δ (by
    intro a ha
    have he := p.balance hψ s ho q.geom.1 a
    have hl := p.loss hψ hy hb hn hbt s ho q hd hv ha
    unfold δ
    omega)
  dsimp only at h ⊢
  rw [p.direct hψ s q.geom.1, neg_neg] at h
  have hp : 0 < δ := Nat.sub_pos_of_lt hg
  have hc := Finset.card_pos.mpr hn'
  split
  · have hi := p.infinity_le hψ s q.geom.1
    have : 0 < (V.card : ℤ) * δ := by positivity
    omega
  next hodd =>
    rw [p.other hψ hy hb hn hbt s ho q hd]
    have hn2 : (2 : ℤ) ≤ V.card := by
      obtain ⟨n, he⟩ := Nat.not_odd_iff_even.mp hodd
      omega
    have := mul_le_mul_of_nonneg_right hn2 (Nat.cast_nonneg (α := ℤ) δ)
    unfold δ at *
    omega

private lemma Stage.advance (p : Stage ψ ι B y b F r) (hc : p.Ready)
    (hψ : ψ ≠ 1) (hy : y ∉ B) (hb : b ∈ B)
    (ht : T ⊆ B) (hn : T.Nonempty) (hbt : b ∉ T) :
    ∃ (G : WeilSheaf K 2 U) (d : ℕ) (q : Stage ψ ι B y b G d),
      q.Ready ∧ d ≤ B.card * r ∧
        Nonempty (NecklaceKatzStep ψ S T (ht.trans (Finset.subset_insert y B)) F G p.geom.1 r) := by
  let m := ht.trans (Finset.subset_insert y B)
  obtain ⟨P, ho, hp, A, ha, hi⟩ := p.opens hψ ht hn hy (hc.imp And.left And.left)
  let G := A.constantTwist (cyclotomicUnit K 2)
  let s : NecklaceKatzStep ψ S T m F G p.geom.1 r :=
    ⟨P, A, ha, hp, hi, ⟨Iso.refl _⟩, (p.dual hψ m hp ho).2⟩
  have hg := p.gain hc hψ hy hb ht hn hbt hp hi ho
  have hr : 1 ≤ r := hc.elim (fun h ↦ h.2.ge) (fun h ↦ le_trans (by decide : 1 ≤ 2) h.1)
  let d := r + originRank P - originRank P.kummerTwist
  have hd : 2 ≤ d := by unfold d; omega
  have hcap := p.cap hb m hn hbt hp
  have he : d + originRank P.kummerTwist = r + originRank P := by unfold d; omega
  have q := p.next hψ hy hn hbt s ho he
  exact ⟨G, d, q, p.propagate hψ hy hb hn hbt s ho q hd hg, by omega, ⟨s⟩⟩

private lemma start (ι : E →+* ℂ) (hψ : ψ ≠ 1) (hy : y ∉ B) (hb : b ∈ B) :
    Stage ψ ι B y b (shiftKummerOnPunctured K 2 S y (Finset.mem_insert_self _ _)) 1 := by
  have p : Prefix ψ B le_rfl (fun _ ↦ {b}) y hy
      (fun _ ↦ ⟨Finset.singleton_nonempty _, Finset.singleton_subset_iff.mpr hb⟩) 0 le_rfl
      (shiftKummerOnPunctured K 2 S y (Finset.mem_insert_self _ _)) := .start
  exact ⟨p.geometric hψ, p.pure hψ ι, p.rank, p.expansion, flat_prefix p hψ,
    jump_prefix p hψ, p.euler hψ, (full_before_first_switch p hψ hb (by omega)).1⟩

end Stage

section Norms

open Finset

private def cost (m : ℕ) : ℝ := (m : ℝ) ^ 2 + m + 3

private lemma discrepancy {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    {B : Finset K} {y : K} {a n : ℕ} (hy : y ∉ B) (hB : B.card ≤ a) (f : K → ℝ)
    (col : ∀ x ∈ insert y B, |f x| ≤ (B.card : ℝ) * n)
    (reg : ∀ x ∉ insert y B, |f x| ≤ ((B.card + 3 : ℝ) * n) / Real.sqrt (Fintype.card K : ℝ)) :
    l2Norm f ≤ cost a * n := by
  set P : Finset K := insert y B
  set r : ℝ := (n : ℝ)
  have hqpos : (0 : ℝ) < (Fintype.card K : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hrnonneg : 0 ≤ r := Nat.cast_nonneg _
  have hBa : (B.card : ℝ) ≤ (a : ℝ) := by exact_mod_cast hB
  have hPcard : (P.card : ℝ) ≤ (a : ℝ) + 1 := by
    have : P.card = B.card + 1 := Finset.card_insert_of_notMem hy
    rw [this, Nat.cast_add, Nat.cast_one]
    linarith
  have hsplit : ∑ x : K, (f x) ^ 2 =
      (∑ x ∈ P, (f x) ^ 2) + ∑ x ∈ univ \ P, (f x) ^ 2 := by
    rw [← Finset.sum_union disjoint_sdiff_self_right, Finset.union_sdiff_of_subset (subset_univ P)]
  have hcol : ∑ x ∈ P, (f x) ^ 2 ≤ ((a : ℝ) + 1) * ((a : ℝ) * r) ^ 2 := by
    calc ∑ x ∈ P, (f x) ^ 2
        ≤ ∑ _x ∈ P, ((a : ℝ) * r) ^ 2 := by
          refine Finset.sum_le_sum fun x hx => ?_
          rw [← sq_abs]
          have hbd := le_trans (col x hx)
            (mul_le_mul_of_nonneg_right hBa hrnonneg)
          exact pow_le_pow_left₀ (abs_nonneg _) hbd 2
      _ = (P.card : ℝ) * ((a : ℝ) * r) ^ 2 := by simp
      _ ≤ ((a : ℝ) + 1) * ((a : ℝ) * r) ^ 2 :=
          mul_le_mul_of_nonneg_right hPcard (sq_nonneg _)
  have hreg : ∑ x ∈ univ \ P, (f x) ^ 2 ≤ (((a : ℝ) + 3) * r) ^ 2 := by
    have hcard_le : ((univ \ P).card : ℝ) ≤ (Fintype.card K : ℝ) := by
      exact_mod_cast Finset.card_le_univ (univ \ P)
    calc ∑ x ∈ univ \ P, (f x) ^ 2
        ≤ ∑ _x ∈ univ \ P, ((((a : ℝ) + 3) * r) / Real.sqrt (Fintype.card K : ℝ)) ^ 2 := by
          refine Finset.sum_le_sum fun x hx => ?_
          have hxnot : x ∉ P := (Finset.mem_sdiff.mp hx).2
          rw [← sq_abs]
          have hbd1 := reg x hxnot
          have hbd2 : ((B.card + 3 : ℝ) * r) / Real.sqrt (Fintype.card K : ℝ) ≤
              (((a : ℝ) + 3) * r) / Real.sqrt (Fintype.card K : ℝ) := by
            refine div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _)
            exact mul_le_mul_of_nonneg_right (by linarith) hrnonneg
          exact pow_le_pow_left₀ (abs_nonneg _) (le_trans hbd1 hbd2) 2
      _ = ((univ \ P).card : ℝ) *
            ((((a : ℝ) + 3) * r) ^ 2 / (Fintype.card K : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul, div_pow, Real.sq_sqrt (le_of_lt hqpos)]
      _ ≤ (Fintype.card K : ℝ) *
            ((((a : ℝ) + 3) * r) ^ 2 / (Fintype.card K : ℝ)) :=
          mul_le_mul_of_nonneg_right hcard_le (div_nonneg (sq_nonneg _) (le_of_lt hqpos))
      _ = (((a : ℝ) + 3) * r) ^ 2 := mul_div_cancel₀ _ (ne_of_gt hqpos)
  have hsq : ∑ x : K, (f x) ^ 2 ≤ (((a : ℝ) ^ 2 + (a : ℝ) + 3) * r) ^ 2 := by
    rw [hsplit]
    have ha0 : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg a
    have hpoly : ((a : ℝ) + 1) * (a : ℝ) ^ 2 + ((a : ℝ) + 3) ^ 2 ≤
        ((a : ℝ) ^ 2 + (a : ℝ) + 3) ^ 2 := by
      nlinarith [sq_nonneg ((a : ℝ) ^ 2), sq_nonneg (a : ℝ)]
    have hcomb : ((a : ℝ) + 1) * ((a : ℝ) * r) ^ 2 + (((a : ℝ) + 3) * r) ^ 2 =
        (((a : ℝ) + 1) * (a : ℝ) ^ 2 + ((a : ℝ) + 3) ^ 2) * r ^ 2 := by ring
    have hrhs : (((a : ℝ) ^ 2 + (a : ℝ) + 3) * r) ^ 2 =
        ((a : ℝ) ^ 2 + (a : ℝ) + 3) ^ 2 * r ^ 2 := by ring
    linarith [mul_le_mul_of_nonneg_right hpoly (sq_nonneg r)]
  have hnonneg : 0 ≤ ((a : ℝ) ^ 2 + (a : ℝ) + 3) * r := by positivity
  unfold l2Norm
  calc Real.sqrt (∑ x : K, (f x) ^ 2)
      ≤ Real.sqrt ((((a : ℝ) ^ 2 + (a : ℝ) + 3) * r) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = ((a : ℝ) ^ 2 + (a : ℝ) + 3) * r := Real.sqrt_sq hnonneg

private lemma initial_error {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    {a k : ℕ} (hk : 2 ≤ k) (B : Finset K) (hB : B.card ≤ a)
    (Z : Fin k → Finset K) (y : K) (f : K → ℝ)
    (hz : ∀ x ∈ insert y B, f x = 0) (ho : ∀ x ∉ insert y B, f x = (quadraticChar K (x - y) : ℝ)) :
    l2Norm (fun x => pathVec Z y 0 hk x - f x) ≤ (a : ℝ) := by
  have hsum_le : ∑ x : K, (pathVec Z y 0 hk x - f x) ^ 2 ≤ (a : ℝ) ^ 2 := by
    have hsplit : ∑ x : K, (pathVec Z y 0 hk x - f x) ^ 2 =
        ∑ x ∈ B, (pathVec Z y 0 hk x - f x) ^ 2 := by
      refine (Finset.sum_subset (subset_univ B) ?_).symm
      intro x _ hxB
      by_cases hxy : x = y
      · subst hxy
        simp [pathVec, hz x (Finset.mem_insert_self x B)]
      · have hxnot : x ∉ insert y B := by simp [hxy, hxB]
        simp [pathVec, ho x hxnot]
    rw [hsplit]
    calc ∑ x ∈ B, (pathVec Z y 0 hk x - f x) ^ 2
        ≤ ∑ _x ∈ B, (1 : ℝ) := by
          refine Finset.sum_le_sum fun x hx => ?_
          rw [hz x (Finset.mem_insert_of_mem hx), sub_zero]
          exact quadraticChar_sq_le_one (x - y)
      _ = (B.card : ℝ) := by simp
      _ ≤ (a : ℝ) := by exact_mod_cast hB
      _ ≤ (a : ℝ) ^ 2 := by
          have ha : a ≤ a ^ 2 := by nlinarith
          exact_mod_cast ha
  unfold l2Norm
  calc Real.sqrt (∑ x : K, (pathVec Z y 0 hk x - f x) ^ 2)
      ≤ Real.sqrt ((a : ℝ) ^ 2) := Real.sqrt_le_sqrt hsum_le
    _ = (a : ℝ) := Real.sqrt_sq (Nat.cast_nonneg a)

end Norms

section Paths

variable {K : Type u} [Field K] [Fintype K] [DecidableEq K] [Fact (ringChar K ≠ 2)]
  {B T V : Finset K} {y b : K} {ψ : AddChar K E}
  {F G : WeilSheaf K 2 (puncturedAffineLine K (insert y B))}
  {r d : ℕ} {ι : E →+* ℂ} {P : LisseOnDenseOpen K 2}

local notation "S" => insert y B
local notation "U" => puncturedAffineLine K (insert y B)

private lemma Stage.curve (p : Stage ψ ι B y b F r) (hc : p.Ready)
    (hy : y ∉ B) (ht : T ⊆ B) (hn : T.Nonempty) {x : K} (hx : x ∈ S) :
    let m := ht.trans (Finset.subset_insert y B)
    let A := collisionTwist S T m x hx F
    Subsingleton (A.geometricCoinvariants (isLisse_collisionTwist m hx p.geom.1)).carrier ∧
      Module.finrank E (A.compactlySupportedCohomology 1).carrier ≤ B.card * r := by
  intro m A
  have h : Subsingleton
      (A.geometricCoinvariants (isLisse_collisionTwist m hx p.geom.1)).carrier := by
    rcases hc with ⟨rfl, -⟩ | ⟨hr, -⟩
    · exact subsingleton_geometricCoinvariants_initial m hn
        (Finset.mem_insert_self _ _) (fun h ↦ hy (ht h)) hx (Iso.refl _)
    obtain ⟨z, hz⟩ := p.rk
    exact subsingleton_geometricCoinvariants_collisionTwist m hx p.geom (hr.trans_eq hz.symm)
  obtain ⟨hm, he⟩ := p.exp.masked m
  have he' : compactlySupportedEulerChar A = -(B.card : ℤ) * r :=
    (hm.twist hx).2.trans (he.trans p.euler)
  have H := finrank_h1_eq_of_eulerChar (isLisse_collisionTwist m hx p.geom.1)
    h (r := r) (by omega : 2 ≤ B.card + 2)
    (by rw [he', show 2 - ((B.card + 2 : ℕ) : ℤ) = -(B.card : ℤ) by omega])
  rw [Nat.add_sub_cancel] at H
  exact ⟨h, H.le⟩

private lemma Stage.error (p : Stage ψ ι B y b F r) (hc : p.Ready)
    (hψ : ψ ≠ 1) (hy : y ∉ B) (ht : T ⊆ B) (hn : T.Nonempty)
    (s : NecklaceKatzStep ψ S T (ht.trans (Finset.subset_insert y B)) F G p.geom.1 r)
    {m : ℕ} (hB : B.card ≤ m) (j : ℕ) :
    l2Norm (fun x ↦ convOp (fun t ↦ mask T t * h_raw ι F t (gaussPhase ι ψ ^ j)) x -
      h_raw ι G x (gaussPhase ι ψ ^ (j + 1))) ≤ cost m * r := by
  have hz : ‖gaussPhase ι ψ ^ j‖ = 1 := by rw [norm_pow, norm_gaussPhase hψ, one_pow]
  apply discrepancy hy hB
  · intro x hx
    simp only [h_raw, hx, not_true_eq_false, ↓reduceDIte, sub_zero]
    obtain ⟨h, he⟩ := p.curve hc hy ht hn hx
    exact collision_step_bound_of_curve hy (ht.trans (Finset.subset_insert y B)) hx
      p.geom.1 p.wt h he hz
  intro x hx
  rw [pow_succ, ← s.trace ι _ x hx]
  obtain ⟨z, hz'⟩ := p.rk
  exact regular_step_bound_of_partners hψ p.wt s.forward s.inverse hz'.le s.correction hz x

omit [Fact (ringChar K ≠ 2)] in
private lemma triangle (hq : Fintype.card K % 4 = 1) (T : Finset K) (v f g : K → ℝ) :
    l2Norm (fun x ↦ convOp (fun t ↦ mask T t * v t) x - g x) ≤
      l2Norm (fun t ↦ v t - f t) + l2Norm (fun x ↦ convOp (fun t ↦ mask T t * f t) x - g x) := by
  let u := convOp (fun t ↦ mask T t * (v t - f t))
  let w := fun x ↦ convOp (fun t ↦ mask T t * f t) x - g x
  have e : (fun x ↦ convOp (fun t ↦ mask T t * v t) x - g x) = fun x ↦ u x + w x := by
    funext x
    simp only [u, w, mul_sub]
    rw [← convOp_sub (fun t ↦ mask T t * v t) (fun t ↦ mask T t * f t) x, sub_add_sub_cancel]
  rw [e]
  exact (l2Norm_add_le u w).trans (add_le_add
    ((l2Norm_convOp_le hq _).trans (l2Norm_mask_mul_le T (fun t ↦ v t - f t))) le_rfl)

variable {k m : ℕ} {Z : Fin k → Finset K}

private lemma approximate (ι : E →+* ℂ) (hψ : ψ ≠ 1) (hq : Fintype.card K % 4 = 1)
    (hy : y ∉ B) (hb : b ∈ B) (hm : 2 ≤ m) (hB : B.card ≤ m)
    (hZ : ∀ i, (Z i).Nonempty ∧ Z i ⊆ B ∧ b ∉ Z i)
    (j : ℕ) (hj : j + 2 ≤ k) :
    ∃ (F : WeilSheaf K 2 U) (r : ℕ) (p : Stage ψ ι B y b F r), p.Ready ∧ r ≤ m ^ j ∧
      l2Norm (fun x ↦ pathVec Z y j hj x - h_raw ι F x (gaussPhase ι ψ ^ j)) ≤
        cost m * (m : ℝ) ^ j := by
  induction j with
  | zero =>
    let F := shiftKummerOnPunctured K 2 S y (Finset.mem_insert_self _ _)
    refine ⟨F, 1, start ι hψ hy hb, Or.inl ⟨rfl, rfl⟩, by simp, ?_⟩
    rw [pow_zero (m : ℝ), mul_one]
    refine (initial_error hj B hB Z y _ ?_ ?_).trans ?_
    · intro x hx
      simp [h_raw, hx]
    · intro x hx
      unfold F
      rw [h_raw, dite_eq_left hx, traceFunction_shiftKummerOnPunctured,
        pow_zero, one_mul, map_intCast, Complex.intCast_re]
    · unfold cost
      linarith [sq_nonneg (m : ℝ)]
  | succ j ih =>
    have hj' : j + 2 ≤ k := by omega
    let i : Fin k := ⟨j + 1, by omega⟩
    obtain ⟨F, r, p, hc, hr, he⟩ := ih hj'
    obtain ⟨hn, ht, hu⟩ := hZ i
    obtain ⟨G, d, q, hc', hd, ⟨s⟩⟩ := p.advance hc hψ hy hb ht hn hu
    refine ⟨G, d, q, hc', hd.trans ((Nat.mul_le_mul hB hr).trans_eq (pow_succ' m j).symm), ?_⟩
    have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
    have hr' : (r : ℝ) ≤ (m : ℝ) ^ j := by exact_mod_cast hr
    have hc0 : 0 ≤ cost m := by unfold cost; positivity
    have hw := (p.error hc hψ hy ht hn s hB j).trans (mul_le_mul_of_nonneg_left hr' hc0)
    refine (triangle hq (Z i) (pathVec Z y j hj')
      (fun t ↦ h_raw ι F t (gaussPhase ι ψ ^ j))
      (fun t ↦ h_raw ι G t (gaussPhase ι ψ ^ (j + 1)))).trans ?_
    refine (add_le_add he hw).trans ?_
    rw [← two_mul, pow_succ, ← mul_assoc]
    simpa only [mul_assoc, mul_comm, mul_left_comm] using
      mul_le_mul_of_nonneg_right hm' (by positivity : 0 ≤ cost m * (m : ℝ) ^ j)

private lemma closing (hq : Fintype.card K % 4 = 1)
    (hy : y ∉ B) (hb : b ∈ B) (hm : 2 ≤ m) (hB : B.card ≤ m)
    (hk : 2 ≤ k) (hZ : ∀ i, (Z i).Nonempty ∧ Z i ⊆ B ∧ b ∉ Z i) :
    |pathClosingSum hk Z y| ≤
      (cost m + m) * (m : ℝ) ^ (k - 2) * Real.sqrt (Fintype.card K : ℝ) := by
  obtain ⟨ψ, hψ⟩ := AddChar.exists_ne_one_of_isAlgClosed K E (by
    rw [ringChar.eq_zero]
    exact (CharP.char_is_prime K (ringChar K)).ne_zero.symm)
  obtain ⟨ι⟩ := PadicAlgCl.nonempty_ringHom_complex 2
  obtain ⟨F, r, p, hc, hr, he⟩ := approximate ι hψ hq hy hb hm hB hZ (k - 2) (by omega)
  let i : Fin k := ⟨k - 1, by omega⟩
  let g : K → ℝ := fun x ↦ mask (Z i) x * (quadraticChar K (y - x) : ℝ)
  let f : K → ℝ := fun x ↦ h_raw ι F x (gaussPhase ι ψ ^ (k - 2))
  let v := pathVec Z y (k - 2) (by omega)
  let R := Real.sqrt (Fintype.card K : ℝ)
  have hg : l2Norm g ≤ R := by
    refine Real.sqrt_le_sqrt ?_
    refine (mask_l2_contraction (Z i) (fun x ↦ (quadraticChar K (y - x) : ℝ))).trans ?_
    exact (Finset.sum_le_sum (s := Finset.univ)
      (fun x _ ↦ quadraticChar_sq_le_one (y - x))).trans_eq (by simp)
  have hs : pathClosingSum hk Z y =
      (∑ x, g x * (v x - f x)) + ∑ x, g x * f x := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    change g x * v x = _
    ring
  have h₁ : |∑ x, g x * (v x - f x)| ≤ R * (cost m * (m : ℝ) ^ (k - 2)) :=
    (abs_sum_mul_le_l2Norm_mul g (fun x ↦ v x - f x)).trans
      (mul_le_mul hg he (l2Norm_nonneg _) (Real.sqrt_nonneg _))
  have h₂ : |∑ x, g x * f x| ≤ (m : ℝ) * (m : ℝ) ^ (k - 2) * R := by
    obtain ⟨hn, ht, -⟩ := hZ i
    have hx : y ∈ S := Finset.mem_insert_self _ _
    obtain ⟨h, hl⟩ := p.curve hc hy ht hn hx
    have hz : ‖gaussPhase ι ψ ^ (k - 2)‖ = 1 := by rw [norm_pow, norm_gaussPhase hψ, one_pow]
    refine (closing_sum_bound_of_curve hy (ht.trans (Finset.subset_insert y B)) hx
      p.geom.1 p.wt h hl hz).trans (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
    exact_mod_cast Nat.mul_le_mul hB hr
  rw [hs]
  refine (abs_add_le _ _).trans ((add_le_add h₁ h₂).trans_eq ?_)
  unfold R
  ring

end Paths

section Estimate

open Finset

private lemma regular {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (hq : Fintype.card K % 4 = 1) {a : ℕ} (B : Finset K) (hB : B.card ≤ a)
    {k : ℕ} (hk : 2 ≤ k) (Z : Fin k → Finset K) (y : K) (hy : y ∉ B)
    (hZ : ∀ i, (Z i).Nonempty ∧ Z i ⊆ B) :
    |pathClosingSum hk Z y| ≤
      (cost (a + 1) + (a + 1 : ℝ)) * (a + 1 : ℝ) ^ (k - 2) * Real.sqrt (Fintype.card K : ℝ) := by
  have : Fact (ringChar K ≠ 2) := ⟨char_ne_two_of_card_mod_four K hq⟩
  by_cases h : ∃ b : K, b ∉ insert y B
  · obtain ⟨b, hb⟩ := h
    have hb' : b ∉ B := fun e ↦ hb (mem_insert_of_mem e)
    have hy' : y ∉ insert b B := by
      simp only [mem_insert, not_or]
      exact ⟨fun e ↦ hb (mem_insert.mpr (.inl e.symm)), hy⟩
    have hc : (insert b B).card ≤ a + 1 := by
      rw [card_insert_of_notMem hb']
      omega
    have hpos := card_pos.mpr ((hZ ⟨0, by omega⟩).1.mono (hZ ⟨0, by omega⟩).2)
    simpa only [Nat.cast_add, Nat.cast_one] using
      closing hq hy' (mem_insert_self b B) (by omega : 2 ≤ a + 1) hc hk (Z := Z)
        (fun i ↦ ⟨(hZ i).1, (hZ i).2.trans (subset_insert b B), fun e ↦ hb' ((hZ i).2 e)⟩)
  have hsub : (univ : Finset K) ⊆ insert y B := by
    intro b _
    exact Classical.byContradiction fun e ↦ h ⟨b, e⟩
  have hq' := card_le_card hsub
  rw [card_univ, card_insert_of_notMem hy] at hq'
  have hu : (Fintype.card K : ℝ) ≤ (a : ℝ) + 1 := by exact_mod_cast hq'.trans (Nat.succ_le_succ hB)
  have hw : (1 : ℝ) ≤ Real.sqrt (Fintype.card K : ℝ) :=
    Real.one_le_sqrt.mpr (by exact_mod_cast Fintype.card_pos (α := K))
  refine (abs_pathClosingSum_le_card hq hk Z y).trans (hu.trans ?_)
  calc
    (a : ℝ) + 1 ≤ cost (a + 1) + (a + 1 : ℝ) :=
      le_add_of_nonneg_left (by unfold cost; positivity)
    _ ≤ _ := by
      rw [mul_assoc]
      exact le_mul_of_one_le_right (by unfold cost; positivity)
        (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by simp)) hw)

private lemma total {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (hq : Fintype.card K % 4 = 1) {a : ℕ} (B : Finset K) (hB : B.card ≤ a)
    {k : ℕ} (hk : 1 ≤ k) (Z : Fin k → Finset K)
    (hZ : ∀ i, (Z i).Nonempty ∧ Z i ⊆ B) :
    |necklaceSum hk Z| ≤
      ((a : ℝ) + (cost (a + 1) + (a + 1 : ℝ))) * ((a + 1 : ℝ) ^ (k - 2)) *
        (Fintype.card K : ℝ) ^ (((k : ℝ) + 1) / 2) := by
  have hcost : 0 < cost (a + 1) := by unfold cost; positivity
  by_cases hk1 : k = 1
  · subst hk1
    rw [necklaceSum_one_eq_zero, abs_zero]
    positivity
  · have hk2 : 2 ≤ k := by omega
    rw [necklaceSum_eq_sum_pathClosingSum hk2 Z]
    have hsplit : ∑ y : K, mask (Z ⟨0, by omega⟩) y * pathClosingSum hk2 Z y =
        (∑ y ∈ B, mask (Z ⟨0, by omega⟩) y * pathClosingSum hk2 Z y) +
          ∑ y ∈ univ \ B, mask (Z ⟨0, by omega⟩) y * pathClosingSum hk2 Z y := by
      rw [← Finset.sum_union disjoint_sdiff_self_right,
        Finset.union_sdiff_of_subset (subset_univ B)]
    rw [hsplit, mul_add]
    have hqnonneg : (0 : ℝ) ≤ (Fintype.card K : ℝ) := Nat.cast_nonneg _
    have hsqrt_ge_one : 1 ≤ Real.sqrt (Fintype.card K : ℝ) := by
      have h1 : (1 : ℝ) ≤ (Fintype.card K : ℝ) := by exact_mod_cast Fintype.card_pos (α := K)
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ ≤ Real.sqrt (Fintype.card K : ℝ) := Real.sqrt_le_sqrt h1
    have hsqrt_pow_k1 : (Real.sqrt (Fintype.card K : ℝ)) ^ (k + 1) =
        (Fintype.card K : ℝ) ^ (((k : ℝ) + 1) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hqnonneg]
      congr 1; push_cast; ring
    have hpow1 : (1 : ℝ) ≤ (a + 1 : ℝ) ^ (k - 2) :=
      one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) a] : (1 : ℝ) ≤ (a : ℝ) + 1)
    have hbdry : |(Real.sqrt (Fintype.card K : ℝ)) ^ (k - 2) *
          ∑ y ∈ B, mask (Z ⟨0, by omega⟩) y * pathClosingSum hk2 Z y| ≤
        (a : ℝ) * ((a + 1 : ℝ) ^ (k - 2)) * (Real.sqrt (Fintype.card K : ℝ)) ^ (k + 1) := by
      have h1 := abs_boundary_sum_le_sqrt_pow hq hk2 B hB Z
      have h2 : (Real.sqrt (Fintype.card K : ℝ)) ^ k ≤
          (Real.sqrt (Fintype.card K : ℝ)) ^ (k + 1) := by
        rw [pow_succ]
        nlinarith [pow_nonneg (Real.sqrt_nonneg (Fintype.card K : ℝ)) k]
      have h3 : (a : ℝ) ≤ (a : ℝ) * (a + 1 : ℝ) ^ (k - 2) := by
        nlinarith [Nat.cast_nonneg (α := ℝ) a]
      calc |(Real.sqrt (Fintype.card K : ℝ)) ^ (k - 2) *
              ∑ y ∈ B, mask (Z ⟨0, by omega⟩) y * pathClosingSum hk2 Z y|
          ≤ (a : ℝ) * (Real.sqrt (Fintype.card K : ℝ)) ^ k := h1
        _ ≤ (a : ℝ) * (Real.sqrt (Fintype.card K : ℝ)) ^ (k + 1) :=
            mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg a)
        _ ≤ (a : ℝ) * ((a + 1 : ℝ) ^ (k - 2)) * (Real.sqrt (Fintype.card K : ℝ)) ^ (k + 1) :=
            mul_le_mul_of_nonneg_right h3 (pow_nonneg (Real.sqrt_nonneg _) _)
    have hreg : |(Real.sqrt (Fintype.card K : ℝ)) ^ (k - 2) *
          ∑ y ∈ univ \ B, mask (Z ⟨0, by omega⟩) y * pathClosingSum hk2 Z y| ≤
        (cost (a + 1) + (a + 1 : ℝ)) * ((a + 1 : ℝ) ^ (k - 2)) *
          (Real.sqrt (Fintype.card K : ℝ)) ^ (k + 1) := by
      rw [abs_mul, abs_of_nonneg (pow_nonneg (Real.sqrt_nonneg _) _)]
      set M : ℝ := (cost (a + 1) + (a + 1 : ℝ)) * ((a + 1 : ℝ) ^ (k - 2)) *
        Real.sqrt (Fintype.card K : ℝ)
      have hsum_reg : |∑ y ∈ univ \ B, mask (Z ⟨0, by omega⟩) y * pathClosingSum hk2 Z y| ≤
          (Fintype.card K : ℝ) * M := by
        have hcard : ((univ \ B).card : ℝ) ≤ (Fintype.card K : ℝ) := by
          exact_mod_cast Finset.card_le_univ (univ \ B)
        calc |∑ y ∈ univ \ B, mask (Z ⟨0, by omega⟩) y * pathClosingSum hk2 Z y|
            ≤ ∑ y ∈ univ \ B, |mask (Z ⟨0, by omega⟩) y * pathClosingSum hk2 Z y| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _y ∈ univ \ B, M := by
              refine Finset.sum_le_sum fun y hy' => ?_
              have hy : y ∉ B := (Finset.mem_sdiff.mp hy').2
              rw [abs_mul]
              calc |mask (Z ⟨0, by omega⟩) y| * |pathClosingSum hk2 Z y|
                  ≤ 1 * M :=
                    mul_le_mul (abs_mask_le_one _ _)
                      (regular hq B hB hk2 Z y hy hZ)
                      (abs_nonneg _) zero_le_one
                _ = M := one_mul M
          _ = ((univ \ B).card : ℝ) * M := by simp
          _ ≤ (Fintype.card K : ℝ) * M :=
              mul_le_mul_of_nonneg_right hcard (by positivity)
      calc (Real.sqrt (Fintype.card K : ℝ)) ^ (k - 2) *
              |∑ y ∈ univ \ B, mask (Z ⟨0, by omega⟩) y * pathClosingSum hk2 Z y|
          ≤ (Real.sqrt (Fintype.card K : ℝ)) ^ (k - 2) * ((Fintype.card K : ℝ) * M) :=
            mul_le_mul_of_nonneg_left hsum_reg (pow_nonneg (Real.sqrt_nonneg _) _)
        _ = (cost (a + 1) + (a + 1 : ℝ)) * ((a + 1 : ℝ) ^ (k - 2)) *
              ((Real.sqrt (Fintype.card K : ℝ)) ^ (k - 2) *
                (Real.sqrt (Fintype.card K : ℝ)) ^ 2 *
                Real.sqrt (Fintype.card K : ℝ)) := by
            dsimp only [M]; rw [Real.sq_sqrt hqnonneg]; ring
        _ = (cost (a + 1) + (a + 1 : ℝ)) * ((a + 1 : ℝ) ^ (k - 2)) *
              (Real.sqrt (Fintype.card K : ℝ)) ^ (k + 1) := by
            rw [← pow_add, ← pow_succ, show k - 2 + 2 + 1 = k + 1 by omega]
    calc |(Real.sqrt (Fintype.card K : ℝ)) ^ (k - 2) *
            (∑ y ∈ B, mask (Z ⟨0, by omega⟩) y * pathClosingSum hk2 Z y) +
          (Real.sqrt (Fintype.card K : ℝ)) ^ (k - 2) *
            ∑ y ∈ univ \ B, mask (Z ⟨0, by omega⟩) y * pathClosingSum hk2 Z y|
        ≤ |(Real.sqrt (Fintype.card K : ℝ)) ^ (k - 2) *
            ∑ y ∈ B, mask (Z ⟨0, by omega⟩) y * pathClosingSum hk2 Z y| +
          |(Real.sqrt (Fintype.card K : ℝ)) ^ (k - 2) *
            ∑ y ∈ univ \ B, mask (Z ⟨0, by omega⟩) y * pathClosingSum hk2 Z y| :=
          abs_add_le _ _
      _ ≤ (a : ℝ) * ((a + 1 : ℝ) ^ (k - 2)) * (Real.sqrt (Fintype.card K : ℝ)) ^ (k + 1) +
          (cost (a + 1) + (a + 1 : ℝ)) * ((a + 1 : ℝ) ^ (k - 2)) *
            (Real.sqrt (Fintype.card K : ℝ)) ^ (k + 1) := add_le_add hbdry hreg
      _ = ((a : ℝ) + (cost (a + 1) + (a + 1 : ℝ))) * ((a + 1 : ℝ) ^ (k - 2)) *
            (Fintype.card K : ℝ) ^ (((k : ℝ) + 1) / 2) := by
          rw [hsqrt_pow_k1]; ring

/-- The necklace estimate for arbitrary nonempty masks, including repeated roots. -/
theorem necklace_estimate_unconditional :
    ∀ (a : ℕ), ∃ C : ℝ, 0 < C ∧
      ∀ (K : Type) [Field K] [Fintype K] [DecidableEq K],
        Fintype.card K % 4 = 1 →
      ∀ (B : Finset K), B.card ≤ a →
      ∀ (k : ℕ) (hk : 1 ≤ k) (Z : Fin k → Finset K),
        (∀ i, (Z i).Nonempty ∧ Z i ⊆ B) →
        |∑ x : Fin k → K,
            ∏ i : Fin k,
              (∏ z ∈ Z i, (quadraticChar K (x i - z) : ℝ)) *
                (quadraticChar K
                  (x ⟨(i.val + 1) % k,
                    Nat.mod_lt _ (Nat.lt_of_lt_of_le Nat.zero_lt_one hk)⟩ -
                    x i) : ℝ)| ≤
          C * ((a + 1 : ℝ) ^ (k - 2)) * (Fintype.card K : ℝ) ^ (((k : ℝ) + 1) / 2) := by
  intro a
  refine ⟨(a : ℝ) + (cost (a + 1) + (a + 1 : ℝ)), by unfold cost; positivity, ?_⟩
  intro K _ _ _ hq B hB k hk Z hZ
  exact total hq B hB hk Z hZ

end Estimate

/-! ## Exact ranks for the third mask -/

section Projection

open TameEulerChar

variable {K : Type u} [Field K] [Fintype K] [Fact (ringChar K ≠ 2)]
  {S T : Finset K} {F : WeilSheaf K 2 (puncturedAffineLine K S)}

local notation "L" n:max => galoisExtension K n

omit [Fintype K] in
private lemma factor_trace [Finite K] (m : T ⊆ S) (H : WeilSheaf K 2 (puncturedAffineLine K S))
    {n : ℕ} (z : (puncturedAffineLine K T ↘ Spec (.of K)).fieldPoints (L n)) :
    ((directImage (puncturedAffineLineIncl K S)).obj H).affineLineTraceFunction n
      (puncturedAffineLinePointsEquiv K T (L n) z).val =
    ((lowerStar (punctureInclusion m)).obj H).traceFunction n z := by
  let i := puncturedAffineLineIncl K T
  let f := punctureInclusion m
  have e : (directImage (puncturedAffineLineIncl K S)).obj H ≅
      (directImage i).obj ((lowerStar f).obj H) := by
    let aux (j : puncturedAffineLine K S ⟶ affineLine K) [j.IsOver (Spec (.of K))]
        [IsOpenImmersion j] [QuasiCompact j] (hj : f ≫ i = j) :
        (directImage j).obj H ≅ (directImage i).obj ((lowerStar f).obj H) := by
      subst j
      exact ((WeilSheaf.lowerStarCompIso f i).app H).symm
    exact aux _ (punctureInclusion_comp m)
  have he : (puncturedAffineLinePointsEquiv K T (L n) z).val =
      AffineSpace.fieldPointsEquiv K (L n) (i.mapFieldPoints _ z) := rfl
  rw [affineLineTraceFunction, he, Equiv.symm_apply_apply, traceFunction_eq_of_iso e]
  exact traceFunction_directImage_mapFieldPoints i _ n z

/-- The projection formula applies even at a singularity outside the mask. -/
private lemma trace_outside (m : T ⊆ S) (hn : T.Nonempty) (hf : F.IsLisse)
    {n : ℕ} (hn' : n ≠ 0) {x : L n} (hx : Good T x) :
    (maskedDatum S T m F hf).directImage.affineLineTraceFunction n x =
      mult T n x * (puncturedDatum S F hf).directImage.affineLineTraceFunction n x := by
  let z := (puncturedAffineLinePointsEquiv K T (L n)).symm ⟨x, hx⟩
  have he : puncturedAffineLinePointsEquiv K T (L n) z = ⟨x, hx⟩ := Equiv.apply_symm_apply _ _
  have h (A : WeilSheaf K 2 (puncturedAffineLine K S)) :=
    factor_trace m A z
  simp only [he] at h
  obtain ⟨a, ha⟩ := hn
  have ht : T ⊆ T := Finset.Subset.refl _
  obtain ⟨e⟩ := project_twist (punctureInclusion m)
    (isLisse_maskKummerOnPunctured K 2 T T ht) (isLisse_maskKummerOnPunctured K 2 S T m)
    (first_mask m ht ha).some (mask_square ht).some (mask_square m).some F
  refine (h (maskTwistOnPunctured S T m F)).trans ?_
  rw [mask_tensor m F, traceFunction_eq_of_iso e, traceFunction_tensorObj,
    traceFunction_maskKummerOnPunctured_extension K 2 T T ht hn' z, he]
  rw [mul_comm, ← h F]
  rfl

end Projection

section Second

variable {K : Type u} [Field K] [Fintype K] [DecidableEq K] [Fact (ringChar K ≠ 2)]
  {B T : Finset K} {y a : K} {hy : y ∉ B} {k : ℕ} {hk : 2 ≤ k} {Z : Fin k → Finset K}
  {hZ : ∀ i, (Z i).Nonempty ∧ Z i ⊆ B} {ψ : AddChar K E}
  {F G : WeilSheaf K 2 (puncturedAffineLine K (insert y B))} {hF : F.IsLisse}

local notation "S" => insert y B
local notation "L" n:max => galoisExtension K n

omit [Fintype K] [DecidableEq K] [Fact (ringChar K ≠ 2)] in
private lemma norm_mult [Finite K] (ι : E →+* ℂ) {n : ℕ} {x : L n} (hx : Good T x) :
    ‖ι (mult T n x)‖ = 1 := by
  rw [mult, map_prod, norm_prod]
  refine Finset.prod_eq_one fun a ha ↦ ?_
  rcases quadraticChar_dichotomy (F := L n) (sub_ne_zero.mpr (hx a ha)) with h | h <;>
    simp [shift, signAt, h]

private lemma count_lower {h : 3 ≤ k} (p : Prefix ψ B hk Z y hy hZ 1 h F)
    (hψ : ψ ≠ 1) (m : T ⊆ S) (hn : T.Nonempty) (ha : a ∈ insert y (Z ⟨1, hk⟩))
    (hat : a ∉ T) (ι : E →+* ℂ) :
    below ι 1 ((maskedDatum S T m F (p.geometric hψ).1).directImage.stalk (linePoint a)) = 1 := by
  let D := maskedDatum S T m F (p.geometric hψ).1
  let U := insert y (Z ⟨1, hk⟩)
  have hy' : y ∉ Z ⟨1, hk⟩ := fun e ↦ hy ((hZ _).2 e)
  have ht : (U.erase a).card = (Z ⟨1, hk⟩).card := by
    rw [Finset.card_erase_of_mem ha, Finset.card_insert_of_notMem hy', Nat.add_sub_cancel]
  obtain ⟨H, C, hH, he, hb⟩ := cover_trace ι
    (show (U.erase a).Nonempty by rw [← Finset.card_pos, ht]; exact Finset.card_pos.mpr (hZ _).1)
  obtain ⟨M, hm⟩ := prefix_model p hψ ι
  have hd : D.sheaf.IsPunctuallyPureOfWeight ι 0 :=
    isPunctuallyPureOfWeight_maskTwistOnPunctured _ _ m (p.pure hψ ι)
  have hu := D.hasWeightsAtMost_directImage hd.hasWeightsAtMost (linePoint a)
  have hu' := leading_mass (A := D.directImage.stalk (linePoint a)) Finite.one_lt_card hH
    (fun b h ↦ by simpa using hu b h) (C := C + 1 + M)
  have hl : Module.finrank E H.carrier + below ι 1 (D.directImage.stalk (linePoint a)) =
      Module.finrank E (D.directImage.stalk (linePoint a)).carrier := by
    apply hu'
    intro n hn'
    let x := algebraMap K (L n) a
    have hx : Good T x := fun b hb e ↦ hat ((algebraMap K (L n)).injective e ▸ hb)
    have hdeg := Nat.eq_one_of_dvd_one (degreeOver_finitePointOfFieldPoint_dvd
      ((AffineSpace.fieldPointsEquiv K (L 1)).symm (algebraMap K (L 1) a)))
    have hx' : D.directImage.affineLineTraceFunction n x =
        tr (D.directImage.stalk (linePoint a)) n := by
      rw [affineLineTraceFunction, traceFunction_eq_trace, point_eq, hdeg, Nat.div_one]
      rfl
    obtain ⟨g, c, hg, hc, hgc⟩ := hm n hn'
    have eq : Real.sqrt (Nat.card K : ℝ) ^ n * tnorm ι (D.directImage.stalk (linePoint a)) n =
        ‖ι (conv (mult U) n x - c)‖ := by
      change _ * ‖ι (tr _ _)‖ = _
      rw [← hx', trace_outside m hn (p.geometric hψ).1 hn' hx, map_mul, norm_mul,
        norm_mult ι hx, one_mul, ← hg, ← norm_mul, ← map_mul, hgc]
    rw [eq]
    refine (abs_sub_le _ ‖ι (conv (mult U) n x)‖ _).trans (add_le_add ?_ ?_)
    · rw [abs_sub_comm]
      refine (abs_sub_le _ ‖ι (∑ x, mult (U.erase a) n x)‖ _).trans ?_
      rw [add_comm C]
      exact add_le_add (collision_sum ι ha n) (hb n hn')
    · refine (abs_norm_sub_norm_le _ _).trans ?_
      rw [map_sub, sub_sub_cancel]
      exact hc
  unfold D at hl
  rw [he, ht, ← point_rank, outside_mask m hn (p.geometric hψ).1 hat] at hl
  have hr := first_drop p hψ a
  rw [ite_eq_left ha, necklaceRank_one] at hr
  simp only [even_iff_two_dvd] at hr
  have := Finset.card_pos.mpr (hZ ⟨1, hk⟩).1
  split at hr <;> omega

private lemma shift_bound (hψ : ψ ≠ 1) (hy : y ∉ B) {b : K} (hb : b ∈ B) (v : {y} ⊆ S)
    (h : G.IsLisse) (z : (puncturedAffineLine K S).finitePoints) :
    rationalStalkRank (puncturedDatum S G h).directImage y +
      rationalStalkRank (maskedDatum S _ v G h).directImage y ≤
        Module.finrank E (G.stalk z).carrier := by
  have aux (A : Finset K) (e : insert b (insert y (B.erase b)) = A)
      (G : WeilSheaf K 2 (puncturedAffineLine K A)) (h : G.IsLisse)
      (z : (puncturedAffineLine K A).finitePoints) (v : {y} ⊆ A) :
      rationalStalkRank (puncturedDatum A G h).directImage y +
        rationalStalkRank (maskedDatum A _ v G h).directImage y ≤
          Module.finrank E (G.stalk z).carrier := by
    subst A
    have hb' : b ∉ insert y (B.erase b) := by
      simp [show b ≠ y from fun e ↦ hy (e ▸ hb)]
    rw [point_rank, point_rank]
    exact (mask_compare hψ hb' (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _))
      (Finset.mem_singleton_self _) h z).1
  exact aux _ (by rw [Finset.insert_comm, Finset.insert_erase hb]) _ h z v

private lemma second_infty {h : 4 ≤ k} (p : Prefix ψ B hk Z y hy hZ 1 (by omega) F) (hψ : ψ ≠ 1)
    (s : NecklaceKatzStep ψ S _ (nextMask_subset y hZ 1 (by omega))
      F G hF (necklaceRank B y hy Z hZ 1 (by omega)))
    (ho : (gmOpen K : Set _) ⊆ Set.range s.dualLine.j.base)
    (hr : ∃ z, Module.finrank E (G.stalk z).carrier = necklaceRank B y hy Z hZ 2 h)
    (v : {y} ⊆ S) :
    Module.finrank E
      (atInfinity (maskedDatum S _ v G ((p.next (hj := h) s ho hr).geometric hψ).1)).carrier =
        Module.finrank E (origin s.dualLine).carrier := by
  let u := p.next (hj := h) s ho hr
  let m := nextMask_subset y hZ 1 (by omega)
  let D := maskedDatum S _ m F (p.geometric hψ).1
  obtain ⟨ι⟩ := PadicAlgCl.nonempty_ringHom_complex 2
  obtain ⟨a, ha⟩ := (hZ ⟨2, by omega⟩).1
  have ha' := (hZ _).2 ha
  let t : {a} ⊆ S := Finset.singleton_subset_iff.mpr (Finset.mem_insert_of_mem ha')
  have hz : below ι 1 (D.directImage.stalk (linePoint a)) = 0 := by
    have h₁ : rationalStalkRank D.directImage a = 0 := switched_one p hψ (hZ _).2 ha
    rw [point_rank] at h₁
    exact Nat.eq_zero_of_le_zero ((Multiset.card_le_card (Multiset.filter_le _ _)).trans_eq
      ((roots_card _).trans h₁))
  have h₁ := reverse_switch_balance (h := h) p hψ s ho hr t ι
  have h₂ := reverse_switch_balance (h := h) p hψ s ho hr v ι
  dsimp only at h₁ h₂
  have hn : y ∉ Z ⟨2, by omega⟩ := fun e ↦ hy ((hZ _).2 e)
  rw [hz, odd_single hψ hy (Finset.singleton_subset_iff.mpr ha')
    (Finset.singleton_nonempty _) (by simp) (u.geometric hψ).1 v] at h₁
  rw [count_lower p hψ m (hZ _).1 (Finset.mem_insert_self _ _) hn ι] at h₂
  obtain ⟨z, hx⟩ := u.rank
  have hb := shift_bound hψ hy ha' v (u.geometric hψ).1 z
  rw [hx] at hb
  have hu := step_finite (hj := h) p hψ s ho hr (u.geometric hψ).1 y
  rw [outside_mask m (hZ _).1 hF hn] at hu
  have hd := first_drop p hψ y
  rw [ite_eq_left (Finset.mem_insert_self _ _)] at hd
  omega

omit [Field K] [Fintype K] [Fact (ringChar K ≠ 2)] in
private lemma large_one (h : 3 ≤ k) (hy : y ∉ B)
    (hZ : ∀ i, (Z i).Nonempty ∧ Z i ⊆ B) (a : K) :
    (maskedInertia B y hy Z hZ 1 h).distLargeCount (some a) =
      if a ∈ Z ⟨2, h⟩ then 0 else if a ∈ insert y (Z ⟨1, by omega⟩) then 1 else 0 := by
  have hn : y ∉ Z ⟨1, by omega⟩ := fun e ↦ hy ((hZ _).2 e)
  rw [maskedInertia, inertia_succ 0 h hy hZ]
  simp only [LocalInertia.distLargeCount, mcStep, maskedInertia, twistStep, mem_switch]
  have h₀ : necklaceInertia B y hy Z hZ 0 (by omega) = kummerInertia y := rfl
  by_cases e : a = y
  · subst a
    simp [h₀, kummerInertia, Multiset.mem_replicate, hn,
      show y ∉ Z ⟨2, h⟩ from fun e ↦ hy ((hZ _).2 e)]
  by_cases e₁ : a ∈ Z ⟨1, by omega⟩ <;> by_cases e₂ : a ∈ Z ⟨2, h⟩ <;>
    simp [h₀, kummerInertia, Multiset.mem_replicate, e, e₁, e₂]

/-- The first masked output has exactly one lower weight at each surviving
branch point and none at the other anchors. -/
theorem below_one {h : 3 ≤ k} (p : Prefix ψ B hk Z y hy hZ 1 h F) (hψ : ψ ≠ 1)
    (ha : a ∈ B) (ι : E →+* ℂ) :
    let D := maskedDatum _ _ (nextMask_subset y hZ 1 h) F (p.geometric hψ).1
    below ι 1 (D.directImage.stalk (linePoint a)) =
      (maskedInertia B y hy Z hZ 1 h).distLargeCount (some a) := by
  intro D
  rw [large_one h hy hZ]
  have m := nextMask_subset y hZ 1 h
  split
  next ht =>
    have h₀ : rationalStalkRank D.directImage a = 0 := switched_one p hψ (hZ _).2 ht
    rw [point_rank] at h₀
    exact Nat.eq_zero_of_le_zero ((Multiset.card_le_card (Multiset.filter_le _ _)).trans_eq
      ((roots_card _).trans h₀))
  next ht =>
    split
    next hu => exact count_lower p hψ m (hZ _).1 hu ht ι
    next hu =>
      obtain ⟨z, hz⟩ := p.rank
      have hh := first_drop p hψ a
      rw [ite_eq_right hu] at hh
      have hd : rationalStalkRank D.directImage a = Module.finrank E (D.sheaf.stalk z).carrier := by
        have he : rationalStalkRank D.directImage a =
            rationalStalkRank (puncturedDatum S F (p.geometric hψ).1).directImage a :=
          outside_mask m (hZ _).1 (p.geometric hψ).1 ht
        exact he.trans ((show _ = necklaceRank B y hy Z hZ 1 h from by omega).trans
          (hz.symm.trans (finrank_stalk_maskTwistOnPunctured _ _ _ _ z).symm))
      exact (full_pure hψ hy ha (Finset.singleton_subset_iff.mpr (Finset.mem_insert_of_mem ha))
        D.lisse (isPunctuallyPureOfWeight_maskTwistOnPunctured _ _ m (p.pure hψ ι)) z hd).2

/-- At every root of the third mask, the switched stalk has the predicted
dimension, including roots present in both previous masks. -/
theorem switched_two {h : 4 ≤ k} (q : Prefix ψ B hk Z y hy hZ 2 h G) (hψ : ψ ≠ 1)
    (ht : T ⊆ B) (ha : a ∈ T) :
    rationalStalkRank (maskedDatum S T (ht.trans (Finset.subset_insert y B)) G
      (q.geometric hψ).1).directImage a =
        (maskedInertia B y hy Z hZ 1 (by omega)).distLargeCount (some a) := by
  let v : {y} ⊆ S := Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _)
  let t : {a} ⊆ S := Finset.singleton_subset_iff.mpr (Finset.mem_insert_of_mem (ht ha))
  obtain ⟨ι⟩ := PadicAlgCl.nonempty_ringHom_complex 2
  rw [switch_singleton (ht.trans (Finset.subset_insert y B)) ha t (q.geometric hψ).1]
  cases q with
  | @next _ _ F _ _ p s ho hr =>
    have e := reverse_switch_balance (h := h) p hψ s ho hr t ι
    dsimp only at e
    rw [odd_single hψ hy (Finset.singleton_subset_iff.mpr (ht ha)) (Finset.singleton_nonempty _)
      (by simp) ((p.next (hj := h) s ho hr).geometric hψ).1 v,
      second_infty (h := h) p hψ s ho hr v, below_one p hψ (ht ha) ι] at e
    omega

private lemma masked_one {h : 3 ≤ k} (p : Prefix ψ B hk Z y hy hZ 1 h F)
    (hψ : ψ ≠ 1) (a : K) :
    rationalStalkRank (maskedDatum S _ (nextMask_subset y hZ 1 h)
      F (p.geometric hψ).1).directImage a =
        (maskedInertia B y hy Z hZ 1 h).distCount (some a) := by
  simp only [maskedInertia, twistStep_distCount, mem_switch]
  split
  next ha => exact (switched_one p hψ (hZ _).2 ha).trans (opp_one h hy hZ _).symm
  next ha =>
    exact (outside_mask (nextMask_subset y hZ 1 h) (hZ _).1 (p.geometric hψ).1 ha).trans
      (unmasked_one p hψ a)

/-- At the third interior mask the aggregate finite-rank test always passes. -/
theorem repeatBalance_two {h : 4 ≤ k} (q : Prefix ψ B hk Z y hy hZ 2 h G) (hψ : ψ ≠ 1) :
    RepeatBalance (j := 1) q hψ := by
  unfold RepeatBalance
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  have h₁ := switched_two q hψ (hZ _).2 (Finset.mem_filter.mp ha).1
  have h₂ : rationalStalkRank (puncturedDatum S G (q.geometric hψ).1).directImage a =
      (necklaceInertia B y hy Z hZ 2 h).distCount (some a) := by
    cases q with
    | @next _ _ F _ _ p s ho hr =>
      have he := step_finite (hj := h) p hψ s ho hr ((p.next s ho hr).geometric hψ).1 a
      rw [masked_one p hψ] at he
      rw [inertia_succ 1 h hy hZ, mcStep_distCount, ← necklaceRank_succ h]
      have le := (admissible 1 (by omega) hy hZ).2.1
      rw [← necklaceRank_succ h] at le
      change _ + (maskedInertia B y hy Z hZ 1 (by omega)).rank = _ at he
      omega
  rw [h₁, h₂, inertia_succ 1 h hy hZ, mcStep_oppCount]

omit [Field K] [Fintype K] [Fact (ringChar K ≠ 2)] in
private lemma large_infty (h : 3 ≤ k) (hy : y ∉ B)
    (hZ : ∀ i, (Z i).Nonempty ∧ Z i ⊆ B) :
    (maskedInertia B y hy Z hZ 1 h).distLargeCount none =
      if Odd (Z ⟨2, h⟩).card then 0 else if Odd (Z ⟨1, by omega⟩).card then 1 else 0 := by
  have hn (T : Finset K) : none ∈ switchSet T ↔ Odd T.card := by
    unfold switchSet
    split <;> simp_all
  rw [maskedInertia, inertia_succ 0 h hy hZ]
  simp only [LocalInertia.distLargeCount, mcStep, maskedInertia, twistStep, hn]
  have h₀ : necklaceInertia B y hy Z hZ 0 (by omega) = kummerInertia y := rfl
  by_cases e₁ : Odd (Z ⟨1, by omega⟩).card <;> by_cases e₂ : Odd (Z ⟨2, h⟩).card <;>
    simp [h₀, kummerInertia, Multiset.mem_replicate, e₁, e₂]

/-- The required small spectrum is empty if the second mask is odd or the first is even. -/
theorem small_one {h : 3 ≤ k} (p : Prefix ψ B hk Z y hy hZ 1 h F)
    (hψ : ψ ≠ 1) {P : LisseOnDenseOpen K 2}
    (hp : (maskedDatum S _ (nextMask_subset y hZ 1 h) F (p.geometric hψ).1).IsFourierPartner ψ P)
    (ho : (gmOpen K : Set _) ⊆ Set.range P.j.base)
    (he : Odd (Z ⟨2, h⟩).card ∨ Even (Z ⟨1, hk⟩).card) (ι : E →+* ℂ) :
    (small ι (origin P.kummerTwist)).card =
      (maskedInertia B y hy Z hZ 1 h).distLargeCount none := by
  have hr := twisted_origin_one p hψ hp
  rw [large_infty h hy hZ]
  split
  next hodd =>
    rw [ite_eq_left hodd] at hr
    exact Nat.eq_zero_of_le_zero ((Multiset.card_le_card (Multiset.filter_le _ _)).trans_eq
      ((roots_card _).trans hr))
  next hodd =>
    have hev := he.resolve_left hodd
    rw [ite_eq_right hodd] at hr
    rw [ite_eq_right (Nat.not_odd_iff_even.mpr hev)]
    have hm : Module.finrank E (origin P.kummerTwist).carrier = necklaceRank B y hy Z hZ 1 h := by
      rw [hr, necklaceRank_one, ite_eq_left hev, Nat.add_sub_cancel]
    rw [high Finite.one_lt_card (pure_of_maximal p hψ _ hp ho hm ι).2, Multiset.card_zero]

/-- The ordinary Fourier origin equality is unconditional through the third interior mask. -/
theorem first_origin_two {h : 4 ≤ k} (q : Prefix ψ B hk Z y hy hZ 2 h G) (hψ : ψ ≠ 1)
    {P : LisseOnDenseOpen K 2}
    (hp : (maskedDatum S _ (nextMask_subset y hZ 2 h) G (q.geometric hψ).1).IsFourierPartner ψ P) :
    let I := maskedInertia B y hy Z hZ 2 h
    I.rank + Module.finrank E (origin P).carrier =
      ∑ a ∈ S, (I.rank - I.distCount (some a)) := by
  apply (finite_sum_iff_origin q hψ hp).mp
  have he := repeatBalance_two q hψ
  cases q with
  | @next _ _ F _ _ p s ho hr =>
    exact (fits_step (h := h) p hψ s ho hr
      (Finset.sum_congr rfl fun a _ ↦ masked_one p hψ a)).mp he

end Second

section Free

variable {K : Type u} [Field K] [Fintype K] [DecidableEq K] [Fact (ringChar K ≠ 2)]
  {B T : Finset K} {y a : K} {hy : y ∉ B} {k : ℕ} {hk : 2 ≤ k} {Z : Fin k → Finset K}
  {hZ : ∀ i, (Z i).Nonempty ∧ Z i ⊆ B} {ψ : AddChar K E}
  {F G : WeilSheaf K 2 (puncturedAffineLine K (insert y B))} {hF : F.IsLisse}

local notation "S" => insert y B
local notation "L" n:max => galoisExtension K n

variable {b : K} {j : ℕ}

/-- A full auxiliary puncture determines the twisted origin for either mask parity. -/
theorem origin_of_spare {hj : j + 2 ≤ k} (p : Prefix ψ B hk Z y hy hZ j hj F)
    (hψ : ψ ≠ 1) (hj' : 1 ≤ j) (hb : b ∈ B)
    (hf : ∀ i : ℕ, ∀ hi : i ≤ j, b ∉ Z ⟨i + 1, by omega⟩)
    {P : LisseOnDenseOpen K 2}
    (hp : (maskedDatum S _ (nextMask_subset y hZ j hj) F (p.geometric hψ).1).IsFourierPartner ψ P)
    (v : {y} ⊆ S) :
    Module.finrank E (origin P.kummerTwist).carrier =
      if Odd (Z ⟨j + 1, hj⟩).card then
        Module.finrank E (atInfinity (puncturedDatum S F (p.geometric hψ).1)).carrier
      else Module.finrank E (atInfinity (maskedDatum S _ v F (p.geometric hψ).1)).carrier := by
  obtain ⟨Q, ho, hq, G, hg, hi⟩ := exists_opens p hψ
  obtain ⟨e⟩ := partner_iso hp hq
  obtain ⟨u⟩ := twist_iso e ho
  let t : {b} ⊆ S := Finset.singleton_subset_iff.mpr (Finset.mem_insert_of_mem hb)
  have hr := (full_before_first_switch p hψ hb fun i hi ↦ hf i hi.le).1
  have m := nextMask_subset y hZ j hj
  have he := (outside_mask m (hZ _).1 (p.geometric hψ).1 (hf j le_rfl)).trans hr
  refine (nonempty_equiv_stalk_of_iso u _).some.toLinearEquiv.finrank_eq.trans ?_
  refine (twisted_of_full p hψ hj' m hq hg hi ho hb t he).trans ?_
  exact switch_infinity hψ hy (hZ _).2 (hZ _).1 (p.geometric hψ).1 hb t v

/-- With a puncture unused so far, an even switch always recovers the ordinary
origin rank. An odd switch counts precisely the roots of norm at most one. -/
theorem later_origin_of_spare {h : j + 3 ≤ k}
    (p : Prefix ψ B hk Z y hy hZ j (by omega) F) (hψ : ψ ≠ 1)
    (s : NecklaceKatzStep ψ S _ (nextMask_subset y hZ j (by omega))
      F G hF (necklaceRank B y hy Z hZ j (by omega)))
    (ho : (gmOpen K : Set _) ⊆ Set.range s.dualLine.j.base)
    (hr : ∃ z, Module.finrank E (G.stalk z).carrier = necklaceRank B y hy Z hZ (j + 1) h)
    (hb : b ∈ B) (hf : ∀ i : ℕ, ∀ hi : i ≤ j + 1, b ∉ Z ⟨i + 1, by omega⟩)
    {P : LisseOnDenseOpen K 2}
    (hp : (maskedDatum S _ (nextMask_subset y hZ (j + 1) h) G
      ((p.next s ho hr).geometric hψ).1).IsFourierPartner ψ P) (ι : E →+* ℂ) :
    Module.finrank E (origin P.kummerTwist).carrier =
      if Odd (Z ⟨j + 2, h⟩).card then (small ι (origin s.dualLine.kummerTwist)).card
      else Module.finrank E (origin s.dualLine).carrier := by
  let q := p.next (hj := h) s ho hr
  let v : {y} ⊆ S := Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _)
  let t : {b} ⊆ S := Finset.singleton_subset_iff.mpr (Finset.mem_insert_of_mem hb)
  have hm := nextMask_subset y hZ j (by omega)
  have hu := (full_before_first_switch p hψ hb fun i hi ↦ hf i (by omega)).1
  have he := (outside_mask hm (hZ _).1 (p.geometric hψ).1 (hf j (by omega))).trans hu
  rw [origin_of_spare q hψ (by omega) hb hf hp v]
  split
  · rw [← roots_card, infinity_after (h := h) p hψ s ho hr ι]
  refine (odd_single hψ hy (Finset.singleton_subset_iff.mpr hb) (Finset.singleton_nonempty _)
    (by simp) (q.geometric hψ).1 v).symm.trans ?_
  exact (switch_of_full (h := h) p hψ s ho hr hb hb t ι he).1

/-- With a spare puncture, the two remaining tests use only the spectra
before the next convolution. The finite test is automatic for the third mask. -/
def SpectralTests (hψ : ψ ≠ 1) (B : Finset K) (hk : 2 ≤ k) (Z : Fin k → Finset K)
    (y : K) (hy : y ∉ B) (hZ : ∀ i, (Z i).Nonempty ∧ Z i ⊆ B) (ι : E →+* ℂ) : Prop :=
  ∀ (j : ℕ) (_ : 1 ≤ j) (h : j + 4 ≤ k)
    (F G : WeilSheaf K 2 (puncturedAffineLine K (insert y B)))
    (hF : F.IsLisse) (p : Prefix ψ B hk Z y hy hZ j (by omega) F)
    (s : NecklaceKatzStep ψ (insert y B) _ (nextMask_subset y hZ j (by omega))
      F G hF (necklaceRank B y hy Z hZ j (by omega)))
    (ho : (gmOpen K : Set _) ⊆ Set.range s.dualLine.j.base)
    (hr : ∃ z, Module.finrank E (G.stalk z).carrier = necklaceRank B y hy Z hZ (j + 1) (by omega)),
    let q := p.next (hj := by omega) s ho hr
    let D := maskedDatum _ _ (nextMask_subset y hZ j (by omega)) F (p.geometric hψ).1
    let H := puncturedDatum _ G (q.geometric hψ).1
    let I := necklaceInertia B y hy Z hZ (j + 1) (by omega)
    (2 ≤ j →
      (∑ a ∈ repeatedRoots Z j (by omega), ((rationalStalkRank H.directImage a : ℤ) -
        below ι 1 (D.directImage.stalk (linePoint a)))) =
      ∑ a ∈ repeatedRoots Z j (by omega), ((I.distCount (some a) : ℤ) - I.oppCount (some a))) ∧
    (Odd (Z ⟨j + 2, by omega⟩).card →
      (small ι (origin s.dualLine.kummerTwist)).card =
        (maskedInertia B y hy Z hZ j (by omega)).distLargeCount none)

private lemma finite_spectral {h : j + 3 ≤ k}
    (p : Prefix ψ B hk Z y hy hZ j (by omega) F) (hψ : ψ ≠ 1)
    (s : NecklaceKatzStep ψ S _ (nextMask_subset y hZ j (by omega))
      F G hF (necklaceRank B y hy Z hZ j (by omega)))
    (ho : (gmOpen K : Set _) ⊆ Set.range s.dualLine.j.base)
    (hr : ∃ z, Module.finrank E (G.stalk z).carrier = necklaceRank B y hy Z hZ (j + 1) h)
    (hb : b ∈ B) (hf : ∀ i : ℕ, ∀ hi : i ≤ j, b ∉ Z ⟨i + 1, by omega⟩) (ι : E →+* ℂ) :
    let q := p.next (hj := h) s ho hr
    let D := maskedDatum _ _ (nextMask_subset y hZ j (by omega)) F (p.geometric hψ).1
    let H := puncturedDatum _ G (q.geometric hψ).1
    let I := necklaceInertia B y hy Z hZ (j + 1) h
    RepeatBalance q hψ ↔
      (∑ a ∈ repeatedRoots Z j h, ((rationalStalkRank H.directImage a : ℤ) -
        below ι 1 (D.directImage.stalk (linePoint a)))) =
      ∑ a ∈ repeatedRoots Z j h, ((I.distCount (some a) : ℤ) - I.oppCount (some a)) := by
  intro q D H I
  have hm := nextMask_subset y hZ j (by omega)
  have hu := (full_before_first_switch p hψ hb fun i hi ↦ hf i hi.le).1
  have he := (outside_mask hm (hZ _).1 (p.geometric hψ).1 (hf j le_rfl)).trans hu
  unfold RepeatBalance
  refine iff_of_eq (congrArg (· = _) (Finset.sum_congr rfl fun a ha ↦ ?_))
  have ha' := (Finset.mem_filter.mp ha).1
  have hB := (hZ _).2 ha'
  let t : {a} ⊆ S := Finset.singleton_subset_iff.mpr (Finset.mem_insert_of_mem hB)
  rw [switch_singleton (nextMask_subset y hZ (j + 1) h) ha' t (q.geometric hψ).1,
    (switch_of_full (h := h) p hψ s ho hr hB hb t ι he).2]

/-- A spare anchor may depend on the stage. The test only needs unused
anchors through the current interior mask. -/
def Spare (B : Finset K) (Z : Fin k → Finset K) : Prop :=
  ∀ j : ℕ, 1 ≤ j → ∀ _ : j + 4 ≤ k,
    ∃ b ∈ B, ∀ i : ℕ, ∀ hi : i ≤ j + 1, b ∉ Z ⟨i + 1, by omega⟩

/-- A stagewise spectral characterization with no choice of a new Fourier partner. -/
theorem laterSwitches_iff_spectral {hψ : ψ ≠ 1} (hs : Spare B Z) (ι : E →+* ℂ) :
    LaterSwitches hψ B hk Z y hy hZ ↔ SpectralTests hψ B hk Z y hy hZ ι := by
  constructor
  · intro H j hj h F G hF p s ho hr q D A I
    obtain ⟨b, hb, hf⟩ := hs j hj h
    obtain ⟨he, P, _, hp, ht⟩ := H j hj h F G hF p s ho hr
    refine ⟨fun _ ↦ (finite_spectral (h := by omega) p hψ s ho hr hb
      (fun i hi ↦ hf i (by omega)) ι).mp he, fun hod ↦ ?_⟩
    have hu := later_origin_of_spare (h := by omega) p hψ s ho hr hb hf hp ι
    rw [ite_eq_left hod] at ht hu
    exact hu.symm.trans ht
  intro H j hj h F G hF p s ho hr q D
  obtain ⟨b, hb, hf⟩ := hs j hj h
  obtain ⟨he, ht⟩ := H j hj h F G hF p s ho hr
  obtain ⟨P, hu, hp, -⟩ := exists_opens q hψ
  refine ⟨?_, P, hu, hp, (later_origin_of_spare (h := by omega) p hψ s ho hr hb hf hp ι).trans ?_⟩
  · by_cases h' : 2 ≤ j
    · exact (finite_spectral (h := by omega) p hψ s ho hr hb
        (fun i hi ↦ hf i (by omega)) ι).mpr (he h')
    have : j = 1 := by omega
    subst j
    exact repeatBalance_two q hψ
  split
  next hod => exact ht hod
  next => rfl

/-- With a spare puncture, only the parity pattern odd, even, odd can
require another weight computation at length five. -/
theorem originCalculation_of_le_five_of_spare {hψ : ψ ≠ 1}
    (hlen : k ≤ 5) (hs : Spare B Z)
    (he : ∀ h : 5 ≤ k, Odd (Z ⟨3, by omega⟩).card →
      Odd (Z ⟨2, by omega⟩).card ∨ Even (Z ⟨1, hk⟩).card) :
    OriginCalculation hψ B hk Z y hy hZ := by
  obtain ⟨ι⟩ := PadicAlgCl.nonempty_ringHom_complex 2
  apply originCalculation_iff_later.mpr
  apply (laterSwitches_iff_spectral hs ι).mpr
  intro j hj h F G hF p s ho hr q D H I
  have : j = 1 := by omega
  subst j
  exact ⟨fun h' ↦ by omega, fun hod ↦ small_one p hψ s.forward ho (he h hod) ι⟩

/-- Length five with an unused anchor and no odd, even, odd pattern. -/
theorem nonempty_necklaceKatzChain_five_of_spare (hψ : ψ ≠ 1)
    (B : Finset K) (Z : Fin 5 → Finset K) (y : K) (hy : y ∉ B)
    (hZ : ∀ i, (Z i).Nonempty ∧ Z i ⊆ B)
    (hs : ∃ b ∈ B, b ∉ Z 1 ∧ b ∉ Z 2 ∧ b ∉ Z 3)
    (he : Odd (Z 3).card → Odd (Z 2).card ∨ Even (Z 1).card) :
    Nonempty (NecklaceKatzChain ψ B (by decide) Z y hy hZ) := by
  apply nonempty_necklaceKatzChain_of_local (hψ := hψ)
  apply localCalculation_of_origin
  apply originCalculation_of_le_five_of_spare le_rfl _ (fun _ ↦ he)
  intro j hj h
  obtain ⟨b, hb, h₁, h₂, h₃⟩ := hs
  refine ⟨b, hb, fun i hi ↦ ?_⟩
  have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases this with rfl | rfl | rfl
  · exact h₁
  · exact h₂
  · exact h₃

end Free

section Cut

variable {K : Type u} [Field K] [Fintype K] [DecidableEq K] [Fact (ringChar K ≠ 2)]
  {B T : Finset K} {y a : K} {hy : y ∉ B} {k : ℕ} {hk : 2 ≤ k} {Z : Fin k → Finset K}
  {hZ : ∀ i, (Z i).Nonempty ∧ Z i ⊆ B} {ψ : AddChar K E}
  {F G : WeilSheaf K 2 (puncturedAffineLine K (insert y B))} {hF : F.IsLisse}

local notation "S" => insert y B
local notation "L" n:max => galoisExtension K n

private lemma at_cut (ht : T ⊆ B) (hn : T.Nonempty) (ha : a ∉ T) (hG : G.IsLisse)
    (v : {a} ⊆ S) :
    let m := ht.trans (Finset.subset_insert y B)
    let A := maskedDatum S _ v (maskTwistOnPunctured S T m G)
      (isLisse_maskTwistOnPunctured _ _ m hG)
    rationalStalkRank A.directImage a =
      rationalStalkRank (maskedDatum S _ v G hG).directImage a := by
  intro m A
  have h := outside_mask m hn (isLisse_maskTwistOnPunctured _ _ v hG) ha
  refine Eq.trans ?_ h
  have : SmoothOfRelativeDimension 1 (affineLine K ↘ Spec (.of K)) := by
    simpa using AffineSpace.smoothOfRelativeDimension_over PUnit.{u + 1} (Spec (.of K))
  have := SmoothOfRelativeDimension.smooth 1 (affineLine K ↘ Spec (.of K))
  have : GeometricallyConnected (affineLine K ↘ Spec (.of K)) :=
    GeometricallyConnected.of_geometricallyIrreducible _
  have : IsCurve (affineLine K ↘ Spec (.of K)) :=
    { krullDim_le_one := by
        exact_mod_cast topologicalKrullDim_le_of_smoothOfRelativeDimension
          (affineLine K ↘ Spec (.of K)) 1 }
  have : IsCurve (puncturedAffineLine K S ↘ Spec (.of K)) :=
    { krullDim_le_one := by
        exact_mod_cast topologicalKrullDim_le_of_smoothOfRelativeDimension
          (puncturedAffineLine K S ↘ Spec (.of K)) 1 }
  have : ConnectedSpace (puncturedAffineLine K S) :=
    GeometricallyConnected.connectedSpace_of_subsingleton (puncturedAffineLine K S ↘ Spec (.of K))
  let j := puncturedAffineLineIncl K S
  obtain ⟨x, hx⟩ := (puncturedAffineLine K S ↘ Spec (.of K)).exists_mem_finitePoints
  let z : (puncturedAffineLine K S).finitePoints := ⟨x, hx⟩
  rw [point_rank, point_rank]
  exact swap_rank j (linePoint a) (missing (v (Finset.mem_singleton_self _))) z
    (isLisse_maskKummerOnPunctured K 2 S {a} v) (isLisse_maskKummerOnPunctured K 2 S T m) hG

private lemma switch_at_cut {h : 4 ≤ k} (p : Prefix ψ B hk Z y hy hZ 1 (by omega) F)
    (hψ : ψ ≠ 1)
    (s : NecklaceKatzStep ψ S _ (nextMask_subset y hZ 1 (by omega))
      F G hF (necklaceRank B y hy Z hZ 1 (by omega)))
    (ho : (gmOpen K : Set _) ⊆ Set.range s.dualLine.j.base)
    (hr : ∃ z, Module.finrank E (G.stalk z).carrier = necklaceRank B y hy Z hZ 2 h)
    (v : {y} ⊆ S) :
    rationalStalkRank (maskedDatum S _ v G ((p.next (hj := h) s ho hr).geometric hψ).1).directImage
      y = 1 := by
  obtain ⟨ι⟩ := PadicAlgCl.nonempty_ringHom_complex 2
  have hn : y ∉ Z ⟨2, by omega⟩ := fun e ↦ hy ((hZ _).2 e)
  have e := reverse_switch_balance (h := h) p hψ s ho hr v ι
  dsimp only at e
  rw [count_lower p hψ (nextMask_subset y hZ 1 (by omega)) (hZ _).1
    (Finset.mem_insert_self _ _) hn ι, second_infty (h := h) p hψ s ho hr v] at e
  omega

/-- The exact remaining comparison at length five, even if every anchor occurs.
The lower weights are counted at the cut in the normalized third output. -/
theorem third_origin_balance {h : 4 ≤ k} (p : Prefix ψ B hk Z y hy hZ 1 (by omega) F)
    (hψ : ψ ≠ 1)
    (s : NecklaceKatzStep ψ S _ (nextMask_subset y hZ 1 (by omega))
      F G hF (necklaceRank B y hy Z hZ 1 (by omega)))
    (ho : (gmOpen K : Set _) ⊆ Set.range s.dualLine.j.base)
    (hr : ∃ z, Module.finrank E (G.stalk z).carrier = necklaceRank B y hy Z hZ 2 h)
    {P W : LisseOnDenseOpen K 2}
    (hp : (maskedDatum S _ (nextMask_subset y hZ 2 h) G
      ((p.next (hj := h) s ho hr).geometric hψ).1).IsFourierPartner ψ P)
    (hi : P.kummerTwist.IsFourierPartner ψ⁻¹ W)
    (hu : (gmOpen K : Set _) ⊆ Set.range P.j.base) (ι : E →+* ℂ) :
    Module.finrank E (origin P.kummerTwist).carrier +
      below ι 1 ((KatzMC.normalize W).directImage.stalk (linePoint y)) =
        1 + if Odd (Z ⟨3, h⟩).card then (small ι (origin s.dualLine.kummerTwist)).card
        else Module.finrank E (origin s.dualLine).carrier := by
  let q := p.next (hj := h) s ho hr
  let v : {y} ⊆ S := Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _)
  let m := nextMask_subset y hZ 2 h
  have e := twisted_switch_balance q hψ (by omega) m hp hi hu v ι
  dsimp only at e
  rw [at_cut (hZ _).2 (hZ _).1 (fun e ↦ hy ((hZ _).2 e)) (q.geometric hψ).1 v,
    switch_at_cut (h := h) p hψ s ho hr v] at e
  refine e.trans (congrArg (1 + ·) ?_)
  split
  next hod =>
    rw [odd_pair hψ hy (hZ _).2 (hZ _).1 hod (q.geometric hψ).1 v, ← roots_card,
      infinity_after (h := h) p hψ s ho hr ι]
  next he =>
    rw [swap_infty (hZ _).2 (q.geometric hψ).1 v,
      even_infinity hψ m (hZ _).1 (Nat.not_odd_iff_even.mp he)
        (isLisse_maskTwistOnPunctured _ _ v (q.geometric hψ).1)]
    exact second_infty (h := h) p hψ s ho hr v

/-- Without a spare puncture, a root of the second mask omitted from the
third still suffices in the vanishing case. -/
theorem originCalculation_of_le_five_of_gap {hψ : ψ ≠ 1}
    (hlen : k ≤ 5)
    (he : ∀ h : 5 ≤ k, Odd (Z ⟨3, by omega⟩).card ∧
      (Odd (Z ⟨2, by omega⟩).card ∨ Even (Z ⟨1, hk⟩).card) ∧
      ∃ a ∈ Z ⟨2, by omega⟩, a ∉ Z ⟨3, by omega⟩) :
    OriginCalculation hψ B hk Z y hy hZ := by
  apply originCalculation_iff_later.mpr
  intro j hj h F G hF p s ho hr q D
  have : j = 1 := by omega
  subst j
  obtain ⟨P, hu, hp, W, hw, hi⟩ := exists_opens q hψ
  refine ⟨repeatBalance_two q hψ, P, hu, hp, ?_⟩
  obtain ⟨hod, hev, a, ha, hn⟩ := he h
  have ha' := (hZ _).2 ha
  let v : {y} ⊆ S := Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _)
  let t : {a} ⊆ S := Finset.singleton_subset_iff.mpr (Finset.mem_insert_of_mem ha')
  have hl := twisted_le_switch q hψ (by omega) (nextMask_subset y hZ 2 (by omega)) hp hi hu t
  dsimp only at hl
  rw [at_cut (hZ _).2 (hZ _).1 hn (q.geometric hψ).1 t,
    switched_two q hψ (Finset.singleton_subset_iff.mpr ha') (Finset.mem_singleton_self _),
    large_one (by omega) hy hZ, ite_eq_left ha, zero_add,
    switch_infinity hψ hy (hZ _).2 (hZ _).1 (q.geometric hψ).1 ha' t v,
    ite_eq_left hod] at hl
  obtain ⟨ι⟩ := PadicAlgCl.nonempty_ringHom_complex 2
  rw [← roots_card (atInfinity (puncturedDatum S G (q.geometric hψ).1)),
    infinity_after (h := by omega) p hψ s ho hr ι, small_one p hψ s.forward ho hev ι] at hl
  rw [ite_eq_left hod]
  refine le_antisymm hl ?_
  rw [large_infty (by omega) hy hZ]
  rcases hev with h₂ | h₁
  · rw [ite_eq_left h₂]
    exact Nat.zero_le _
  rw [ite_eq_right (Nat.not_odd_iff_even.mpr h₁), ite_self]
  exact Nat.zero_le _

/-- The test for length five is a single weight count at the cut when the third
mask is even. For an odd mask the second twisted origin contributes as well. -/
def CutTest (hψ : ψ ≠ 1) (B : Finset K) (hk : 2 ≤ k) (Z : Fin k → Finset K)
    (y : K) (hy : y ∉ B) (hZ : ∀ i, (Z i).Nonempty ∧ Z i ⊆ B) (ι : E →+* ℂ) : Prop :=
  ∀ (h : 5 ≤ k) (F G : WeilSheaf K 2 (puncturedAffineLine K (insert y B)))
    (hF : F.IsLisse) (p : Prefix ψ B hk Z y hy hZ 1 (by omega) F)
    (s : NecklaceKatzStep ψ (insert y B) _ (nextMask_subset y hZ 1 (by omega))
      F G hF (necklaceRank B y hy Z hZ 1 (by omega)))
    (ho : (gmOpen K : Set _) ⊆ Set.range s.dualLine.j.base)
    (hr : ∃ z, Module.finrank E (G.stalk z).carrier = necklaceRank B y hy Z hZ 2 (by omega))
    (P W : LisseOnDenseOpen K 2),
    (maskedDatum _ _ (nextMask_subset y hZ 2 (by omega)) G
      ((p.next (hj := by omega) s ho hr).geometric hψ).1).IsFourierPartner ψ P →
    P.kummerTwist.IsFourierPartner ψ⁻¹ W →
    (gmOpen K : Set _) ⊆ Set.range P.j.base →
    let c := below ι 1 ((KatzMC.normalize W).directImage.stalk (linePoint y))
    if Odd (Z ⟨3, by omega⟩).card then
      c + (maskedInertia B y hy Z hZ 1 (by omega)).distLargeCount none =
        1 + (small ι (origin s.dualLine.kummerTwist)).card
    else c = 1

/-- An exact equivalence for every field size. No auxiliary point is needed. -/
theorem originCalculation_iff_cut {hψ : ψ ≠ 1} (hlen : k ≤ 5) (ι : E →+* ℂ) :
    OriginCalculation hψ B hk Z y hy hZ ↔ CutTest hψ B hk Z y hy hZ ι := by
  constructor
  · intro H h F G hF p s ho hr P W hp hi hu
    have q := p.next (hj := by omega) s ho hr
    have he := (H 2 (by omega) h G q P hp).2
    have hf : Fits p hψ := Finset.sum_congr rfl fun a _ ↦ masked_one p hψ a
    have hl := third_origin_balance (h := by omega) p hψ s ho hr hp hi hu ι
    have hr' := infinity_update p hψ (by omega) hf s.forward
    dsimp only at he ⊢
    rw [hr'] at he
    by_cases h₃ : Odd (Z ⟨3, by omega⟩).card
    · rw [ite_eq_left h₃] at he hl ⊢
      unfold origin at hl ⊢
      omega
    · rw [ite_eq_right h₃] at he hl ⊢
      unfold origin at hl
      omega
  intro H
  apply originCalculation_iff_later.mpr
  intro j hj h F G hF p s ho hr q D
  have : j = 1 := by omega
  subst j
  obtain ⟨P, hu, hp, W, hw, hi⟩ := exists_opens q hψ
  refine ⟨repeatBalance_two q hψ, P, hu, hp, ?_⟩
  have he := H h F G hF p s ho hr P _ hp hi hu
  have hl := third_origin_balance (h := by omega) p hψ s ho hr hp hi hu ι
  dsimp only at he
  by_cases h₃ : Odd (Z ⟨3, by omega⟩).card
  · rw [ite_eq_left h₃] at he hl ⊢
    unfold origin at hl he
    omega
  · rw [ite_eq_right h₃] at he hl ⊢
    unfold origin at hl
    omega

/-- At length five one can use any second prefix and any third forward partner.
The single twisted origin rank is necessary and sufficient for a chain. -/
theorem nonempty_necklaceKatzChain_five_iff {Z : Fin 5 → Finset K}
    {hZ : ∀ i, (Z i).Nonempty ∧ Z i ⊆ B}
    (q : Prefix ψ B (by decide) Z y hy hZ 2 (by decide) G) (hψ : ψ ≠ 1)
    {P : LisseOnDenseOpen K 2}
    (hp : (maskedDatum S _ (nextMask_subset y hZ 2 (by decide))
      G (q.geometric hψ).1).IsFourierPartner ψ P) :
    Nonempty (NecklaceKatzChain ψ B (by decide) Z y hy hZ) ↔
      Module.finrank E (origin P.kummerTwist).carrier =
        (maskedInertia B y hy Z hZ 2 (by decide)).distCount none := by
  constructor
  · rintro ⟨C⟩
    exact (origins_iff_of_chain q hψ C le_rfl hp).mp (first_origin_two q hψ hp)
  intro he
  apply nonempty_necklaceKatzChain_of_local (hψ := hψ)
  apply localCalculation_of_origin
  intro j hj h F p Q hq
  rcases (show j = 1 ∨ j = 2 by omega) with rfl | rfl
  · exact ⟨first_origin_one p hψ hq,
      (twisted_origin_one p hψ hq).trans (infinity_one _ hy hZ).symm⟩
  refine ⟨first_origin_two p hψ hq, ?_⟩
  have e : Nonempty (G ≅ F) := by
    cases q with
    | next q s ho _ =>
      cases p with
      | next p t _ _ => exact step_congr s t ho (first_unique q p).some
  obtain ⟨R, ho, hu, -⟩ := exists_opens p hψ
  obtain ⟨u⟩ := twist_iso (masked_congr hp hu e.some).some ho
  obtain ⟨v⟩ := twist_iso (partner_iso hq hu).some ho
  exact (nonempty_equiv_stalk_of_iso (v ≪≫ u.symm) _).some.toLinearEquiv.finrank_eq.trans he

/-- The cut test characterizes the existence of the length-five chain. -/
theorem nonempty_necklaceKatzChain_five_iff_cut {Z : Fin 5 → Finset K}
    {hZ : ∀ i, (Z i).Nonempty ∧ Z i ⊆ B} (hψ : ψ ≠ 1) (ι : E →+* ℂ) :
    Nonempty (NecklaceKatzChain ψ B (by decide) Z y hy hZ) ↔
      CutTest hψ B (by decide) Z y hy hZ ι := by
  rw [← originCalculation_iff_cut le_rfl ι]
  refine ⟨?_, fun h ↦ nonempty_necklaceKatzChain_of_local (localCalculation_of_origin h)⟩
  intro h j hj h' F p P hp
  rcases (show j = 1 ∨ j = 2 by omega) with rfl | rfl
  · exact ⟨first_origin_one p hψ hp,
      (twisted_origin_one p hψ hp).trans (infinity_one _ hy hZ).symm⟩
  exact ⟨first_origin_two p hψ hp, (nonempty_necklaceKatzChain_five_iff p hψ hp).mp h⟩

end Cut

/-! ## Inserting and removing an unused point -/

section Removal

variable {K : Type u} [Field K] [Fintype K] [DecidableEq K] [Fact (ringChar K ≠ 2)]
  {B T : Finset K} {y a : K} {hy : y ∉ B} {k : ℕ} {hk : 2 ≤ k} {Z : Fin k → Finset K}
  {hZ : ∀ i, (Z i).Nonempty ∧ Z i ⊆ B} {ψ : AddChar K E}
  {F G : WeilSheaf K 2 (puncturedAffineLine K (insert y B))} {hF : F.IsLisse}

local notation "S" => insert y B
local notation "L" n:max => galoisExtension K n

variable {b : K} {j : ℕ} {hj : j + 2 ≤ k} {hy' : y ∉ insert b B}
  {hZ' : ∀ i, (Z i).Nonempty ∧ Z i ⊆ insert b B}

local notation "R" => insert y (insert b B)

omit [Field K] [Fintype K] [DecidableEq K] [Fact (ringChar K ≠ 2)] in
private lemma same_step (I J : LocalInertia K) (e : I = J) (A C : Finset K)
    (ha : MCAdmissible A I) (hc : MCAdmissible C J) (hr : rankFun A I = rankFun C J) :
    mcStep A I ha = mcStep C J hc := by
  subst J
  unfold mcStep
  simp only [hr]

omit [Field K] [Fintype K] [Fact (ringChar K ≠ 2)] in
/-- An additional point outside all masks leaves the entire block data unchanged. -/
theorem inertia_insert (hy : y ∉ B) (hy' : y ∉ insert b B) (hb : b ∉ B)
    (hZ : ∀ i, (Z i).Nonempty ∧ Z i ⊆ B) (hZ' : ∀ i, (Z i).Nonempty ∧ Z i ⊆ insert b B)
    (j : ℕ) (hj : j + 2 ≤ k) :
    necklaceInertia B y hy Z hZ j hj = necklaceInertia (insert b B) y hy' Z hZ' j hj ∧
      (necklaceInertia B y hy Z hZ j hj).distCount (some b) = necklaceRank B y hy Z hZ j hj := by
  have hn : b ≠ y := fun h ↦ hy' (h ▸ Finset.mem_insert_self b B)
  induction j with
  | zero =>
    refine ⟨rfl, ?_⟩
    change (kummerInertia y).distCount (some b) = 1
    simp [kummerInertia, LocalInertia.distCount, hn]
  | succ j ih =>
    obtain ⟨e, f⟩ := ih (by omega)
    let I := maskedInertia B y hy Z hZ j (by omega)
    have hi : I.distCount (some b) = I.rank := by
      have h : b ∉ Z ⟨j + 1, by omega⟩ := fun ha ↦ hb ((hZ _).2 ha)
      unfold I maskedInertia
      rw [twistStep_distCount, ite_eq_right (mt mem_switch.mp h), twistStep_rank]
      exact f
    have hm : I = maskedInertia (insert b B) y hy' Z hZ' j (by omega) := by
      unfold I maskedInertia
      rw [e]
    rw [inertia_succ j hj hy hZ, inertia_succ j hj hy' hZ', necklaceRank_succ hj]
    refine ⟨same_step _ _ hm _ _ _ _ ?_, ?_⟩
    · rw [← hm, Finset.insert_comm y b B]
      unfold rankFun
      rw [Finset.sum_insert (show b ∉ S by simp [hn, hb]), hi, Nat.sub_self, zero_add]
    rw [mcStep_distCount, hi, Nat.add_sub_of_le (admissible j (by omega) hy hZ).2.1]

omit [Fintype K] [DecidableEq K] in
private lemma restrict_normal [Finite K] {A C : Finset K} (h : A ⊆ C)
    (M : WeilSheaf K 2 (puncturedAffineLine K A)) :
    let i := punctureInclusion h
    Nonempty ((upperStar i).obj (M.constantTwist (cyclotomicUnit K 2)) ≅
      ((upperStar i).obj M).constantTwist (cyclotomicUnit K 2)) := by
  intro i
  let c := cyclotomicUnit K 2
  exact ⟨ObjectProperty.isoMk _ ((ProEtaleWeilSheaf.upperStar K 2 i).mapIso
    (constantTwistObjIso M c) ≪≫
    (ProEtaleWeilSheaf.constantTwistCompUpperStarIso K 2 i c).app M.obj ≪≫
    (constantTwistObjIso ((upperStar i).obj M) c).symm)⟩

private lemma pull_mask {k : Type u} [Field k] [Finite k] [Fact (ringChar k ≠ 2)]
    {A C T : Finset k} (h : A ⊆ C) {y : k} (ha : y ∈ A)
    {M : WeilSheaf k 2 (puncturedAffineLine k A)}
    {N : WeilSheaf k 2 (puncturedAffineLine k C)}
    (e : Nonempty ((upperStar (k₀ := k) (l := 2) (punctureInclusion h)).obj M ≅ N))
    (m : T ⊆ A) :
    Nonempty ((upperStar (k₀ := k) (l := 2) (punctureInclusion h)).obj
        (maskTwistOnPunctured A T m M) ≅ maskTwistOnPunctured C T (m.trans h) N) := by
  exact @pull_tensor k _ _ _ (puncturedAffineLine k C) (puncturedAffineLine k A)
    _ _ _ _ (punctureInclusion h) _ (maskKummerOnPunctured k 2 A T m) M
    (maskKummerOnPunctured k 2 C T (m.trans h)) N
    (isLisse_maskKummerOnPunctured k 2 A T m)
    (isLisse_maskKummerOnPunctured k 2 C T (m.trans h))
    (@first_mask k _ _ C A T y _ h m ha) e
    (maskTwistOnPunctured A T m M) (maskTwistOnPunctured C T (m.trans h) N)
    (mask_tensor m M) (mask_tensor (m.trans h) N)

private lemma compare_input {k : Type u} [Field k] [Finite k] [Fact (ringChar k ≠ 2)]
    {D D' P : LisseOnDenseOpen k 2} {ψ : AddChar k E}
    (u : D.directImage ≅ D'.directImage) :
    D.IsFourierPartner ψ P ↔ D'.IsFourierPartner ψ P :=
  ⟨fun hp ↦
    ⟨(AlgebraicGeometry.fourierTransform ψ).mapIso (toShiftedComplex.mapIso u.symm) ≪≫ hp.some⟩,
   fun hp ↦
    ⟨(AlgebraicGeometry.fourierTransform ψ).mapIso (toShiftedComplex.mapIso u) ≪≫ hp.some⟩⟩

private lemma forward_restrict {k : Type u} [Field k] [Fintype k] [Fact (ringChar k ≠ 2)]
    {ψ : AddChar k E} {A C T : Finset k} {y : k} (h : A ⊆ C) (ha : y ∈ A)
    {M : WeilSheaf k 2 (puncturedAffineLine k A)} {hM : M.IsLisse}
    {N : WeilSheaf k 2 (puncturedAffineLine k C)} (hN : N.IsLisse)
    (e : Nonempty ((upperStar (k₀ := k) (l := 2) (punctureInclusion h)).obj M ≅ N))
    {P : LisseOnDenseOpen k 2} {m : T ⊆ A} :
    (maskedDatum A T m M hM).IsFourierPartner ψ P ↔
    (maskedDatum C T (m.trans h) N hN).IsFourierPartner ψ P := by
  have hi := @pull_mask k _ _ _ A C T h y ha M N e m
  refine compare_input (D := maskedDatum A T m M hM)
    (D' := maskedDatum C T (m.trans h) N hN) ?_
  exact (@recover k _ _ 2 _ _ (puncturedAffineLine k C) (puncturedAffineLine k A)
      (affineLine k) _ _ _ (inferInstance) _ _
      (puncturedAffineLineIncl k C) _ _ _ (puncturedAffineLineIncl k A) _ _ _
      (punctureInclusion h) _ _ _ (inclusion_dense h) (punctureInclusion_comp h)
      (maskTwistOnPunctured C T (m.trans h) N) (maskTwistOnPunctured A T m M)
      (isLisse_maskTwistOnPunctured A T m hM) hi.some).some

/-- Restrict each sheaf to the smaller open without changing the dual line. -/
theorem prefix_insert (hψ : ψ ≠ 1) (p : Prefix ψ B hk Z y hy hZ j hj F)
    (hy' : y ∉ insert b B) (hb : b ∉ B) (hZ' : ∀ i, (Z i).Nonempty ∧ Z i ⊆ insert b B) :
    let h : S ⊆ R := Finset.insert_subset_insert _ (Finset.subset_insert _ _)
    ∃ H : WeilSheaf K 2 (puncturedAffineLine K R),
      Prefix ψ (insert b B) hk Z y hy' hZ' j hj H ∧
        Nonempty ((upperStar (k₀ := K) (l := 2) (punctureInclusion h)).obj F ≅ H) := by
  intro h
  have he (n : ℕ) (h : n + 2 ≤ k) :
      necklaceRank B y hy Z hZ n h = necklaceRank (insert b B) y hy' Z hZ' n h :=
    congrArg LocalInertia.rank (inertia_insert hy hy' hb hZ hZ' n h).1
  induction p with
  | start =>
    refine ⟨shiftKummerOnPunctured K 2 R y (Finset.mem_insert_self _ _), .start, ?_⟩
    exact @first_shift K _ _ R S S y _ h (Finset.Subset.refl S) (Finset.mem_insert_self y B)
  | @next j hj F G hF p s ho hr ih =>
    obtain ⟨H, q, e⟩ := ih
    let A := (upperStar (k₀ := K) (l := 2) (punctureInclusion h)).obj s.output
    have ha : A.IsLisse := s.lisse.upperStar (punctureInclusion h)
    have hA : (puncturedDatum R A ha).directImage ≅
        (puncturedDatum S s.output s.lisse).directImage :=
      (@recover K _ _ 2 _ _ (puncturedAffineLine K R) (puncturedAffineLine K S)
        (affineLine K) _ _ _ (inferInstance) _ _
        (puncturedAffineLineIncl K R) _ _ _ (puncturedAffineLineIncl K S) _ _ _
        (punctureInclusion h) _ _ _ (inclusion_dense h) (punctureInclusion_comp h)
        A s.output s.lisse (Iso.refl _)).some.symm
    let D := A.constantTwist (cyclotomicUnit K 2)
    have hD : (upperStar (k₀ := K) (l := 2) (punctureInclusion h)).obj G ≅ D :=
      (upperStar (k₀ := K) (l := 2) (punctureInclusion h)).mapIso s.normalized.some.symm ≪≫
        (restrict_normal h s.output).some
    let t : NecklaceKatzStep ψ R _ (nextMask_subset y hZ' j (by omega)) H D
        (q.geometric hψ).1 (necklaceRank (insert b B) y hy' Z hZ' j (by omega)) :=
      ⟨s.dualLine, A, ha,
        (@forward_restrict K _ _ _ ψ S R _ y h (Finset.mem_insert_self _ _) F hF H
          (q.geometric hψ).1 e s.dualLine (nextMask_subset y hZ j (by omega))).mp s.forward,
        change_partner (Q := puncturedDatum R A ha) s.inverse hA, ⟨Iso.refl _⟩,
        s.correction.trans_eq (congrArg (2 * ·) (he j (by omega)))⟩
    refine ⟨D, q.next (hj := hj) t ho ?_, ⟨hD⟩⟩
    obtain ⟨a, ha⟩ := hr
    obtain ⟨x, hx⟩ := (puncturedAffineLine K R ↘ Spec (.of K)).exists_mem_finitePoints
    let z : (puncturedAffineLine K R).finitePoints := ⟨x, hx⟩
    let W := puncturedDatum S G ((p.next (hj := hj) s ho ⟨a, ha⟩).geometric hψ).1
    have hw := (rank_on_open W (W.j.mapFinitePoints a) ⟨_, rfl⟩
      ((punctureInclusion h).mapFinitePoints z)).symm.trans
      (rank_on_open W _ ⟨_, rfl⟩ a)
    refine ⟨z, (nonempty_equiv_stalk_of_iso hD.symm z).some.toLinearEquiv.finrank_eq.trans ?_⟩
    exact (finrank_stalk_upperStar (punctureInclusion h) G z).trans
      (hw.trans (ha.trans (he _ _)))

private lemma unique_prefix (p : Prefix ψ B hk Z y hy hZ j hj F)
    (q : Prefix ψ B hk Z y hy hZ j hj G) : Nonempty (F ≅ G) := by
  induction p generalizing G with
  | start =>
    cases q
    exact ⟨Iso.refl _⟩
  | next p s ho _ ih =>
    cases q with
    | next q t _ _ => exact step_congr s t ho (ih q).some

omit [Field K] [Fintype K] [Fact (ringChar K ≠ 2)] in
private lemma equalities_insert (hy : y ∉ B) (hy' : y ∉ insert b B) (hb : b ∉ B)
    (hZ : ∀ i, (Z i).Nonempty ∧ Z i ⊆ B) (hZ' : ∀ i, (Z i).Nonempty ∧ Z i ⊆ insert b B)
    (j : ℕ) (h : j + 3 ≤ k) (r t : ℕ) :
    let I := maskedInertia B y hy Z hZ j (Nat.le_of_succ_le h)
    let J := maskedInertia (insert b B) y hy' Z hZ' j (Nat.le_of_succ_le h)
    (I.rank + r = ∑ a ∈ S, (I.rank - I.distCount (some a)) ∧ t = I.distCount none) ↔
      (J.rank + r = ∑ a ∈ R, (J.rank - J.distCount (some a)) ∧ t = J.distCount none) := by
  have hm : maskedInertia B y hy Z hZ j (by omega) =
      maskedInertia (insert b B) y hy' Z hZ' j (by omega) := by
    unfold maskedInertia
    rw [(inertia_insert hy hy' hb hZ hZ' j (by omega)).1]
  have hn : b ∉ S := by simp [hb, show b ≠ y from fun e ↦ hy' (e ▸ Finset.mem_insert_self b B)]
  have hf : (maskedInertia B y hy Z hZ j (by omega)).distCount (some b) =
      (maskedInertia B y hy Z hZ j (by omega)).rank := by
    have h₀ : b ∉ Z ⟨j + 1, by omega⟩ := fun h ↦ hb ((hZ _).2 h)
    rw [maskedInertia, twistStep_distCount, ite_eq_right (mt mem_switch.mp h₀), twistStep_rank]
    exact (inertia_insert hy hy' hb hZ hZ' j (by omega)).2
  dsimp only
  rw [← hm, Finset.insert_comm y b B, Finset.sum_insert hn, hf, Nat.sub_self, zero_add]

/-- Both origin equalities descend to the original punctured line. -/
theorem originCalculation_remove {hψ : ψ ≠ 1} (hb : b ∉ B)
    (H : OriginCalculation hψ (insert b B) hk Z y hy' hZ') :
    OriginCalculation hψ B hk Z y hy hZ := by
  intro j hj h F p P hp
  obtain ⟨G, q, e⟩ := prefix_insert (j := j) (F := F) (b := b) hψ p hy' hb hZ'
  have hp' := (@forward_restrict K _ _ _ ψ S R (Z ⟨j + 1, Nat.le_of_succ_le h⟩) y
    (Finset.insert_subset_insert y (Finset.subset_insert b B))
    (Finset.mem_insert_self y B) F (p.geometric hψ).1 G (q.geometric hψ).1 e P
    (nextMask_subset y hZ j (Nat.le_of_succ_le h))).mp hp
  exact (equalities_insert hy hy' hb hZ hZ' j h _ _).mpr (H j hj h G q P hp')

/-- An unused anchor does not affect the origin calculation. Every prefix
on the smaller open is isomorphic to the restriction of a constructed one. -/
theorem originCalculation_iff_insert {hψ : ψ ≠ 1} (hb : b ∉ B) :
    OriginCalculation hψ B hk Z y hy hZ ↔ OriginCalculation hψ (insert b B) hk Z y hy' hZ' := by
  refine ⟨?_, originCalculation_remove hb⟩
  intro H j hj h G q P hp
  obtain ⟨F, p⟩ := NecklaceSealing.stages (localCalculation_of_origin H) j (Nat.le_of_succ_le h)
  obtain ⟨A, t, e⟩ := prefix_insert (j := j) (F := F) (b := b) hψ p hy' hb hZ'
  have hp' := (@forward_restrict K _ _ _ ψ S R (Z ⟨j + 1, Nat.le_of_succ_le h⟩) y
    (Finset.insert_subset_insert y (Finset.subset_insert b B))
    (Finset.mem_insert_self y B) F (p.geometric hψ).1 G (q.geometric hψ).1
    ⟨e.some ≪≫ (unique_prefix t q).some⟩ P (nextMask_subset y hZ j (Nat.le_of_succ_le h))).mpr hp
  exact (equalities_insert hy hy' hb hZ hZ' j h _ _).mp (H j hj h F p P hp')

/-- The spectral tests on the enlarged set characterize the original switches. -/
theorem laterSwitches_iff_spectral_insert {hψ : ψ ≠ 1} (ι : E →+* ℂ) (hb : b ∉ B) :
    LaterSwitches hψ B hk Z y hy hZ ↔ SpectralTests hψ (insert b B) hk Z y hy' hZ' ι := by
  have hs : Spare (insert b B) Z :=
    fun _ _ _ ↦ ⟨b, Finset.mem_insert_self _ _, fun _ _ h ↦ hb ((hZ _).2 h)⟩
  exact originCalculation_iff_later.symm.trans ((originCalculation_iff_insert hb).trans
    (originCalculation_iff_later.trans (laterSwitches_iff_spectral hs ι)))

omit [DecidableEq K] in
private lemma infinity_restrict {A C : Finset K} (h : A ⊆ C)
    {M : WeilSheaf K 2 (puncturedAffineLine K A)} (hM : M.IsLisse)
    {N : WeilSheaf K 2 (puncturedAffineLine K C)} (hN : N.IsLisse)
    (e : Nonempty ((upperStar (k₀ := K) (l := 2) (punctureInclusion h)).obj M ≅ N)) :
    Module.finrank E (atInfinity (puncturedDatum A M hM)).carrier =
      Module.finrank E (atInfinity (puncturedDatum C N hN)).carrier := by
  have eq : punctureInclusion h ≫ puncturedAffineLineIncl K A ≫ chart K =
      puncturedAffineLineIncl K C ≫ chart K := by
    rw [← Category.assoc, punctureInclusion_comp]
  have u : completion (puncturedDatum A M hM) ≅ completion (puncturedDatum C N hN) :=
    (@recover K _ _ 2 _ _ (puncturedAffineLine K C) (puncturedAffineLine K A)
      (ProjectiveLine (Spec (.of K))) _ _ _ (inferInstance) _ _
      (puncturedAffineLineIncl K C ≫ chart K) _ _ _ (puncturedAffineLineIncl K A ≫ chart K) _ _ _
      (punctureInclusion h) _ _ _ (inclusion_dense h) eq N M hM e.some).some
  exact (nonempty_equiv_stalk_of_iso u (infinity K)).some.toLinearEquiv.finrank_eq

omit [Field K] [Fact (ringChar K ≠ 2)] in
private lemma extra (hy : y ∉ B) (hc : B.card + 2 ≤ Fintype.card K) :
    ∃ b : K, b ∉ B ∧ y ∉ insert b B := by
  have hlt : (insert y B).card < Fintype.card K := by
    rw [Finset.card_insert_of_notMem hy]
    exact hc
  rw [← Finset.card_univ] at hlt
  obtain ⟨b, -, hb⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  refine ⟨b, fun h ↦ hb (Finset.mem_insert_of_mem h), ?_⟩
  simp [hy, show y ≠ b from fun e ↦ hb (Finset.mem_insert.mpr (.inl e.symm))]

/-- At an odd next mask the small spectrum formula holds on the original open
whenever there is one more field element, even if every anchor has been used. -/
theorem odd_switch_spectrum_of_card {h : j + 3 ≤ k}
    (p : Prefix ψ B hk Z y hy hZ j (by omega) F) (hψ : ψ ≠ 1)
    (s : NecklaceKatzStep ψ S _ (nextMask_subset y hZ j (by omega))
      F G hF (necklaceRank B y hy Z hZ j (by omega)))
    (ho : (gmOpen K : Set _) ⊆ Set.range s.dualLine.j.base)
    (hr : ∃ z, Module.finrank E (G.stalk z).carrier = necklaceRank B y hy Z hZ (j + 1) h)
    (hc : B.card + 2 ≤ Fintype.card K) (hod : Odd (Z ⟨j + 2, h⟩).card)
    {P : LisseOnDenseOpen K 2}
    (hp : (maskedDatum S _ (nextMask_subset y hZ (j + 1) h) G
      ((p.next s ho hr).geometric hψ).1).IsFourierPartner ψ P) (ι : E →+* ℂ) :
    Module.finrank E (origin P.kummerTwist).carrier =
      (small ι (origin s.dualLine.kummerTwist)).card := by
  obtain ⟨b, hb, hy'⟩ := extra hy hc
  have hZ' (i) : (Z i).Nonempty ∧ Z i ⊆ insert b B :=
    ⟨(hZ i).1, (hZ i).2.trans (Finset.subset_insert _ _)⟩
  let q := p.next (hj := h) s ho hr
  obtain ⟨A, t, e⟩ := prefix_insert (j := j + 1) (F := G) (b := b) hψ q hy' hb hZ'
  have hp' := (@forward_restrict K _ _ _ ψ S (insert y (insert b B)) (Z ⟨j + 2, h⟩) y
    (Finset.insert_subset_insert y (Finset.subset_insert b B))
    (Finset.mem_insert_self y B) G (q.geometric hψ).1 A (t.geometric hψ).1 e P
    (nextMask_subset y hZ (j + 1) h)).mp hp
  have ht := origin_of_spare t hψ (by omega) (Finset.mem_insert_self b B)
    (fun _ _ m ↦ hb ((hZ _).2 m)) hp' (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _))
  rw [ite_eq_left hod] at ht
  have he := @infinity_restrict K _ _ _ S (insert y (insert b B))
    (Finset.insert_subset_insert y (Finset.subset_insert b B))
    G (q.geometric hψ).1 A (t.geometric hψ).1 e
  rw [ht, ← he, ← roots_card, infinity_after (h := h) p hψ s ho hr ι]

/-- For odd, even, odd masks, test a single second transform on the original
open. A chain exists exactly when its twisted origin has one small eigenvalue. -/
theorem nonempty_necklaceKatzChain_five_iff_small {Z : Fin 5 → Finset K}
    {hZ : ∀ i, (Z i).Nonempty ∧ Z i ⊆ B}
    (p : Prefix ψ B (by decide) Z y hy hZ 1 (by decide) F) (hψ : ψ ≠ 1)
    (s : NecklaceKatzStep ψ S _ (nextMask_subset y hZ 1 (by decide))
      F G hF (necklaceRank B y hy Z hZ 1 (by decide)))
    (ho : (gmOpen K : Set _) ⊆ Set.range s.dualLine.j.base)
    (hr : ∃ z, Module.finrank E (G.stalk z).carrier = necklaceRank B y hy Z hZ 2 (by decide))
    (hc : B.card + 2 ≤ Fintype.card K) (h₁ : Odd (Z 1).card) (h₂ : Even (Z 2).card)
    (h₃ : Odd (Z 3).card) (ι : E →+* ℂ) :
    Nonempty (NecklaceKatzChain ψ B (by decide) Z y hy hZ) ↔
      (small ι (origin s.dualLine.kummerTwist)).card = 1 := by
  let q := p.next (hj := by decide) s ho hr
  obtain ⟨P, _, hp, -⟩ := exists_opens q hψ
  have hf : Fits p hψ := Finset.sum_congr rfl fun a _ ↦ masked_one p hψ a
  change Odd (Z ⟨1 + 2, by decide⟩).card at h₃
  change Even (Z ⟨2, by decide⟩).card at h₂
  change Odd (Z ⟨1, by decide⟩).card at h₁
  rw [nonempty_necklaceKatzChain_five_iff q hψ hp,
    odd_switch_spectrum_of_card (h := by decide) p hψ s ho hr hc h₃ hp ι,
    infinity_update p hψ (by decide) hf s.forward, ite_eq_left h₃,
    large_infty (by decide) hy hZ, ite_eq_right (Nat.not_odd_iff_even.mpr h₂), ite_eq_left h₁]

/-- Any spare field element suffices. It need not belong to the given anchor set. -/
theorem nonempty_necklaceKatzChain_five_of_card (hψ : ψ ≠ 1)
    (B : Finset K) (Z : Fin 5 → Finset K) (y : K) (hy : y ∉ B)
    (hZ : ∀ i, (Z i).Nonempty ∧ Z i ⊆ B) (hc : B.card + 2 ≤ Fintype.card K)
    (he : Odd (Z 3).card → Odd (Z 2).card ∨ Even (Z 1).card) :
    Nonempty (NecklaceKatzChain ψ B (by decide) Z y hy hZ) := by
  obtain ⟨b, hb', hy'⟩ := extra hy hc
  have hZ' (i) : (Z i).Nonempty ∧ Z i ⊆ insert b B :=
    ⟨(hZ i).1, (hZ i).2.trans (Finset.subset_insert _ _)⟩
  apply nonempty_necklaceKatzChain_of_local (hψ := hψ)
  apply localCalculation_of_origin
  apply originCalculation_remove (hy' := hy') (hZ' := hZ') hb'
  apply originCalculation_of_le_five_of_spare le_rfl _ (fun _ ↦ he)
  exact fun _ _ _ ↦ ⟨b, Finset.mem_insert_self _ _, fun _ _ h ↦ hb' ((hZ _).2 h)⟩

end Removal

/-! ## Consequences of the necklace estimate -/

/-- Theorem 1.2 follows from the full necklace estimate. -/
theorem weak_spectral_pseudorandomness_unconditional :
    ∀ (a : ℕ) (ha : 1 ≤ a),
    ∀ (f : BoundedContinuousFunction ℝ ℝ) (ε : ℝ), 0 < ε →
    ∃ P₀ : ℕ, ∀ (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 1), P₀ ≤ p →
      let G := paleyGraph (ZMod p) (by simpa [ZMod.card] using hp4)
      ∀ (I : Finset (ZMod p)), G.IsNIndepSet a I →
        let V := {v : ZMod p // v ∉ I ∧ ∀ u ∈ I, ¬ G.Adj v u}
        letI : DecidablePred (fun v : ZMod p => v ∉ I ∧ ∀ u ∈ I, ¬ G.Adj v u) :=
          Classical.decPred _
        letI : DecidableRel (indepLocalization G I).Adj := Classical.decRel _
        let M : Matrix V V ℝ :=
          ((2 : ℝ) ^ (a + 1) / Real.sqrt (p : ℝ)) • (indepLocalization G I).adjMatrix ℝ
        have hM : M.IsHermitian := by
          simp [M, Matrix.IsHermitian]
        have hd : (2 : ℝ) ≤ (2 : ℝ) ^ a :=
          le_self_pow₀ (by norm_num) (Nat.one_le_iff_ne_zero.mp ha)
        Nonempty V ∧
          |(Fintype.card V : ℝ)⁻¹ * ∑ i : Fin (Fintype.card V), f (hM.eigenvalues₀ i) -
            ∫ x in (-2 * Real.sqrt ((2 : ℝ) ^ a - 1))..(2 * Real.sqrt ((2 : ℝ) ^ a - 1)),
              f x * kestenMcKayDensity ((2 : ℝ) ^ a) hd x| < ε :=
  Spectral.weak_spectral_pseudorandomness_of_necklace necklace_estimate_unconditional

private lemma at_two : Spectral.NecklaceAtTwo := by
  obtain ⟨C, hC, hbound⟩ := necklace_estimate_unconditional 2
  refine ⟨C, hC, fun K _ _ _ hq B hB k hk Z hZ ↦ ?_⟩
  simpa using hbound K hq B hB k hk Z hZ

/-- The first moment bound of Theorem 4.2. -/
theorem cliqueBound_c86603_firstMoment_unconditional :
    paleyCliqueConst ≤ ((Real.sqrt 3 / 2 : ℝ) : EReal) :=
  Spectral.paleyCliqueConst_le_sqrt3_div_2_of_neck at_two

/-- The second moment bound of Theorem 5.2. -/
theorem cliqueBound_c81650_secondMoment_unconditional :
    paleyCliqueConst ≤ ((Real.sqrt (2 / 3) : ℝ) : EReal) :=
  Spectral.paleyCliqueConst_le_sqrt_2_div_3_of_neck at_two

end Paley.Arithmetic.NecklaceSealingComplete
