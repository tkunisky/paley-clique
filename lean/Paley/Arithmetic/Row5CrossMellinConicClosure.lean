/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.Row5TwistedConicTripleClosure
import all Paley.Arithmetic.Row5TwistedConicTripleClosure
import all Paley.Arithmetic.MellinDegreeFourAndOpen
import all Paley.Arithmetic.MellinEvenAxisAndCrossSign
import all Paley.Arithmetic.MellinHigherDegree
import all Paley.Arithmetic.MellinSealing
import all Paley.Arithmetic.NecklaceKatzInertia
import all Paley.Arithmetic.NecklaceTwistedOrigin
import all Paley.Arithmetic.LegendreIrreducibility
import all Paley.Arithmetic.Toolkit.DilatedLegendreChains
import all Paley.Arithmetic.Row5ConicPullbackIrreducibility
import all Paley.Arithmetic.MellinExceptionalProjector
import all Paley.Arithmetic.MellinMixedMiddle
import all Paley.Arithmetic.LegendreSymPowerEuler
import all Paley.Arithmetic.FourierGeometricIrred
import all Paley.Arithmetic.Row5SalieMaskedHyperbolaClosure
import all Paley.Arithmetic.Row5KloostermanHyperbolaClosure
import all Paley.Arithmetic.Row5ArbitraryDegreeMobiusClosure
import all Paley.Arithmetic.Row5TwoPermMellinClosure
import all Paley.Arithmetic.Row5MellinCommutationCollapse
import all Paley.Arithmetic.Row5UnifiedClosureAndResidual
import all Paley.Arithmetic.Row5EvenInversionAndPureCovariantClosure
import all Paley.Arithmetic.Row5TwoUShiftedLegendre
import all Paley.Arithmetic.Row5PureCovariantMarginalClosure
import all Paley.Arithmetic.Toolkit.AdmissiblePaths
import all Paley.Arithmetic.Row5MaskedInverseArbitraryClosure
import all Paley.Arithmetic.Row5WitnessConicClosure
import all Paley.Arithmetic.Row5ThreeMellinClosure
import all Paley.Arithmetic.MellinConvSquareWeightDropSeal
import all Paley.Arithmetic.MellinConvSquareLocalMonodromySeal
import all Paley.Arithmetic.MellinRawCurvePerversity
import all Paley.Arithmetic.MellinUniformRankBounds
import all Paley.Arithmetic.MellinParityAndKatzMonodromy
import all Paley.Arithmetic.MellinMultConv
import all Paley.Arithmetic.MellinModTwoEuler
import all Paley.Arithmetic.NecklaceKatzSealing
import all Paley.Arithmetic.NecklaceLocalFourier
import all Paley.Arithmetic.TameEulerChar
import WeilConjectures.WeilSheaf.IhomLisse.SwapWeil
import WeilConjectures.WeilSheaf.StalkUpperStarCharpoly
import WeilConjectures.EtaleCohomology.Purity.RealSheaves.SheafCoinvariants
import Mathlib.Tactic

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

/-!
# The mixed quadratic pair on the conic

The cross convolution has rank eight away from one. Its two factors have
different inertia at both ends of the torus. This makes all eight roots pure.
The mixed fourth moment gives unit energy. The quadratic pullback has mean
energy at most one since its finite branch value is regular.
Thus every nonzero map to a lisse target is injective, and a single low
weight root at one suffices to exclude a pairing.
-/

noncomputable section

namespace Paley.Arithmetic.Row5CrossMellinConicClosurePush

open Row5TwistedConicTripleClosurePush
open Row5ConicPullbackIrreducibilityPush
open Row5WitnessConicClosurePush Row5ThreeMellinClosurePush Row5MaskedInverseArbitraryClosurePush
open Finset Row5SalieMaskedHyperbolaClosurePush
open Paley.FreeProb Row5ExactFrozen Row5ResidualSingleMellin Row5AllSingleUClosed
open Row5TwoUCollapse AppendixAAdmissible AppendixAMellinStep AppendixAMellinMulti
open Paley.FreeProb.Row5PunctureAndRuleCombinatorics AppendixAColumnL2 AppendixAL2
open MellinOnlyPathClassification Paley.FreeProb.Row5FromMellinOnlyOpenWord
open Row5PureCovariantMarginalClosure Row5UnifiedClosureAndResidualPush
open Row5MellinCommutationCollapsePush Row5TwoUShiftedLegendre
open Row5OddInversionCovarianceClosure MellinOpenWord
open Row5CycleWitnessAndBalancedCovClosure Row5TwoPermMellinClosurePush
open Row5ArbitraryDegreeMobiusClosurePush

variable {K : Type} [Field K] [Fintype K]

section Local

open AlgebraicGeometry CategoryTheory PreGaloisCategory Scheme Scheme.FiniteEtale
open WeilGroup WeilSheaf MellinMultConv Module NecklaceKatzInertia
local notation "E" => PadicAlgCl 2
local notation "pt" k:max => Spec (CommRingCat.of k)

section Tensor

variable {G V W : Type} [Group G] [AddCommGroup V] [Module E V]
  [AddCommGroup W] [Module E W] {I H : Subgroup G} {F t : G}
  {ρ : Representation E G V} {σ : Representation E G W}
  {M : FrobeniusModule.{1} E} {Q : ℕ} {a : E}

-- A map from the dual Jordan block to a representation without fixed vectors
-- kills first the annihilator of v, then the whole space.
private lemma tensor_disjoint [FiniteDimensional E V] [FiniteDimensional E W]
    {B : FrobeniusModule.{1} E} (hb : Realizes σ I F B)
    (h : Realizes (ρ.tprod σ) I F M) (hr : finrank E V = 2)
    (hz : finrank E B.carrier = 0) (gen : Generates I H t ρ.dual)
    (hti : t ∈ I) (sub : H ≤ I) {v w : V}
    (hv : ∀ g ∈ I, ρ g v = v) (hn : v ≠ 0)
    (hw : ∀ g ∈ H, ρ g w = w) (he : (ρ t - 1) w = v) :
    finrank E M.carrier = 0 := by
  rw [LinearMap.sub_apply, one_apply_eq_self, sub_eq_iff_eq_add] at he
  have hi : LinearIndependent E ![w, v] := by
    refine linearIndependent_fin2.mpr ⟨hn, fun a ha => ?_⟩
    change a • v = w at ha
    rw [← ha, map_smul, hv _ hti] at he
    exact hn (by linear_combination (norm := module) -he)
  let b := basisOfLinearIndependentOfCardEqFinrank hi (by rw [Fintype.card_fin, hr])
  have hfix (u : Module.Dual E V) (hu : u v = 0) (g : G) (hg : g ∈ I) :
      ρ.dual g u = u := by
    have aux (d : G) (hd : d ∈ I) (hd' : u (ρ d w) = u w) : ρ.dual d u = u := by
      have h' : u.comp (ρ d) = u := by
        apply b.ext
        intro i
        simp only [b, coe_basisOfLinearIndependentOfCardEqFinrank]
        fin_cases i
        · exact hd'
        exact congrArg u (hv d hd)
      ext x
      change u (ρ d⁻¹ x) = u x
      have ht := LinearMap.congr_fun h' (ρ d⁻¹ x)
      rwa [LinearMap.comp_apply, ← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one,
        one_apply_eq_self, eq_comm] at ht
    exact gen u (aux t hti (by rw [he, map_add, hu, zero_add]))
      (fun d hd => aux d (sub hd) (by rw [hw d hd])) g hg
  have h0 := finrank_zero_iff.mp (hb.choose.finrank_eq.symm.trans hz)
  have hm := h.transport (Representation.Equiv.tprodEquivLinHomOfDual
    (Representation.Equiv.refl ρ.dual))
  rw [hm.choose.finrank_eq, finrank_zero_iff]
  refine subsingleton_of_forall_eq 0 fun f => Subtype.ext (LinearMap.ext fun u => ?_)
  have kill (p : Module.Dual E V) (hp : p v = 0) : f.val p = 0 := by
    have hf : f.val p ∈ fixed σ I := fun g =>
      (NecklaceKatzInertia.fixed_hom σ ρ.dual I f g p).trans
        (congrArg f.val (hfix p hp _ g.property))
    exact congrArg Subtype.val (h0.elim ⟨_, hf⟩ 0)
  have hf : f.val u ∈ fixed σ I := by
    intro g
    refine (NecklaceKatzInertia.fixed_hom σ ρ.dual I f g u).trans ?_
    rw [← sub_eq_zero, ← map_sub]
    apply kill
    exact sub_eq_zero.mpr (congrArg u (hv _ (I.inv_mem g.property)))
  exact congrArg Subtype.val (h0.elim ⟨_, hf⟩ 0)

end Tensor

section LocalBounds

variable {K : Type} [Field K] [Finite K] [Fact (ringChar K ≠ 2)]
  {U C : Scheme.{0}} [U.Over (pt K)] [C.Over (pt K)]
  [SmoothOfRelativeDimension 1 (C ↘ pt K)] [GeometricallyConnected (C ↘ pt K)]
  [LocallyOfFiniteType (C ↘ pt K)] [IsSeparated (C ↘ pt K)] [QuasiCompact (C ↘ pt K)]
  (j : U ⟶ C) [IsOpenImmersion j] [QuasiCompact j] [j.IsOver (pt K)] [IsDominant j]
  (x : C.finitePoints) (hx : x.val ∉ Set.range j.base) (u : U.finitePoints)
  {A B : WeilSheaf K 2 U} {ι : E →+* ℂ}

local notation "bdy" T:max => WeilSheaf.stalk (Functor.obj (directImage j) T) x
local notation "Q" => Scheme.Hom.residueCard (C ↘ pt K) (Subtype.val x)

set_option Elab.async false in
set_option maxHeartbeats 600000 in
-- Keep the tensor and the two duals in one representation equivalence.
include hx u in
private lemma disjoint_end [QuasiCompact (U ↘ pt K)] [LocallyOfFiniteType (U ↘ pt K)]
    (hl : A.IsLisse) (hl' : B.IsLisse) (hp : A.IsPunctuallyPureOfWeight ι 0)
    {a : E} (hq : 1 < Q) (ha : ‖ι a‖ < 1)
    (hr : finrank E (bdy A).carrier = 1) (hv : (bdy A).frobeniusEnd.HasEigenvalue a)
    (hd : finrank E (A.stalk u).carrier = 2) (hz : finrank E (bdy B).carrier = 0) :
    finrank E (bdy (A.tensorObj B hl)).carrier = 0 := by
  have : Smooth (C ↘ pt K) := SmoothOfRelativeDimension.smooth 1 _
  have : ConnectedSpace C := GeometricallyConnected.connectedSpace_of_subsingleton (C ↘ pt K)
  have : Nonempty U := j.denseRange.nonempty_iff.2 inferInstance
  have := LocallyOfFiniteType.isLocallyNoetherian (C ↘ pt K)
  have := IsRegular.of_smooth (C ↘ pt K)
  have : AlgebraicGeometry.IsIntegral C := IsRegular.isIntegral C
  have : IsCurve (C ↘ pt K) :=
    { krullDim_le_one := by
        exact_mod_cast topologicalKrullDim_le_of_smoothOfRelativeDimension (C ↘ pt K) 1 }
  have hjp : j ≫ (C ↘ pt K) = U ↘ pt K := comp_over j _
  have : GeometricallyConnected (U ↘ pt K) := by
    rw [← hjp]
    have : GeometricallyIrreducible (C ↘ pt K) := .of_smooth_of_geometricallyConnected _
    have : Surjective (j ≫ (C ↘ pt K)) :=
      ⟨fun _ ↦ ⟨Nonempty.some inferInstance, Subsingleton.elim _ _⟩⟩
    infer_instance
  have : ConnectedSpace U := GeometricallyConnected.connectedSpace_of_subsingleton (U ↘ pt K)
  have : IsCurve (U ↘ pt K) := by
    rw [← hjp]
    have : SmoothOfRelativeDimension 1 (j ≫ (C ↘ pt K)) :=
      inferInstanceAs (SmoothOfRelativeDimension (0 + 1) _)
    exact { krullDim_le_one := by
              exact_mod_cast topologicalKrullDim_le_of_smoothOfRelativeDimension
                (j ≫ (C ↘ pt K)) 1 }
  obtain ⟨sU⟩ := (U ↘ pt K).nonempty_algebraicClosure_point
  obtain ⟨GU, _, _⟩ := exists_isFundamentalGroup sU
  obtain ⟨GC, _, _⟩ := exists_isFundamentalGroup (sU ≫ j)
  let τ := Iso.refl (fiber (sU ≫ j))
  have : SmoothOfRelativeDimension 1 (U ↘ Spec (.of K)) :=
    hjp ▸ (zero_add 1) ▸ (inferInstance : SmoothOfRelativeDimension (0 + 1) (j ≫ C ↘ Spec (.of K)))
  have : Smooth (U ↘ Spec (.of K)) := SmoothOfRelativeDimension.smooth 1 _
  have : Smooth (U ↘ Spec (.of K)).geometricFiberToAlgebraicClosure :=
    MorphismProperty.of_isPullback (P := @Smooth) (IsPullback.of_hasPullback _ _)
      (SmoothOfRelativeDimension.smooth 1 (U ↘ Spec (.of K)))
  have := IsRegular.of_smooth (U ↘ Spec (.of K)).geometricFiberToAlgebraicClosure
  have : ConnectedSpace (U ↘ Spec (.of K)).geometricFiber :=
    GeometricallyConnected.geometrically_connectedSpace (f := U ↘ Spec (.of K))
      (Scheme.specAlgebraicClosure K).hom (U ↘ Spec (.of K)).geometricFiberProj
      (U ↘ Spec (.of K)).geometricFiberToAlgebraicClosure (IsPullback.of_hasPullback _ _)
  obtain ⟨e, dim, dual, tensor, sec, real⟩ := realize_at j sU GU τ GC x hx u
  let Sh := ObjectProperty.FullSubcategory (fun T : WeilSheaf K 2 U ↦ T.IsLisse)
  let L : Sh := ⟨A, hl⟩
  let R : Sh := ⟨B, hl'⟩
  let P : Sh := ⟨A.tensorObj B hl, hl.tensorObj hl'⟩
  let ρ := (e.functor.obj L).obj.ρ
  let σ := (e.functor.obj R).obj.ρ
  have := (e.functor.obj L).property.1
  have := (e.functor.obj R).property.1
  have hm := (real P).transport (tensor L R).some
  obtain ⟨H, t, sub, hti, ht, hF, hQ, gen⟩ := local_tame_pair j sU GU τ GC ⟨x.val, hx⟩
  have hρ := (e.functor.obj L).property.2
  have bd {T : WeilSheaf K 2 U} (hl : T.IsLisse) (hp : T.IsPunctuallyPureOfWeight ι 0) :=
    IsLisse.hasWeightsAtMost_directImage j j.denseRange hl hp.hasWeightsAtMost x
  have db {T : WeilSheaf K 2 U} (hl : T.IsLisse) (hp : T.IsPunctuallyPureOfWeight ι 0) :=
    bd hl.dual (by simpa only [neg_zero] using hp.dual hl)
  obtain ⟨v, w, h₁, h₂, h₃, h₄, h₅, h₆⟩ := jordan_lift hq sub hti ht hF hQ
    (gen ρ hρ).1 (gen ρ hρ).2 (gen ρ.dual hρ.dual).2 (real L)
    ((real _).transport (dual L).some) (bd hl hp) (db hl hp) hv ha hr
  exact tensor_disjoint (real R) hm ((dim L).trans hd) hz (gen ρ.dual hρ.dual).2
    hti sub h₁ h₂ h₄ h₅

end LocalBounds
end Local

/-! ## Interpolation with signs on both factors

The extra signs do not change the support of the polynomial.
Its second character power therefore gives the same virtual rank as before.
-/

section Interpolation

open NecklaceSealing MellinModTwoEuler FiniteField MvPolynomial
attribute [local instance] extensionFintype extensionDecidableEq

local notation "E" => PadicAlgCl 2
local notation "L" n:max => galoisExtension K n

variable (d : ℕ) [DecidableEq K]

private def bothSum (e : ℕ) (w : K) :=
  ∑ t ∈ interior w, signedBlockSum d e (w * t ^ 2) (conicV w t) * signedBlockSum 1 e (conicV w t) 1

private lemma both_support {w : K} (hw : w ≠ 0) : bothSum d 2 w = rawSum 2 w := by
  refine sum_congr rfl fun t ht => ?_
  obtain ⟨ht, hv⟩ := (mem_filter.mp (mem_filter.mp ht).1).2
  rw [signed_square d _ _ (mul_ne_zero hw (pow_ne_zero 2 ht)) hv,
    signed_square 1 _ _ hv one_ne_zero]

private def bothPoly {T : Type} [CommRing T] (w : T) (a : Fin 7 → T) :=
  margin w (a 0) ^ 2 *
    (signedBlockPoly d (w * a 0 ^ 2) (conicV w (a 0)) (a 1) (a 2) (a 3) *
      signedBlockPoly 1 (conicV w (a 0)) 1 (a 4) (a 5) (a 6))

private theorem sum_bothPoly (w : K) (e : ℕ) (he : e ≠ 0) :
    (∑ a : Fin 7 → K, quadraticChar K (bothPoly d w a) ^ e) = bothSum d e w := by
  rw [Row5WitnessConicClosurePush.sum_cons, bothSum]
  have H : interior w = univ.filter fun t => t ∈ interior w := by simp
  conv_rhs => rw [H, sum_filter]
  refine sum_congr rfl fun t _ => ?_
  simp only [Row5WitnessConicClosurePush.mem_interior]
  split
  · rename_i ht
    simp only [Row5WitnessConicClosurePush.sum_cons, Fintype.sum_unique,
      signedBlockSum, sum_mul]
    simp only [mul_sum]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => sum_congr rfl fun z _ =>
      sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun c _ => ?_
    change quadraticChar K (margin w t ^ 2 * (signedBlockPoly d (w * t ^ 2) (conicV w t) x y z *
      signedBlockPoly 1 (conicV w t) 1 a b c)) ^ e = _
    rw [map_mul, quadraticChar_sq_one' ht, one_mul, map_mul, mul_pow]
  rename_i ht
  have hz := not_not.mp ht
  apply sum_eq_zero
  intro a _
  simp [bothPoly, hz, he]

private theorem both_interp {K : Type} [Field K] [Finite K]
    (w : K) (hw : w ≠ 0) [Fact (ringChar K ≠ 2)] :
    Vanishes (fun n => (bothSum d 1 (algebraMap K (galoisExtension K n) w) : E) -
      (rawSum 2 (algebraMap K (galoisExtension K n) w) : E)) := by
  let P : MvPolynomial (Fin 7) K := bothPoly d (C w) X
  refine (affine_sign P).congr ?_
  intro n _
  have h (a : Fin 7 → galoisExtension K n) : aeval a P =
      bothPoly d (algebraMap K (galoisExtension K n) w) a := by
    simp only [P, bothPoly, signedBlockPoly, margin,
      conicV, blockPoly, legPoly, map_mul, map_add, map_sub,
      map_pow, map_one, map_ofNat, aeval_X, aeval_C]
    unfold tag
    split_ifs <;> simp only [map_one, map_mul, aeval_X, aeval_C, map_pow, map_sub,
      map_add, map_ofNat]
  rw [← both_support d ((map_ne_zero (algebraMap K (galoisExtension K n))).mpr hw),
    ← sum_bothPoly d _ 1 one_ne_zero, ← sum_bothPoly d _ 2 (by decide)]
  simp only [h, pow_one, Int.cast_sum, Int.cast_pow, sum_sub_distrib]

private theorem both_one (hk : ringChar K ≠ 2) (w : K) :
    bothSum d 1 (algebraMap K (L 1) w) = bothSum d 1 w := by
  let φ := algebraMap K (L 1)
  have hb : Function.Bijective φ := Algebra.finrank_eq_one_iff_bijective_algebraMap.mp
    (finrank_galoisExtension K 1 one_ne_zero)
  rw [← sum_bothPoly d _ 1 one_ne_zero,
    ← sum_bothPoly d _ 1 one_ne_zero]
  symm
  refine Fintype.sum_equiv (Equiv.arrowCongr (Equiv.refl (Fin 7)) (Equiv.ofBijective φ hb))
    _ _ fun a => ?_
  have e : bothPoly d (φ w) (fun i => φ (a i)) = φ (bothPoly d w a) := by
    simp only [bothPoly, signedBlockPoly, margin,
      blockPoly, legPoly, conicV, map_one, map_mul,
      map_ofNat, map_sub, map_add, map_pow]
    unfold tag
    split_ifs <;> simp only [map_one, map_mul, map_pow, map_sub, map_add, map_ofNat]
  change _ = quadraticChar (L 1) (bothPoly d (φ w) (fun i => φ (a i))) ^ 1
  rw [e, FourierGeom.quadratic_scalar hk, finrank_galoisExtension _ _ one_ne_zero, pow_one, pow_one]

private lemma both_series {K : Type} [Field K] [Finite K]
    (hk : ringChar K ≠ 2) {w : K} (hw : w ≠ 0)
    (h₁ : w ≠ 1) (he : 4 * w ≠ 1) :
    ∃ f : ℕ → E, Series ⊤ f ∧ f 0 = -256 ∧
      ∀ n, n ≠ 0 → f n = (bothSum d 1 (algebraMap K (galoisExtension K n) w) : E) := by
  classical
  let := Fintype.ofFinite K
  have : Fact (ringChar K ≠ 2) := ⟨hk⟩
  obtain ⟨g, hg, hg₀, -, hg'⟩ := interpolation_data hk hw h₁ he
  obtain ⟨f, hf, hf₀, hf'⟩ := (both_interp d w hw).sub (interpolation w)
  refine ⟨_, hf.add hg, by rw [hf₀, hg₀, zero_add], fun n hn => ?_⟩
  rw [hf' n hn, hg' n hn]
  ring

end Interpolation

section Geometry

open AlgebraicGeometry CategoryTheory Limits WeilSheaf MellinMultConv Module
open NecklaceKatzInertia
local notation "E" => PadicAlgCl 2
local notation "pt" k:max => Spec (CommRingCat.of k)
open WeilQuadraticPolyBound
open QuadraticKummer LegendreSymPower MellinSheaf LegendreSheaf TameCurveBound
open FiniteField QuadraticGauss NecklaceMC FourierGeom MellinModTwoEuler
open NecklaceSealing NecklaceTwistedOrigin AppendixAColumnL2

attribute [local instance] extensionFintype extensionDecidableEq

variable [Fact (ringChar K ≠ 2)] (ι : E →+* ℂ)
attribute [local instance] chart_dom gm_dense torus_smooth
local notation "q" => Fintype.card K
local notation "L" n:max => galoisExtension K n
local notation "c₀" => (halfTwist K 2 ι : E)
local notation "G" => gmScheme K
local notation "Xc" =>
  Functor.obj (WeilComplex.homologySheaf 1) (rawProduct K ι 1 1 0)
local notation "one₀" => finitePointOfFieldPoint (gmBasePoint K 1)

theorem cross_rank (hq : q % 4 = 1) (x : (G).finitePoints) (hx : x ≠ one₀) :
    (Xc).finrankStalk x = 8 := quad_rank ι hq rfl x hx

section Fibre
local notation "π₀" => (affineLine K ↘ pt K)
local notation "π₁" => (ProjectiveLine (pt K) ↘ pt K)
local notation "J" S:max => puncturedAffineLineIncl K S
local notation "U" S:max => puncturedAffineLine K S
local notation "ext" S:max F:max => Functor.obj (WeilSheaf.directImage (J S)) F
local notation "at₀" S:max F:max => WeilSheaf.stalk (ext S F) (linePoint 0)
local notation "at∞" S:max F:max =>
  WeilSheaf.stalk (Functor.obj (WeilSheaf.directImage (J S ≫ chart K)) F) (infinity K)
local notation "rs" T:max =>
  Polynomial.roots (LinearMap.charpoly (FrobeniusModule.frobeniusEnd T))

local notation "P" => ({0, 1, -1} : Finset K)
local notation "χ" x:max => (quadraticChar _ x : E)

private def TwistedTrace {S : Finset K} (F : WeilSheaf K 2 (U S)) : Prop :=
  ∀ n : ℕ, n ≠ 0 → ∀ x : (L n)ˣ,
    (ext S F).affineLineTraceFunction n x.val = c₀ ^ n * (χ x.val * signed x.val)

set_option maxHeartbeats 600000 in
-- Compare both boundary spectra with the rescaled elliptic curve.
private lemma twisted_ends {S : Finset K} (hq : q % 4 = 1)
    {F : WeilSheaf K 2 (U S)} (hg : F.IsGeometricallyIrreducible)
    (hp : F.IsPunctuallyPureOfWeight ι 0) (hr : ∀ u, finrank E (F.stalk u).carrier = 2)
    (ht : TwistedTrace ι F) :
    finrank E (at₀ S F).carrier = 0 ∧ finrank E (at∞ S F).carrier = 0 := by
  let D := puncturedDatum S F hg.1
  have : IrreducibleSpace (U S ↘ pt K).geometricFiber := D.irreducibleSpace_geometricFiber
  obtain ⟨u, hu⟩ := (U S ↘ pt K).exists_mem_finitePoints
  let a : (U S).finitePoints := ⟨u, hu⟩
  obtain ⟨H, _, he⟩ := complete_sum (D := D) hg hp
    (subsingleton_geometricCoinvariants_of_geometricallyIrreducible_of_two_le_finrank hg (hr a).ge)
  have hz := D.hasWeightsAtMost_directImage hp.hasWeightsAtMost (linePoint 0)
  rw [zero_card] at hz
  have hi := weight_infinity (D := D) hp
  rw [Nat.card_eq_fintype_card] at hi
  let c := (halfTwist K 2 ι)⁻¹
  have kill (A B : FrobeniusModule.{1} E) (hw : A.HasWeightsAtMost ι q 0)
      (he : ∀ n, n ≠ 0 → tr A n + tr B n + tr H n =
        c₀ ^ n * tr (fibre K) (2 * n)) : finrank E A.carrier = 0 := by
    have hb : (A.rescale c).HasWeightsAtMost ι q 1 := by
      intro b h
      obtain ⟨d, rfl⟩ := (Equiv.mulLeft₀ _ c.ne_zero).surjective b
      have hd := (FrobeniusModule.hasEigenvalue_frobeniusEnd_rescale_iff c.ne_zero d).mp h
      change ‖ι ((c : E) * d)‖ ≤ _
      rw [map_mul, norm_mul, show ι c = Real.sqrt q by
        simp [c, Units.val_inv_eq_inv_val, map_halfTwist], Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), ← Real.sqrt_eq_rpow]
      exact mul_le_of_le_one_right (by positivity) (by simpa using hw d hd)
    have h := no_boundary ι hb (B := (B.prod H).rescale c) (by
      intro n hn
      rw [FrobeniusModule.trace_frobeniusEnd_pow_rescale _ c.ne_zero,
        FrobeniusModule.trace_frobeniusEnd_pow_rescale _ c.ne_zero, ← mul_add,
        FrobeniusModule.trace_frobeniusEnd_prod_pow, ← add_assoc, he n hn,
        ← mul_assoc, ← mul_pow, show (c : E) * c₀ = 1 from Units.inv_mul _, one_pow, one_mul]) 0
    rw [pow_zero, LinearMap.trace_one, Nat.cast_eq_zero] at h
    exact h
  have ht' (n : ℕ) (hn : n ≠ 0) :
      tr (at₀ S F) n + tr (at∞ S F) n + tr H n = c₀ ^ n * tr (fibre K) (2 * n) := by
    have h := he n hn
    have hs : ∑ x : (L n)ˣ, D.directImage.affineLineTraceFunction n x.val =
        c₀ ^ n * -tr (fibre K) (2 * n) := by
      rw [← (fibre_traces hq hn).2, Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => ht n hn x
    rw [sum_split, hs, ← map_zero (algebraMap K (L n)), tr_point] at h
    change tr (at₀ S F) n + _ + tr (at∞ S F) n = -tr H n at h
    linear_combination h
  exact ⟨kill _ _ hz ht', kill _ (at₀ S F) hi (by
    intro n hn
    rw [add_comm (tr _ n), ht' n hn])⟩

private lemma twisted_seed (hq : q % 4 = 1) :
    ∃ A : WeilSheaf K 2 (legendreBase K), A.IsGeometricallyIrreducible ∧
      A.IsPunctuallyPureOfWeight ι 0 ∧ (∀ u, finrank E (A.stalk u).carrier = 2) ∧
      TwistedTrace ι (S := punctures K) A := by
  obtain ⟨ψ, hψ⟩ := AddChar.exists_ne_one_of_isAlgClosed K E (by
    rw [ringChar.eq_zero]
    exact (CharP.char_is_prime K (ringChar K)).ne_zero.symm)
  let c := halfTwist K 2 ι
  let A : WeilSheaf K 2 (U (punctures K)) := (doubleTwist K).sheaf
  have ha : (A.constantTwist c).IsGeometricallyIrreducible :=
    irred_constant_twist (double_geometric (K := K)) c
  refine ⟨_, ha, ?_, ?_, ?_⟩
  · exact (double_pure ι).constantTwist_zero (b := c) (by
      unfold c
      rw [map_halfTwist, norm_inv, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg _), Nat.card_eq_fintype_card, neg_div,
        Real.rpow_neg (by positivity), Real.sqrt_eq_rpow])
  · intro u
    obtain ⟨e⟩ := A.nonempty_equiv_stalk_constantTwist c u
    refine e.toLinearEquiv.finrank_eq.trans ?_
    change finrank E ((KatzMC.kummerTwist (parameterMap K)
      (KatzMC.kummerTwist (complementMap K) (legendreSheaf K 2))).stalk u).carrier = 2
    rw [KatzMC.finrank_stalk_kummerTwist, KatzMC.finrank_stalk_kummerTwist,
      finrank_stalk_legendreSheaf]
  intro n hn x
  rw [affineLineTraceFunction, traceFunction_eq_of_iso
    (directImageConstantTwistIso (J (punctures K)) A c), traceFunction_constantTwist,
    ← clean_double ι hq hψ hn x]
  rfl

private lemma double_column [DecidableEq K] (hq : q % 4 = 1) :
    ∃ F : WeilSheaf K 2 (U P), F.IsGeometricallyIrreducible ∧
      F.IsPunctuallyPureOfWeight ι 0 ∧ (∀ u, finrank E (F.stalk u).carrier = 2) ∧
      TwistedTrace ι F ∧ finrank E ((ext P F).stalk (linePoint 1)).carrier = 0 ∧
      finrank E ((ext P F).stalk (linePoint (-1))).carrier = 2 := by
  obtain ⟨A, ha, hp, hr, ht⟩ := twisted_seed ι hq
  let D := puncturedDatum (punctures K) A ha.1
  have h : Set.range (J P) ⊆ Set.range D.j := by
    change _ ⊆ Set.range (J (punctures K))
    rw [range_puncturedAffineLineIncl, range_puncturedAffineLineIncl]
    exact puncturedAffineLineOpen_antitone K P _ (by simp [punctures])
  let F := columnSheaf D P h
  obtain ⟨hg, hw, hF⟩ := columnSheaf_properties D P h (ι := ι) (r := 2) ha hp hr
  have hx : TwistedTrace ι F := by
    intro n hn x
    refine (recover_column D P h n x.val).trans ?_
    exact ht n hn x
  refine ⟨F, hg, hw, hF, hx, ?_, ?_⟩
  · have hz := (rational_series (ext P F) 1).eq_zero Series.zero (by
      intro n hn
      simpa [signed] using hx n hn 1)
    rw [rational_zero, point_rank] at hz
    exact_mod_cast hz
  refine regular_column D P h (-1) ?_ hr
  change _ ∈ Set.range (J (punctures K))
  rw [range_puncturedAffineLineIncl, linePoint_open]
  simp [punctures, minus_ne]

private def twistedValue (n : ℕ) (x : (L n)ˣ) : E :=
  c₀ ^ n * (χ x.val * signed x.val) * (c₀ ^ n * signed (-x.val))

variable [DecidableEq K]

private lemma twisted_trace {A B : WeilSheaf K 2 (U P)} (hl : A.IsLisse) (hl' : B.IsLisse)
    (ha : FactorTrace ι A (-1)) (hb : TwistedTrace ι B)
    (h₁ : finrank E ((ext P(A.tensorObj B hl)).stalk (linePoint 1)).carrier = 0)
    (h₂ : finrank E ((ext P(A.tensorObj B hl)).stalk (linePoint (-1))).carrier = 0)
    (n : ℕ) (hn : n ≠ 0) (x : (L n)ˣ) :
    (ext P(A.tensorObj B hl)).affineLineTraceFunction n x.val = twistedValue ι n x := by
  let T := A.tensorObj B hl
  have hv (a : K) (hr : finrank E ((ext P T).stalk (linePoint a)).carrier = 0) :
      (ext P T).affineLineTraceFunction n (algebraMap K _ a) = 0 := by
    have := finrank_zero_iff.mp hr
    rw [tr_point, NecklaceTwistedOrigin.tr, LinearMap.trace_eq_zero_of_subsingleton]
  change (ext P T).affineLineTraceFunction n x.val = _
  by_cases h : x.val = 1
  · have he := hv 1 h₁
    rw [map_one] at he
    rw [twistedValue, h, he]
    simp [signed]
  by_cases h' : x.val = -1
  · have he := hv (-1) h₂
    rw [map_neg, map_one] at he
    rw [twistedValue, h', he]
    simp [signed]
  let e := puncturedAffineLinePointsEquiv K P (L n)
  let y := e.symm ⟨x.val, by simp [x.ne_zero, h, h']⟩
  have ev (Q : WeilSheaf K 2 (U P)) (hG : Q.IsLisse) :
      (ext P Q).affineLineTraceFunction n x.val = Q.traceFunction n y := by
    have he := direct_trace hG n y
    change (ext P Q).affineLineTraceFunction n (e y).val = _ at he
    unfold y at he
    rw [Equiv.apply_symm_apply] at he
    exact he
  rw [ev _ (hl.tensorObj hl'), traceFunction_tensorObj, ← ev B hl', ← ev A hl,
    ha n hn, hb n hn]
  simp [twistedValue, liftUnit, div_neg]

omit [DecidableEq K] in
private lemma mixed_pair (hq : q % 4 = 1) :
    ∃ D : LisseOnDenseOpen K 2, D.sheaf.IsPunctuallyPureOfWeight ι 0 ∧
      Subsingleton D.sheaf.globalSections.carrier ∧
      rs(D.directImage.stalk (linePoint 0)) = 0 ∧
      rs(atInfinity D) = 0 ∧
      ∀ n : ℕ, n ≠ 0 → ∀ x : (L n)ˣ,
        D.directImage.affineLineTraceFunction n x.val = twistedValue ι n x := by
  classical
  obtain ⟨B, gb, pb, rb, tb, b₁, b₂⟩ := double_column ι hq
  obtain ⟨A, ga, pa, ra, ta, a₂, a₁⟩ :=
    dilated ι hq P (-1) 1 neg_unit_ne (by simp)
  simp only [Units.val_neg, Units.val_one] at a₁ a₂
  have h₀ : (0 : K) ∈ P := by simp
  obtain ⟨x, y⟩ := (U P ↘ pt K).exists_mem_finitePoints
  let u : (U P).finitePoints := ⟨x, y⟩
  obtain ⟨h₂, hs⟩ := (boundary_product (A := A) (B := B) (J P) (linePoint (-1))
    (missing (by simp)) u ga.1 gb.1).1 a₂ (b₂.trans (rb u).symm)
  have h₁ := (boundary_product (A := A) (B := B) (J P) (linePoint 1)
    (missing (by simp)) u ga.1 gb.1).2.1 b₁ (a₁.trans (ra u).symm)
  obtain ⟨a, a'⟩ := factor_ends ι h₀ hq ga pa ra ta
  obtain ⟨b, b'⟩ := twisted_ends ι hq gb pb rb tb
  have : GeometricallyConnected π₁ := GeometricallyConnected.of_geometricallyIrreducible _
  have ha := disjoint_end (A := A) (B := B) (J P) (linePoint 0) (missing h₀) u
    ga.1 gb.1 pa (by rw [zero_card]; exact Fintype.one_lt_card)
    (half_lt ι) a.1 a.2 (ra u) b
  have hb := disjoint_end (A := A) (B := B) (J P ≫ chart K) (infinity K)
    (infinity_missing P) u ga.1 gb.1 pa (by rw [infinity_card]; exact Fintype.one_lt_card)
    (half_lt ι) a'.1 a'.2 (ra u) b'
  have ht := twisted_trace ι (A := A) (B := B) ga.1 gb.1 ta tb h₁ h₂
  have hp : (A.tensorObj B ga.1).IsPunctuallyPureOfWeight ι 0 := by
    simpa only [zero_add] using pa.tensorObj ga.1 pb
  have hl : A.IsLisse := ga.1
  refine ⟨puncturedDatum P (A.tensorObj B hl) (hl.tensorObj gb.1), hp, hs, ?_, ?_, ht⟩
  · exact Multiset.card_eq_zero.mp ((LinearMap.card_roots_charpoly _).trans ha)
  exact Multiset.card_eq_zero.mp ((LinearMap.card_roots_charpoly _).trans hb)

omit [DecidableEq K] in
private lemma cross_sum (hq : q % 4 = 1) {n : ℕ} (hn : n ≠ 0) :
    (q : E) ^ n * tr ((Xc).stalk (finitePointOfFieldPoint (gmBasePoint K (-1)))) n =
      -(∑ x : (L n)ˣ, twistedValue ι n x) := by
  have hf := normLift_card hq hn
  have : Fact (ringChar (L n) ≠ 2) := ⟨Basic.ringChar_ne_two_of_card_mod_four hf⟩
  have hs : (signedInteger 1 (-1 : (L n)ˣ) : E) =
      ∑ x : (L n)ˣ, (χ x.val * signed x.val) * signed (-x.val) := by
    rw [signedInteger, Int.cast_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Units.val_neg, ← signed_inv ι hf (-x), inv_neg, neg_one_mul]
    have hc : quadraticChar (L n) (-x⁻¹ : (L n)ˣ).val = quadraticChar (L n) x.val := by
      rw [Units.val_neg, Units.val_inv_eq_inv_val, ← neg_one_mul, map_mul,
        Basic.quadraticChar_neg_one_of_card_mod_four hf, one_mul]
      exact_mod_cast quadraticChar_inv_real _ x.ne_zero
    simp only [tag, Nat.one_ne_zero, ↓reduceIte, hc]
    norm_num [signed, legRow, legPoly, LegendreIrred.cubic, map_mul, ← mul_sum]
    ring
  have h := quad_value ι hq (m := 1) (n := 1) rfl hn (gmPoint K n (-1))
    (by rw [gmPoint, Equiv.apply_symm_apply]; exact neg_unit_ne)
  have hu : liftUnit n (-1 : Kˣ) = -1 := by
    apply Units.ext
    change algebraMap K (L n) (-1) = -1
    simp
  rw [show gmPointsEquiv K _ (gmPoint K n (-1)) = -1 from Equiv.apply_symm_apply _ _] at h
  have hd := Nat.eq_one_of_dvd_one (degreeOver_finitePointOfFieldPoint_dvd (gmBasePoint K (-1)))
  rw [WeilSheaf.traceFunction_eq_trace, ← hu, finitePoint_lift, hd, Nat.div_one, hu] at h
  rw [hs, q_card hn] at h
  simp only [twistedValue, mul_mul_mul_comm (c₀ ^ n) _ (c₀ ^ n), ← sq,
    pow_right_comm c₀ n 2, half_sq, inv_pow, ← Finset.mul_sum]
  rw [← mul_neg, ← h]
  unfold NecklaceTwistedOrigin.tr
  field_simp

end Fibre

section Weights
local notation "rs" T:max =>
  Polynomial.roots (LinearMap.charpoly (FrobeniusModule.frobeniusEnd T))
local notation "xm" => finitePointOfFieldPoint (gmBasePoint K (-1))
local notation "M₋" => WeilSheaf.stalk (Xc) xm
attribute [local instance 1100] CategoryTheory.instOverClass

private lemma minus_pure (hq : q % 4 = 1) :
    (M₋).IsPureOfWeight ι q (-1) := by
  obtain ⟨D, hp, h₀, hz, hi, ht⟩ := mixed_pair ι hq
  obtain ⟨H, T, hh, _, he⟩ := completion_trace ι D hp h₀
  have h : (rs M₋).map (fun a ↦ (q : E) * a) + rs T =
      rs(D.directImage.stalk (linePoint 0)) + rs(atInfinity D) + rs H := by
    apply compare_powers
    intro n hn
    have ha := he n hn
    rw [sum_split, ← map_zero (algebraMap K (L n)), tr_point] at ha
    have hu : (∑ x : (L n)ˣ, D.directImage.affineLineTraceFunction n x.val) =
        ∑ x : (L n)ˣ, twistedValue ι n x := Finset.sum_congr rfl fun x _ ↦ ht n hn x
    rw [hu] at ha
    rw [cross_sum ι hq hn]
    linear_combination ha
  rw [hz, hi, zero_add, zero_add] at h
  intro a ha
  have hmem := (Polynomial.mem_roots (LinearMap.charpoly_monic _).ne_zero).mpr
    ((Module.End.hasEigenvalue_iff_isRoot_charpoly _ _).mp ha)
  have hi' : (q : E) * a ∈ rs H := by
    rw [← h]
    exact Multiset.mem_add.mpr (.inl (Multiset.mem_map.mpr ⟨a, hmem, rfl⟩))
  have ht := hh _ (NecklaceTwistedOrigin.eigen hi')
  rw [map_mul, norm_mul, map_natCast, Complex.norm_natCast] at ht
  apply mul_left_cancel₀ (by positivity : (q : ℝ) ≠ 0)
  rw [ht, show (1 : ℝ) / 2 = 1 + -1 / 2 by norm_num,
    Real.rpow_add (by positivity : (0 : ℝ) < q), Real.rpow_one]

local notation "π" => G ↘ pt K
local notation "Res" V:max => Functor.obj (WeilSheaf.upperStar (Scheme.Opens.ι V)) (Xc)

private lemma cross_open (S : Set (G).finitePoints) (hs : S.Finite) :
    ∃ V : (G).Opens, Dense (V : Set G) ∧ (∀ x ∈ S, x.val ∉ V) ∧
      (isLissePunctuallyPure ι).filtrationClosure (Res V) := by
  have : IsNoetherian G := isNoetherian_of_locallyOfFiniteType π
  let D : LisseOnDenseOpen K 2 := ⟨G, (gmOpen K).ι, _, isLisse_adicConstant K 2 _⟩
  have : GeometricallyConnected π := D.geometricallyConnected
  have : ConnectedSpace G := GeometricallyConnected.connectedSpace_of_subsingleton π
  have : Smooth π := SmoothOfRelativeDimension.smooth 1 _
  have := IsRegular.of_smooth π
  have : AlgebraicGeometry.IsIntegral G := IsRegular.isIntegral G
  have hm := (rawProduct_integral_weights_unconditional (K := K) ι 1 1 0 1).isMixed
  obtain ⟨U, hu, hf⟩ := hm.exists_opens_filtrationClosure_isLissePunctuallyPure
  have hc : IsClosed (⋃ x ∈ S, ({x.val} : Set G)) :=
    hs.isClosed_biUnion fun x _ ↦ (G).isClosed_singleton_of_mem_finitePoints x.property
  let V : (G).Opens := U ⊓ ⟨_, hc.isOpen_compl⟩
  refine ⟨V, V.isOpen.dense ?_, ?_, hf V inf_le_left⟩
  · obtain ⟨u, hu'⟩ := away U (U.isOpen.dense hu) S hs
    refine ⟨(U.ι.mapFinitePoints u).val, u.val.property, ?_⟩
    intro h
    obtain ⟨x, hx, he⟩ := Set.mem_iUnion₂.mp h
    exact hu' ((show U.ι.mapFinitePoints u = x from Subtype.ext he).symm ▸ hx)
  intro x hx h
  exact h.2 (Set.mem_iUnion₂.mpr ⟨x, hx, rfl⟩)

private lemma cross_specialization (hq : q % 4 = 1)
    (V : (G).Opens) [QuasiCompact V.ι] (hd : Dense (V : Set G))
    (h₁ : (one₀).val ∉ V) (hf : (isLissePunctuallyPure ι).filtrationClosure (Res V))
    (u : V.toScheme.finitePoints) (x : (G).finitePoints) (hx : x ≠ one₀) (hx' : x.val ∉ V)
    (w : ℝ) :
    stalkWeightMultiplicity ι (Xc) x w = stalkWeightMultiplicity ι (Res V) u w := by
  have hu : V.ι.mapFinitePoints u ≠ one₀ := fun he ↦
    h₁ (he ▸ (show (V.ι.mapFinitePoints u).val ∈ V from u.val.property))
  have hr : (Res V).finrankStalk u = 8 := (finrank_stalk_upperStar V.ι (Xc) u).trans
    (cross_rank ι hq _ hu)
  have hr' := cross_rank ι hq _ hx
  obtain ⟨i, hi⟩ := clean_dense_mono (Xc) (quad_clean ι hq rfl) hd
  obtain ⟨hb, hw⟩ := full_specialization ι hd x hx' u hf
  have he := Multiset.eq_of_le_of_card_le (roots_mono x i) (by
    rw [LinearMap.card_roots_charpoly, LinearMap.card_roots_charpoly]
    exact (hb.trans_eq hr).trans_eq hr'.symm)
  have he' := congrArg Multiset.card he
  rw [LinearMap.card_roots_charpoly, LinearMap.card_roots_charpoly] at he'
  rw [← hw (he'.symm.trans (hr'.trans hr.symm)) w]
  unfold stalkWeightMultiplicity
  rw [he]

/-- All closed points away from one have the same weight multiplicities.
In particular a single stalk, of any residue degree, determines the generic table. -/
private lemma cross_weights (hq : q % 4 = 1) (x y : (G).finitePoints)
    (hx : x ≠ one₀) (hy : y ≠ one₀) (w : ℝ) :
    stalkWeightMultiplicity ι (Xc) x w = stalkWeightMultiplicity ι (Xc) y w := by
  have : IsNoetherian G := isNoetherian_of_locallyOfFiniteType π
  obtain ⟨V, hd, he, hf⟩ := cross_open ι {one₀, x, y} (by simp)
  obtain ⟨u, -⟩ := away V hd ∅ Set.finite_empty
  have h := cross_specialization ι hq V hd (he one₀ (by simp)) hf u
  exact (h x hx (he x (by simp)) w).trans (h y hy (he y (by simp)) w).symm

theorem cross_pure (hq : q % 4 = 1) (x : (G).finitePoints) (hx : x ≠ one₀) :
    ((Xc).stalk x).IsPureOfWeight ι ((π).residueCard x.val) (-1) := by
  have hy : xm ≠ one₀ := point_ne_one (K := K) one_ne_zero _ (lift_ne (-1) neg_unit_ne 1)
  have h := cross_weights ι hq x xm hx hy (-1)
  have hd : (π).degreeOver (xm).val = 1 :=
    Nat.eq_one_of_dvd_one (degreeOver_finitePointOfFieldPoint_dvd (gmBasePoint K (-1)))
  unfold stalkWeightMultiplicity at h
  have he : (π).residueCard (xm).val = q := by
    rw [Scheme.Hom.residueCard, hd, pow_one, Nat.card_eq_fintype_card]
  rw [he, Multiset.filter_eq_self.mpr (fun b hb =>
    minus_pure ι hq b (NecklaceTwistedOrigin.eigen hb)), LinearMap.card_roots_charpoly,
    show finrank E (M₋).carrier = 8 from cross_rank ι hq _ hy] at h
  have hi := Multiset.eq_of_le_of_card_le (Multiset.filter_le _ (rs ((Xc).stalk x)))
    (by rw [h, LinearMap.card_roots_charpoly]; exact (cross_rank ι hq x hx).le)
  intro a ha
  exact Multiset.filter_eq_self.mp hi a ((Polynomial.mem_roots
    (LinearMap.charpoly_monic _).ne_zero).mpr
      ((Module.End.hasEigenvalue_iff_isRoot_charpoly _ _).mp ha))

end Weights

section Identity
local notation "Raw" => rawProduct K ι 1 1 0
local notation "Top" => Functor.obj (WeilComplex.homologySheaf 2) Raw
local notation "rs" T:max =>
  Polynomial.roots (LinearMap.charpoly (FrobeniusModule.frobeniusEnd T))

/-- The correction term in the phase moment identity supplies a root of weight $-4$. -/
theorem cross_identity_root (hq : q % 4 = 1) :
    (q : E)⁻¹ ^ 2 ∈ rs ((Xc).stalk one₀) := by
  obtain ⟨M, _, hm⟩ := model_phase ι hq 4 (by decide)
  have he : rs ((Xc).stalk one₀) = rs ((Top).stalk one₀) + rs M + {(q : E)⁻¹ ^ 2} := by
    apply power_unique
    · exact roots_nz _
    · simp only [Multiset.mem_add, roots_nz, false_or, Multiset.mem_singleton]
      exact Ne.symm (by positivity)
    intro n hn
    have h := hm n hn
    have hf := normLift_card hq hn
    have : Fact (ringChar (L n) ≠ 2) := ⟨Basic.ringChar_ne_two_of_card_mod_four hf⟩
    rw [moment_ext ι hn] at h
    simp only [sumTrace, marginalTerms, chebyshev, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, Int.cast_one, one_mul, add_zero, pow_zero] at h
    have ht : ι ((Raw).traceFunction n (gmPoint K n 1)) =
        sumTrace ι (marginalTerms (L n) ι 1 1 0) 1 := by
      change ι (extFn Raw n 1) = _
      rw [raw_extension ι hn, legendreSign_eq_one (.inr (by decide)), one_mul]
      simp [sumTrace, marginalTerms, chebyshev, rawProduct, prepend, iteratedMultConv]
    rw [sumTrace_marginalTerms_cross ι hf, ext_card hn, Nat.cast_pow, quad_trace ι hq rfl,
      WeilSheaf.traceFunction_eq_trace, WeilSheaf.traceFunction_eq_trace, finitePoint_one,
      degree_one, Nat.div_one, map_sub] at ht
    simp only [LegendreIrred.powers, Multiset.map_add, Multiset.sum_add, Multiset.map_singleton,
      Multiset.sum_singleton, ← LinearMap.trace_pow_eq_sum_pow_roots_charpoly]
    apply ι.injective
    rw [map_add, map_add, map_pow ι, map_pow ι, map_inv₀, map_natCast,
      pow_right_comm ((q : ℂ)⁻¹),
      inv_pow, inv_pow, ← one_div]
    norm_num at h
    linear_combination -ht + h
  rw [he]
  exact Multiset.mem_add.mpr (.inr (Multiset.mem_singleton_self _))

/-- The identity has at least one root of weight $-4$.
Away from the identity all roots have weight $-1$ by `cross_pure`. -/
theorem cross_id_weight_negFour_pos (hq : q % 4 = 1) :
    0 < stalkWeightMultiplicity ι (Xc) one₀ (-4) := by
  refine Multiset.card_pos_iff_exists_mem.mpr ⟨(q : E)⁻¹ ^ 2,
    Multiset.mem_filter.mpr ⟨cross_identity_root ι hq, ?_⟩⟩
  rw [Scheme.Hom.residueCard, degree_one, pow_one, Nat.card_eq_fintype_card, map_pow,
    map_inv₀, map_natCast, norm_pow, norm_inv, Complex.norm_natCast,
    show (-4 : ℝ) / 2 = -(↑(2 : ℕ) : ℝ) by norm_num,
    Real.rpow_neg_natCast, zpow_neg, zpow_natCast, inv_pow]

end Identity

open Filter Topology

/-! ## A criterion for injectivity

The diagonal mean of a nonzero pure lisse sheaf is at least one.
If both kernel and coimage are nonzero, positivity of the mixed correlations
makes the diagonal mean of the source at least two.
-/

section Simple
omit [Fintype K]
variable [Finite K] {X : Scheme.{0}} [X.Over (pt K)] [IsAffine X]
  [LocallyOfFiniteType (X ↘ pt K)] [SmoothOfRelativeDimension 1 (X ↘ pt K)]
  [GeometricallyConnected (X ↘ pt K)] [IrreducibleSpace (X ↘ pt K).geometricFiber]

local notation "π₀" => X ↘ pt K
local notation "W" => WeilSheaf K 2 X
local notation "Q" => Nat.card K
local notation "Y" n:max => Scheme.Hom.fieldPoints (X ↘ pt K) (galoisExtension K n)
local notation "V" => Values K X

private lemma simple_mean {u v : V} (hu : u ∈ simples ι K X) (hv : v ∈ simples ι K X) :
    ∃ a, HasMean (corr u v) a ∧ 0 ≤ a ∧ (u = v → 1 ≤ a) := by
  obtain ⟨A, ha, wa, rfl⟩ := hu
  obtain ⟨B, hb, wb, rfl⟩ := hv
  obtain ⟨c, hc, hl, hu, he⟩ := pair_freq ι ha hb wa wb
  have ht : HasMean (fun i ↦ (powerEval i c).re) (c 1 : ℝ) := by
    simpa only [HasMean, one_pow, div_one] using
      coefficient_mean c (z := 1) (by simp) (by simpa using hl)
  have hm : HasMean (corr (values ι A) (values ι B)) (c 1 : ℝ) := by
    have hd : Tendsto (fun i ↦ corr (values ι A) (values ι B) i - (powerEval i c).re)
        atTop (𝓝 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with i hi
      have := (π₀).finite_fieldPoints (L i)
      let := Fintype.ofFinite (Y i)
      rw [hc i hi.ne', corr, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype,
        ← Complex.re_sum, ← Complex.ofReal_natCast, ← Complex.ofReal_pow, Complex.div_ofReal_re,
        sub_self]
    simpa only [sub_add_cancel, zero_add] using HasMean.add hd.cesaro ht
  obtain ⟨r, hr, heq⟩ := pair_mean ι ha hb wa wb
  have h : r = (c 1 : ℝ) := tendsto_nhds_unique hr hm
  subst r
  refine ⟨_, hm, ?_⟩
  by_cases h : values ι A = values ι B
  · have hn := heq.mpr h
    rw [← h] at hm
    have hle := mean_le (mean_const_real 0) hm (Eventually.of_forall fun n => by
      rw [corr_self]
      exact div_nonneg (finsum_nonneg fun _ => sq_nonneg _) (by positivity))
    have hpos : 0 < c 1 := by exact_mod_cast lt_of_le_of_ne hle (Ne.symm hn)
    exact ⟨hle, fun _ => by exact_mod_cast (show 1 ≤ c 1 by omega)⟩
  have h₀ := not_ne_iff.mp (mt heq.mp h)
  exact ⟨h₀.ge, fun e => (h e).elim⟩

omit [IsAffine X] [SmoothOfRelativeDimension 1 (X ↘ pt K)]
  [GeometricallyConnected (X ↘ pt K)] [IrreducibleSpace (X ↘ pt K).geometricFiber] in
private lemma positive_span [QuasiCompact (X ↘ pt K)] {A : W} (hl : A.IsLisse)
    (hw : A.IsPunctuallyPureOfWeight ι 0) :
    values ι A ∈ AddSubmonoid.closure (simples ι K X) := by
  obtain ⟨n, H, φ, h₀, ⟨e⟩, hm, -, hi⟩ := hl.exists_filtration_isIrreducibleLisse
  have he : values ι A = values ι (H (Fin.last n)) :=
    funext fun i ↦ funext fun y ↦ congrArg ι (traceFunction_eq_of_iso e.symm i y)
  suffices ∀ j : Fin (n + 1), (H j).IsPunctuallyPureOfWeight ι 0 →
      values ι (H j) ∈ AddSubmonoid.closure (simples ι K X) by
    rw [he]
    exact this _ (hw.of_mono e.hom)
  intro j
  induction j using Fin.induction with
  | zero =>
    intro _
    have hz : values ι (H 0) = 0 := by
      funext i y
      simp [values, traceFunction_eq_zero_of_isZero _ h₀]
    rw [hz]
    exact AddSubmonoid.zero_mem _
  | succ j ih =>
    intro h
    have := hm j
    rw [values_add ι (φ j)]
    exact AddSubmonoid.add_mem _ (ih (h.of_mono (φ j))) (AddSubmonoid.subset_closure
      ⟨_, hi j, h.of_epi (cokernel.π (φ j)), rfl⟩)

omit [Fact (ringChar K ≠ 2)] [IsAffine X] [SmoothOfRelativeDimension 1 (X ↘ pt K)]
  [GeometricallyConnected (X ↘ pt K)] [IrreducibleSpace (X ↘ pt K).geometricFiber] in
private lemma corr_add [QuasiCompact (X ↘ pt K)] (u v w : V) :
    corr (u + v) w = fun n => corr u w n + corr v w n := by
  funext n
  have := (π₀).finite_fieldPoints (L n)
  let := Fintype.ofFinite (Y n)
  simp only [corr, Pi.add_apply, add_mul, Complex.add_re, finsum_eq_sum_of_fintype,
    Finset.sum_add_distrib, add_div]

omit [Fact (ringChar K ≠ 2)] [IsAffine X] [SmoothOfRelativeDimension 1 (X ↘ pt K)]
  [GeometricallyConnected (X ↘ pt K)] [IrreducibleSpace (X ↘ pt K).geometricFiber] in
omit [LocallyOfFiniteType (X ↘ pt K)] in
private lemma corr_swap (u v : V) : corr u v = corr v u := by
  funext n
  unfold corr
  congr 1
  apply finsum_congr
  intro y
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

omit [Fact (ringChar K ≠ 2)] [IsAffine X] [SmoothOfRelativeDimension 1 (X ↘ pt K)]
  [GeometricallyConnected (X ↘ pt K)] [IrreducibleSpace (X ↘ pt K).geometricFiber]
  [LocallyOfFiniteType (X ↘ pt K)] in
private lemma corr_zero (v : V) : HasMean (corr 0 v) 0 := by
  rw [show corr (0 : V) v = fun _ => 0 by funext n; simp [corr]]
  exact mean_const_real 0

local notation "Pos" => AddSubmonoid.closure (simples ι K X)

private lemma positive_corr {u v : V} (hu : u ∈ Pos) (hv : v ∈ Pos) :
    ∃ a, HasMean (corr u v) a ∧ 0 ≤ a := by
  induction hu using AddSubmonoid.closure_induction with
  | zero => exact ⟨0, corr_zero _, le_rfl⟩
  | add _ _ _ _ h k =>
    obtain ⟨a, ha, na⟩ := h
    obtain ⟨b, hb, nb⟩ := k
    exact ⟨_, by rw [corr_add]; exact ha.add hb, add_nonneg na nb⟩
  | mem u hu =>
    rw [corr_swap]
    induction hv using AddSubmonoid.closure_induction with
    | zero => exact ⟨0, corr_zero _, le_rfl⟩
    | mem v hv =>
      obtain ⟨a, ha, hn, _⟩ := simple_mean ι hv hu
      exact ⟨a, ha, hn⟩
    | add _ _ _ _ h k =>
      obtain ⟨a, ha, na⟩ := h
      obtain ⟨b, hb, nb⟩ := k
      exact ⟨_, by rw [corr_add]; exact ha.add hb, add_nonneg na nb⟩

private lemma split_corr {u v : V} (hu : u ∈ Pos) (hv : v ∈ Pos)
    {a b : ℝ} (ha : HasMean (corr u u) a) (hb : HasMean (corr v v) b) :
    ∃ c, HasMean (corr (u + v) (u + v)) c ∧ a + b ≤ c := by
  obtain ⟨r, hr, hn⟩ := positive_corr ι hu hv
  refine ⟨(a + r) + (r + b), ?_, by linarith⟩
  rw [corr_add, corr_swap u, corr_swap v, corr_add, corr_add, corr_swap v u]
  exact (ha.add hr).add (hr.add hb)

private lemma diagonal {u : V} (hu : u ∈ Pos) :
    ∃ a, HasMean (corr u u) a ∧ 0 ≤ a ∧ (a < 1 → u = 0) := by
  induction hu using AddSubmonoid.closure_induction with
  | zero => exact ⟨0, corr_zero _, le_rfl, fun _ => rfl⟩
  | mem v hv =>
    obtain ⟨a, ha, hn, he⟩ := simple_mean ι hv hv
    exact ⟨a, ha, hn, fun h => (h.not_ge (he rfl)).elim⟩
  | add _ _ h k ih ik =>
    obtain ⟨a, ha, na, ea⟩ := ih
    obtain ⟨b, hb, nb, eb⟩ := ik
    obtain ⟨c, hc, he⟩ := split_corr ι h k ha hb
    exact ⟨c, hc, by linarith, fun h => by rw [ea (by linarith), eb (by linarith), add_zero]⟩

variable [QuasiCompact (X ↘ pt K)]

private lemma diagonal_one {A : W} (ha : A.IsLisse) (wa : A.IsPunctuallyPureOfWeight ι 0)
    (hn : ¬ IsZero A) :
    ∃ a, HasMean (corr (values ι A) (values ι A)) a ∧ 1 ≤ a := by
  obtain ⟨a, h, _, e⟩ := diagonal ι (positive_span ι ha wa)
  refine ⟨a, h, le_of_not_gt fun hh => ?_⟩
  obtain ⟨y, _⟩ := A.exists_nontrivial_stalk_of_not_isZero hn
  obtain ⟨x, hx⟩ := y
  let y : X.finitePoints := ⟨x, hx⟩
  have := ha.nontrivial_stalk hn y
  have he := e hh
  have hd := (π₀).degreeOver_ne_zero hx
  let d := (π₀).degreeOver x
  have hp : ∀ n : ℕ, n ≠ 0 → LinearMap.trace E _ ((A.stalk y).frobeniusEnd ^ n) = 0 := by
    intro n hn
    obtain ⟨w, hw⟩ := (π₀).exists_fieldPoints_base_eq_of_degreeOver_dvd
      (mul_ne_zero hd hn) hx (dvd_mul_right d n)
    have h' := congrFun (congrFun he (d * n)) w
    change ι (A.traceFunction (d * n) w) = 0 at h'
    rw [traceFunction_eq_trace, show finitePointOfFieldPoint w = y from Subtype.ext hw,
      show (π₀).degreeOver y.val = d from rfl, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hd),
      map_eq_zero] at h'
    exact h'
  exact (finrank_pos (R := E) (M := (A.stalk y).carrier)).ne'
    (LinearMap.finrank_eq_zero_of_trace_pow_eq_zero _ (LinearEquiv.isUnit_det' _) hp)

private lemma energy_simple {A : W} (ha : A.IsLisse) (wa : A.IsPunctuallyPureOfWeight ι 0)
    (ht : ∀ f : ℕ → ℝ, (∀ n, f n = corr (values ι A) (values ι A) n) →
      ∀ r, HasMean f r → r ≤ 1)
    {B : W} (hb : B.IsLisse) (f : A ⟶ B) (hn : f ≠ 0) : Mono f := by
  have hk := ha.kernel hb f
  by_cases h : IsZero (kernel f)
  · exact Preadditive.mono_of_kernel_zero (h.eq_of_src _ _)
  have hc := hk.cokernel ha (kernel.ι f)
  have hz : ¬ IsZero (Abelian.coimage f) := by
    intro he
    apply hn
    rw [← Abelian.coimage.fac f, he.eq_of_src (Abelian.factorThruCoimage f) 0, Limits.comp_zero]
  have wk := wa.of_mono (kernel.ι f)
  have wc := wa.of_epi (cokernel.π (kernel.ι f))
  obtain ⟨a, he, na⟩ := diagonal_one ι hk wk h
  obtain ⟨b, he', nb⟩ := diagonal_one ι hc wc hz
  obtain ⟨c, hm, hi⟩ := split_corr ι (positive_span ι hk wk) (positive_span ι hc wc) he he'
  have := ht _ (by intro n; rw [values_add ι (kernel.ι f)]) c hm
  exfalso
  linarith

end Simple

section Moment

local notation "Raw" => rawProduct K ι 1 1 0

private def crossValues (n : ℕ) (x : (L n)ˣ) : ℂ :=
  ι ((Raw).traceFunction n (gmPoint K n x))

private def jointTest : MellinMultConv.Test := fun x y => (x * y) ^ 2

private lemma cross_energy (hq : q % 4 = 1) {n : ℕ} (hn : n ≠ 0) :
    ∑ x, ‖crossValues (K := K) ι n x‖ ^ 2 = tower hq n jointTest := by
  classical
  let := Fintype.ofFinite (MulChar (L n) ℂ)
  apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr
    (Fintype.card_pos (α := MulChar (L n) ℂ)).ne' : (Fintype.card (MulChar (L n) ℂ) : ℝ) ≠ 0)
  rw [← parseval, tower, dite_eq_right hn, card_chars, total_test]
  refine sum_congr rfl fun η _ => ?_
  have hf := normLift_card hq hn
  have : Fact (ringChar (L n) ≠ 2) := ⟨Basic.ringChar_ne_two_of_card_mod_four hf⟩
  have he : crossValues (K := K) ι n = MellinMultConv.trace ι (rawProduct (L n) ι 1 1 0) := by
    funext z
    exact (raw_extension ι hn 1 1 0 z).trans (by
      rw [legendreSign_eq_one (.inr (by decide)), one_mul])
  have hv (μ : MulChar (L n) ℂ) : twistedMellin ι μ =
      ((mellinSignedSum (L n) hf μ).re : ℂ) := by
    rw [Complex.conj_eq_iff_re.mp (mellinSignedSum_real_of_quad hf μ)]
    exact (mellinSignedSum_eq_traceFunction ι hf μ).symm
  rw [he, mellinTransform_rawProduct, mellinTransform_phasePower ι η hf, hv, hv]
  simp [jointTest, ← abs_mul]

private lemma energy_limit (hq : q % 4 = 1) :
    Tendsto (fun n => ∑ x, ‖crossValues (K := K) ι n x‖ ^ 2) atTop (𝓝 1) := by
  have he : jointTest = leftU 2 * rightU 2 + leftU 2 * rightU 0 + leftU 0 * rightU 2 + 1 := by
    ext x y
    simp only [left_zero, right_zero, mul_one, one_mul, jointTest, leftU, rightU,
      Pi.add_apply, Pi.one_apply, Pi.mul_apply, (u_values x).2.1, (u_values y).2.1]
    ring
  have ht := tower_zero ι hq 2 2 (marginalSpectrum_lt_one_unconditional ι hq 2 2 0 (by decide))
  have hz := axis_tendsto ι hq 1 le_rfl
  rw [(axisInt_low ι hq).2, Int.cast_zero] at hz
  have h := ((ht.add hz).add hz).add_const 1
  norm_num at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [cross_energy ι hq hn.ne', he, map_add, map_add, map_add, tower_one,
    tower_symm ι hq 0 2, right_zero, mul_one]

end Moment

section Pull
local notation "X₀" => legendreBase K
local notation "J" S:max => puncturedAffineLineIncl K S
local notation "U" S:max => puncturedAffineLine K S
local notation "ext" S:max F:max => Functor.obj (WeilSheaf.directImage (J S)) F
local notation "π₀" => affineLine K ↘ pt K
local notation "N" => Nat.card K

private lemma pull_pure {Y : Scheme.{0}} [Y.Over (pt K)]
    (p : Y ⟶ G) [p.IsOver (pt K)] (hq : q % 4 = 1) (ho : ∀ y, imagePt p y ≠ one₀) :
    ((upperStar p).obj (Xc)).IsPunctuallyPureOfWeight ι (-1) := by
  let A := (upperStar p).obj (Xc)
  intro y b hb
  have h := count_pull ι p (Xc) y (-1)
  let x := imagePt p y
  have hr : A.finrankStalk y = (Xc).finrankStalk x := finrank_stalk_upperStar p _ y
  unfold stalkWeightMultiplicity at h
  rw [Multiset.filter_eq_self.mpr (fun a ha =>
    cross_pure ι hq x (ho y) a (NecklaceTwistedOrigin.eigen ha)),
    LinearMap.card_roots_charpoly] at h
  have hi := Multiset.eq_of_le_of_card_le
    (Multiset.filter_le _ (A.stalk y).frobeniusEnd.charpoly.roots)
    (by rw [h, LinearMap.card_roots_charpoly]; exact hr.le)
  exact Multiset.filter_eq_self.mp hi b ((Polynomial.mem_roots
    (LinearMap.charpoly_monic _).ne_zero).mpr
      ((Module.End.hasEigenvalue_iff_isRoot_charpoly _ _).mp hb))

private lemma cross_raw (hq : q % 4 = 1) (n : ℕ) (u : (L n)ˣ)
    (hx : finitePointOfFieldPoint (gmPoint K n u) ≠ one₀) :
    crossValues ι n u = -ι ((Xc).traceFunction n (gmPoint K n u)) := by
  have := (quadratic_stalk_off_one ι hq (m := 1) (n := 1) rfl _ hx).2 2 (by decide)
  rw [crossValues, quad_trace ι hq rfl, WeilSheaf.traceFunction_eq_trace,
    LinearMap.trace_eq_zero_of_subsingleton, zero_sub, map_neg]

private lemma cross_clean (hq : q % 4 = 1) : Clean (Xc) :=
  quad_clean ι hq (m := 1) (n := 1) rfl

private lemma normalized_at (hq : q % 4 = 1) (p : X₀ ⟶ G) [p.IsOver (pt K)]
    (ev : ∀ (n : ℕ) (y : (X₀ ↘ pt K).fieldPoints (L n)),
      (gmPointsEquiv K _ (p.mapFieldPoints _ y)).val =
        (puncturedAffineLinePointsEquiv K (punctures K) _ y).val) :
    ∃ F : WeilSheaf K 2 X₀, F.IsLisse ∧ F.IsPunctuallyPureOfWeight ι 0 ∧
      (∀ y, F.finrankStalk y = 8) ∧
      ∀ n : ℕ, n ≠ 0 → ∀ y, ∀ u : (L n)ˣ,
        (puncturedAffineLinePointsEquiv K (punctures K) _ y).val = u.val →
        ι (F.traceFunction n y) = -(Real.sqrt q : ℂ) ^ n * crossValues ι n u := by
  have ho : ∀ x, imagePt p x ≠ one₀ := by
    apply avoid
    intro n _ y h
    have hh := ev n y
    rw [h, Units.val_one] at hh
    exact (puncturedAffineLinePointsEquiv K (punctures K) _ y).property 1
      (by simp [punctures]) (hh.symm.trans (map_one _).symm)
  let A := (upperStar p).obj (Xc)
  have hl : A.IsLisse := lisse_generic (Xc) (cross_clean ι hq) (cross_rank ι hq) p ho
  have hw : A.IsPunctuallyPureOfWeight ι (-1) := pull_pure ι p hq ho
  let c := (halfTwist K 2 ι)⁻¹
  have hc : ι c = Real.sqrt q := by simp [c, Units.val_inv_eq_inv_val, map_halfTwist]
  refine ⟨A.constantTwist c, isLisse_constantTwist.mpr hl,
    hw.constantTwist_zero (by rw [hc, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), Nat.card_eq_fintype_card, Real.sqrt_eq_rpow,
      neg_neg]), fun y => ?_, ?_⟩
  · obtain ⟨e⟩ := A.nonempty_equiv_stalk_constantTwist c y
    exact e.toLinearEquiv.finrank_eq.trans ((finrank_stalk_upperStar p _ y).trans
      (cross_rank ι hq _ (ho y)))
  intro n hn y u hu
  have hy : p.mapFieldPoints _ y = gmPoint K n u :=
    (Equiv.eq_symm_apply _).mpr (Units.ext ((ev n y).trans hu))
  have hx : finitePointOfFieldPoint (gmPoint K n u) ≠ one₀ := by
    refine point_ne_one hn u fun h => ?_
    rw [h, Units.val_one] at hu
    exact (puncturedAffineLinePointsEquiv K (punctures K) _ y).property 1
      (by simp [punctures]) (hu.trans (map_one _).symm)
  unfold A
  rw [traceFunction_constantTwist, map_mul, map_pow, hc, traceFunction_upperStar, hy,
    cross_raw ι hq n u hx, neg_mul_neg]

private lemma normalized (hq : q % 4 = 1) :
    ∃ F : WeilSheaf K 2 X₀, F.IsLisse ∧ F.IsPunctuallyPureOfWeight ι 0 ∧
      (∀ y, F.finrankStalk y = 8) ∧
      ∀ n : ℕ, n ≠ 0 → ∀ y, ∀ u : (L n)ˣ,
        (puncturedAffineLinePointsEquiv K (punctures K) _ y).val = u.val →
        ι (F.traceFunction n y) = -(Real.sqrt q : ℂ) ^ n * crossValues ι n u := by
  let p := parameterMap K
  have ev (n : ℕ) (y : (X₀ ↘ pt K).fieldPoints (L n)) :
      (gmPointsEquiv K _ (p.mapFieldPoints _ y)).val =
        (puncturedAffineLinePointsEquiv K (punctures K) _ y).val := by
    rw [gmPointsEquiv_val, Scheme.Hom.mapFieldPoints_coe, Scheme.Hom.comp_appTop,
      CommRingCat.comp_apply, show p = parameterMap K from rfl, parameterMap, gmOfUnit_coord]
    rfl
  exact normalized_at ι hq p ev

private lemma regular_eight (D : LisseOnDenseOpen K 2) (S : Finset K)
    (h : Set.range (J S) ⊆ Set.range D.j) (z : K) (hz : (linePoint z).val ∈ Set.range D.j)
    (hr : ∀ u, finrank E (D.sheaf.stalk u).carrier = 8) :
    finrank E ((ext S (columnSheaf D S h)).stalk (linePoint z)).carrier = 8 := by
  have he := recover_column D S h 0 (algebraMap K _ z)
  rw [rational_zero, rational_zero, point_rank, point_rank] at he
  obtain ⟨b, hb⟩ := hz
  let u : D.U.finitePoints :=
    ⟨b, (Scheme.Hom.mem_finitePoints_iff_of_isIso D.j b).mp (hb ▸ (linePoint z).property)⟩
  obtain ⟨e⟩ := nonempty_equiv_stalk_directImage D.j D.sheaf u (linePoint z) hb
  exact (Nat.cast_injective he).trans (e.toLinearEquiv.finrank_eq.trans (hr u))

variable [DecidableEq K]

/-- The twist at a regular point kills the entire boundary stalk there.
Pairing it with a factor of full rank rules out geometric sections. -/
private lemma mask_product (_hq : q % 4 = 1) {a : K} (ha : a ≠ 0)
    (S : Finset K) (hS : S = {0, 1, a}) :
    ∀ (B : WeilSheaf K 2 (U S)), B.IsLisse → B.IsPunctuallyPureOfWeight ι 0 →
      ∀ u, B.finrankStalk u = 8 → finrank E ((ext S B).stalk (linePoint a)).carrier = 8 →
      ∃ T : WeilSheaf K 2 (U S), T.IsLisse ∧ T.IsPunctuallyPureOfWeight ι 0 ∧
        Subsingleton T.globalSections.carrier ∧
        ∀ n : ℕ, n ≠ 0 → ∀ z, T.traceFunction n z =
          (quadraticChar (L n) ((puncturedAffineLinePointsEquiv K S _ z).val -
            algebraMap K _ a) : E) * B.traceFunction n z ^ 2 := by
  subst S
  let S : Finset K := {0, 1, a}
  intro B hb pb u rb hr'
  have ht : ({a} : Finset K) ⊆ {1, a} := by simp
  have hsub := ht.trans (Finset.subset_insert (0 : K) _)
  let A := maskTwistOnPunctured S {a} hsub B
  have hA : A.IsLisse := isLisse_maskTwistOnPunctured _ _ _ hb
  obtain ⟨ψ, hψ⟩ := AddChar.exists_ne_one_of_isAlgClosed K E (by
    rw [ringChar.eq_zero]
    exact (CharP.char_is_prime K (ringChar K)).ne_zero.symm)
  have hz : finrank E ((ext S A).stalk (linePoint a)).carrier = 0 := by
    have hc := (mask_compare (F := B) hψ (by simp [Ne.symm ha]) ht
      (Finset.mem_singleton_self a) hb u).1
    change finrank E ((ext S B).stalk (linePoint a)).carrier +
      finrank E ((ext S A).stalk (linePoint a)).carrier ≤ B.finrankStalk u at hc
    rw [hr', rb] at hc
    exact Nat.eq_zero_of_le_zero (Nat.le_of_add_le_add_left (a := 8) hc)
  have : SmoothOfRelativeDimension 1 π₀ := by
    simpa using AffineSpace.smoothOfRelativeDimension_over PUnit.{1} (pt K)
  have : GeometricallyConnected π₀ := GeometricallyConnected.of_geometricallyIrreducible _
  have hs := (boundary_product (A := A) (B := B) (J S) (linePoint a)
    (missing (by simp [S])) u hA hb).1 hz (hr'.trans rb.symm)
  have pa : A.IsPunctuallyPureOfWeight ι 0 := isPunctuallyPureOfWeight_maskTwistOnPunctured _ _ _ pb
  refine ⟨A.tensorObj B hA, hA.tensorObj hb, by simpa using pa.tensorObj hA pb, hs.2, ?_⟩
  intro n hn z
  unfold A
  rw [traceFunction_tensorObj, maskTwistOnPunctured, KatzMC.traceFunction_kummerTwist,
    show (quadraticKummerPullback 2 _).traceFunction n z = _ from
      traceFunction_maskKummerOnPunctured_extension K 2 S {a} hsub hn z]
  rw [Finset.prod_singleton, sq, mul_left_comm]

omit [DecidableEq K] [Fintype K] in
private lemma column_coords [Finite K] (D : LisseOnDenseOpen K 2) (S : Finset K)
    (i : U S ⟶ D.U) [i.IsOver (pt K)] (hi : i ≫ D.j = J S) (n : ℕ)
    (z : (U S ↘ pt K).fieldPoints (L n)) :
    AffineSpace.fieldPointsEquiv K (L n) (D.j.mapFieldPoints _ (i.mapFieldPoints _ z)) =
      (puncturedAffineLinePointsEquiv K S (L n) z).val := by
  have he : D.j.mapFieldPoints (L n) (i.mapFieldPoints _ z) = (J S).mapFieldPoints _ z :=
    Subtype.ext ((Category.assoc z.val i D.j).trans (congrArg (z.val ≫ ·) hi))
  rw [he]
  rfl

omit [DecidableEq K] [Fintype K] in
private lemma column_rank [Finite K] (D : LisseOnDenseOpen K 2)
    (hr : ∀ u, D.sheaf.finrankStalk u = 8) (S : Finset K)
    (i : U S ⟶ D.U) [i.IsOver (pt K)] (u : (U S).finitePoints) :
    ((upperStar i).obj D.sheaf).finrankStalk u = 8 :=
  (finrank_stalk_upperStar i D.sheaf u).trans (hr _)

private lemma mask_at (hq : q % 4 = 1) {a : K} (ha : a ≠ 0)
    (D : LisseOnDenseOpen K 2) (hp : D.sheaf.IsPunctuallyPureOfWeight ι 0)
    (hr : ∀ u, D.sheaf.finrankStalk u = 8) (S : Finset K) (hS : S = {0, 1, a}) :
    ∀ (i : U S ⟶ D.U) [i.IsOver (pt K)], i ≫ D.j = J S →
    finrank E ((ext S ((upperStar i).obj D.sheaf)).stalk (linePoint a)).carrier = 8 →
    ∃ T : WeilSheaf K 2 (U S), T.IsLisse ∧ T.IsPunctuallyPureOfWeight ι 0 ∧
      Subsingleton T.globalSections.carrier ∧
      ∀ n : ℕ, n ≠ 0 → ∀ z, ∃ y,
        AffineSpace.fieldPointsEquiv K (L n) (D.j.mapFieldPoints _ y) =
          (puncturedAffineLinePointsEquiv K S (L n) z).val ∧
        T.traceFunction n z =
          (quadraticChar (L n) ((puncturedAffineLinePointsEquiv K S _ z).val -
            algebraMap K _ a) : E) * D.sheaf.traceFunction n y ^ 2 := by
  intro i _ hi hr'
  obtain ⟨x, hx⟩ := (U S ↘ pt K).exists_mem_finitePoints
  obtain ⟨T, ht, hw, hs, hT⟩ := mask_product ι hq ha S hS ((upperStar i).obj D.sheaf)
    (D.lisse.upperStar i) (hp.upperStar i) ⟨x, hx⟩ (column_rank D hr S i _) hr'
  refine ⟨T, ht, hw, hs, ?_⟩
  intro n hn z
  refine ⟨i.mapFieldPoints _ z, column_coords D S i hi n z, ?_⟩
  rw [hT n hn, traceFunction_upperStar]

private lemma mask_datum (hq : q % 4 = 1) {a : K} (ha : a ≠ 0)
    (D : LisseOnDenseOpen K 2) (hp : D.sheaf.IsPunctuallyPureOfWeight ι 0)
    (hr : ∀ u, D.sheaf.finrankStalk u = 8) (hz : (linePoint a).val ∈ Set.range D.j) :
    let S : Finset K := {0, 1, a}
    Set.range (J S) ⊆ Set.range D.j →
    ∃ T : WeilSheaf K 2 (U S), T.IsLisse ∧ T.IsPunctuallyPureOfWeight ι 0 ∧
      Subsingleton T.globalSections.carrier ∧
      ∀ n : ℕ, n ≠ 0 → ∀ z, ∃ y,
        AffineSpace.fieldPointsEquiv K (L n) (D.j.mapFieldPoints _ y) =
          (puncturedAffineLinePointsEquiv K S (L n) z).val ∧
        T.traceFunction n z =
          (quadraticChar (L n) ((puncturedAffineLinePointsEquiv K S _ z).val -
            algebraMap K _ a) : E) * D.sheaf.traceFunction n y ^ 2 := by
  intro S h
  have h' := regular_eight D S h a hz hr
  rw [columnSheaf] at h'
  exact mask_at ι hq ha D hp hr S rfl (columnInclusion D S h)
    (columnInclusion_comp D S h) h'

private lemma twisted_column (hq : q % 4 = 1) {a : K} (ha : a ≠ 0) (ha' : a ≠ 1)
    (F : WeilSheaf K 2 X₀) (hl : F.IsLisse) (hp : F.IsPunctuallyPureOfWeight ι 0)
    (hr : ∀ u, F.finrankStalk u = 8) :
    let S : Finset K := {0, 1, a}
    ∃ T : WeilSheaf K 2 (U S), T.IsLisse ∧ T.IsPunctuallyPureOfWeight ι 0 ∧
      Subsingleton T.globalSections.carrier ∧
      ∀ n : ℕ, n ≠ 0 → ∀ z, ∃ y,
        (puncturedAffineLinePointsEquiv K (punctures K) (L n) y).val =
          (puncturedAffineLinePointsEquiv K S (L n) z).val ∧
        T.traceFunction n z =
          (quadraticChar (L n) ((puncturedAffineLinePointsEquiv K S _ z).val -
            algebraMap K _ a) : E) * F.traceFunction n y ^ 2 := by
  intro S
  let D := puncturedDatum (punctures K) F hl
  have h : Set.range (J S) ⊆ Set.range D.j := by
    change _ ⊆ Set.range (J (punctures K))
    rw [range_puncturedAffineLineIncl, range_puncturedAffineLineIncl]
    exact puncturedAffineLineOpen_antitone K S _ (by simp [punctures, S])
  have hz : (linePoint a).val ∈ Set.range D.j := by
    change _ ∈ Set.range (J (punctures K))
    rw [range_puncturedAffineLineIncl, linePoint_open]
    simp [punctures, ha, ha']
  exact mask_datum ι hq ha D hp hr hz h

omit [DecidableEq K] [Fintype K] in
private lemma trace_small [Finite K] {X : Scheme.{0}} [X.Over (pt K)] [IsAffine X]
    [LocallyOfFiniteType (X ↘ pt K)] [SmoothOfRelativeDimension 1 (X ↘ pt K)]
    [GeometricallyConnected (X ↘ pt K)] [QuasiCompact (X ↘ pt K)] [IsSeparated (X ↘ pt K)]
    (T : WeilSheaf K 2 X) (hl : T.IsLisse) (hp : T.IsPunctuallyPureOfWeight ι 0)
    (hs : Subsingleton T.globalSections.carrier) :
    Tendsto (fun n ↦ ι (∑ᶠ y, T.traceFunction n y) / (N : ℂ) ^ n) atTop (𝓝 0) := by
  have hd : (T.dual hl).IsPunctuallyPureOfWeight ι 0 := by simpa using hp.dual hl
  obtain ⟨e⟩ := nonempty_iso_dual_dual T hl
  have : Subsingleton ((T.dual hl).dual hl.dual).globalSections.carrier :=
    (globalSectionsEquivOfIso e.symm).toLinearEquiv.injective.subsingleton
  have hc : Subsingleton ((T.dual hl).geometricCoinvariants hl.dual).carrier := by
    change Subsingleton (Module.Dual E ((T.dual hl).dual hl.dual).globalSections.carrier)
    infer_instance
  let M := (T.dual hl).compactlySupportedCohomology 1
  have hq : 1 < (N : ℝ) := by exact_mod_cast Finite.one_lt_card
  have hv : (N : ℝ) ^ ((1 : ℝ) / 2) / N < 1 := by
    rw [div_lt_one (by linarith)]
    exact Real.rpow_lt_self_of_one_lt hq (by norm_num)
  have hpos : 0 < N := Nat.card_pos
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hv).const_mul
    (finrank E M.carrier : ℝ)
  rw [mul_zero] at h
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h
  filter_upwards [eventually_gt_atTop 0] with n hn
  have ht := norm_sum_traceFunction_le_finrank_h1_of_isPunctuallyPureOfWeight
    hl.dual hc hd hn.ne'
  have : Finite (L n) := Module.finite_of_finite K
  have := (X ↘ pt K).finite_fieldPoints (L n)
  let := Fintype.ofFinite ((X ↘ pt K).fieldPoints (L n))
  rw [norm_div, norm_pow, Complex.norm_natCast, div_pow, ← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  simp only [finsum_eq_sum_of_fintype, map_sum, map_traceFunction_dual hl hp, zero_add] at ht ⊢
  rw [← map_sum (starRingEnd ℂ), Complex.norm_conj] at ht
  exact ht

private def mass (n : ℕ) (x : L n) : ℝ :=
  if h : x = 0 then 0 else if x = 1 then 0 else ‖crossValues ι n (Units.mk0 x h)‖ ^ 2

private def shiftEnergy (a : K) (n : ℕ) :=
  ∑ x : L n, (quadraticChar _ (x - algebraMap K _ a) : ℝ) * mass ι n x

omit [DecidableEq K] in
private lemma shift_limit (hq : q % 4 = 1) {a : K} (ha : a ≠ 0) (ha' : a ≠ 1) :
    Tendsto (shiftEnergy ι a) atTop (𝓝 0) := by
  classical
  let S : Finset K := {0, 1, a}
  obtain ⟨F, hl, hp, hr, hf⟩ := normalized ι hq
  obtain ⟨T, ht, hw, hs, he⟩ := twisted_column ι hq ha ha' F hl hp hr
  have := trace_small ι T ht hw hs
  rw [tendsto_zero_iff_norm_tendsto_zero] at this ⊢
  refine this.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hh : ι (∑ᶠ y, T.traceFunction n y) / (N : ℂ) ^ n = shiftEnergy ι a n := by
    let e := puncturedAffineLinePointsEquiv K S (L n)
    rw [← finsum_comp_equiv e.symm, finsum_eq_sum_of_fintype, map_sum, Finset.sum_div,
      shiftEnergy, Complex.ofReal_sum]
    refine Fintype.sum_of_injective Subtype.val Subtype.val_injective _ _ ?_ ?_
    · intro x hx
      by_cases hz : x = 0
      · simp [hz, mass]
      by_cases ho : x = 1
      · simp [ho, mass]
      by_cases ha : x = algebraMap K _ a
      · simp [ha]
      apply (hx ⟨⟨x, ?_⟩, rfl⟩).elim
      intro b hb
      simp only [S, mem_insert, mem_singleton] at hb
      rcases hb with rfl | rfl | rfl
      · simpa only [map_zero] using hz
      · simpa only [map_one] using ho
      exact ha
    intro x
    obtain ⟨y, hy, hT⟩ := he n hn.ne' (e.symm x)
    change _ = (e (e.symm x)).val at hy
    rw [e.apply_symm_apply] at hy
    have hz : x.val ≠ 0 := by simpa using x.property 0 (by simp [S])
    have ho : x.val ≠ 1 := by simpa using x.property 1 (by simp [S])
    let u := Units.mk0 x.val hz
    rw [hT, show puncturedAffineLinePointsEquiv K S _ (e.symm x) = x from e.apply_symm_apply _,
      map_mul, map_intCast, map_pow, hf n hn.ne' y u hy, mass, dite_eq_right hz, ite_eq_right ho,
      mul_pow, neg_sq, pow_right_comm _ n 2, ← Complex.ofReal_pow, Real.sq_sqrt (by positivity),
      Complex.ofReal_natCast, Nat.card_eq_fintype_card, Complex.ofReal_mul, Complex.ofReal_intCast]
    unfold u crossValues
    rw [quad_integer ι hq (m := 1) (n := 1) rfl hn.ne', Complex.norm_real, Real.norm_eq_abs,
      sq_abs, Complex.ofReal_pow]
    have : (q : ℂ) ≠ 0 := by positivity
    field_simp
  rw [hh, Complex.norm_real]

end Pull

/-- The discriminant counts the rational preimages of each value.
The branch value contributes just once. -/
private lemma fiber_energy {B : Type} [Field B] [DecidableEq B] [Fintype B]
    (hk : ringChar B ≠ 2) {w : B} (hw : w ≠ 0) (f : B → ℝ) :
    ∑ t : B, f (conicV w t) ≤
      ∑ x, f x + |∑ x : B, (quadraticChar B (x - (1 - w)) : ℝ) * f x| := by
  have he (t x : B) : w * t ^ 2 + -2 * w * t + (1 - x) = 0 ↔ conicV w t = x := by
    rw [← sub_eq_zero (a := conicV w t)]
    unfold conicV
    ring_nf
  have hv (x : B) : (∑ t, if conicV w t = x then (1 : ℝ) else 0) =
      1 + (quadraticChar B w : ℝ) * quadraticChar B (x - (1 - w)) := by
    simp_rw [← he]
    rw [quadratic_fiber_count hk hw,
      show (-2 * w) ^ 2 - 4 * w * (1 - x) = 2 ^ 2 * (w * (x - (1 - w))) by ring]
    dsimp only
    rw [map_mul, quadraticChar_sq_one' (Ring.two_ne_zero hk), one_mul, map_mul, Int.cast_mul]
  have hd : (∑ t, f (conicV w t)) =
      ∑ x, (∑ t, if conicV w t = x then (1 : ℝ) else 0) * f x := by
    simp_rw [sum_mul]
    rw [sum_comm]
    simp
  rw [hd]
  simp_rw [hv, add_mul, one_mul, mul_assoc, sum_add_distrib]
  rw [← mul_sum]
  refine add_le_add le_rfl ?_
  rcases quadraticChar_dichotomy hw with h | h
  · simpa [h] using le_abs_self (∑ x : B, (quadraticChar B (x - (1 - w)) : ℝ) * f x)
  simpa [h] using neg_le_abs (∑ x : B, (quadraticChar B (x - (1 - w)) : ℝ) * f x)

private lemma mass_le (n : ℕ) :
    ∑ x : L n, mass ι n x ≤ ∑ x, ‖crossValues (K := K) ι n x‖ ^ 2 := by
  have h : ∑ x : (L n)ˣ, mass ι n x.val = ∑ x : L n, mass ι n x := by
    refine Fintype.sum_of_injective Units.val Units.val_injective _ _ ?_ (fun _ => rfl)
    intro x hx
    by_cases h : x = 0
    · simp [mass, h]
    exact (hx ⟨Units.mk0 x h, rfl⟩).elim
  rw [← h]
  refine sum_le_sum fun x _ => ?_
  rw [mass, dite_eq_right x.ne_zero]
  split
  · exact sq_nonneg _
  rw [show Units.mk0 x.val x.ne_zero = x from Units.ext rfl]

section Twist

omit [Fintype K]
variable [Finite K] {X : Scheme.{0}} [X.Over (pt K)] [IsAffine X]
  [LocallyOfFiniteType (X ↘ pt K)] [SmoothOfRelativeDimension 1 (X ↘ pt K)]
  [GeometricallyConnected (X ↘ pt K)] [IrreducibleSpace (X ↘ pt K).geometricFiber]
  [QuasiCompact (X ↘ pt K)]

private lemma twist_mono {A B : WeilSheaf K 2 X} (ha : A.IsLisse) (hb : B.IsLisse)
    (c : Eˣ) (wa : (A.constantTwist c).IsPunctuallyPureOfWeight ι 0)
    (ht : ∀ f : ℕ → ℝ, (∀ n, f n = corr (values ι (A.constantTwist c))
      (values ι (A.constantTwist c)) n) → ∀ r, HasMean f r → r ≤ 1)
    (f : A ⟶ B) (hn : f ≠ 0) : Mono f := by
  let T := (constantTwistEquivalence (k₀ := K) (X := X) c).functor
  let a := constantTwistIsoConstantTwistEquivalenceObj A c
  let b := constantTwistIsoConstantTwistEquivalenceObj B c
  let g := a.hom ≫ T.map f ≫ b.inv
  have hg : g ≠ 0 := by
    intro h
    apply hn
    apply T.map_injective
    rw [T.map_zero, ← cancel_mono b.inv, ← cancel_epi a.hom, Limits.zero_comp, Limits.comp_zero]
    exact h
  have := energy_simple ι (isLisse_constantTwist.mpr ha) wa ht
    (isLisse_constantTwist.mpr hb) g hg
  have : Mono (T.map f) := by
    have hh : T.map f = a.inv ≫ g ≫ b.hom := by simp [g]
    rw [hh]
    infer_instance
  exact ⟨fun u v h => T.map_injective ((cancel_mono (T.map f)).mp
    (by rw [← T.map_comp, ← T.map_comp, h]))⟩

end Twist

section Conic

variable (w : K)
local notation "W" => polyOpen (chartP w)
local notation "D" => polyOpen (curveP w)
local notation "U" => Scheme.Opens.toScheme (D)
local notation "Z" => Scheme.Opens.toScheme (W)

private def crossRight := (upperStar (curveV w)).obj (quadSheaf (K := K) ι 1 1)

private lemma cross_lisse (hq : q % 4 = 1) (hw : w ≠ 0) :
    (crossRight ι w).IsLisse := by
  unfold crossRight
  refine lisse_functor (quadSheaf (K := K) ι 1 1) (quad_clean ι hq rfl) (quad_rank ι hq rfl)
    (curveV w) (fun y => (avoids_one w hw y).2) _ ?_
  rfl

private lemma pull_bound (hq : q % 4 = 1) (hw : w ≠ 0) (n : ℕ) (hn : n ≠ 0)
    (c : Eˣ) (hc : ι c = Real.sqrt q) :
    let v := values ι ((crossRight ι w).constantTwist c)
    corr v v n ≤ ∑ t : L n, mass ι n (conicV (algebraMap K _ w) t) := by
  intro v
  let e := polyOpenPointsEquiv (curveP w) (L n)
  let a := algebraMap K (L n) w
  rw [corr_self, ← finsum_comp_equiv e.symm, finsum_eq_sum_of_fintype, Finset.sum_div]
  refine sum_le_sum_of_injOn Subtype.val Subtype.val_injective.injOn (subset_univ _) ?_ ?_
  rotate_left
  · intro x _ _
    unfold mass
    split_ifs <;> positivity
  intro t _
  let x := e.symm t
  obtain ⟨u, z, hu, hz, hu', hz'⟩ := at_interior (show a ≠ 0 by simp [a, hw])
    ((param_mem w t.val).mp t.property)
  have coords := curve_coords w hw x
  have he : lineValue (D) x = t.val := by
    rw [lineValue_eq]
    exact congrArg Subtype.val (e.apply_symm_apply t)
  dsimp only at coords
  rw [he] at coords
  have ev : (curveV w).mapFieldPoints _ x = gmPoint K n z :=
    (Equiv.eq_symm_apply _).mpr (Units.ext (coords.2.trans hz.symm))
  have hx : finitePointOfFieldPoint (gmPoint K n z) ≠ one₀ := by
    exact point_ne_one hn z hz'
  have hr := cross_raw ι hq n z hx
  change ‖ι (((crossRight ι w).constantTwist c).traceFunction n x)‖ ^ 2 / _ ≤
    mass ι n (conicV a t.val)
  have nz : z.val ≠ 1 := fun h => hz' (Units.ext h)
  rw [← hz, mass, dite_eq_right z.ne_zero, ite_eq_right nz,
    show Units.mk0 z.val z.ne_zero = z from Units.ext rfl, hr, norm_neg,
    traceFunction_constantTwist, crossRight, quadSheaf, traceFunction_upperStar, ev,
    map_mul, map_pow, hc, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, pow_right_comm _ n 2,
    Real.sq_sqrt (by positivity), Nat.card_eq_fintype_card, mul_div_cancel_left₀ _ (by positivity)]

/-- The full torus energy bounds the untwisted contribution and tends to one.
The error from the quadratic fiber count tends to zero by `shift_limit`. -/
private lemma cross_mono [IrreducibleSpace (U ↘ pt K).geometricFiber]
    (hq : q % 4 = 1) (hw : w ≠ 0) (hw' : w ≠ 1)
    {B : WeilSheaf K 2 U} (hb : B.IsLisse) (f : crossRight ι w ⟶ B) (hn : f ≠ 0) : Mono f := by
  classical
  have := geometricallyConnected_polyOpen _ (curveP_ne w (Ring.two_ne_zero Fact.out))
  let c := (halfTwist K 2 ι)⁻¹
  have hc : ι c = Real.sqrt q := by simp [c, Units.val_inv_eq_inv_val, map_halfTwist]
  have hp : (crossRight ι w).IsPunctuallyPureOfWeight ι (-1) := by
    rw [crossRight, quadSheaf]
    exact pull_pure ι (curveV w) hq fun y => (avoids_one w hw y).2
  refine twist_mono ι (cross_lisse ι w hq hw) hb c (hp.constantTwist_zero ?_) ?_ f hn
  · rw [hc, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
      Nat.card_eq_fintype_card, Real.sqrt_eq_rpow, neg_neg]
  intro g hg r hr
  have hs := shift_limit ι hq (a := 1 - w) (sub_ne_zero.mpr hw'.symm) (by simpa using hw)
  have ht := (energy_limit ι hq).add hs.abs
  rw [abs_zero, add_zero] at ht
  refine mean_le hr ht.cesaro ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [hg n]
  refine (pull_bound ι w hq hw n hn.ne' c hc).trans ?_
  refine (fiber_energy (Basic.ringChar_ne_two_of_card_mod_four (normLift_card hq hn.ne'))
    (show algebraMap K (L n) w ≠ 0 by simp [hw]) (mass ι n)).trans ?_
  simp only [shiftEnergy, map_sub, map_one]
  exact add_le_add (mass_le ι n) le_rfl

local notation "idPt" => finitePointOfFieldPoint (gmBasePoint K 1)

/-! ## Excluding the pairing

At $t=2$ the second coordinate meets the identity étale locally.
The first coordinate is $4w$, so its sheaf extends across that point.
An injection would carry the root $q^{-2}$ into the twisted dual of that extension.
-/

section Comparison

variable {Y X₀ Z₀ : Scheme.{0}} [Y.Over (pt K)] [Z₀.Over (pt K)] [X₀.Over (pt K)]
  [LocallyOfFiniteType (Y ↘ pt K)] [LocallyOfFiniteType (Z₀ ↘ pt K)]
  [LocallyOfFiniteType (X₀ ↘ pt K)]
  [SmoothOfRelativeDimension 1 (Z₀ ↘ pt K)] [GeometricallyConnected (Z₀ ↘ pt K)]
  [IsSeparated (Z₀ ↘ pt K)] [QuasiCompact (Z₀ ↘ pt K)] [CompactSpace Z₀]
  (j : Y ⟶ Z₀) [j.IsOver (pt K)] [IsOpenImmersion j] [QuasiCompact j]
  (k : Y ⟶ X₀) [k.IsOver (pt K)]

omit [Fintype K] [IsOpenImmersion j] [QuasiCompact j]
  [SmoothOfRelativeDimension 1 (Z₀ ↘ pt K)]
  [GeometricallyConnected (Z₀ ↘ pt K)] [IsSeparated (Z₀ ↘ pt K)] [QuasiCompact (Z₀ ↘ pt K)]
  [CompactSpace Z₀] in
private lemma move_mono [Finite K] {P : WeilSheaf K 2 Z₀} (hl : P.IsLisse)
    {A F : WeilSheaf K 2 X₀} (ha : A.IsLisse) (c : Eˣ)
    (e : (upperStar j).obj P ≅ (upperStar k).obj A)
    (f : F ⟶ (A.dual ha).constantTwist c) [Mono f] :
    ∃ m : (upperStar k).obj F ⟶ (upperStar j).obj ((P.dual hl).constantTwist c), Mono m := by
  obtain ⟨d₁⟩ := pull_dual j P hl _ (ha.upperStar k) e
  obtain ⟨d₂⟩ := pull_dual k A ha _ (ha.upperStar k) (Iso.refl _)
  obtain ⟨t⟩ := twist_iso (d₂ ≪≫ d₁.symm) c
  obtain ⟨a⟩ := pull_twist k (A.dual ha) c
  obtain ⟨b⟩ := pull_twist j (P.dual hl) c
  refine ⟨(upperStar k).map f ≫ a.hom ≫ t.hom ≫ b.inv, ?_⟩
  infer_instance

omit [GeometricallyConnected (Z₀ ↘ pt K)] [IsSeparated (Z₀ ↘ pt K)] in
open Classical in
private lemma compare_cross (hd : Dense (Set.range j.base))
    (s t : Z₀ ⟶ G) [s.IsOver (pt K)] [t.IsOver (pt K)] [Etale s]
    (a b : X₀ ⟶ G) [a.IsOver (pt K)] [b.IsOver (pt K)]
    (hu : j ≫ t = k ≫ a) (hv : j ≫ s = k ≫ b)
    (off : ∀ z, imagePt t z ≠ idPt) (x : Z₀.finitePoints)
    (hx : imagePt s x = idPt) (hx₁ : (Z₀ ↘ pt K).degreeOver x.val = 1)
    (P M : WeilSheaf K 2 G)
    (ht : P.IsMixedOfWeightsAtMost ι (-1)) (hp : Clean P) (hm₀ : Clean M)
    (hr : ∀ x, x ≠ idPt → P.finrankStalk x = 8)
    (hroot : (q : E)⁻¹ ^ 2 ∈ (M.stalk idPt).frobeniusEnd.charpoly.roots)
    {A F : WeilSheaf K 2 X₀} {R S : WeilSheaf K 2 G ⥤ WeilSheaf K 2 X₀}
    (ea : R.obj P = A) (eb : S.obj M = F)
    (ha : A.IsLisse)
    {c : Eˣ} (hc : (Nat.card K : ℝ) ^ ((-3 : ℝ) / 2) < ‖ι c‖)
    (f : F ⟶ (A.dual ha).constantTwist c) [Mono f]
    (hR : upperStar a = R)
    (hS : upperStar b = S) : False := by
  subst R S A F
  obtain ⟨e⟩ := pull_compare j k _ _ hu P
  obtain ⟨u⟩ := pull_compare j k _ _ hv M
  have hl := lisse_generic P hp hr t off
  have hi := boundary_inclusion j hd _ (clean_pull s _ hm₀) x u
  rw [roots_pull s x hx hx₁] at hi
  obtain ⟨m, hm⟩ := move_mono j k hl ha c e f
  have ht' := boundary_target ι j hd x hx₁ hl (ht.hasWeightsAtMost.upperStar t) hc m
  exact Multiset.count_eq_zero.mp ht' (Multiset.mem_of_le hi hroot)

end Comparison

open Classical in
private lemma cross_no_pairing
    (hw : w ≠ 0) (he : 4 * w ≠ 1) (P M : WeilSheaf K 2 G)
    (ht : P.IsMixedOfWeightsAtMost ι (-1)) (hp : Clean P) (hm₀ : Clean M)
    (hr : ∀ x, x ≠ idPt → P.finrankStalk x = 8)
    (hroot : (q : E)⁻¹ ^ 2 ∈ (M.stalk idPt).frobeniusEnd.charpoly.roots)
    {A F : WeilSheaf K 2 U}
    {R S : WeilSheaf K 2 G ⥤ WeilSheaf K 2 U}
    (ea : R.obj P = A) (eb : S.obj M = F)
    (er : upperStar (curveU w hw) = R) (es : upperStar (curveV w) = S)
    (ha : A.IsLisse)
    {c : Eˣ} (hc : (Nat.card K : ℝ) ^ ((-3 : ℝ) / 2) < ‖ι c‖)
    (f : F ⟶ (A.dual ha).constantTwist c)
    (hn : f ≠ 0) (hmono : ∀ {B : WeilSheaf K 2 U}, B.IsLisse →
      ∀ g : F ⟶ B, g ≠ 0 → Mono g) : False := by
  have := hmono (isLisse_constantTwist.mpr ha.dual) f hn
  have h₀ := curveP_ne w (Ring.two_ne_zero Fact.out)
  have := nonempty_polyOpen _ h₀
  have : IsNoetherian U := isNoetherian_of_locallyOfFiniteType (U ↘ pt K)
  let O : (U).Opens := ⊤
  have ho : Set.Nonempty (O : Set U) := Set.univ_nonempty
  obtain ⟨x, hx, hx₁⟩ := chart_point w he
  have : Nonempty Z := ⟨x.val⟩
  have : GeometricallyConnected (Z ↘ pt K) :=
    AffineSpace.geometricallyConnected_of_isOpenImmersion (W).ι
  have : IsNoetherian Z := isNoetherian_of_locallyOfFiniteType (Z ↘ pt K)
  let V := O ⊓ ((D).ι ⁻¹ᵁ (W))
  have : Nonempty V.toScheme := by
    have hd := (W).isOpen.dense (show Set.Nonempty (W : Set (affineLine K)) from
      ⟨x.val.val, x.val.property⟩)
    have hopen := (D).ι.isOpenEmbedding.isOpenMap _ O.isOpen
    obtain ⟨_, ⟨p, hp, rfl⟩, h⟩ := hd.inter_open_nonempty _ hopen (ho.image (D).ι.base)
    exact ⟨⟨p, hp, h⟩⟩
  let k := V.ι
  let j := IsOpenImmersion.lift (W).ι (k ≫ (D).ι) (by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨p, rfl⟩
    exact p.property.2)
  have h : j ≫ (W).ι = k ≫ (D).ι := IsOpenImmersion.lift_fac _ _ _
  have : j.IsOver (pt K) := ⟨by
    rw [← comp_over (W).ι (pt K), ← Category.assoc, h, comp_over]⟩
  have : IsOpenImmersion (j ≫ (W).ι) := by rw [h]; infer_instance
  have : IsOpenImmersion j := IsOpenImmersion.of_comp j (W).ι
  have hd := j.isOpenEmbedding.isOpen_range.dense (Set.range_nonempty _)
  obtain ⟨hu, hv⟩ := maps_agree w hw j k h
  have := Vmap_etale w hw
  exact compare_cross ι j k hd (Vmap w) (Umap w hw) (curveU w hw) (curveV w) hu hv
    (Umap_off w hw) x hx hx₁ P M ht hp hm₀ hr hroot ea eb ha hc f er es

variable {m n : ℕ}

private def bothTensor (m n : ℕ) (hw : w ≠ 0) (hl : (quadLeft ι w m n hw).IsLisse) :=
  (quadLeft ι w m n hw).tensorObj (crossRight ι w) hl

private lemma no_cross_map (hdeg : m + n = 2) (i : E →+* ℂ)
    [IrreducibleSpace (U ↘ pt K).geometricFiber]
    (hw : w ≠ 0) (he : 4 * w ≠ 1) (hq : q % 4 = 1)
    (ha : (quadLeft i w m n hw).IsLisse) (hw' : w ≠ 1)
    {c : Eˣ} (h : (Nat.card K : ℝ) ^ ((-3 : ℝ) / 2) < ‖i c‖)
    (f : crossRight i w ⟶ ((quadLeft i w m n hw).dual ha).constantTwist c)
    (hn : f ≠ 0) : False := by
  have ea : ∃ R : WeilSheaf K 2 G ⥤ WeilSheaf K 2 U,
      R.obj (quadSheaf (K := K) i m n) = quadLeft i w m n hw ∧ upperStar (curveU w hw) = R := by
    unfold quadLeft
    refine pull_eq _ _ ?_
    rfl
  obtain ⟨R, ea, er⟩ := ea
  have eb : ∃ S : WeilSheaf K 2 G ⥤ WeilSheaf K 2 U,
      S.obj (quadSheaf (K := K) i 1 1) = crossRight i w ∧ upperStar (curveV w) = S := by
    unfold crossRight
    refine pull_eq _ _ ?_
    rfl
  obtain ⟨S, eb, es⟩ := eb
  have hroot : (q : E)⁻¹ ^ 2 ∈
      ((quadSheaf (K := K) i 1 1).stalk idPt).frobeniusEnd.charpoly.roots := by
    rw [quadSheaf]
    exact cross_identity_root i hq
  exact cross_no_pairing i w hw he _ (quadSheaf (K := K) i 1 1) (quad_mixed i hdeg)
    (quad_clean i hq hdeg) (quad_clean i hq rfl) (quad_rank i hq hdeg)
    hroot
    ea eb er es ha h f hn (cross_mono i w hq hw hw')

/-- The coinvariant bound of weight $-3$ gives weight at most $-1$ after the Tate twist. -/
private lemma both_weight (hdeg : m + n = 2) (hq : q % 4 = 1) (hw : w ≠ 0) (he : 4 * w ≠ 1)
    (hw' : w ≠ 1) (ha : (quadLeft ι w m n hw).IsLisse) :
    ((bothTensor ι w m n hw ha).compactlySupportedCohomology 2).HasWeightsAtMost ι (Nat.card K)
      (-1) := by
  have hf := cross_lisse ι w hq hw
  have := nonempty_polyOpen _ (curveP_ne w (Ring.two_ne_zero Fact.out))
  have : GeometricallyIrreducible (U ↘ pt K) :=
    GeometricallyIrreducible.comp_of_isOpenImmersion (D).ι (affineLine K ↘ pt K)
  have := Scheme.Hom.irreducibleSpace_geometricFiber (U ↘ pt K)
  let F := bothTensor ι w m n hw ha
  have hl : F.IsLisse := ha.tensorObj hf
  have hg : (F.geometricCoinvariants hl).HasWeightsAtMost ι (Nat.card K) (-3) := by
    intro b hb
    by_contra! h
    obtain ⟨c, rfl, f, hn⟩ := pairing_of_eigen _ _ ha hf b hb
    exact no_cross_map w hdeg ι hw he hq ha hw' h f hn
  obtain ⟨e⟩ := F.nonempty_equiv_compactlySupportedCohomology_two hl
  apply FrobeniusModule.HasWeightsAtMost.of_equiv e
  convert hg.tateTwist Nat.card_pos (-1) using 1
  norm_num

open TameCurveBound

local notation "B" => Spec (CommRingCat.of K)

private lemma both_mixed (h : m + n = 2) (hw : w ≠ 0)
    (hl : (quadLeft ι w m n hw).IsLisse) :
    (bothTensor ι w m n hw hl).IsMixedOfWeightsAtMost ι (-2) := by
  rw [show (-2 : ℝ) = -1 + -1 by norm_num]
  have ha : (quadLeft ι w m n hw).IsMixedOfWeightsAtMost ι (-1) := by
    unfold quadLeft
    refine mixed_pull ι (curveU w hw) _ (quad_mixed ι h) ?_
    rfl
  have hb : (crossRight ι w).IsMixedOfWeightsAtMost ι (-1) := by
    have ht : (quadSheaf (K := K) ι 1 1).IsMixedOfWeightsAtMost ι (-1) :=
      quad_mixed ι (m := 1) (n := 1) rfl
    unfold crossRight
    refine mixed_pull ι (curveV w) _ ht ?_
    rfl
  exact ha.tensorObj hl hb

-- On the open curve each factor is the negative of its integer sum divided by q squared.
private lemma both_trace (hd : m + n = 2) (hw : w ≠ 0)
    (hl : (quadLeft ι w m n hw).IsLisse)
    (hq : Fintype.card K % 4 = 1) {r : ℕ} (hn : r ≠ 0) :
    altTrace (bothTensor ι w m n hw hl) r * ((Nat.card K : E) ^ r) ^ 4 =
      (bothSum n 1 (algebraMap K (L r) w) : E) := by
  classical
  let e := polyOpenPointsEquiv (curveP w) (L r)
  let a := algebraMap K (L r) w
  have hc : (Nat.card K : E) ^ r = Fintype.card (L r) := by
    rw [← Nat.card_eq_fintype_card, nat_card_galoisExtension K r hn, Nat.cast_pow]
  rw [hc, altTrace_pos _ hn, ← finsum_comp_equiv e.symm, finsum_eq_sum_of_fintype,
    sum_mul]
  change _ = (bothSum n 1 a : E)
  rw [bothSum, Int.cast_sum]
  refine sum_bij' (fun t _ => t.val) (fun t ht => ⟨t, (param_mem w t).mpr ht⟩)
    (fun t _ => (param_mem w t.val).mp t.property) (fun _ _ => mem_univ _)
    (fun _ _ => rfl) (fun _ _ => rfl) ?_
  intro t _
  let x := e.symm t
  obtain ⟨u, v, hu, hv, hu', hv'⟩ := at_interior (show a ≠ 0 by simp [a, hw])
    ((param_mem w t.val).mp t.property)
  have coords := curve_coords w hw x
  have he : lineValue (D) x = t.val := by
    rw [lineValue_eq]
    exact congrArg Subtype.val (e.apply_symm_apply t)
  dsimp only at coords
  rw [he] at coords
  have ev : gmPointsEquiv K _ ((curveV w).mapFieldPoints _ x) = v :=
    Units.ext (coords.2.trans hv.symm)
  have hu₂ : u.val * v.val = a * t.val ^ 2 := by
    rw [hu, hv, div_mul_cancel₀ _ (hv ▸ v.ne_zero)]
  have eu : gmPointsEquiv K _ ((curveU w hw).mapFieldPoints _ x) = u := by
    rw [ev] at coords
    exact Units.ext (mul_right_cancel₀ v.ne_zero (coords.1.trans hu₂.symm))
  have h₁ := quad_value ι hq hd hn ((curveU w hw).mapFieldPoints _ x) (by rwa [eu])
  have h₂ := quad_value ι hq (m := 1) (n := 1) rfl hn ((curveV w).mapFieldPoints _ x) (by rwa [ev])
  rw [eu] at h₁
  rw [ev] at h₂
  have h₃ : signedBlockSum 1 1 v.val 1 = signedInteger 1 v := by
    simpa using signed_units 1 v 1 one_ne_zero
  change (bothTensor ι w m n hw hl).traceFunction r x * _ =
    ((signedBlockSum n 1 (a * t.val ^ 2) (conicV a t.val) *
      signedBlockSum 1 1 (conicV a t.val) 1 : ℤ) : E)
  rw [bothTensor, traceFunction_tensorObj, quadLeft, crossRight, quadSheaf, quadSheaf,
    traceFunction_upperStar, traceFunction_upperStar,
    ← hv, ← hu₂, signed_units n u _ v.ne_zero, h₃, Int.cast_mul,
    ← neg_mul_neg (signedInteger n u : E), ← h₁, ← h₂]
  ring

open PreGaloisCategory Scheme.FiniteEtale

/-- Top cohomology is a quotient of an eight by eight tensor product, up to twist. -/
private lemma both_rank (hd : m + n = 2) (hw : w ≠ 0)
    (hl : (quadLeft ι w m n hw).IsLisse)
    (hr : (crossRight ι w).IsLisse) (hq : Fintype.card K % 4 = 1) :
    Module.finrank E ((bothTensor ι w m n hw hl).compactlySupportedCohomology 2).carrier ≤ 64 := by
  have := geometricallyConnected_polyOpen _ (curveP_ne w (Ring.two_ne_zero Fact.out))
  have := nonempty_polyOpen _ (curveP_ne w (Ring.two_ne_zero Fact.out))
  have : IsCurve (U ↘ B) :=
    { krullDim_le_one := by
        exact_mod_cast topologicalKrullDim_le_of_smoothOfRelativeDimension (U ↘ B) 1 }
  obtain ⟨s⟩ := (U ↘ B).nonempty_algebraicClosure_point
  obtain ⟨G₁, _, _⟩ := exists_isFundamentalGroup s
  let W₁ := WeilGroup.ofFundamentalGroup (U ↘ B) s G₁
  obtain ⟨e, hs, ht⟩ := W₁.exists_equivalence_isLisse_compactlySupportedCohomology_two 2
  let F := bothTensor ι w m n hw hl
  have hf : F.IsLisse := hl.tensorObj hr
  obtain ⟨x⟩ := W₁.nonempty_finitePoints
  obtain ⟨es, -⟩ := hs ⟨F, hf⟩ x
  obtain ⟨et, -⟩ := ht ⟨F, hf⟩
  have := Module.Finite.equiv es
  have h : Module.finrank E (F.compactlySupportedCohomology 2).carrier ≤
      Module.finrank E (F.stalk x).carrier := by
    rw [et.finrank_eq, es.finrank_eq]
    exact Submodule.finrank_quotient_le _
  refine h.trans ?_
  unfold F bothTensor
  rw [KatzMC.finrank_stalk_tensorObj, quadLeft, crossRight, finrank_stalk_upperStar,
    finrank_stalk_upperStar]
  exact Nat.mul_le_mul ((quad_rank ι hq hd _ (avoids_one w hw x).1).le)
    ((quad_rank ι hq rfl _ (avoids_one w hw x).2).le)

private lemma both_expansion (hd : m + n = 2) (hw : w ≠ 0)
    (hl : (quadLeft ι w m n hw).IsLisse)
    (hr : (crossRight ι w).IsLisse) (hq : Fintype.card K % 4 = 1) {r : ℕ} (hn : r ≠ 0) :
    let H := fun i => ((bothTensor ι w m n hw hl).compactlySupportedCohomology i).tateTwist
      (Nat.card K) (-4)
    (bothSum n 1 (algebraMap K (L r) w) : E) = LinearMap.trace E _ ((H 2).frobeniusEnd ^ r) -
      LinearMap.trace E _ ((H 1).frobeniusEnd ^ r) := by
  intro H
  have := geometricallyConnected_polyOpen _ (curveP_ne w (Ring.two_ne_zero Fact.out))
  have ht : (bothTensor ι w m n hw hl).IsLisse := hl.tensorObj hr
  rw [← both_trace ι w hd hw hl hq hn, altTrace,
    finsum_eq_sum_of_support_subset _ (s := {1, 2})]
  · have ha : (Nat.card K : E) ^ (-(-4 : ℤ)) ≠ 0 :=
      zpow_ne_zero _ (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
    unfold H FrobeniusModule.tateTwist
    rw [FrobeniusModule.trace_frobeniusEnd_pow_rescale _ ha,
      FrobeniusModule.trace_frobeniusEnd_pow_rescale _ ha, neg_neg,
      show (4 : ℤ) = (↑(4 : ℕ)) by rfl, zpow_natCast, pow_right_comm]
    norm_num [show (2 : ℤ).negOnePow = 1 by decide]
    ring
  intro i hi
  by_contra hn
  have := (bothTensor ι w m n hw hl).subsingleton_compactlySupportedCohomology_of_notMem ht hn
  exact hi (by simp only [LinearMap.trace_eq_zero_of_subsingleton, smul_zero])

private lemma both_model (hd : m + n = 2) (hw : w ≠ 0) (he : 4 * w ≠ 1)
    (hw' : w ≠ 1) (hq : q % 4 = 1) :
    ∃ (i : E →+* ℂ) (A T : FrobeniusModule.{1} E),
      A.HasWeightsAtMost i (Nat.card K) 7 ∧ T.HasWeightsAtMost i (Nat.card K) 7 ∧
      Module.finrank E T.carrier ≤ 64 ∧
      ∀ r : ℕ, r ≠ 0 → (bothSum n 1 (algebraMap K (L r) w) : E) =
        LinearMap.trace E _ (T.frobeniusEnd ^ r) - LinearMap.trace E _ (A.frobeniusEnd ^ r) := by
  obtain ⟨j⟩ := PadicAlgCl.nonempty_ringHom_complex 2
  have hl := quad_lisse j w hq hd hw
  have hr := cross_lisse j w hq hw
  have ht := both_weight j w hd hq hw he hw' hl
  let H := fun i => (bothTensor j w m n hw hl).compactlySupportedCohomology i
  have hm := (WeilComplex.isMixedOfWeightsAtMost_toComplex_iff _).mpr
    (both_mixed j w hd hw hl)
  have h₁ : (H 1).HasWeightsAtMost j (Nat.card K) (-1) := by
    have h := hm.hasWeightsAtMostOver_compactlySupportedCohomology 1
    norm_num at h
    exact h
  refine ⟨j, (H 1).tateTwist (Nat.card K) (-4), (H 2).tateTwist (Nat.card K) (-4), ?_, ?_,
    both_rank j w hd hw hl hr hq, fun _ hn =>
      both_expansion j w hd hw hl hr hq hn⟩
  · convert h₁.tateTwist Nat.card_pos (-4) using 1
    norm_num
  convert ht.tateTwist Nat.card_pos (-4) using 1
  norm_num

end Conic
end Geometry

section Estimate

open NecklaceSealing MellinMultConv FiniteField MellinModTwoEuler
attribute [local instance] extensionFintype extensionDecidableEq
local notation "E" => PadicAlgCl 2
local notation "q" => (Fintype.card K : ℝ)
local notation "χ" => fun x : K => (quadraticChar K x : ℝ)
variable [DecidableEq K] {m n : ℕ}

private lemma abs_both (hq : Fintype.card K % 4 = 1) (hdeg : m + n = 2)
    {w : K} (hw : w ≠ 0) (h₁ : w ≠ 1) (he : 4 * w ≠ 1) :
    |(bothSum n 1 w : ℝ)| ≤ 384 * q ^ 3 * Real.sqrt q := by
  have hk := Basic.ringChar_ne_two_of_card_mod_four hq
  have : Fact (ringChar K ≠ 2) := ⟨hk⟩
  obtain ⟨ι, A, B, ha, hb, hr, h⟩ := both_model w hdeg hw he h₁ hq
  obtain ⟨f, hf, h₀, hh⟩ := both_series n hk hw h₁ he
  have ht (M : FrobeniusModule.{1} E) := Series.trace M (R := ⊤) (fun _ _ => trivial)
  have eq := hf.eq_zero ((ht B).sub (ht A)) (fun n hn => (hh n hn).trans (h n hn))
  simp only [h₀, pow_zero, Module.End.one_eq_id, LinearMap.trace_id] at eq
  have heq : (Module.finrank E A.carrier : E) = Module.finrank E B.carrier + 256 := by
    linear_combination eq
  have heq' : Module.finrank E A.carrier = Module.finrank E B.carrier + 256 := by
    exact_mod_cast heq
  have hd : (Module.finrank E B.carrier : ℝ) + Module.finrank E A.carrier ≤ 384 := by
    exact_mod_cast (show Module.finrank E B.carrier + Module.finrank E A.carrier ≤ 384 by omega)
  have hx : (bothSum n 1 w : E) =
      LinearMap.trace E _ (B.frobeniusEnd ^ 1) - LinearMap.trace E _ (A.frobeniusEnd ^ 1) :=
    (congrArg (Int.cast : ℤ → E) (both_one n hk w).symm).trans (h 1 one_ne_zero)
  have ht := (norm_sub_le ..).trans (add_le_add
    (hb.norm_map_trace_frobeniusEnd_pow_le 1) (ha.norm_map_trace_frobeniusEnd_pow_le 1))
  rw [← map_sub, ← hx, map_intCast, ← add_mul, Nat.card_eq_fintype_card, pow_one,
    show (7 : ℝ) / 2 = (↑(3 : ℕ) : ℝ) + 1 / 2 by norm_num,
    Real.rpow_add (by positivity), Real.rpow_natCast, ← Real.sqrt_eq_rpow] at ht
  simpa [mul_assoc] using ht.trans (mul_le_mul_of_nonneg_right hd (by positivity))

local notation "k" => AppendixASheaf.mellinKernel K

private theorem both_interior (hq : Fintype.card K % 4 = 1) (hd : m + n = 2)
    {w : K} (hw : w ≠ 0) :
    (∑ t ∈ interior w, term (k hq m n) (k hq 1 1) w t) =
      (bothSum n 1 w : ℝ) / q ^ 4 := by
  rw [bothSum, Int.cast_sum, sum_div]
  refine sum_congr rfl fun t ht => ?_
  obtain ⟨u, v, hu, hv, hu', hv'⟩ := at_interior hw ht
  have he : u.val * v.val = w * t ^ 2 := by
    rw [hu, hv, div_mul_cancel₀ _ (hv ▸ v.ne_zero)]
  have e : signedBlockSum 1 1 v.val 1 = signedInteger 1 v := by
    simpa using signed_units 1 v 1 one_ne_zero
  rw [term, ← hu, ← hv, extendKernel_unit, extendKernel_unit, kernel_signed hq hd _ hu',
    kernel_signed hq (m := 1) (n := 1) rfl _ hv', ← he, signed_units n u _ v.ne_zero, e,
    Int.cast_mul]
  ring

private lemma both_error (hq : Fintype.card K % 4 = 1) (hd : m + n = 2)
    {w : K} (hw : w ≠ 0) :
    |conicMass (k hq m n) (k hq 1 1) w - χ w * ((bothSum n 1 w : ℝ) / q ^ 4)| ≤
      40 / Real.sqrt q := by
  let f := k hq m n
  let g := k hq 1 1
  let bad := fun t => ¬ (t ≠ (2 : K) ∧ 2 * w * t ≠ 1)
  let S := (conicDomain w).filter bad
  have h₂ := Ring.two_ne_zero (Basic.ringChar_ne_two_of_card_mod_four hq)
  have hc : S.card ≤ 2 := by
    have hs : S ⊆ {2, (2 * w)⁻¹} := by
      intro t ht
      have h := (mem_filter.mp ht).2
      by_cases e : t = 2
      · exact mem_insert.mpr (.inl e)
      have e' : 2 * w * t = 1 := Classical.byContradiction fun hn => h ⟨e, hn⟩
      exact mem_insert_of_mem (mem_singleton.mpr
        ((mul_eq_one_iff_inv_eq₀ (mul_ne_zero h₂ hw)).mp e').symm)
    exact (card_le_card hs).trans card_le_two
  have hb (t : K) (ht : t ∈ S) : |term f g w t| ≤ 20 / Real.sqrt q := by
    obtain ⟨ht, he⟩ := mem_filter.mp ht
    obtain ⟨ht₀, hv⟩ := (mem_filter.mp ht).2
    let v := Units.mk0 _ hv
    let u := Units.mk0 _ (div_ne_zero (mul_ne_zero hw (pow_ne_zero 2 ht₀)) hv)
    change |extendKernel f u.val * extendKernel g v.val| ≤ _
    rw [extendKernel_unit, extendKernel_unit, abs_mul]
    by_cases e : t = 2
    · have ev : v = 1 := by
        apply Units.ext
        change conicV w t = 1
        rw [e, conicV]
        ring
      rw [ev, mul_comm]
      exact (mul_le_mul (quad_id hq (m := 1) (n := 1) rfl)
        (Row5WitnessConicClosurePush.abs_entry (quad_norm hq hd) u) (abs_nonneg _)
        (by positivity)).trans_eq (by ring)
    have e' : 2 * w * t = 1 := Classical.byContradiction fun hn => he ⟨e, hn⟩
    have eu : u = 1 := by
      apply Units.ext
      change w * t ^ 2 / conicV w t = 1
      rw [div_eq_one_iff_eq hv, conicV, e', sub_self, zero_add]
    rw [eu]
    exact (mul_le_mul (quad_id hq hd)
      (Row5WitnessConicClosurePush.abs_entry (quad_norm hq (m := 1) (n := 1) rfl) v)
      (abs_nonneg _) (by positivity)).trans_eq (by ring)
  rw [conicMass_eq_correlation hq f g hw, ← mul_sub, abs_mul,
    Row5WitnessConicClosurePush.abs_char_unit hw,
    one_mul,
    ← both_interior hq hd hw]
  have es : conicCorrelation f g w = (∑ t ∈ interior w, term f g w t) +
      ∑ t ∈ S, term f g w t :=
    (sum_filter_add_sum_filter_not (conicDomain w) (fun t => t ≠ 2 ∧ 2 * w * t ≠ 1)
      (term f g w)).symm
  rw [es, add_sub_cancel_left]
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum hb).trans ?_)
  rw [sum_const, nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right (show (S.card : ℝ) ≤ 2 by exact_mod_cast hc)
    (by positivity : 0 ≤ 20 / Real.sqrt q)).trans_eq (by ring)

private lemma abs_cross (hq : Fintype.card K % 4 = 1) (hd : m + n = 2)
    {w : K} (hw : w ≠ 0) (h₁ : w ≠ 1) (he : 4 * w ≠ 1) :
    |conicMass (k hq m n) (k hq 1 1) w| ≤ 424 / Real.sqrt q := by
  have hi := abs_both hq hd hw h₁ he
  have hp : 0 < q := by positivity
  have hh := both_error hq hd hw
  have h' := (abs_sub_abs_le_abs_sub _ _).trans hh
  rw [sub_le_iff_le_add] at h'
  refine h'.trans ?_
  rw [abs_mul, Row5WitnessConicClosurePush.abs_char_unit hw,
    one_mul, abs_div, abs_of_nonneg (by positivity : 0 ≤ q ^ 4)]
  have hd := div_le_div_of_nonneg_right hi (by positivity : 0 ≤ q ^ 4)
  have e : 384 * q ^ 3 * Real.sqrt q / q ^ 4 = 384 / Real.sqrt q := by
    field_simp
    nlinarith [Real.sq_sqrt hp.le]
  rw [e] at hd
  exact (add_le_add le_rfl hd).trans_eq (by ring)

end Estimate

/-- Both indices have total degree two, with no axis restriction. -/
def AllQuadraticPair (a b c d : ℕ) : Prop := a + b = 2 ∧ c + d = 2

section Energy

variable [DecidableEq K] {a b c d : ℕ}
local notation "k" => AppendixASheaf.mellinKernel K
local notation "q" => (Fintype.card K : ℝ)

theorem abs_allConicMass (hq : Fintype.card K % 4 = 1) (h : AllQuadraticPair a b c d)
    {w : K} (hw : w ≠ 0) (h₁ : w ≠ 1) (he : 4 * w ≠ 1) :
    |conicMass (k hq a b) (k hq c d) w| ≤ 424 / Real.sqrt q := by
  by_cases ha : c = 0 ∨ d = 0
  · exact axis_right hq h.1 h.2 ha hw h₁ he
  obtain ⟨rfl, rfl⟩ : c = 1 ∧ d = 1 := by unfold AllQuadraticPair at h; omega
  exact abs_cross hq h.1 hw h₁ he

theorem sum_sq_allConicMass (hq : Fintype.card K % 4 = 1) (h : AllQuadraticPair a b c d) :
    ∑ w, conicMass (k hq a b) (k hq c d) w ^ 2 ≤ 428 ^ 2 := by
  refine (energy hq _ (abs_conicMass_le hq (quad_norm hq h.1) (quad_norm hq h.2))
    (fun _ => abs_allConicMass hq h)).trans ?_
  norm_num

theorem abs_openPathNormTrace_postWave63BWitnessPath (hq : Fintype.card K % 4 = 1) :
    |openPathNormTrace K hq postWave63BWitnessPath| ≤
      (192 + 1712 * Real.sqrt q) / (Fintype.card Kˣ : ℝ) := by
  have hn := quad_norm hq (m := 1) (n := 1) rfl
  have hh := abs_trace_three_reflections_inv hq hn hn hn
  have he := Real.sqrt_le_iff.mpr (And.intro (by norm_num : (0 : ℝ) ≤ 428)
    (sum_sq_allConicMass hq (a := 1) (b := 1) (c := 1) (d := 1) ⟨rfl, rfl⟩))
  rw [openPathNormTrace, abs_div, abs_of_pos card_units_real_pos]
  apply div_le_div_of_nonneg_right _ card_units_real_pos.le
  simp only [evalOpenPath, evalOpenLetter, evalDetLetter,
    Matrix.mul_one, Row5TwoPermMellinClosurePush.perm_j, mellinOp_eq_convMat_mellinKernel,
    ← Matrix.mul_assoc]
  exact hh.trans (by nlinarith [mul_le_mul_of_nonneg_left he (Real.sqrt_nonneg q)])

local notation "turnR" => Row5ThreeMellinClosurePush.orient

/-- The arbitrary first block only needs covariance and an operator norm bound. -/
theorem abs_trace_allPair (hq : Fintype.card K % 4 = 1) (hd : AllQuadraticPair a b c d)
    (i j l t : Bool) {X : Matrix Kˣ Kˣ ℝ} {A : ℝ} (hx : Cov (xor t i) false X)
    (ha : Quartet.matOpNormLe X A) :
    |(X * permTorusMat K (turnR i j) * mellinOp K hq a b *
      permTorusMat K (turnR j l) * mellinOp K hq c d *
      permTorusMat K (turnR l (!t))).trace| ≤ 476 * A * Real.sqrt q := by
  obtain ⟨f, ef, hf⟩ := straightBlock hq t i hx ha
  have h := abs_trace_three_reflections_inv hq hf (quad_norm hq hd.1) (quad_norm hq hd.2)
  have ho := Real.sqrt_le_iff.mpr (And.intro (by norm_num : (0 : ℝ) ≤ 428)
    (sum_sq_allConicMass hq hd))
  have ha' := ha.1
  have hs : 1 ≤ Real.sqrt q := Real.one_le_sqrt.mpr (by linarith [five_le_card hq])
  have hn := h.trans (show _ ≤ 476 * A * Real.sqrt q by
    nlinarith [mul_le_mul_of_nonneg_left ho (show 0 ≤ Real.sqrt q * A by positivity)])
  rw [← ef, ← mellinOp_eq_convMat_mellinKernel, ← mellinOp_eq_convMat_mellinKernel] at hn
  have ej : swapEnds K (!t) = permTorusMat K permRj * swapEnds K t := by
    cases t
    · simp [swapEnds, Row5PunctureAndRuleCombinatorics.permTorusMat_one]
    simp only [Bool.not_true, swapEnds, Bool.false_eq_true, ↓reduceIte,
      Row5PunctureAndRuleCombinatorics.permTorusMat_one]
    exact permJ_mul_permJ.symm
  simp only [orient_eq, ej, ← Matrix.mul_assoc]
  rw [Matrix.trace_mul_comm _ (swapEnds K t)]
  have expand (u : Bool) (m n : ℕ) (Y : Matrix Kˣ Kˣ ℝ) :
      swapEnds K u * (mellinOp K hq m n * (swapEnds K u * Y)) =
        mellinOp K hq m n * Y := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, fixMellin]
  simp only [Matrix.mul_assoc, expand]
  simpa only [Matrix.mul_assoc] using hn

end Energy

local notation "turnR" => Row5ThreeMellinClosurePush.orient

/-- After transporting the masks, the two quadratic blocks have matching signs at their
ends. The first block may have any degree and either dilation parity. -/
def IsAllQuadraticInvertedPair := RotClosure fun w =>
  ∃ (p r s z : OpenPath) (a b c d : ℕ) (i j l t u v x y : Bool),
    w = p ++ r ++ [.mellin a b] ++ s ++ [.mellin c d] ++ z ∧ AllQuadraticPair a b c d ∧
    FramedReflection i j u x r ∧ FramedReflection j l x y s ∧
    FramedReflection l (!t) y v z ∧
    ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] (hq : Fintype.card F % 4 = 1),
      Cov (xor t i) (xor v u) (evalOpenPath F hq p)

/-- A syntactic test for a pure first block and six flanking masks.
Check the transported bits at the middle two letters, then the two parities of the first block. -/
theorem allPair_of_masks {p : OpenPath} {a b c d : ℕ} (h : AllQuadraticPair a b c d)
    (i j l t : Bool) (A B C D E F : Bits) (hp : Pure p)
    (h₁ : after (moveBits i A) (moveBits j B) = before (moveBits j C) (moveBits l D))
    (h₂ : after (moveBits j C) (moveBits l D) = before (moveBits l E) (moveBits (!t) F))
    (hi : parity invBit p = xor t i)
    (hc : parity charBit p =
      xor (after (moveBits l E) (moveBits (!t) F)) (before (moveBits i A) (moveBits j B))) :
    IsAllQuadraticInvertedPair
      (p ++ maskedFlank A (some (turnR i j)) B ++ [.mellin a b] ++
       maskedFlank C (some (turnR j l)) D ++ [.mellin c d] ++
       maskedFlank E (some (turnR l (!t))) F) := by
  have hs := framed_maskedFlank j l C D
  rw [← h₁, h₂] at hs
  refine RotClosure.self ⟨p, _, _, _, a, b, c, d, i, j, l, t, _, _, _, _, rfl, h,
    framed_maskedFlank i j A B, hs, framed_maskedFlank l (!t) E F, ?_⟩
  intro K _ _ _ hK
  rw [← hi, ← hc]
  exact cov_path hK hp

/-- Without masks only the covariance of the first block remains to check. -/
theorem allPair_of_balanced {p : OpenPath} (i j l t : Bool) {a b c d : ℕ}
    (h : AllQuadraticPair a b c d)
    (hp : Row5ArbitraryDegreeMobiusClosurePush.Balanced (xor t i) p) :
    IsAllQuadraticInvertedPair (p ++ [markStep (turnR i j), .mellin a b,
      markStep (turnR j l), .mellin c d, markStep (turnR l (!t))]) := by
  refine RotClosure.self ⟨p, _, _, _, a, b, c, d, i, j, l, t, false, false, false, false,
    ?_, h, bareReflection i j, bareReflection j l, bareReflection l (!t), hp⟩
  simp

section Matrix

variable [DecidableEq K]
local notation "D" => fun u : Bool => maskMat K u false
local notation "q" => (Fintype.card K : ℝ)

private lemma dress_pair (hq : Fintype.card K % 4 = 1) {a b c d : ℕ}
    (h : AllQuadraticPair a b c d) (x y : Bool) :
    ∃ m n r s, AllQuadraticPair m n r s ∧
      D x * mellinOp K hq a b * D x = mellinOp K hq m n ∧
      D y * mellinOp K hq c d * D y = mellinOp K hq r s := by
  have e (i : Bool) (m n : ℕ) : D i * mellinOp K hq m n * D i =
      mellinOp K hq (if i then n else m) (if i then m else n) := by
    cases i
    · simp [Row5RuleAndCenterClosing.maskMat_false_false]
    exact d0_mellinOp_d0 hq m n
  refine ⟨_, _, _, _, ?_, e x a b, e y c d⟩
  unfold AllQuadraticPair at *
  split_ifs <;> omega

private lemma all_framed_bound (hq : Fintype.card K % 4 = 1)
    {p r s z : OpenPath} {a b c d : ℕ} {i j l t u v x y : Bool}
    (h : AllQuadraticPair a b c d) (hr : FramedReflection i j u x r)
    (hs : FramedReflection j l x y s) (hz : FramedReflection l (!t) y v z)
    (hp : Cov (xor t i) (xor v u) (evalOpenPath K hq p)) :
    |(evalOpenPath K hq (p ++ r ++ [.mellin a b] ++ s ++ [.mellin c d] ++ z)).trace| ≤
      476 * openPathNormBound p * Real.sqrt q := by
  obtain ⟨m, n, g, f, hd, ex, ey⟩ := dress_pair hq h x y
  obtain ⟨hc, hn⟩ := dressed_block hq _ u v hp
  have hb := abs_trace_allPair hq hd i j l t hc hn
  rw [← ex, ← ey] at hb
  simp only [evalOpenPath_append, hr K hq, hs K hq, hz K hq, evalOpenPath, evalOpenLetter,
    Matrix.mul_one, ← Matrix.mul_assoc]
  rw [Matrix.trace_mul_comm _ (D v)]
  simpa only [Matrix.mul_assoc] using hb

end Matrix

theorem openWordCancellationOn_allQuadraticInvertedPair :
    OpenWordCancellationOn IsAllQuadraticInvertedPair := by
  apply openWordCancellationOn_rotClosure
  refine ⟨476 * (5 / 4), 64, by norm_num, by norm_num, ?_⟩
  rintro w ⟨p, r, s, z, a, b, c, d, i, j, l, t, u, v, x, y, rfl, h, hr, hs, hz, hp⟩ F _ _ _ hF _
  have hb := all_framed_bound hF h hr hs hz (hp F hF)
  rw [openPathNormTrace, abs_div, abs_of_pos card_units_real_pos]
  refine (div_le_div_of_nonneg_right hb card_units_real_pos.le).trans ?_
  rw [card_units_real hF, mul_div_assoc]
  have hpos := (openPathNormBound_le p).1
  refine (mul_le_mul_of_nonneg_left (sqrt_div_card_sub_one_le hF) (by positivity)).trans ?_
  rw [← mul_div_assoc, mul_right_comm]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simp only [wordComplexity_append]
  exact (openPathNormBound_le p).2.trans (pow_le_pow_right₀ (by norm_num) (by omega))

/-- All choices of the first bidegree are allowed. -/
theorem allQuadraticTriple {a b c d : ℕ} (h : AllQuadraticPair a b c d) (m n : ℕ) :
    IsAllQuadraticInvertedPair [.mellin m n, markStep permRr, .mellin a b,
      markStep permRr, .mellin c d, markStep (permRr * permRj)] := by
  have hp : Row5ArbitraryDegreeMobiusClosurePush.Balanced false [.mellin m n] := by
    intro F _ _ _ hF
    exact cov_path hF (w := [.mellin m n]) (by simp [IsOddInvDilationLetter])
  simpa [Row5ThreeMellinClosurePush.orient] using
    allPair_of_balanced (p := [.mellin m n]) false false false false h hp

theorem witness_allPair : IsAllQuadraticInvertedPair postWave63BWitnessPath :=
  allQuadraticTriple (a := 1) (b := 1) (c := 1) (d := 1) ⟨rfl, rfl⟩ 1 1

theorem openWordCancellation_postWave63BWitnessPath :
    OpenWordCancellationOn (fun w => w = postWave63BWitnessPath) :=
  openWordCancellationOn_allQuadraticInvertedPair.mono
    (by rintro _ rfl; exact witness_allPair)

section Residual

open Row5CombinedWave60ResidualPush

theorem twistedPair_subset {w : OpenPath} (h : IsTwistedInvertedQuadraticPair w) :
    IsAllQuadraticInvertedPair w := by
  refine RotClosure.mono ?_ h
  rintro _ ⟨p, r, s, z, a, b, c, d, i, j, l, t, u, v, x, y, hw, hd, hr⟩
  exact ⟨p, r, s, z, a, b, c, d, i, j, l, t, u, v, x, y, hw, ⟨hd.1, hd.2.1⟩, hr⟩

def IsPostWave64BResidualMellinOnlyPath (w : OpenPath) : Prop :=
  IsPostWave63BResidualMellinOnlyPath w ∧ ¬ IsAllQuadraticInvertedPair w

theorem postWave63BWitnessPath_removed :
    ¬ IsPostWave64BResidualMellinOnlyPath postWave63BWitnessPath :=
  fun h => h.2 witness_allPair

theorem postWave64BResidual_iff {w : OpenPath} :
    IsPostWave64BResidualMellinOnlyPath w ↔
      IsPostWave61CombinedResidualMellinOnlyPath w ∧ ¬ IsAllQuadraticInvertedPair w := by
  rw [IsPostWave64BResidualMellinOnlyPath, postWave63BResidual_iff]
  exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, fun he => h.2 (twistedPair_subset he)⟩, h.2⟩⟩

theorem openWordCancellationOn_mellinOnly_of_postWave64BResidual
    (hmarg : Mellin.MellinMarginalStmt)
    (hres : OpenWordCancellationOn IsPostWave64BResidualMellinOnlyPath) :
    MellinOnlyOpenWordCancellationStmt := by
  apply openWordCancellationOn_mellinOnly_of_combinedResidual hmarg
  refine (openWordCancellationOn_or openWordCancellationOn_allQuadraticInvertedPair
    hres).mono fun w hw => ?_
  exact (em (IsAllQuadraticInvertedPair w)).imp_right fun hn =>
    postWave64BResidual_iff.mpr ⟨hw, hn⟩

theorem cliqueBound_c68634297_of_marginal_and_postWave64BResidual
    (hmarg : Mellin.MellinMarginalStmt)
    (hres : OpenWordCancellationOn IsPostWave64BResidualMellinOnlyPath) :
    paleyCliqueConst ≤ ((Real.sqrt (4 * (35330 / 100000 : ℝ) / 3) : ℝ) : EReal) ∧
      Real.sqrt (4 * (35330 / 100000 : ℝ) / 3) < (68634297 / 100000000 : ℝ) :=
  cliqueBound_c68634297_of_mellinOnly_openWord
    (openWordCancellationOn_mellinOnly_of_postWave64BResidual hmarg hres)

theorem row6_of_marginal_modelEdge_and_postWave64BResidual
    (hmarg : Mellin.MellinMarginalStmt)
    (hedge : Row6AmalgArithmeticBridge.Row6ModelEdgeStmt)
    (hres : OpenWordCancellationOn IsPostWave64BResidualMellinOnlyPath) :
    paleyCliqueConst < ((68030 / 100000 : ℝ) : EReal) :=
  paleyCliqueConst_lt_68030_of_mellinOnly_openWord_and_modelEdge
    (openWordCancellationOn_mellinOnly_of_postWave64BResidual hmarg hres) hedge

theorem postWave64BResidual_frozen_statement (hmarg : Mellin.MellinMarginalStmt)
    (hres : OpenWordCancellationOn IsPostWave64BResidualMellinOnlyPath) :
    frozenStatement (cliqueBound_c68634297_of_marginal_and_postWave64BResidual hmarg hres) =
    (paleyCliqueConst ≤ ((Real.sqrt (4 * (35330 / 100000 : ℝ) / 3) : ℝ) : EReal) ∧
      Real.sqrt (4 * (35330 / 100000 : ℝ) / 3) < (68634297 / 100000000 : ℝ)) := rfl

theorem postWave64BResidual_row6_frozen_statement (hmarg : Mellin.MellinMarginalStmt)
    (hedge : Row6AmalgArithmeticBridge.Row6ModelEdgeStmt)
    (hres : OpenWordCancellationOn IsPostWave64BResidualMellinOnlyPath) :
    frozenStatement (row6_of_marginal_modelEdge_and_postWave64BResidual hmarg hedge hres) =
      (paleyCliqueConst < ((68030 / 100000 : ℝ) : EReal)) := rfl

end Residual

/-! ## The cubic witness

Over the field of five elements, multiply the $(2,0)$ and $(0,1)$ matrices.
Clearing denominators gives an integer table with row sum 126.
The resulting row sums exclude the cuts through one or two moving permutations.
-/

section Witness

open Row5KloostermanHyperbolaClosurePush

open Row5EvenInversionAndPureCovariantClosure (net net_square net_square_rot)
open Row5MaskedMobiusBlocksClosurePush

private abbrev cubic := OpenLetter.mellin 2 1

/-- All three blocks now have degree three. -/
abbrev postWave64BWitnessPath : OpenPath :=
  [.mellin 2 1, .det (.perm permRr), .mellin 2 1, .det (.perm permRr),
    .mellin 2 1, .det (.perm (permRr * permRj))]

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
local notation "U" => (ZMod 5)ˣ
private abbrev cubicOp := mellinOp (ZMod 5) five 2 1

private def cubicTab (x y : U) : ℤ :=
  if x = y then 16 else if x.val = -y.val then 58 else 26

private def cubicSum (x y : U) : ℤ :=
  ∑ z, Row5KloostermanHyperbolaClosurePush.tab x z *
    (quadraticChar (ZMod 5) (y * z⁻¹ : U).val * integ z y)

set_option maxHeartbeats 1800000 in
-- Reduce the two convolutions at all sixteen pairs of units modulo five.
private lemma cubic_table : ∀ x y, cubicSum x y = cubicTab x y := by decide

private lemma cubic_value (x y : U) : cubicOp x y = (cubicTab x y : ℝ) / 125 := by
  have h (u v : U) : convMat legendreKer u v = (integ u v : ℝ) / 5 := by
    simp only [convMat, Matrix.of_apply, legendreKer, ZMod.card, integ, Int.cast_mul]
    push_cast
    ring
  have h' (u v : U) : convMat quadKer u v =
      (quadraticChar (ZMod 5) (v * u⁻¹ : U).val : ℝ) * ((integ u v : ℝ) / 5) := by
    rw [← h]
    rfl
  have he : cubicOp = mellinOp (ZMod 5) five 2 0 * mellinOp (ZMod 5) five 0 1 := by
    have h := product_sum five (2, 0) (0, 1)
    rw [show Row5MellinCommutationCollapsePush.degrees (2, 0) (0, 1) = {(2, 1)}
      by decide, sum_singleton] at h
    exact h.symm
  rw [he, mellinOp_zero_one_eq,
    Matrix.mul_apply, ← cubic_table, cubicSum, Int.cast_sum, sum_div]
  refine sum_congr rfl fun z _ => ?_
  have h₀ : mellinOp (ZMod 5) five 2 0 x z = (small x z : ℝ) / 25 :=
    Row5KloostermanHyperbolaClosurePush.value x z
  rw [h₀, smallTab, h', Int.cast_mul, Int.cast_mul]
  ring

private lemma cubic_rows (x : U) : rows cubicOp x = 126 / 125 := by
  have h : ∀ a : U, ∑ b, cubicTab a b = 126 := by decide
  unfold Row5ArbitraryDegreeMobiusClosurePush.rows
  simp only [cubic_value, ← sum_div, ← Int.cast_sum, h, Int.cast_ofNat]

private def cubicTest (π : Equiv.Perm (Fin 3)) (x : U) : ℤ :=
  ∑ y, cubicTab x y * (∑ z, intRow π y z * (126 - cubicTab z 1))

set_option maxHeartbeats 1200000 in
-- Compare the two row sums after clearing denominators.
private theorem cubicTest_ne :
    cubicTest permRr two ≠ cubicTest permRr 1 ∧
      cubicTest cycleP two ≠ cubicTest cycleP 1 := by
  decide

private theorem cubicPair {π : Equiv.Perm (Fin 3)} (h : π = permRr ∨ π = cycleP)
    (x : U) : rows (cubicOp * (permTorusMat (ZMod 5) π * cubicOp)) x =
      (126 - (cubicTab x 1 : ℝ)) * 126 / 15625 := by
  have a (y : U) : rows (permTorusMat (ZMod 5) π * cubicOp) y =
      (if y = 1 then 0 else 1) * (126 / 125) := by
    rw [prod]
    simp_rw [cubic_rows, ← sum_mul]
    congr 1
    rcases h with rfl | rfl
    · exact rowsR y
    rw [cycleP, Row5TwoPermMellinClosurePush.perm_j]
    simp only [mul_permRj_apply]
    exact (Equiv.sum_comp (Equiv.inv U) _).trans (rowsR y)
  rw [prod]
  simp_rw [a, ← mul_assoc, ← sum_mul]
  have z (y : U) : cubicOp x y * (if y = 1 then 0 else 1) =
      cubicOp x y - (if y = 1 then cubicOp x y else 0) := by split <;> simp
  simp_rw [z, sum_sub_distrib, sum_ite_eq', ite_eq_left (mem_univ _)]
  rw [← Row5ArbitraryDegreeMobiusClosurePush.rows, cubic_rows, cubic_value]
  ring

private theorem cubicTriple {π σ : Equiv.Perm (Fin 3)} (h : π = permRr ∨ π = cycleP)
    (k : σ = permRr ∨ σ = cycleP) (x : U) :
    rows (cubicOp * (permTorusMat (ZMod 5) π * (cubicOp * (permTorusMat (ZMod 5) σ * cubicOp)))) x =
      (cubicTest π x : ℝ) * 126 / 1953125 := by
  rw [prod]
  simp only [prod, cubicPair k, rowVal h, cubic_value, cubicTest, Int.cast_sum,
    Int.cast_mul, Int.cast_sub, Int.cast_ofNat, sum_mul, sum_div, mul_sum]
  refine sum_congr rfl fun y _ => sum_congr rfl fun z _ => ?_
  ring

private theorem shortBadCubic {π : Equiv.Perm (Fin 3)} (h : π = permRr ∨ π = cycleP)
    (i : Bool) : ¬ Row5ArbitraryDegreeMobiusClosurePush.Balanced i [cubic, pp π, cubic] := by
  apply notBal
  simp only [evalOpenPath, evalOpenLetter, evalDetLetter, Matrix.mul_one]
  rw [cubicPair h, cubicPair h, show cubicTab two 1 = 26 by decide,
    show cubicTab 1 1 = 16 by decide]
  norm_num

private theorem longBadCubic {π σ : Equiv.Perm (Fin 3)} (h : π = permRr ∨ π = cycleP)
    (k : σ = permRr ∨ σ = cycleP) (i : Bool) :
    ¬ Row5ArbitraryDegreeMobiusClosurePush.Balanced i [cubic, pp π, cubic, pp σ, cubic] := by
  apply notBal
  simp only [evalOpenPath, evalOpenLetter, evalDetLetter, Matrix.mul_one]
  rw [cubicTriple h k, cubicTriple h k]
  have e : cubicTest π two ≠ cubicTest π 1 := by
    rcases h with rfl | rfl
    · exact cubicTest_ne.1
    exact cubicTest_ne.2
  intro he
  exact e (Int.cast_injective (α := ℝ) (by linarith))

private theorem witnessRotCubic {π : Equiv.Perm (Fin 3)} {w : OpenPath}
    (h : List.IsRotated postWave64BWitnessPath (pp π :: w)) :
    ∃ σ τ, (σ = permRr ∨ σ = cycleP) ∧ (τ = permRr ∨ τ = cycleP) ∧
      w = [cubic, pp σ, cubic, pp τ, cubic] := by
  rw [List.isRotated_iff_mem_map_range] at h
  obtain ⟨n, hn, e⟩ := List.mem_map.mp h
  have hn' : n < 7 := List.mem_range.mp hn
  interval_cases n <;> revert e <;>
    simp only [postWave64BWitnessPath, pp, List.rotate_cons_succ, List.cons_append,
      List.nil_append, List.rotate_zero, List.cons.injEq, OpenLetter.det.injEq,
      DetLetter.perm.injEq, and_imp, reduceCtorEq, false_implies]
  · rintro rfl rfl
    exact ⟨permRr, cycleP, .inl rfl, .inr rfl, rfl⟩
  · rintro rfl rfl
    exact ⟨cycleP, permRr, .inr rfl, .inl rfl, rfl⟩
  · rintro rfl rfl
    exact ⟨permRr, permRr, .inl rfl, .inl rfl, rfl⟩

private theorem oneBadCubic {π : Equiv.Perm (Fin 3)} {p r : OpenPath} {i j : Bool}
    (hp : Row5ArbitraryDegreeMobiusClosurePush.Balanced i p)
    (hr : Row5ArbitraryDegreeMobiusClosurePush.Balanced j r)
    (h : List.IsRotated postWave64BWitnessPath (pp π :: (p ++ r))) : False := by
  obtain ⟨σ, τ, hs, ht, he⟩ := witnessRotCubic h
  apply longBadCubic hs ht (xor i j)
  rw [← he]
  intro K _ _ _ hq
  rw [evalOpenPath_append]
  exact (hp K hq).mul (hr K hq)

private theorem splitFiveCubic {p r : OpenPath} {π σ τ : Equiv.Perm (Fin 3)}
    (h : r ++ pp π :: p = [cubic, pp σ, cubic, pp τ, cubic]) :
    r = [cubic, pp σ, cubic] ∨ p = [cubic, pp τ, cubic] := by
  rcases r with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | ⟨u, v⟩⟩⟩⟩⟩⟩ <;>
    revert h <;> simp [cubic, pp]
  grind

private theorem noCutCubic {π σ : Option (Equiv.Perm (Fin 3))} {p r : OpenPath} {i j : Bool}
    (hp : Row5ArbitraryDegreeMobiusClosurePush.Balanced i p)
    (hr : Row5ArbitraryDegreeMobiusClosurePush.Balanced j r)
    (rot : List.IsRotated postWave64BWitnessPath (p ++ flank π ++ (r ++ flank σ))) :
    π = none ∧ σ = none := by
  cases π with
  | none =>
    cases σ with
    | none => exact ⟨rfl, rfl⟩
    | some σ =>
      simp only [flank, Option.toList_none, List.map_nil, List.append_nil] at rot
      rw [← List.append_assoc] at rot
      exact (oneBadCubic (π := σ) hp hr (rot.trans List.isRotated_append)).elim
  | some π =>
    rw [List.append_assoc] at rot
    have h := rot.trans List.isRotated_append
    exfalso
    cases σ with
    | none =>
      apply oneBadCubic (π := π) hr hp
      simpa [flank, pp] using h
    | some σ =>
      have a : List.IsRotated postWave64BWitnessPath (pp π :: (r ++ pp σ :: p)) := by
        simpa [flank, pp] using h
      obtain ⟨ρ, τ, hs, ht, he⟩ := witnessRotCubic a
      rcases splitFiveCubic he with rfl | rfl
      · exact shortBadCubic hs j hr
      exact shortBadCubic ht i hp

private theorem excludeSixCubic {r : OpenPath} (hj : .det (.perm permRr) ∈ r)
    (hc : countMellin r ≠ 1) (hi : OpenLetter.mellin 2 1 ∈ r.tail.dropLast)
    (hm : ∃ s ∈ r.dropLast.dropLast, ¬ dilationLetter s)
    (h₁ : r.tail ∉ collapsingGaps) (h₂ : r.tail.dropLast ∉ collapsingGaps)
    (ht : openConfCount r.tail ≠ 1) (hd : openConfCount r.tail.dropLast ≠ 1)
    (hl : r.length = 6) : Excluded r := by
  obtain ⟨s, hs, hn⟩ := hm
  refine excluded_of_core (not_closed_marginal_of hj (not_singleGapShape_of_countMellin hc)
    (not_singleGapShape_of_countMellin hc) (not_dilationPermShape_of_mem hn hs) ?_ ?_)
    h₁ h₂ (.inr ht) (.inl (.inr hd))
  · rintro ⟨a, b, c, d, g, _, _, rfl⟩
    simp at hi
  · rintro ⟨a, b, c, d, e, rfl⟩
    simp at hl

private theorem interiorCubic {r : OpenPath} (h : OpenLetter.mellin 2 1 ∈ r.tail.dropLast) :
    ¬ MellinGapShape IsTwoUShiftedGap r ∧ ¬ MellinGapShape IsPushedGap r := by
  have aux (G : OpenPath → Prop) (hg : ∀ g, G g → ∃ l : List DetLetter, g = l.map .det) :
      ¬ MellinGapShape G r := by
    rintro ⟨g, he, hw⟩
    obtain ⟨l, rfl⟩ := hg g he
    rcases hw with ⟨a, b, rfl⟩ | ⟨a, b, c, d, rfl⟩
    · have ht := List.mem_of_mem_dropLast h
      simp at ht
    · simp at h
  constructor
  · apply aux
    intro g hg
    rcases hg with ⟨l, s, _, _, _, he | he⟩ | ⟨l, s, _, _, _, he | he⟩ |
      ⟨l, s, i, e, _, _, _, he⟩ <;> exact ⟨_, he⟩
  · exact aux _ fun _ ⟨g, _, he, _⟩ => ⟨g, he⟩

private theorem postWave64BWitnessPath_prior :
    IsMellinOnlyPath postWave64BWitnessPath ∧ AdmissibleOpenPath postWave64BWitnessPath ∧
      IsPostWave55ResidualMellinOnlyPath postWave64BWitnessPath := by
  have hm : IsMellinOnlyPath postWave64BWitnessPath := fun s hs d h => by subst h; simp at hs
  have ha : AdmissibleOpenPath postWave64BWitnessPath := by
    refine ⟨⟨_, List.mem_cons_self, rfl⟩, ?_⟩
    simp only [AdmissibleFrom, isOutsidePairStabGap, inPairStabGap, List.nil_append]
    decide
  have hx : ∀ x y : OpenPath, postWave64BWitnessPath = x ++ y → Excluded (y ++ x) := by
    intro x y e
    by_contra hn
    rcases rotClosure_six (P := fun r => ¬ Excluded r) ⟨x, y, e, hn⟩ with
       h | h | h | h | h | h <;>
      apply h <;> refine excludeSixCubic (by simp) (by decide) (by simp) ?_
        (by simp [collapsingGaps, witnessGap, gapPath])
        (by simp [collapsingGaps, witnessGap, gapPath]) (by decide) (by decide) rfl <;>
      simp [dilationLetter]
  have hn : net postWave64BWitnessPath ^ 2 ≠ 1 := by decide
  refine ⟨hm, ha, ⟨isPostSingleUResidual_of hm ha (.inr (by decide)) hx, ?_⟩, ?_⟩
  · intro h
    rcases rotClosure_six h with h | h | h | h | h | h <;>
      exact not_twoUCollapseShape_of_blocks (by decide) h
  rintro (hs | h | h | h | hs)
  · rcases rotClosure_six hs with h | h | h | h | h | h <;>
      exact (interiorCubic (by simp)).1 h
  · exact hn (net_square (.inl h))
  · exact hn (net_square (.inr h))
  · have h' := h.1.1 (.det (.perm permRr)) (by simp)
    exact absurd h' (by change ¬ (permRr = 1 ∨ permRr = permRj); decide)
  · rcases rotClosure_six hs with h | h | h | h | h | h <;>
      exact (interiorCubic (by simp)).2 h

private theorem noSlideSixCubic {x y : OpenPath} (e : postWave64BWitnessPath = x ++ y)
    {s : OpenLetter} (hs : s ∈ y ++ x) : ¬ SlideLetter s := by
  have hm : s ∈ postWave64BWitnessPath := by
    rw [e, List.mem_append, or_comm]
    exact List.mem_append.mp hs
  simp only [postWave64BWitnessPath, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [SlideLetter, BridgeLetter, show permRr ≠ permRj by decide,
      show permRr ≠ 1 by decide, show permRr * permRj ≠ permRj by decide,
      show permRr * permRj ≠ 1 by decide]

private theorem postWave64BWitnessPath_postWave58 :
    IsMellinOnlyPath postWave64BWitnessPath ∧ AdmissibleOpenPath postWave64BWitnessPath ∧
      IsPostWave58ResidualMellinOnlyPath postWave64BWitnessPath := by
  obtain ⟨hm, ha, hr⟩ := postWave64BWitnessPath_prior
  refine ⟨hm, ha, ⟨⟨hr, ?_⟩, ?_, ?_⟩, ?_⟩
  · rintro ⟨x, y, e, h⟩
    obtain ⟨p, s, v, he, hs⟩ := first_two h
    exact noSlideSixCubic e (by rw [he]; simp : s ∈ y ++ x) (.inr hs)
  · rintro ⟨x, y, e, p, i, rev, b, he, _⟩
    have hd : OpenLetter.det (.mask false true) ∈ postWave64BWitnessPath := by
      rw [e, List.mem_append, or_comm, ← List.mem_append, he]
      cases rev <;> simp [tailBlock]
    simp [postWave64BWitnessPath] at hd
  · rintro ⟨x, y, e, p, r, g, u, he, hn, hg, _⟩
    obtain ⟨s, hs⟩ := List.exists_mem_of_ne_nil g hn
    exact noSlideSixCubic e (by rw [he]; simp [hs] : s ∈ y ++ x) (hg s hs)
  · rintro ⟨x, y, e, p, i, b, π, σ, he, _⟩
    have hd : letter (axis b) ∈ postWave64BWitnessPath := by
      rw [e, List.mem_append, or_comm, ← List.mem_append, he]
      simp [Row5TwoPermMellinClosurePush.cut]
    cases b <;> simp [postWave64BWitnessPath, letter, axis] at hd

private theorem postWave64BWitnessPath_survives_59 :
    IsMellinOnlyPath postWave64BWitnessPath ∧ AdmissibleOpenPath postWave64BWitnessPath ∧
      IsPostWave59ResidualMellinOnlyPath postWave64BWitnessPath := by
  obtain ⟨hm, ha, hw⟩ := postWave64BWitnessPath_postWave58
  refine ⟨hm, ha, ⟨⟨hw, ?_⟩, ?_⟩, ?_⟩
  · rintro ⟨x, y, e, p, r, i, j, π, σ, eq, hp, hr, h⟩
    obtain ⟨rfl, rfl⟩ := noCutCubic (π := π) (σ := σ) hp hr (by
      rw [e, ← eq]
      exact List.isRotated_append)
    have hh := h.imp_right And.left
    cases i <;> cases j <;> revert hh <;>
      unfold IsDegFreeMobiusPair IsInverseMovingPair Moving <;> decide
  · rintro ⟨x, y, e, p, i, π, σ, a, l, b, c, f, he, _⟩
    have hd : letter (axis b) ∈ postWave64BWitnessPath := by
      rw [e, List.mem_append, or_comm, ← List.mem_append, he]
      simp [maskedCut]
    cases b <;> simp [postWave64BWitnessPath, letter, axis] at hd
  · rintro ⟨x, y, e, p, r, i, j, π, σ, eq, hp, hr, h, _⟩
    obtain ⟨rfl, rfl⟩ := noCutCubic (π := π) (σ := σ) hp hr (by
      rw [e, ← eq]
      exact List.isRotated_append)
    exact h.elim (fun h => h.1 rfl) (fun h => h.1 rfl)

private theorem postWave64BWitnessPath_survives_59I :
    IsMellinOnlyPath postWave64BWitnessPath ∧ AdmissibleOpenPath postWave64BWitnessPath ∧
      IsPostWave59IResidualMellinOnlyPath postWave64BWitnessPath := by
  obtain ⟨hm, ha, hw⟩ := postWave64BWitnessPath_survives_59
  refine ⟨hm, ha, hw, ?_⟩
  rintro ⟨x, y, e, ⟨a, b, h⟩, _⟩
  have he : OpenLetter.det (.mask a b) ∈ postWave64BWitnessPath := by
    rw [e, List.mem_append, or_comm, ← List.mem_append]
    exact h
  simp [postWave64BWitnessPath] at he

private theorem postWave64BWitnessPath_survives_60I :
    IsMellinOnlyPath postWave64BWitnessPath ∧ AdmissibleOpenPath postWave64BWitnessPath ∧
      IsPostWave60IResidualMellinOnlyPath postWave64BWitnessPath := by
  obtain ⟨hm, ha, hw⟩ := postWave64BWitnessPath_survives_59I
  refine ⟨hm, ha, hw, ?_⟩
  rintro ⟨x, y, e, p, r, i, j, π, σ, a, b, c, d, eq, hp, hr, mov, pair⟩
  have no (u v : Bool) : OpenLetter.det (.mask u v) ∉
      p ++ maskedFlank a π b ++ (r ++ maskedFlank c σ d) := by
    rw [← eq, List.mem_append, or_comm, ← List.mem_append, ← e]
    simp [postWave64BWitnessPath]
  simp only [maskedFlank, List.mem_append, not_or] at no
  have empty (z : Bits) (h : OpenLetter.det (.mask z.1 z.2) ∉ optMask z.1 z.2) :
      optMask z.1 z.2 = [] := by
    unfold optMask at h ⊢
    split
    · rename_i he
      rw [ite_eq_left he] at h
      exact (h List.mem_cons_self).elim
    rfl
  apply hw.1.2
  refine ⟨x, y, e, p, r, i, j, π, σ, ?_, hp, hr, mov, pair⟩
  simpa only [maskedFlank, empty a (no a.1 a.2).1.2.1.1, empty b (no b.1 b.2).1.2.2,
    empty c (no c.1 c.2).2.2.1.1, empty d (no d.1 d.2).2.2.2, List.nil_append,
    List.append_nil] using eq

private theorem middleSplitCubic {r s p : OpenPath} {a b c d : Mark}
    (hd : d = permRr ∨ d = cycleP) (hs : Pure s)
    (he : r ++ markStep a :: (s ++ markStep b :: p) =
      [cubic, markStep c, cubic, markStep d, cubic]) : r = [cubic] ∧ s = [cubic] ∧ p = [cubic] := by
  have hl := congrArg List.length he
  simp only [List.length_append, List.length_cons, List.length_nil] at hl
  rcases r with _ | ⟨x, _ | ⟨y, _ | ⟨z, _ | ⟨t, l⟩⟩⟩⟩
  · simp [cubic, markStep] at he
  · rcases s with _ | ⟨y, _ | ⟨z, l⟩⟩
    · simp [cubic, markStep] at he
    · simp only [List.cons_append, List.nil_append, List.cons.injEq] at he
      exact ⟨by rw [he.1], by rw [he.2.2.1], he.2.2.2.2⟩
    · simp only [List.cons_append, List.nil_append, List.cons.injEq] at he
      have h := hs z (by simp)
      rw [he.2.2.2.1] at h
      change d = 1 ∨ d = permRj at h
      rcases hd with rfl | rfl <;> exact absurd h (by decide)
  · simp [cubic, markStep] at he
  · cases s with
    | nil => simp [cubic, markStep] at he
    | cons => simp only [List.length_cons, List.length_nil] at hl; omega
  · simp only [List.length_cons] at hl
    omega

private lemma cubicParity {i : Bool}
    (h : Row5ArbitraryDegreeMobiusClosurePush.Balanced i [cubic]) : i = false := by
  cases i
  · rfl
  have e := h (ZMod 5) five 1 1 two
  simp only [evalOpenPath, evalOpenLetter, scale, twist, ite_true,
    Bool.false_eq_true, ite_false, one_mul, mul_one] at e
  change cubicOp _ _ = cubicOp _ _ at e
  rw [cubic_value, cubic_value] at e
  have hi : two⁻¹ = -two := inv_eq_of_mul_eq_one_right (by decide)
  rw [hi, show cubicTab two (-two) = 58 by decide, show cubicTab 1 1 = 16 by decide] at e
  norm_num at e

private abbrev turnD := Row5ThreeMellinClosurePush.orient

private theorem postWave64BWitnessPath_survives_60 :
    IsMellinOnlyPath postWave64BWitnessPath ∧ AdmissibleOpenPath postWave64BWitnessPath ∧
      IsPostWave60ResidualMellinOnlyPath postWave64BWitnessPath := by
  obtain ⟨hm, ha, hw⟩ := postWave64BWitnessPath_survives_59I
  refine ⟨hm, ha, hw, ?_⟩
  rintro ⟨x, y, e, p, r, s, i, j, k, l, a, b, he, hp, hr, hs, hi, -⟩
  have rot : List.IsRotated postWave64BWitnessPath (markStep (turnD i j) ::
      (r ++ markStep (turnD k l) :: (s ++ markStep (turnD a b) :: p))) := by
    rw [e]
    refine List.isRotated_append.trans ?_
    rw [he]
    simpa using (List.isRotated_append (l := p)
      (l' := [markStep (turnD i j)] ++ r ++
        [markStep (turnD k l)] ++ s ++ [markStep (turnD a b)]))
  obtain ⟨σ, τ, _, hd, h⟩ := witnessRotCubic rot
  obtain ⟨rfl, rfl, rfl⟩ := middleSplitCubic hd hs h
  have ha : l = a := by
    change false = xor l a at hi
    cases l <;> cases a <;> first | rfl | contradiction
  subst a
  have hp' := cubicParity hp
  have hr' := cubicParity hr
  apply (by decide : net postWave64BWitnessPath ^ 2 ≠ 1)
  rw [e]
  apply net_square_rot
  rw [he]
  change (turnD i j * turnD k l * turnD l b) ^ 2 = 1
  exact (by decide : ∀ i j k l b : Bool, xor b i = false → xor j k = false →
    (turnD i j * turnD k l * turnD l b) ^ 2 = 1) i j k l b hp' hr'

theorem postWave64BWitnessPath_survives :
    IsMellinOnlyPath postWave64BWitnessPath ∧ AdmissibleOpenPath postWave64BWitnessPath ∧
      IsPostWave64BResidualMellinOnlyPath postWave64BWitnessPath := by
  obtain ⟨hm, ha, hw⟩ := postWave64BWitnessPath_survives_60I
  refine ⟨hm, ha, postWave64BResidual_iff.mpr ⟨⟨hw, postWave64BWitnessPath_survives_60.2.2,
    hw.2, ?_⟩, ?_⟩⟩
  · rintro ⟨x, y, he, p, r, s, a, b, c, d, e, f, eq, hp, hr, hs, -⟩
    let z := markStep (permRr * permRj)
    have hn {l : OpenPath} (hl : Pure l) : z ∉ l := by
      intro h
      have hh : permRr * permRj = 1 ∨ permRr * permRj = permRj := hl z h
      exact absurd hh (by decide)
    have hb (u v : Bits) : z ∉ maskedFlank u (some permRr) v := by
      have h (i j : Bool) : z ∉ Row5MaskedMobiusBlocksClosurePush.optMask i j := by
        unfold Row5MaskedMobiusBlocksClosurePush.optMask
        split <;> simp [z, markStep]
      simp only [maskedFlank, List.mem_append, not_or]
      have he' : permRr * permRj ≠ permRr := by decide
      exact ⟨⟨h _ _, by simp [z, markStep, flank, he']⟩, h _ _⟩
    have hz : z ∈ postWave64BWitnessPath := by simp [postWave64BWitnessPath, z]
    rw [he, List.mem_append, or_comm, ← List.mem_append, eq] at hz
    simp only [List.mem_append, hn hp, hn hr, hn hs, hb, or_self] at hz
  rintro ⟨x, y, h, p, r, s, z, a, b, c, d, i, j, l, t, u, v, g, f, eq, hd, _⟩
  have hm : OpenLetter.mellin a b ∈ postWave64BWitnessPath ∧
      OpenLetter.mellin c d ∈ postWave64BWitnessPath := by
    rw [h, List.mem_append, List.mem_append, or_comm, ← List.mem_append, eq]
    constructor
    · simp
    rw [or_comm, ← List.mem_append, eq]
    simp
  simp [postWave64BWitnessPath] at hm
  unfold AllQuadraticPair at hd
  omega

end Witness

end Paley.Arithmetic.Row5CrossMellinConicClosurePush
