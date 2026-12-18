/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.Row5CubicMellinConicClosure
public import Paley.FreeProb.Row6FiberUniformAndShardCert
import all Paley.Arithmetic.Row5CubicMellinConicClosure
import all Paley.Arithmetic.Row5CrossMellinConicClosure
import all Paley.Arithmetic.Row5ConicPullbackIrreducibility
import all Paley.Arithmetic.Row5WitnessConicClosure
import all Paley.Arithmetic.Row5TwistedConicTripleClosure
import all Paley.Arithmetic.Row5ThreeMellinClosure
import all Paley.Arithmetic.Row5MellinCommutationCollapse
import all Paley.Arithmetic.Row5ArbitraryDegreeMobiusClosure
import all Paley.Arithmetic.Row5SalieMaskedHyperbolaClosure
import all Paley.Arithmetic.Row5KloostermanHyperbolaClosure
import all Paley.Arithmetic.MellinConvSquareLocalMonodromySeal
import all Paley.Arithmetic.MellinConvSquareWeightDropSeal
import all Paley.Arithmetic.MellinParityAndKatzMonodromy
import all Paley.Arithmetic.MellinRawCurvePerversity
import all Paley.Arithmetic.MellinUniformRankBounds
import all Paley.Arithmetic.MellinMixedMiddle
import all Paley.Arithmetic.MellinPhaseAndMixed
import all Paley.Arithmetic.MellinEvenAxisAndCrossSign
import all Paley.Arithmetic.MellinHigherNegativeMass
import all Paley.Arithmetic.MellinMultConv
import all Paley.Arithmetic.MellinModTwoEuler
import all Paley.Arithmetic.LegendreIrreducibility
import all Paley.Arithmetic.NecklaceKatzSealing
import all Paley.Arithmetic.NecklaceMiddleConvStep
import all Paley.Arithmetic.NecklaceLocalFourier
import all Paley.Arithmetic.NecklaceTwistedOrigin
import all Paley.Arithmetic.TameEulerChar
import WeilConjectures.WeilSheaf.DualIrreducible
import WeilConjectures.WeilSheaf.StalkUpperStarCharpoly
import Mathlib.Tactic

/-!
# Linear factors in the cubic conic sums

At the point with conic parameter two, the second coordinate is étale over one.
The dual linear factor has no inertia invariants there, even after a constant twist.
The first coordinate avoids one and gives a lisse partner of arbitrary degree.
This kills all comparisons with a linear right factor.

Reversing the parameter exchanges the two factors up to inversion over every extension.
Duality recovers the bound on pairings from the weights of the top cohomology.
Consequently the only estimate still needed for the witness is the comparison of
the two raw cubics of bidegree (2,1).
That comparison remains open.
For the full set of cubics, simultaneous quadratic twisting and reversal leave six
comparisons.
In any degree, the residual excludes pairs with a block of degree at most two.
The unconditional residual retains the cubic witness.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

noncomputable section

namespace Paley.Arithmetic.Row5CubicPairingsClosurePush

open Row5CubicMellinConicClosurePush
open Row5CrossMellinConicClosurePush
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

section Geometry

open AlgebraicGeometry CategoryTheory Limits WeilSheaf FiniteField QuadraticKummer
open MellinMultConv MellinModTwoEuler NecklaceSealing WeilQuadraticPolyBound
open MellinSheaf LegendreSymPower

attribute [local instance] gm_dense torus_smooth extensionFintype extensionDecidableEq
variable [Fact (ringChar K ≠ 2)] (ι : PadicAlgCl 2 →+* ℂ)
local notation "E" => PadicAlgCl 2
local notation "pt" k:max => Spec (CommRingCat.of k)
local notation "q" => Fintype.card K
local notation "L" n:max => galoisExtension K n
local notation "G" => gmScheme K
open Filter Topology LegendreSheaf TameCurveBound NecklaceMC
open scoped ProEtale
local notation "idPt" => finitePointOfFieldPoint (gmBasePoint K 1)

section Recognition

omit [Fintype K]
variable [Finite K] {X : Scheme.{0}} [X.Over (pt K)] [LocallyOfFiniteType (X ↘ pt K)]
local notation "π" => X ↘ pt K
local notation "W" => WeilSheaf K 2 X

omit [LocallyOfFiniteType (X ↘ pt K)] in
private lemma match_stalk {A B : W}
    (ht : ∀ n : ℕ, n ≠ 0 → ∀ z, A.traceFunction n z = B.traceFunction n z)
    (y : X.finitePoints) :
    (A.stalk y).frobeniusEnd.charpoly.roots = (B.stalk y).frobeniusEnd.charpoly.roots := by
  let d := (π).degreeOver y.val
  have hd : d ≠ 0 := (π).degreeOver_ne_zero y.property
  apply power_unique (roots_nz _) (roots_nz _)
  intro n hn
  have hm := mul_ne_zero hd hn
  obtain ⟨z, hz⟩ := (π).exists_fieldPoints_base_eq_of_degreeOver_dvd hm y.property
    (dvd_mul_right d n)
  have h := ht _ hm z
  rw [A.traceFunction_eq_trace_frobeniusEnd_stalk_pow _ z y hz,
    B.traceFunction_eq_trace_frobeniusEnd_stalk_pow _ z y hz,
    Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hd),
    LinearMap.trace_pow_eq_sum_pow_roots_charpoly,
    LinearMap.trace_pow_eq_sum_pow_roots_charpoly] at h
  exact h

variable [IsAffine X] [SmoothOfRelativeDimension 1 (X ↘ pt K)]
  [GeometricallyConnected (X ↘ pt K)] [IrreducibleSpace (X ↘ pt K).geometricFiber]
  [QuasiCompact (X ↘ pt K)]

-- Recover a copy of the simple source by averaging the trace of its Hom sheaf.
private lemma match_iso {A B : W} (ha : A.IsIrreducibleLisse) (hb : B.IsLisse)
    (wa : A.IsPunctuallyPureOfWeight ι 0)
    (ht : ∀ n : ℕ, n ≠ 0 → ∀ z, A.traceFunction n z = B.traceFunction n z) :
    Nonempty (A ≅ B) := by
  have wb : B.IsPunctuallyPureOfWeight ι 0 := by
    intro y a he
    apply wa y
    rw [Module.End.hasEigenvalue_iff_isRoot_charpoly,
      ← Polynomial.mem_roots (LinearMap.charpoly_monic _).ne_zero, match_stalk ht,
      Polynomial.mem_roots (LinearMap.charpoly_monic _).ne_zero]
    exact (Module.End.hasEigenvalue_iff_isRoot_charpoly _ _).mp he
  let T := (A.dual ha.1).tensorObj B (show A.IsLisse from ha.1).dual
  have hl : T.IsLisse := (show A.IsLisse from ha.1).dual.tensorObj hb
  have hw : T.IsPunctuallyPureOfWeight ι 0 := by
    simpa only [neg_zero, zero_add] using IsPunctuallyPureOfWeight.tensorObj
      (show A.IsLisse from ha.1).dual (wa.dual ha.1) wb
  have hd : (T.dual hl).IsPunctuallyPureOfWeight ι 0 := by simpa using hw.dual hl
  obtain ⟨c, hc, hle, hs⟩ := curve_freq ι hl.dual hd
  have hm : HasMean (corr (values ι A) (values ι A)) (c 1 : ℝ) := by
    have hu : HasMean (fun i ↦ (powerEval i c).re) (c 1 : ℝ) := by
      simpa only [HasMean, one_pow, div_one] using
        coefficient_mean c (z := 1) (by simp) (by simpa using hle)
    have he : Tendsto (fun i ↦ corr (values ι A) (values ι A) i - (powerEval i c).re)
        atTop (𝓝 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with i hi
      have := (π).finite_fieldPoints (L i)
      let := Fintype.ofFinite ((π).fieldPoints (L i))
      rw [hc i hi.ne', corr, finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype,
        map_sum, ← Complex.re_sum, ← Complex.ofReal_natCast, ← Complex.ofReal_pow,
        Complex.div_ofReal_re]
      simp only [map_traceFunction_dual hl hw, T, traceFunction_tensorObj, map_mul,
        map_traceFunction_dual ha.1 wa, starRingEnd_self_apply, values, ← ht i hi.ne',
        mul_comm, sub_self]
    simpa only [sub_add_cancel, zero_add] using HasMean.add he.cesaro hu
  obtain ⟨r, hr, hr'⟩ := diagonal_one ι ha.1 wa ha.2.1
  have he := tendsto_nhds_unique hr hm
  have hn : c 1 ≠ 0 := fun h => by rw [h, Int.cast_zero] at he; linarith
  have hq : 1 < (Nat.card K : ℝ) := by exact_mod_cast Finite.one_lt_card
  obtain ⟨a, h, hu⟩ := hs 1 (Finsupp.mem_support_iff.mpr hn)
    (by rw [norm_one, mul_one]; exact (Real.lt_sqrt (by norm_num)).mpr (by rwa [one_pow]))
  have heq : a = Nat.card K := ι.injective (by
    rw [map_natCast]
    exact (div_eq_one_iff_eq (Nat.cast_ne_zero.mpr Nat.card_pos.ne' :
      (Nat.card K : ℂ) ≠ 0)).mp hu)
  subst a
  obtain ⟨f, hf⟩ := fixed_hom A B ha.1 (top_fixed hl h)
  have : Mono f := by
    rcases ha.2.2 _ (kernel.ι f) inferInstance (ha.1.kernel hb f) with h | h
    · exact Preadditive.mono_of_kernel_zero (h.eq_of_src _ _)
    exact absurd (by rw [← cancel_epi (kernel.ι f), kernel.condition, comp_zero]) hf
  have : IsIso f := iso_full f fun x => by
    have h := congrArg Multiset.card (match_stalk ht x)
    rw [LinearMap.card_roots_charpoly, LinearMap.card_roots_charpoly] at h
    exact h.ge
  exact ⟨asIso f⟩

end Recognition

section Boundary

local notation "X₀" => legendreBase K
local notation "p₀" => parameterMap K
local notation "j₀" => puncturedAffineLineIncl K (punctures K)
local notation "c₀" => (halfTwist K 2 ι : E)
attribute [local instance] parameter_open parameter_qc

omit [Fintype K] [Fact (ringChar K ≠ 2)] in
private lemma parameter_ι : p₀ ≫ (gmOpen K).ι = j₀ := by
  rw [parameterMap, gmOfUnit_ι]
  refine AffineSpace.hom_ext ?_ fun _ ↦ ?_
  · rw [affineLine.homOfSection, AffineSpace.homOfVector_over, comp_over]
  rw [affineLine.homOfSection, AffineSpace.homOfVector_appTop_coord]
  rfl

omit [Fintype K] in
private lemma parameter_off [Finite K] (x : (X₀).finitePoints) :
    imagePt p₀ x ≠ idPt := by
  apply avoid
  intro n _ y h
  have hh : (gmPointsEquiv K _ ((p₀).mapFieldPoints _ y)).val =
      (puncturedAffineLinePointsEquiv K (punctures K) _ y).val := by
    rw [gmPointsEquiv_val, Scheme.Hom.mapFieldPoints_coe, Scheme.Hom.comp_appTop,
      CommRingCat.comp_apply, parameterMap, gmOfUnit_coord]
    rfl
  rw [h, Units.val_one] at hh
  exact (puncturedAffineLinePointsEquiv K (punctures K) _ y).property 1
    (by simp [punctures]) (hh.symm.trans (map_one _).symm)

private def signValue (b n : ℕ) (u : (L n)ˣ) : E :=
  (c₀ ^ n) * ((quadraticChar _ u.val : E) ^ b * signed u.val)

private lemma linear_model (hq : q % 4 = 1) {a b : ℕ} (hab : a + b = 1) :
    ∃ A : WeilSheaf K 2 X₀, A.IsGeometricallyIrreducible ∧
      A.IsPunctuallyPureOfWeight ι 0 ∧
      ∀ n : ℕ, n ≠ 0 → ∀ x : (L n)ˣ,
        ((directImage j₀).obj A).affineLineTraceFunction n x.val = signValue ι b n x := by
  rcases (show b = 0 ∨ b = 1 by omega) with rfl | rfl
  · obtain ⟨A, ha, hp, _, ht⟩ := seed_data ι hq
    exact ⟨A, ha, hp, fun n hn x => by simpa [signValue] using ht n hn x⟩
  obtain ⟨A, ha, hp, _, ht⟩ := twisted_seed ι hq
  exact ⟨A, ha, hp, fun n hn x => by simpa [signValue] using ht n hn x⟩

local notation "atBase" a:max b:max => Functor.obj (upperStar p₀) (middle (K := K) ι a b)

private lemma normalized_linear (hq : q % 4 = 1) {a b : ℕ} (hab : a + b = 1)
    {n : ℕ} (hn : n ≠ 0) (y : (X₀ ↘ pt K).fieldPoints (L n)) :
    ((atBase a b).constantTwist (-(halfTwist K 2 ι)⁻¹)).traceFunction n y =
      signValue ι b n (gmPointsEquiv K _ ((p₀).mapFieldPoints _ y)) := by
  let v := (p₀).mapFieldPoints _ y
  let u := gmPointsEquiv K _ v
  have hu : u ≠ 1 := by
    intro h
    have he := congrArg (gmPointsEquiv K _).symm h
    change (gmPointsEquiv K _).symm (gmPointsEquiv K _ v) = gmPoint K n 1 at he
    rw [Equiv.symm_apply_apply] at he
    apply parameter_off (finitePointOfFieldPoint y)
    change finitePointOfFieldPoint v = _
    rw [he, finitePoint_one]
  have ht := raw_trace ι hq a b hn v u rfl hu
  rw [ε, hab, pow_one, neg_neg, one_mul] at ht
  let A := legendreKernel K 2 ι
  have h (B : Kernel K 2) :
      (multConv B (unitComplex K 2)).traceFunction n (gmPoint K n u) = extFn B.extend n u := by
    rw [traceFunction_multConv _ _ hn]
    simp_rw [traceFunction_unitComplex K hn, mul_ite, mul_one, mul_zero, mul_inv_eq_one]
    rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ _)]
    rfl
  have he : extFn (rawProduct K ι a b 0) n u =
      (quadraticChar _ u.val : E) ^ b * extFn A.extend n u := by
    rcases (show a = 1 ∧ b = 0 ∨ a = 0 ∧ b = 1 by omega) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [pow_zero, one_mul]; exact h A
    rw [pow_one, ← trace_extension_twist A hn]
    exact h (quadTwist A)
  rw [traceFunction_constantTwist, traceFunction_upperStar, ← ht, he, extFn,
    trace_signed_extension ι hn, signValue, Units.val_neg, Units.val_inv_eq_inv_val]
  have hc : (-c₀⁻¹) ^ n * (-(c₀ ^ 2)) ^ n = c₀ ^ n := by
    rw [← mul_pow, neg_mul_neg, sq, inv_mul_cancel_left₀ (Units.ne_zero _)]
  change _ = c₀ ^ n * ((quadraticChar _ u.val : E) ^ b * signed u.val)
  rw [← hc]
  ring

omit [Fintype K] in
private lemma same_rank [Finite K] {X : Scheme.{0}} [X.Over (pt K)]
    {A B : WeilSheaf K 2 X} (x : X.finitePoints) (e : A.obj.carrier ≅ B.obj.carrier) :
    A.finrankStalk x = B.finrankStalk x :=
  NecklaceMC.rank_of_geometric_iso (F := A) x e

omit [Fintype K] in
private lemma same_boundary [Finite K] {A B : WeilSheaf K 2 X₀}
    (h : A.obj.carrier = B.obj.carrier) :
    ((directImage p₀).obj A).finrankStalk idPt = ((directImage p₀).obj B).finrankStalk idPt := by
  let f := Scheme.Hom.geometricFiberMap p₀ (comp_over p₀ (pt K))
  exact same_rank _ (eqToIso (congrArg (ProEtale.adicLowerStar 2 f).obj h))

omit [Fintype K] in
private lemma unchanged [Finite K] (F : WeilSheaf K 2 X₀) (hf : F.IsLisse) (c : Eˣ) :
    ((directImage p₀).obj (F.dual hf)).finrankStalk idPt =
      ((directImage p₀).obj ((F.constantTwist c).dual (isLisse_constantTwist.mpr hf))).finrankStalk
        idPt := by
  have h : F.obj.carrier = (F.constantTwist c).obj.carrier := rfl
  exact same_boundary (congrArg
    (fun T => (ProEtale.AdicSheaf.ihom T).obj (ProEtaleWeilSheaf.adicConstant K 2 X₀).carrier) h)

private lemma affine_one (A : WeilSheaf K 2 X₀) :
    ((directImage j₀).obj A).finrankStalk (linePoint 1) =
      ((directImage p₀).obj A).finrankStalk idPt := by
  have hx : (gmOpen K).ι.base (idPt).val = (linePoint (1 : K)).val := by
    let x := gmBasePoint K 1
    have h : (gmOpen K).ι.mapFieldPoints _ x =
        (AffineSpace.fieldPointsEquiv K (L 1)).symm (algebraMap K _ 1) := by
      apply (Equiv.eq_symm_apply _).mpr
      rw [map_one]
      exact (congrArg Units.val ((gmPointsEquiv K (L 1)).apply_symm_apply
        (liftUnit 1 1))).trans (by simp [liftUnit])
    exact congrArg (fun t => (finitePointOfFieldPoint t).val) h
  exact NecklaceLocalFourier.direct_rank_factor p₀ (gmOpen K).ι j₀ parameter_ι
    idPt (linePoint 1) hx A

set_option maxHeartbeats 1000000 in
-- Compare the normalized dual on the punctured line with its real trace model.
private lemma dual_zero (A F : WeilSheaf K 2 X₀) (ha : A.IsGeometricallyIrreducible)
    (wa : A.IsPunctuallyPureOfWeight ι 0) (hf : F.IsLisse) (c : Eˣ)
    (ht : ∀ n : ℕ, n ≠ 0 → ∀ z, A.traceFunction n z = (F.constantTwist c).traceFunction n z)
    (hr : ∀ n : ℕ, n ≠ 0 → ∀ z, star (ι (A.traceFunction n z)) = ι (A.traceFunction n z))
    (hz : ((directImage j₀).obj A).finrankStalk (linePoint 1) = 0) :
    ((directImage p₀).obj (F.dual hf)).finrankStalk idPt = 0 := by
  have : IrreducibleSpace (X₀ ↘ pt K).geometricFiber :=
    (doubleTwist K).irreducibleSpace_geometricFiber
  have : GeometricallyConnected (X₀ ↘ pt K) := (doubleTwist K).geometricallyConnected
  let R := F.constantTwist c
  have hl : R.IsLisse := isLisse_constantTwist.mpr hf
  have hw : R.IsPunctuallyPureOfWeight ι 0 := by
    intro y a he
    apply wa y
    rw [Module.End.hasEigenvalue_iff_isRoot_charpoly,
      ← Polynomial.mem_roots (LinearMap.charpoly_monic _).ne_zero, match_stalk ht,
      Polynomial.mem_roots (LinearMap.charpoly_monic _).ne_zero]
    exact (Module.End.hasEigenvalue_iff_isRoot_charpoly _ _).mp he
  obtain ⟨e⟩ := match_iso ι (isIrreducibleLisse_of_geometricallyIrreducible ha) hl.dual wa
    (by
      intro n hn z
      apply ι.injective
      rw [map_traceFunction_dual hl hw]
      unfold R
      rw [← ht n hn]
      exact (hr n hn z).symm)
  have h := affine_one A
  refine (unchanged F hf c).trans ?_
  obtain ⟨u⟩ := nonempty_equiv_stalk_of_iso ((directImage p₀).mapIso e) idPt
  exact (h.trans u.toLinearEquiv.finrank_eq).symm.trans hz

set_option maxHeartbeats 800000 in
-- Specialize the trace comparison and compute every power at one.
/-- The dual of the raw linear factor has no inertia invariants at one. -/
theorem linear_boundary (hq : q % 4 = 1) {a b : ℕ} (hab : a + b = 1)
    (hf : (atBase a b).IsLisse) :
    ((directImage p₀).obj ((atBase a b).dual hf)).finrankStalk idPt = 0 := by
  obtain ⟨A, ha, wa, ht⟩ := linear_model ι hq hab
  have h (n : ℕ) (hn : n ≠ 0) (z : (X₀ ↘ pt K).fieldPoints (L n)) :
      A.traceFunction n z = signValue ι b n (gmPointsEquiv K _ ((p₀).mapFieldPoints _ z)) := by
    rw [← ht n hn, affineLineTraceFunction, ← traceFunction_directImage_mapFieldPoints j₀]
    congr 1
    apply (Equiv.eq_symm_apply _).mpr
    rw [gmPointsEquiv_val, Scheme.Hom.mapFieldPoints_coe, Scheme.Hom.comp_appTop,
      CommRingCat.comp_apply, parameterMap, gmOfUnit_coord]
    rfl
  refine dual_zero ι A _ ha wa hf (-(halfTwist K 2 ι)⁻¹)
    (fun n hn z => (h n hn z).trans (normalized_linear ι hq hab hn z).symm) ?_ ?_
  · intro n hn z
    rw [h n hn]
    simp [signValue, signed, map_halfTwist]
  let M := ((directImage j₀).obj A).stalk (linePoint 1)
  refine LinearMap.finrank_eq_zero_of_trace_pow_eq_zero M.frobeniusEnd
    (LinearEquiv.isUnit_det' _) ?_
  intro n hn
  change NecklaceTwistedOrigin.tr (((directImage j₀).obj A).stalk (linePoint 1)) n = 0
  rw [← tr_point, map_one, ← Units.val_one, ht n hn]
  simp [signValue, signed]

end Boundary

section Transport

omit [Fintype K]
variable [Finite K] {Y Z X : Scheme.{0}} [Y.Over (pt K)] [Z.Over (pt K)] [X.Over (pt K)]
  [LocallyOfFiniteType (Y ↘ pt K)] [LocallyOfFiniteType (Z ↘ pt K)]
  [LocallyOfFiniteType (X ↘ pt K)]

omit [LocallyOfFiniteType (Y ↘ pt K)] [LocallyOfFiniteType (X ↘ pt K)] in
private lemma etale_zero (i : Y ⟶ Z) [i.IsOver (pt K)] [IsOpenImmersion i] [QuasiCompact i]
    (g : Y ⟶ X) [g.IsOver (pt K)] [Etale g] (s : Z ⟶ G) [s.IsOver (pt K)] [Etale s]
    (p : X ⟶ G) [p.IsOver (pt K)] [IsOpenImmersion p] [QuasiCompact p]
    (h : IsPullback i g s p) (T : WeilSheaf K 2 X)
    (x : Z.finitePoints) (hx : imagePt s x = idPt)
    (hz : ((directImage p).obj T).finrankStalk idPt = 0) :
    ((directImage i).obj ((upperStar g).obj T)).finrankStalk x = 0 := by
  have hsq := Scheme.Hom.isPullback_geometricFiberMap_of_isPullback h
    (comp_over i (pt K)) (comp_over g (pt K)) (comp_over s (pt K)) (comp_over p (pt K))
  have : Etale (Scheme.Hom.geometricFiberMap s (comp_over s (pt K))) :=
    MorphismProperty.of_isPullback (Scheme.Hom.isPullback_geometricFiberMap _ _).flip
      inferInstance
  have : Etale (Scheme.Hom.geometricFiberMap g (comp_over g (pt K))) :=
    MorphismProperty.of_isPullback (Scheme.Hom.isPullback_geometricFiberMap _ _).flip
      inferInstance
  have := ProEtale.isIso_adicBaseChangeMap_of_isPullback 2 hsq
  let e := asIso ((ProEtale.adicBaseChangeMap 2 hsq.toCommSq).app T.obj.carrier)
  refine (same_rank (B := (upperStar s).obj ((directImage p).obj T)) x e.symm).trans ?_
  have ho : ((directImage p).obj T).finrankStalk (imagePt s x) = 0 := by rw [hx, hz]
  exact (finrank_stalk_upperStar s _ x).trans ho

variable [SmoothOfRelativeDimension 1 (Z ↘ pt K)]
  [GeometricallyConnected (Z ↘ pt K)] [IsSeparated (Z ↘ pt K)] [QuasiCompact (Z ↘ pt K)]
  [QuasiCompact (Y ↘ pt K)]
  (j : Y ⟶ Z) [j.IsOver (pt K)] [IsOpenImmersion j] [QuasiCompact j] [IsDominant j]

private lemma no_map_at_boundary (x : Z.finitePoints) (hx : x.val ∉ Set.range j.base)
    (y : Y.finitePoints) (A B : WeilSheaf K 2 Y) (ha : A.IsLisse) (hb : B.IsLisse)
    (hz : ((directImage j).obj (A.dual ha)).finrankStalk x = 0)
    (he : ((directImage j).obj B).finrankStalk x = B.finrankStalk y)
    (f : A ⟶ B) : f = 0 := by
  by_contra hf
  let T := (A.dual ha).tensorObj B ha.dual
  obtain ⟨e⟩ := nonempty_iso_dual_dual A ha
  let u : T.obj ≅ ProEtaleWeilSheaf.ihom K 2 Y A.obj B.obj :=
    ProEtaleWeilSheaf.ihomMapIsoLeft ((ObjectProperty.ι _).mapIso e) _
  have hn : (carrierFunctor K 2 Y).map f ≠ 0 := by
    rw [← Functor.map_zero (carrierFunctor K 2 Y)]
    exact (carrierFunctor K 2 Y).map_injective.ne hf
  have ht := hom_sections A.obj B.obj T u _ hn
  exact (not_nontrivial_iff_subsingleton.mpr
    (((boundary_product j x hx y ha.dual hb).1 hz he).2)) ht

omit [GeometricallyConnected (Z ↘ pt K)] [IsSeparated (Z ↘ pt K)]
  [QuasiCompact (Z ↘ pt K)] [QuasiCompact (Y ↘ pt K)] [LocallyOfFiniteType (Y ↘ pt K)] in
private lemma full_rank (x : Z.finitePoints) (y : Y.finitePoints)
    (H : WeilSheaf K 2 Z) (hl : H.IsLisse) (B : WeilSheaf K 2 Y)
    (e : (upperStar j).obj H ≅ B)
    (hr : H.finrankStalk x = H.finrankStalk (j.mapFinitePoints y)) :
    ((directImage j).obj B).finrankStalk x =
      B.finrankStalk y := by
  obtain ⟨d⟩ := hl.nonempty_iso_directImage_upperStar j j.denseRange
  obtain ⟨u⟩ := nonempty_equiv_stalk_of_iso (d ≪≫ (directImage j).mapIso e) x
  obtain ⟨v⟩ := nonempty_equiv_stalk_of_iso e y
  exact u.toLinearEquiv.finrank_eq.symm.trans
    (hr.trans ((finrank_stalk_upperStar j H y).symm.trans v.toLinearEquiv.finrank_eq))

omit [QuasiCompact (Y ↘ pt K)] [LocallyOfFiniteType (Y ↘ pt K)] in
private lemma reflect_zero [SmoothOfRelativeDimension 1 (X ↘ pt K)]
    (k : Y ⟶ X) [k.IsOver (pt K)] [IsOpenImmersion k] [QuasiCompact k] [IsDominant k]
    {A B : WeilSheaf K 2 X} (hb : B.IsLisse) (f : A ⟶ B)
    (h : (upperStar k).map f = 0) : f = 0 := by
  obtain ⟨e⟩ := hb.nonempty_iso_directImage_upperStar k k.denseRange
  apply (cancel_mono e.hom).mp
  apply ((upperStarLowerStarAdjunction k).homEquiv _ _).symm.injective
  simp [Adjunction.homEquiv_counit, h]

omit [GeometricallyConnected (Z ↘ pt K)] [IsSeparated (Z ↘ pt K)]
  [QuasiCompact (Z ↘ pt K)] [QuasiCompact (Y ↘ pt K)] in
private lemma extend_target (x : Z.finitePoints) (y : Y.finitePoints)
    (k : Y ⟶ X) [k.IsOver (pt K)] (P : WeilSheaf K 2 Z) (hp : P.IsLisse)
    (A : WeilSheaf K 2 X) (ha : A.IsLisse) (c : Eˣ)
    (e : (upperStar j).obj P ≅ (upperStar k).obj A)
    (hr : P.finrankStalk x = P.finrankStalk (j.mapFinitePoints y)) :
    let B := (upperStar k).obj ((A.dual ha).constantTwist c)
    ((directImage j).obj B).finrankStalk x = B.finrankStalk y := by
  obtain ⟨d₁⟩ := pull_dual j P hp _ (ha.upperStar k) e
  obtain ⟨d₂⟩ := pull_dual k A ha _ (ha.upperStar k) (Iso.refl _)
  obtain ⟨t⟩ := twist_iso (d₁ ≪≫ d₂.symm) c
  obtain ⟨a⟩ := pull_twist k (A.dual ha) c
  obtain ⟨b⟩ := pull_twist j (P.dual hp) c
  apply full_rank j x y _ (isLisse_constantTwist.mpr hp.dual) _ (b ≪≫ t ≪≫ a.symm)
  have h (z : Z.finitePoints) : ((P.dual hp).constantTwist c).finrankStalk z =
      P.finrankStalk z := by
    obtain ⟨u⟩ := (P.dual hp).nonempty_equiv_stalk_constantTwist c z
    exact u.toLinearEquiv.finrank_eq.trans (finrankStalk_dual hp z)
  rw [h, h, hr]

variable {V T : Scheme.{0}} [V.Over (pt K)] [T.Over (pt K)]
  [LocallyOfFiniteType (V ↘ pt K)] [LocallyOfFiniteType (T ↘ pt K)]
  [SmoothOfRelativeDimension 1 (V ↘ pt K)]

omit [GeometricallyConnected (Z ↘ pt K)] [IsSeparated (Z ↘ pt K)]
  [QuasiCompact (Z ↘ pt K)] [QuasiCompact (Y ↘ pt K)] [IsDominant j]
  [LocallyOfFiniteType (X ↘ pt K)] [SmoothOfRelativeDimension 1 (Z ↘ pt K)] in
private lemma extend_source (x : Z.finitePoints)
    (k : Y ⟶ X) [k.IsOver (pt K)] (i : V ⟶ Z) [i.IsOver (pt K)] [IsOpenImmersion i]
    [QuasiCompact i] (l : Y ⟶ V) [l.IsOver (pt K)] [IsOpenImmersion l] [QuasiCompact l]
    [IsDominant l] (hl : l ≫ i = j)
    (g : V ⟶ T) [g.IsOver (pt K)] [Etale g] (s : Z ⟶ G) [s.IsOver (pt K)] [Etale s]
    (p : T ⟶ G) [p.IsOver (pt K)] [IsOpenImmersion p] [QuasiCompact p]
    (h : IsPullback i g s p) (hx : imagePt s x = idPt)
    (M : WeilSheaf K 2 G) (hm : ((upperStar p).obj M).IsLisse)
    (hz : ((directImage p).obj (((upperStar p).obj M).dual hm)).finrankStalk idPt = 0)
    (F : WeilSheaf K 2 X) (hf : F.IsLisse)
    (e : (upperStar j).obj ((upperStar s).obj M) ≅ (upperStar k).obj F) :
    ((directImage j).obj (((upperStar k).obj F).dual (hf.upperStar k))).finrankStalk x = 0 := by
  obtain ⟨a⟩ := pull_compare g i p s h.w.symm M
  obtain ⟨b⟩ := nonempty_iso_upperStar_obj_upperStar_obj l i j hl ((upperStar s).obj M)
  obtain ⟨d⟩ := pull_dual l _ (hm.upperStar g) _ (hf.upperStar k)
    ((upperStar l).mapIso a ≪≫ b ≪≫ e)
  obtain ⟨u⟩ := pull_dual g _ hm _ (hm.upperStar g) (Iso.refl _)
  obtain ⟨v⟩ := NecklaceLocalFourier.recover j i l l.denseRange hl (hm.dual.upperStar g)
    ((upperStar l).mapIso u ≪≫ d)
  obtain ⟨w⟩ := nonempty_equiv_stalk_of_iso v x
  exact w.toLinearEquiv.finrank_eq.symm.trans (etale_zero i g s p h _ x hx hz)

private lemma compare_on_open [SmoothOfRelativeDimension 1 (X ↘ pt K)] {d : ℕ}
    (x : Z.finitePoints) (hx' : x.val ∉ Set.range j.base) (y : Y.finitePoints)
    (k : Y ⟶ X) [k.IsOver (pt K)] [IsOpenImmersion k] [QuasiCompact k] [IsDominant k]
    (i : V ⟶ Z) [i.IsOver (pt K)] [IsOpenImmersion i] [QuasiCompact i]
    (l : Y ⟶ V) [l.IsOver (pt K)] [IsOpenImmersion l] [QuasiCompact l]
    [IsDominant l] (hl : l ≫ i = j)
    (g : V ⟶ T) [g.IsOver (pt K)] [Etale g] (s : Z ⟶ G) [s.IsOver (pt K)] [Etale s]
    (p : T ⟶ G) [p.IsOver (pt K)] [IsOpenImmersion p] [QuasiCompact p]
    (h : IsPullback i g s p) (hx : imagePt s x = idPt)
    (t : Z ⟶ G) [t.IsOver (pt K)] (a b : X ⟶ G) [a.IsOver (pt K)] [b.IsOver (pt K)]
    (hu : j ≫ t = k ≫ a) (hv : j ≫ s = k ≫ b) (off : ∀ z, imagePt t z ≠ idPt)
    (P M : WeilSheaf K 2 G) (hp : ((upperStar t).obj P).IsLisse)
    (hr : ∀ x, x ≠ idPt → P.finrankStalk x = d)
    (hm : ((upperStar p).obj M).IsLisse)
    (hz : ((directImage p).obj (((upperStar p).obj M).dual hm)).finrankStalk idPt = 0)
    {A F : WeilSheaf K 2 X} {R S : WeilSheaf K 2 G ⥤ WeilSheaf K 2 X}
    (ea : R.obj P = A) (eb : S.obj M = F)
    (er : upperStar a = R) (es : upperStar b = S)
    (ha : A.IsLisse) (hf : F.IsLisse) (c : Eˣ) (f : F ⟶ (A.dual ha).constantTwist c) :
    f = 0 := by
  subst R S A F
  obtain ⟨u⟩ := pull_compare j k _ _ hu P
  obtain ⟨v⟩ := pull_compare j k _ _ hv M
  have ht : ((WeilSheaf.dual _ ha).constantTwist c).IsLisse := isLisse_constantTwist.mpr ha.dual
  have hr' (z : Z.finitePoints) : ((upperStar t).obj P).finrankStalk z = d :=
    (finrank_stalk_upperStar t P z).trans (hr _ (off z))
  have he := extend_target j x y k _ hp _ ha c u ((hr' x).trans (hr' _).symm)
  have hz' := extend_source j x k i l hl g s p h hx M hm hz _ hf v
  exact reflect_zero k ht f (no_map_at_boundary j x hx' y _ _ (hf.upperStar k)
    (ht.upperStar k) hz' he _)

end Transport

section Conic

variable (w : K)
local notation "W" => polyOpen (chartP w)
local notation "D" => polyOpen (curveP w)
local notation "U" => Scheme.Opens.toScheme (D)
local notation "Z" => Scheme.Opens.toScheme (W)
local notation "p₀" => parameterMap K
attribute [local instance] parameter_open parameter_qc

set_option maxHeartbeats 1200000 in
-- Compare both coordinates on a common dense open in the étale chart.
omit [Fintype K] in
private lemma chart_vanishing [Finite K] {d : ℕ} (hw : w ≠ 0) (he : 4 * w ≠ 1)
    (P M : WeilSheaf K 2 G) (hp : ((upperStar (Umap w hw)).obj P).IsLisse)
    (hr : ∀ x, x ≠ idPt → P.finrankStalk x = d)
    (hm : ((upperStar p₀).obj M).IsLisse)
    (hz : ((directImage p₀).obj (((upperStar p₀).obj M).dual hm)).finrankStalk idPt = 0)
    {A F : WeilSheaf K 2 U} {R S : WeilSheaf K 2 G ⥤ WeilSheaf K 2 U}
    (ea : R.obj P = A) (eb : S.obj M = F)
    (er : upperStar (curveU w hw) = R) (es : upperStar (curveV w) = S)
    (ha : A.IsLisse) (hf : F.IsLisse) (c : Eˣ) (f : F ⟶ (A.dual ha).constantTwist c) :
    f = 0 := by
  have h₀ := curveP_ne w (Ring.two_ne_zero Fact.out)
  have := nonempty_polyOpen _ h₀
  have : IsNoetherian U := isNoetherian_of_locallyOfFiniteType (U ↘ pt K)
  obtain ⟨x, hx, -⟩ := chart_point w he
  have : Nonempty Z := ⟨x.val⟩
  have : GeometricallyConnected (Z ↘ pt K) :=
    AffineSpace.geometricallyConnected_of_isOpenImmersion (W).ι
  have : IsNoetherian Z := isNoetherian_of_locallyOfFiniteType (Z ↘ pt K)
  let s := Vmap w
  have : Etale s := Vmap_etale w hw
  let O := s ⁻¹ᵁ (p₀).opensRange
  let i := O.ι
  let g := IsOpenImmersion.lift p₀ (i ≫ s) (by
    rintro _ ⟨u, rfl⟩
    exact u.property)
  have h : g ≫ p₀ = i ≫ s := IsOpenImmersion.lift_fac _ _ _
  have : g.IsOver (pt K) := ⟨by
    rw [← comp_over p₀ (pt K), ← Category.assoc, h, comp_over]⟩
  have hpb : IsPullback i g s p₀ := by
    apply IsPullback.flip
    apply IsOpenImmersion.isPullback g i p₀ s h.symm
    simp [i, O]
  have : Etale g := MorphismProperty.of_isPullback hpb (inferInstance : Etale s)
  have : Nonempty O.toScheme := by
    have hd := (p₀).isOpenEmbedding.isOpen_range.dense (Set.range_nonempty _)
    obtain ⟨_, ⟨u, rfl⟩, hu⟩ := hd.inter_open_nonempty _ s.isOpenMap.isOpen_range
      (Set.range_nonempty _)
    exact ⟨⟨u, hu⟩⟩
  have : SmoothOfRelativeDimension 1 (O.toScheme ↘ pt K) :=
    (zero_add 1) ▸ (inferInstance : SmoothOfRelativeDimension (0 + 1) (i ≫ (Z ↘ pt K)))
  let V := (i ≫ (W).ι) ⁻¹ᵁ (D)
  have : Nonempty V.toScheme := by
    have hd := (D).isOpen.dense (show Set.Nonempty (D : Set (affineLine K)) from
      ⟨(Classical.arbitrary U).val, (Classical.arbitrary U).property⟩)
    obtain ⟨_, ⟨u, rfl⟩, hu⟩ := hd.inter_open_nonempty _
      (i ≫ (W).ι).isOpenEmbedding.isOpen_range (Set.range_nonempty _)
    exact ⟨⟨u, hu⟩⟩
  let l := V.ι
  let j := l ≫ i
  let k := IsOpenImmersion.lift (D).ι (j ≫ (W).ι) (by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨p, rfl⟩
    exact p.property)
  have hh : j ≫ (W).ι = k ≫ (D).ι := (IsOpenImmersion.lift_fac _ _ _).symm
  have : k.IsOver (pt K) := ⟨by
    rw [← comp_over (D).ι (pt K), ← Category.assoc, ← hh, comp_over]⟩
  have : IsOpenImmersion (k ≫ (D).ι) := by rw [← hh]; infer_instance
  have : IsOpenImmersion k := IsOpenImmersion.of_comp k (D).ι
  have : IsDominant k := ⟨k.isOpenEmbedding.isOpen_range.dense (Set.range_nonempty _)⟩
  have : IsDominant j := ⟨j.isOpenEmbedding.isOpen_range.dense (Set.range_nonempty _)⟩
  have : IsDominant l := ⟨l.isOpenEmbedding.isOpen_range.dense (Set.range_nonempty _)⟩
  obtain ⟨hu, hv⟩ := maps_agree w hw j k hh
  have hx' : x.val ∉ Set.range j.base := by
    rintro ⟨p, hpt⟩
    have hy : p ∈ V.toScheme.finitePoints :=
      Scheme.Hom.mem_finitePoints_of_isOpenImmersion j (hpt ▸ x.property)
    apply (avoids_one w hw (k.mapFinitePoints ⟨p, hy⟩)).2
    refine Eq.trans ?_ hx
    apply Subtype.ext
    change (k ≫ curveV w).base p = (Vmap w).base x.val
    rw [← hv, ← hpt]
    rfl
  obtain ⟨y, hy⟩ := (V.toScheme ↘ pt K).exists_mem_finitePoints
  exact compare_on_open j x hx' ⟨y, hy⟩ k i l rfl g s p₀ hpb hx (Umap w hw)
    (curveU w hw) (curveV w) hu hv (Umap_off w hw) P M hp hr hm hz ea eb er es ha hf c f

/-- A linear right factor admits no pairing of any constant twist, even at w = 1. -/
theorem linear_no_pairing (hq : q % 4 = 1) (hw : w ≠ 0) (he : 4 * w ≠ 1)
    (m n : ℕ) {a b : ℕ} (hd : a + b = 1)
    (ha : (left ι w m n hw).IsLisse) (c : Eˣ)
    (f : right ι w a b ⟶ ((left ι w m n hw).dual ha).constantTwist c) : f = 0 := by
  have ea : ∃ R : WeilSheaf K 2 G ⥤ WeilSheaf K 2 U,
      R.obj (middle (K := K) ι m n) = left ι w m n hw ∧ upperStar (curveU w hw) = R := by
    unfold left
    refine pull_eq _ _ ?_
    rfl
  obtain ⟨R, ea, er⟩ := ea
  have eb : ∃ S : WeilSheaf K 2 G ⥤ WeilSheaf K 2 U,
      S.obj (middle (K := K) ι a b) = right ι w a b ∧ upperStar (curveV w) = S := by
    unfold right
    refine pull_eq _ _ ?_
    rfl
  obtain ⟨S, eb, es⟩ := eb
  have hm := middle_lisse_pullback ι hq a b p₀ parameter_off
  have hp := middle_lisse_pullback ι hq m n (Umap w hw) (Umap_off w hw)
  exact chart_vanishing w hw he _ _ hp (middle_rank ι m n hq) hm (linear_boundary ι hq hd hm)
    ea eb er es ha (right_lisse ι w hq a b hw) c f

theorem smallPairings_linear (hq : q % 4 = 1) (hw : w ≠ 0) (he : 4 * w ≠ 1)
    (m n : ℕ) {a b : ℕ} (hd : a + b = 1) : SmallPairings ι w m n a b hw :=
  fun ha c _ f => linear_no_pairing ι w hq hw he m n hd ha c f

/-- Both right-linear comparisons in each cubic expansion vanish. -/
theorem pairingsBelow_cubic_right_iff (hq : q % 4 = 1) (hw : w ≠ 0) (he : 4 * w ≠ 1)
    {m n a b : ℕ} (hd : a + b = 3) :
    PairingsBelow ι w hw m n a b ↔
      ∀ i j, Lower m i → Lower n j → SmallPairings ι w i j a b hw := by
  refine ⟨fun h i j hi hj => h i j a b hi hj ⟨le_rfl, rfl⟩ ⟨le_rfl, rfl⟩, ?_⟩
  intro h i j r s hi hj hr hs
  unfold Lower at hr hs
  by_cases h₁ : r + s = 1
  · exact smallPairings_linear ι w hq hw he i j h₁
  obtain ⟨rfl, rfl⟩ : r = a ∧ s = b := by omega
  exact h i j hi hj

end Conic

section Estimate

variable [DecidableEq K] {m n a b : ℕ}
local notation "k" => AppendixASheaf.mellinKernel K
local notation "tr" => MellinMultConv.trace ι

private lemma linear_pair_bound (hq : q % 4 = 1) {w : K} (hw : w ≠ 0) (h₁ : w ≠ 1)
    (he : 4 * w ≠ 1) (m n : ℕ) (hd : a + b = 1) :
    ‖pairSum w (sumTrace ι (marginalTerms K ι m n 0)) (tr (rawProduct K ι a b 0))‖ ≤
      24 * 5 ^ (m + n) / Real.sqrt q := by
  rw [pair_marginal]
  have hs : size a b = 2 := by
    rw [size, hd]
    rfl
  refine (norm_contract_le _ _ (12 * pellDegree n / Real.sqrt q)
    (12 * pellWeight n / Real.sqrt q) ?_).trans ?_
  · intro i
    refine (norm_contract_le _ _ (12 * 2 ^ i * i / Real.sqrt q) (12 * 2 ^ i / Real.sqrt q)
      ?_).trans_eq ?_
    · intro j
      refine (raw_conic_bound ι hq hw h₁ he
        (smallPairings_linear ι w hq hw he i j hd)).trans_eq ?_
      rw [hs, size, pow_add]
      push_cast
      ring
    ring
  have h := Nat.mul_le_mul (pell n).2 (pell m).1
  have h' := Nat.mul_le_mul (pell n).1 (pell m).2
  have ha : (pellDegree n : ℝ) * pellWeight m + pellWeight n * pellDegree m ≤
      2 * (5 ^ n * 5 ^ m) := by
    exact_mod_cast (show pellDegree n * pellWeight m + pellWeight n * pellDegree m ≤
      2 * (5 ^ n * 5 ^ m) by omega)
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, add_comm m, pow_add]
  apply div_le_div_of_nonneg_right _ (by positivity)
  linarith

private lemma linear_kernel (hq : q % 4 = 1) (hd : a + b = 1) (x : Kˣ) :
    tr (rawProduct K ι a b 0) x = (k hq a b x : ℂ) := by
  rw [← kernel_complex ι hq]
  have h : sumTrace ι (marginalTerms K ι a b 0) x =
      evaluateWord (fun C => tr C x) (marginalTerms K ι a b 0) := by
    simp [sumTrace, evaluateWord, zsmul_eq_mul]
  rw [h, evaluate_marginal]
  rcases (show a = 1 ∧ b = 0 ∨ a = 0 ∧ b = 1 by omega) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rfl

private lemma linear_sup (hq : q % 4 = 1) (hd : a + b = 1) (x : Kˣ) :
    |k hq a b x| ≤ 2 / Real.sqrt q := by
  obtain ⟨i⟩ := PadicAlgCl.nonempty_ringHom_complex 2
  rw [← Real.norm_eq_abs, ← Complex.norm_real, ← linear_kernel i hq hd]
  by_cases hx : x = 1
  · have ht : (rawProduct K i a b 0).traceFunction 1 (gmPoint K 1 1) = 0 := by
      rcases (show a = 1 ∧ b = 0 ∨ a = 0 ∧ b = 1 by omega) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact (linear_zero i one_ne_zero).1
      exact (linear_zero i one_ne_zero).2
    rw [hx, MellinMultConv.trace, gmBasePoint, map_one, ht, map_zero, norm_zero]
    positivity
  refine (Row5ThreeMellinClosurePush.raw_bound i 0 hq a b x hx).trans_eq ?_
  norm_num [← Nat.cast_add, hd]

private lemma linear_interior (hq : q % 4 = 1) {w : K} (hw : w ≠ 0) (h₁ : w ≠ 1)
    (he : 4 * w ≠ 1) (m n : ℕ) (hd : a + b = 1) :
    |∑ t ∈ interior w, term (k hq m n) (k hq a b) w t| ≤
      24 * 5 ^ (m + n) / Real.sqrt q := by
  obtain ⟨i⟩ := PadicAlgCl.nonempty_ringHom_complex 2
  have hh := (Complex.abs_re_le_norm _).trans (linear_pair_bound i hq hw h₁ he m n hd)
  rw [pairSum, Complex.re_sum] at hh
  refine le_trans (le_of_eq (congrArg abs ?_)) hh
  refine sum_congr rfl fun t ht => ?_
  obtain ⟨u, v, hu, hv, -, -⟩ := at_interior hw ht
  rw [term, ← hu, ← hv, extendKernel_unit, extendKernel_unit, unitAt_val, unitAt_val,
    linear_kernel i hq hd v, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero, ← mellinKernel_inv hq m n u,
    Row5ThreeMellinClosurePush.kernel_eq i hq, inv_inv]

omit [Fact (ringChar K ≠ 2)] in
private lemma reverse_pair {w : K} (hw : w ≠ 0) (f g : Kˣ → ℂ)
    (hf : ∀ x : Kˣ, f x⁻¹ = f x) (hg : ∀ x : Kˣ, g x⁻¹ = g x) :
    pairSum w f g = pairSum w g f := by
  let r := fun t => (w * t)⁻¹
  have rev (t : K) (ht : t ∈ interior w) :
      r t ∈ interior w ∧ r (r t) = t ∧ conicV w (r t) = conicV w t / (w * t ^ 2) ∧
        w * r t ^ 2 / conicV w (r t) = (conicV w t)⁻¹ := by
    obtain ⟨hm, ht₂, ht₁⟩ := mem_filter.mp ht
    obtain ⟨ht₀, hv⟩ := (mem_filter.mp hm).2
    have h : conicV w (r t) = conicV w t / (w * t ^ 2) := by
      unfold conicV r
      field_simp
      ring
    refine ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, inv_ne_zero (mul_ne_zero hw ht₀),
      h.symm ▸ div_ne_zero hv (mul_ne_zero hw (pow_ne_zero 2 ht₀))⟩, ?_, ?_⟩, ?_, h, ?_⟩
    · intro he
      apply ht₁
      unfold r at he
      rw [mul_assoc, ← he, inv_mul_cancel₀ (mul_ne_zero hw ht₀)]
    · intro he
      apply ht₂
      unfold r at he
      rw [← div_eq_mul_inv, div_eq_one_iff_eq (mul_ne_zero hw ht₀), mul_comm 2] at he
      exact (mul_left_cancel₀ hw he).symm
    · unfold r
      field_simp
    rw [h]
    unfold r
    field_simp
  unfold pairSum
  refine sum_bij' (fun t _ => r t) (fun t _ => r t) (fun t ht => (rev t ht).1)
    (fun t ht => (rev t ht).1) (fun t ht => (rev t ht).2.1) (fun t ht => (rev t ht).2.1) ?_
  intro t ht
  obtain ⟨u, v, hu, hv, -, -⟩ := at_interior hw ht
  obtain ⟨-, -, h₁, h₂⟩ := rev t ht
  have eu : conicV w (r t) = (u⁻¹).val := by rw [Units.val_inv_eq_inv_val, hu, inv_div, h₁]
  rw [h₂, eu, ← hu, ← hv, ← Units.val_inv_eq_inv_val, unitAt_val, unitAt_val, unitAt_val,
    unitAt_val, hf, hg, mul_comm]

end Estimate

section Converse

omit [Fintype K]
variable [Finite K] {X : Scheme.{0}} [X.Over (pt K)]
  [LocallyOfFiniteType (X ↘ pt K)] [QuasiCompact (X ↘ pt K)]
local notation "W" => WeilSheaf K 2 X
open ProEtale

private lemma constant_eigen (T : W) (u : adicConstant K 2 X ⟶ T) (hu : u ≠ 0) :
    T.globalSections.frobeniusEnd.HasEigenvalue 1 := by
  let D := adicConstant K 2 X
  let x : D.globalSections.carrier := oneGlobalSection (l := 2) (X ↘ pt K).geometricFiber
  have hx : D.globalSections.frobenius x = x :=
    adicConstant_globalSections_str_one (k₀ := K) (l := 2) (X := X)
  have h : globalSectionsLinearMap u x ≠ 0 := by
    intro hz
    apply hu
    apply ObjectProperty.hom_ext
    apply Endofunctor.IsoAlgebra.hom_ext
    apply (bijective_globalSectionOfModHom T.obj.carrier).injective
    change globalSectionOfModHom u.hom.hom.f = globalSectionOfModHom 0
    rw [globalSectionOfModHom_zero]
    exact (globalSectionOfModHom_eq u.hom.hom.f).trans hz
  refine Module.End.hasEigenvalue_of_hasEigenvector (x := globalSectionsLinearMap u x) ?_
  rw [Module.End.hasEigenvector_iff, Module.End.mem_eigenspace_iff, one_smul]
  exact ⟨(globalSectionsLinearMap_frobenius u x).symm.trans (congrArg _ hx), h⟩

omit [LocallyOfFiniteType (X ↘ pt K)] [QuasiCompact (X ↘ pt K)] in
private lemma twisted_section (A F : W) (ha : A.IsLisse) (hf : F.IsLisse) (c : Eˣ)
    (f : F ⟶ (A.dual ha).constantTwist c) (hn : f ≠ 0) :
    let T := (A.tensorObj F ha).dual (ha.tensorObj hf)
    ∃ u : adicConstant K 2 X ⟶ T.constantTwist c, u ≠ 0 := by
  intro T
  let C := adicConstant K 2 X
  let B := (A.dual ha).constantTwist c
  let v := ProEtaleWeilSheaf.ihomAdicConstantIso B.obj
  have h : f.hom ≫ v.inv ≠ 0 := fun he => hn (ObjectProperty.hom_ext _
    ((cancel_mono v.inv).mp (he.trans zero_comp.symm)))
  obtain ⟨g, hg⟩ := transpose_weil C.obj B.obj F.obj _ h
  obtain ⟨e⟩ := pairing_iso A F ha hf
  let d : ProEtaleWeilSheaf.ihom K 2 X F.obj B.obj ≅ (T.constantTwist c).obj :=
    ProEtaleWeilSheaf.ihomMapIsoRight _ (constantTwistObjIso _ c) ≪≫
      ProEtaleWeilSheaf.ihomConstantTwistRightIso _ _ c ≪≫
      (ProEtaleWeilSheaf.constantTwist K 2 X c).mapIso e.symm ≪≫
      (constantTwistObjIso T c).symm
  refine ⟨ObjectProperty.homMk (g ≫ d.hom), fun hz => hg ?_⟩
  have h' : g ≫ d.hom = 0 := congrArg (fun j => j.hom) hz
  exact (cancel_mono d.hom).mp (h'.trans zero_comp.symm)

variable [IsAffine X] [SmoothOfRelativeDimension 1 (X ↘ pt K)]

private lemma top_eigen (A F : W) (ha : A.IsLisse) (hf : F.IsLisse) (c : Eˣ)
    (f : F ⟶ (A.dual ha).constantTwist c) (hn : f ≠ 0) :
    ((A.tensorObj F ha).compactlySupportedCohomology 2).frobeniusEnd.HasEigenvalue
      ((Nat.card K : E) / (c : E)⁻¹) := by
  let D := A.tensorObj F ha
  have hl : D.IsLisse := ha.tensorObj hf
  let T := D.dual hl
  obtain ⟨u, hu⟩ := twisted_section A F ha hf c f hn
  have h := (globalSectionsConstantTwistEquiv T c).hasEigenvalue (constant_eigen _ u hu)
  have he : T.globalSections.frobeniusEnd.HasEigenvalue (c : E)⁻¹ :=
    (FrobeniusModule.hasEigenvalue_frobeniusEnd_rescale_iff c.ne_zero _).mp
      (by rwa [mul_inv_cancel₀ c.ne_zero])
  obtain ⟨p, hp₀, hp⟩ := exists_isPerfPair_compactlySupportedCohomology_dual_mul 1 _ hl
    2 0 (by decide)
  exact (FrobeniusModule.hasEigenvalue_div_of_dual (D := D.compactlySupportedCohomology 2)
    p.toPerfPair (Nat.card K : E) (fun a b => by simpa using hp a b)
    ((cohomologyZeroEquiv T).symm.hasEigenvalue he)).2

end Converse

variable {m n a b : ℕ}

/-- The converse to the weight criterion. A nonzero pairing would give the eigenvalue
q times the twisting scalar on the top compactly supported cohomology. -/
theorem smallPairings_of_weight_two (hq : q % 4 = 1) {w : K} (hw : w ≠ 0)
    (ha : (left ι w m n hw).IsLisse)
    (h : ((product ι w m n a b hw ha).compactlySupportedCohomology 2).HasWeightsAtMost ι
      (Nat.card K) (-1)) : SmallPairings ι w m n a b hw := by
  intro ha' c hc f
  by_contra hn
  have he := top_eigen _ _ ha' (right_lisse ι w hq a b hw) c f hn
  have hu := h _ he
  rw [div_inv_eq_mul, map_mul, map_natCast, norm_mul, Complex.norm_natCast] at hu
  have hq' : 0 < (Nat.card K : ℝ) := by exact_mod_cast Nat.card_pos
  have eq : (Nat.card K : ℝ) ^ ((-1 : ℝ) / 2) =
      Nat.card K * (Nat.card K : ℝ) ^ ((-3 : ℝ) / 2) := by
    rw [show (-1 : ℝ) / 2 = 1 + -3 / 2 by norm_num, Real.rpow_add hq', Real.rpow_one]
  exact (mul_lt_mul_of_pos_left hc hq').not_ge (hu.trans_eq eq)

private lemma product_first {w : K} (hw : w ≠ 0)
    (hl : (left ι w m n hw).IsLisse) :
    ((product ι w m n a b hw hl).compactlySupportedCohomology 1).HasWeightsAtMost ι
      (Nat.card K) (-1) := by
  have hm := (WeilComplex.isMixedOfWeightsAtMost_toComplex_iff _).mpr
    (product_mixed ι w (a := a) (b := b) hw hl)
  have h := hm.hasWeightsAtMostOver_compactlySupportedCohomology 1
  norm_num at h
  exact h

private lemma alt_le {X : Scheme.{0}} [X.Over (pt K)] [LocallyOfFiniteType (X ↘ pt K)]
    [QuasiCompact (X ↘ pt K)] [IsSeparated (X ↘ pt K)] (D : WeilSheaf K 2 X)
    (M N : FrobeniusModule.{1} E)
    (hm : M.HasWeightsAtMost ι (Nat.card K) (-1))
    (hn : N.HasWeightsAtMost ι (Nat.card K) (-1)) (r : ℕ)
    (h : altTrace D r = LinearMap.trace E _ (M.frobeniusEnd ^ r) -
      LinearMap.trace E _ (N.frobeniusEnd ^ r)) :
    ‖ι (altTrace D r)‖ ≤
      (Module.finrank E M.carrier + Module.finrank E N.carrier : ℝ) / Real.sqrt q ^ r := by
  have ht := (norm_sub_le ..).trans (add_le_add
    (hm.norm_map_trace_frobeniusEnd_pow_le r) (hn.norm_map_trace_frobeniusEnd_pow_le r))
  rw [← map_sub, ← add_mul, Nat.card_eq_fintype_card, neg_div,
    Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow, inv_pow, ← div_eq_mul_inv] at ht
  rwa [h]

omit [Fact (ringChar K ≠ 2)] in
private lemma weight_of_alt (M N : FrobeniusModule.{1} E) (C : ℝ)
    (hn : N.HasWeightsAtMost ι (Nat.card K) (-1))
    (hb : ∀ r : ℕ, r ≠ 0 →
      ‖ι (LinearMap.trace E _ (M.frobeniusEnd ^ r) -
        LinearMap.trace E _ (N.frobeniusEnd ^ r))‖ ≤ C / Real.sqrt q ^ r) :
    M.HasWeightsAtMost ι (Nat.card K) (-1) := by
  rw [Nat.card_eq_fintype_card]
  apply weight_of_bound ι _ (C + Module.finrank E N.carrier)
  intro r hr
  have h := hn.norm_map_trace_frobeniusEnd_pow_le r
  rw [Nat.card_eq_fintype_card, neg_div, Real.rpow_neg (by positivity),
    ← Real.sqrt_eq_rpow, inv_pow, ← div_eq_mul_inv] at h
  have ht := hb r hr
  rw [map_sub] at ht
  rw [add_div]
  exact (norm_le_norm_sub_add _ _).trans (add_le_add ht h)

private lemma raw_ext_inv (hq : q % 4 = 1) {r : ℕ} (hr : r ≠ 0)
    (m n : ℕ) (x : (L r)ˣ) :
    extFn (rawProduct K ι m n 0) r x⁻¹ = extFn (rawProduct K ι m n 0) r x := by
  let A := legendreKernel K 2 ι
  have ha (y : (L r)ˣ) : extFn A.extend r y⁻¹ = extFn A.extend r y := by
    have : Fact (ringChar (L r) ≠ 2) :=
      ⟨Basic.ringChar_ne_two_of_card_mod_four (extension_card hq hr)⟩
    rw [extFn, extFn, trace_signed_extension ι hr, trace_signed_extension ι hr,
      signed_inv ι (extension_card hq hr)]
  have hb (y : (L r)ˣ) :
      extFn (quadTwist A).extend r y⁻¹ = extFn (quadTwist A).extend r y := by
    rw [trace_extension_twist _ hr, trace_extension_twist _ hr, ha,
      Units.val_inv_eq_inv_val, ← MulChar.inv_apply', (quadraticChar_isQuadratic _).inv]
  have hi (B : Kernel K 2) (hB : ∀ y, extFn B.extend r y⁻¹ = extFn B.extend r y)
      (C : WeilComplex K 2 G) (hC : ∀ y, extFn C r y⁻¹ = extFn C r y) (i : ℕ) (z : (L r)ˣ) :
      extFn (iteratedMultConv (List.replicate i B) C) r z⁻¹ =
        extFn (iteratedMultConv (List.replicate i B) C) r z := by
    induction i generalizing z with
    | zero => exact hC z
    | succ i ih =>
      rw [extFn, extFn, List.replicate_succ, iteratedMultConv, List.foldr_cons,
        traceFunction_multConv _ _ hr, traceFunction_multConv _ _ hr]
      refine Fintype.sum_equiv (Equiv.inv _) _ _ fun y => ?_
      simp only [Equiv.inv_apply, inv_inv]
      rw [show z⁻¹ * y⁻¹ = (z * y)⁻¹ by rw [mul_inv]]
      exact congrArg₂ (· * ·) (hB y).symm (ih (z * y))
  exact hi A ha _ (hi (quadTwist A) hb (unitComplex K 2) (by
    intro y
    simp [extFn, traceFunction_unitComplex K hr]) n) m x

omit [Fact (ringChar K ≠ 2)] in
private lemma interior_as_pair [DecidableEq K] {w : K} (hw : w ≠ 0) (f g : Kˣ → E) :
    ι (interiorSum w f g) = pairSum w (ι ∘ f) (ι ∘ g) := by
  rw [interiorSum, map_sum, pairSum]
  refine sum_congr rfl fun t ht => ?_
  obtain ⟨u, v, hu, hv, -, -⟩ := at_interior hw ht
  rw [← hu, ← hv, value_coe, value_coe, unitAt_val, unitAt_val, map_mul]
  rfl

private lemma reverse_alt (hq : q % 4 = 1) {w : K} (hw : w ≠ 0)
    (hl : (left ι w m n hw).IsLisse) (hr : (left ι w a b hw).IsLisse)
    {r : ℕ} (h : r ≠ 0) :
    ι (altTrace (product ι w m n a b hw hl) r) =
      ι (altTrace (product ι w a b m n hw hr) r) := by
  have hw' := (_root_.map_ne_zero (algebraMap K (L r))).mpr hw
  have hc : ι (ε m n * ε a b) ≠ 0 := by simp [ε]
  apply mul_left_cancel₀ hc
  have : Fact (ringChar (L r) ≠ 2) :=
    ⟨Basic.ringChar_ne_two_of_card_mod_four (extension_card hq h)⟩
  rw [← map_mul, ← map_mul, product_trace ι w hw hl hq h, mul_comm (ε m n),
    product_trace ι w hw hr hq h, interior_as_pair ι hw', interior_as_pair ι hw']
  exact reverse_pair hw' _ _ (fun x => congrArg ι (raw_ext_inv ι hq h m n x))
    (fun x => congrArg ι (raw_ext_inv ι hq h a b x))

/-- The weight cutoff on morphisms is equivalent to square root cancellation over
every finite extension. The constant may depend on the sheaves and on the parameter. -/
theorem smallPairings_iff_trace_bound (hq : q % 4 = 1) {w : K} (hw : w ≠ 0)
    (hl : (left ι w m n hw).IsLisse) :
    SmallPairings ι w m n a b hw ↔ ∃ C : ℝ, ∀ r : ℕ, r ≠ 0 →
      ‖ι (altTrace (product ι w m n a b hw hl) r)‖ ≤ C / Real.sqrt q ^ r := by
  let D := product ι w m n a b hw hl
  let H := fun i => D.compactlySupportedCohomology i
  have h₁ := product_first ι (a := a) (b := b) hw hl
  have hh (r : ℕ) (h : r ≠ 0) :=
    product_expansion ι w hw hl (right_lisse ι w hq a b hw) h
  constructor
  · intro hs
    refine ⟨Module.finrank E (H 2).carrier + Module.finrank E (H 1).carrier, fun r h => ?_⟩
    exact alt_le ι D _ _ (weight_two ι w hq hw hl hs) h₁ r (hh r h)
  rintro ⟨C, hc⟩
  apply smallPairings_of_weight_two ι hq hw hl
  apply weight_of_alt ι _ _ C h₁
  intro r h
  rw [← hh r h]
  exact hc r h

theorem smallPairings_swap (hq : q % 4 = 1) {w : K} (hw : w ≠ 0)
    (hs : SmallPairings ι w m n a b hw) : SmallPairings ι w a b m n hw := by
  have hl := left_lisse ι w hq m n hw
  have hr := left_lisse ι w hq a b hw
  obtain ⟨C, hc⟩ := (smallPairings_iff_trace_bound ι hq hw hl).mp hs
  refine (smallPairings_iff_trace_bound ι hq hw hr).mpr ⟨C, fun r h => ?_⟩
  rw [← reverse_alt ι hq hw hl hr h]
  exact hc r h

/-- For cubics both lower terms are linear, so exactly the top comparison remains. -/
theorem pairingsBelow_cubic_iff (hq : q % 4 = 1) {w : K} (hw : w ≠ 0) (he : 4 * w ≠ 1)
    (hl : m + n = 3) (hr : a + b = 3) :
    PairingsBelow ι w hw m n a b ↔ SmallPairings ι w m n a b hw := by
  rw [pairingsBelow_cubic_right_iff ι w hq hw he hr]
  refine ⟨fun h => h m n ⟨le_rfl, rfl⟩ ⟨le_rfl, rfl⟩, ?_⟩
  intro h i j hi hj
  unfold Lower at hi hj
  by_cases hi' : i + j = 1
  · exact smallPairings_swap ι hq hw (smallPairings_linear ι w hq hw he a b hi')
  obtain ⟨rfl, rfl⟩ : i = m ∧ j = n := by omega
  exact h

theorem witness_pairings_iff (hq : q % 4 = 1) {w : K} (hw : w ≠ 0) (he : 4 * w ≠ 1) :
    PairingsBelow ι w hw 2 1 2 1 ↔ SmallPairings ι w 2 1 2 1 hw :=
  pairingsBelow_cubic_iff ι hq hw he rfl rfl

/-- One raw comparison suffices for the entire cubic contraction. -/
theorem abs_conicMass_cubic_of_top [DecidableEq K] (hq : q % 4 = 1) {w : K}
    (hw : w ≠ 0) (h₁ : w ≠ 1) (he : 4 * w ≠ 1) (hl : m + n = 3) (hr : a + b = 3)
    (hp : SmallPairings ι w m n a b hw) :
    |conicMass (AppendixASheaf.mellinKernel K hq m n)
      (AppendixASheaf.mellinKernel K hq a b) w| ≤ 5088 / Real.sqrt q :=
  abs_conicMass_cubic_of_pairings hq ι hl hr hw h₁ he
    ((pairingsBelow_cubic_iff ι hq hw he hl hr).mpr hp)

section Twist

section Operators

variable [DecidableEq K]

private def convolution (f g : Kˣ → E) (z : Kˣ) := ∑ x, f x * g (z * x⁻¹)

private def twist (f : Kˣ → E) (x : Kˣ) : E := quadraticChar K x.val * f x

omit [Fact (ringChar K ≠ 2)] in
private lemma convolution_commutes (f g : Kˣ → E) :
    Function.Commute (convolution f) (convolution g) := by
  intro h
  funext z
  simp only [convolution, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  rw [mul_right_comm z, mul_left_comm]

omit [Fact (ringChar K ≠ 2)] in
private lemma twice (f : Kˣ → E) : twist (twist f) = f := by
  funext x
  rw [twist, twist, ← mul_assoc, ← sq, ← Int.cast_pow, quadraticChar_sq_one x.ne_zero,
    Int.cast_one, one_mul]

omit [Fact (ringChar K ≠ 2)] in
private lemma twist_action (f : Kˣ → E) :
    Function.Semiconj twist (convolution f) (convolution (twist f)) := by
  intro g
  funext z
  rw [twist, convolution, convolution, Finset.mul_sum]
  refine sum_congr rfl fun x _ => ?_
  have h : quadraticChar K z.val = quadraticChar K x.val * quadraticChar K (z * x⁻¹).val := by
    rw [← map_mul, ← Units.val_mul, mul_left_comm, mul_inv_cancel, mul_one]
  rw [twist, twist, h, Int.cast_mul]
  ring

omit [Fact (ringChar K ≠ 2)] in
private lemma twist_iterations (f g : Kˣ → E) (hg : twist g = g) (i j : ℕ) :
    (convolution f)^[j] ((convolution (twist f))^[i] g) =
      twist ((convolution f)^[i] ((convolution (twist f))^[j] g)) := by
  rw [(twist_action f).iterate_right i _, (twist_action (twist f)).iterate_right j _,
    twice, hg]
  exact (convolution_commutes f (twist f)).iterate_iterate j i g

end Operators

private lemma ext_iterate {r : ℕ} (hr : r ≠ 0) (B : Kernel K 2) (C : WeilComplex K 2 G)
    (i : ℕ) : extFn (iteratedMultConv (List.replicate i B) C) r =
      (convolution (extFn B.extend r))^[i] (extFn C r) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply', ← ih]
    funext z
    rw [List.replicate_succ, iteratedMultConv, List.foldr_cons, extFn,
      traceFunction_multConv _ _ hr]
    rfl

private lemma ext_flip {r : ℕ} (hr : r ≠ 0) (m n : ℕ) :
    extFn (rawProduct K ι n m 0) r = twist (extFn (rawProduct K ι m n 0) r) := by
  let A := legendreKernel K 2 ι
  have ht : extFn (quadTwist A).extend r = twist (extFn A.extend r) :=
    funext (trace_extension_twist A hr)
  have hg : twist (extFn (phasePower K ι 0) r) = extFn (phasePower K ι 0) r := by
    funext z
    change twist (extFn (unitComplex K 2) r) z = extFn (unitComplex K 2) r z
    by_cases hz : z = 1 <;> simp [twist, extFn, traceFunction_unitComplex K hr, hz]
  unfold rawProduct
  simp only [ext_iterate hr]
  rw [ht]
  exact twist_iterations _ _ hg m n

omit [Fact (ringChar K ≠ 2)] in
private lemma interior_twist [DecidableEq K] {w : K} (hw : w ≠ 0) (f g : Kˣ → E) :
    interiorSum w (twist f) (twist g) = (quadraticChar K w : E) * interiorSum w f g := by
  rw [interiorSum, interiorSum, Finset.mul_sum]
  refine sum_congr rfl fun t ht => ?_
  obtain ⟨u, v, hu, hv, -, -⟩ := at_interior hw ht
  obtain ⟨ht₀, hv₀⟩ := (mem_filter.mp (mem_filter.mp ht).1).2
  have he : quadraticChar K u.val * quadraticChar K v.val = quadraticChar K w := by
    rw [← map_mul, hu, hv, div_mul_cancel₀ _ hv₀, map_mul, quadraticChar_sq_one' ht₀, mul_one]
  rw [← hu, ← hv, value_coe, value_coe, value_coe, value_coe, twist, twist, ← he, Int.cast_mul]
  ring

end Twist

private lemma flip_alt (hq : q % 4 = 1) {w : K} (hw : w ≠ 0)
    (hl : (left ι w m n hw).IsLisse) (hr : (left ι w n m hw).IsLisse)
    {r : ℕ} (h : r ≠ 0) :
    ‖ι (altTrace (product ι w m n a b hw hl) r)‖ =
      ‖ι (altTrace (product ι w n m b a hw hr) r)‖ := by
  let z := algebraMap K (L r) w
  have hz : z ≠ 0 := (_root_.map_ne_zero _).mpr hw
  have he : ‖ι (quadraticChar (L r) z : E)‖ = 1 := by
    have h' : ‖ι (quadraticChar (L r) z : E)‖ ^ 2 = 1 := by
      rw [← norm_pow, ← map_pow, ← Int.cast_pow, quadraticChar_sq_one hz, Int.cast_one,
        map_one, norm_one]
    nlinarith [norm_nonneg (ι (quadraticChar (L r) z : E))]
  have ht := product_trace ι w (a := b) (b := a) hw hr hq h
  rw [ext_flip ι h m n, ext_flip ι h a b, interior_twist hz,
    ← product_trace ι w hw hl hq h] at ht
  have hc := congrArg (fun v => ‖ι v‖) ht
  simp only [map_mul, norm_mul] at hc
  rw [he, one_mul] at hc
  simpa [ε] using hc.symm

theorem smallPairings_flip (hq : q % 4 = 1) {w : K} (hw : w ≠ 0)
    (hs : SmallPairings ι w m n a b hw) : SmallPairings ι w n m b a hw := by
  have hl := left_lisse ι w hq m n hw
  have hr := left_lisse ι w hq n m hw
  obtain ⟨C, hc⟩ := (smallPairings_iff_trace_bound ι hq hw hl).mp hs
  refine (smallPairings_iff_trace_bound ι hq hw hr).mpr ⟨C, fun r h => ?_⟩
  rw [← flip_alt ι hq hw hl hr h]
  exact hc r h

private lemma small_right (hq : q % 4 = 1) {w : K} (hw : w ≠ 0) (h₁ : w ≠ 1)
    (he : 4 * w ≠ 1) (m n : ℕ) (hd : a + b ≤ 2) : SmallPairings ι w m n a b hw := by
  by_cases h : a + b = 0
  · have hl := left_lisse ι w hq m n hw
    have hr := product_rank ι w hw hl (right_lisse ι w hq a b hw) hq
    simp only [size, h, mul_zero, Nat.le_zero] at hr
    have := Module.finrank_zero_iff.mp hr
    apply smallPairings_of_weight_two ι hq hw hl
    intro z hz
    obtain ⟨v, hv⟩ := hz.exists_hasEigenvector
    exact False.elim (hv.2 (Subsingleton.elim _ _))
  by_cases h' : a + b = 1
  · exact smallPairings_linear ι w hq hw he m n h'
  by_cases ha : a = 0
  · obtain ⟨rfl, rfl⟩ : a = 0 ∧ b = 2 := by omega
    exact smallPairings_flip ι hq hw
      (smallPairings_quadratic ι w hq hw he h₁ n m (.inl ⟨rfl, rfl⟩))
  exact smallPairings_quadratic ι w hq hw he h₁ m n (by omega)

theorem smallPairings_low (hq : q % 4 = 1) {w : K} (hw : w ≠ 0) (h₁ : w ≠ 1)
    (he : 4 * w ≠ 1) (hd : m + n ≤ 2 ∨ a + b ≤ 2) : SmallPairings ι w m n a b hw := by
  rcases hd with h | h
  · exact smallPairings_swap ι hq hw (small_right ι hq hw h₁ he a b h)
  exact small_right ι hq hw h₁ he m n h

/-- At arbitrary degrees only the comparisons of two degrees at least three remain. -/
theorem pairingsBelow_iff_ge_three (hq : q % 4 = 1) {w : K} (hw : w ≠ 0) (h₁ : w ≠ 1)
    (he : 4 * w ≠ 1) :
    PairingsBelow ι w hw m n a b ↔
      ∀ i j r s, Lower m i → Lower n j → Lower a r → Lower b s →
        3 ≤ i + j → 3 ≤ r + s → SmallPairings ι w i j r s hw := by
  refine ⟨fun h i j r s hi hj hr hs _ _ => h i j r s hi hj hr hs, ?_⟩
  intro h i j r s hi hj hr hs
  by_cases hd : i + j ≤ 2 ∨ r + s ≤ 2
  · exact smallPairings_low ι hq hw h₁ he hd
  exact h i j r s hi hj hr hs (by omega) (by omega)

end Geometry

section Energy

variable [DecidableEq K] {a b c d : ℕ}
local notation "k" => AppendixASheaf.mellinKernel K
local notation "q" => (Fintype.card K : ℝ)

private lemma linear_side (hq : Fintype.card K % 4 = 1) (hd : c + d = 1)
    {w : K} (hw : w ≠ 0) (h₁ : w ≠ 1) (he : 4 * w ≠ 1) (a b : ℕ) :
    |conicMass (k hq a b) (k hq c d) w| ≤ 8 * 5 ^ (a + b + (c + d)) / Real.sqrt q := by
  have : Fact (ringChar K ≠ 2) := ⟨Basic.ringChar_ne_two_of_card_mod_four hq⟩
  have hi := linear_interior hq hw h₁ he a b hd
  refine (mass_bound hq hw (B := 2) (by norm_num) (kernel_norm hq a b) hi
    (linear_sup hq hd)).trans ?_
  rw [hd, pow_succ]
  apply div_le_div_of_nonneg_right _ (by positivity)
  linarith [show 0 ≤ (5 : ℝ) ^ (a + b) by positivity]

theorem abs_conicMass_hasLinear (hq : Fintype.card K % 4 = 1) (h : a + b = 1 ∨ c + d = 1)
    {w : K} (hw : w ≠ 0) (h₁ : w ≠ 1) (he : 4 * w ≠ 1) :
    |conicMass (k hq a b) (k hq c d) w| ≤ 8 * 5 ^ (a + b + (c + d)) / Real.sqrt q := by
  rcases h with h | h
  · rw [conicMass_symm hq, add_comm (a + b)]
    exact linear_side hq h hw h₁ he c d
  exact linear_side hq h hw h₁ he a b

private lemma constant_side (hq : Fintype.card K % 4 = 1) {w : K} (hw : w ≠ 0)
    (he : 4 * w ≠ 1) (a b : ℕ) :
    |conicMass (k hq a b) (k hq 0 0) w| ≤ 8 * 5 ^ (a + b + (0 + 0)) / Real.sqrt q := by
  have h₂ := Ring.two_ne_zero (Basic.ringChar_ne_two_of_card_mod_four hq)
  have h₄ : (4 : K) ≠ 0 := by rw [show (4 : K) = 2 ^ 2 by ring]; exact pow_ne_zero _ h₂
  let u := Units.mk0 _ (mul_ne_zero h₄ hw)
  have hu : u ≠ 1 := fun h => he (congrArg Units.val h)
  have hd : k hq 0 0 = unitDelta :=
    Row5WitnessConicClosurePush.kernel_ext (by rw [zero_op hq, convMat_unitDelta])
  have hv : conicV w 2 = 1 := by unfold conicV; ring
  rw [conicMass_eq_correlation hq _ _ hw, abs_mul, Row5WitnessConicClosurePush.abs_char_unit hw,
    one_mul, conicCorrelation, sum_eq_single 2]
  · rw [hv, div_one, show w * 2 ^ 2 = u.val by change _ = 4 * w; ring, extendKernel_unit,
      hd, ← Units.val_one, extendKernel_unit, unitDelta, ite_eq_left rfl, mul_one]
    refine (abs_mellinKernel_off_one hq a b u hu).trans ?_
    apply div_le_div_of_nonneg_right _ (by positivity)
    simp only [Nat.add_zero]
    exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  · intro t ht ht'
    obtain ⟨ht₀, hv₀⟩ := (mem_filter.mp ht).2
    let v := Units.mk0 _ hv₀
    have hn : v ≠ 1 := by
      intro h
      have h' : conicV w t = 1 := congrArg Units.val h
      unfold conicV at h'
      exact mul_ne_zero (mul_ne_zero hw ht₀) (sub_ne_zero.mpr ht') (by linear_combination h')
    rw [hd, show conicV w t = v.val from rfl, extendKernel_unit unitDelta, unitDelta,
      ite_eq_right hn, mul_zero]
  intro h
  exact (h (mem_filter.mpr ⟨mem_univ _, h₂, by rw [hv]; exact one_ne_zero⟩)).elim

theorem abs_conicMass_low (hq : Fintype.card K % 4 = 1) (h : a + b ≤ 2 ∨ c + d ≤ 2)
    {w : K} (hw : w ≠ 0) (h₁ : w ≠ 1) (he : 4 * w ≠ 1) :
    |conicMass (k hq a b) (k hq c d) w| ≤ 8 * 5 ^ (a + b + (c + d)) / Real.sqrt q := by
  by_cases hl : a + b = 1 ∨ c + d = 1
  · exact abs_conicMass_hasLinear hq hl hw h₁ he
  by_cases hq' : a + b = 2 ∨ c + d = 2
  · exact abs_conicMass_hasQuadratic hq hq' hw h₁ he
  rcases (show (a = 0 ∧ b = 0) ∨ (c = 0 ∧ d = 0) by omega) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [conicMass_symm hq, add_comm (0 + 0)]
    exact constant_side hq hw he c d
  exact constant_side hq hw he a b

end Energy

abbrev IsLinearSideInvertedPair := InvertedPair (fun r s => r = 1 ∨ s = 1)

theorem openWordCancellationOn_linearSideInvertedPair :
    OpenWordCancellationOn IsLinearSideInvertedPair := by
  apply openWordCancellationOn_pair_of_energy
  intro F _ _ _ hq a b c d h
  exact energy_bound hq fun _ hw h₁ he => abs_conicMass_hasLinear hq h hw h₁ he

/-- By swapping the blocks and twisting both, the sixteen ordered comparisons reduce
to six. The first exponents of the two representatives are (3,3), (3,2), (3,1),
(3,0), (2,2) and (2,1). -/
def SixCubicComparisons : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] [Fact (ringChar F ≠ 2)] (_hq : Fintype.card F % 4 = 1)
    (a b c d : ℕ), a + b = 3 → c + d = 3 → c ≤ a → 3 ≤ a + c →
      ∀ w : F, ∀ hw : w ≠ 0, w ≠ 1 → 4 * w ≠ 1 →
        ∃ ι : PadicAlgCl 2 →+* ℂ, SmallPairings ι w a b c d hw

theorem cubicPairings_iff_six : CubicPairings ↔ SixCubicComparisons := by
  constructor
  · intro h F _ _ _ hq a b c d hl hr _ _ w hw h₁ he
    obtain ⟨ι, ht⟩ := h F hq a b c d hl hr w hw h₁ he
    exact ⟨ι, (pairingsBelow_cubic_iff ι hq hw he hl hr).mp ht⟩
  intro h F _ _ _ hq a b c d hl hr w hw h₁ he
  have hs (i j r s : ℕ) (hi : i + j = 3) (hr : r + s = 3) (hs : 3 ≤ i + r) :
      ∃ ι : PadicAlgCl 2 →+* ℂ, SmallPairings ι w i j r s hw := by
    rcases le_total r i with h' | h'
    · exact h F hq i j r s hi hr h' hs w hw h₁ he
    obtain ⟨ι, ht⟩ := h F hq r s i j hr hi h' (by omega) w hw h₁ he
    exact ⟨ι, smallPairings_swap ι hq hw ht⟩
  by_cases hc : 3 ≤ a + c
  · obtain ⟨ι, ht⟩ := hs a b c d hl hr hc
    exact ⟨ι, (pairingsBelow_cubic_iff ι hq hw he hl hr).mpr ht⟩
  obtain ⟨ι, ht⟩ := hs b a d c (by omega) (by omega) (by omega)
  exact ⟨ι, (pairingsBelow_cubic_iff ι hq hw he hl hr).mpr (smallPairings_flip ι hq hw ht)⟩

theorem openWordCancellationOn_cubicInvertedPair_of_six (hp : SixCubicComparisons) :
    OpenWordCancellationOn IsCubicInvertedPair :=
  openWordCancellationOn_cubicInvertedPair_of_pairings (cubicPairings_iff_six.mpr hp)

/-- Only the raw (2,1) against (2,1) comparison is needed for the witness. -/
def WitnessTopComparison : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] [Fact (ringChar F ≠ 2)] (_hq : Fintype.card F % 4 = 1),
    3 < ringChar F → ∀ w : F, ∀ hw : w ≠ 0, w ≠ 1 → 4 * w ≠ 1 →
      ∃ ι : PadicAlgCl 2 →+* ℂ, SmallPairings ι w 2 1 2 1 hw

theorem witnessPairings_iff_top : WitnessPairings ↔ WitnessTopComparison := by
  constructor
  · intro H F _ _ _ hq h w hw h₁ he
    obtain ⟨ι, hp⟩ := H F hq h w hw h₁ he
    exact ⟨ι, (witness_pairings_iff ι hq hw he).mp hp⟩
  intro H F _ _ _ hq h w hw h₁ he
  obtain ⟨ι, hp⟩ := H F hq h w hw h₁ he
  exact ⟨ι, (witness_pairings_iff ι hq hw he).mpr hp⟩

theorem openWordCancellation_witness_of_top (hp : WitnessTopComparison) :
    OpenWordCancellationOn (fun w => w = postWave65BWitnessPath) :=
  openWordCancellation_postWave64BWitnessPath_of_pairings (witnessPairings_iff_top.mpr hp)

abbrev IsLowDegreeInvertedPair := InvertedPair (fun r s => r ≤ 2 ∨ s ≤ 2)

theorem openWordCancellationOn_lowDegreeInvertedPair :
    OpenWordCancellationOn IsLowDegreeInvertedPair := by
  apply openWordCancellationOn_pair_of_energy
  intro F _ _ _ hq a b c d h
  exact energy_bound hq fun _ hw h₁ he => abs_conicMass_low hq h hw h₁ he

section Residual

def IsPostWave66BResidualMellinOnlyPath (w : OpenPath) : Prop :=
  IsPostWave65BResidualMellinOnlyPath w ∧ ¬ IsLowDegreeInvertedPair w

/-- Every new removal follows from a uniform estimate on a whole family of paths. -/
theorem lowDegree_triple_removed (a b c d m n : ℕ) (h : a + b ≤ 2 ∨ c + d ≤ 2) :
    ¬ IsPostWave66BResidualMellinOnlyPath [.mellin m n, markStep permRr, .mellin a b,
      markStep permRr, .mellin c d, markStep (permRr * permRj)] :=
  fun hr => hr.2 (triple_of_degrees h m n)

theorem postWave66BResidual_iff {w : OpenPath} :
    IsPostWave66BResidualMellinOnlyPath w ↔
      Row5CombinedWave60ResidualPush.IsPostWave61CombinedResidualMellinOnlyPath w ∧
        ¬ IsLowDegreeInvertedPair w := by
  rw [IsPostWave66BResidualMellinOnlyPath, postWave65BResidual_iff]
  refine ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, fun he => h.2 ?_⟩, h.2⟩⟩
  refine RotClosure.mono ?_ he
  rintro _ ⟨p, r, s, z, a, b, c, d, i, j, l, t, u, v, x, y, hw, hd, hr⟩
  exact ⟨p, r, s, z, a, b, c, d, i, j, l, t, u, v, x, y, hw, by omega, hr⟩

theorem openWordCancellationOn_mellinOnly_of_postWave66BResidual
    (hmarg : Mellin.MellinMarginalStmt)
    (hres : OpenWordCancellationOn IsPostWave66BResidualMellinOnlyPath) :
    MellinOnlyOpenWordCancellationStmt := by
  apply openWordCancellationOn_mellinOnly_of_postWave65BResidual hmarg
  refine (openWordCancellationOn_or openWordCancellationOn_lowDegreeInvertedPair
    hres).mono fun w hw => ?_
  exact (em (IsLowDegreeInvertedPair w)).imp_right fun hn => ⟨hw, hn⟩

theorem cliqueBound_c68634297_of_marginal_and_postWave66BResidual
    (hmarg : Mellin.MellinMarginalStmt)
    (hres : OpenWordCancellationOn IsPostWave66BResidualMellinOnlyPath) :
    paleyCliqueConst ≤ ((Real.sqrt (4 * (35330 / 100000 : ℝ) / 3) : ℝ) : EReal) ∧
      Real.sqrt (4 * (35330 / 100000 : ℝ) / 3) < (68634297 / 100000000 : ℝ) :=
  cliqueBound_c68634297_of_mellinOnly_openWord
    (openWordCancellationOn_mellinOnly_of_postWave66BResidual hmarg hres)

theorem cliqueBound_c68030_of_marginal_and_postWave66BResidual
    (hmarg : Mellin.MellinMarginalStmt)
    (hres : OpenWordCancellationOn IsPostWave66BResidualMellinOnlyPath) :
    paleyCliqueConst < ((68030 / 100000 : ℝ) : EReal) :=
  paleyCliqueConst_lt_68030_of_mellinOnly_openWord_and_modelEdge
    (openWordCancellationOn_mellinOnly_of_postWave66BResidual hmarg hres)
    Row6FiberUniformAndShardCertPush.row6ModelEdgeStmt_unconditional

theorem postWave66BResidual_frozen_statement (hmarg : Mellin.MellinMarginalStmt)
    (hres : OpenWordCancellationOn IsPostWave66BResidualMellinOnlyPath) :
    frozenStatement (cliqueBound_c68634297_of_marginal_and_postWave66BResidual hmarg hres) =
    (paleyCliqueConst ≤ ((Real.sqrt (4 * (35330 / 100000 : ℝ) / 3) : ℝ) : EReal) ∧
      Real.sqrt (4 * (35330 / 100000 : ℝ) / 3) < (68634297 / 100000000 : ℝ)) := rfl

theorem postWave66BResidual_row6_frozen_statement (hmarg : Mellin.MellinMarginalStmt)
    (hres : OpenWordCancellationOn IsPostWave66BResidualMellinOnlyPath) :
    frozenStatement (cliqueBound_c68030_of_marginal_and_postWave66BResidual hmarg hres) =
      (paleyCliqueConst < ((68030 / 100000 : ℝ) : EReal)) := rfl

end Residual

abbrev postWave66BWitnessPath : OpenPath := postWave65BWitnessPath

theorem postWave66BWitnessPath_survives :
    IsMellinOnlyPath postWave66BWitnessPath ∧ AdmissibleOpenPath postWave66BWitnessPath ∧
      IsPostWave66BResidualMellinOnlyPath postWave66BWitnessPath := by
  obtain ⟨hm, ha, hw⟩ := postWave65BWitnessPath_survives
  refine ⟨hm, ha, hw, ?_⟩
  rintro ⟨x, y, h, p, r, s, z, a, b, c, d, i, j, l, t, u, v, g, f, eq, hd, _⟩
  change postWave65BWitnessPath = _ at h
  have hm : OpenLetter.mellin a b ∈ postWave65BWitnessPath ∧
      OpenLetter.mellin c d ∈ postWave65BWitnessPath := by
    rw [h, List.mem_append, List.mem_append, or_comm, ← List.mem_append, eq]
    constructor
    · simp
    rw [or_comm, ← List.mem_append, eq]
    simp
  simp [postWave65BWitnessPath, postWave64BWitnessPath] at hm
  omega

end Paley.Arithmetic.Row5CubicPairingsClosurePush
