/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.FreeProb.Row12CubicAndLeftEdgeCancellation
public import Paley.FreeProb.Row12QuadThreeAndMarkedTwoOne
public import Paley.FreeProb.Row12TriangleAndFourCycle
import all Paley.FreeProb.Row12CubicAndLeftEdgeCancellation
import all Paley.FreeProb.Row12TriangleAndFourCycle
import all Paley.FreeProb.Row12SingleMarkPairCancellation
import all Paley.Arithmetic.MellinConvSquareWeightDropSeal
import all Paley.Arithmetic.LegendreSymPowerEuler
import all Paley.Arithmetic.Toolkit.MultiStepDilatedChains
import all Paley.Arithmetic.Toolkit.DilatedLegendreChains
import all Paley.Arithmetic.MellinParityAndKatzMonodromy
import all Paley.Arithmetic.NecklaceKatzSealing
import Mathlib.Topology.Algebra.Group.SubmonoidClosure
import Mathlib.Tactic

/-!
# Four centered vertices in Row 12

Both middle convolutions have the same moving puncture. We test their product
against the symmetric powers of the Legendre sheaf on the common open.

Write c(m) for the dimension of top cohomology with the m-th symmetric power
and the endomorphism sheaf of one side. Along a recurrent filter of extension
degrees, these are the Chebyshev moments of the squared absolute trace.
Schur gives c(0) ≤ 1 and rank gives finite support. If m > 0 is the last
nonzero degree, positivity of two explicit squares forces c(0) = c(2) = 1.
Shifting the filter by one gives moments for the normalized Frobenius traces.
The second must then be +1. The alternative would make the second ordinary
moment zero, contradicting finite support via the Chebyshev recurrence.

If neither side has a positive-degree term, positivity applied to both sides
together rules out every mixed term of positive degree. Otherwise the second
moment test on a side pays for the whole row. Summing these tests in the
opposite order uses the exact energy identity for quadratic convolution.
This bounds the total contribution without assuming pointwise vanishing.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

noncomputable section

namespace Paley.FreeProb.Row12FourCycleTopAveragePush

open Paley.Spectral Paley.Quartet Matrix Filter Topology Finset
open Row12CenteredCycleExpansionPush Row12GrowingShiftedMomentsBridge
open Row12SecondMomentPush Row12FromOpenWordBridge ChartToOpenPathComparison
open FiveFaceCliqueBridge TwoCopiesRowLimitBridge Row12TwoCopyOperatorBridge
open Row12SpectralTailAndAnchorBridge Row12IndependentMarkBridge Row12DistinctTripleRepair
open CliqueFrameArithmeticBridge QuartetFreeMoments Row10AndRow7OpenWordBridge
open Row12BothEdgesCancellationPush AmalgamatedCentering
open Row12ChebyshevBasisAndMarkedTwoReductionPush Row12CubicAndLeftEdgeCancellationPush
open Row12QuadThreeAndMarkedTwoOnePush Row12TriangleAndFourCyclePush
open Paley.Arithmetic LegendreSymPower
open scoped ComplexConjugate

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
local notation "Q" => (Fintype.card K : ℝ)
local notation "R" => Real.sqrt Q
local notation "T" => localSet K
local notation "M" => Bool × Bool

section Composition

variable (F : ℕ → Type) [∀ n, Field (F n)] [∀ n, Fintype (F n)] [∀ n, DecidableEq (F n)]
variable (hq : ∀ n, Fintype.card (F n) % 4 = 1)
variable (hgrow : Tendsto (fun n => Fintype.card (F n)) atTop atTop)

/-- The reduction before studying the individual degree-two traces. -/
def PostWave64CCancellation (hq : ∀ n, Fintype.card (F n) % 4 = 1) : Prop :=
  ∀ i j k l, ¬ rankGap i j k l →
    Tendsto (fun n ↦ topAverage (hq n) i j k l) atTop (𝓝 0)

include hgrow in
theorem postWave64CCancellation_iff_postWave63CCancellation :
    PostWave64CCancellation F hq ↔ PostWave63CCancellation F := by
  refine ⟨fun h ↦ ⟨tendsto_quadThree F hq hgrow, tendsto_markedTwo_one F hq hgrow,
    tendsto_triangle F hq hgrow, fun i j k l ↦ ?_⟩, fun h i j k l _ ↦
      (tendsto_four_iff_top F hq hgrow i j k l).mp (h.four i j k l)⟩
  by_cases g : rankGap i j k l
  · exact tendsto_four_of_rank F hq hgrow i j k l g
  exact (tendsto_four_iff_top F hq hgrow i j k l).mpr (h i j k l g)

include hgrow in
theorem postWave64CCancellation_iff :
    PostWave64CCancellation F hq ↔ ChebyshevBasisCancellation F :=
  (postWave64CCancellation_iff_postWave63CCancellation F hq hgrow).trans
    (postWave63CCancellation_iff F hq hgrow)

include hgrow in
theorem postWave64CCancellation_iff_cancellation :
    PostWave64CCancellation F hq ↔ Cancellation F :=
  (postWave64CCancellation_iff_postWave63CCancellation F hq hgrow).trans
    (postWave63CCancellation_iff_cancellation F hq hgrow)

end Composition

section Geometry

open AlgebraicGeometry CategoryTheory WeilSheaf FiniteField
open TameCurveBound LegendreSheaf NecklaceMC AppendixAColumnL2 AppendixATameFourier
open AppendixAL2 AppendixASheaf AppendixAS3 NecklaceSealing
open Row12SingleMarkPairCancellationPush

local notation "E" => PadicAlgCl 2
local notation "L" n:max => galoisExtension K n
attribute [local instance] extensionFintype extensionDecidableEq

variable [Fact (ringChar K ≠ 2)] {S : Finset K} {ι : E →+* ℂ}
local notation "Y" => puncturedAffineLine K S
local notation "Pt" n:max => Scheme.Hom.fieldPoints (Y ↘ Spec (CommRingCat.of K)) (L n)

-- Use one filter for all the unit eigenvalues. The shift by one recovers Frobenius.
private def powers (n : ℕ) : Circle → Circle := (id : Circle → Circle) ^ n

private def recurFilter : Filter ℕ := comap powers (𝓝 1) ⊓ atTop

private instance recur_ne : recurFilter.NeBot := by
  have h : MapClusterPt 1 atTop powers := mapClusterPt_one_atTop_pow _
  rwa [MapClusterPt, ClusterPt, ← Filter.push_pull', map_neBot_iff] at h

private lemma recur (z : ℂ) (hz : ‖z‖ = 1) (d : ℕ) :
    Tendsto (fun n ↦ z ^ (n + d)) recurFilter (𝓝 (z ^ d)) := by
  have h : Tendsto powers recurFilter (𝓝 1) := tendsto_iff_comap.mpr inf_le_left
  have e := (continuous_subtypeVal.tendsto _).comp
    ((continuous_apply (⟨z, mem_sphere_zero_iff_norm.mpr hz⟩ : Circle)).continuousAt.tendsto.comp h)
  have a : Tendsto (fun n : ℕ ↦ z ^ n) recurFilter (𝓝 1) := e
  simpa only [one_mul, pow_add] using a.mul_const (z ^ d)

private lemma grow (d : ℕ) : Tendsto (fun n ↦ n + d) recurFilter atTop :=
  (tendsto_add_atTop_nat d).mono_left inf_le_right

private def lead (A : Factor ι S) (d : ℕ) : ℂ :=
  ι (LinearMap.trace E _ ((A.sheaf.compactlySupportedCohomology 2).frobeniusEnd ^ d)) /
    (Fintype.card K : ℂ) ^ d

private def dim (A : Factor ι S) : ℕ :=
  Module.finrank E (A.sheaf.compactlySupportedCohomology 2).carrier

omit [DecidableEq K] in
private lemma lead_zero (A : Factor ι S) : lead A 0 = dim A := by
  simp [lead, dim, LinearMap.trace_one]

omit [DecidableEq K] in
private lemma lead_sum (A : Factor ι S) :
    ∃ z : Fin (dim A) → ℂ, (∀ a, ‖z a‖ = 1) ∧ ∀ d, lead A d = ∑ a, z a ^ d := by
  classical
  let B := A.sheaf.compactlySupportedCohomology 2
  have h₂ : B.IsPureOfWeight ι (Nat.card K) 2 := by
    have h := isPureOfWeightOver_compactlySupportedCohomology_two
      ι A.sheaf A.lisse A.pure
    rw [zero_add] at h
    exact h
  let W := B.frobeniusEnd.charpoly.roots
  let e : Fin (dim A) ≃ W := (Fintype.equivFinOfCardEq (show Fintype.card W = dim A by
    rw [Multiset.card_coe, LinearMap.card_roots_charpoly]; rfl)).symm
  refine ⟨fun a ↦ ι (e a : E) / (Fintype.card K : ℂ), fun a ↦ ?_, fun d ↦ ?_⟩
  · have h := h₂ (e a) ((Module.End.hasEigenvalue_iff_isRoot_charpoly _ _).mpr
      ((Polynomial.mem_roots (LinearMap.charpoly_monic _).ne_zero).mp
        (Multiset.count_pos.mp (Nat.zero_lt_of_lt (e a).snd.isLt))))
    rw [norm_div, h, Complex.norm_natCast, Nat.card_eq_fintype_card]
    norm_num [Fintype.card_ne_zero]
  rw [lead, LinearMap.trace_pow_eq_sum_pow_roots_charpoly, map_multiset_sum, Multiset.map_map]
  simp only [div_pow, ← sum_div]
  congr 1
  change (W.map _).sum = _
  rw [← Multiset.map_univ]
  exact (show _ = ∑ i : W, ι (i : E) ^ d by simp).trans
    (Equiv.sum_comp e (fun i ↦ ι (i : E) ^ d)).symm

omit [DecidableEq K] in
private lemma lead_limit (A : Factor ι S) (d : ℕ) :
    Tendsto (fun n ↦ ι (∑ᶠ y, A.sheaf.traceFunction (n + d) y) /
      (Fintype.card K : ℂ) ^ (n + d)) recurFilter (𝓝 (lead A d)) := by
  classical
  have ht : Tendsto (fun n ↦ lead A (n + d)) recurFilter (𝓝 (lead A d)) := by
    obtain ⟨z, hz, he⟩ := lead_sum A
    simp only [he]
    exact tendsto_finsetSum _ fun a _ ↦ recur _ (hz a) d
  let B := A.sheaf.compactlySupportedCohomology 1
  have hw : B.HasWeightsAtMost ι (Nat.card K) 1 := by
    have h := ((WeilComplex.isMixedOfWeightsAtMost_toComplex_iff _).mpr
      A.pure.isMixedOfWeightsAtMost).hasWeightsAtMostOver_compactlySupportedCohomology 1
    rwa [Int.cast_one, zero_add] at h
  have hq : 1 < Q := by exact_mod_cast Fintype.one_lt_card
  have hr : R / Q < 1 := (div_lt_one (by positivity)).mpr (by
    rw [Real.sqrt_eq_rpow]; exact Real.rpow_lt_self_of_one_lt hq (by norm_num))
  have hu : Tendsto (fun n ↦ ι (LinearMap.trace E _ (B.frobeniusEnd ^ n)) /
      (Fintype.card K : ℂ) ^ n) atTop (𝓝 0) := by
    have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hr).const_mul
      (Module.finrank E B.carrier : ℝ)
    rw [mul_zero] at h
    refine squeeze_zero_norm (fun n ↦ ?_) h
    rw [norm_div, norm_pow, Complex.norm_natCast, div_pow, ← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (by positivity)
    simpa only [Nat.card_eq_fintype_card, Real.sqrt_eq_rpow] using
      hw.norm_map_trace_frobeniusEnd_pow_le n
  have h := ht.sub (hu.comp (grow d))
  rw [sub_zero] at h
  refine h.congr' ?_
  filter_upwards [(grow d).eventually (eventually_gt_atTop 0)] with n hn
  rw [MellinMultConv.curve_trace _ A.lisse hn.ne', map_sub, sub_div]
  rfl

private def adj (A : Factor ι S) : Factor ι S where
  sheaf := A.sheaf.dual A.lisse
  lisse := A.lisse.dual
  pure := by simpa using A.pure.dual A.lisse
  rank := A.rank
  dim y := (finrankStalk_dual A.lisse y).trans (A.dim y)
  expansion := pairedDual A.lisse A.pure A.expansion
  sign := A.sign
  unit := A.unit

private def pair (A B : Factor ι S) := adj ((adj A).prod B)

omit [DecidableEq K] in
private lemma schur (A : Factor ι S) (hi : A.sheaf.IsGeometricallyIrreducible) :
    dim (pair A A) ≤ 1 := by
  let D := puncturedDatum _ A.sheaf A.lisse
  let p := Y ↘ Spec (.of K)
  have : IsAffine Y := D.isAffine
  have : SmoothOfRelativeDimension 1 p := D.smoothOfRelativeDimension
  have : IrreducibleSpace p.geometricFiber := D.irreducibleSpace_geometricFiber
  have : Smooth p.geometricFiberToAlgebraicClosure :=
    MorphismProperty.of_isPullback (P := @Smooth) (IsPullback.of_hasPullback _ _)
      (SmoothOfRelativeDimension.smooth 1 p)
  have := IsRegular.of_smooth p.geometricFiberToAlgebraicClosure
  obtain ⟨a, ha⟩ := p.exists_mem_finitePoints
  have hs := MellinMultConv.geom_schur_at A.sheaf A.lisse hi
    (p.geometricFiberPointOfFinitePoint ⟨a, ha⟩) _
    (ProEtale.universalLisseMonodromy_isEquivalenceAt 2 _ K _)
  let U := (adj A).prod A
  obtain ⟨b, h, -⟩ := exists_isPerfPair_compactlySupportedCohomology_dual_mul
    1 _ U.lisse.dual 2 0 (by decide)
  obtain ⟨e⟩ := nonempty_iso_dual_dual U.sheaf U.lisse
  have he := (cohomologyEquivOfIso e.symm 0).trans (cohomologyZeroEquiv U.sheaf)
  exact ((Module.finrank_of_isPerfPair b).trans he.toLinearEquiv.finrank_eq).le.trans hs

variable (hs : punctures K ⊆ S)

private def seed (ι : E →+* ℂ) (hs : punctures K ⊆ S) (m : ℕ) : Factor ι S :=
  let h := symProfile (K := K) ι m
  let p := h.1.cut hs
  ⟨_, p.geom.1, p.pure, m + 1, p.rank, Restartable.cut h.2 _ hs, 1, abs_one⟩

private def arg (n : ℕ) (y : Pt n) : ℝ :=
  -(LegendreSymEuler.legSum (puncturedAffineLinePointsEquiv K S _ y).val : ℝ) /
    Real.sqrt (Fintype.card (L n))

omit [DecidableEq K] in
private lemma seed_trace (m : ℕ) {n : ℕ} (hn : n ≠ 0) (y : Pt n) :
    ι ((seed ι hs m).sheaf.traceFunction n y) = chebUHalf m (arg n y) := by
  let x := (puncturedAffineLinePointsEquiv K S _ y).val
  have hx : ∀ t ∈ punctures K, x ≠ algebraMap K (L n) t :=
    fun t ht ↦ (puncturedAffineLinePointsEquiv K S _ y).property t (hs ht)
  let e := puncturedAffineLinePointsEquiv K (punctures K) (L n)
  let a := e.symm ⟨x, hx⟩
  have hd := direct_trace (symProfile (K := K) ι m).1.geom.1 n a
  rw [show e a = _ from e.apply_symm_apply _] at hd
  rw [seed]
  dsimp only [cutColumn]
  rw [column_all, hd]
  rw [normSymPower, traceFunction_constantTwist, LegendreSymEuler.trace_sym K m hn x hx,
    map_mul, map_pow, Units.val_pow_eq_pow_val, map_pow, MellinMultConv.map_halfTwist,
    map_symTrace ι _ _ (t := -(LegendreSymEuler.legSum x : ℝ))
      (q := Fintype.card (L n)) (by simp) (by simp) (by positivity)]
  have hc : (Fintype.card (L n) : ℝ) = Q ^ n := by
    rw [← Nat.cast_pow, ← Nat.card_eq_fintype_card, nat_card_galoisExtension K n hn,
      Nat.card_eq_fintype_card]
  have he : (Fintype.card (L n) : ℝ) ^ ((m : ℝ) / 2) = (R ^ m) ^ n := by
    rw [hc, Real.sqrt_eq_rpow, ← Real.rpow_natCast_mul (by positivity),
      ← Real.rpow_mul_natCast (by positivity), ← Real.rpow_mul_natCast (by positivity)]
    congr 1
    ring
  rw [he, inv_pow, inv_pow, ← Complex.ofReal_pow, ← Complex.ofReal_pow, Complex.ofReal_mul,
    inv_mul_cancel_left₀ (by positivity)]
  simp only [chebUHalf, arg, x, div_div, mul_comm (2 : ℝ)]

private def mixed (hs : punctures K ⊆ S) (A B : Factor ι S) (m : ℕ) : Factor ι S :=
  if m = 0 then pair A B else (seed ι hs m).prod (pair A B)

open ProEtale in
omit [DecidableEq K] in
private lemma high_rank (C D : Factor ι S) (hg : C.sheaf.IsGeometricallyIrreducible)
    (hcd : D.rank < C.rank) : dim (C.prod D) = 0 := by
  have : IrreducibleSpace (Y ↘ Spec (.of K)).geometricFiber :=
    (puncturedDatum S C.sheaf C.lisse).irreducibleSpace_geometricFiber
  have h : Subsingleton (C.sheaf.obj.carrier ⟶ (D.sheaf.dual D.lisse).obj.carrier) := by
    refine subsingleton_of_forall_eq 0 fun f ↦ ?_
    by_contra hf
    have g : IsIrreducibleAdicLocalSystem C.sheaf.obj.carrier := hg
    have := g.mono_of_ne_zero D.lisse.dual f hf
    obtain ⟨a, ha⟩ := (Y ↘ Spec (.of K)).exists_mem_finitePoints
    let x : (Y).finitePoints := ⟨a, ha⟩
    let z := (Y ↘ Spec (.of K)).geometricFiberPointOfFinitePoint x
    have u := finrank_geometricStalkFunctor_le_of_mono D.lisse.dual f z
    have hle : C.rank ≤ D.rank := (C.dim x).symm.le.trans
      (u.trans ((finrankStalk_dual D.lisse x).trans (D.dim x)).le)
    exact hcd.not_ge hle
  have : Subsingleton ((C.prod D).sheaf.compactlySupportedCohomology 2).carrier :=
    subsingleton_compactlySupportedCohomology_two_of_subsingleton_coinvariants (C.prod D).lisse
      (AppendixAColumnL2.coinvariants_of_hom_dual (F := C.sheaf) (G := D.sheaf)
        C.lisse D.lisse h)
  unfold dim
  exact Module.finrank_zero_of_subsingleton

omit [DecidableEq K] in
private lemma cutoff (A B : Factor ι S) {m : ℕ} (hm : A.rank * B.rank < m) :
    dim (mixed hs A B m) = 0 := by
  rw [mixed, ite_eq_right (by omega)]
  apply high_rank
  · exact ((symProfile (K := K) ι m).1.cut hs).geom
  exact Nat.lt_succ_of_lt hm

omit [DecidableEq K] in
private noncomputable instance pts (n : ℕ) : Fintype (Pt n) := by
  classical
  exact Fintype.ofEquiv _ (puncturedAffineLinePointsEquiv K S _).symm

private def val (A : Factor ι S) (n : ℕ) (y : Pt n) := ι (A.sheaf.traceFunction n y)

private def avg (A B : Factor ι S) (n : ℕ) (f : ℝ → ℝ) : ℝ :=
  (∑ y : Pt n, f (arg n y) * (val A n y * conj (val B n y)).re) / Q ^ n

private def count (hs : punctures K ⊆ S) (A B : Factor ι S) (m : ℕ) :=
  dim (mixed hs A B m)

private def coeffR (hs : punctures K ⊆ S) (A B : Factor ι S) (d m : ℕ) :=
  (lead (mixed hs A B m) d).re

omit [DecidableEq K] in
private lemma eval_pair (A B : Factor ι S) (n : ℕ) (y : Pt n) :
    val (pair A B) n y = val A n y * conj (val B n y) := by
  rw [val, pair, adj, map_traceFunction_dual _ ((adj A).prod B).pure]
  simp only [Factor.prod, adj, traceFunction_tensorObj, map_mul, map_traceFunction_dual _ A.pure,
    starRingEnd_apply, star_star, val, mul_comm]

omit [DecidableEq K] in
private lemma eval_mixed (A B : Factor ι S) (m : ℕ) {n : ℕ} (hn : n ≠ 0) (y : Pt n) :
    val (mixed hs A B m) n y =
      (chebUHalf m (arg n y) : ℂ) * (val A n y * conj (val B n y)) := by
  rw [← eval_pair, mixed]
  split
  next h => simp [h, chebUHalf]
  next =>
    simp only [val, Factor.prod, traceFunction_tensorObj, map_mul, seed_trace hs m hn, mul_comm]

private lemma avg_limit (A B : Factor ι S) (d m : ℕ) :
    Tendsto (fun n ↦ avg A B (n + d) (chebUHalf m)) recurFilter
      (𝓝 (coeffR hs A B d m)) := by
  refine ((lead_limit (mixed hs A B m) d).re).congr' ?_
  filter_upwards [(grow d).eventually (eventually_gt_atTop 0)] with n hn
  simp only [RCLike.re_to_complex]
  rw [finsum_eq_sum_of_fintype, map_sum, ← Complex.ofReal_natCast, ← Complex.ofReal_pow,
    Complex.div_ofReal_re, Complex.re_sum, avg]
  congr 1
  exact sum_congr rfl fun y _ ↦ (congrArg Complex.re
    (eval_mixed hs A B m hn.ne' y)).trans (Complex.re_ofReal_mul _ _)

private lemma geometric (A B : Factor ι S) (m : ℕ) :
    Tendsto (fun n ↦ avg A B n (chebUHalf m)) recurFilter (𝓝 (count hs A B m : ℝ)) := by
  simpa only [coeffR, lead_zero, Complex.natCast_re, count, add_zero] using
    avg_limit hs A B 0 m

omit [DecidableEq K] in
private lemma real_lead (A : Factor ι S) (m : ℕ) :
    (lead (mixed hs A A m) 1).im = 0 := by
  classical
  refine tendsto_nhds_unique (lead_limit (mixed hs A A m) 1).im
    (tendsto_const_nhds.congr ?_)
  intro n
  simp only [RCLike.im_to_complex]
  rw [finsum_eq_sum_of_fintype, map_sum, ← Complex.ofReal_natCast,
    ← Complex.ofReal_pow, Complex.div_ofReal_im, Complex.im_sum]
  symm
  apply div_eq_zero_iff.mpr
  left
  refine sum_eq_zero fun y _ ↦ ?_
  change (val _ _ _).im = _
  rw [eval_mixed hs A A m (by omega), Complex.mul_conj]
  simp

omit [DecidableEq K] in
private lemma detects (A : Factor ι S) {m : ℕ} (h : count hs A A m = 1) :
    coeffR hs A A 1 m = 1 ∨ coeffR hs A A 1 m = -1 := by
  have hn : ‖lead (mixed hs A A m) 1‖ = 1 := by
    obtain ⟨z, hz, e⟩ := lead_sum (mixed hs A A m)
    have : Unique (Fin (dim (mixed hs A A m))) := by
      unfold count at h
      rw [h]
      infer_instance
    rw [e, Fintype.sum_unique, pow_one, hz]
  rw [← Complex.re_add_im (lead (mixed hs A A m) 1), real_lead, Complex.ofReal_zero, zero_mul,
    add_zero, Complex.norm_real, Real.norm_eq_abs] at hn
  exact (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp hn

-- The test at frequency m+2 isolates the last nonzero Chebyshev coefficient.
private def cos2 (m : ℕ) (x : ℝ) := 2 * (Polynomial.Chebyshev.T ℝ m).eval (x / 2)

private lemma cos2_sub (m : ℕ) (x : ℝ) :
    cos2 (m + 2) x = chebUHalf (m + 2) x - chebUHalf m x := by
  simpa [cos2, chebUHalf] using congrArg (Polynomial.eval (x / 2))
    (Polynomial.Chebyshev.two_mul_T_eq_U_sub_U ℝ m)

private lemma cos2_mul {a b : ℕ} (hab : a ≤ b) (x : ℝ) :
    cos2 a x * cos2 b x = cos2 (a + b) x + cos2 (b - a) x := by
  have h := congrArg (Polynomial.eval (x / 2)) (Polynomial.Chebyshev.T_mul_T ℝ b a)
  simp only [Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_add] at h
  unfold cos2
  rw [Nat.cast_sub hab, Nat.cast_add, add_comm (a : ℤ)]
  linarith

private lemma avg_sub (A : Factor ι S) (n m : ℕ) :
    avg A A n (cos2 (m + 2)) =
      avg A A n (chebUHalf (m + 2)) - avg A A n (chebUHalf m) := by
  simp only [avg, cos2_sub, sub_mul, sum_sub_distrib, sub_div]

private def avgFreq (c : ℕ → ℕ) : ℕ → ℝ
  | 0 => 2 * c 0
  | 1 => c 1
  | n + 2 => (c (n + 2) : ℝ) - c n

private lemma freq (A : Factor ι S) {m : ℕ} (hm : 0 < m)
    (ht : ∀ i, m < i → count hs A A i = 0) {a b : ℕ} (ha : m + 2 ≤ a) (hab : a ≤ b) :
    Tendsto (fun n ↦ avg A A n (fun x ↦ cos2 a x * cos2 b x)) recurFilter
      (𝓝 (avgFreq (count hs A A) (b - a))) := by
  have h : ∀ u, Tendsto (fun n ↦ avg A A n (cos2 u)) recurFilter
      (𝓝 (avgFreq (count hs A A) u)) := by
    intro u
    match u with
    | 0 =>
      simpa [avg, cos2, chebUHalf, avgFreq, mul_assoc, ← mul_sum, mul_div_assoc] using
        (geometric hs A A 0).const_mul 2
    | 1 =>
      simpa [avg, cos2, chebUHalf, avgFreq, Polynomial.Chebyshev.U_one] using geometric hs A A 1
    | u + 2 =>
      simp only [avg_sub, avgFreq]
      exact (geometric hs A A _).sub (geometric hs A A _)
  have hz : avgFreq (count hs A A) (a + b) = 0 := by
    obtain ⟨v, hv⟩ := Nat.exists_eq_add_of_le (show 2 ≤ a + b by omega)
    rw [hv, add_comm, avgFreq, ht _ (by omega), ht _ (by omega)]
    simp
  have hu := (h (a + b)).add (h (b - a))
  rw [hz, zero_add] at hu
  refine hu.congr fun n ↦ ?_
  simp only [avg, cos2_mul hab, add_mul, sum_add_distrib, add_div]

private def band (s t u : ℝ) (i j : ℕ) :=
  if i = j then s else if j = i + 1 then t else if i = j + 1 then u else 0

private lemma band_limit (A : Factor ι S) {m : ℕ} (hm : 0 < m)
    (ht : ∀ i, m < i → count hs A A i = 0) (a b : ℕ → ℕ)
    (ha : ∀ i, m + 2 ≤ a i) (hb : ∀ i, m + 2 ≤ b i)
    {p q r : ℕ} (hp : ∀ i, Nat.dist (a i) (b i) = p)
    (hq : ∀ i, Nat.dist (a i) (b (i + 1)) = q)
    (hr : ∀ i, Nat.dist (a (i + 1)) (b i) = r)
    (hz : ∀ i j, 1 < Nat.dist i j → m + 2 < Nat.dist (a i) (b j)) (i j : ℕ) :
    let f := avgFreq (count hs A A)
    Tendsto (fun n ↦ avg A A n (fun x ↦ cos2 (a i) x * cos2 (b j) x))
      recurFilter (𝓝 (band (f p) (f q) (f r) i j)) := by
  have h : Tendsto (fun n ↦ avg A A n (fun x ↦ cos2 (a i) x * cos2 (b j) x))
      recurFilter (𝓝 (avgFreq (count hs A A) (Nat.dist (a i) (b j)))) := by
    rcases le_total (a i) (b j) with h | h
    · rw [Nat.dist_eq_sub_of_le h]
      exact freq hs A hm ht (ha i) h
    rw [Nat.dist_eq_sub_of_le_right h]
    simpa only [mul_comm (cos2 (a i) _)] using freq hs A hm ht (hb j) h
  convert h using 2
  unfold band
  split_ifs with e e' e''
  · rw [e, hp]
  · rw [e', hq]
  · rw [e'', hr]
  have hu := hz i j (by unfold Nat.dist; omega)
  obtain ⟨v, hv⟩ := Nat.exists_eq_add_of_le
    (show 2 ≤ Nat.dist (a i) (b j) by omega)
  rw [hv, add_comm, avgFreq, ht _ (by omega), ht _ (by omega)]
  simp

private def block (d t b c : ℝ) (u v : ℕ → ℝ) (i j : ℕ) :=
  u i * u j * band d t t i j + u i * v j * band b 0 c i j +
    v i * u j * band b 0 c j i + v i * v j * band d t t i j

open scoped Classical in
omit [DecidableEq K] in
private lemma block_psd (A : Factor ι S) {m : ℕ} (hm : 0 < m)
    (ht : ∀ i, m < i → count hs A A i = 0) (u v : ℕ → ℝ) :
    let f := avgFreq (count hs A A)
    0 ≤ ∑ i ∈ range 7, ∑ j ∈ range 7, block (f 0) (f (m + 2)) (f 2) (f m) u v i j := by
  classical
  let a (i : ℕ) := (i + 1) * (m + 2)
  let b (i : ℕ) := a i + 2
  have ha (i) : m + 2 ≤ a i := by unfold a; nlinarith
  have hb (i) : m + 2 ≤ b i := (ha i).trans (Nat.le_add_right ..)
  have far (i j) (h : 1 < Nat.dist i j) :
      a i + 2 * (m + 2) ≤ a j ∨ a j + 2 * (m + 2) ≤ a i := by
    unfold a
    unfold Nat.dist at h
    rcases (show i + 2 ≤ j ∨ j + 2 ≤ i by omega) with e | e
    · left; nlinarith
    · right; nlinarith
  have aa := band_limit hs A hm ht a a ha ha (p := 0) (q := m + 2) (r := m + 2)
    (by simp) (by intro i; unfold a Nat.dist; simp only [add_mul, one_mul]; omega)
    (by intro i; unfold a Nat.dist; simp only [add_mul, one_mul]; omega)
    (by intro i j h; have := far i j h; unfold Nat.dist; omega)
  have bb := band_limit hs A hm ht b b hb hb (p := 0) (q := m + 2) (r := m + 2)
    (by simp) (by intro i; unfold b a Nat.dist; simp only [add_mul, one_mul]; omega)
    (by intro i; unfold b a Nat.dist; simp only [add_mul, one_mul]; omega)
    (by intro i j h; have := far i j h; unfold b Nat.dist; omega)
  have ab := band_limit hs A hm ht a b ha hb (p := 2) (q := m + 2 + 2) (r := m)
    (by intro i; unfold b Nat.dist; omega)
    (by intro i; unfold b a Nat.dist; simp only [add_mul, one_mul]; omega)
    (by intro i; unfold b a Nat.dist; simp only [add_mul, one_mul]; omega)
    (by intro i j h; have := far i j h; unfold b Nat.dist; omega)
  have hz : avgFreq (count hs A A) (m + 2 + 2) = 0 := by
    rw [avgFreq, ht _ (by omega), ht _ (by omega)]; simp
  simp only [hz] at ab
  let g (i : ℕ) (x : ℝ) := u i * cos2 (a i) x + v i * cos2 (b i) x
  let f := avgFreq (count hs A A)
  have lim (i j : ℕ) : Tendsto (fun n ↦ avg A A n (fun x ↦ g i x * g j x))
      recurFilter (𝓝 (block (f 0) (f (m + 2)) (f 2) (f m) u v i j)) := by
    refine (((((aa i j).const_mul (u i * u j)).add
      ((ab i j).const_mul (u i * v j))).add ((ab j i).const_mul (v i * u j))).add
      ((bb i j).const_mul (v i * v j))).congr fun n ↦ ?_
    simp only [avg, ← mul_div_assoc, ← add_div, mul_sum, ← sum_add_distrib]
    congr 1
    exact sum_congr rfl fun y _ ↦ by unfold g; ring
  refine ge_of_tendsto (tendsto_finsetSum (range 7) fun i _ ↦
    tendsto_finsetSum (range 7) fun j _ ↦ lim i j) (.of_forall fun n ↦ ?_)
  simp only [avg, ← sum_div]
  apply div_nonneg _ (by positivity)
  simp_rw [sum_comm (s := range 7) (t := univ)]
  refine sum_nonneg fun y _ ↦ ?_
  simp only [← sum_mul, ← mul_sum, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  rw [← sq]
  positivity

-- Use two strings of frequencies spaced by m + 2, the second shifted by two.
-- The reversed coefficients cancel the correlation at separation m.
-- With either sign the two diagonal blocks contribute at most 52 in total,
-- while the surviving cross term is plus or minus 56 times the integer c(2) - c(0).
private def test : ℕ → ℝ
  | 0 => 2
  | 1 => 2
  | 2 => 1
  | 3 => -2
  | 4 => -4
  | 5 => -4
  | _ => -2

set_option maxHeartbeats 1200000 in
-- Expand the two explicit seven-term sums before polynomial normalization.
private lemma certificate (d t b c : ℝ) (s : ℝ) :
    (∑ i ∈ range 7, ∑ j ∈ range 7, block d t b c test (fun i ↦ s * test (6 - i)) i j) =
      (1 + s ^ 2) * (49 * d + 72 * t) - 56 * s * b := by
  norm_num [sum_range_succ, block, band, test]
  ring

omit [DecidableEq K] in
private lemma rigidity (A : Factor ι S) (hi : A.sheaf.IsGeometricallyIrreducible)
    {m : ℕ} (hm : 0 < m) (hc : count hs A A m ≠ 0)
    (ht : ∀ i, m < i → count hs A A i = 0) :
    count hs A A 0 = 1 ∧ count hs A A 2 = 1 := by
  have h0 : count hs A A 0 ≤ 1 := by
    rw [count, mixed, ite_eq_left rfl]
    exact schur A hi
  have e (s : ℝ) := block_psd hs A hm ht test (fun i ↦ s * test (6 - i))
  simp only [certificate, avgFreq, ht (m + 2) (by omega), Nat.cast_zero, zero_sub] at e
  have hp := e 1
  have hn := e (-1)
  have hle : (count hs A A 0 : ℝ) ≤ 1 := by exact_mod_cast h0
  have hge : 1 ≤ (count hs A A m : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hc
  have he : 0 < (count hs A A 0 : ℝ) := by linarith
  have h2 : 0 < (count hs A A 2 : ℝ) := by linarith
  have h3 : (count hs A A 2 : ℝ) < 2 := by linarith
  norm_cast at he h2 h3
  omega

private def cg (c : ℕ → ℝ) (a b : ℕ) :=
  ∑ i ∈ range (min a b + 1), c (a + b - 2 * i)

private lemma tensor_limit {A B : Factor ι S} {d : ℕ} {c : ℕ → ℝ}
    (h : ∀ i, Tendsto (fun n ↦ avg A B (n + d) (chebUHalf i)) recurFilter (𝓝 (c i)))
    (a b : ℕ) :
    Tendsto (fun n ↦ avg A B (n + d) (fun t ↦ chebUHalf a t * chebUHalf b t))
      recurFilter (𝓝 (cg c a b)) := by
  refine (tendsto_finsetSum _ fun i _ ↦ h (a + b - 2 * i)).congr fun n ↦ ?_
  simp only [avg, chebUHalf_mul_eq_sum, sum_mul, ← sum_div]
  rw [sum_comm]

private lemma psd (A B : Factor ι S) (n : ℕ) (u v : ℝ → ℝ) (s : ℝ) :
    0 ≤ s ^ 2 * avg A A n (fun x ↦ u x * u x) +
      2 * s * avg A B n (fun x ↦ u x * v x) + avg B B n (fun x ↦ v x * v x) := by
  simp only [avg, ← mul_div_assoc, ← add_div, mul_sum, ← sum_add_distrib]
  apply div_nonneg _ (by positivity)
  refine sum_nonneg fun y _ ↦ ?_
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
  nlinarith only [sq_nonneg (s * u (arg n y) * (val A n y).re + v (arg n y) * (val B n y).re),
    sq_nonneg (s * u (arg n y) * (val A n y).im + v (arg n y) * (val B n y).im)]

omit [DecidableEq K] in
private lemma zero_lead (A : Factor ι S) (h : dim A = 0) : lead A 1 = 0 := by
  have : Subsingleton (A.sheaf.compactlySupportedCohomology 2).carrier :=
    Module.finrank_zero_iff.mp h
  rw [lead, LinearMap.trace_eq_zero_of_subsingleton, map_zero, zero_div]

omit [DecidableEq K] in
private lemma positive (A : Factor ι S) (h0 : count hs A A 0 = 1) (h2 : count hs A A 2 = 1) :
    coeffR hs A A 1 2 = 1 := by
  classical
  refine (detects hs A h2).resolve_right fun hn ↦ ?_
  let c := coeffR hs A A 1
  have h (k : ℕ) (s : ℝ) :
      0 ≤ s ^ 2 * cg c 1 1 + 2 * s * cg c 1 (k + 1) + cg c (k + 1) (k + 1) := by
    have l := tensor_limit (avg_limit hs A A 1)
    exact ge_of_tendsto ((((l 1 1).const_mul (s ^ 2)).add
      ((l 1 (k + 1)).const_mul (2 * s))).add (l _ _))
      (.of_forall fun n ↦ psd A A (n + 1) _ _ s)
  have hle : cg c 1 1 ≤ 0 := by
    have he := detects hs A h0
    change c 2 = -1 at hn
    change c 0 = 1 ∨ c 0 = -1 at he
    norm_num [cg, sum_range_succ, hn]
    rcases he with h | h <;> linarith
  have hz (k : ℕ) : c (k + 2) + c k = 0 := by
    by_contra hne
    let b := c (k + 2) + c k
    let a := cg c (k + 1) (k + 1)
    let s := -(a + 1) / (2 * b)
    have e : cg c 1 (k + 1) = b := by
      rw [cg, min_eq_left (by omega), sum_range_succ, sum_range_one]
      simp [b, show 1 + (k + 1) = k + 2 by omega]
    have he : 2 * s * b = -(a + 1) := by
      have : b ≠ 0 := hne
      unfold s
      field_simp
    have u := h k s
    rw [e, he] at u
    change 0 ≤ _ + _ + a at u
    linarith only [u, mul_nonpos_of_nonneg_of_nonpos (sq_nonneg s) hle]
  have nz (k : ℕ) : c (2 * k + 2) ≠ 0 := by
    induction k with
    | zero => change c 2 = -1 at hn; simp [hn]
    | succ k ih =>
      rw [Nat.mul_succ]
      intro he
      exact ih (by linarith [hz (2 * k + 2)])
  have hcut := cutoff hs A A (m := 2 * (A.rank * A.rank) + 2) (by omega)
  exact nz _ (congrArg Complex.re (zero_lead _ hcut))

private lemma cg_diag (c : ℕ → ℕ) (h : ∀ j, 0 < j → c j = 0) (k : ℕ) :
    cg (fun i ↦ (c i : ℝ)) k k = c 0 := by
  rw [cg, min_self, sum_range_succ, sum_eq_zero, zero_add, show k + k - 2 * k = 0 by omega]
  intro i hi
  rw [h _ (by have := mem_range.mp hi; omega), Nat.cast_zero]

-- Pair U₁ on the first side with Uₖ + Uₖ₊₂ on the second. The diagonal energies
-- are at most one and two. A positive multiplicity at k+1 contributes at least
-- two to the cross term, which contradicts positivity.
omit [DecidableEq K] in
private lemma cross (A B : Factor ι S)
    (ha : A.sheaf.IsGeometricallyIrreducible) (hb : B.sheaf.IsGeometricallyIrreducible)
    (hu : ∀ j, 0 < j → count hs A A j = 0) (hv : ∀ j, 0 < j → count hs B B j = 0)
    (k : ℕ) : count hs A B (k + 1) = 0 := by
  classical
  let c (C D : Factor ι S) (i : ℕ) : ℝ := count hs C D i
  have l (C D : Factor ι S) := tensor_limit (A := C) (B := D) (d := 0)
    (c := c C D) (geometric hs C D)
  have lim : Tendsto (fun n ↦ avg A B n (fun x ↦ chebUHalf 1 x *
      (chebUHalf k x + chebUHalf (k + 2) x))) recurFilter
      (𝓝 (cg (c A B) 1 k + cg (c A B) 1 (k + 2))) := by
    refine ((l A B 1 k).add (l A B 1 (k + 2))).congr fun n ↦ ?_
    simp only [avg, mul_add, add_mul, sum_add_distrib, add_div, add_zero]
    rfl
  have lim' : Tendsto (fun n ↦ avg B B n (fun x ↦ (chebUHalf k x + chebUHalf (k + 2) x) *
      (chebUHalf k x + chebUHalf (k + 2) x))) recurFilter (𝓝 (c B B 0 + 0 + 0 + c B B 0)) := by
    have z (a b : ℕ) (h : a ≠ b) : cg (c B B) a b = 0 := by
      refine sum_eq_zero fun i hi ↦ ?_
      unfold c
      rw [hv _ (by have := mem_range.mp hi; omega), Nat.cast_zero]
    have t := (((l B B k k).add (l B B k (k + 2))).add (l B B (k + 2) k)).add
      (l B B (k + 2) (k + 2))
    rw [z k (k + 2) (by omega), z (k + 2) k (by omega),
      show cg (c B B) k k = c B B 0 from cg_diag _ hv _,
      show cg (c B B) (k + 2) (k + 2) = c B B 0 from cg_diag _ hv _] at t
    refine t.congr fun n ↦ ?_
    simp only [avg, add_mul, mul_add, sum_add_distrib, add_div, add_zero, add_assoc]
    rw [add_left_comm _ _ (_ / _)]
    rfl
  have h := ge_of_tendsto ((((l A A 1 1).const_mul ((-2 : ℝ) ^ 2)).add
    (lim.const_mul (2 * (-2)))).add lim') (.of_forall fun n ↦
      psd A B n (chebUHalf 1) (fun x ↦ chebUHalf k x + chebUHalf (k + 2) x) (-2))
  have low (m : ℕ) : c A B (m + 1) ≤ cg (c A B) 1 m := by
    rw [cg, add_comm 1 m]
    simpa using single_le_sum (f := fun i ↦ c A B (m + 1 - 2 * i))
      (fun _ _ ↦ Nat.cast_nonneg _) (mem_range.mpr (Nat.succ_pos (min 1 m)))
  have u : c A B (k + 1) ≤ cg (c A B) 1 (k + 2) := by
    rw [cg, min_eq_left (by omega), sum_range_succ, sum_range_one,
      show 1 + (k + 2) - 2 * 1 = k + 1 by omega]
    exact le_add_of_nonneg_left (Nat.cast_nonneg _)
  have le (C : Factor ι S) (hi : C.sheaf.IsGeometricallyIrreducible) : c C C 0 ≤ 1 := by
    unfold c
    rw [count, mixed, ite_eq_left rfl]
    exact_mod_cast schur C hi
  rw [show cg (c A A) 1 1 = c A A 0 from cg_diag _ hu 1] at h
  by_contra hn
  have he : 1 ≤ c A B (k + 1) := by
    unfold c; exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
  linarith only [le A ha, le B hb, h, u, low k, he]

omit [DecidableEq K] in
private lemma dichotomy (A : Factor ι S) (hi : A.sheaf.IsGeometricallyIrreducible) :
    ((∀ j, 0 < j → count hs A A j = 0) ∧ coeffR hs A A 1 2 = 0) ∨
      coeffR hs A A 1 2 = 1 := by
  classical
  by_cases h : ∀ j, 0 < j → count hs A A j = 0
  · exact .inl ⟨h, congrArg Complex.re (zero_lead _ (h 2 (by decide)))⟩
  push Not at h
  obtain ⟨k, hk, hn⟩ := h
  let U := (range (A.rank * A.rank + 1)).filter (fun i ↦ count hs A A i ≠ 0)
  have mem (j : ℕ) (hj : count hs A A j ≠ 0) : j ∈ U :=
    mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (le_of_not_gt fun e ↦
      hj (cutoff hs A A e))), hj⟩
  have ne : U.Nonempty := ⟨_, mem k hn⟩
  obtain ⟨h0, h2⟩ := rigidity hs A hi (hk.trans_le (le_max' U _ (mem k hn)))
    (mem_filter.mp (max'_mem U ne)).2
    (fun j hj ↦ by_contra fun h ↦ hj.not_ge (le_max' U _ (mem j h)))
  exact .inr (positive hs A h0 h2)

local notation "U" x:max => ({x, 0, 1} : Finset K)
local notation "Ω" x:max => (univ.filter (· ∉ U x))
open Row12SignedBoundaryCommutatorPush (ch)

omit [Fintype K] [Fact (ringChar K ≠ 2)] in
private lemma sub (x : K) : punctures K ⊆ U x := by simp [punctures]

-- A model for the function f, with a bound r on the original rank.
private structure Side (ι : E →+* ℂ) (x : K) (r : ℕ) (f : K → ℝ) where
  obj : Factor ι (U x)
  geom : obj.sheaf.IsGeometricallyIrreducible
  size : obj.rank ≤ 3 * r
  err : ∀ y ∉ U x, ‖(f y : ℂ) - obj.atPoint y‖ ≤ 15 * r / R

private lemma makeSide (ι : E →+* ℂ) (x : K) (hx : x ≠ 0 ∧ x ≠ 1)
    (hq : 3 < Fintype.card K) (i : ℕ) (b : M) :
    Nonempty (Side ι x (i + 2) (transform i b x)) := by
  have hz : insert x (maskSet b.1 b.2) ⊆ U x :=
    insert_subset (mem_insert_self ..) ((maskSet_subset _ _).trans (sub x))
  have hn : x ∉ maskSet b.1 b.2 := fun e ↦ (not_or.mpr hx)
    ((mem_punctures_iff _).mp (maskSet_subset _ _ e))
  have h := (column ι (a := (1 : Kˣ)) (S := U x)
    (by simp) (by simp) (i + 1)).twist hz
  let s := (-1 : ℝ) ^ (i + 1)
  have h' : Column ι _ (i + 2) (fun y ↦ s * Row12TriangleAndFourCyclePush.slice i b x y) :=
    ⟨h.geom, h.pure, h.rank, h.paired, fun y hy ↦ by
      rw [h.value y hy]
      have hh : ¬ (y = 0 ∨ y = 1) := by simp at hy; tauto
      apply congrArg Complex.ofReal
      simp only [u, Units.val_one, div_one, Row12TriangleAndFourCyclePush.slice,
        twist, ite_eq_right hh, weight,
        chebUHalf, mask, prod_insert hn, ch, s]
      ring⟩
  obtain ⟨G, m, p, v, hd, hu⟩ := mc_approx (by simp [hx.1, hx.2]) (by simp) hq h'
    (by omega) (by intro y hy; rw [slice_zero i b _ _ hy, mul_zero])
  refine ⟨⟨⟨G, p.geom.1, p.pure, m, p.rank, v, s, negUnit _⟩, p.geom, hd, fun y hy ↦ ?_⟩⟩
  have ee : convOp (fun t ↦ s * Row12TriangleAndFourCyclePush.slice i b x t) y =
      s * transform i b x y := by
    simp only [transform, convOp, mul_sum]
    exact sum_congr rfl fun _ _ ↦ by ring
  have e := hu y hy
  rw [ee, Complex.ofReal_mul] at e
  change ‖(transform i b x y : ℂ) - s * Row12TriangleAndFourCyclePush.coeff ι G y‖ ≤ _
  have hs' : ‖(s : ℂ)‖ = 1 := by rw [Complex.norm_real, Real.norm_eq_abs, negUnit]
  have hsq : (s : ℂ) * s = 1 := by
    rw [← sq, ← Complex.ofReal_pow, ← sq_abs s, negUnit, one_pow, Complex.ofReal_one]
  rw [← one_mul ‖_‖, ← hs', ← norm_mul, mul_sub, ← mul_assoc, hsq, one_mul]
  exact e

variable {x : K} {r t : ℕ} {f g : K → ℝ}

private lemma maskedSide (a : Side ι x r f) {Z : Finset K} (hz : Z ⊆ U x) :
    Nonempty (Side ι x r (fun y ↦ mask Z y * f y)) := by
  let A := a.obj
  have p := isGeometricallyIrreducible_maskTwistOnPunctured _ _ hz a.geom
  have w := isPunctuallyPureOfWeight_maskTwistOnPunctured _ _ hz A.pure
  have u : Paired A.sheaf := A.expansion
  refine ⟨⟨⟨_, p.1, w, A.rank, fun y ↦ (finrank_stalk_maskTwistOnPunctured _ _ hz _ y).trans
    (A.dim y), u.mask _ hz, A.sign, A.unit⟩, p, a.size, fun y hy ↦ ?_⟩⟩
  have e := a.err y hy
  simp only [Factor.atPoint, Row12TriangleAndFourCyclePush.coeff, dite_eq_left hy,
    map_traceFunction_maskTwistOnPunctured,
    Complex.ofReal_mul, A] at e ⊢
  rw [mul_left_comm (a.obj.sign : ℂ), ← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  rcases mask_sign (show y ∉ Z from fun h ↦ hy (hz h)) with he | he <;> simpa [he] using e

private lemma seed_base (m : ℕ) (y : K) (hy : y ∉ U x) :
    (seed ι (sub x) (m + 1)).atPoint y = ↑((-1 : ℝ) ^ (m + 1) * weight m y) := by
  have hn : y ∉ punctures K := fun h ↦ hy (sub x h)
  have h0 := not_or.mp (mt (mem_punctures_iff y).mpr hn)
  simp only [Factor.atPoint, seed, Row12TriangleAndFourCyclePush.coeff, dite_eq_left hy,
    Complex.ofReal_one, one_mul, cutColumn, columnSheaf_trace]
  erw [lineValue_puncturedDatum _ _ hn]
  rw [normSymPower, traceFunction_constantTwist, pow_one, map_mul,
    ← legendreBasePoint_eq hn, map_traceFunction_legendreSymPower_signed ι _ y h0.1 h0.2,
    Units.val_pow_eq_pow_val, map_pow, MellinMultConv.map_halfTwist]
  have he : Q ^ (((m + 1 : ℕ) : ℝ) / 2) = R ^ (m + 1) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast (by positivity)]
    congr 1
    ring
  rw [he, inv_pow, Complex.ofReal_mul, Complex.ofReal_mul, ← Complex.ofReal_pow]
  simp only [weight, chebUHalf, Complex.ofReal_mul]
  have := rootPos (K := K)
  field_simp

private lemma pair_point (A B : Factor ι S) (y : K) (hy : y ∉ S) :
    (pair A B).atPoint y = A.atPoint y * conj (B.atPoint y) := by
  simp only [Factor.atPoint, Row12TriangleAndFourCyclePush.coeff, dite_eq_left hy]
  rw [pair, adj, map_traceFunction_dual _ ((adj A).prod B).pure]
  simp only [Factor.prod, adj, traceFunction_tensorObj, map_mul,
    map_traceFunction_dual _ A.pure, starRingEnd_self_apply, Complex.ofReal_mul,
    Complex.conj_ofReal]
  ring

private lemma side_bound (a : Side ι x r f) (y : K) : ‖a.obj.atPoint y‖ ≤ 3 * (r : ℝ) :=
  (a.obj.norm_atPoint_le y).trans (by exact_mod_cast a.size)

private lemma fun_bound (a : Side ι x r f) (y : K) (hy : y ∉ U x) :
    ‖(f y : ℂ)‖ ≤ 18 * (r : ℝ) := by
  have hr : 1 ≤ R := Real.one_le_sqrt.mpr (by
    exact_mod_cast (show 1 ≤ Fintype.card K from Fintype.card_pos))
  refine (norm_le_norm_sub_add _ _).trans ((add_le_add
    ((a.err y hy).trans (div_le_self (by positivity) hr)) (side_bound a y)).trans ?_)
  linarith

private lemma approx_point (a : Side ι x r f) (b : Side ι x t g) (k : ℕ)
    (y : K) (hy : y ∉ U x) :
    |(-1 : ℝ) ^ (k + 1) * (f y * weight k y * g y) -
      ((mixed (sub x) a.obj b.obj (k + 1)).atPoint y).re| ≤
        315 * r * (k + 2 : ℝ) * t / R := by
  let u := (seed ι (sub x) (k + 1)).atPoint y
  let z := a.obj.atPoint y
  let w := conj (b.obj.atPoint y)
  have hu : ‖u‖ ≤ (k + 2 : ℝ) := ((seed ι (sub x) (k + 1)).norm_atPoint_le y).trans_eq
    (by simp [seed]; ring)
  have he : ‖(g y : ℂ) - w‖ ≤ 15 * t / R := by
    simpa [w] using (show ‖conj ((g y : ℂ) - b.obj.atPoint y)‖ ≤ _ by
      rw [Complex.norm_conj]; exact b.err y hy)
  have h : (-1 : ℝ) ^ (k + 1) * (f y * weight k y * g y) -
      ((mixed (sub x) a.obj b.obj (k + 1)).atPoint y).re =
      (((f y : ℂ) - z) * u * g y + z * u * ((g y : ℂ) - w)).re := by
    rw [show ((f y : ℂ) - z) * u * g y + z * u * ((g y : ℂ) - w) =
      (f y : ℂ) * u * g y - u * (z * w) by ring]
    rw [mixed, ite_eq_right (by omega), Factor.atPoint_prod, pair_point _ _ _ hy]
    simp only [u, z, w, seed_base k y hy, Complex.sub_re, ← Complex.ofReal_mul, Complex.ofReal_re]
    ring
  rw [h]
  refine (Complex.abs_re_le_norm _).trans ((norm_add_le ..).trans ?_)
  simp only [norm_mul]
  exact (add_le_add (mul_le_mul (mul_le_mul (a.err y hy) hu
    (norm_nonneg _) (by positivity)) (fun_bound b y hy) (norm_nonneg _) (by positivity))
    (mul_le_mul (mul_le_mul (side_bound a y) hu (norm_nonneg _) (by positivity))
      he (norm_nonneg _) (by positivity))).trans_eq (by ring)

private def row (x : K) (f g : K → ℝ) (k : ℕ) :=
  ∑ y ∈ Ω x, f y * weight k y * g y

private lemma approx_row (a : Side ι x r f) (b : Side ι x t g) (k : ℕ)
    (hx : x ≠ 0 ∧ x ≠ 1) (hq : 3 < Fintype.card K) :
    |(-1 : ℝ) ^ (k + 1) * row x f g k - (mixed (sub x) a.obj b.obj (k + 1)).top| ≤
      342 * r * (k + 2 : ℝ) * t * R := by
  let A := mixed (sub x) a.obj b.obj (k + 1)
  let B := (r : ℝ) * (k + 2 : ℝ) * t
  have hb : 0 ≤ B := by unfold B; positivity
  have ht : (A.rank : ℝ) ≤ 9 * B := by
    have h : A.rank ≤ (k + 2) * (3 * r * (3 * t)) := by
      unfold A
      rw [mixed, ite_eq_right (by omega)]
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul a.size b.size)
    refine (Nat.cast_le (α := ℝ) |>.mpr h).trans_eq ?_
    unfold B
    push_cast
    ring
  have h3 : (U x).card = 3 := by simp [hx.1, hx.2]
  refine (abs_sub_le _ (∑ y ∈ Ω x, (A.atPoint y).re) _).trans ?_
  rw [row, mul_sum, ← sum_sub_distrib]
  refine (add_le_add ((abs_sum_le_sum_abs ..).trans
    (sum_le_card_nsmul _ _ (315 * B / R) ?_)) ((A.abs_sum_sub_top_le h3 hq).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht (by norm_num))
        (Real.sqrt_nonneg _)))).trans ?_
  · intro y hy
    exact (approx_point a b k y (mem_filter.mp hy).2).trans_eq (by unfold B; ring)
  rw [nsmul_eq_mul]
  have hc : ((Ω x).card : ℝ) ≤ Q := by exact_mod_cast card_le_univ _
  refine (add_le_add (mul_le_mul_of_nonneg_right hc
    (show 0 ≤ 315 * B / R by positivity)) (le_refl _)).trans_eq ?_
  have := rootPos (K := K)
  unfold B
  field_simp
  rw [rootSq]
  ring

private def budget (x : K) (r : ℕ) (f : K → ℝ) : ℝ :=
  row x f f 1 + 1026 * r ^ 2 * R

private lemma lower (a : Side ι x r f) (hx : x ≠ 0 ∧ x ≠ 1) (hq : 3 < Fintype.card K) :
    Q * coeffR (sub x) a.obj a.obj 1 2 ≤ budget x r f := by
  have he := approx_row a a 1 hx hq
  have hu : (mixed (sub x) a.obj a.obj (1 + 1)).sign = 1 := by
    rw [mixed, ite_eq_right (by decide)]
    change (1 : ℝ) * (a.obj.sign * a.obj.sign) = 1
    rw [one_mul, ← sq, ← sq_abs, a.obj.unit, one_pow]
  have hq' : 0 < Q := Nat.cast_pos.mpr Fintype.card_pos
  rw [Factor.top, hu, one_mul, show (-1 : ℝ) ^ (1 + 1 : ℕ) = 1 by norm_num, one_mul] at he
  rw [coeffR, lead, pow_one, pow_one, ← Complex.ofReal_natCast, Complex.div_ofReal_re,
    mul_div_cancel₀ _ hq'.ne', budget]
  push_cast at he ⊢
  linarith only [(abs_le.mp he).1]

private lemma budget_nonneg (a : Side ι x r f) (hx : x ≠ 0 ∧ x ≠ 1)
    (hq : 3 < Fintype.card K) : 0 ≤ budget x r f := by
  have h := lower a hx hq
  rcases dichotomy (sub x) a.obj a.geom with ⟨_, e⟩ | e <;> rw [e] at h <;>
    exact le_trans (by positivity) h

private lemma trivial_row (a : Side ι x r f) (b : Side ι x t g) (k : ℕ) :
    |row x f g k| ≤ 324 * r * (k + 2 : ℝ) * t * Q := by
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_card_nsmul _ _
    (324 * r * (k + 2 : ℝ) * t) ?_).trans ?_)
  · intro y hy
    have he := (mem_filter.mp hy).2
    have h := not_or.mp (mt (mem_punctures_iff y).mpr (fun h ↦ he (sub x h)))
    have hw : |weight k y| ≤ k + 2 := (abs_chebyshev_legendreV_le (k + 1) h.1 h.2).trans_eq
      (by push_cast; ring)
    rw [abs_mul, abs_mul, ← Real.norm_eq_abs (f y), ← Complex.norm_real,
      ← Real.norm_eq_abs (g y), ← Complex.norm_real]
    exact (mul_le_mul (mul_le_mul (fun_bound a y he) hw (abs_nonneg _) (by positivity))
      (fun_bound b y he) (norm_nonneg _) (by positivity)).trans_eq (by ring)
  rw [nsmul_eq_mul, mul_comm]
  gcongr
  exact card_le_univ _

private lemma control (a : Side ι x r f) (b : Side ι x t g) (k : ℕ)
    (hx : x ≠ 0 ∧ x ≠ 1) (hq : 3 < Fintype.card K) :
    |row x f g k| ≤ 342 * r * (k + 2 : ℝ) * t * (R + budget x r f + budget x t g) := by
  have u := budget_nonneg a hx hq
  have v := budget_nonneg b hx hq
  have aux (h : Q ≤ budget x r f + budget x t g) :
      |row x f g k| ≤ 342 * r * (k + 2 : ℝ) * t * (R + budget x r f + budget x t g) := by
    refine (trivial_row a b k).trans ?_
    have h' : Q ≤ R + budget x r f + budget x t g := by linarith [Real.sqrt_nonneg Q]
    gcongr
    norm_num
  rcases dichotomy (sub x) a.obj a.geom with ha | ha
  case inr =>
    have h := lower a hx hq
    rw [ha, mul_one] at h
    exact aux (by linarith)
  rcases dichotomy (sub x) b.obj b.geom with hb | hb
  case inr =>
    have h := lower b hx hq
    rw [hb, mul_one] at h
    exact aux (by linarith)
  have he := zero_lead _ (cross (sub x) a.obj b.obj a.geom b.geom ha.1 hb.1 k)
  rw [lead, pow_one, pow_one, div_eq_zero_iff] at he
  have h := approx_row a b k hx hq
  rw [Factor.top, he.resolve_right (by exact_mod_cast Fintype.card_ne_zero),
    Complex.zero_re, mul_zero, sub_zero, abs_mul, negUnit, one_mul] at h
  exact h.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))

private def cost (j : ℕ) (b : M) (x : K) := budget x (j + 2) (transform j b x)

private lemma masked_control (hq : Fintype.card K % 4 = 1) (x : T)
    (j k l : ℕ) (b c d : M) :
    |∑ y ∈ Ω x.val, transform j b x.val y * twist k c y * transform l d x.val y| ≤
      342 * (j + 2 : ℝ) * (k + 2 : ℝ) * (l + 2 : ℝ) *
        (R + cost j b x.val + cost l d x.val) := by
  obtain ⟨ι⟩ := PadicAlgCl.nonempty_ringHom_complex 2
  have hx := Row12TriangleAndFourCyclePush.regular x
  have h3 : 3 < Fintype.card K := by have := Basic.card_ge_five_of_card_mod_four hq; omega
  obtain ⟨a⟩ := makeSide ι _ hx h3 j b
  obtain ⟨e⟩ := makeSide ι _ hx h3 l d
  have hz := (maskSet_subset c.1 c.2).trans (sub x.val)
  obtain ⟨w⟩ := maskedSide e hz
  have h := control a w k hx h3
  have eq : budget x.val (l + 2) (fun y ↦ mask (maskSet c.1 c.2) y * transform l d x.val y) =
      cost l d x.val := by
    rw [cost, budget, budget, row, row]
    congr 1
    refine sum_congr rfl fun y hy ↦ ?_
    have hn := (mem_filter.mp hy).2
    rcases mask_sign (show y ∉ maskSet c.1 c.2 from fun h ↦ hn (hz h)) with u | u <;>
      rw [u] <;> ring
  rw [eq, row] at h
  push_cast at h
  refine le_trans (le_of_eq (congrArg abs (sum_congr rfl fun y hy ↦ ?_))) h
  have hn : ¬ (y = 0 ∨ y = 1) := fun e ↦ (mem_filter.mp hy).2
    (sub x.val ((mem_punctures_iff y).mpr e))
  rw [twist, ite_eq_right hn]
  ring

end Geometry

open Row12SignedBoundaryCommutatorPush (ch)
open AppendixASheaf AppendixAS3 NecklaceSealing
local notation "sl" => Row12TriangleAndFourCyclePush.slice
local notation "P" => centeredCheb
local notation "N" => (Fintype.card T : ℝ)

omit [DecidableEq K] in
private lemma one_root : 1 ≤ R :=
  Real.one_le_sqrt.mpr (by exact_mod_cast (show 1 ≤ Fintype.card K from Fintype.card_pos))

private lemma twist_bound (hq : Fintype.card K % 4 = 1) (j : ℕ) (b : M) (z : K) :
    |twist j b z| ≤ (j + 2 : ℝ) := by
  let _ : Fact (ringChar K ≠ 2) := ⟨Basic.ringChar_ne_two_of_card_mod_four hq⟩
  rw [twist]
  split
  · rw [abs_zero]; positivity
  next h =>
    have he : z ∉ maskSet b.1 b.2 :=
      fun e ↦ h ((mem_punctures_iff _).mp (maskSet_subset _ _ e))
    have hw : |weight j z| ≤ (j + 2 : ℝ) :=
      (abs_chebyshev_legendreV_le (j + 1) (not_or.mp h).1 (not_or.mp h).2).trans_eq
        (by push_cast; ring)
    rcases mask_sign he with e | e <;> simpa [e] using hw

private def mass (K : Type) [Field K] [Fintype K] [DecidableEq K] (j : ℕ) (b : M) :=
  ∑ z : K, twist j b z ^ 2

private lemma mass_bound (hq : Fintype.card K % 4 = 1) (j : ℕ) (b : M) :
    mass K j b ≤ Q * (j + 2 : ℝ) ^ 2 := by
  refine (sum_le_card_nsmul _ _ ((j + 2 : ℝ) ^ 2) ?_).trans_eq (by simp)
  intro z _
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (twist_bound hq j b z) 2

-- Summing in the other order restores the exact convolution energy.
private lemma energy (hq : Fintype.card K % 4 = 1) (j : ℕ) (b : M) (y : K) :
    ∑ x, transform j b y x ^ 2 =
      mass K j b - twist j b y ^ 2 - convOp (twist j b) y ^ 2 := by
  have h (z : K) : sl j b y z ^ 2 = twist j b z ^ 2 -
      if z = y then twist j b y ^ 2 else 0 := by
    by_cases e : z = y
    · simp [Row12TriangleAndFourCyclePush.slice, e, ch]
    rw [Row12TriangleAndFourCyclePush.slice, mul_pow, charSq (sub_ne_zero.mpr e), one_mul,
      ite_eq_right e, sub_zero]
  have he : convOp (twist j b) y = (1 / R) * ∑ z, sl j b y z := by
    rw [convOp]
    congr 1
    refine sum_congr rfl fun z _ ↦ ?_
    rw [Row12TriangleAndFourCyclePush.slice, ch, Basic.quadraticChar_sub_comm hq]
  unfold transform
  rw [convOp_l2_eq hq, he, mul_pow, div_pow, rootSq, one_pow]
  congr 1
  simp only [h, sum_sub_distrib, sum_ite_eq', mem_univ, ↓reduceIte, mass]

private def probe (y : K) := twist 1 (false, false) y

private lemma probe_bound (hq : Fintype.card K % 4 = 1) (y : K) : |probe y| ≤ 3 := by
  exact (twist_bound hq 1 _ y).trans_eq (by norm_num)

private lemma probe_sum (hq : Fintype.card K % 4 = 1) :
    |∑ y : K, probe y| ≤ 3 * R := by
  have h := abs_twisted_sum_le hq 1 (S := {0, 1}) (Z := ∅) (by simp) (by simp) (empty_subset _)
  simpa [probe, twist, maskSet, show (1 : ℝ) + 2 = 3 by norm_num] using h

private lemma transform_diag (hq : Fintype.card K % 4 = 1) (j : ℕ) (b : M) (x : K) :
    |transform j b x x| ≤ 2 * (j + 2 : ℝ) := by
  let D : Finset K := {x, 0, 1}
  let Z : Finset K := maskSet b.1 b.2
  have he (z : K) : (quadraticChar K (x - z) : ℝ) * sl j b x z =
      if z ∈ D then 0 else mask Z z * weight j z := by
    rw [Row12TriangleAndFourCyclePush.slice, ch, Basic.quadraticChar_sub_comm hq x z]
    by_cases e : z = x
    · simp [D, e]
    rw [← mul_assoc, ← sq, show (quadraticChar K (z - x) : ℝ) ^ 2 = 1 from
      charSq (sub_ne_zero.mpr e), one_mul]
    simp [D, Z, e, twist]
  have hc : D.card ≤ 3 := card_le_three
  have h := abs_twisted_sum_le hq j (S := D) (Z := Z) (by simp [D]) (by simp [D])
    ((maskSet_subset _ _).trans (sub x))
  simp only [transform, convOp, he, one_div, inv_mul_eq_div, abs_div, abs_of_pos rootPos]
  rw [div_le_iff₀ rootPos]
  have : ((D.card - 1 : ℕ) : ℝ) ≤ 2 := by exact_mod_cast (show D.card - 1 ≤ 2 by omega)
  exact h.trans (by gcongr)

private lemma row_energy (hq : Fintype.card K % 4 = 1) (j : ℕ) (b : M) :
    ∑ x : K, row x (transform j b x) (transform j b x) 1 =
      (∑ y : K, probe y) * mass K j b -
        ∑ y : K, probe y * (twist j b y ^ 2 + convOp (twist j b) y ^ 2 +
          transform j b y y ^ 2) := by
  have he (x y : K) :
      (if y ∉ ({x, 0, 1} : Finset K) then
        transform j b x y * weight 1 y * transform j b x y else 0) =
        probe y * (transform j b y x ^ 2 -
          if x = y then transform j b y y ^ 2 else 0) := by
    by_cases h : x = y
    · simp [h]
    rw [transform_symm hq _ _ x y]
    simp only [mem_insert, mem_singleton, Ne.symm h, false_or, ite_eq_right h,
      sub_zero, probe, twist, maskSet, mask, prod_empty]
    by_cases u : y = 0 ∨ y = 1 <;> simp [u]
    ring
  simp only [row, sum_filter, he]
  rw [sum_comm, sum_mul, ← sum_sub_distrib]
  refine sum_congr rfl fun y _ ↦ ?_
  rw [← mul_sum, sum_sub_distrib, energy hq, sum_ite_eq', ite_eq_left (mem_univ _)]
  ring

private lemma sum_cost (hq : Fintype.card K % 4 = 1) (j : ℕ) (b : M) :
    ∑ x : K, cost j b x ≤ 1047 * (j + 2 : ℝ) ^ 2 * Q * R := by
  let a := (j + 2 : ℝ) ^ 2
  have ha : 0 ≤ a := by unfold a; positivity
  have hm : mass K j b ≤ Q * a := mass_bound hq j b
  have ht : (∑ y : K, probe y) * mass K j b ≤ 3 * R * (Q * a) :=
    mul_le_mul (le_trans (le_abs_self _) (probe_sum hq)) hm
      (by unfold mass; positivity) (by positivity)
  have hu : ∑ y : K, transform j b y y ^ 2 ≤ Q * (4 * a) := by
    refine (sum_le_card_nsmul _ _ (4 * a) ?_).trans_eq (by simp)
    intro y _
    rw [← sq_abs]
    exact (pow_le_pow_left₀ (abs_nonneg _) (transform_diag hq j b y) 2).trans_eq
      (by unfold a; ring)
  have hv : -(∑ y : K, probe y * (twist j b y ^ 2 + convOp (twist j b) y ^ 2 +
      transform j b y y ^ 2)) ≤ 18 * Q * a := by
    rw [← sum_neg_distrib]
    refine (sum_le_sum (g := fun y ↦ 3 * (twist j b y ^ 2 + convOp (twist j b) y ^ 2 +
      transform j b y y ^ 2)) ?_).trans ?_
    · intro y _
      rw [← neg_mul]
      exact mul_le_mul_of_nonneg_right (neg_le.mp (abs_le.mp (probe_bound hq y)).1)
        (by positivity)
    rw [← mul_sum, sum_add_distrib, sum_add_distrib]
    have he : ∑ y, convOp (twist j b) y ^ 2 ≤ mass K j b := convOp_l2_contraction hq _
    unfold mass at *
    linarith
  have hr : 18 * Q * a ≤ 18 * Q * a * R := le_mul_of_one_le_right (by positivity) one_root
  simp only [cost, budget, sum_add_distrib, row_energy hq, sum_const, card_univ, nsmul_eq_mul]
  push_cast
  unfold a at *
  linarith only [ht, hv, hr]

private lemma cost_floor (hq : Fintype.card K % 4 = 1) (j : ℕ) (b : M) (x : K) :
    -(3 * (Q * (j + 2 : ℝ) ^ 2)) ≤ cost j b x := by
  let _ : Fact (ringChar K ≠ 2) := ⟨Basic.ringChar_ne_two_of_card_mod_four hq⟩
  have e := energy hq j b x
  have h : ∑ y, transform j b x y ^ 2 ≤ Q * (j + 2 : ℝ) ^ 2 := by
    rw [e]
    exact le_trans (sub_le_self _ (sq_nonneg _)) ((sub_le_self _ (sq_nonneg _)).trans
      (mass_bound hq j b))
  rw [cost, budget]
  apply le_add_of_le_of_nonneg _ (by positivity)
  apply (abs_le.mp (show |row x (transform j b x) (transform j b x) 1| ≤
    3 * (Q * (j + 2 : ℝ) ^ 2) from ?_)).1
  refine (abs_sum_le_sum_abs ..).trans ?_
  refine le_trans (sum_le_sum (g := fun y ↦ 3 * transform j b x y ^ 2) ?_) ?_
  · intro y hy
    have u := not_or.mp (mt (mem_punctures_iff y).mpr
      (fun h ↦ (mem_filter.mp hy).2 (sub x h)))
    have hw : |weight 1 y| ≤ 3 :=
      (abs_chebyshev_legendreV_le (1 + 1) u.1 u.2).trans_eq (by norm_num)
    rw [mul_comm (transform j b x y), mul_assoc, ← sq, abs_mul,
      abs_of_nonneg (sq_nonneg (transform j b x y))]
    exact mul_le_mul_of_nonneg_right hw (sq_nonneg _)
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left
    ((sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ ↦ sq_nonneg _).trans h)
    (by norm_num)

private lemma chart_cost (hq : Fintype.card K % 4 = 1) (j : ℕ) (b : M) :
    ∑ x : T, cost j b x.val ≤ 1053 * (j + 2 : ℝ) ^ 2 * Q * R := by
  let D : Finset K := {0, 1}
  have hn : T ⊆ univ \ D := by
    intro x hx
    obtain ⟨h, u⟩ := Row12TriangleAndFourCyclePush.regular (K := K) ⟨x, hx⟩
    simp [D, show x ≠ 0 from h, show x ≠ 1 from u]
  rw [sum_coe_sort]
  refine (sum_le_sum_of_subset_of_nonneg hn ?_).trans ?_
  · intro x hx _
    have he : x ≠ 0 ∧ x ≠ 1 := by simpa [D] using hx
    let _ : Fact (ringChar K ≠ 2) := ⟨Basic.ringChar_ne_two_of_card_mod_four hq⟩
    obtain ⟨ι⟩ := PadicAlgCl.nonempty_ringHom_complex 2
    have h3 : 3 < Fintype.card K := by have := Basic.card_ge_five_of_card_mod_four hq; omega
    exact budget_nonneg (makeSide ι _ he h3 j b).some he h3
  have e := sum_sdiff (f := cost j b) (subset_univ D)
  have u := cost_floor hq j b (0 : K)
  have v := cost_floor hq j b (1 : K)
  have d : ∑ x ∈ D, cost j b x = cost j b (0 : K) + cost j b (1 : K) := by simp [D]
  rw [d] at e
  have hr : Q * (j + 2 : ℝ) ^ 2 ≤ Q * (j + 2 : ℝ) ^ 2 * R :=
    le_mul_of_one_le_right (by positivity) one_root
  linarith only [e, u, v, hr, sum_cost hq j b]

private def scale (i j k l : ℕ) :=
  (i + 2 : ℝ) * (j + 2 : ℝ) * (k + 2 : ℝ) * (l + 2 : ℝ)

private def loss (j l : ℕ) :=
  1 + 1053 * (j + 2 : ℝ) ^ 2 + 1053 * (l + 2 : ℝ) ^ 2

private lemma card_le : N ≤ Q := by
  rw [Fintype.card_coe]
  exact_mod_cast card_le_univ _

private lemma masked_sum (hq : Fintype.card K % 4 = 1) (i j k l : ℕ) (b c d : M) :
    |∑ x : T, weight i x.val * ∑ y ∈ univ.filter (· ∉ ({x.val, 0, 1} : Finset K)),
      transform j b x.val y * twist k c y * transform l d x.val y| ≤
      342 * scale i j k l * (loss j l * Q * R) := by
  let _ : Fact (ringChar K ≠ 2) := ⟨Basic.ringChar_ne_two_of_card_mod_four hq⟩
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum (g := fun x : T ↦
    342 * scale i j k l * (R + cost j b x.val + cost l d x.val)) ?_).trans ?_)
  · intro x _
    rw [abs_mul]
    refine (mul_le_mul (abs_weight_le hq i x) (masked_control hq x j k l b c d)
      (abs_nonneg _) (by positivity)).trans_eq ?_
    unfold scale
    ring
  rw [← mul_sum, sum_add_distrib, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_left _ (by unfold scale; positivity)
  exact (add_le_add (add_le_add (mul_le_mul_of_nonneg_right card_le (Real.sqrt_nonneg _))
    (chart_cost hq j b)) (chart_cost hq l d)).trans_eq (by unfold loss; ring)

private lemma four_total (hq : Fintype.card K % 4 = 1) (i j k l : ℕ) :
    |∑ x : T, weight i x.val * fourRow j k l x.val| ≤
      scale i j k l * (4 + 342 * loss j l) * Q * R := by
  let a (x : T) := weight i x.val *
    (kernel j x.val x.val * weight k x.val * kernel l x.val x.val)
  let f (x : T) (b c d : M) := weight i x.val *
    ∑ y ∈ univ.filter (· ∉ ({x.val, 0, 1} : Finset K)),
      transform j b x.val y * twist k c y * transform l d x.val y
  have he (x : T) : weight i x.val * fourRow j k l x.val =
      a x + (∑ b, ∑ c, ∑ d, f x b c d) / 64 := by
    rw [row_split hq, mul_add, ← mul_div_assoc]
    simp only [a, f, mul_sum]
  have hd : |∑ x : T, a x| ≤ 4 * scale i j k l * Q * R := by
    refine (abs_sum_le_sum_abs ..).trans ((sum_le_card_nsmul _ _ (4 * scale i j k l)
      ?_).trans ?_)
    · intro x _
      simp only [a, abs_mul]
      exact (mul_le_mul (abs_weight_le hq i x)
        (mul_le_mul (mul_le_mul (abs_kernel_diag_le hq j x.val) (abs_weight_le hq k x)
          (abs_nonneg _) (by positivity)) (abs_kernel_diag_le hq l x.val)
          (abs_nonneg _) (by positivity)) (by positivity) (by positivity)).trans_eq
            (by unfold scale; ring)
    rw [card_univ, nsmul_eq_mul, mul_comm]
    have ha : 0 ≤ 4 * scale i j k l := by unfold scale; positivity
    exact (mul_le_mul_of_nonneg_left card_le ha).trans
      (le_mul_of_one_le_right (by positivity) one_root)
  have ho := sum_masks_bound (fun b c d ↦ ∑ x : T, f x b c d) _
    (masked_sum hq i j k l)
  simp only [he, sum_add_distrib, ← sum_div]
  simp_rw [sum_comm (s := (univ : Finset T)) (t := (univ : Finset (Bool × Bool)))]
  refine (abs_add_le ..).trans ?_
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 64)]
  exact (add_le_add hd (div_le_div_of_nonneg_right ho (by norm_num : (0 : ℝ) ≤ 64))).trans_eq
    (by ring)

/-- An explicit constant for the four-cycle, uniform over the fields. -/
def fourConstant (i j k l : ℕ) : ℝ :=
  8 * ((i + 2 : ℝ) * (j + 2 : ℝ) * (k + 2 : ℝ) * (l + 2 : ℝ)) *
    (4 + 342 * (1 + 1053 * (j + 2 : ℝ) ^ 2 + 1053 * (l + 2 : ℝ) ^ 2))

/-- The two middle convolutions can have arbitrary ranks, including equal ranks. -/
theorem abs_four_le (hq : Fintype.card K % 4 = 1) (h13 : 13 ≤ Fintype.card K)
    (i j k l : ℕ) :
    |evaluate K (.four (P i) (P j) (P k) (P l))| ≤ fourConstant i j k l / R := by
  have h : Q ≤ 8 * N := by
    rw [Fintype.card_coe]
    exact_mod_cast (show Fintype.card K ≤ 8 * (localSet K).card by
      have := four_mul_card_localSet hq
      omega)
  have hp : 0 < Q := by positivity
  have hn : 0 < N := by linarith
  have hr := rootPos (K := K)
  let c := scale i j k l * (4 + 342 * loss j l)
  have hc : 0 ≤ c := by unfold c scale loss; positivity
  rw [four_sum hq]
  simp only [← mul_div_assoc, ← sum_div, abs_div, Nat.abs_cast]
  rw [div_le_iff₀ hn, div_le_iff₀ hp]
  refine (four_total hq i j k l).trans ?_
  change c * Q * R ≤ _
  calc
    _ ≤ c * (8 * N) * R := by gcongr
    _ = fourConstant i j k l / R * N * Q := by
      rw [show fourConstant i j k l = 8 * c by unfold c fourConstant scale loss; ring]
      field_simp
      rw [rootSq]

/-- The original choice of models has the same decay, up to the comparison error. -/
theorem abs_topAverage_le (hq : Fintype.card K % 4 = 1) (h13 : 13 ≤ Fintype.card K)
    (i j k l : ℕ) :
    |topAverage hq i j k l| ≤ (fourConstant i j k l +
      346 * (i + 2 : ℝ) * (j + 2 : ℝ) * (k + 2 : ℝ) * (l + 2 : ℝ)) / R := by
  have tri (a b : ℝ) : |b| ≤ |a| + |a - b| := by simpa using abs_sub a (a - b)
  rw [add_div]
  exact (tri _ _).trans (add_le_add (abs_four_le hq h13 i j k l)
    (abs_four_sub_topAverage_le hq i j k l))

section Limits

variable (F : ℕ → Type) [∀ n, Field (F n)] [∀ n, Fintype (F n)] [∀ n, DecidableEq (F n)]
variable (hq : ∀ n, Fintype.card (F n) % 4 = 1)
variable (hgrow : Tendsto (fun n => Fintype.card (F n)) atTop atTop)

include hq hgrow

theorem tendsto_four (i j k l : ℕ) :
    Tendsto (fun n ↦ evaluate (F n) (.four (P i) (P j) (P k) (P l))) atTop (𝓝 0) := by
  have ht := Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hgrow)
  refine squeeze_zero_norm' ?_ (ht.const_div_atTop (fourConstant i j k l))
  filter_upwards [hgrow.eventually (eventually_ge_atTop 13)] with n hn
  rw [Real.norm_eq_abs]
  exact abs_four_le (hq n) hn i j k l

theorem tendsto_topAverage (i j k l : ℕ) :
    Tendsto (fun n ↦ topAverage (hq n) i j k l) atTop (𝓝 0) :=
  (tendsto_four_iff_top F hq hgrow i j k l).mp (tendsto_four F hq hgrow i j k l)

theorem postWave64CCancellation_unconditional : PostWave64CCancellation F hq :=
  fun i j k l _ ↦ tendsto_topAverage F hq hgrow i j k l

theorem chebyshevBasisCancellation_unconditional : ChebyshevBasisCancellation F :=
  (postWave64CCancellation_iff F hq hgrow).mp
    (postWave64CCancellation_unconditional F hq hgrow)

theorem cancellation_unconditional : Cancellation F :=
  (postWave64CCancellation_iff_cancellation F hq hgrow).mp
    (postWave64CCancellation_unconditional F hq hgrow)

theorem centered_limsup_unconditional (b : ℝ) :
    ∃ r : ℝ, 0 ≤ r ∧ ∀ (G : ChebMat4) (δ : ℝ), 0 ≤ δ → δ ≤ 1 → Approximates G δ →
      (∀ i j, G i j = G j i) →
      limsup (fun n ↦ |normTrace (chartCompressed (K := F n) chartShift b ^ 2) -
        (knownSquare G + centeredCorrection b G)|) atTop ≤ 2 * r * (64 * δ) :=
  centered_limsup F hq hgrow (cancellation_unconditional F hq hgrow) b

end Limits

end Paley.FreeProb.Row12FourCycleTopAveragePush

end
