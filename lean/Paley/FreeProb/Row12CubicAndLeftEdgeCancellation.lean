/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.FreeProb.Row12SignedBoundaryCommutator
import all Paley.FreeProb.Row12SignedBoundaryCommutator
import all Paley.Arithmetic.Toolkit.MultiStepDilatedChains
import all Paley.Arithmetic.Toolkit.DilatedLegendreChains
import all Paley.Arithmetic.Toolkit.SheafPairingAndChains
import all Paley.Arithmetic.Toolkit.TameFourierLisseness
import all Paley.Arithmetic.NecklaceKatzInertia
import all Paley.Arithmetic.NecklaceSealingComplete
import all Paley.Arithmetic.NecklaceKatzSealing
import all Paley.Arithmetic.NecklaceLocalFourier
import all Paley.Arithmetic.NecklaceMiddleConvStep
import all Paley.Arithmetic.FourierGeometricIrred
import all Paley.Arithmetic.MellinModTwoEuler
import all Paley.Arithmetic.LegendreSeedFlatLines
import all Paley.Arithmetic.Toolkit.SymOnePresentedPartner
import all Paley.FreeProb.Row12SignedPairCancellation
import all Paley.FreeProb.Row12GrowingShiftedMomentsBridge
import Mathlib.Tactic

/-!
# Two marked vertices in the Row 12 traces

Fix the first vertex x. The Legendre ratio is a conference convolution of the two
quadratic characters at 0 and x. Expand the other chart indicators into masks.
For the cubic residual the empty mask was subtracted. For the signed edge every
mask acquires the root x. Both cases therefore use the same second convolution.

The test at the second vertex is a masked symmetric power twisted at x.
It has no invariants there, and its stalk at 1 has less than full rank by reflection.
If the second convolution agreed with the test geometrically, the rank balance
at x would force both generic ranks to be two. The balance at 1 would then force
the input stalk at 1 to vanish. The stalk at 0 has rank at most one, so excision
forces at least three invariants at the Fourier origin. The twisted origin has
at most two. This contradicts equality of the generic ranks.

The tensor product with the dual test thus has no top cohomology.
Its Euler characteristic on the three-punctured line gives the uniform estimate
in `maskedBound`. All norms in the convolution argument use counting measure.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

noncomputable section

namespace Paley.FreeProb.Row12CubicAndLeftEdgeCancellationPush

open Paley.Arithmetic
open AlgebraicGeometry CategoryTheory WeilSheaf FiniteField
open TameCurveBound LegendreSheaf LegendreSymPower QuadraticGauss QuadraticKummer
open AppendixAAdmissible AppendixASheaf AppendixAS3 AppendixAL2 AppendixATameFourier
open AppendixAColumnL2 NecklaceMC NecklaceLocalFourier NecklaceSealing FourierGeom MellinModTwoEuler
open NecklaceKatzInertia NecklaceSealingComplete
open Finset

local notation "E" => PadicAlgCl 2
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
local notation "q" => (Fintype.card K : ℝ)
local notation "R" => Real.sqrt q
local notation "χ" => Row12SignedBoundaryCommutatorPush.ch (K := K)
local notation "V" => legendreV K
local notation "T" => Spectral.localSet K

section Geometry

variable [Fact (ringChar K ≠ 2)] {ι : E →+* ℂ} {ψ : AddChar K E}
local notation "L" n:max => galoisExtension K n
attribute [local instance] extensionFintype extensionDecidableEq

variable {x : K} {r t : ℕ}
local notation "S" => insert x (punctures K)
local notation "X" => puncturedAffineLine K (S)

omit [Fact (ringChar K ≠ 2)] [Fintype K] in
private lemma sizeThree (hx : x ∉ punctures K) : (S).card = 3 := by
  rw [card_insert_of_notMem hx]
  simp [punctures]

open scoped Classical in
omit [Fact (ringChar K ≠ 2)] [Fintype K] in
private lemma offThree [Finite K] :
    Reduction (K := K) (fun _ z ↦ if Good (S) z then 1 else 0)
      (fun _ z ↦ if Good (S) z then 1 else 0) := by
  refine ((reduction_off x).mul reduction_open).congr ?_ ?_ <;>
    intro n _ z <;> simp [Good, ite_and, ite_not] <;> congr 2

open scoped Classical in
omit [Fintype K] in
private lemma sumThree [Finite K] {F : WeilSheaf K 2 (X)} {n : ℕ} (hn : n ≠ 0) (f : L n → E)
    (he : ∀ y, F.traceFunction n y =
      f (puncturedAffineLinePointsEquiv K (S) (L n) y).val) :
    altTrace F n = ∑ x, (if Good (S) x then 1 else 0) * f x := by
  refine alt_sum hn _ (fun y ↦ ?_) fun x hx ↦ by rw [ite_eq_right hx, zero_mul]
  have hy : Good (S) (puncturedAffineLinePointsEquiv K (S) (L n) y).val :=
    (puncturedAffineLinePointsEquiv K _ _ y).property
  rw [he, ite_eq_left hy, one_mul]

-- Interpolate the trace sum and the trace at a spare rational point together.
private lemma eulerThree {F : WeilSheaf K 2 (X)}
    (hx : x ∉ punctures K) (h13 : 13 ≤ Fintype.card K) (hF : F.IsLisse)
    (hr : ∀ x, Module.finrank E (F.stalk x).carrier = r)
    (hf : Paired F) :
    compactlySupportedEulerChar F = -2 * (r : ℤ) := by
  classical
  obtain ⟨f, ⟨g, a, h, ha⟩, he⟩ := hf
  let C := adicConstant K 2 (X)
  have hs : Vanishes fun n ↦ altTrace F n - altTrace C n * a n := by
    refine ((offThree (x := x)).mul h).sum.congr fun n hn ↦ ?_
    rw [sumThree hn _ (he n hn), sumThree hn (fun _ ↦ 1)
      (fun y ↦ traceFunction_adicConstant _ _ _ _ _), Finset.sum_mul]
    congr 1
    exact Finset.sum_congr rfl fun x _ ↦ by
      split
      next hx => rw [ha n hn x hx, one_mul, one_mul, one_mul]
      next => rw [zero_mul, zero_mul, zero_mul]
  obtain ⟨z, _, hz⟩ := exists_mem_notMem_of_card_lt_card
    (show (S).card < (univ : Finset K).card by rw [sizeThree hx, card_univ]; omega)
  let D := (puncturedDatum _ F hF).directImage
  let b := fun n ↦ D.affineLineTraceFunction n (algebraMap K (L n) z)
  have hb (n : ℕ) : Good (S) (algebraMap K (L n) z) :=
    fun x hx e ↦ hz ((algebraMap K (L n)).injective e ▸ hx)
  have hp : Vanishes fun n ↦ b n - a n := by
    refine (vanish_point h z).congr fun n hn ↦ ?_
    let e := puncturedAffineLinePointsEquiv K (S) (L n)
    let y := e.symm ⟨_, hb n⟩
    have hy := (direct_trace hF n y).trans (he n hn y)
    rw [show puncturedAffineLinePointsEquiv K _ _ y = _ from e.apply_symm_apply _] at hy
    exact congrArg₂ (· - ·) hy.symm (ha n hn _ (hb n))
  obtain ⟨v, hv, hv₀, hvn⟩ := hs.sub (hp.mul (geometric_series C))
  have hzero := ((geometric_series F).sub
    (mul_series (geometric_series C) (rational_series D z))).eq_zero hv
      (fun n hn ↦ by rw [hvn n hn]; dsimp only [b]; ring)
  have h₀ : b 0 = (r : E) := by
    let e := puncturedAffineLinePointsEquiv K (S) (L 0)
    let y := e.symm ⟨_, hb 0⟩
    have hy := direct_trace hF 0 y
    rw [show puncturedAffineLinePointsEquiv K _ _ y = _ from e.apply_symm_apply _,
      traceFunction_eq_trace, Nat.zero_div, pow_zero, LinearMap.trace_one, hr] at hy
    exact hy
  have hc : altTrace C 0 = -2 := by
    rw [altTrace_zero, compactlySupportedEulerChar_adicConstant_puncturedAffineLine]
    norm_num [sizeThree hx]
  change altTrace F 0 - altTrace C 0 * b 0 = v 0 at hzero
  rw [hv₀, sub_eq_zero, hc, h₀, altTrace_zero] at hzero
  apply Int.cast_injective (α := E)
  simpa using hzero

private lemma pairBound {F G : WeilSheaf K 2 (X)}
    (hx : x ∉ punctures K) (h13 : 13 ≤ Fintype.card K)
    (p : MovingProfile ι F t) (u : Paired F) (v : MovingProfile ι G r) (w : Paired G)
    (realG : ∀ n, n ≠ 0 → ∀ y,
      (starRingEnd ℂ) (ι (G.traceFunction n y)) = ι (G.traceFunction n y))
    (hne : ¬ Nonempty (F.obj.carrier ≅ G.obj.carrier)) :
    |∑ y : K, h_raw ι F y * h_raw ι G y| ≤ 2 * t * r * R := by
  have hf : F.IsLisse := p.geom.1
  have hg : G.IsLisse := v.geom.1
  let H := F.tensorObj (G.dual hg) hf
  have hl : H.IsLisse := hf.tensorObj hg.dual
  have hw : H.IsPunctuallyPureOfWeight ι 0 := by
    simpa only [neg_zero, add_zero] using p.pure.tensorObj hf (v.pure.dual hg)
  have hc := moving_coinvariants_dual p.geom v.geom hne
  have hr (a : (X).finitePoints) : Module.finrank E (H.stalk a).carrier = t * r := by
    unfold H
    rw [KatzMC.finrank_stalk_tensorObj, p.rank]
    exact congrArg (t * ·) ((finrankStalk_dual hg a).trans (v.rank a))
  have hp : Paired H := by
    obtain ⟨_, hu, he⟩ := u
    obtain ⟨_, hv, hd⟩ := w
    refine ⟨_, hv.mul hu, fun n hn y ↦ ?_⟩
    have eq : (G.dual hg).traceFunction n y = G.traceFunction n y :=
      ι.injective ((map_traceFunction_dual hg v.pure n y).trans (realG n hn y))
    unfold H
    rw [traceFunction_tensorObj, eq, he n hn, hd n hn]
  have he := eulerThree hx h13 hl hr hp
  have ht := subsingleton_compactlySupportedCohomology_two_of_subsingleton_coinvariants hl hc
  rw [compactlySupportedEulerChar_curve hl, Module.finrank_zero_of_subsingleton,
    Nat.cast_zero, zero_sub] at he
  have hc' : Module.finrank E (H.compactlySupportedCohomology 1).carrier = 2 * (t * r) := by
    omega
  have hb := norm_sum_puncturedAffineLine_le_finrank_h1 hl hc hw
  rw [Nat.card_eq_fintype_card, zero_add, ← Real.sqrt_eq_rpow, hc', Nat.cast_mul,
    Nat.cast_mul, Nat.cast_ofNat, ← mul_assoc] at hb
  refine le_trans ?_ ((Complex.abs_re_le_norm _).trans hb)
  rw [Finset.sum_filter_of_ne (by intro y _ hy h; exact hy (by simp [h])), Complex.re_sum]
  apply le_of_eq
  congr 1
  refine sum_congr rfl fun y _ ↦ ?_
  unfold H h_raw
  by_cases h : y ∉ S
  · let a := puncturedAffineLinePoint K (S) y h
    have e := congrArg Complex.im (realG 1 one_ne_zero a)
    simp only [Complex.conj_im] at e
    simp only [dite_eq_left h, one_mul]
    change _ = (ι ((F.tensorObj (G.dual hg) hf).traceFunction 1 a)).re
    have eq : ι ((F.tensorObj (G.dual hg) hf).traceFunction 1 a) =
        ι (G.traceFunction 1 a) * ι (F.traceFunction 1 a) := by
      rw [traceFunction_tensorObj, map_mul, map_traceFunction_dual hg v.pure, realG 1 one_ne_zero]
    rw [eq, Complex.mul_re, eq_zero_of_neg_eq e, zero_mul, sub_zero, mul_comm]
  simp only [dite_eq_right h, mul_zero, Complex.zero_re]

local notation "Y" => legendreBase K

private lemma cutPaired {F : WeilSheaf K 2 (Y)} (hF : F.IsLisse) (u : Paired F)
    (x : K) :
    Paired (cutColumn F hF (Finset.subset_insert x (punctures K))) := by
  obtain ⟨g, a, h, e⟩ := u.direct hF
  exact ⟨_, ⟨g, a, h, fun n hn y hy ↦ e n hn y fun b hb ↦ hy b (mem_insert_of_mem hb)⟩,
    fun n _ z ↦ column_all _ _ (covers_cut hF (subset_insert x _)) n z⟩

omit [DecidableEq K] [Fintype K] in
private lemma rankIso [Finite K] {A B : WeilSheaf K 2 (affineLine K)}
    (e : Nonempty (A ≅ B)) (a : K) : rationalStalkRank B a = rationalStalkRank A a := by
  let := Fintype.ofFinite K
  rw [point_rank, point_rank]
  exact (nonempty_equiv_stalk_of_iso e.some (linePoint a)).some.toLinearEquiv.finrank_eq.symm

omit [DecidableEq K] in
private lemma columnRank (D : LisseOnDenseOpen K 2) (A : Finset K)
    (h : Set.range (puncturedAffineLineIncl K A) ⊆ Set.range D.j) (a : K) :
    rationalStalkRank
        ((directImage (puncturedAffineLineIncl K A)).obj (columnSheaf D A h)) a =
      rationalStalkRank D.directImage a := by
  let i := columnInclusion D A h
  have hd := i.isOpenEmbedding.isOpen_range.dense (Set.range_nonempty _)
  exact rankIso (recover (puncturedAffineLineIncl K A) D.j i hd
    (columnInclusion_comp D A h) D.lisse (Iso.refl _)) a

omit [DecidableEq K] in
private lemma twistProfile {A Z : Finset K} {F : WeilSheaf K 2 (puncturedAffineLine K A)}
    (p : MovingProfile ι F r) (u : Paired F) (h : Z ⊆ A) :
    MovingProfile ι (maskTwistOnPunctured A Z h F) r :=
  ⟨isGeometricallyIrreducible_maskTwistOnPunctured _ _ h p.geom,
    isPunctuallyPureOfWeight_maskTwistOnPunctured _ _ h p.pure,
    fun z ↦ (finrank_stalk_maskTwistOnPunctured _ _ _ F z).trans (p.rank z),
    ((u.regular.masked h).2.trans p.euler)⟩

omit [DecidableEq K] in
private lemma symProfile (ι : E →+* ℂ) (m : ℕ) :
    MovingProfile ι (normSymPower (K := K) ι m) (m + 1) ∧
    Paired (normSymPower (K := K) ι m) := by
  classical
  obtain ⟨_, hg, hw, hr⟩ := dilatedLegendreDatum_properties (K := K) ι 1 m
  have hu : UniformTrace (normSymPower (K := K) ι m) := (uniform_sym m).twist _
  refine ⟨⟨hg, hw, hr, ?_⟩, hu⟩
  erw [euler_of_uniform hg.1 hr hu]
  norm_num [punctures]

omit [DecidableEq K] in
private lemma sameAt {A : Finset K}
    {F G : WeilSheaf K 2 (puncturedAffineLine K A)} (hf : F.IsLisse) (hg : G.IsLisse)
    (e : F.obj.carrier ≅ G.obj.carrier) (a : K) :
    rationalStalkRank (puncturedDatum _ F hf).directImage a =
      rationalStalkRank (puncturedDatum _ G hg).directImage a := by
  let i := puncturedAffineLineIncl K A
  let g := Scheme.Hom.geometricFiberMap i (comp_over i (Spec (.of K)))
  rw [point_rank, point_rank]
  exact same_rank (puncturedDatum A F hf).directImage (puncturedDatum A G hg).directImage
    ((ProEtale.adicLowerStar 2 g).mapIso e) _

open AmalgamatedCentering Row12ChebyshevBasisAndMarkedTwoReductionPush

private def symRow (m : ℕ) (x y : K) :=
  if y ∈ insert x (punctures K) then 0 else chebUHalf m (V y) * χ (y - x)

omit [DecidableEq K] [Fintype K] in
private lemma realMask [Finite K] {A Z : Finset K} (h : Z ⊆ A)
    {F : WeilSheaf K 2 (puncturedAffineLine K A)} {n : ℕ} (hn : n ≠ 0)
    (y : (puncturedAffineLine K A ↘ Spec (.of K)).fieldPoints (L n))
    (e : (starRingEnd ℂ) (ι (F.traceFunction n y)) = ι (F.traceFunction n y)) :
    let G := maskTwistOnPunctured _ _ h F
    (starRingEnd ℂ) (ι (G.traceFunction n y)) = ι (G.traceFunction n y) := by
  intro G
  have k : G.traceFunction n y =
      (maskKummerOnPunctured K 2 A Z h).traceFunction n y * F.traceFunction n y :=
    KatzMC.traceFunction_kummerTwist _ _ _ _
  rw [k, traceFunction_maskKummerOnPunctured_extension K 2 _ _ _ hn]
  simp only [map_mul, map_prod, map_intCast, e]

private lemma testSheaf (ι : E →+* ℂ) (hψ : ψ ≠ 1)
    (hq : Fintype.card K % 4 = 1) (hx : x ∉ punctures K) (h13 : 13 ≤ Fintype.card K)
    (m : ℕ) {A : Finset K} (ha : A ⊆ punctures K) :
    ∃ (G : WeilSheaf K 2 (X)) (p : MovingProfile ι G (m + 1)), Paired G ∧
      (∀ n, n ≠ 0 → ∀ y, (starRingEnd ℂ) (ι (G.traceFunction n y)) = ι (G.traceFunction n y)) ∧
      (∀ y, h_raw ι G y = (-1 : ℝ) ^ m * (mask A y * symRow m x y)) ∧
      rationalStalkRank (puncturedDatum _ G p.geom.1).directImage x = 0 ∧
      rationalStalkRank (puncturedDatum _ G p.geom.1).directImage 1 =
        rationalStalkRank (maskedDatum _ _ ha (normSymPower ι m)
          (symProfile (K := K) ι m).1.geom.1).directImage 1 := by
  obtain ⟨p, u⟩ := symProfile (K := K) ι m
  let F := maskTwistOnPunctured _ _ ha (normSymPower ι m)
  have v := twistProfile p u ha
  let h := subset_insert x (punctures K)
  let D := puncturedDatum _ F v.geom.1
  let H := cutColumn F v.geom.1 h
  obtain ⟨hg, hw, hr⟩ := columnSheaf_properties D (S) (covers_cut v.geom.1 h)
    v.geom v.pure v.rank
  have w : Paired H := cutPaired _ (u.mask _ ha) x
  have d : MovingProfile ι H (m + 1) := ⟨hg, hw, hr, by
    erw [sizeThree hx, eulerThree hx h13 hg.1 hr w]; norm_num⟩
  have b : ({x} : Finset K) ⊆ S := by simp
  refine ⟨_, twistProfile d w b, w.mask _ b, ?_, ?_, ?_, ?_⟩
  · intro n hn y
    apply realMask b hn
    unfold H cutColumn columnSheaf
    rw [traceFunction_upperStar]
    exact realMask ha hn _ (sym_real ι hn m _)
  · intro y
    by_cases hy : y ∈ S
    · simp [symRow, h_raw, hy]
    have hy' : y ∉ punctures K := fun e ↦ hy (h e)
    have ht := congrFun (realTrace_normSymPower ι m hq) (torusUnit hy')
    rw [realTrace, torusTrace_torusUnit, Pi.smul_apply, smul_eq_mul, ordinaryOp,
      Matrix.mulVec_diagonal, yInd, torusUnit_val, ite_eq_right hy', mul_one,
      Nat.add_sub_cancel, torusVertexV_eq_legendreV hq] at ht
    unfold H cutColumn F
    rw [h_raw, dite_eq_left hy, one_mul, map_traceFunction_maskTwistOnPunctured,
      columnSheaf_trace]
    erw [lineValue_puncturedDatum v.geom.1 _ hy',
      map_traceFunction_maskTwistOnPunctured, Complex.re_ofReal_mul, Complex.re_ofReal_mul,
      ht, symRow, ite_eq_right hy]
    simp only [chebUHalf, mask, prod_singleton, Row12SignedBoundaryCommutatorPush.ch,
      torusUnit_val]
    ring
  · obtain ⟨z, hz⟩ := (X ↘ Spec (.of K)).exists_mem_finitePoints
    have hb := shift_bound hψ hx (show (0 : K) ∈ punctures K by simp [punctures]) b
      d.geom.1 ⟨z, hz⟩
    have hu : rationalStalkRank (puncturedDatum _ H d.geom.1).directImage x = m + 1 := by
      refine (columnRank D (S) (covers_cut v.geom.1 h) x).trans ?_
      have hm : (linePoint x).val ∈ Set.range D.j := by
        change _ ∈ Set.range (puncturedAffineLineIncl K (punctures K))
        rw [range_puncturedAffineLineIncl, linePoint_open]
        exact hx
      obtain ⟨a, ha'⟩ := (Y ↘ Spec (.of K)).exists_mem_finitePoints
      exact (point_rank D.directImage _).trans
        ((rank_on_open D _ hm ⟨a, ha'⟩).trans (v.rank ⟨a, ha'⟩))
    rw [hu, d.rank] at hb
    exact Nat.eq_zero_of_le_zero (Nat.le_of_add_le_add_left (hb.trans_eq (Nat.add_zero _).symm))
  · have h1 := ((not_mem_punctures_iff x).mp hx).2
    exact (outside_mask b (singleton_nonempty x) d.geom.1 (by simpa using h1.symm)).trans
      (columnRank D (S) (covers_cut v.geom.1 h) 1)

private def roots (K : Type) [Field K] (_ : Fin 3) := ({0} : Finset K)

omit [Fact (ringChar K ≠ 2)] [Fintype K] [DecidableEq K] in
private lemma rootsOK (i : Fin 3) : (roots K i).Nonempty ∧ roots K i ⊆ punctures K := by
  simp [roots, punctures]

private abbrev First (ψ : AddChar K E) (hx : x ∉ punctures K) (F : WeilSheaf K 2 (X)) :=
  Prefix ψ (punctures K) (by decide) (roots K) x hx rootsOK 1 le_rfl F

omit [Fintype K] [Fact (ringChar K ≠ 2)] in
private lemma firstRank (hx : x ∉ punctures K) :
    necklaceRank (punctures K) x hx (roots K) rootsOK 1 le_rfl = 2 := by
  rw [necklaceRank_one]
  simp [roots]

private lemma firstData {F : WeilSheaf K 2 (X)} (ι : E →+* ℂ) (hψ : ψ ≠ 1)
    {hx : x ∉ punctures K} (f : First ψ hx F) :
    MovingProfile ι F 2 ∧ Paired F := by
  have hc := f.euler hψ
  rw [firstRank] at hc
  refine ⟨⟨f.geometric hψ, f.pure hψ ι, fun z ↦ ?_, ?_⟩, ?_⟩
  · have he := f.euler_at hψ z
    rw [sizeThree hx] at he
    norm_num [punctures] at hc he
    omega
  · rw [sizeThree hx, hc]
    norm_num [punctures]
  cases f with
  | next prev s ho _ =>
    cases prev with
    | start =>
      have u : Paired (shiftKummerOnPunctured K 2 (S) x (mem_insert_self _ _)) := by
        refine ⟨NecklaceSealing.shift x, ⟨_, fun _ ↦ 1, reduction_shift x, ?_⟩, ?_⟩
        · exact fun _ _ _ h ↦ sign_square _ (sub_ne_zero.mpr (h x (mem_insert_self _ _)))
        exact fun _ hn z ↦ traceFunction_shiftKummerOnPunctured_extension K 2 _ x _ hn z
      have h := u.mask _ (nextMask_subset x (rootsOK (K := K)) 0 (by decide))
      obtain ⟨g, hg, he⟩ := (h.middle s.forward ho s.inverse).twist (cyclotomicUnit K 2)
      exact ⟨g, hg, fun n hn z ↦
        (traceFunction_eq_of_iso s.normalized.some n z).symm.trans (he n hn z)⟩

private lemma firstApprox (ι : E →+* ℂ) (hψ : ψ ≠ 1) (hx : x ∉ punctures K)
    (hq : Fintype.card K % 4 = 1) :
    ∃ F : WeilSheaf K 2 (X), First ψ hx F ∧
      l2Norm (fun z ↦ pathVec (roots K) x 1 le_rfl z - h_raw ι F z (gaussPhase ι ψ)) ≤ 11 := by
  have hc : LocalCalculation hψ (punctures K) (by decide) (roots K) x hx rootsOK := by
    intro j hj
    obtain rfl : j = 0 := by omega
    intro G p _ _
    exact localPresentation_zero p hψ
  let H := shiftKummerOnPunctured K 2 (S) x (mem_insert_self _ _)
  have p : Prefix ψ (punctures K) (by decide) (roots K) x hx rootsOK 0 (by decide) H := .start
  obtain ⟨F, f, ⟨s⟩⟩ := NecklaceSealing.advance hc (j := 0) le_rfl p
  refine ⟨F, f, ?_⟩
  have hb : (punctures K).card ≤ 2 := by simp [punctures]
  let v := fun z ↦ h_raw ι H z (gaussPhase ι ψ ^ 0)
  have he : l2Norm (fun z ↦ pathVec (roots K) x 0 (by decide) z - v z) ≤ (2 : ℕ) := by
    apply initial_error _ _ hb
    · intro z hz
      simp only [v, h_raw, dite_eq_right (not_not.mpr hz)]
    intro z hz
    unfold v H
    rw [h_raw, dite_eq_left hz, traceFunction_shiftKummerOnPunctured,
      pow_zero, one_mul, map_intCast, Complex.intCast_re]
  have st := start ι hψ hx (show (1 : K) ∈ punctures K by simp [punctures])
  have hs := st.error (.inl ⟨rfl, rfl⟩) hψ hx (rootsOK (K := K) 1).2
    (rootsOK 1).1 s hb 0
  rw [pow_one] at hs
  refine (NecklaceSealingComplete.triangle hq (roots K 1) (pathVec (roots K) x 0 (by decide))
    v (fun z ↦ h_raw ι F z (gaussPhase ι ψ))).trans ((add_le_add he hs).trans ?_)
  norm_num [NecklaceSealingComplete.cost]

private lemma firstDrops {F : WeilSheaf K 2 (X)} {hx : x ∉ punctures K}
    (f : First ψ hx F) (hψ : ψ ≠ 1) {Z : Finset K} (hz : Z ⊆ S) (hn : Z.Nonempty) :
    let D := maskedDatum _ _ hz F (f.geometric hψ).1
    (x ∉ Z → rationalStalkRank D.directImage x = 1) ∧
      rationalStalkRank D.directImage 0 ≤ 1 ∧
      rationalStalkRank D.directImage 1 = if 1 ∈ Z then 0 else 2 := by
  intro D
  have sw {a : K} (ha : a ∈ punctures K) (h : a ∈ Z) :
      rationalStalkRank D.directImage a = 0 := by
    let v := singleton_subset_iff.mpr ha
    exact (switch_singleton hz h (v.trans (subset_insert x _)) _).trans
      (switched_one f hψ v (mem_singleton_self a))
  have u (a : K) (h : a ∉ Z) : rationalStalkRank D.directImage a + 1 =
      (if a ∈ insert x ({0} : Finset K) then 0 else 1) + 2 := by
    unfold D
    rw [outside_mask hz hn (f.geometric hψ).1 h]
    have e := first_drop f hψ a
    rw [firstRank] at e
    exact e
  refine ⟨fun h ↦ ?_, ?_, ?_⟩
  · simpa using u x h
  · by_cases h : 0 ∈ Z
    · exact (sw (by simp [punctures]) h).le.trans (by decide)
    have e := u 0 h
    simp at e
    omega
  split
  next h => exact sw (by simp [punctures]) h
  next h =>
    have e := u 1 h
    simp [((not_mem_punctures_iff x).mp hx).2.symm] at e
    omega

section Reflection

local notation "H" m:max => normSymPower (K := K) ι m
local notation "P" n:max => Scheme.Hom.fieldPoints (Y ↘ Spec (CommRingCat.of K)) (L n)

omit [DecidableEq K] in
private lemma symMaskTrace (m : ℕ) {n : ℕ} (hn : n ≠ 0) (z : P n) (b : Bool) :
    (openMaskSheaf b b (H m)).traceFunction n z =
      mult (maskSet b b) n (AppendixASheaf.baseCoord (L n) z) * (H m).traceFunction n z := by
  have h := maskSet_subset (K := K) b b
  rw [openMaskSheaf, maskTwistOnPunctured, KatzMC.traceFunction_kummerTwist]
  change (maskKummerOnPunctured K 2 _ _ h).traceFunction n z * _ = _
  rw [traceFunction_maskKummerOnPunctured_extension K 2 _ _ _ hn]
  rfl

omit [DecidableEq K] [Fact (ringChar K ≠ 2)] [Fintype K] in
private lemma multReflect [Finite K] (b : Bool) (n : ℕ) (a : L n) :
    mult (maskSet b b) n (1 - a) = mult (k := K) (maskSet b b) n a := by
  cases b
  · simp [mult, maskSet]
  simp only [mult, maskSet, punctures, prod_cons, prod_singleton, NecklaceSealing.shift,
    signAt, map_zero, map_one, sub_zero, ← Int.cast_mul, ← map_mul,
    show (1 - a) * (1 - a - 1) = a * (a - 1) by ring]

omit [DecidableEq K] in
private lemma bothReflection (m : ℕ) (b : Bool) :
    let F := openMaskSheaf b b (H m)
    Nonempty (F.obj.carrier ≅ (openOneSubSheaf F).obj.carrier) := by
  intro F
  obtain ⟨p, u⟩ := symProfile (K := K) ι m
  have v := twistProfile p u (maskSet_subset b b)
  have hg := isGeometricallyIrreducible_openOneSubSheaf (F := F) v.geom
  have wg := isPunctuallyPureOfWeight_openOneSubSheaf (F := F) v.pure
  by_contra hn
  obtain ⟨C, h⟩ := tensor_bound ι (F := F) v.geom hg v.pure wg hn
  refine sym_square_large (K := K) ι m C fun n hn ↦ ?_
  specialize h n hn
  have he (z : P(2 * n)) :
      (F.tensorObj ((openOneSubSheaf F).dual hg.1) v.geom.1).traceFunction (2 * n) z =
        (H m).traceFunction (2 * n) z ^ 2 := by
    have hn' : 2 * n ≠ 0 := by omega
    have hz := (puncturedAffineLinePointsEquiv K (punctures K) _ z).property
    have eq : (openOneSubSheaf F).traceFunction (2 * n) z = F.traceFunction (2 * n) z := by
      have er := reflected_value ι hn m z
      rw [openOneSubSheaf, traceFunction_upperStar] at er
      unfold F
      rw [openOneSubSheaf, traceFunction_upperStar, symMaskTrace m hn', symMaskTrace m hn',
        er, baseCoord_mobiusOneSub, multReflect]
    have hs : mult (maskSet b b) (2 * n) (AppendixASheaf.baseCoord (L (2 * n)) z) ^ 2 = 1 :=
      mult_good fun c hc ↦ hz c (maskSet_subset b b hc)
    have hr : (starRingEnd ℂ) (ι (F.traceFunction (2 * n) z)) = ι (F.traceFunction (2 * n) z) :=
      realMask (maskSet_subset b b) hn' z (sym_real ι hn' m z)
    have hd : ((openOneSubSheaf F).dual hg.1).traceFunction (2 * n) z =
        F.traceFunction (2 * n) z := ι.injective (by
      rw [map_traceFunction_dual hg.1 wg, eq, hr])
    erw [traceFunction_tensorObj, hd, ← sq]
    unfold F
    rw [symMaskTrace m hn', mul_pow, hs, one_mul]
  simp_rw [he] at h
  exact h

end Reflection

omit [DecidableEq K] in
private lemma symDrop (ι : E →+* ℂ) (hψ : ψ ≠ 1) (m : ℕ) (hm : 1 ≤ m)
    {A : Finset K} (ha : A ⊆ punctures K) :
    rationalStalkRank (maskedDatum _ _ ha (normSymPower ι m)
      (symProfile (K := K) ι m).1.geom.1).directImage 1 < m + 1 := by
  classical
  obtain ⟨p, u⟩ := symProfile (K := K) ι m
  have cap {F : WeilSheaf K 2 (Y)} (v : MovingProfile ι F (m + 1))
      (e : F.obj.carrier ≅ (openOneSubSheaf F).obj.carrier) :
      rationalStalkRank (puncturedDatum _ F v.geom.1).directImage 1 < m + 1 := by
    let D := puncturedDatum _ F v.geom.1
    obtain ⟨z, hz⟩ := (Y ↘ Spec (.of K)).exists_mem_finitePoints
    obtain ⟨P, _, hp, -⟩ := exists_middleConvolution_geometricallyIrreducible (D := D)
      hψ v.geom ((show 2 ≤ m + 1 by omega).trans_eq (v.rank ⟨z, hz⟩).symm) v.pure
    have he : compactlySupportedEulerChar F =
        compactlySupportedEulerChar D.directImage -
          ((rationalStalkRank D.directImage 0 : ℤ) + rationalStalkRank D.directImage 1) := by
      have hh := compactlySupportedEulerChar_puncturedAffineLine F
      simp only [punctures, sum_cons, sum_singleton] at hh
      exact hh
    have h : rationalStalkRank D.directImage 0 = rationalStalkRank D.directImage 1 := by
      rw [point_rank, point_rank]
      exact rank_reflection F v.geom.1 e
    rw [v.euler, eulerChar_directImage_fourierPartner hp, h] at he
    change rationalStalkRank D.directImage 1 < m + 1
    rw [show (punctures K).card = 2 by simp [punctures]] at he
    omega
  by_cases h : 1 ∈ A
  · have hb := maskSet_subset (K := K) true true
    have ho : (1 : K) ∈ maskSet true true := by simp [maskSet, punctures]
    let v := singleton_subset_iff.mpr (ha h)
    refine lt_of_eq_of_lt (switch_singleton ha h v p.geom.1) ?_
    rw [← switch_singleton hb ho v p.geom.1]
    exact cap (twistProfile p u hb) (bothReflection (K := K) (ι := ι) m true).some
  rcases A.eq_empty_or_nonempty with e | ne
  · subst A
    exact cap (twistProfile p u (maskSet_subset false false))
      (bothReflection (K := K) (ι := ι) m false).some
  exact lt_of_eq_of_lt (outside_mask ha ne p.geom.1 h) (cap p (reflection_iso ι m).some)

set_option maxHeartbeats 650000 in
-- Compare generic ranks and three boundary stalks of the same Fourier partners.
private lemma separated {F G W : WeilSheaf K 2 (X)} {hx : x ∉ punctures K}
    {Z : Finset K} (hz : Z ⊆ S) (hn : Z.Nonempty) (f : First ψ hx F)
    (hψ : ψ ≠ 1) {P : LisseOnDenseOpen K 2} (hw : W.IsLisse)
    (hp : (maskedDatum _ _ hz F (f.geometric hψ).1).IsFourierPartner ψ P)
    (ho : (gmOpen K : Set _) ⊆ Set.range P.j.base)
    (hi : P.kummerTwist.IsFourierPartner ψ⁻¹ (puncturedDatum _ W hw))
    (p : MovingProfile ι (movingOutput ι hψ W) t)
    (v : MovingProfile ι G r) (hr : 2 ≤ r)
    (hx' : rationalStalkRank (puncturedDatum _ G v.geom.1).directImage x = 0)
    (h1 : rationalStalkRank (puncturedDatum _ G v.geom.1).directImage 1 < r) :
    ¬ Nonempty ((movingOutput ι hψ W).obj.carrier ≅ G.obj.carrier) := by
  rintro ⟨e⟩
  have ht : t = r := by
    by_contra h
    exact moving_not_iso_of_rank_ne p.rank v.rank h ⟨e⟩
  let D := maskedDatum _ _ hz F (f.geometric hψ).1
  let U := puncturedDatum _ W hw
  obtain ⟨z, _⟩ := f.rank
  obtain ⟨a, ha⟩ := (P.U ↘ Spec (.of K)).exists_mem_finitePoints
  have hb := inverse_rank f hψ hz hp hi ho ⟨a, ha⟩ z
  rw [forward_rank f hψ hz hp, firstRank] at hb
  have ht' := p.rank z
  rw [movingOutput, finrank_stalk_constantTwist, finrank_stalk_constantTwist, ht] at ht'
  change Module.finrank E (W.stalk z).carrier + _ = _ at hb
  rw [ht'] at hb
  have balance (b : K) :
      rationalStalkRank (puncturedDatum _ G v.geom.1).directImage b + 2 =
        rationalStalkRank D.directImage b + r := by
    have eq := sameAt p.geom.1 v.geom.1 e b
    rw [point_rank, point_rank] at eq
    have hu := (rank_twist (U.constantTwist (cyclotomicUnit K 2)) (phaseUnit ι hψ)
      (linePoint b)).trans (rank_twist U _ _)
    have h := f.stalk_balance hψ hz hp hi ho (linePoint b)
    rw [correctionRank_eq_finrank_origin ho] at h
    have he : Module.finrank E (U.directImage.stalk (linePoint b)).carrier =
        Module.finrank E ((puncturedDatum _ G v.geom.1).directImage.stalk (linePoint b)).carrier :=
      hu.symm.trans eq
    rw [point_rank, point_rank]
    change Module.finrank E (U.directImage.stalk (linePoint b)).carrier + _ =
      Module.finrank E (D.directImage.stalk (linePoint b)).carrier + _ at h
    rw [he] at h
    omega
  obtain ⟨_, h0, hu⟩ := firstDrops f hψ hz hn
  have bx := balance x
  have b := balance 1
  rw [hx'] at bx
  have hu' : rationalStalkRank D.directImage 1 = 0 := by
    rw [hu] at b ⊢
    split at b <;> split <;> first | rfl | omega
  have he' : compactlySupportedEulerChar D.sheaf =
      compactlySupportedEulerChar D.directImage -
        ∑ a ∈ S, (rationalStalkRank D.directImage a : ℤ) :=
    compactlySupportedEulerChar_puncturedAffineLine D.sheaf
  have hd : compactlySupportedEulerChar D.sheaf = -4 := by
    refine (f.expansion.masked hz).2.trans ?_
    rw [f.euler hψ, firstRank]
    norm_num [punctures]
  rw [hd, eulerChar_directImage_fourierPartner (D := D) hp, sum_insert hx] at he'
  simp only [punctures, sum_cons, sum_singleton, hu', Nat.cast_zero, add_zero] at he'
  have hk := twisted_origin_le f hψ hz hp
  rw [firstRank] at hk
  change rationalStalkRank D.directImage 0 ≤ 1 at h0
  omega

private lemma transfer {G : WeilSheaf K 2 (X)} (p : MovingProfile ι G r)
    (u v w : K → ℝ) (he : l2Norm (fun y ↦ u y - v y) ≤ 11)
    (hw : ∀ y ∉ S, |v y - w y| ≤ 10 / R)
    (hs : |∑ y, w y * h_raw ι G y| ≤ 12 * r * R) :
    |∑ y, u y * h_raw ι G y| ≤ 33 * r * R := by
  let g := fun y ↦ h_raw ι G y
  have hb (y : K) : |g y| ≤ r := by
    unfold g h_raw
    split
    next h =>
      rw [one_mul]
      refine (Complex.abs_re_le_norm _).trans ?_
      simpa [p.rank] using norm_map_traceFunction_le p.pure.hasWeightsAtMost 1
        (puncturedAffineLinePoint K (S) y h)
    simp
  have h₂ : l2Norm g ≤ r * R := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    have hc := sum_le_sum (s := univ) fun y _ ↦ sq_le_sq.mpr
      ((hb y).trans (le_abs_self _))
    simpa only [sum_const, card_univ, nsmul_eq_mul, mul_pow, Real.sq_sqrt (by positivity : 0 ≤ q),
      mul_comm] using hc
  have h₁ := (abs_sum_mul_le_l2Norm_mul (fun y ↦ u y - v y) g).trans
    (mul_le_mul he h₂ (l2Norm_nonneg _) (by norm_num))
  have h₃ : |∑ y, (v y - w y) * g y| ≤ 10 * r * R := by
    refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum (g := fun _ ↦ 10 / R * r)
      fun y _ ↦ ?_).trans ?_)
    · by_cases h : y ∈ S
      · rw [show g y = 0 from dite_eq_right (not_not.mpr h), mul_zero, abs_zero]
        positivity
      rw [abs_mul]
      exact mul_le_mul (hw y h) (hb y) (abs_nonneg _) (by positivity)
    rw [sum_const, card_univ, nsmul_eq_mul]
    apply le_of_eq
    field_simp
    rw [Real.sq_sqrt (by positivity)]
  change |∑ y, u y * g y| ≤ _
  have e (y : K) : u y * g y = (u y - v y) * g y + (v y - w y) * g y + w y * g y := by ring
  simp only [e, sum_add_distrib]
  exact (abs_add_le ..).trans ((add_le_add ((abs_add_le ..).trans (add_le_add h₁ h₃))
    hs).trans_eq (by ring))

set_option maxHeartbeats 500000 in
-- Keep the two normalizations and both approximation estimates in one proof.
private lemma maskedBound (h13 : 13 ≤ Fintype.card K) (hq : Fintype.card K % 4 = 1)
    (hx : x ∉ punctures K) {A Z : Finset K} (ha : A ⊆ punctures K)
    (hz : Z ⊆ S) (hn : Z.Nonempty) (m : ℕ) (hm : 1 ≤ m) :
    |∑ y, convOp (fun z ↦ mask Z z * pathVec (roots K) x 1 le_rfl z) y *
      (mask A y * symRow m x y)| ≤ 33 * (m + 1 : ℕ) * R := by
  obtain ⟨ι⟩ := PadicAlgCl.nonempty_ringHom_complex 2
  obtain ⟨ψ, hψ⟩ := AddChar.exists_ne_one_of_isAlgClosed K E (by
    rw [ringChar.eq_zero]
    exact (CharP.char_is_prime K (ringChar K)).ne_zero.symm)
  obtain ⟨G, v, w, gr, ev, gx, go⟩ := testSheaf ι hψ hq hx h13 m ha
  have g1 := go.trans_lt (symDrop ι hψ m hm ha)
  obtain ⟨F, f, hf⟩ := firstApprox ι hψ hx hq
  obtain ⟨p, u⟩ := firstData ι hψ f
  have k := twistProfile p u hz
  obtain ⟨P, W, hw, t, hp, ho, hi, ht, d, a⟩ :=
    paired_partner hψ k (u.mask _ hz) le_rfl (sizeThree hx)
  have ne := separated hz hn f hψ hw hp ho hi d v (by omega) gx g1
  let B := movingOutput ι hψ W
  let c := phaseUnit ι hψ
  have dp : MovingProfile ι (B.constantTwist c) t := by
    have ht' := d.pure.constantTwist (b := c) (c := 0) (by
      rw [norm_map_phaseUnit, Real.logb_one, mul_zero])
    rw [add_zero] at ht'
    exact ⟨d.geom, ht', fun z ↦ (finrank_stalk_constantTwist B c z).trans (d.rank z),
      (TameEulerChar.eulerChar_constantTwist B c).trans d.euler⟩
  have hs := pairBound hx h13 dp (a.twist c) v w gr ne
  have hc : correctionRank P ≤ 2 * 2 := by
    rw [correctionRank_eq_finrank_origin ho]
    exact (twisted_origin_le f hψ hz hp).trans ((firstRank hx).le.trans (by decide))
  obtain ⟨z, he⟩ := f.rank
  rw [firstRank] at he
  let U := fun z ↦ pathVec (roots K) x 1 le_rfl z
  let J := fun z ↦ h_raw ι F z (gaussPhase ι ψ)
  let M := fun y ↦ h_raw ι (B.constantTwist c) y
  have hw' (y : K) (hy : y ∉ S) :
      |convOp (fun z ↦ mask Z z * J z) y - M y| ≤ 10 / R := by
    have hu := regular_step_bound_of_partners (hF := p.geom.1) (hZ := hz)
      hψ p.pure hp hi he.le hc (norm_gaussPhase hψ ι) y
    have eq : h_mc ι ψ (puncturedDatum _ W hw) y (gaussPhase ι ψ) = M y := by
      unfold M B c movingOutput
      rw [h_mc_eq_normalize, h_raw, dite_eq_left hy, traceFunction_constantTwist,
        traceFunction_constantTwist, pow_one, map_mul, map_mul, map_phaseUnit,
        ← lineValue_puncturedDatum (hw.constantTwist (b := cyclotomicUnit K 2)) _ hy,
        one_mul, ← mul_assoc]
      rfl
    rw [eq] at hu
    norm_num [punctures] at hu
    exact hu
  have he' : l2Norm (fun y ↦ convOp (fun z ↦ mask Z z * U z) y -
      convOp (fun z ↦ mask Z z * J z) y) ≤ 11 := by
    refine (NecklaceSealingComplete.triangle hq Z U J _).trans ?_
    refine (add_le_add hf le_rfl).trans ?_
    simp [J, l2Norm]
  have hb := transfer v (convOp fun z ↦ mask Z z * U z)
    (convOp fun z ↦ mask Z z * J z) M
    he' hw' (hs.trans (by
        have : (t : ℝ) ≤ 6 := by exact_mod_cast (show t ≤ 6 by omega)
        gcongr
        linarith))
  simp only [ev, mul_left_comm _ ((-1 : ℝ) ^ m), ← mul_sum, abs_mul, abs_pow, abs_neg,
    abs_one, one_pow, one_mul] at hb
  exact hb

end Geometry

open Row12SignedBoundaryCommutatorPush
open Row12ChebyshevBasisAndMarkedTwoReductionPush AmalgamatedCentering
open Paley.Quartet Paley.Spectral

private lemma regular (x : T) : x.val ∉ punctures K := by
  refine (not_mem_punctures_iff _).mpr ⟨?_, (ptReg x).1⟩
  have h := (ptReg x).2
  intro e
  simp [e] at h

private lemma pathRatio (hq : Fintype.card K % 4 = 1) (x : T) (z : K) :
    pathVec (roots K) x.val 1 le_rfl z = V (z / x.val) := by
  have hx := ((not_mem_punctures_iff _).mp (regular x)).1
  have ex : χ x.val = 1 := by simp [ch, (ptReg x).2]
  rw [pathVec, convOp, legendreV, one_div, div_eq_inv_mul]
  congr 1
  symm
  refine Fintype.sum_equiv (Equiv.mulRight₀ _ hx) _ _ fun t ↦ ?_
  simp only [Equiv.mulRight₀_apply, pathVec, roots, mask, prod_singleton, sub_zero]
  change χ (t * (t - 1) * (t - z / x.val)) =
    χ (z - t * x.val) * (χ (t * x.val) * χ (t * x.val - x.val))
  rw [csub hq, show t * x.val - z = (t - z / x.val) * x.val by
    rw [sub_mul, div_mul_cancel₀ _ hx], ← sub_one_mul]
  simp only [cmul, ex]
  ring

private lemma expandChart (hq : Fintype.card K % 4 = 1) (f : K → ℝ) :
    4 * ∑ y : T, f y.val =
      (∑ y, f y) + (∑ y, mask {0} y * f y) + (∑ y, mask {1} y * f y) +
        (∑ y, mask (punctures K) y * f y) - 2 * f 0 - 2 * f 1 := by
  have eq : ∑ y : T, f y.val = ∑ y, if y ∈ T then f y else 0 := by
    rw [sum_coe_sort T, ← sum_filter]; simp
  rw [eq, mul_sum, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib,
    show 2 * f 0 = ∑ y : K, if y = 0 then 2 * f y else 0 by simp]
  rw [show 2 * f 1 = ∑ y : K, if y = 1 then 2 * f y else 0 by simp,
    ← sum_sub_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun y _ ↦ ?_
  simp only [mask, prod_singleton, punctures, prod_cons, sub_zero, localSet, mem_filter,
    mem_univ, true_and]
  by_cases h : y = 0
  · rw [h, Basic.quadraticChar_sub_comm hq (0 : K) 1]
    simp
    ring
  by_cases k : y = 1
  · simp [k]; ring
  rcases quadraticChar_dichotomy h with a | a <;>
    rcases quadraticChar_dichotomy (sub_ne_zero.mpr k) with b | b <;>
      norm_num [a, b, h, k]
  ring

private def mark (i : ℕ) (x : T) := (centeredCheb i).val.eval (V x.val)

private lemma markLe (hq : Fintype.card K % 4 = 1) (i : ℕ) (x : T) :
    |mark i x| ≤ i + (2 : ℝ) := by
  rw [mark, ← vertexV_eq_legendreV hq]
  exact (markBound hq _ x).trans (markMax_centeredCheb_le i)

private def row (x : T) (j : ℕ) (z : K) :=
  ∑ y : T, mark j y * χ (x.val - y.val) * χ (y.val - z) * V (z / x.val)

private lemma rowTrivial (hq : Fintype.card K % 4 = 1) (x : T) (j : ℕ) (z : K) :
    |row x j z| ≤ 2 * (j + 2 : ℝ) * q := by
  have b (a : K) (ha : a ≠ 0) : |V a| ≤ 2 := by
    have h := abs_torusVertexV_le_two hq (Units.mk0 a ha)
    rw [torusVertexV_eq_legendreV hq] at h
    exact h
  have hv : |V (z / x.val)| ≤ 2 := by
    by_cases h : z / x.val = 0
    · rw [h, ← legendreV_one_sub hq, sub_zero]
      exact b _ one_ne_zero
    exact b _ h
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum (g := fun _ ↦ 2 * (j + 2 : ℝ))
    fun y _ ↦ ?_).trans ?_)
  · simp only [abs_mul]
    rw [mul_comm (2 : ℝ)]
    gcongr
    exact ((mul_le_of_le_one_right (by positivity) (cb _)).trans
      (mul_le_of_le_one_right (by positivity) (cb _))).trans (markLe hq j y)
  rw [sum_const, card_univ, nsmul_eq_mul, mul_comm]
  exact mul_le_mul_of_nonneg_left (size T) (by positivity)

/-- For a fixed first vertex, any nonempty mask gives cancellation in the two remaining sums. -/
private lemma rowMask (hq : Fintype.card K % 4 = 1) (h13 : 13 ≤ Fintype.card K)
    (x : T) (j : ℕ) {Z : Finset K} (hz : Z ⊆ insert x.val (punctures K)) (hn : Z.Nonempty) :
    |∑ z, mask Z z * row x j z| ≤ 33 * (j + 2 : ℝ) * q := by
  let _ : Fact (ringChar K ≠ 2) := ⟨Basic.ringChar_ne_two_of_card_mod_four hq⟩
  let u := convOp fun z ↦ mask Z z * pathVec (roots K) x.val 1 le_rfl z
  let f := fun y ↦ u y * symRow (j + 1) x.val y
  have b (A : Finset K) (ha : A ⊆ punctures K) :
      |∑ y, mask A y * f y| ≤ 33 * (j + 2 : ℝ) * R := by
    simp only [f, mul_left_comm (mask A _) (u _)]
    simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, add_assoc, one_add_one_eq_two] using
      maskedBound h13 hq (regular x) ha hz hn (j + 1) (by omega)
  have b0 : |∑ y, f y| ≤ 33 * (j + 2 : ℝ) * R := by
    simpa [mask] using b ∅ (empty_subset _)
  have h := expandChart hq f
  have e0 : f 0 = 0 := by simp [f, symRow, punctures]
  have e1 : f 1 = 0 := by simp [f, symRow, punctures]
  rw [e0, e1, mul_zero, sub_zero, sub_zero] at h
  have hb : |∑ y : T, f y.val| ≤ 33 * (j + 2 : ℝ) * R := by
    have hh := abs_add_le (∑ y, f y) (∑ y, mask {0} y * f y)
    have h₁ := hh.trans (add_le_add b0 (b {0} (by simp [punctures])))
    have h₂ := (abs_add_le ..).trans (add_le_add h₁ (b {1} (by simp [punctures])))
    have h₃ := (abs_add_le ..).trans (add_le_add h₂ (b _ (Finset.Subset.refl _)))
    rw [← h, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)] at h₃
    linarith only [h₃]
  have eq (y : T) : symRow (j + 1) x.val y.val = mark j y * χ (x.val - y.val) := by
    by_cases h : y.val = x.val
    · simp [symRow, h, ch]
    rw [symRow, ite_eq_right (by simpa [h] using regular y), csub hq, mark,
      centeredCheb, chebUPoly_eval]
  have he : ∑ z, mask Z z * row x j z = R * ∑ y : T, f y.val := by
    simp only [row, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun y _ ↦ ?_
    unfold f u
    rw [eq, convOp, one_div, ← mul_assoc, ← mul_assoc R (R)⁻¹,
      mul_inv_cancel₀ (by positivity : R ≠ 0),
      one_mul, sum_mul]
    refine sum_congr rfl fun z _ ↦ ?_
    rw [pathRatio hq]
    unfold ch
    ring
  rw [he, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  refine (mul_le_mul_of_nonneg_left hb (by positivity)).trans_eq ?_
  rw [mul_left_comm, Real.mul_self_sqrt (by positivity)]

private def fluct (z : K) : ℝ := if z ∈ T then 3 else -1

private lemma rowCubic (hq : Fintype.card K % 4 = 1) (h13 : 13 ≤ Fintype.card K)
    (x : T) (j : ℕ) :
    |∑ z, fluct z * row x j z| ≤ 107 * (j + 2 : ℝ) * q := by
  let f := row x j
  have he : ∑ z, fluct z * f z = 4 * (∑ z : T, f z.val) - ∑ z, f z := by
    rw [sum_coe_sort T, show ∑ z ∈ T, f z = ∑ z, if z ∈ T then f z else 0 by
      rw [← sum_filter]; simp, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun z _ ↦ ?_
    unfold fluct
    split <;> ring
  rw [he, expandChart hq]
  have b (A : Finset K) (ha : A ⊆ punctures K) (hn : A.Nonempty) :=
    abs_le.mp (rowMask hq h13 x j (ha.trans (subset_insert _ _)) hn)
  have u := b {0} (by simp [punctures]) (singleton_nonempty _)
  have v := b {1} (by simp [punctures]) (singleton_nonempty _)
  have w := b _ (Finset.Subset.refl _) ⟨0, by simp [punctures]⟩
  have a := abs_le.mp (rowTrivial hq x j 0)
  have c := abs_le.mp (rowTrivial hq x j 1)
  unfold f
  rw [abs_le]
  constructor <;> linarith only [u.1, u.2, v.1, v.2, w.1, w.2, a.1, a.2, c.1, c.2]

private lemma rowSigned (hq : Fintype.card K % 4 = 1) (h13 : 13 ≤ Fintype.card K)
    (x : T) (j : ℕ) :
    |∑ z : T, χ (z.val - x.val) * row x j z.val| ≤ 35 * (j + 2 : ℝ) * q := by
  let f := fun z ↦ χ (z - x.val) * row x j z
  have b (A : Finset K) (ha : A ⊆ punctures K) :
      |∑ z, mask A z * f z| ≤ 33 * (j + 2 : ℝ) * q := by
    have hu := rowMask hq h13 x j (insert_subset_insert x.val ha) (insert_nonempty _ _)
    have e (z : K) : mask (insert x.val A) z * row x j z = mask A z * f z := by
      rw [mask, prod_insert (show x.val ∉ A from fun he ↦ regular x (ha he))]
      unfold mask f ch
      ring
    simp only [e] at hu
    exact hu
  have he : |∑ z, f z| ≤ 33 * (j + 2 : ℝ) * q := by
    simpa [mask] using b ∅ (empty_subset _)
  have small (z : K) : |f z| ≤ 2 * (j + 2 : ℝ) * q := by
    rw [show f z = χ (z - x.val) * row x j z from rfl, abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (cb _)).trans (rowTrivial hq x j z)
  have h := expandChart hq f
  have u := abs_le.mp (b {0} (by simp [punctures]))
  have v := abs_le.mp (b {1} (by simp [punctures]))
  have w := abs_le.mp (b _ (Finset.Subset.refl _))
  have a := abs_le.mp (small 0)
  have c := abs_le.mp (small 1)
  rw [abs_le] at he
  change |∑ z : T, f z.val| ≤ _
  rw [abs_le]
  constructor <;> linarith only [h, he.1, he.2, u.1, u.2, v.1, v.2, w.1, w.2,
    a.1, a.2, c.1, c.2]

open Row12CenteredCycleExpansionPush Row12GrowingShiftedMomentsBridge
open Row12SecondMomentPush Row12FromOpenWordBridge ChartToOpenPathComparison
open FiveFaceCliqueBridge TwoCopiesRowLimitBridge Row12TwoCopyOperatorBridge
open Row12SpectralTailAndAnchorBridge Row12IndependentMarkBridge Row12DistinctTripleRepair
open CliqueFrameArithmeticBridge QuartetFreeMoments Row10AndRow7OpenWordBridge
open Row12BothEdgesCancellationPush Matrix

private lemma cubicRows (hq : Fintype.card K % 4 = 1) (i j : ℕ) :
    cubicResidual K (centeredCheb i) (centeredCheb j) =
      3 * (∑ x : T, mark i x * ∑ z, fluct z * row x j z) /
        (16 * q * R * Fintype.card T) := by
  rw [cubicResidual_sum hq]
  congr 2
  refine sum_congr rfl fun x _ ↦ ?_
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun z _ ↦ ?_
  rw [row, mul_sum, mul_sum]
  refine sum_congr rfl fun y _ ↦ ?_
  unfold fluct mark
  ring

local notation "L" => localX K

open Row12SignedPairCancellationPush (edge_perm)

private def signedPiece (K : Type) [Field K] [Fintype K] [DecidableEq K]
    (i j : Fin 3) : ChartMat K :=
  Matrix.of fun z x ↦ projConfR K (some z.val) (some x.val) * piece K i j z x

private lemma signedPerm (hq : Fintype.card K % 4 = 1) (p s : Centered)
    (σ : Equiv.Perm (Fin 3)) :
    normTrace (D K p * L * D K s * (L * signedPiece K (σ 0) (σ 1))) =
      normTrace (D K p * L * D K s * (L * signedPiece K 0 1)) := by
  let e := Equiv.ofBijective (permLocal hq σ)
    (Finite.injective_iff_bijective.mp (Row5FiniteFieldChart.permLocal_injective hq σ))
  have hl (x y : T) : L (e x) (e y) = L x y := by
    simp only [localX, of_apply, projU, Matrix.smul_apply, e, Equiv.ofBijective_apply,
      edge_perm hq]
  symm
  simp only [normTrace, Matrix.trace, diag_apply, D]
  refine congrArg (fun t : ℝ => t / Fintype.card T) ?_
  refine Fintype.sum_equiv e _ _ fun x => ?_
  conv_lhs => rw [Matrix.mul_apply]
  conv_rhs => rw [Matrix.mul_apply]
  refine Fintype.sum_equiv e _ _ fun y => ?_
  rw [mul_diagonal, mul_diagonal, diagonal_mul, diagonal_mul, Matrix.mul_apply,
    Matrix.mul_apply, mul_sum, mul_sum]
  refine Fintype.sum_equiv e _ _ fun z => ?_
  rw [hl, hl]
  simp only [signedPiece, piece, of_apply, e, Equiv.ofBijective_apply, permV hq,
    edge_perm hq, Row12SignedPairCancellationPush.rotate hq]

private lemma signedPieces (hq : Fintype.card K % 4 = 1) :
    opB1 K = signedPiece K 0 1 + signedPiece K 0 2 + signedPiece K 1 2 := by
  ext z x
  simp only [opB1, piecesEq hq, signedPiece, of_apply, Matrix.add_apply,
    Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, projConfR_some_some hq]
  by_cases h : z = x
  · simp [h]
  rw [ite_eq_right h]
  ring

private lemma signedRows (hq : Fintype.card K % 4 = 1) (i j : ℕ) :
    evaluate K (.leftEdge 1 (centeredCheb i) (centeredCheb j)) =
      3 * (∑ x : T, mark i x * ∑ z : T, χ (z.val - x.val) * row x j z.val) /
        (4 * q * R * Fintype.card T) := by
  let p := centeredCheb i
  let s := centeredCheb j
  let tr := fun a b ↦ normTrace (D K p * L * D K s * (L * signedPiece K a b))
  have e : evaluate K (.leftEdge 1 p s) = 3 * tr 0 1 := by
    have perm (u v : Fin 3) (σ : Equiv.Perm (Fin 3)) (hu : σ 0 = u) (hv : σ 1 = v) :
        tr u v = tr 0 1 := by
      rw [← hu, ← hv]
      exact signedPerm hq p s σ
    have a := perm 0 2 (Equiv.swap 1 2) (by decide) (by decide)
    have b := perm 1 2 (Equiv.swap 0 1 * Equiv.swap 1 2) (by decide) (by decide)
    rw [evaluate, show opBb K 1 = opB1 K by simp [opBb], sandwich, signedPieces hq,
      ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc _ L (_ + _)]
    simp only [Matrix.mul_add, normTrace_add']
    exact (show tr 0 1 + tr 0 2 + tr 1 2 = 3 * tr 0 1 by rw [a, b]; ring)
  rw [e]
  unfold tr
  rw [normTrace, Matrix.trace, div_mul_eq_div_div, ← mul_div_assoc,
    mul_div_assoc 3 _ (4 * q * R)]
  congr 2
  rw [sum_div]
  refine sum_congr rfl fun x _ ↦ ?_
  rw [diag_apply, Matrix.mul_apply, mul_sum, sum_div]
  simp only [row, mul_sum, sum_div]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun y _ ↦ ?_
  rw [D, D, mul_diagonal, diagonal_mul, Matrix.mul_apply, mul_sum]
  refine sum_congr rfl fun z _ ↦ ?_
  rw [localEntry hq, localEntry hq, signedPiece, of_apply, pieceEntry hq, projConfR_some_some hq,
    vertexV_eq_legendreV hq, vertexV_eq_legendreV hq]
  unfold mark ch p s
  field_simp
  rw [Real.sq_sqrt (by positivity)]
  ring

private lemma totalBound (hq : Fintype.card K % 4 = 1) (h13 : 13 ≤ Fintype.card K)
    (i j : ℕ) (d c : ℝ) (hd : 0 < d) (g : T → ℝ)
    (hg : ∀ x, |g x| ≤ c * (j + 2 : ℝ) * q) :
    |3 * (∑ x : T, mark i x * g x) / (d * q * R * Fintype.card T)| ≤
      3 * c / d * (i + 2 : ℝ) * (j + 2 : ℝ) / R := by
  have ht := chartPositive hq h13
  have he : |∑ x : T, mark i x * g x| ≤
      Fintype.card T * ((i + 2 : ℝ) * (c * (j + 2 : ℝ) * q)) := by
    refine (abs_sum_le_sum_abs ..).trans ?_
    simpa only [sum_const, card_univ, nsmul_eq_mul] using
      (sum_le_sum (s := univ) fun x _ ↦ (abs_mul _ _).trans_le
        (mul_le_mul (markLe hq i x) (hg x) (abs_nonneg _) (by positivity)))
  rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3),
    abs_of_pos (by positivity : 0 < d * q * R * Fintype.card T)]
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left he (by norm_num : (0 : ℝ) ≤ 3))
    (by positivity)).trans_eq ?_
  field_simp

/-- The three nonconstant chart masks remain after subtracting the unrestricted sum. -/
theorem abs_cubicResidual_cheb_le (hq : Fintype.card K % 4 = 1) (h13 : 13 ≤ Fintype.card K)
    (i j : ℕ) :
    |cubicResidual K (centeredCheb i) (centeredCheb j)| ≤
      321 / 16 * (i + 2 : ℝ) * (j + 2 : ℝ) / R := by
  rw [cubicRows hq]
  simpa only [show (3 : ℝ) * 107 = 321 by norm_num] using
    totalBound hq h13 i j 16 107 (by norm_num)
      (fun x ↦ ∑ z, fluct z * row x j z) (fun x ↦ rowCubic hq h13 x j)

/-- The signed edge inserts the first vertex into every mask, including the empty mask. -/
theorem abs_leftEdge_one_cheb_le (hq : Fintype.card K % 4 = 1) (h13 : 13 ≤ Fintype.card K)
    (i j : ℕ) :
    |evaluate K (.leftEdge 1 (centeredCheb i) (centeredCheb j))| ≤
      105 / 4 * (i + 2 : ℝ) * (j + 2 : ℝ) / R := by
  rw [signedRows hq]
  simpa only [show (3 : ℝ) * 35 = 105 by norm_num] using
    totalBound hq h13 i j 4 35 (by norm_num)
      (fun x ↦ ∑ z : T, χ (z.val - x.val) * row x j z.val) (fun x ↦ rowSigned hq h13 x j)

section Limits

open Filter Topology
open Row12BothEdgesCancellationPush (Vanishes)

variable (F : ℕ → Type) [∀ n, Field (F n)] [∀ n, Fintype (F n)] [∀ n, DecidableEq (F n)]
variable (hq : ∀ n, Fintype.card (F n) % 4 = 1)
    (hgrow : Tendsto (fun n => Fintype.card (F n)) atTop atTop)

include hq hgrow in
theorem tendsto_cubicResidual (i j : ℕ) :
    Tendsto (fun n => cubicResidual (F n) (centeredCheb i) (centeredCheb j)) atTop (𝓝 0) := by
  have ht : Tendsto (fun n => Real.sqrt (Fintype.card (F n))) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hgrow)
  refine squeeze_zero_norm' ?_ (ht.const_div_atTop (321 / 16 * (i + 2 : ℝ) * (j + 2 : ℝ)))
  filter_upwards [hgrow.eventually (eventually_ge_atTop 13)] with n hn
  rw [Real.norm_eq_abs]
  exact abs_cubicResidual_cheb_le (hq n) hn i j

include hq hgrow in
theorem tendsto_cubicTrace (i j : ℕ) :
    Tendsto (fun n => cubicTrace (F n) (centeredCheb i) (centeredCheb j)) atTop (𝓝 0) :=
  (tendsto_cubic_iff_residual F hq hgrow i j).mpr (tendsto_cubicResidual F hq hgrow i j)

include hq hgrow in
theorem tendsto_leftEdge_one (i j : ℕ) :
    Vanishes F (.leftEdge 1 (centeredCheb i) (centeredCheb j)) := by
  have ht : Tendsto (fun n => Real.sqrt (Fintype.card (F n))) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hgrow)
  refine squeeze_zero_norm' ?_ (ht.const_div_atTop (105 / 4 * (i + 2 : ℝ) * (j + 2 : ℝ)))
  filter_upwards [hgrow.eventually (eventually_ge_atTop 13)] with n hn
  rw [Real.norm_eq_abs]
  exact abs_leftEdge_one_cheb_le (hq n) hn i j

/-- Only the three-mark and four-mark tests remain. -/
structure PostWave63CCancellation : Prop where
  quadThree : ∀ i j k, Tendsto (fun n =>
    quadThree (F n) (centeredCheb i) (centeredCheb j) (centeredCheb k)) atTop (𝓝 0)
  markedTwoOne : ∀ i j k,
    Vanishes F (.markedTwo 1 (centeredCheb i) (centeredCheb j) (centeredCheb k))
  triangle : ∀ i j k,
    Vanishes F (.triangle (centeredCheb i) (centeredCheb j) (centeredCheb k))
  four : ∀ i j k l,
    Vanishes F (.four (centeredCheb i) (centeredCheb j) (centeredCheb k) (centeredCheb l))

include hq hgrow

theorem postWave63CCancellation_iff_postWave62CCancellation :
    PostWave63CCancellation F ↔ PostWave62CCancellation F :=
  ⟨fun h => ⟨fun i j _ => tendsto_cubicResidual F hq hgrow i j,
    tendsto_leftEdge_one F hq hgrow, h.quadThree, h.markedTwoOne, h.triangle, h.four⟩,
    fun h => ⟨h.quadThree, h.markedTwoOne, h.triangle, h.four⟩⟩

theorem postWave63CCancellation_iff :
    PostWave63CCancellation F ↔ ChebyshevBasisCancellation F :=
  (postWave63CCancellation_iff_postWave62CCancellation F hq hgrow).trans
    (postWave62CCancellation_iff F hq hgrow)

theorem cancellation_of_postWave63CCancellation (h : PostWave63CCancellation F) :
    Cancellation F :=
  cancellation_of_chebyshevBasisCancellation F hq hgrow
    ((postWave63CCancellation_iff F hq hgrow).mp h)

theorem postWave63CCancellation_iff_cancellation :
    PostWave63CCancellation F ↔ Cancellation F := by
  refine ⟨cancellation_of_postWave63CCancellation F hq hgrow, fun h => ?_⟩
  exact ⟨fun i j k => (tendsto_markedTwo_zero_iff_quadThree F hq hgrow _ _ _).mp
    (h (.markedTwo 0 (centeredCheb i) (centeredCheb k) (centeredCheb j))),
    fun i j k => h (.markedTwo 1 (centeredCheb i) (centeredCheb j) (centeredCheb k)),
    fun i j k => h (.triangle (centeredCheb i) (centeredCheb j) (centeredCheb k)),
    fun i j k l => h (.four (centeredCheb i) (centeredCheb j) (centeredCheb k) (centeredCheb l))⟩

theorem centered_limsup_of_postWave63CCancellation
    (h : PostWave63CCancellation F) (b : ℝ) :
    ∃ r : ℝ, 0 ≤ r ∧ ∀ (G : ChebMat4) (δ : ℝ), 0 ≤ δ → δ ≤ 1 → Approximates G δ →
      (∀ i j, G i j = G j i) →
      limsup (fun n => |normTrace (chartCompressed (K := F n) chartShift b ^ 2) -
        (knownSquare G + centeredCorrection b G)|) atTop ≤ 2 * r * (64 * δ) :=
  centered_limsup_of_chebyshevBasisCancellation F hq hgrow
    ((postWave63CCancellation_iff F hq hgrow).mp h) b

end Limits

end Paley.FreeProb.Row12CubicAndLeftEdgeCancellationPush

end
