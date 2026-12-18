/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.Row5CrossMellinConicClosure
import all Paley.Arithmetic.Row5CrossMellinConicClosure
import all Paley.Arithmetic.Toolkit.TameFourierLisseness
import all Paley.Arithmetic.MellinHigherNegativeMass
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

/-!
# Mellin blocks on the reflection conic

The rank calculation and the Euler characteristic of the tensor product work in every degree.
The boundary comparison is asymmetric. At the puncture above one on the right, the left
factor only needs lisseness and a weight bound. The two quadratic arguments therefore give
cancellation for every ordered pair with a quadratic side.

For two cubics the remaining input is control of the maps in `SmallPairings`.
The bound on the entire cubic stalk at one is weight minus one in both degrees.
A strict drop to minus two would imply the stronger estimate in `cubic_trace_of_strict_drop`.

Numerical check, separate from the proofs below. For p = 2617, write L(x) for the integer
numerator of the signed Legendre kernel and R(t) for the sum of L(y)L(ty) over units y.
Summing L(t)R(t) over units t gives -311590928. Inserting the quadratic sign of t gives
251723376. These are the two numerators at one over p cubed, and both absolute values exceed
32 times p squared. A strict drop on the entire stalk cannot explain cubic cancellation.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

noncomputable section

namespace Paley.Arithmetic.Row5CubicMellinConicClosurePush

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
local notation "π₀" => G ↘ pt K
local notation "idPt" => finitePointOfFieldPoint (gmBasePoint K 1)

def size (m n : ℕ) := 2 ^ (m + n) * (m + n)

def middle (m n : ℕ) :=
  (WeilComplex.homologySheaf (((m + n : ℕ) : ℤ) - 1)).obj (rawProduct K ι m n 0)

section Rank
attribute [local instance 1100] CategoryTheory.instOverClass

variable (m n : ℕ)
local notation "Raw" => rawProduct K ι m n 0
local notation "H" i:max => Functor.obj (WeilComplex.homologySheaf i) Raw
local notation "d₀" => (((m + n : ℕ) : ℤ))
local notation "rk" i:max x:max =>
  Module.finrank E (FrobeniusModule.carrier (WeilSheaf.stalk (H i) x))

private lemma outside (hq : q % 4 = 1) (i : ℤ) (hi : i ≠ d₀ - 1) (hi' : i ≠ d₀) :
    IsZero (H i) := by
  exact Row5ThreeMellinClosurePush.vanish ι 0 hq m n i hi hi'

private lemma two_terms (hq : q % 4 = 1) (r : ℕ) (y : (π₀).fieldPoints (L r)) :
    (Raw).traceFunction r y =
      (-1 : E) ^ (m + n) * ((H d₀).traceFunction r y - (H (d₀ - 1)).traceFunction r y) := by
  have hs (i : ℤ) (hi : i ∉ ({d₀ - 1, d₀} : Finset ℤ)) : IsZero (H i) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
    exact outside ι m n hq i hi.1 hi.2
  rw [WeilComplex.traceFunction_eq_sum _ _ hs, sum_pair (by omega : d₀ - 1 ≠ d₀),
    middle_sign, Units.val_neg, Int.coe_negOnePow_natCast, zsmul_eq_mul, zsmul_eq_mul]
  push_cast
  ring

private lemma virtual_rank (hq : q % 4 = 1)
    (y : (G).finitePoints) (hy : y ≠ idPt) :
    (rk (d₀ - 1) y : ℤ) - rk d₀ y = size m n := by
  let d := (π₀).degreeOver y.val
  have hd : d ≠ 0 := (π₀).degreeOver_ne_zero y.property
  obtain ⟨z, hz⟩ := (π₀).exists_fieldPoints_base_eq_of_degreeOver_dvd hd y.property dvd_rfl
  let x := gmPointsEquiv K (L d) z
  have hx : finitePointOfFieldPoint (gmPoint K d x) = y := by
    rw [show gmPoint K d x = z from (gmPointsEquiv K _).symm_apply_apply _]
    exact Subtype.ext hz
  have hx' : x ≠ 1 := by
    intro he
    apply hy
    rw [← hx, he, ← finitePoint_lift (1 : Kˣ) d]
    simp [liftUnit]
  have : Fact (ringChar (L d) ≠ 2) := ⟨by rw [← Algebra.ringChar_eq K]; exact Fact.out⟩
  have s (i : ℤ) := Series.trace (R := ⊤) ((H i).stalk y) (fun _ _ ↦ trivial)
  obtain ⟨ht, h₀⟩ := series_at (rawProduct (L d) ι m n 0) x
  have h := (((s d₀).sub (s (d₀ - 1))).scale ((-1 : E) ^ (m + n))).dilate 2
    |>.eq_zero (ht.dilate 2) <| by
    intro i hi
    let r := 2 * i
    have hr : r ≠ 0 := mul_ne_zero (by decide) hi
    obtain ⟨e, he⟩ := extension_equiv (k := K) hd r hr
    let v := (Units.mapEquiv e.toMulEquiv).symm (liftUnit r x)
    have hv := gm_point_tower x e he
    rw [hx] at hv
    have hp := tower_raw ι hd hr (even_two_mul i) e m n 0 v
    rw [show Units.mapEquiv e.toMulEquiv v = liftUnit r x from
      (Units.mapEquiv e.toMulEquiv).apply_symm_apply _] at hp
    rw [← hp, extFn, two_terms ι m n hq, WeilSheaf.traceFunction_eq_trace,
      WeilSheaf.traceFunction_eq_trace, hv, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hd)]
  rw [mul_zero, h₀, stalkEulerAt_rawProduct_of_ne_one ι m n 0 hx', pow_zero, pow_zero,
    LinearMap.trace_one, LinearMap.trace_one] at h
  simp only [Int.natAbs_zero, add_zero, pow_succ] at h
  apply Int.cast_injective (α := E)
  apply mul_left_cancel₀ (show (-1 : E) ^ (m + n) ≠ 0 by simp)
  unfold size
  push_cast at h ⊢
  linear_combination -h

/-- The generic rank holds at every closed point off one. -/
theorem raw_stalk_off_one (hq : q % 4 = 1) (y : (G).finitePoints) (hy : y ≠ idPt) :
    rk (d₀ - 1) y = size m n ∧ ∀ i : ℤ, i ≠ d₀ - 1 →
      Subsingleton (((H i).stalk y).carrier) := by
  have he := virtual_rank ι m n hq y hy
  have hb : rk (d₀ - 1) y ≤ size m n := by
    exact rankBoundAt ι 0 hq m n y
  refine ⟨by omega, fun i hi => ?_⟩
  by_cases ht : i = d₀
  · subst i
    exact Module.finrank_zero_iff.mp (by omega : rk d₀ y = 0)
  exact subsingleton_stalk_of_isZero (outside ι m n hq i hi ht) _

private lemma clean (hq : q % 4 = 1) : Clean (middle (K := K) ι m n) := by
  exact (rawProduct_lower_and_compact ι hq m n 0).1.2

private lemma mixed :
    (middle (K := K) ι m n).IsMixedOfWeightsAtMost ι (-1) := by
  unfold middle
  convert mixed_rawProduct (K := K) ι m n 0 (d₀ - 1) using 1
  simp
  ring

private lemma middle_rank (hq : q % 4 = 1) (x : (G).finitePoints) (hx : x ≠ idPt) :
    (middle (K := K) ι m n).finrankStalk x = size m n :=
  (raw_stalk_off_one ι m n hq x hx).1

end Rank

section Cubic

local notation "raw" m:max n:max => rawProduct K ι m n 0
local notation "V" m:max n:max i:max => stalkOne (raw m n) i

/-- The alternating dimension at one is eight less than the generic rank. -/
theorem cubic_dimensions (hq : q % 4 = 1) (m n : ℕ) (hd : m + n = 3) :
    Module.finrank E (V m n 2).carrier = 16 + Module.finrank E (V m n 3).carrier ∧
      Module.finrank E (V m n 3).carrier ≤ 8 := by
  have hr := rankBoundAt ι 0 hq m n idPt
  rw [hd] at hr
  norm_num at hr
  have ht : Module.finrank E (V m n 2).carrier ≤ 24 := hr
  have h := stalkEuler_rawProduct (K := K) ι m n 0
  rw [stalkEuler, finsum_eq_sum_of_support_subset _ (s := {2, 3}) (by
    intro i hi
    by_contra hn
    change i ∉ ({2, 3} : Finset ℤ) at hn
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
    have hs : Subsingleton (V m n i).carrier := subsingleton_stalk_of_isZero
      (outside ι m n hq i (by omega) (by omega)) idPt
    have hz : Module.finrank E (V m n i).carrier = 0 := Module.finrank_zero_of_subsingleton
    exact hi (by simp only [hz, Nat.cast_zero, mul_zero]))] at h
  rw [← Nat.cast_add, hd] at h
  norm_num [show (2 : ℤ).negOnePow = 1 by decide, show (3 : ℤ).negOnePow = -1 by decide] at h
  omega

private lemma contract_three (m n : ℕ) (hd : m + n = 3) (F : ℕ → ℕ → E)
    (h : F 1 0 = 0) (h' : F 0 1 = 0) :
    contract m (fun i => contract n (F i)) = F m n := by
  have : m ≤ 3 := by omega
  have : n ≤ 3 := by omega
  interval_cases m <;> interval_cases n <;> first | omega | simp [contract, h, h']

private lemma linear_zero {r : ℕ} (hr : r ≠ 0) :
    (raw 1 0).traceFunction r (gmPoint K r 1) = 0 ∧
    (raw 0 1).traceFunction r (gmPoint K r 1) = 0 := by
  let A := legendreKernel K 2 ι
  have h (B : Kernel K 2) :
      (multConv B (unitComplex K 2)).traceFunction r (gmPoint K r 1) = extFn B.extend r 1 := by
    rw [traceFunction_multConv _ _ hr]
    simp_rw [traceFunction_unitComplex K hr, mul_ite, mul_one, mul_zero, mul_inv_eq_one]
    rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ _)]
    rfl
  have hz : extFn A.extend r 1 = 0 := by
    rw [extFn, trace_signed_extension ι hr]
    simp [signed]
  exact ⟨(h A).trans hz, (h (quadTwist A)).trans
    (by rw [trace_extension_twist A hr, hz, mul_zero])⟩

private lemma cubic_trace (m n : ℕ) (hd : m + n = 3) {r : ℕ} (hr : r ≠ 0) :
    combinationPowerTrace (marginalTerms K ι m n 0) r =
      (raw m n).traceFunction r (gmPoint K r 1) := by
  let f := fun C : WeilComplex K 2 G => C.traceFunction r (gmPoint K r 1)
  have he : combinationPowerTrace (marginalTerms K ι m n 0) r =
      evaluateWord f (marginalTerms K ι m n 0) := by
    simp [combinationPowerTrace, evaluateWord, zsmul_eq_mul, f]
  rw [he, evaluate_marginal]
  exact contract_three m n hd (fun i j => f (raw i j)) (linear_zero ι hr).1 (linear_zero ι hr).2

omit [Fact (ringChar K ≠ 2)] in
private lemma weight_of_bound (M : FrobeniusModule.{1} E) (B : ℝ)
    (hb : ∀ r : ℕ, r ≠ 0 → ‖ι (LinearMap.trace E _ (M.frobeniusEnd ^ r))‖ ≤
      B / Real.sqrt q ^ r) : M.HasWeightsAtMost ι q (-1) := by
  classical
  let a := (Real.sqrt q : ℂ)
  let T := M.frobeniusEnd.charpoly.roots.map fun x => a * ι x
  have h (i : ℕ) : ‖∑ z ∈ T.toFinset, (T.count z : ℂ) * z ^ (i + 1)‖ ≤ B := by
    have e : (T.map (· ^ (i + 1))).sum =
        a ^ (i + 1) * ι (LinearMap.trace E _ (M.frobeniusEnd ^ (i + 1))) := by
      rw [LinearMap.trace_pow_eq_sum_pow_roots_charpoly, map_multiset_sum,
        ← Multiset.sum_map_mul_left]
      simp [T, Multiset.map_map, mul_pow]
    rw [Finset.sum_multiset_map_count] at e
    simp only [nsmul_eq_mul] at e
    rw [e, norm_mul, norm_pow, show ‖a‖ = Real.sqrt q by simp [a]]
    exact (le_div_iff₀' (by positivity)).mp (hb _ (Nat.succ_ne_zero i))
  intro x hx
  have hx' : x ∈ M.frobeniusEnd.charpoly.roots :=
    (Polynomial.mem_roots (LinearMap.charpoly_monic _).ne_zero).mpr
      ((Module.End.hasEigenvalue_iff_isRoot_charpoly _ _).mp hx)
  have hm : a * ι x ∈ T := Multiset.mem_map.mpr ⟨x, hx', rfl⟩
  have ht := root_bound T.toFinset (fun z => (T.count z : ℂ)) B h (a * ι x)
    (Multiset.mem_toFinset.mpr hm) (Nat.cast_ne_zero.mpr (Multiset.count_pos.mpr hm).ne')
  rw [norm_mul, show ‖a‖ = Real.sqrt q by simp [a]] at ht
  rw [neg_div, Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow, ← one_div,
    le_div_iff₀' (by positivity)]
  exact ht

/-- At the identity both possible cohomology groups of a cubic have weights at most
minus one. For degree three this improves the initial weight bound of zero. -/
theorem cubic_weights_at_one (hq : q % 4 = 1) (m n : ℕ) (hd : m + n = 3) :
    (V m n 2).HasWeightsAtMost ι q (-1) ∧ (V m n 3).HasWeightsAtMost ι q (-1) := by
  have h₂ : (V m n 2).HasWeightsAtMost ι q (-1) := by
    have h := (mixed ι m n (K := K)).hasWeightsAtMost idPt
    rw [Scheme.Hom.residueCard, MellinMultConv.degree_one, pow_one, Nat.card_eq_fintype_card,
      middle, hd] at h
    exact h
  let S := marginalSpectrum K ι m n 0
  let C := ∑ z ∈ S.support, |(S z : ℝ)|
  refine ⟨h₂, weight_of_bound ι _ (Module.finrank E (V m n 2).carrier + C) ?_⟩
  intro r hr
  have ht := norm_marginal_power ι m n 0 (marginalSpectrum_lt_one_unconditional ι hq m n 0
    hd.ge) r
  rw [cubic_trace ι m n hd hr, two_terms ι m n hq, hd, WeilSheaf.traceFunction_eq_trace,
    WeilSheaf.traceFunction_eq_trace, MellinMultConv.finitePoint_one, MellinMultConv.degree_one,
    Nat.div_one, map_mul, map_pow, map_neg, map_one, norm_mul, norm_pow, norm_neg, norm_one,
    one_pow, one_mul, map_sub] at ht
  have hu := h₂.norm_map_trace_frobeniusEnd_pow_le r
  rw [neg_div, Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow, inv_pow,
    ← div_eq_mul_inv] at hu
  rw [add_div, add_comm]
  exact (norm_le_norm_sub_add _ _).trans (add_le_add ht hu)

private lemma cubic_trace_le (hq : q % 4 = 1) (m n : ℕ) (hd : m + n = 3)
    (w : ℝ) (h₂ : (V m n 2).HasWeightsAtMost ι q w)
    (h₃ : (V m n 3).HasWeightsAtMost ι q w) :
    ‖MellinMultConv.trace ι (raw m n) 1‖ ≤ 32 * (q : ℝ) ^ (w / 2) := by
  obtain ⟨hr, ht⟩ := cubic_dimensions ι hq m n hd
  have h : (Module.finrank E (V m n 3).carrier : ℝ) + Module.finrank E (V m n 2).carrier ≤
      32 := by
    exact_mod_cast (show Module.finrank E (V m n 3).carrier +
      Module.finrank E (V m n 2).carrier ≤ 32 by omega)
  have hx := (norm_sub_le ..).trans (add_le_add (h₃.norm_map_trace_frobeniusEnd_pow_le 1)
    (h₂.norm_map_trace_frobeniusEnd_pow_le 1))
  rw [← add_mul, pow_one ((q : ℝ) ^ (w / 2))] at hx
  rw [MellinMultConv.trace, two_terms ι m n hq, hd, WeilSheaf.traceFunction_eq_trace,
    WeilSheaf.traceFunction_eq_trace, MellinMultConv.degree_one, Nat.div_one, map_mul,
    norm_mul, map_pow, map_neg, map_one, norm_pow, norm_neg, norm_one, one_pow, one_mul,
    map_sub]
  exact hx.trans (mul_le_mul_of_nonneg_right h (show 0 ≤ (q : ℝ) ^ (w / 2) by positivity))

/-- A test for the proposed strict drop on the whole stalk. -/
theorem cubic_trace_of_strict_drop (hq : q % 4 = 1) (m n : ℕ) (hd : m + n = 3)
    (h₂ : (V m n 2).HasWeightsAtMost ι q (-2))
    (h₃ : (V m n 3).HasWeightsAtMost ι q (-2)) :
    ‖MellinMultConv.trace ι (raw m n) 1‖ ≤ 32 / q := by
  have h := cubic_trace_le ι hq m n hd (-2) h₂ h₃
  rwa [show (-2 : ℝ) / 2 = -1 by norm_num, Real.rpow_neg_one, ← div_eq_mul_inv] at h

private lemma cubic_marginal_one (hq : q % 4 = 1) (m n : ℕ) (hd : m + n = 3) :
    ‖sumTrace ι (marginalTerms K ι m n 0) 1‖ ≤ 32 / Real.sqrt q := by
  obtain ⟨h₂, h₃⟩ := cubic_weights_at_one ι hq m n hd
  have h := cubic_trace_le ι hq m n hd (-1) h₂ h₃
  rw [neg_div, Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow, ← div_eq_mul_inv,
    MellinMultConv.trace, gmBasePoint, map_one, ← cubic_trace ι m n hd one_ne_zero,
    map_combinationPowerTrace] at h
  exact h

end Cubic

section Lisse
variable {Y : Scheme.{0}} [Y.Over (pt K)] [LocallyOfFiniteType (Y ↘ pt K)]
variable {r : ℕ}

section Presentation
variable (j : gmScheme K ⟶ affineLine K) [IsOpenImmersion j] [QuasiCompact j]
  [IsDominant j] [j.IsOver (pt K)]

omit [Fintype K] in
private lemma dense_rank [Finite K] (F : WeilSheaf K 2 G) (hc : Clean F)
    (hr : ∀ x, x ≠ idPt → F.finrankStalk x = r) :
    ∃ (V : (G).Opens) (_ : QuasiCompact V.ι) (_ : IsDominant V.ι)
      (_ : ((upperStar V.ι).obj F).IsLisse) (a : V.toScheme.finitePoints),
      (∃ i : F ⟶ (directImage V.ι).obj ((upperStar V.ι).obj F), Mono i) ∧
      ((upperStar V.ι).obj F).finrankStalk a = r := by
  have : IsNoetherian G := isNoetherian_of_locallyOfFiniteType (G ↘ pt K)
  obtain ⟨V, hd, hl⟩ := exists_dense_isLisse_upperStar F
  have : IsDominant V.ι := ⟨by rwa [DenseRange, Scheme.Opens.range_ι]⟩
  obtain ⟨a, ha⟩ := away V hd {idPt} (Set.finite_singleton _)
  exact ⟨V, inferInstance, inferInstance, hl, a, clean_dense_mono F hc hd,
    (finrank_stalk_upperStar V.ι F a).trans (hr _ ha)⟩

omit [Fintype K]
variable [Finite K]

omit [IsDominant j] in
private lemma rank_on_line [CompactSpace Y] (F : WeilSheaf K 2 G)
    (ranks : ∀ x, x ≠ idPt → F.finrankStalk x = r)
    (f : Y ⟶ G) [f.IsOver (pt K)] (hf : ∀ y, imagePt f y ≠ idPt)
    (D : LisseOnDenseOpen K 2) (a : D.U.finitePoints) (hr : D.sheaf.finrankStalk a = r)
    (M : WeilSheaf K 2 G) (i : F ⟶ M) [hi : Mono i]
    (e : (directImage j).obj M ≅ D.directImage) :
    (∀ y, M.finrankStalk (imagePt f y) = F.finrankStalk (imagePt f y)) ∧
      ∃ P : LisseOnDenseOpen K 2, Set.range (f ≫ j).base ⊆ Set.range P.j.base ∧
        Nonempty (P.directImage ≅ (directImage j).obj M) := by
  have rank (y : (G).finitePoints) (hy : y ≠ idPt) :
      D.directImage.finrankStalk (j.mapFinitePoints y) = D.sheaf.finrankStalk a ∧
        M.finrankStalk y = F.finrankStalk y := by
    obtain ⟨u⟩ := nonempty_equiv_stalk_directImage j M y (j.mapFinitePoints y) rfl
    obtain ⟨v⟩ := nonempty_equiv_stalk_of_iso e (j.mapFinitePoints y)
    have h : D.directImage.finrankStalk (j.mapFinitePoints y) = M.finrankStalk y :=
      v.toLinearEquiv.finrank_eq.symm.trans u.toLinearEquiv.finrank_eq
    have h₁ : D.directImage.finrankStalk (j.mapFinitePoints y) ≤ D.sheaf.finrankStalk a :=
      NecklaceMC.finrank_stalk_directImage_le D a _
    have h₂ : F.finrankStalk y ≤ M.finrankStalk y :=
      (Nat.le_add_right _ _).trans_eq (TameEulerChar.rank_mono y i).symm
    have h₃ : F.finrankStalk y = r := ranks _ hy
    omega
  obtain ⟨P, hs, ⟨u⟩⟩ := NecklaceLocalFourier.exists_presentation_of_full_rank D
    (Set.range (f ≫ j).base) a (by
      intro x hx
      have hc := ((affineLine K).isClosed_singleton_of_mem_finitePoints x.property).preimage
        (f ≫ j).continuous
      obtain ⟨y, hy, hy'⟩ := hc.exists_closed_singleton hx
      have hfin : y ∈ Y.finitePoints := by
        rw [(Y ↘ (pt K)).finitePoints_eq_closedPoints]
        exact hy'
      rw [← show j.mapFinitePoints (imagePt f ⟨y, hfin⟩) = x from Subtype.ext hy]
      exact (rank _ (hf _)).1)
  exact ⟨fun y ↦ (rank _ (hf y)).2, P, hs, ⟨u ≪≫ e.symm⟩⟩

private lemma rank_via_open [CompactSpace Y] (F : WeilSheaf K 2 G)
    (ranks : ∀ x, x ≠ idPt → F.finrankStalk x = r)
    (f : Y ⟶ G) [f.IsOver (pt K)] (hf : ∀ y, imagePt f y ≠ idPt)
    (V : (G).Opens) [IsDominant V.ι] [QuasiCompact V.ι] (B : WeilSheaf K 2 V)
    (hl : B.IsLisse) (a : V.toScheme.finitePoints) (hr : B.finrankStalk a = r)
    (h : ∃ i : F ⟶ (directImage V.ι).obj B, Mono i) :
    ∃ (M : WeilSheaf K 2 G) (i : F ⟶ M), Mono i ∧
      (∀ y, M.finrankStalk (imagePt f y) = F.finrankStalk (imagePt f y)) ∧
      ∃ P : LisseOnDenseOpen K 2, Set.range (f ≫ j).base ⊆ Set.range P.j.base ∧
        Nonempty (P.directImage ≅ (directImage j).obj M) := by
  let D : LisseOnDenseOpen K 2 := ⟨V, V.ι ≫ j, B, hl⟩
  let M := (directImage V.ι).obj B
  obtain ⟨i, hi⟩ := h
  obtain ⟨e⟩ : Nonempty ((directImage j).obj M ≅ D.directImage) := compose_image j V B
  exact ⟨M, i, hi, rank_on_line j F ranks f hf D a hr M i e⟩

private lemma presentationOfRank [CompactSpace Y] (F : WeilSheaf K 2 G)
    (ranks : ∀ x, x ≠ idPt → F.finrankStalk x = r) (hc : Clean F)
    (f : Y ⟶ G) [f.IsOver (pt K)] (hf : ∀ y, imagePt f y ≠ idPt) :
    ∃ (M : WeilSheaf K 2 G) (i : F ⟶ M), Mono i ∧
      (∀ y, M.finrankStalk (imagePt f y) = F.finrankStalk (imagePt f y)) ∧
      ∃ P : LisseOnDenseOpen K 2, Set.range (f ≫ j).base ⊆ Set.range P.j.base ∧
        Nonempty (P.directImage ≅ (directImage j).obj M) := by
  obtain ⟨V, hqv, hd, hl, a, h, hr⟩ :=
    dense_rank F hc ranks
  exact rank_via_open j F ranks f hf V _ hl a hr h

end Presentation
omit [Fintype K] in
private lemma lisseOfRank [Finite K] [CompactSpace Y] (F : WeilSheaf K 2 G)
    (hc : Clean F) (hr : ∀ x, x ≠ idPt → F.finrankStalk x = r)
    (f : Y ⟶ G) [f.IsOver (pt K)] (hf : ∀ y, imagePt f y ≠ idPt) :
    ((upperStar f).obj F).IsLisse :=
  lisse_via_mono f F (gmOpen K).ι (presentationOfRank (gmOpen K).ι F hr hc f hf)

omit [Fintype K] [LocallyOfFiniteType (Y ↘ (pt K))] in
private lemma lisseFunctor [Finite K] [CompactSpace Y] (F : WeilSheaf K 2 G)
    (hc : Clean F) (hr : ∀ x, x ≠ idPt → F.finrankStalk x = r)
    (f : Y ⟶ G) [f.IsOver (pt K)] (hf : ∀ y, imagePt f y ≠ idPt)
    (T : WeilSheaf K 2 G ⥤ WeilSheaf K 2 Y) (e : upperStar f = T)
    [LocallyOfFiniteType (Y ↘ pt K)] : (T.obj F).IsLisse := by
  subst T
  exact lisseOfRank F hc hr f hf

end Lisse

/-- Constant rank and absence of punctual subobjects give lisseness after any
pullback avoiding the identity. -/
theorem middle_lisse_pullback (hq : q % 4 = 1) (m n : ℕ)
    {Y : Scheme.{0}} [Y.Over (pt K)] [LocallyOfFiniteType (Y ↘ pt K)] [CompactSpace Y]
    (f : Y ⟶ G) [f.IsOver (pt K)] (hf : ∀ y, imagePt f y ≠ idPt) :
    ((upperStar f).obj (middle (K := K) ι m n)).IsLisse := by
  refine lisseFunctor _ (clean ι m n hq) (middle_rank ι m n hq) f hf _ ?_
  rfl

section Conic

variable (w : K)
local notation "W" => polyOpen (chartP w)
local notation "D" => polyOpen (curveP w)
local notation "U" => Scheme.Opens.toScheme (D)
local notation "Z" => Scheme.Opens.toScheme (W)

variable {d : ℕ}

/-! The boundary theorem uses the weight multiplicities only on the right.
On the left, constant rank off one gives the lisse extension across the other puncture. -/

section Comparison

variable {Y X₀ Z₀ : Scheme.{0}} [Y.Over (pt K)] [Z₀.Over (pt K)] [X₀.Over (pt K)]
  [LocallyOfFiniteType (Y ↘ pt K)] [LocallyOfFiniteType (Z₀ ↘ pt K)]
  [LocallyOfFiniteType (X₀ ↘ pt K)] [IrreducibleSpace (X₀ ↘ pt K).geometricFiber]
  [SmoothOfRelativeDimension 1 (Z₀ ↘ pt K)] [GeometricallyConnected (Z₀ ↘ pt K)]
  [IsSeparated (Z₀ ↘ pt K)] [QuasiCompact (Z₀ ↘ pt K)] [CompactSpace Z₀]
  (j : Y ⟶ Z₀) [j.IsOver (pt K)] [IsOpenImmersion j] [QuasiCompact j]
  (k : Y ⟶ X₀) [k.IsOver (pt K)]

open Classical in
private lemma compare_axis (hd : Dense (Set.range j.base))
    (s t : Z₀ ⟶ G) [s.IsOver (pt K)] [t.IsOver (pt K)] [Etale s]
    (a b : X₀ ⟶ G) [a.IsOver (pt K)] [b.IsOver (pt K)]
    (hu : j ≫ t = k ≫ a) (hv : j ≫ s = k ≫ b)
    (off : ∀ z, imagePt t z ≠ idPt) (x : Z₀.finitePoints)
    (hx : imagePt s x = idPt) (hx₁ : (Z₀ ↘ pt K).degreeOver x.val = 1)
    (hx' : x.val ∉ Set.range j.base)
    (P M : WeilSheaf K 2 G)
    (ht : P.IsMixedOfWeightsAtMost ι (-1)) (hp : Clean P) (hm₀ : Clean M)
    (hr : ∀ x, x ≠ idPt → P.finrankStalk x = d)
    (hm₃ : 3 ≤ ((M.stalk idPt).frobeniusEnd.charpoly.roots).count ((q : E)⁻¹ ^ 2))
    {A F : WeilSheaf K 2 X₀} {R S : WeilSheaf K 2 G ⥤ WeilSheaf K 2 X₀}
    (ea : R.obj P = A) (eb : S.obj M = F)
    (hb : ∀ y v, stalkWeightMultiplicity ι F y v ≤ convSquareWeightRank v)
    (ha : A.IsLisse) (hf : F.IsLisse)
    {c : Eˣ} (hc : (Nat.card K : ℝ) ^ ((-3 : ℝ) / 2) < ‖ι c‖)
    (f : F ⟶ (A.dual ha).constantTwist c) (hn : f ≠ 0)
    {T : WeilSheaf K 2 X₀ ⥤ WeilSheaf K 2 Y}
    (y : Y.finitePoints) (hfil : (isLissePunctuallyPure ι).filtrationClosure
      (T.obj (kernel f))) (hT : upperStar k = T) (hR : upperStar a = R)
    (hS : upperStar b = S) : False := by
  subst T R S A F
  obtain ⟨e⟩ := pull_compare j k _ _ hu P
  obtain ⟨u⟩ := pull_compare j k _ _ hv M
  have hl := lisseOfRank P hp hr t off
  exact no_pairing ι j k M hm₀ hm₃ hd s x hx hx₁ hx' hl (ht.hasWeightsAtMost.upperStar t)
    ha hf (ht.hasWeightsAtMost.upperStar a) hb e u hc f hn y hfil

end Comparison

open Classical in
private lemma axis_no_pairing [IrreducibleSpace (U ↘ pt K).geometricFiber]
    (hw : w ≠ 0) (he : 4 * w ≠ 1) (P M : WeilSheaf K 2 G)
    (ht : P.IsMixedOfWeightsAtMost ι (-1)) (hp : Clean P) (hm₀ : Clean M)
    (hr : ∀ x, x ≠ idPt → P.finrankStalk x = d)
    (hm₃ : 3 ≤ ((M.stalk idPt).frobeniusEnd.charpoly.roots).count ((q : E)⁻¹ ^ 2))
    {A F : WeilSheaf K 2 U}
    {R S : WeilSheaf K 2 G ⥤ WeilSheaf K 2 U}
    (ea : R.obj P = A) (eb : S.obj M = F)
    (er : upperStar (curveU w hw) = R) (es : upperStar (curveV w) = S)
    (hmix : F.IsMixedOfWeightsAtMost ι (-1))
    (hb : ∀ y v, stalkWeightMultiplicity ι F y v ≤ convSquareWeightRank v)
    (ha : A.IsLisse) (hf : F.IsLisse)
    {c : Eˣ} (hc : (Nat.card K : ℝ) ^ ((-3 : ℝ) / 2) < ‖ι c‖)
    (f : F ⟶ (A.dual ha).constantTwist c)
    (hn : f ≠ 0) : False := by
  have h₀ := curveP_ne w (Ring.two_ne_zero Fact.out)
  have := nonempty_polyOpen _ h₀
  have := geometricallyConnected_polyOpen _ h₀
  have : IsNoetherian U := isNoetherian_of_locallyOfFiniteType (U ↘ pt K)
  have : ConnectedSpace U := GeometricallyConnected.connectedSpace_of_subsingleton (U ↘ pt K)
  have : Smooth (U ↘ pt K) := SmoothOfRelativeDimension.smooth 1 _
  have := IsRegular.of_smooth (U ↘ pt K)
  have : AlgebraicGeometry.IsIntegral U := IsRegular.isIntegral _
  have hm := (hmix.of_mono (kernel.ι f)).isMixed
  obtain ⟨O, ho, hfil⟩ := hm.exists_opens_filtrationClosure_isLissePunctuallyPure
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
  have hx' : x.val ∉ Set.range j.base := by
    rintro ⟨p, hp⟩
    have hy : p ∈ V.toScheme.finitePoints :=
      Scheme.Hom.mem_finitePoints_of_isOpenImmersion j (hp ▸ x.property)
    apply (avoids_one w hw (k.mapFinitePoints ⟨p, hy⟩)).2
    refine Eq.trans ?_ hx
    apply Subtype.ext
    change (k ≫ curveV w).base p = (Vmap w).base x.val
    rw [← hv, ← hp]
    rfl
  have := Vmap_etale w hw
  obtain ⟨y, hy⟩ := (V.toScheme ↘ pt K).exists_mem_finitePoints
  exact compare_axis ι j k hd (Vmap w) (Umap w hw) (curveU w hw) (curveV w) hu hv
    (Umap_off w hw) x hx hx₁ hx' P M ht hp hm₀ hr hm₃ ea eb hb ha hf hc f hn
    ⟨y, hy⟩ (hfil V inf_le_left) rfl er es

section Comparison

variable {Y X₀ Z₀ : Scheme.{0}} [Y.Over (pt K)] [Z₀.Over (pt K)] [X₀.Over (pt K)]
  [LocallyOfFiniteType (Y ↘ pt K)] [LocallyOfFiniteType (Z₀ ↘ pt K)]
  [LocallyOfFiniteType (X₀ ↘ pt K)]
  [SmoothOfRelativeDimension 1 (Z₀ ↘ pt K)] [GeometricallyConnected (Z₀ ↘ pt K)]
  [IsSeparated (Z₀ ↘ pt K)] [QuasiCompact (Z₀ ↘ pt K)] [CompactSpace Z₀]
  (j : Y ⟶ Z₀) [j.IsOver (pt K)] [IsOpenImmersion j] [QuasiCompact j]
  (k : Y ⟶ X₀) [k.IsOver (pt K)]

omit [GeometricallyConnected (Z₀ ↘ pt K)] [IsSeparated (Z₀ ↘ pt K)] in
open Classical in
private lemma compare_mixed (hd : Dense (Set.range j.base))
    (s t : Z₀ ⟶ G) [s.IsOver (pt K)] [t.IsOver (pt K)] [Etale s]
    (a b : X₀ ⟶ G) [a.IsOver (pt K)] [b.IsOver (pt K)]
    (hu : j ≫ t = k ≫ a) (hv : j ≫ s = k ≫ b)
    (off : ∀ z, imagePt t z ≠ idPt) (x : Z₀.finitePoints)
    (hx : imagePt s x = idPt) (hx₁ : (Z₀ ↘ pt K).degreeOver x.val = 1)
    (P M : WeilSheaf K 2 G)
    (ht : P.IsMixedOfWeightsAtMost ι (-1)) (hp : Clean P) (hm₀ : Clean M)
    (hr : ∀ x, x ≠ idPt → P.finrankStalk x = d)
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
  have hl := lisseOfRank P hp hr t off
  have hi := boundary_inclusion j hd _ (clean_pull s _ hm₀) x u
  rw [roots_pull s x hx hx₁] at hi
  obtain ⟨m, hm⟩ := move_mono j k hl ha c e f
  have ht' := boundary_target ι j hd x hx₁ hl (ht.hasWeightsAtMost.upperStar t) hc m
  exact Multiset.count_eq_zero.mp ht' (Multiset.mem_of_le hi hroot)

end Comparison

open Classical in
private lemma mixed_no_pairing
    (hw : w ≠ 0) (he : 4 * w ≠ 1) (P M : WeilSheaf K 2 G)
    (ht : P.IsMixedOfWeightsAtMost ι (-1)) (hp : Clean P) (hm₀ : Clean M)
    (hr : ∀ x, x ≠ idPt → P.finrankStalk x = d)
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
  exact compare_mixed ι j k hd (Vmap w) (Umap w hw) (curveU w hw) (curveV w) hu hv
    (Umap_off w hw) x hx hx₁ P M ht hp hm₀ hr hroot ea eb ha hc f er es

variable {m n a b : ℕ}

def left (m n : ℕ) (hw : w ≠ 0) :=
  (upperStar (curveU w hw)).obj (middle (K := K) ι m n)

def right (a b : ℕ) :=
  (upperStar (curveV w)).obj (middle (K := K) ι a b)

def product (m n a b : ℕ) (hw : w ≠ 0) (hl : (left ι w m n hw).IsLisse) :=
  (left ι w m n hw).tensorObj (right ι w a b) hl

private lemma left_lisse (hq : q % 4 = 1) (m n : ℕ) (hw : w ≠ 0) :
    (left ι w m n hw).IsLisse := by
  unfold left
  refine lisseFunctor _ (clean ι m n hq) (middle_rank ι m n hq)
    (curveU w hw) (fun y => (avoids_one w hw y).1) _ ?_
  rfl

private lemma right_lisse (hq : q % 4 = 1) (a b : ℕ) (hw : w ≠ 0) :
    (right ι w a b).IsLisse := by
  unfold right
  refine lisseFunctor _ (clean ι a b hq) (middle_rank ι a b hq)
    (curveV w) (fun y => (avoids_one w hw y).2) _ ?_
  rfl

def SmallPairings (m n a b : ℕ) (hw : w ≠ 0) : Prop :=
  ∀ (ha : (left ι w m n hw).IsLisse) (c : Eˣ),
    (Nat.card K : ℝ) ^ ((-3 : ℝ) / 2) < ‖ι c‖ →
    ∀ f : right ι w a b ⟶ ((left ι w m n hw).dual ha).constantTwist c, f = 0

open Classical in
private lemma small_of_boundary (hq : q % 4 = 1) (hw : w ≠ 0) (he : 4 * w ≠ 1)
    (m n : ℕ)
    (h : (3 ≤ (((middle (K := K) ι a b).stalk idPt).frobeniusEnd.charpoly.roots).count
        ((q : E)⁻¹ ^ 2) ∧
        ∀ y v, stalkWeightMultiplicity ι (right ι w a b) y v ≤ convSquareWeightRank v) ∨
      ((q : E)⁻¹ ^ 2 ∈
        ((middle (K := K) ι a b).stalk idPt).frobeniusEnd.charpoly.roots ∧
        ∀ {B : WeilSheaf K 2 U}, B.IsLisse → ∀ g : right ι w a b ⟶ B, g ≠ 0 → Mono g)) :
    SmallPairings ι w m n a b hw := by
  have : Nonempty U := nonempty_polyOpen _ (curveP_ne w (Ring.two_ne_zero Fact.out))
  have : GeometricallyIrreducible (U ↘ pt K) :=
    GeometricallyIrreducible.comp_of_isOpenImmersion (D).ι (affineLine K ↘ pt K)
  have := Scheme.Hom.irreducibleSpace_geometricFiber (U ↘ pt K)
  intro ha c hc f
  by_contra hn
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
  rcases h with ⟨root, count⟩ | ⟨root, mono⟩
  · have hm : (right ι w a b).IsMixedOfWeightsAtMost ι (-1) := by
      unfold right
      refine mixed_pull ι (curveV w) _ (mixed ι a b) ?_
      rfl
    exact axis_no_pairing ι w hw he _ _ (mixed ι m n) (clean ι m n hq) (clean ι a b hq)
      (middle_rank ι m n hq) root ea eb er es hm count ha (right_lisse ι w hq a b hw) hc f hn
  exact mixed_no_pairing ι w hw he _ _ (mixed ι m n) (clean ι m n hq) (clean ι a b hq)
    (middle_rank ι m n hq) root ea eb er es ha hc f hn mono

private lemma axis_equal :
    middle (K := K) ι 2 0 = squareSheaf K ι := by
  unfold middle squareSheaf
  rw [show ((↑(2 + 0 : ℕ) : ℤ) - 1) = 1 by decide]

private lemma cross_equal :
    middle (K := K) ι 1 1 = quadSheaf (K := K) ι 1 1 := by
  unfold middle quadSheaf
  rw [show ((↑(1 + 1 : ℕ) : ℤ) - 1) = 1 by decide]

private lemma two_choices (P : ℕ → ℕ → Prop) (ha : P 2 0) (hb : P 1 1)
    (h : (a = 2 ∧ b = 0) ∨ (a = 1 ∧ b = 1)) : P a b := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ha
  exact hb

open Classical in
private lemma axis_roots (hq : q % 4 = 1) :
    3 ≤ (((middle (K := K) ι 2 0).stalk idPt).frobeniusEnd.charpoly.roots).count
        ((q : E)⁻¹ ^ 2) := by
  rw [axis_equal, squareSheaf]
  exact convSquare_id_weight_negFour_ge_three ι hq

private lemma axis_counts (hq : q % 4 = 1) (hw : w ≠ 0) :
    ∀ y v, stalkWeightMultiplicity ι (right ι w 2 0) y v ≤ convSquareWeightRank v := by
  intro y v
  rw [right, axis_equal, count_pull]
  exact (convSquare_generic_weights ι hq _ _ (avoids_one w hw y).2
    (point_ne_one (K := K) one_ne_zero _ (lift_ne (-1) neg_unit_ne 1)) v).le.trans
      (convSquare_stalk_weight_le ι hq v)

private lemma small_axis (hq : q % 4 = 1) (hw : w ≠ 0) (he : 4 * w ≠ 1) (m n : ℕ) :
    SmallPairings ι w m n 2 0 hw := by
  apply small_of_boundary ι w hq hw he
  exact Or.inl ⟨axis_roots ι hq, axis_counts ι w hq hw⟩

private lemma small_cross (hq : q % 4 = 1) (hw : w ≠ 0) (he : 4 * w ≠ 1) (h₁ : w ≠ 1)
    (m n : ℕ) : SmallPairings ι w m n 1 1 hw := by
  have : Nonempty U := nonempty_polyOpen _ (curveP_ne w (Ring.two_ne_zero Fact.out))
  have : GeometricallyIrreducible (U ↘ pt K) :=
    GeometricallyIrreducible.comp_of_isOpenImmersion (D).ι (affineLine K ↘ pt K)
  have := Scheme.Hom.irreducibleSpace_geometricFiber (U ↘ pt K)
  apply small_of_boundary ι w hq hw he
  right
  rw [right, cross_equal]
  exact ⟨cross_identity_root ι hq, cross_mono ι w hq hw h₁⟩

theorem smallPairings_quadratic (hq : q % 4 = 1) (hw : w ≠ 0) (he : 4 * w ≠ 1)
    (hw' : w ≠ 1) (m n : ℕ) (ha' : (a = 2 ∧ b = 0) ∨ (a = 1 ∧ b = 1)) :
    SmallPairings ι w m n a b hw := by
  exact two_choices (fun i j => SmallPairings ι w m n i j hw)
    (small_axis ι w hq hw he m n) (small_cross ι w hq hw he hw' m n) ha'

theorem weight_two (hq : q % 4 = 1) (hw : w ≠ 0)
    (ha : (left ι w m n hw).IsLisse) (hsmall : SmallPairings ι w m n a b hw) :
    ((product ι w m n a b hw ha).compactlySupportedCohomology 2).HasWeightsAtMost ι
      (Nat.card K) (-1) := by
  have hf := right_lisse ι w hq a b hw
  have : Nonempty U := nonempty_polyOpen _ (curveP_ne w (Ring.two_ne_zero Fact.out))
  have : GeometricallyIrreducible (U ↘ pt K) :=
    GeometricallyIrreducible.comp_of_isOpenImmersion (D).ι (affineLine K ↘ pt K)
  have := Scheme.Hom.irreducibleSpace_geometricFiber (U ↘ pt K)
  let F := product ι w m n a b hw ha
  have hl : F.IsLisse := ha.tensorObj hf
  have hg : (F.geometricCoinvariants hl).HasWeightsAtMost ι (Nat.card K) (-3) := by
    intro b hb
    by_contra! h
    obtain ⟨c, rfl, f, hn⟩ := pairing_of_eigen _ _ ha hf b hb
    exact hn (hsmall ha c h f)
  obtain ⟨e⟩ := F.nonempty_equiv_compactlySupportedCohomology_two hl
  apply FrobeniusModule.HasWeightsAtMost.of_equiv e
  convert hg.tateTwist Nat.card_pos (-1) using 1
  norm_num

open TameCurveBound
local notation "B" => Spec (CommRingCat.of K)

private lemma product_mixed (hw : w ≠ 0) (hl : (left ι w m n hw).IsLisse) :
    (product ι w m n a b hw hl).IsMixedOfWeightsAtMost ι (-2) := by
  rw [show (-2 : ℝ) = -1 + -1 by norm_num]
  have ha : (left ι w m n hw).IsMixedOfWeightsAtMost ι (-1) := by
    unfold left
    refine mixed_pull ι (curveU w hw) _ (mixed ι m n) ?_
    rfl
  have hb : (right ι w a b).IsMixedOfWeightsAtMost ι (-1) := by
    unfold right
    refine mixed_pull ι (curveV w) _ (mixed ι a b) ?_
    rfl
  exact ha.tensorObj hl hb

open PreGaloisCategory Scheme.FiniteEtale

private lemma product_rank (hw : w ≠ 0)
    (hl : (left ι w m n hw).IsLisse)
    (hr : (right ι w a b).IsLisse) (hq : Fintype.card K % 4 = 1) :
    Module.finrank E ((product ι w m n a b hw hl).compactlySupportedCohomology 2).carrier ≤
      size m n * size a b := by
  have := geometricallyConnected_polyOpen _ (curveP_ne w (Ring.two_ne_zero Fact.out))
  have : Nonempty U := nonempty_polyOpen _ (curveP_ne w (Ring.two_ne_zero Fact.out))
  have : IsCurve (U ↘ B) :=
    { krullDim_le_one := by
        exact_mod_cast topologicalKrullDim_le_of_smoothOfRelativeDimension (U ↘ B) 1 }
  obtain ⟨s⟩ := (U ↘ B).nonempty_algebraicClosure_point
  obtain ⟨G₁, _, _⟩ := exists_isFundamentalGroup s
  let W₁ := WeilGroup.ofFundamentalGroup (U ↘ B) s G₁
  obtain ⟨e, hs, ht⟩ := W₁.exists_equivalence_isLisse_compactlySupportedCohomology_two 2
  let F := product ι w m n a b hw hl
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
  unfold F product
  rw [KatzMC.finrank_stalk_tensorObj, left, right, finrank_stalk_upperStar,
    finrank_stalk_upperStar]
  exact Nat.mul_le_mul ((middle_rank ι m n hq _ (avoids_one w hw x).1).le)
    ((middle_rank ι a b hq _ (avoids_one w hw x).2).le)

end Conic

section Interpolation

open AppendixATameFourier MvPolynomial
local notation "h₀" => (halfTwist K 2 ι : E)

private def Uniform (f : TorusFamily K) (d r : E) : Prop :=
  ∃ (u : TorusFamily K) (a b : ℕ → E), Paired f u ∧ Series ⊤ a ∧ Series ⊤ b ∧
    a 0 = d ∧ b 0 = r ∧ ∀ n, n ≠ 0 → a n = ∑ x, u n x ∧ ∀ x, x ≠ 1 → b n = u n x

private lemma unit_uniform : Uniform (extFn (unitComplex K 2)) 1 0 := by
  let p : MvPolynomial (Option Empty) K := (1 - X none) ^ 2
  have h (n : ℕ) (x : (L n)ˣ) (e : ℕ) (he : e ≠ 0) :
      packet (1 : MvPolynomial (Option Empty) K) e n x - packet p e n x =
        if x = 1 then 1 else 0 := by
    simp only [packet, p, Fintype.sum_unique, map_one, map_pow, map_sub, aeval_X,
      Int.cast_one, one_pow]
    rw [show consPoint x.val⁻¹ (default : Empty → L n) none = x.val⁻¹ from rfl]
    by_cases hx : x = 1
    · simp [hx, he]
    have hx' : 1 ≠ x.val⁻¹ := fun hx' ↦ hx (Units.ext (inv_eq_one.mp hx'.symm))
    rw [quadraticChar_sq_one (sub_ne_zero.mpr hx'), ite_eq_right hx]
    simp
  have hs : Series ⊤ (fun _ ↦ (1 : E)) := by
    simpa using Series.term 1 (R := ⊤) (one_ne_zero : (1 : E) ≠ 0) trivial
  refine ⟨fun n x ↦ if x = 1 then 1 else 0, _, _, ?_, hs, Series.zero, rfl, rfl, ?_⟩
  · refine ((Paired.atom (1 : MvPolynomial (Option Empty) K)).sub (.atom p)).congr
      ?_ (fun n _ x ↦ h n x 2 (by decide))
    intro n hn x
    rw [extFn, traceFunction_unitComplex K hn, h n x 1 one_ne_zero]
  intro n _
  exact ⟨by simp, fun x hx => by simp [hx]⟩

private lemma uniform_step {f : TorusFamily K} {d r : E} (hf : Uniform f d r)
    {A : Kernel K 2} (b : ℕ)
    (he : ∀ n, n ≠ 0 → ∀ x, extFn A.extend n x =
      -((-(h₀ ^ 2)) ^ n * row K b 1 1 n x)) :
    Uniform (actRow (extFn A.extend) f) (-2 * d) (2 * (d - r)) := by
  obtain ⟨u, v, t, hp, hv, ht, rfl, h₁, hu⟩ := hf
  let c := -(h₀ ^ 2)
  have hc : c ≠ 0 := neg_ne_zero.mpr (pow_ne_zero _ (Units.ne_zero _))
  have hQ : Series ⊤ (fun n ↦ (q : E) ^ n) := by
    simpa using Series.term 1 (R := ⊤) (by positivity : (q : E) ≠ 0) trivial
  have hC : Series ⊤ (fun n ↦ c ^ n) := by simpa using Series.term 1 (R := ⊤) hc trivial
  have hS (x : E) : Series ⊤ (fun _ ↦ x) := by
    simpa using Series.term x (R := ⊤) one_ne_zero trivial
  have h := (paired_step hp b 1).scale hc
  have hs := (mul_series hC (hQ.sub (hS 3))).scale (-1)
  refine ⟨fun n z => -(c ^ n * actRow (row K b 1 2) u n z), _, _,
    ((h.sub h).sub h).congr ?_ ?_, mul_series hs ((mul_series (hQ.sub (hS 1)) hv).sub hv),
    mul_series hs (hv.sub ht), ?_, ?_, fun n hn => ?_⟩
  · intro n hn z
    simp only [sub_self, zero_sub, actRow, he n hn, neg_mul, sum_neg_distrib, Finset.mul_sum,
      mul_assoc, c]
  · intro n _ z
    simp
  · ring
  · rw [h₁]; ring
  have hcard : (Fintype.card (L n)ˣ : E) = (q : E) ^ n - 1 := by
    rw [Fintype.card_units, Nat.cast_sub Fintype.card_pos, q_card hn, Nat.cast_one]
  constructor
  · simp only [(hu n hn).1, support_act b 1 (.inr rfl) u hn, ← Finset.mul_sum,
      Finset.sum_sub_distrib, sum_neg_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, hcard, Nat.cast_one, mul_one]
    ring
  intro x hx
  dsimp only
  rw [support_act b 1 (.inr rfl) u hn, (hu n hn).1, (hu n hn).2 x hx]
  push_cast
  ring

private lemma uniform_repeat {B : Kernel K 2}
    (hs : ∀ ⦃f : TorusFamily K⦄ ⦃d r : E⦄, Uniform f d r →
      Uniform (actRow (extFn B.extend) f) (-2 * d) (2 * (d - r)))
    {P : WeilComplex K 2 G} {s : E} {k : ℕ}
    (hp : Uniform (extFn P) s (-s * k)) (i : ℕ) :
    Uniform (extFn (iteratedMultConv (List.replicate i B) P))
      ((-2) ^ i * s) (-((-2) ^ i * s) * (i + k)) := by
  induction i with
  | zero => simpa [iteratedMultConv] using hp
  | succ i ih =>
    obtain ⟨u, v, t, h, hv, ht, h₁, h₂, hu⟩ := hs ih
    rw [List.replicate_succ]
    refine ⟨u, v, t, h.congr (fun n hn z => (traceFunction_multConv B _ hn z).symm)
      (fun _ _ _ => rfl), hv, ht, ?_, ?_, hu⟩
    · rw [h₁, pow_succ]; ring
    rw [h₂, pow_succ, Nat.cast_succ]
    ring

private lemma uniform_raw (m n : ℕ) :
    Uniform (extFn (rawProduct K ι m n 0))
      ((-2) ^ (m + n)) (-((-2) ^ (m + n)) * (m + n : ℕ)) := by
  let A := legendreKernel K 2 ι
  have he (n : ℕ) (hn : n ≠ 0) (x : (L n)ˣ) : extFn A.extend n x =
      -((-(h₀ ^ 2)) ^ n * row K 0 1 1 n x) := by
    have hx : (quadraticChar (L n) x.val : E) ^ 2 = 1 := by
      rw [← Int.cast_pow, quadraticChar_sq_one x.ne_zero]; simp
    simp only [A, extFn, trace_signed_extension ι hn, signed, MellinMultConv.row,
      MellinMultConv.rad, pow_zero, pow_one,
      mul_one, map_mul, map_pow, Int.cast_mul, Int.cast_pow, hx, one_mul, ← Finset.mul_sum,
      LegendreIrred.cubic, Int.cast_sum]
    ring
  have ht (n : ℕ) (hn : n ≠ 0) (x : (L n)ˣ) : extFn (quadTwist A).extend n x =
      -((-(h₀ ^ 2)) ^ n * row K 1 1 1 n x) := by
    rw [trace_extension_twist _ hn, he n hn, row_twist]
    ring
  have h : Uniform (extFn (unitComplex K 2)) 1 (-(1 : E) * (↑(0 : ℕ) : E)) := by
    simpa using (unit_uniform (K := K))
  have hh := uniform_repeat (k := 0) (B := quadTwist A)
    (fun _ _ _ h => uniform_step ι h 1 ht) h n
  rw [Nat.cast_zero, add_zero] at hh
  have h' := uniform_repeat (k := n) (B := A) (fun _ _ _ h => uniform_step ι h 0 he) hh m
  rw [pow_add, Nat.cast_add]
  simpa only [mul_one, rawProduct, phasePower, Int.natAbs_zero, List.replicate_zero,
    iteratedMultConv, List.foldr_nil] using h'

omit [Fact (ringChar K ≠ 2)] in
private lemma paired_graph {f u : TorusFamily K} (h : Paired f u) :
    ∃ F H : Family K, Reduction F H ∧ ∀ n, n ≠ 0 → ∀ x : (L n)ˣ,
      F n x.val⁻¹ = f n x ∧ H n x.val⁻¹ = u n x := by
  induction h with
  | atom p =>
    refine ⟨_, _, Reduction.basic p, fun n _ x => ?_⟩
    simp only [atom, packet, pow_one, map_pow, signAt, Int.cast_pow, and_self]
  | sub _ _ ih ik =>
    obtain ⟨_, _, h, e⟩ := ih
    obtain ⟨_, _, k, d⟩ := ik
    refine ⟨_, _, h.sub k, fun n hn x => ?_⟩
    simp only [(e n hn x).1, (e n hn x).2, (d n hn x).1, (d n hn x).2, and_self]
  | @scale _ _ c hc _ ih =>
    obtain ⟨_, _, h, e⟩ := ih
    have ht : Series ⊤ (fun n ↦ c ^ n) := by simpa using Series.term 1 (R := ⊤) hc trivial
    refine ⟨_, _, h.scale ht, fun n hn x => ?_⟩
    simp only [(e n hn x).1, (e n hn x).2, and_self]
  | congr _ hf hu ih =>
    obtain ⟨_, _, h, e⟩ := ih
    exact ⟨_, _, h, fun n hn x => ⟨(e n hn x).1.trans (hf n hn x),
      (e n hn x).2.trans (hu n hn x)⟩⟩

omit [Fact (ringChar K ≠ 2)] in
private lemma reduced_graph {f u : TorusFamily K} (h : Paired f u)
    (R : MvPolynomial (Option Unit) K) :
    ∃ F H : Family K, Reduction F H ∧ ∀ n, n ≠ 0 → ∀ t : L n, ∀ x : (L n)ˣ,
      (∀ y, aeval (consPoint t (fun _ ↦ y)) R = 0 ↔ y = x.val⁻¹) →
      F n t = f n x ∧ H n t = u n x := by
  obtain ⟨A, B, hr, e⟩ := paired_graph h
  have h1 (w : Family K) (n : ℕ) (t : L n) :
      AppendixATameFourier.kernel 1 w n t = ∑ y, w n y := by
    simp [AppendixATameFourier.kernel, signAt]
  refine ⟨_, _, (hr.applyKernel 1).sub (hr.applyKernel (R ^ 2)), fun n hn t x he => ?_⟩
  rw [one_pow, h1, h1, kernel_sq R A n t _ he, kernel_sq (R ^ 2) B n t x.val⁻¹
    (fun y ↦ by rw [map_pow, sq_eq_zero_iff, he y]), sub_sub_cancel, sub_sub_cancel]
  exact e n hn x

private def value {T : Type} [Field T] [DecidableEq T] (f : Tˣ → E) (x : T) :=
  if h : x = 0 then 0 else f (Units.mk0 x h)

private lemma value_coe {T : Type} [Field T] [DecidableEq T] (f : Tˣ → E) (x : Tˣ) :
    value f x.val = f x := by simp [value, x.ne_zero]

private def interiorSum {T : Type} [Field T] [Fintype T] [DecidableEq T]
    (w : T) (f g : Tˣ → E) :=
  ∑ t ∈ interior w, value f (w * t ^ 2 / conicV w t) * value g (conicV w t)

private lemma interior_reduction {w : K} (hw : w ≠ 0) {f g : TorusFamily K}
    {d e r s : E} (hf : Uniform f d r) (hg : Uniform g e s) :
    ∃ p : ℕ → E, Series ⊤ p ∧ p 0 = r * s ∧
      Vanishes (fun n => interiorSum (algebraMap K (L n) w) (f n) (g n) -
        ((interior (algebraMap K (L n) w)).card : E) * p n) := by
  obtain ⟨u, _, a, hu, _, ha, _, h₁, eu⟩ := hf
  obtain ⟨v, _, b, hv, _, hb, _, h₂, ev⟩ := hg
  let R : MvPolynomial (Option Unit) K :=
    X (some ()) * (C w * X none ^ 2) - conicV (C w) (X none)
  let S : MvPolynomial (Option Unit) K := X (some ()) * conicV (C w) (X none) - 1
  let P : MvPolynomial (Option Empty) K := margin (C w) (X none) ^ 2
  obtain ⟨A, B, hr, er⟩ := reduced_graph hu R
  obtain ⟨D, H, hs, es⟩ := reduced_graph hv S
  refine ⟨_, mul_series ha hb, by rw [h₁, h₂], ?_⟩
  refine (((Reduction.basic P).mul (hr.mul hs)).sum).congr fun n hn => ?_
  let z := algebraMap K (L n) w
  have eq (t : L n) (ht : t ∈ interior z) :
      A n t * D n t = value (f n) (z * t ^ 2 / conicV z t) * value (g n) (conicV z t) ∧
      B n t * H n t = a n * b n := by
    obtain ⟨x, y, hx, hy, hx', hy'⟩ := at_interior (show z ≠ 0 by simp [z, hw]) ht
    have hn₀ : z * t ^ 2 ≠ 0 := mul_ne_zero (by simp [z, hw])
      (pow_ne_zero _ (mem_filter.mp (mem_filter.mp ht).1).2.1)
    have he := er n hn t x fun i => by
      simp only [R, conicV, map_mul, map_pow, map_sub, map_add, map_one, map_ofNat, aeval_X,
        aeval_C, consPoint]
      rw [hx, inv_div, sub_eq_zero, eq_div_iff hn₀]
      rfl
    have he' := es n hn t y fun i => by
      simp only [S, conicV, map_mul, map_pow, map_sub, map_add, map_one, map_ofNat, aeval_X,
        aeval_C, consPoint]
      rw [hy, sub_eq_zero, ← one_div, eq_div_iff (hy ▸ y.ne_zero : conicV z t ≠ 0)]
      rfl
    rw [he.1, he.2, he'.1, he'.2, (eu n hn).2 x hx', (ev n hn).2 y hy', ← hx, ← hy,
      value_coe, value_coe]
    exact ⟨rfl, rfl⟩
  have gate (t : L n) :
      atom P n t = (if t ∈ interior z then 1 else 0) ∧ atom (P ^ 2) n t = atom P n t := by
    have he : aeval (consPoint t (default : Empty → L n)) P = margin z t ^ 2 := by
      simp [P, margin, conicV, z, consPoint]
    simp only [atom, Fintype.sum_unique, map_pow, he, Row5WitnessConicClosurePush.mem_interior]
    simp only [pow_two, NecklaceSealing.sign_mul]
    by_cases ht : margin z t = 0
    · simp [ht, signAt]
    simp [← pow_two, NecklaceSealing.sign_square _ ht, ht]
  simp only [(gate _).2, (gate _).1, ite_mul, one_mul, zero_mul, ← Finset.sum_filter,
    Finset.filter_mem_eq_inter, Finset.univ_inter]
  exact congrArg₂ (· - ·) (sum_congr rfl fun t h => (eq t h).1)
    ((sum_congr rfl fun t h => (eq t h).2).trans (by rw [sum_const, nsmul_eq_mul]))

omit [Fintype K] in
private lemma count_series [Finite K] {w : K} (hw : w ≠ 0) (h₁ : w ≠ 1) (he : 4 * w ≠ 1) :
    ∃ f : ℕ → E, Series ⊤ f ∧ f 0 = -4 ∧
      ∀ n, n ≠ 0 → f n = (interior (algebraMap K (L n) w)).card := by
  classical
  let := Fintype.ofFinite K
  have hk : ringChar K ≠ 2 := Fact.out
  have hd : disc w ≠ 0 := by
    rw [show disc w = 4 * w * (w - 1) by unfold disc; ring]
    exact mul_ne_zero (mul_ne_zero (four_ne (Ring.two_ne_zero hk)) hw) (sub_ne_zero.mpr h₁)
  have hx : (quadraticChar K (disc w) : E) ≠ 0 := by
    have ht : (quadraticChar K (disc w) : E) ^ 2 = 1 := by exact_mod_cast quadraticChar_sq_one hd
    exact fun h => by rw [h, zero_pow (by decide : 2 ≠ 0)] at ht; exact zero_ne_one ht
  have hQ : Series ⊤ (fun n => (Fintype.card K : E) ^ n) := by
    simpa using Series.term 1 (R := ⊤) (by positivity : (Fintype.card K : E) ≠ 0) trivial
  have hX : Series ⊤ (fun n => (quadraticChar K (disc w) : E) ^ n) := by
    simpa using Series.term 1 (R := ⊤) hx trivial
  have const (a : E) : Series ⊤ (fun _ => a) := by
    simpa using Series.term a (R := ⊤) one_ne_zero trivial
  refine ⟨_, (hQ.sub (const 4)).sub hX, by norm_num, fun n hn => ?_⟩
  let φ := algebraMap K (L n)
  have he' : 4 * φ w ≠ 1 := by
    simpa only [map_mul, map_ofNat] using (map_ne_one_iff _ φ.injective).mpr he
  have hk' : ringChar (L n) ≠ 2 := by rw [← Algebra.ringChar_eq K (L n)]; exact hk
  have hd : disc (φ w) = φ (disc w) := by simp [disc, map_ofNat]
  have hc : Fintype.card (L n) = Fintype.card K ^ n := by
    simpa only [Nat.card_eq_fintype_card] using nat_card_galoisExtension K n hn
  have hw' : φ w ≠ 0 := (map_ne_zero φ).mpr hw
  rw [← Int.cast_natCast (R := E) (interior (φ w)).card,
    card_interior hk' hw' he', hc]
  unfold disc at hd
  rw [hd, FourierGeom.quadratic_scalar hk, finrank_galoisExtension _ _ hn]
  push_cast
  rfl

private def ε (m n : ℕ) : E := -((-1 : E) ^ (m + n))

private lemma raw_trace (hq : q % 4 = 1) (m n : ℕ) {r : ℕ} (hr : r ≠ 0)
    (x : (π₀).fieldPoints (L r)) (u : (L r)ˣ) (hu : gmPointsEquiv K (L r) x = u)
    (hx : u ≠ 1) :
    extFn (rawProduct K ι m n 0) r u = ε m n * (middle ι m n).traceFunction r x := by
  have hy := point_ne_one hr u hx
  have := (raw_stalk_off_one ι m n hq _ hy).2 (↑(m + n : ℕ)) (by omega)
  have eq : gmPoint K r u = x := by rw [← hu]; exact Equiv.symm_apply_apply _ _
  rw [← eq, extFn, two_terms ι m n hq, WeilSheaf.traceFunction_eq_trace,
    LinearMap.trace_eq_zero_of_subsingleton, zero_sub, middle, ε, mul_neg, neg_mul]

private lemma interior_series (m n a b : ℕ) {w : K} (hw : w ≠ 0) (h₁ : w ≠ 1)
    (he : 4 * w ≠ 1) :
    ∃ f : ℕ → E, Series ⊤ f ∧ f 0 = -4 * (ε m n * size m n) * (ε a b * size a b) ∧
      ∀ r, r ≠ 0 → f r = interiorSum (algebraMap K (L r) w)
        (extFn (rawProduct K ι m n 0) r) (extFn (rawProduct K ι a b 0) r) := by
  obtain ⟨p, hp, hp₀, g, hg, hg₀, eg⟩ :=
    interior_reduction hw (uniform_raw ι m n) (uniform_raw ι a b)
  obtain ⟨c, hc, hc₀, ec⟩ := count_series hw h₁ he
  refine ⟨_, hg.add (mul_series hc hp), ?_, fun r hr => ?_⟩
  · rw [hg₀, hc₀, hp₀, ε, ε, size, size, neg_eq_neg_one_mul (2 : E), mul_pow, mul_pow]
    push_cast
    ring
  rw [eg r hr, ec r hr, sub_add_cancel]

end Interpolation

section Estimate

open TameCurveBound

variable (w : K) {m n a b : ℕ}
local notation "D" => polyOpen (curveP w)
local notation "U" => Scheme.Opens.toScheme (D)

private lemma product_trace (hw : w ≠ 0)
    (hl : (left ι w m n hw).IsLisse)
    (hq : Fintype.card K % 4 = 1) {r : ℕ} (hn : r ≠ 0) :
    ε m n * ε a b * altTrace (product ι w m n a b hw hl) r =
      interiorSum (algebraMap K (L r) w)
        (extFn (rawProduct K ι m n 0) r) (extFn (rawProduct K ι a b 0) r) := by
  classical
  let e := polyOpenPointsEquiv (curveP w) (L r)
  let z := algebraMap K (L r) w
  rw [altTrace_pos _ hn, ← finsum_comp_equiv e.symm, finsum_eq_sum_of_fintype,
    mul_sum, interiorSum]
  refine sum_bij' (fun t _ => t.val) (fun t ht => ⟨t, (param_mem w t).mpr ht⟩)
    (fun t _ => (param_mem w t.val).mp t.property) (fun _ _ => mem_univ _)
    (fun _ _ => rfl) (fun _ _ => rfl) ?_
  intro t _
  let x := e.symm t
  obtain ⟨u, v, hu, hv, hu', hv'⟩ := at_interior (show z ≠ 0 by simp [z, hw])
    ((param_mem w t.val).mp t.property)
  have coords := curve_coords w hw x
  have he : lineValue (D) x = t.val := by
    rw [lineValue_eq]
    exact congrArg Subtype.val (e.apply_symm_apply t)
  dsimp only at coords
  rw [he] at coords
  have ev : gmPointsEquiv K _ ((curveV w).mapFieldPoints _ x) = v :=
    Units.ext (coords.2.trans hv.symm)
  have hu₂ : u.val * v.val = z * t.val ^ 2 := by
    rw [hu, hv, div_mul_cancel₀ _ (hv ▸ v.ne_zero)]
  have eu : gmPointsEquiv K _ ((curveU w hw).mapFieldPoints _ x) = u := by
    rw [ev] at coords
    exact Units.ext (mul_right_cancel₀ v.ne_zero (coords.1.trans hu₂.symm))
  change ε m n * ε a b * (product ι w m n a b hw hl).traceFunction r x =
    value _ (z * t.val ^ 2 / conicV z t.val) * value _ (conicV z t.val)
  rw [← hu, ← hv, value_coe, value_coe, raw_trace ι hq m n hn _ u eu hu',
    raw_trace ι hq a b hn _ v ev hv', product, traceFunction_tensorObj, left, right,
    traceFunction_upperStar, traceFunction_upperStar]
  ring

private lemma product_expansion (hw : w ≠ 0)
    (hl : (left ι w m n hw).IsLisse) (hr : (right ι w a b).IsLisse)
    {r : ℕ} (_hn : r ≠ 0) :
    let F := product ι w m n a b hw hl
    let H := fun i => F.compactlySupportedCohomology i
    altTrace F r = LinearMap.trace E _ ((H 2).frobeniusEnd ^ r) -
      LinearMap.trace E _ ((H 1).frobeniusEnd ^ r) := by
  intro F H
  have := geometricallyConnected_polyOpen _ (curveP_ne w (Ring.two_ne_zero Fact.out))
  have ht : F.IsLisse := hl.tensorObj hr
  rw [altTrace, finsum_eq_sum_of_support_subset _ (s := {1, 2})]
  · unfold H
    norm_num [show (2 : ℤ).negOnePow = 1 by decide]
    ring
  intro i hi
  by_contra hn
  have := F.subsingleton_compactlySupportedCohomology_of_notMem ht hn
  exact hi (by simp only [LinearMap.trace_eq_zero_of_subsingleton, smul_zero])

theorem product_euler (hq : q % 4 = 1) (hw : w ≠ 0) (h₁ : w ≠ 1) (he : 4 * w ≠ 1)
    (hl : (left ι w m n hw).IsLisse) (a b : ℕ) :
    let H := fun i => (product ι w m n a b hw hl).compactlySupportedCohomology i
    Module.finrank E (H 1).carrier =
      Module.finrank E (H 2).carrier + 4 * size m n * size a b := by
  intro H
  have hr := right_lisse ι w hq a b hw
  obtain ⟨f, hf, h₀, hh⟩ := interior_series ι m n a b hw h₁ he
  have ht (M : FrobeniusModule.{1} E) := Series.trace M (R := ⊤) (fun _ _ => trivial)
  have eq := hf.eq_zero (((ht (H 2)).sub (ht (H 1))).scale (ε m n * ε a b)) (by
    intro r hr'
    rw [hh r hr', ← product_trace ι w hw hl hq hr', product_expansion ι w hw hl hr hr'])
  simp only [h₀, pow_zero, Module.End.one_eq_id, LinearMap.trace_id] at eq
  have hz : ε m n * ε a b ≠ 0 := by simp [ε]
  apply Nat.cast_injective (R := E)
  apply mul_left_cancel₀ hz
  push_cast
  linear_combination eq

private lemma abs_interior (hq : q % 4 = 1) (hw : w ≠ 0) (h₁ : w ≠ 1) (he : 4 * w ≠ 1)
    (hs : SmallPairings ι w m n a b hw) :
    ‖ι (interiorSum (algebraMap K (L 1) w)
      (extFn (rawProduct K ι m n 0) 1) (extFn (rawProduct K ι a b 0) 1))‖ ≤
      6 * size m n * size a b / Real.sqrt q := by
  have hl := left_lisse ι w hq m n hw
  have hr := right_lisse ι w hq a b hw
  let H := fun i => (product ι w m n a b hw hl).compactlySupportedCohomology i
  have hb := weight_two ι w hq hw hl hs
  have hm := (WeilComplex.isMixedOfWeightsAtMost_toComplex_iff _).mpr
    (product_mixed ι w (a := a) (b := b) hw hl)
  have ha : (H 1).HasWeightsAtMost ι (Nat.card K) (-1) := by
    have h := hm.hasWeightsAtMostOver_compactlySupportedCohomology 1
    norm_num at h
    exact h
  have hd : (Module.finrank E (H 2).carrier : ℝ) + Module.finrank E (H 1).carrier ≤
      6 * size m n * size a b := by
    have h : Module.finrank E (H 2).carrier ≤ size m n * size a b :=
      product_rank ι w hw hl hr hq
    have h' : Module.finrank E (H 1).carrier =
        Module.finrank E (H 2).carrier + 4 * size m n * size a b :=
      product_euler ι w hq hw h₁ he hl a b
    exact_mod_cast (show Module.finrank E (H 2).carrier + Module.finrank E (H 1).carrier ≤
      6 * size m n * size a b by rw [h']; nlinarith)
  have ht := (norm_sub_le ..).trans (add_le_add
    (hb.norm_map_trace_frobeniusEnd_pow_le 1) (ha.norm_map_trace_frobeniusEnd_pow_le 1))
  rw [← map_sub, ← add_mul, Nat.card_eq_fintype_card, pow_one,
    neg_div, Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow] at ht
  rw [← product_trace ι w hw hl hq one_ne_zero, map_mul, norm_mul, map_mul, norm_mul,
    product_expansion ι w hw hl hr one_ne_zero, div_eq_mul_inv]
  simpa [ε] using ht.trans (mul_le_mul_of_nonneg_right hd (by positivity))

end Estimate

section ToKernels

variable [DecidableEq K] {m n a b : ℕ}
local notation "k" => AppendixASheaf.mellinKernel K
local notation "tr" => MellinMultConv.trace ι

def unitAt (x : K) : Kˣ := if h : x = 0 then 1 else Units.mk0 x h

omit [Fintype K] [Fact (ringChar K ≠ 2)] in
private lemma unitAt_val (x : Kˣ) : unitAt x.val = x := by simp [unitAt, x.ne_zero]

def pairSum (w : K) (f g : Kˣ → ℂ) :=
  ∑ t ∈ interior w, f (unitAt (w * t ^ 2 / conicV w t)) * g (unitAt (conicV w t))

private lemma transfer {w : K} (hw : w ≠ 0) (A B : WeilComplex K 2 G) :
    pairSum w (tr A) (tr B) =
      ι (interiorSum (algebraMap K (L 1) w) (extFn A 1) (extFn B 1)) := by
  let φ := algebraMap K (L 1)
  have hb : Function.Bijective φ := Algebra.finrank_eq_one_iff_bijective_algebraMap.mp
    (finrank_galoisExtension K 1 one_ne_zero)
  have m (t : K) : φ t ∈ interior (φ w) ↔ t ∈ interior w := by
    rw [Row5WitnessConicClosurePush.mem_interior, Row5WitnessConicClosurePush.mem_interior,
      ← map_ne_zero φ]
    simp [margin, conicV, map_ofNat]
  rw [pairSum, interiorSum, map_sum]
  refine Finset.sum_bij (fun t _ => φ t) (fun t h => (m t).mpr h)
    (fun _ _ _ _ h => hb.1 h) ?_ ?_
  · intro t ht
    obtain ⟨i, rfl⟩ := hb.2 t
    exact ⟨i, (m i).mp ht, rfl⟩
  intro t ht
  obtain ⟨u, v, hu, hv, -, -⟩ := at_interior hw ht
  have eu : (liftUnit 1 u).val = φ w * φ t ^ 2 / conicV (φ w) (φ t) := by
    change φ u.val = _
    simp [hu, conicV, map_ofNat]
  have ev : (liftUnit 1 v).val = conicV (φ w) (φ t) := by
    change φ v.val = _
    simp [hv, conicV, map_ofNat]
  change _ = ι (value _ (φ w * φ t ^ 2 / conicV (φ w) (φ t)) *
    value _ (conicV (φ w) (φ t)))
  rw [← hu, ← hv, unitAt_val, unitAt_val, ← eu, ← ev, value_coe, value_coe, map_mul]
  rfl

/-- Arbitrary degrees, before the two Chebyshev recurrences. -/
theorem raw_conic_bound (hq : q % 4 = 1) {w : K} (hw : w ≠ 0) (h₁ : w ≠ 1)
    (he : 4 * w ≠ 1) (hs : SmallPairings ι w m n a b hw) :
    ‖pairSum w (tr (rawProduct K ι m n 0)) (tr (rawProduct K ι a b 0))‖ ≤
      6 * size m n * size a b / Real.sqrt q := by
  rw [transfer ι hw]
  exact abs_interior ι w hq hw h₁ he hs

private lemma pair_marginal (w : K) (m n : ℕ) (g : Kˣ → ℂ) :
    pairSum w (sumTrace ι (marginalTerms K ι m n 0)) g =
      contract m (fun a => contract n fun b => pairSum w (tr (rawProduct K ι a b 0)) g) := by
  rw [← evaluate_marginal ι m n 0 (fun C => pairSum w (tr C) g)]
  generalize marginalTerms K ι m n 0 = D
  induction D with
  | nil => simp [pairSum, sumTrace, evaluateWord]
  | cons d D ih =>
    change _ = d.1 • pairSum w (tr d.2) g +
      evaluateWord (fun C => pairSum w (tr C) g) D
    rw [← ih]
    simp [pairSum, sumTrace, add_mul, Finset.sum_add_distrib, mul_assoc, zsmul_eq_mul,
      Finset.mul_sum]

private lemma pair_bound (hq : q % 4 = 1) {w : K} (hw : w ≠ 0) (h₁ : w ≠ 1)
    (he : 4 * w ≠ 1) (m n : ℕ) (hd : (a = 2 ∧ b = 0) ∨ (a = 1 ∧ b = 1)) :
    ‖pairSum w (sumTrace ι (marginalTerms K ι m n 0)) (tr (rawProduct K ι a b 0))‖ ≤
      96 * 5 ^ (m + n) / Real.sqrt q := by
  rw [pair_marginal]
  have hs : size a b = 8 := by
    rw [size, show a + b = 2 by omega]
    rfl
  refine (norm_contract_le _ _ (48 * pellDegree n / Real.sqrt q)
    (48 * pellWeight n / Real.sqrt q) ?_).trans ?_
  · intro i
    refine (norm_contract_le _ _ (48 * 2 ^ i * i / Real.sqrt q) (48 * 2 ^ i / Real.sqrt q)
      ?_).trans_eq ?_
    · intro j
      refine (raw_conic_bound ι hq hw h₁ he
        (smallPairings_quadratic ι w hq hw he h₁ i j hd)).trans_eq ?_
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

private lemma contract_pair (F : ℕ → ℕ → ℂ) (hz : F 0 0 = 0)
    (h : (a = 2 ∧ b = 0) ∨ (a = 1 ∧ b = 1)) :
    contract a (fun i => contract b (F i)) = F a b := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [contract, hz]

private lemma quadratic_kernel (hq : q % 4 = 1) (hd : (a = 2 ∧ b = 0) ∨ (a = 1 ∧ b = 1))
    (v : Kˣ) (hv : v ≠ 1) :
    tr (rawProduct K ι a b 0) v = (k hq a b v : ℂ) := by
  have hr : ∃ z : ℝ, tr (rawProduct K ι a b 0) v = (z : ℂ) :=
    by
      rw [MellinMultConv.trace, gmBasePoint]
      exact ⟨_, quad_integer ι hq (show a + b = 2 by omega) one_ne_zero (liftUnit 1 v)⟩
  have ht : sumTrace ι (marginalTerms K ι a b 0) v = tr (rawProduct K ι a b 0) v := by
    have h : sumTrace ι (marginalTerms K ι a b 0) v =
        evaluateWord (fun C => tr C v) (marginalTerms K ι a b 0) := by
      simp [sumTrace, evaluateWord, zsmul_eq_mul]
    have hz : tr (rawProduct K ι 0 0 0) v = 0 := by
      simp only [rawProduct, phasePower, Int.natAbs_zero, List.replicate_zero,
        iteratedMultConv, List.foldr_nil, trace_unitComplex, MellinMultConv.delta, ite_eq_right hv]
    rw [h, evaluate_marginal]
    exact contract_pair (fun i j => tr (rawProduct K ι i j 0) v) hz hd
  obtain ⟨z, hz⟩ := hr
  rw [← mellinKernel_inv, Row5ThreeMellinClosurePush.kernel_eq ι hq, inv_inv, ht, hz,
    Complex.ofReal_re]

private lemma interior_bound (hq : q % 4 = 1) {w : K} (hw : w ≠ 0) (h₁ : w ≠ 1)
    (he : 4 * w ≠ 1) (m n : ℕ) (hd : (a = 2 ∧ b = 0) ∨ (a = 1 ∧ b = 1)) :
    |∑ t ∈ interior w, term (k hq m n) (k hq a b) w t| ≤
      96 * 5 ^ (m + n) / Real.sqrt q := by
  obtain ⟨i⟩ := PadicAlgCl.nonempty_ringHom_complex 2
  have hh := (Complex.abs_re_le_norm _).trans (pair_bound i hq hw h₁ he m n hd)
  rw [pairSum, Complex.re_sum] at hh
  refine le_trans (le_of_eq (congrArg abs ?_)) hh
  refine sum_congr rfl fun t ht => ?_
  obtain ⟨u, v, hu, hv, -, hv'⟩ := at_interior hw ht
  rw [term, ← hu, ← hv, extendKernel_unit, extendKernel_unit, unitAt_val, unitAt_val,
    quadratic_kernel i hq hd v hv', Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero, ← mellinKernel_inv hq m n u,
    Row5ThreeMellinClosurePush.kernel_eq i hq, inv_inv]

private lemma pair_marginal_right (w : K) (m n : ℕ) (g : Kˣ → ℂ) :
    pairSum w g (sumTrace ι (marginalTerms K ι m n 0)) =
      contract m (fun a => contract n fun b => pairSum w g (tr (rawProduct K ι a b 0))) := by
  rw [← evaluate_marginal ι m n 0 (fun C => pairSum w g (tr C))]
  generalize marginalTerms K ι m n 0 = D
  induction D with
  | nil => simp [pairSum, sumTrace, evaluateWord]
  | cons d D ih =>
    change _ = d.1 • pairSum w g (tr d.2) +
      evaluateWord (fun C => pairSum w g (tr C)) D
    rw [← ih]
    simp [pairSum, sumTrace, mul_add, mul_left_comm, Finset.sum_add_distrib, zsmul_eq_mul,
      Finset.mul_sum]

omit [DecidableEq K] in
private lemma raw_real (m n : ℕ) (v : Kˣ) :
    star (tr (rawProduct K ι m n 0) v) = tr (rawProduct K ι m n 0) v := by
  classical
  let A := legendreKernel K 2 ι
  have h (B : Kernel K 2) (hb : ∀ x, star (tr B.extend x) = tr B.extend x)
      (C : WeilComplex K 2 G) (hc : ∀ x, star (tr C x) = tr C x) (i : ℕ) (x : Kˣ) :
      star (tr (iteratedMultConv (List.replicate i B) C) x) =
        tr (iteratedMultConv (List.replicate i B) C) x := by
    induction i generalizing x with
    | zero => exact hc x
    | succ i ih =>
      rw [List.replicate_succ, iteratedMultConv, List.foldr_cons, trace_multConv,
        MellinMultConv.conv, star_sum]
      refine sum_congr rfl fun y _ => ?_
      unfold iteratedMultConv at ih
      rw [star_mul, hb, ih]
      exact mul_comm _ _
  have ha (x : Kˣ) : star (tr A.extend x) = tr A.extend x := by
    simp [A, trace_legendreKernel, MellinMultConv.cubic]
  have hb (x : Kˣ) : star (tr (quadTwist A).extend x) = tr (quadTwist A).extend x := by
    rw [trace_quadTwist, star_mul, ha, mul_comm]
    simp
  exact h A ha _ (h (quadTwist A) hb (unitComplex K 2)
    (by intro x; simp [trace_unitComplex, MellinMultConv.delta]) n) m v

private lemma contract_real (i : ℕ) (f : ℕ → ℂ) (hf : ∀ j, star (f j) = f j) :
    star (contract i f) = contract i f := by
  induction i using Nat.twoStepInduction generalizing f with
  | zero => exact hf 0
  | one => exact hf 1
  | more i ih ih' => rw [contract, star_sub, ih' _ (fun _ => hf _), ih _ hf]

private lemma kernel_complex (hq : q % 4 = 1) (a b : ℕ) (x : Kˣ) :
    sumTrace ι (marginalTerms K ι a b 0) x = (k hq a b x : ℂ) := by
  rw [← mellinKernel_inv, Row5ThreeMellinClosurePush.kernel_eq ι hq, inv_inv]
  symm
  apply Complex.conj_eq_iff_re.mp
  have h : sumTrace ι (marginalTerms K ι a b 0) x =
      evaluateWord (fun C => tr C x) (marginalTerms K ι a b 0) := by
    simp [sumTrace, evaluateWord, zsmul_eq_mul]
  rw [h, evaluate_marginal]
  exact contract_real _ _ fun i => contract_real _ _ fun j => raw_real ι i j x

/-- The indices left after subtracting the lower terms of a Chebyshev polynomial. -/
def Lower (a i : ℕ) : Prop := i ≤ a ∧ i % 2 = a % 2

private lemma cubic_contraction (m n : ℕ) (hd : m + n = 3) (F : ℕ → ℕ → ℂ)
    (C : ℝ) (hc : 0 ≤ C) (h : ∀ i j, Lower m i → Lower n j → ‖F i j‖ ≤ size i j * C) :
    ‖contract m (fun i => contract n (F i))‖ ≤ 28 * C := by
  have hs : ‖F m n‖ ≤ 24 * C := by
    simpa [size, hd] using h m n ⟨le_rfl, rfl⟩ ⟨le_rfl, rfl⟩
  have hb (a b : ℕ) (hd' : a + b = 1) (ha : Lower m a) (hb : Lower n b) :
      ‖F a b‖ ≤ 2 * C := by
    simpa [size, hd'] using h a b ha hb
  rcases (show (m = 3 ∧ n = 0) ∨ (m = 2 ∧ n = 1) ∨ (m = 1 ∧ n = 2) ∨
      (m = 0 ∧ n = 3) by omega) with
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have ht := hb 1 0 rfl (by unfold Lower; decide) (by unfold Lower; decide)
    simp only [contract]
    refine (norm_sub_le ..).trans ((add_le_add (norm_sub_le ..) le_rfl).trans ?_)
    linarith
  · have ht := hb 0 1 rfl (by unfold Lower; decide) (by unfold Lower; decide)
    simp only [contract]
    exact (norm_sub_le ..).trans (by linarith)
  · have ht := hb 1 0 rfl (by unfold Lower; decide) (by unfold Lower; decide)
    simp only [contract]
    exact (norm_sub_le ..).trans (by linarith)
  have ht := hb 0 1 rfl (by unfold Lower; decide) (by unfold Lower; decide)
  simp only [contract]
  refine (norm_sub_le ..).trans ((add_le_add (norm_sub_le ..) le_rfl).trans ?_)
  linarith

def PairingsBelow (w : K) (hw : w ≠ 0) (m n a b : ℕ) : Prop :=
  ∀ i j r s, Lower m i → Lower n j → Lower a r → Lower b s → SmallPairings ι w i j r s hw

private lemma interior_cubic (hq : q % 4 = 1) {w : K} (hw : w ≠ 0) (h₁ : w ≠ 1)
    (he : 4 * w ≠ 1) (hl : m + n = 3) (hr : a + b = 3) (hp : PairingsBelow ι w hw m n a b) :
    |∑ t ∈ interior w, term (k hq m n) (k hq a b) w t| ≤ 4704 / Real.sqrt q := by
  have hh : ‖pairSum w (sumTrace ι (marginalTerms K ι m n 0))
      (sumTrace ι (marginalTerms K ι a b 0))‖ ≤ 4704 / Real.sqrt q := by
    rw [pair_marginal]
    refine (cubic_contraction m n hl _ (28 * 6 / Real.sqrt q) (by positivity) ?_).trans_eq
      (by ring)
    intro i j hi hj
    rw [pair_marginal_right]
    refine (cubic_contraction a b hr _ (6 * size i j / Real.sqrt q)
      (by positivity) ?_).trans_eq (by ring)
    intro r s h₁' h₂'
    exact (raw_conic_bound ι hq hw h₁ he
      (hp i j r s hi hj h₁' h₂')).trans_eq (by ring)
  have h := (Complex.abs_re_le_norm _).trans hh
  rw [pairSum, Complex.re_sum] at h
  refine le_trans (le_of_eq (congrArg abs ?_)) h
  refine sum_congr rfl fun t ht => ?_
  obtain ⟨u, v, hu, hv, -, -⟩ := at_interior hw ht
  rw [term, ← hu, ← hv, extendKernel_unit, extendKernel_unit, unitAt_val, unitAt_val,
    kernel_complex ι hq, kernel_complex ι hq, ← Complex.ofReal_mul, Complex.ofReal_re]

private lemma cubic_bound (hq : q % 4 = 1) (hd : m + n = 3) (x : Kˣ) (hx : x ≠ 1) :
    |k hq m n x| ≤ 28 / Real.sqrt q := by
  obtain ⟨i⟩ := PadicAlgCl.nonempty_ringHom_complex 2
  rw [← Real.norm_eq_abs, ← Complex.norm_real, ← kernel_complex i hq]
  have h : sumTrace i (marginalTerms K i m n 0) x =
      evaluateWord (fun C => MellinMultConv.trace i C x) (marginalTerms K i m n 0) := by
    simp [sumTrace, evaluateWord, zsmul_eq_mul]
  rw [h, evaluate_marginal]
  refine (cubic_contraction m n hd _ (1 / Real.sqrt q) (by positivity) ?_).trans_eq (by ring)
  intro u v _ _
  refine (Row5ThreeMellinClosurePush.raw_bound i 0 hq u v x hx).trans_eq ?_
  simp [size, div_eq_mul_inv]

end ToKernels

end Geometry

/-- Either of the paired blocks may have arbitrary degree when the other is quadratic. -/
def HasQuadratic (a b c d : ℕ) : Prop := a + b = 2 ∨ c + d = 2

section Energy

variable [DecidableEq K] {a b c d : ℕ}
local notation "k" => AppendixASheaf.mellinKernel K
local notation "q" => (Fintype.card K : ℝ)

private lemma kernel_norm (hq : Fintype.card K % 4 = 1) (a b : ℕ) :
    Quartet.matOpNormLe (convMat (k hq a b)) (5 ^ (a + b)) := by
  have h (n : ℕ) : (n : ℝ) + 1 ≤ 5 ^ n := by
    induction n with
    | zero => norm_num
    | succ n ih => rw [Nat.cast_succ, pow_succ]; linarith
  rw [← mellinOp_eq_convMat_mellinKernel, pow_add]
  exact Row5DetRuleAndCenterComplete.matOpNormLe_mono' (matOpNormLe_mellinOp_uncond hq a b)
    (mul_le_mul (h a) (h b) (by positivity) (by positivity))

theorem abs_kernel_cubic (hq : Fintype.card K % 4 = 1) (hd : a + b = 3) (x : Kˣ) :
    |k hq a b x| ≤ 32 / Real.sqrt q := by
  have : Fact (ringChar K ≠ 2) := ⟨Basic.ringChar_ne_two_of_card_mod_four hq⟩
  obtain ⟨ι⟩ := PadicAlgCl.nonempty_ringHom_complex 2
  by_cases hx : x = 1
  · rw [hx, Row5ThreeMellinClosurePush.kernel_eq ι hq, inv_one]
    exact (Complex.abs_re_le_norm _).trans (cubic_marginal_one ι hq a b hd)
  exact (cubic_bound hq hd x hx).trans (div_le_div_of_nonneg_right (by norm_num) (by positivity))

private lemma cubic_norm (hq : Fintype.card K % 4 = 1) (hd : a + b = 3) :
    Quartet.matOpNormLe (convMat (k hq a b)) 6 := by
  rw [← mellinOp_eq_convMat_mellinKernel]
  refine Row5DetRuleAndCenterComplete.matOpNormLe_mono' (matOpNormLe_mellinOp_uncond hq a b) ?_
  have : a ≤ 3 := by omega
  have : b ≤ 3 := by omega
  interval_cases a <;> interval_cases b <;> first | omega | norm_num

private lemma mass_bound (hq : Fintype.card K % 4 = 1) {w : K} (hw : w ≠ 0)
    {A B C : ℝ} (hB : 0 ≤ B) (hn : Quartet.matOpNormLe (convMat (k hq a b)) C)
    (hi : |∑ t ∈ interior w, term (k hq a b) (k hq c d) w t| ≤ A / Real.sqrt q)
    (hg : ∀ x, |k hq c d x| ≤ B / Real.sqrt q) :
    |conicMass (k hq a b) (k hq c d) w| ≤ (A + 2 * C * B) / Real.sqrt q := by
  have hC := hn.1
  let f := k hq a b
  let g := k hq c d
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
  have hb (t : K) (ht : t ∈ S) : |term f g w t| ≤ C * (B / Real.sqrt q) := by
    obtain ⟨ht, -⟩ := mem_filter.mp ht
    obtain ⟨ht₀, hv⟩ := (mem_filter.mp ht).2
    let v := Units.mk0 _ hv
    let u := Units.mk0 _ (div_ne_zero (mul_ne_zero hw (pow_ne_zero 2 ht₀)) hv)
    change |extendKernel f u.val * extendKernel g v.val| ≤ _
    rw [extendKernel_unit, extendKernel_unit, abs_mul]
    exact mul_le_mul (Row5WitnessConicClosurePush.abs_entry hn u)
      (hg v) (abs_nonneg _) (by positivity)
  rw [conicMass_eq_correlation hq f g hw, abs_mul, Row5WitnessConicClosurePush.abs_char_unit hw,
    one_mul]
  have es : conicCorrelation f g w = (∑ t ∈ interior w, term f g w t) +
      ∑ t ∈ S, term f g w t :=
    (sum_filter_add_sum_filter_not (conicDomain w) (fun t => t ≠ 2 ∧ 2 * w * t ≠ 1)
      (term f g w)).symm
  rw [es]
  refine (abs_add_le ..).trans ((add_le_add hi ((abs_sum_le_sum_abs ..).trans
    (sum_le_sum hb))).trans ?_)
  rw [sum_const, nsmul_eq_mul]
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (show (S.card : ℝ) ≤ 2 by exact_mod_cast hc) (by positivity))).trans_eq ?_
  ring

private lemma quadratic_side (hq : Fintype.card K % 4 = 1)
    (h : (c = 2 ∧ d = 0) ∨ (c = 1 ∧ d = 1)) {w : K} (hw : w ≠ 0) (h₁ : w ≠ 1)
    (he : 4 * w ≠ 1) (a b : ℕ) :
    |conicMass (k hq a b) (k hq c d) w| ≤ 196 * 5 ^ (a + b) / Real.sqrt q := by
  have : Fact (ringChar K ≠ 2) := ⟨Basic.ringChar_ne_two_of_card_mod_four hq⟩
  have hi := interior_bound hq hw h₁ he a b h
  let g := k hq c d
  have hd : c + d = 2 := by omega
  have hg (x : Kˣ) : |g x| ≤ 50 / Real.sqrt q := by
    by_cases hx : x = 1
    · rw [hx]
      exact (quad_id hq hd).trans (div_le_div_of_nonneg_right (by norm_num) (by positivity))
    have ht := abs_mellinKernel_off_one hq c d x hx
    norm_num [hd] at ht
    exact ht
  exact (mass_bound hq hw (B := 50) (by norm_num) (kernel_norm hq a b) hi hg).trans_eq
    (by ring)

theorem abs_conicMass_cubic_of_pairings (hq : Fintype.card K % 4 = 1)
    [Fact (ringChar K ≠ 2)] (ι : PadicAlgCl 2 →+* ℂ)
    (hl : a + b = 3) (hr : c + d = 3) {w : K} (hw : w ≠ 0) (h₁ : w ≠ 1)
    (he : 4 * w ≠ 1) (hp : PairingsBelow ι w hw a b c d) :
    |conicMass (k hq a b) (k hq c d) w| ≤ 5088 / Real.sqrt q := by
  have hi := interior_cubic ι hq hw h₁ he hl hr hp
  exact (mass_bound hq hw (B := 32) (by norm_num) (cubic_norm hq hl) hi
    (abs_kernel_cubic hq hr)).trans_eq (by norm_num)

private lemma right_side (hq : Fintype.card K % 4 = 1) (h : c + d = 2)
    {w : K} (hw : w ≠ 0) (h₁ : w ≠ 1) (he : 4 * w ≠ 1) (a b : ℕ) :
    |conicMass (k hq a b) (k hq c d) w| ≤ 8 * 5 ^ (a + b + (c + d)) / Real.sqrt q := by
  rw [h, pow_add]
  refine le_trans (b := 196 * 5 ^ (a + b) / Real.sqrt q) ?_
    (div_le_div_of_nonneg_right (by linarith [show 0 ≤ (5 : ℝ) ^ (a + b) by positivity])
      (by positivity))
  by_cases hc : c = 0
  · obtain ⟨rfl, rfl⟩ : c = 0 ∧ d = 2 := by omega
    rw [conicMass_twist hq b a 2 0 hw, abs_mul, Row5WitnessConicClosurePush.abs_char_unit hw,
      one_mul, add_comm a b]
    exact quadratic_side hq (.inl ⟨rfl, rfl⟩) hw h₁ he b a
  exact quadratic_side hq (by omega) hw h₁ he a b

theorem abs_conicMass_hasQuadratic (hq : Fintype.card K % 4 = 1) (h : HasQuadratic a b c d)
    {w : K} (hw : w ≠ 0) (h₁ : w ≠ 1) (he : 4 * w ≠ 1) :
    |conicMass (k hq a b) (k hq c d) w| ≤ 8 * 5 ^ (a + b + (c + d)) / Real.sqrt q := by
  rcases h with h | h
  · rw [conicMass_symm hq, add_comm (a + b)]
    exact right_side hq h hw h₁ he c d
  exact right_side hq h hw h₁ he a b

private lemma energy_bound (hq : Fintype.card K % 4 = 1)
    (h : ∀ w : K, w ≠ 0 → w ≠ 1 → 4 * w ≠ 1 →
      |conicMass (k hq a b) (k hq c d) w| ≤ 8 * 5 ^ (a + b + (c + d)) / Real.sqrt q) :
    ∑ w, conicMass (k hq a b) (k hq c d) w ^ 2 ≤ (9 * 5 ^ (a + b + (c + d))) ^ 2 := by
  refine (Row5TwistedConicTripleClosurePush.energy hq _
    (abs_conicMass_le hq (kernel_norm hq a b) (kernel_norm hq c d))
    h).trans ?_
  rw [mul_assoc (2 : ℝ), ← pow_add]
  nlinarith [sq_nonneg ((5 : ℝ) ^ (a + b + (c + d)))]

theorem sum_sq_hasQuadratic (hq : Fintype.card K % 4 = 1) (h : HasQuadratic a b c d) :
    ∑ w, conicMass (k hq a b) (k hq c d) w ^ 2 ≤ (9 * 5 ^ (a + b + (c + d))) ^ 2 :=
  energy_bound hq (fun _ => abs_conicMass_hasQuadratic hq h)

local notation "turnR" => Row5ThreeMellinClosurePush.orient

/-- The arbitrary first block only needs covariance and an operator norm bound. -/
theorem abs_trace_of_energy (hq : Fintype.card K % 4 = 1)
    (hd : ∑ w, conicMass (k hq a b) (k hq c d) w ^ 2 ≤ (9 * 5 ^ (a + b + (c + d))) ^ 2)
    (i j l t : Bool) {X : Matrix Kˣ Kˣ ℝ} {A : ℝ} (hx : Cov (xor t i) false X)
    (ha : Quartet.matOpNormLe X A) :
    |(X * permTorusMat K (turnR i j) * mellinOp K hq a b *
      permTorusMat K (turnR j l) * mellinOp K hq c d *
      permTorusMat K (turnR l (!t))).trace| ≤ 12 * (5 ^ (a + b + (c + d)) * A) * Real.sqrt q := by
  obtain ⟨f, ef, hf⟩ := straightBlock hq t i hx ha
  have h := abs_trace_three_reflections_inv hq hf (kernel_norm hq a b) (kernel_norm hq c d)
  have ho := Real.sqrt_le_iff.mpr (And.intro
    (by positivity : (0 : ℝ) ≤ 9 * 5 ^ (a + b + (c + d))) hd)
  have ha' := ha.1
  have hs : 1 ≤ Real.sqrt q := Real.one_le_sqrt.mpr (by linarith [five_le_card hq])
  have hn := h.trans (show _ ≤ 12 * (5 ^ (a + b + (c + d)) * A) * Real.sqrt q by
    have he := mul_le_mul_of_nonneg_left hs
      (show 0 ≤ 5 ^ (a + b + (c + d)) * A by positivity)
    have ho' := mul_le_mul_of_nonneg_left ho (show 0 ≤ Real.sqrt q * A by positivity)
    rw [pow_add (5 : ℝ) (a + b) (c + d)] at he ho' ⊢
    linarith only [he, ho'])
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

/-- After transporting the masks, the two designated blocks have matching signs at their
ends. The first block may have any degree and either dilation parity. -/
def InvertedPair (P : ℕ → ℕ → Prop) := RotClosure fun w =>
  ∃ (p r s z : OpenPath) (a b c d : ℕ) (i j l t u v x y : Bool),
    w = p ++ r ++ [.mellin a b] ++ s ++ [.mellin c d] ++ z ∧ P (a + b) (c + d) ∧
    FramedReflection i j u x r ∧ FramedReflection j l x y s ∧
    FramedReflection l (!t) y v z ∧
    ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] (hq : Fintype.card F % 4 = 1),
      Cov (xor t i) (xor v u) (evalOpenPath F hq p)

abbrev IsQuadraticSideInvertedPair := InvertedPair (fun r s => r = 2 ∨ s = 2)

abbrev IsCubicInvertedPair := InvertedPair (fun r s => r = 3 ∧ s = 3)

def EnergyBound (P : ℕ → ℕ → Prop) : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] (hq : Fintype.card F % 4 = 1)
    (a b c d : ℕ), P (a + b) (c + d) →
      ∑ w, conicMass (AppendixASheaf.mellinKernel F hq a b)
        (AppendixASheaf.mellinKernel F hq c d) w ^ 2 ≤ (9 * 5 ^ (a + b + (c + d))) ^ 2

variable {P : ℕ → ℕ → Prop}

/-- A syntactic test for a pure first block and six flanking masks.
Check the transported bits at the middle two letters, then the two parities of the first block. -/
theorem sidePair_of_masks {p : OpenPath} {a b c d : ℕ} (h : P (a + b) (c + d))
    (i j l t : Bool) (A B C D E F : Bits) (hp : Pure p)
    (h₁ : after (moveBits i A) (moveBits j B) = before (moveBits j C) (moveBits l D))
    (h₂ : after (moveBits j C) (moveBits l D) = before (moveBits l E) (moveBits (!t) F))
    (hi : parity invBit p = xor t i)
    (hc : parity charBit p =
      xor (after (moveBits l E) (moveBits (!t) F)) (before (moveBits i A) (moveBits j B))) :
    InvertedPair P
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
theorem sidePair_of_balanced {p : OpenPath} (i j l t : Bool) {a b c d : ℕ}
    (h : P (a + b) (c + d))
    (hp : Row5ArbitraryDegreeMobiusClosurePush.Balanced (xor t i) p) :
    InvertedPair P (p ++ [markStep (turnR i j), .mellin a b,
      markStep (turnR j l), .mellin c d, markStep (turnR l (!t))]) := by
  refine RotClosure.self ⟨p, _, _, _, a, b, c, d, i, j, l, t, false, false, false, false,
    ?_, h, bareReflection i j, bareReflection j l, bareReflection l (!t), hp⟩
  simp

section Matrix

variable [DecidableEq K]
local notation "D" => fun u : Bool => maskMat K u false
local notation "q" => (Fintype.card K : ℝ)

private lemma dress_side_pair (hq : Fintype.card K % 4 = 1) {a b c d : ℕ}
    (h : P (a + b) (c + d)) (x y : Bool) :
    ∃ m n r s, P (m + n) (r + s) ∧ m + n + (r + s) = a + b + (c + d) ∧
      D x * mellinOp K hq a b * D x = mellinOp K hq m n ∧
      D y * mellinOp K hq c d * D y = mellinOp K hq r s := by
  have e (i : Bool) (m n : ℕ) : D i * mellinOp K hq m n * D i =
      mellinOp K hq (if i then n else m) (if i then m else n) := by
    cases i
    · simp [Row5RuleAndCenterClosing.maskMat_false_false]
    exact d0_mellinOp_d0 hq m n
  refine ⟨_, _, _, _, ?_, ?_, e x a b, e y c d⟩
  · split_ifs <;> simpa only [Nat.add_comm b a, Nat.add_comm d c] using h
  split_ifs <;> omega

private lemma side_framed_bound (hbnd : EnergyBound P) (hq : Fintype.card K % 4 = 1)
    {p r s z : OpenPath} {a b c d : ℕ} {i j l t u v x y : Bool}
    (h : P (a + b) (c + d)) (hr : FramedReflection i j u x r)
    (hs : FramedReflection j l x y s) (hz : FramedReflection l (!t) y v z)
    (hp : Cov (xor t i) (xor v u) (evalOpenPath K hq p)) :
    |(evalOpenPath K hq (p ++ r ++ [.mellin a b] ++ s ++ [.mellin c d] ++ z)).trace| ≤
      12 * (5 ^ (a + b + (c + d)) * openPathNormBound p) * Real.sqrt q := by
  obtain ⟨m, n, g, f, hd, he, ex, ey⟩ := dress_side_pair hq h x y
  obtain ⟨hc, hn⟩ := dressed_block hq _ u v hp
  have hb := abs_trace_of_energy hq (hbnd K hq m n g f hd) i j l t hc hn
  rw [he, ← ex, ← ey] at hb
  simp only [evalOpenPath_append, hr K hq, hs K hq, hz K hq, evalOpenPath, evalOpenLetter,
    Matrix.mul_one, ← Matrix.mul_assoc]
  rw [Matrix.trace_mul_comm _ (D v)]
  simpa only [Matrix.mul_assoc] using hb

end Matrix

theorem openWordCancellationOn_pair_of_energy (hbnd : EnergyBound P) :
    OpenWordCancellationOn (InvertedPair P) := by
  apply openWordCancellationOn_rotClosure
  refine ⟨12 * (5 / 4), 64, by norm_num, by norm_num, ?_⟩
  rintro w ⟨p, r, s, z, a, b, c, d, i, j, l, t, u, v, x, y, rfl, h, hr, hs, hz, hp⟩ F _ _ _ hF _
  have hb := side_framed_bound hbnd hF h hr hs hz (hp F hF)
  rw [openPathNormTrace, abs_div, abs_of_pos card_units_real_pos]
  refine (div_le_div_of_nonneg_right hb card_units_real_pos.le).trans ?_
  rw [card_units_real hF, mul_div_assoc]
  have hpos := (openPathNormBound_le p).1
  refine (mul_le_mul_of_nonneg_left (sqrt_div_card_sub_one_le hF) (by positivity)).trans ?_
  rw [← mul_div_assoc, mul_right_comm]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (mul_le_mul (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 5)
      (by norm_num : (5 : ℝ) ≤ 64) _) (openPathNormBound_le p).2 hpos
      (by positivity)).trans ?_
  rw [← pow_add]
  apply pow_le_pow_right₀ (by norm_num)
  simp only [wordComplexity_append, wordComplexity_cons, wordComplexity_nil,
    OpenLetter.complexity]
  split_ifs <;> omega

theorem openWordCancellationOn_quadraticSideInvertedPair :
    OpenWordCancellationOn IsQuadraticSideInvertedPair :=
  openWordCancellationOn_pair_of_energy fun _ _ _ _ hq _ _ _ _ h => sum_sq_hasQuadratic hq h

/-- Only the raw products that actually occur in the two cubic expansions are needed. -/
def CubicPairings : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] [Fact (ringChar F ≠ 2)] (_hq : Fintype.card F % 4 = 1)
    (a b c d : ℕ), a + b = 3 → c + d = 3 →
      ∀ w : F, ∀ hw : w ≠ 0, w ≠ 1 → 4 * w ≠ 1 →
        ∃ ι : PadicAlgCl 2 →+* ℂ, PairingsBelow ι w hw a b c d

theorem openWordCancellationOn_cubicInvertedPair_of_pairings (hp : CubicPairings) :
    OpenWordCancellationOn IsCubicInvertedPair := by
  apply openWordCancellationOn_pair_of_energy
  rintro F _ _ _ hq a b c d ⟨hl, hr⟩
  have : Fact (ringChar F ≠ 2) := ⟨Basic.ringChar_ne_two_of_card_mod_four hq⟩
  refine energy_bound hq fun w hw h₁ he => ?_
  obtain ⟨ι, hs⟩ := hp F hq a b c d hl hr w hw h₁ he
  exact (abs_conicMass_cubic_of_pairings hq ι hl hr hw h₁ he hs).trans
    (div_le_div_of_nonneg_right (by rw [hl, hr]; norm_num) (by positivity))

/-- All choices of the first bidegree are allowed. -/
theorem triple_of_degrees {a b c d : ℕ} (h : P (a + b) (c + d)) (m n : ℕ) :
    InvertedPair P [.mellin m n, markStep permRr, .mellin a b,
      markStep permRr, .mellin c d, markStep (permRr * permRj)] := by
  have hp : Row5ArbitraryDegreeMobiusClosurePush.Balanced false [.mellin m n] := by
    intro F _ _ _ hF
    exact cov_path hF (w := [.mellin m n]) (by simp [IsOddInvDilationLetter])
  simpa [Row5ThreeMellinClosurePush.orient] using
    sidePair_of_balanced (P := P) (p := [.mellin m n]) false false false false h hp

theorem quadraticSideTriple {a b c d : ℕ} (h : HasQuadratic a b c d) (m n : ℕ) :
    IsQuadraticSideInvertedPair [.mellin m n, markStep permRr, .mellin a b,
      markStep permRr, .mellin c d, markStep (permRr * permRj)] :=
  triple_of_degrees h m n

theorem postWave64BWitnessPath_cubic : IsCubicInvertedPair postWave64BWitnessPath :=
  triple_of_degrees (P := fun r s => r = 3 ∧ s = 3)
    (a := 2) (b := 1) (c := 2) (d := 1) ⟨rfl, rfl⟩ 2 1

/-- The single witness needs just four comparisons for each good parameter.
Both raw bidegrees run independently over (2,1) and (0,1). -/
def WitnessPairings : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] [Fact (ringChar F ≠ 2)] (_hq : Fintype.card F % 4 = 1),
    3 < ringChar F → ∀ w : F, ∀ hw : w ≠ 0, w ≠ 1 → 4 * w ≠ 1 →
      ∃ ι : PadicAlgCl 2 →+* ℂ, PairingsBelow ι w hw 2 1 2 1

theorem openWordCancellation_postWave64BWitnessPath_of_pairings (hp : WitnessPairings) :
    OpenWordCancellationOn (fun w => w = postWave64BWitnessPath) := by
  refine ⟨39000, 1, by norm_num, le_rfl, ?_⟩
  rintro _ rfl F _ _ _ hq hc
  have : Fact (ringChar F ≠ 2) := ⟨Basic.ringChar_ne_two_of_card_mod_four hq⟩
  have hn := cubic_norm hq (a := 2) (b := 1) rfl
  have hh := abs_trace_three_reflections_inv hq hn hn hn
  have h := abs_conicMass_le hq hn hn
  let f := AppendixASheaf.mellinKernel F hq 2 1
  have he : Real.sqrt (∑ w, conicMass f f w ^ 2) ≤ 5090 := by
    refine Real.sqrt_le_iff.mpr ⟨by norm_num, ?_⟩
    refine (Row5TwistedConicTripleClosurePush.energy hq _ (N := 5088) h ?_).trans (by norm_num)
    intro w hw h₁ he
    obtain ⟨ι, hs⟩ := hp F hq hc w hw h₁ he
    exact abs_conicMass_cubic_of_pairings hq ι rfl rfl hw h₁ he hs
  have hs : 1 ≤ Real.sqrt (Fintype.card F) := Real.one_le_sqrt.mpr (by linarith [five_le_card hq])
  have hb := hh.trans (show _ ≤ 31200 * Real.sqrt (Fintype.card F) by
    unfold f at he
    linarith only [hs, mul_le_mul_of_nonneg_left he (Real.sqrt_nonneg (Fintype.card F))])
  rw [openPathNormTrace, abs_div, abs_of_pos card_units_real_pos, one_pow, mul_one]
  simp only [evalOpenPath, evalOpenLetter, evalDetLetter,
    Matrix.mul_one, Row5TwoPermMellinClosurePush.perm_j, mellinOp_eq_convMat_mellinKernel,
    ← Matrix.mul_assoc]
  refine (div_le_div_of_nonneg_right hb card_units_real_pos.le).trans ?_
  rw [card_units_real hq, mul_div_assoc]
  exact (mul_le_mul_of_nonneg_left (sqrt_div_card_sub_one_le hq)
    (by norm_num : (0 : ℝ) ≤ 31200)).trans_eq (by ring)

/-- Includes all twenty-four mixed ordered pairs, with any first bidegree. -/
theorem mixed_triple (a b c d m n : ℕ)
    (h : (a + b = 2 ∧ c + d = 3) ∨ (a + b = 3 ∧ c + d = 2)) :
    IsQuadraticSideInvertedPair [.mellin m n, markStep permRr, .mellin a b,
      markStep permRr, .mellin c d, markStep (permRr * permRj)] :=
  quadraticSideTriple (by unfold HasQuadratic; omega) m n

section Residual

def IsPostWave65BResidualMellinOnlyPath (w : OpenPath) : Prop :=
  IsPostWave64BResidualMellinOnlyPath w ∧ ¬ IsQuadraticSideInvertedPair w

theorem mixed_triple_removed (a b c d m n : ℕ)
    (h : (a + b = 2 ∧ c + d = 3) ∨ (a + b = 3 ∧ c + d = 2)) :
    ¬ IsPostWave65BResidualMellinOnlyPath [.mellin m n, markStep permRr, .mellin a b,
      markStep permRr, .mellin c d, markStep (permRr * permRj)] :=
  fun hr => hr.2 (mixed_triple a b c d m n h)

theorem postWave65BResidual_iff {w : OpenPath} :
    IsPostWave65BResidualMellinOnlyPath w ↔
      Row5CombinedWave60ResidualPush.IsPostWave61CombinedResidualMellinOnlyPath w ∧
        ¬ IsQuadraticSideInvertedPair w := by
  rw [IsPostWave65BResidualMellinOnlyPath, postWave64BResidual_iff]
  refine ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, fun he => h.2 ?_⟩, h.2⟩⟩
  refine RotClosure.mono ?_ he
  rintro _ ⟨p, r, s, z, a, b, c, d, i, j, l, t, u, v, x, y, hw, hd, hr⟩
  exact ⟨p, r, s, z, a, b, c, d, i, j, l, t, u, v, x, y, hw, Or.inl hd.1, hr⟩

theorem openWordCancellationOn_mellinOnly_of_postWave65BResidual
    (hmarg : Mellin.MellinMarginalStmt)
    (hres : OpenWordCancellationOn IsPostWave65BResidualMellinOnlyPath) :
    MellinOnlyOpenWordCancellationStmt := by
  apply openWordCancellationOn_mellinOnly_of_postWave64BResidual hmarg
  refine (openWordCancellationOn_or openWordCancellationOn_quadraticSideInvertedPair
    hres).mono fun w hw => ?_
  exact (em (IsQuadraticSideInvertedPair w)).imp_right fun hn => ⟨hw, hn⟩

theorem cliqueBound_c68634297_of_marginal_and_postWave65BResidual
    (hmarg : Mellin.MellinMarginalStmt)
    (hres : OpenWordCancellationOn IsPostWave65BResidualMellinOnlyPath) :
    paleyCliqueConst ≤ ((Real.sqrt (4 * (35330 / 100000 : ℝ) / 3) : ℝ) : EReal) ∧
      Real.sqrt (4 * (35330 / 100000 : ℝ) / 3) < (68634297 / 100000000 : ℝ) :=
  cliqueBound_c68634297_of_mellinOnly_openWord
    (openWordCancellationOn_mellinOnly_of_postWave65BResidual hmarg hres)

theorem row6_of_marginal_modelEdge_and_postWave65BResidual
    (hmarg : Mellin.MellinMarginalStmt)
    (hedge : Row6AmalgArithmeticBridge.Row6ModelEdgeStmt)
    (hres : OpenWordCancellationOn IsPostWave65BResidualMellinOnlyPath) :
    paleyCliqueConst < ((68030 / 100000 : ℝ) : EReal) :=
  paleyCliqueConst_lt_68030_of_mellinOnly_openWord_and_modelEdge
    (openWordCancellationOn_mellinOnly_of_postWave65BResidual hmarg hres) hedge

theorem postWave65BResidual_frozen_statement (hmarg : Mellin.MellinMarginalStmt)
    (hres : OpenWordCancellationOn IsPostWave65BResidualMellinOnlyPath) :
    frozenStatement (cliqueBound_c68634297_of_marginal_and_postWave65BResidual hmarg hres) =
    (paleyCliqueConst ≤ ((Real.sqrt (4 * (35330 / 100000 : ℝ) / 3) : ℝ) : EReal) ∧
      Real.sqrt (4 * (35330 / 100000 : ℝ) / 3) < (68634297 / 100000000 : ℝ)) := rfl

theorem postWave65BResidual_row6_frozen_statement (hmarg : Mellin.MellinMarginalStmt)
    (hedge : Row6AmalgArithmeticBridge.Row6ModelEdgeStmt)
    (hres : OpenWordCancellationOn IsPostWave65BResidualMellinOnlyPath) :
    frozenStatement (row6_of_marginal_modelEdge_and_postWave65BResidual hmarg hedge hres) =
      (paleyCliqueConst < ((68030 / 100000 : ℝ) : EReal)) := rfl

end Residual

/-- The mixed result leaves the first all-cubic case open. -/
abbrev postWave65BWitnessPath : OpenPath := postWave64BWitnessPath

theorem postWave65BWitnessPath_survives :
    IsMellinOnlyPath postWave65BWitnessPath ∧ AdmissibleOpenPath postWave65BWitnessPath ∧
      IsPostWave65BResidualMellinOnlyPath postWave65BWitnessPath := by
  obtain ⟨hm, ha, hw⟩ := postWave64BWitnessPath_survives
  refine ⟨hm, ha, hw, ?_⟩
  rintro ⟨x, y, h, p, r, s, z, a, b, c, d, i, j, l, t, u, v, g, f, eq, hd, _⟩
  change postWave64BWitnessPath = _ at h
  have hm : OpenLetter.mellin a b ∈ postWave64BWitnessPath ∧
      OpenLetter.mellin c d ∈ postWave64BWitnessPath := by
    rw [h, List.mem_append, List.mem_append, or_comm, ← List.mem_append, eq]
    constructor
    · simp
    rw [or_comm, ← List.mem_append, eq]
    simp
  simp [postWave64BWitnessPath] at hm
  omega

end Paley.Arithmetic.Row5CubicMellinConicClosurePush
