/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.Row5ConicPullbackIrreducibility
public import Paley.Arithmetic.Row5CombinedWave60Residual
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
# Twisted quadratic blocks on an inverted reflection triple

On the conic, $uv=wt^2$. A simultaneous twist is constant on each nonzero fiber.
For a single twist we keep the boundary calculation on the untwisted side.
The other side can be any of the three degree-two convolutions.
Its rank follows from the stalk Euler characteristic, even for bidegree $(1,1)$.

Reversing and inverting the two coordinates allows either block to supply the boundary
argument. This covers eight of the nine ordered quadratic pairs. In the remaining case
both blocks have bidegree $(1,1)$, so neither supplies the boundary calculation here.
-/

noncomputable section

namespace Paley.Arithmetic.Row5TwistedConicTripleClosurePush

open Row5ConicPullbackIrreducibilityPush
open Row5WitnessConicClosurePush Row5ThreeMellinClosurePush Row5MaskedInverseArbitraryClosurePush
open Finset Row5KloostermanHyperbolaClosurePush Row5SalieMaskedHyperbolaClosurePush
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

private lemma degrees {m n : ℕ} (h : m + n = 2) :
    (m = 2 ∧ n = 0) ∨ (m = 1 ∧ n = 1) ∨ (m = 0 ∧ n = 2) := by omega

section Signs

open MellinMultConv
variable [DecidableEq K]

private def tag {T : Type} [CommRing T] (n : ℕ) (x y : T) :=
  if n = 0 then 1 else if n = 1 then y else x * y

private def signedBlockPoly {T : Type} [CommRing T] (n : ℕ) (a b x y z : T) :=
  tag n x (a * b * x) * blockPoly a b x y z

private def signedBlockSum (n e : ℕ) (a b : K) :=
  ∑ x : K, ∑ y : K, ∑ z : K, quadraticChar K (signedBlockPoly n a b x y z) ^ e

private def signedInteger (n : ℕ) (u : Kˣ) :=
  ∑ x : Kˣ, quadraticChar K (tag n x.val (u * x⁻¹).val) *
    (legRow 1 x * legRow 1 (u * x⁻¹))

private lemma tag_eq (n : ℕ) (u x : Kˣ) (b : K) (hb : b ≠ 0) :
    quadraticChar K (tag n x.val (u.val * b * b * x.val)) =
      quadraticChar K (tag n x.val (u * x⁻¹).val) := by
  have h : u.val * b * b * x.val = (b * x.val) ^ 2 * (u * x⁻¹).val := by
    rw [Units.val_mul, Units.val_inv_eq_inv_val]
    field_simp
  unfold tag
  rw [h]
  split_ifs <;> simp only [map_mul, quadraticChar_sq_one' (mul_ne_zero hb x.ne_zero), one_mul]

private lemma signed_units (n : ℕ) (u : Kˣ) (b : K) (hb : b ≠ 0) :
    signedBlockSum n 1 (u.val * b) b = signedInteger n u := by
  let F := fun x : K => ∑ y : K, ∑ z : K,
    quadraticChar K (signedBlockPoly n (u.val * b) b x y z) ^ 1
  have h₀ : F 0 = 0 := by simp [F, signedBlockPoly, blockPoly]
  have hs : ∑ x : Kˣ, F x.val = ∑ x, F x := by
    refine Fintype.sum_of_injective Units.val Units.val_injective _ _ (fun x hx => ?_)
      fun _ => rfl
    by_cases hx' : x = 0
    · exact hx' ▸ h₀
    exact (hx ⟨Units.mk0 x hx', rfl⟩).elim
  change ∑ x, F x = _
  rw [← hs, signedInteger]
  refine sum_congr rfl fun x _ => ?_
  unfold legRow
  rw [sum_mul_sum, mul_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun z _ => ?_
  have hz : legPoly (u.val * b) (b * x.val) z =
      (b * x.val) ^ 2 * legPoly (u * x⁻¹).val 1 z := by
    rw [Units.val_mul, Units.val_inv_eq_inv_val]
    unfold legPoly
    field_simp
  rw [signedBlockPoly, map_mul, tag_eq n u x b hb, blockPoly, hz, map_mul, map_mul,
    quadraticChar_sq_one' x.ne_zero, one_mul, map_mul _ ((b * x.val) ^ 2),
    quadraticChar_sq_one' (mul_ne_zero hb x.ne_zero), one_mul, pow_one, pow_one, pow_one]

private lemma signed_square (n : ℕ) (a b : K) (ha : a ≠ 0) (hb : b ≠ 0) :
    signedBlockSum n 2 a b = intBlock 2 a b := by
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => sum_congr rfl fun z _ => ?_
  by_cases hx : x = 0
  · simp [hx, signedBlockPoly, blockPoly]
  have ht : tag n x (a * b * x) ≠ 0 := by
    unfold tag
    split_ifs <;> simp [ha, hb, hx]
  rw [signedBlockPoly, map_mul, mul_pow, quadraticChar_sq_one ht, one_mul]

private lemma kernel_signed (hq : Fintype.card K % 4 = 1) {m n : ℕ} (h : m + n = 2)
    (x : Kˣ) (hx : x ≠ 1) :
    AppendixASheaf.mellinKernel K hq m n x =
      (signedInteger n x : ℝ) / (Fintype.card K : ℝ) ^ 2 := by
  rcases degrees h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals
    simp only [(quadratic_kernels hq).1, (quadratic_kernels hq).2.1,
      (quadratic_kernels hq).2.2, Pi.sub_apply, unitDelta, hx, ↓reduceIte, sub_zero,
      signedInteger, Int.cast_sum, sum_div, mconv]
    refine sum_congr rfl fun s _ => ?_
    norm_num [quadKer, legendreKer, LegendreSecondMoment.legendreTraceSum, tag,
      legRow, legPoly, map_mul, ← mul_sum]
    ring

end Signs

/-! The extra factor in the polynomial has no zeros on the old support.
Subtracting the two interpolations therefore leaves the virtual rank unchanged. -/

section Interpolation

open NecklaceSealing MellinModTwoEuler FiniteField MvPolynomial
attribute [local instance] extensionFintype extensionDecidableEq

local notation "E" => PadicAlgCl 2
local notation "L" n:max => galoisExtension K n

variable (d : ℕ) [DecidableEq K]

private def signedSum (e : ℕ) (w : K) :=
  ∑ t ∈ interior w, signedBlockSum d e (w * t ^ 2) (conicV w t) * intBlock e (conicV w t) 1

private lemma support_same {w : K} (hw : w ≠ 0) : signedSum d 2 w = rawSum 2 w := by
  refine sum_congr rfl fun t ht => ?_
  obtain ⟨ht, hv⟩ := (mem_filter.mp (mem_filter.mp ht).1).2
  rw [signed_square d _ _ (mul_ne_zero hw (pow_ne_zero 2 ht)) hv]

private def signedPoly {T : Type} [CommRing T] (w : T) (a : Fin 7 → T) :=
  margin w (a 0) ^ 2 *
    (signedBlockPoly d (w * a 0 ^ 2) (conicV w (a 0)) (a 1) (a 2) (a 3) *
      blockPoly (conicV w (a 0)) 1 (a 4) (a 5) (a 6))

private theorem sum_signedPoly (w : K) (e : ℕ) (he : e ≠ 0) :
    (∑ a : Fin 7 → K, quadraticChar K (signedPoly d w a) ^ e) = signedSum d e w := by
  rw [Row5WitnessConicClosurePush.sum_cons, signedSum]
  have H : interior w = univ.filter fun t => t ∈ interior w := by simp
  conv_rhs => rw [H, sum_filter]
  refine sum_congr rfl fun t _ => ?_
  simp only [Row5WitnessConicClosurePush.mem_interior]
  split
  · rename_i ht
    simp only [Row5WitnessConicClosurePush.sum_cons, Fintype.sum_unique, intBlock,
      signedBlockSum, sum_mul]
    simp only [mul_sum]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => sum_congr rfl fun z _ =>
      sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun c _ => ?_
    change quadraticChar K (margin w t ^ 2 * (signedBlockPoly d (w * t ^ 2) (conicV w t) x y z *
      blockPoly (conicV w t) 1 a b c)) ^ e = _
    rw [map_mul, quadraticChar_sq_one' ht, one_mul, map_mul, mul_pow]
  rename_i ht
  have hz := not_not.mp ht
  apply sum_eq_zero
  intro a _
  simp [signedPoly, hz, he]

private theorem signed_interp {K : Type} [Field K] [Finite K]
    (w : K) (hw : w ≠ 0) [Fact (ringChar K ≠ 2)] :
    Vanishes (fun n => (signedSum d 1 (algebraMap K (galoisExtension K n) w) : E) -
      (rawSum 2 (algebraMap K (galoisExtension K n) w) : E)) := by
  let P : MvPolynomial (Fin 7) K := signedPoly d (C w) X
  refine (affine_sign P).congr ?_
  intro n _
  have h (a : Fin 7 → galoisExtension K n) : aeval a P =
      signedPoly d (algebraMap K (galoisExtension K n) w) a := by
    simp only [P, signedPoly, signedBlockPoly, margin,
      conicV, blockPoly, legPoly, map_mul, map_add, map_sub,
      map_pow, map_one, map_ofNat, aeval_X, aeval_C]
    unfold tag
    split_ifs <;> simp only [map_one, map_mul, aeval_X, aeval_C, map_pow, map_sub,
      map_add, map_ofNat]
  rw [← support_same d ((map_ne_zero (algebraMap K (galoisExtension K n))).mpr hw),
    ← sum_signedPoly d _ 1 one_ne_zero, ← sum_signedPoly d _ 2 (by decide)]
  simp only [h, pow_one, Int.cast_sum, Int.cast_pow, sum_sub_distrib]

private theorem signed_one (hk : ringChar K ≠ 2) (w : K) :
    signedSum d 1 (algebraMap K (L 1) w) = signedSum d 1 w := by
  let φ := algebraMap K (L 1)
  have hb : Function.Bijective φ := Algebra.finrank_eq_one_iff_bijective_algebraMap.mp
    (finrank_galoisExtension K 1 one_ne_zero)
  rw [← sum_signedPoly d _ 1 one_ne_zero,
    ← sum_signedPoly d _ 1 one_ne_zero]
  symm
  refine Fintype.sum_equiv (Equiv.arrowCongr (Equiv.refl (Fin 7)) (Equiv.ofBijective φ hb))
    _ _ fun a => ?_
  have e : signedPoly d (φ w) (fun i => φ (a i)) = φ (signedPoly d w a) := by
    simp only [signedPoly, signedBlockPoly, margin,
      blockPoly, legPoly, conicV, map_one, map_mul,
      map_ofNat, map_sub, map_add, map_pow]
    unfold tag
    split_ifs <;> simp only [map_one, map_mul, map_pow, map_sub, map_add, map_ofNat]
  change _ = quadraticChar (L 1) (signedPoly d (φ w) (fun i => φ (a i))) ^ 1
  rw [e, FourierGeom.quadratic_scalar hk, finrank_galoisExtension _ _ one_ne_zero, pow_one, pow_one]

private lemma signed_series {K : Type} [Field K] [Finite K]
    (hk : ringChar K ≠ 2) {w : K} (hw : w ≠ 0)
    (h₁ : w ≠ 1) (he : 4 * w ≠ 1) :
    ∃ f : ℕ → E, Series ⊤ f ∧ f 0 = -256 ∧
      ∀ n, n ≠ 0 → f n = (signedSum d 1 (algebraMap K (galoisExtension K n) w) : E) := by
  classical
  let := Fintype.ofFinite K
  have : Fact (ringChar K ≠ 2) := ⟨hk⟩
  obtain ⟨g, hg, hg₀, -, hg'⟩ := interpolation_data hk hw h₁ he
  obtain ⟨f, hf, hf₀, hf'⟩ := (signed_interp d w hw).sub (interpolation w)
  refine ⟨_, hf.add hg, by rw [hf₀, hg₀, zero_add], fun n hn => ?_⟩
  rw [hf' n hn, hg' n hn]
  ring

end Interpolation

section Geometry

open AlgebraicGeometry CategoryTheory Limits WeilSheaf FiniteField QuadraticKummer
open MellinMultConv MellinModTwoEuler NecklaceSealing WeilQuadraticPolyBound Polynomial
open MellinSheaf LegendreSymPower

attribute [local instance] gm_dense torus_smooth extensionFintype extensionDecidableEq
variable [Fact (ringChar K ≠ 2)] (ι : PadicAlgCl 2 →+* ℂ)
local notation "E" => PadicAlgCl 2
local notation "pt" k:max => Spec (CommRingCat.of k)
local notation "q" => Fintype.card K
local notation "L" n:max => galoisExtension K n
local notation "G" => gmScheme K
local notation "π₀" => G ↘ pt K
local notation "one₀" => finitePointOfFieldPoint (gmBasePoint K 1)

section Rank
attribute [local instance 1100] CategoryTheory.instOverClass

variable {m n : ℕ}
local notation "Raw" => rawProduct K ι m n 0
local notation "H" i:max => Functor.obj (WeilComplex.homologySheaf i) Raw
local notation "rk" i:max x:max =>
  Module.finrank E (FrobeniusModule.carrier (WeilSheaf.stalk (H i) x))

private lemma quad_vanish (hq : q % 4 = 1) (h : m + n = 2)
    (i : ℤ) (hi : i ≠ 1) (hi' : i ≠ 2) : IsZero (H i) := by
  apply Row5ThreeMellinClosurePush.vanish ι 0 hq m n i <;> simp [h, hi, hi']

private lemma quad_trace (hq : q % 4 = 1) (h : m + n = 2)
    (r : ℕ) (y : (π₀).fieldPoints (L r)) :
    (Raw).traceFunction r y = (H 2).traceFunction r y - (H 1).traceFunction r y := by
  have hs (i : ℤ) (hi : i ∉ ({1, 2} : Finset ℤ)) : IsZero (H i) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
    exact quad_vanish ι hq h i hi.1 hi.2
  rw [WeilComplex.traceFunction_eq_sum _ _ hs]
  norm_num [show (2 : ℤ).negOnePow = 1 by decide, sub_eq_neg_add]

private lemma quad_euler (hq : q % 4 = 1) (hdeg : m + n = 2)
    (y : (G).finitePoints) (hy : y ≠ one₀) :
    (rk 2 y : ℤ) - rk 1 y = -8 := by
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
  have h := ((s 2).add ((s 1).scale (-1))).dilate 2 |>.eq_zero (ht.dilate 2) <| by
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
    rw [← hp, extFn, quad_trace ι hq hdeg, WeilSheaf.traceFunction_eq_trace,
      WeilSheaf.traceFunction_eq_trace, hv, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hd),
      neg_one_mul, sub_eq_add_neg]
  rw [mul_zero, h₀, stalkEulerAt_rawProduct_of_ne_one ι m n 0 hx', pow_zero, pow_zero,
    LinearMap.trace_one, LinearMap.trace_one, neg_one_mul, ← sub_eq_add_neg] at h
  rw [← Nat.cast_add (R := ℤ) m n, hdeg] at h
  norm_num [hdeg] at h
  exact_mod_cast h

/-- All three degree-two convolutions are concentrated in degree one off the identity. -/
theorem quadratic_stalk_off_one (hq : q % 4 = 1) (h : m + n = 2)
    (y : (G).finitePoints) (hy : y ≠ one₀) :
    rk 1 y = 8 ∧ ∀ i : ℤ, i ≠ 1 → Subsingleton (((H i).stalk y).carrier) := by
  have he := quad_euler ι hq h y hy
  have hb : rk 1 y ≤ 8 := by
    have h' := rankBoundAt ι 0 hq m n y
    rw [h] at h'
    norm_num at h'
    exact h'
  refine ⟨by omega, fun i hi => ?_⟩
  by_cases ht : i = 2
  · subst i
    exact Module.finrank_zero_iff.mp (by omega : rk 2 y = 0)
  exact subsingleton_stalk_of_isZero (quad_vanish ι hq h i hi ht) _

private lemma quad_integer (hq : q % 4 = 1) (h : m + n = 2) {r : ℕ} (hr : r ≠ 0)
    (y : (L r)ˣ) :
    ι ((Raw).traceFunction r (gmPoint K r y)) =
      (((signedInteger n y : ℝ) / (Fintype.card (L r) : ℝ) ^ 2 : ℝ) : ℂ) := by
  have : Fact (ringChar (L r) ≠ 2) :=
    ⟨Basic.ringChar_ne_two_of_card_mod_four (normLift_card hq hr)⟩
  change ι (extFn (Raw) r y) = _
  rw [raw_extension ι hr, legendreSign_eq_one (.inr (by rw [h]; decide)), one_mul]
  let A := legendreKernel (L r) 2 ι
  have he (B C : Kernel (L r) 2) :
      MellinMultConv.trace ι (multConv B (multConv C (unitComplex (L r) 2))) y =
      ∑ x, MellinMultConv.trace ι B.extend x * MellinMultConv.trace ι C.extend (y * x⁻¹) := by
    rw [trace_multConv, trace_multConv, trace_unitComplex, conv_delta, MellinMultConv.conv]
  rw [Complex.ofReal_div, Complex.ofReal_intCast, Complex.ofReal_pow, Complex.ofReal_natCast,
    signedInteger, Int.cast_sum, Finset.sum_div]
  rcases degrees h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · refine (he A A).trans ?_
    refine sum_congr rfl fun x _ => ?_
    norm_num [A, trace_legendreKernel, MellinMultConv.cubic, MulChar.ringHomComp_apply, eq_intCast,
      legRow, legPoly, tag, map_mul, ← mul_sum]
    ring
  · refine (he A (quadTwist A)).trans ?_
    refine sum_congr rfl fun x _ => ?_
    norm_num [A, trace_quadTwist, trace_legendreKernel, MellinMultConv.cubic,
      MulChar.ringHomComp_apply, eq_intCast, legRow, legPoly, tag, map_mul, ← mul_sum]
    ring
  refine (he (quadTwist A) (quadTwist A)).trans ?_
  refine sum_congr rfl fun x _ => ?_
  norm_num [A, trace_quadTwist, trace_legendreKernel, MellinMultConv.cubic,
    MulChar.ringHomComp_apply, eq_intCast, legRow, legPoly, tag, map_mul, ← mul_sum]
  ring

private lemma quad_value (hq : q % 4 = 1) (h : m + n = 2) {r : ℕ} (hr : r ≠ 0)
    (x : (π₀).fieldPoints (L r)) (hx : gmPointsEquiv K (L r) x ≠ 1) :
    (H 1).traceFunction r x * (Fintype.card (L r) : E) ^ 2 =
      -(signedInteger n (gmPointsEquiv K (L r) x) : E) := by
  let u := gmPointsEquiv K (L r) x
  have hv := quad_integer ι hq h hr u
  have hy := point_ne_one hr u hx
  have := (quadratic_stalk_off_one ι hq h _ hy).2 2 (by decide)
  have ht : (Raw).traceFunction r (gmPoint K r u) = -(H 1).traceFunction r (gmPoint K r u) := by
    rw [quad_trace ι hq h, WeilSheaf.traceFunction_eq_trace,
      LinearMap.trace_eq_zero_of_subsingleton,
      zero_sub]
  rw [ht, map_neg, Complex.ofReal_div, Complex.ofReal_intCast, Complex.ofReal_pow,
    Complex.ofReal_natCast, eq_div_iff (by positivity)] at hv
  have eq : gmPoint K r u = x := Equiv.symm_apply_apply _ _
  rw [eq] at hv
  apply ι.injective
  rw [map_mul, map_pow, map_natCast, map_neg, map_intCast]
  rw [neg_mul] at hv
  rw [← hv, neg_neg]

end Rank

local notation "idPt" => finitePointOfFieldPoint (gmBasePoint K 1)
section Conic

variable (w : K)
local notation "W" => polyOpen (chartP w)
local notation "D" => polyOpen (curveP w)
local notation "U" => Scheme.Opens.toScheme (D)
local notation "Z" => Scheme.Opens.toScheme (W)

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
private lemma compare_distinct (hd : Dense (Set.range j.base))
    (s t : Z₀ ⟶ G) [s.IsOver (pt K)] [t.IsOver (pt K)] [Etale s]
    (a b : X₀ ⟶ G) [a.IsOver (pt K)] [b.IsOver (pt K)]
    (hu : j ≫ t = k ≫ a) (hv : j ≫ s = k ≫ b)
    (off : ∀ z, imagePt t z ≠ idPt) (x : Z₀.finitePoints)
    (hx : imagePt s x = idPt) (hx₁ : (Z₀ ↘ pt K).degreeOver x.val = 1)
    (hx' : x.val ∉ Set.range j.base)
    (P M : WeilSheaf K 2 G)
    (ht : P.IsMixedOfWeightsAtMost ι (-1)) (hp : Clean P) (hm₀ : Clean M)
    (hr : ∀ x, x ≠ idPt → P.finrankStalk x = 8)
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
  have hl := lisse_generic P hp hr t off
  exact no_pairing ι j k M hm₀ hm₃ hd s x hx hx₁ hx' hl (ht.hasWeightsAtMost.upperStar t)
    ha hf (ht.hasWeightsAtMost.upperStar a) hb e u hc f hn y hfil

end Comparison

open Classical in
private lemma distinct_no_pairing [IrreducibleSpace (U ↘ pt K).geometricFiber]
    (hw : w ≠ 0) (he : 4 * w ≠ 1) (P M : WeilSheaf K 2 G)
    (ht : P.IsMixedOfWeightsAtMost ι (-1)) (hp : Clean P) (hm₀ : Clean M)
    (hr : ∀ x, x ≠ idPt → P.finrankStalk x = 8)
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
  exact compare_distinct ι j k hd (Vmap w) (Umap w hw) (curveU w hw) (curveV w) hu hv
    (Umap_off w hw) x hx hx₁ hx' P M ht hp hm₀ hr hm₃ ea eb hb ha hf hc f hn
    ⟨y, hy⟩ (hfil V inf_le_left) rfl er es

variable {m n : ℕ}

private def quadSheaf (m n : ℕ) :=
  (WeilComplex.homologySheaf 1).obj (rawProduct K ι m n 0)

private def quadLeft (m n : ℕ) (hw : w ≠ 0) :=
  (upperStar (curveU w hw)).obj (quadSheaf (K := K) ι m n)

private def quadTensor (m n : ℕ) (hw : w ≠ 0) (hl : (quadLeft ι w m n hw).IsLisse) :=
  (quadLeft ι w m n hw).tensorObj (rightFactor w ι) hl

private lemma quad_clean (hq : q % 4 = 1) (h : m + n = 2) :
    Clean (quadSheaf (K := K) ι m n) := by
  have ht := (rawProduct_lower_and_compact ι hq m n 0).1.2
  rw [h] at ht
  exact ht

private lemma quad_mixed (h : m + n = 2) :
    (quadSheaf (K := K) ι m n).IsMixedOfWeightsAtMost ι (-1) := by
  have ht := mixed_rawProduct (K := K) ι m n 0 1
  rcases degrees h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num at ht <;> exact ht

private lemma quad_rank (hq : q % 4 = 1) (h : m + n = 2)
    (x : (G).finitePoints) (hx : x ≠ idPt) :
    (quadSheaf (K := K) ι m n).finrankStalk x = 8 :=
  (quadratic_stalk_off_one ι hq h x hx).1

private lemma quad_lisse (hq : q % 4 = 1) (h : m + n = 2) (hw : w ≠ 0) :
    (quadLeft ι w m n hw).IsLisse := by
  unfold quadLeft
  refine lisse_functor _ (quad_clean ι hq h) (quad_rank ι hq h)
    (curveU w hw) (fun y => (avoids_one w hw y).1) _ ?_
  rfl

private lemma no_quad_map (hdeg : m + n = 2) (i : E →+* ℂ)
    [IrreducibleSpace (U ↘ pt K).geometricFiber]
    (hw : w ≠ 0) (he : 4 * w ≠ 1) (hq : q % 4 = 1)
    (ha : (quadLeft i w m n hw).IsLisse) (hf : (rightFactor w i).IsLisse)
    {c : Eˣ} (h : (Nat.card K : ℝ) ^ ((-3 : ℝ) / 2) < ‖i c‖)
    (f : rightFactor w i ⟶ ((quadLeft i w m n hw).dual ha).constantTwist c)
    (hn : f ≠ 0) : False := by
  have ht : (squareSheaf K i).IsMixedOfWeightsAtMost i (-1) := by
    have h' := mixed_rawProduct (K := K) i 2 0 0 1
    norm_num at h'
    exact h'
  have hm : (rightFactor w i).IsMixedOfWeightsAtMost i (-1) := by
    unfold rightFactor
    refine mixed_pull i (curveV w) _ ht ?_
    rfl
  have ea : ∃ R : WeilSheaf K 2 G ⥤ WeilSheaf K 2 U,
      R.obj (quadSheaf (K := K) i m n) = quadLeft i w m n hw ∧ upperStar (curveU w hw) = R := by
    unfold quadLeft
    refine pull_eq _ _ ?_
    rfl
  obtain ⟨R, ea, er⟩ := ea
  have eb : ∃ S : WeilSheaf K 2 G ⥤ WeilSheaf K 2 U,
      S.obj (squareSheaf K i) = rightFactor w i ∧ upperStar (curveV w) = S := by
    unfold rightFactor
    refine pull_eq _ _ ?_
    rfl
  obtain ⟨S, eb, es⟩ := eb
  exact distinct_no_pairing i w hw he _ (squareSheaf K i) (quad_mixed i hdeg)
    (quad_clean i hq hdeg) (square_clean i hq) (quad_rank i hq hdeg)
    (convSquare_id_weight_negFour_ge_three i hq)
    ea eb er es hm
    (right_counts i hq w hw) ha hf h f hn

/-- The coinvariant bound of weight $-3$ gives weight at most $-1$ after the Tate twist. -/
private lemma quad_weight (hdeg : m + n = 2) (hq : q % 4 = 1) (hw : w ≠ 0) (he : 4 * w ≠ 1)
    (ha : (quadLeft ι w m n hw).IsLisse) :
    ((quadTensor ι w m n hw ha).compactlySupportedCohomology 2).HasWeightsAtMost ι (Nat.card K)
      (-1) := by
  have hf := (pullbacks_lisse ι w hq hw).2
  have := nonempty_polyOpen _ (curveP_ne w (Ring.two_ne_zero Fact.out))
  have : GeometricallyIrreducible (U ↘ pt K) :=
    GeometricallyIrreducible.comp_of_isOpenImmersion (D).ι (affineLine K ↘ pt K)
  have := Scheme.Hom.irreducibleSpace_geometricFiber (U ↘ pt K)
  let F := quadTensor ι w m n hw ha
  have hl : F.IsLisse := ha.tensorObj hf
  have hg : (F.geometricCoinvariants hl).HasWeightsAtMost ι (Nat.card K) (-3) := by
    intro b hb
    by_contra! h
    obtain ⟨c, rfl, f, hn⟩ := pairing_of_eigen _ _ ha hf b hb
    exact no_quad_map w hdeg ι hw he hq ha hf h f hn
  obtain ⟨e⟩ := F.nonempty_equiv_compactlySupportedCohomology_two hl
  apply FrobeniusModule.HasWeightsAtMost.of_equiv e
  convert hg.tateTwist Nat.card_pos (-1) using 1
  norm_num

open TameCurveBound

local notation "B" => Spec (CommRingCat.of K)

private lemma tensor_mixed (h : m + n = 2) (hw : w ≠ 0)
    (hl : (quadLeft ι w m n hw).IsLisse) :
    (quadTensor ι w m n hw hl).IsMixedOfWeightsAtMost ι (-2) := by
  rw [show (-2 : ℝ) = -1 + -1 by norm_num]
  have ha : (quadLeft ι w m n hw).IsMixedOfWeightsAtMost ι (-1) := by
    unfold quadLeft
    refine mixed_pull ι (curveU w hw) _ (quad_mixed ι h) ?_
    rfl
  have hb : (rightFactor w ι).IsMixedOfWeightsAtMost ι (-1) := by
    have ht : (squareSheaf K ι).IsMixedOfWeightsAtMost ι (-1) := quad_mixed ι (m := 2) (n := 0) rfl
    unfold rightFactor
    refine mixed_pull ι (curveV w) _ ht ?_
    rfl
  exact ha.tensorObj hl hb

/-- On the open curve each factor is the negative of its integer sum divided by $q^2$. -/
private lemma tensor_trace (hd : m + n = 2) (hw : w ≠ 0)
    (hl : (quadLeft ι w m n hw).IsLisse)
    (hq : Fintype.card K % 4 = 1) {r : ℕ} (hn : r ≠ 0) :
    altTrace (quadTensor ι w m n hw hl) r * ((Nat.card K : E) ^ r) ^ 4 =
      (signedSum n 1 (algebraMap K (L r) w) : E) := by
  classical
  let e := polyOpenPointsEquiv (curveP w) (L r)
  let a := algebraMap K (L r) w
  have hc : (Nat.card K : E) ^ r = Fintype.card (L r) := by
    rw [← Nat.card_eq_fintype_card, nat_card_galoisExtension K r hn, Nat.cast_pow]
  rw [hc, altTrace_pos _ hn, ← finsum_comp_equiv e.symm, finsum_eq_sum_of_fintype,
    sum_mul]
  change _ = (signedSum n 1 a : E)
  rw [signedSum, Int.cast_sum]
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
  have h₂ := square_value ι hq hn ((curveV w).mapFieldPoints _ x) (by rwa [ev])
  rw [eu] at h₁
  rw [ev] at h₂
  have h₃ : intBlock 1 v.val 1 = convSquareInteger v := by
    simpa using intBlock_one v 1 one_ne_zero
  change (quadTensor ι w m n hw hl).traceFunction r x * _ =
    ((signedBlockSum n 1 (a * t.val ^ 2) (conicV a t.val) * intBlock 1 (conicV a t.val) 1 : ℤ) : E)
  rw [quadTensor, traceFunction_tensorObj, quadLeft, quadSheaf, rightFactor,
    traceFunction_upperStar, traceFunction_upperStar,
    ← hv, ← hu₂, signed_units n u _ v.ne_zero, h₃, Int.cast_mul,
    ← neg_mul_neg (signedInteger n u : E), ← h₁, ← h₂]
  ring

open PreGaloisCategory Scheme.FiniteEtale

/-- Top cohomology is a quotient of an eight by eight tensor product, up to twist. -/
private lemma tensor_rank (hd : m + n = 2) (hw : w ≠ 0)
    (hl : (quadLeft ι w m n hw).IsLisse)
    (hr : (rightFactor w ι).IsLisse) (hq : Fintype.card K % 4 = 1) :
    Module.finrank E ((quadTensor ι w m n hw hl).compactlySupportedCohomology 2).carrier ≤ 64 := by
  have := geometricallyConnected_polyOpen _ (curveP_ne w (Ring.two_ne_zero Fact.out))
  have := nonempty_polyOpen _ (curveP_ne w (Ring.two_ne_zero Fact.out))
  have : IsCurve (U ↘ B) :=
    { krullDim_le_one := by
        exact_mod_cast topologicalKrullDim_le_of_smoothOfRelativeDimension (U ↘ B) 1 }
  obtain ⟨s⟩ := (U ↘ B).nonempty_algebraicClosure_point
  obtain ⟨G₁, _, _⟩ := exists_isFundamentalGroup s
  let W₁ := WeilGroup.ofFundamentalGroup (U ↘ B) s G₁
  obtain ⟨e, hs, ht⟩ := W₁.exists_equivalence_isLisse_compactlySupportedCohomology_two 2
  let F := quadTensor ι w m n hw hl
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
  unfold F quadTensor
  rw [KatzMC.finrank_stalk_tensorObj, quadLeft, rightFactor, finrank_stalk_upperStar,
    finrank_stalk_upperStar]
  exact Nat.mul_le_mul ((quad_rank ι hq hd _ (avoids_one w hw x).1).le)
    ((square_rank ι hq _ (avoids_one w hw x).2).le)

private lemma tensor_expansion (hd : m + n = 2) (hw : w ≠ 0)
    (hl : (quadLeft ι w m n hw).IsLisse)
    (hr : (rightFactor w ι).IsLisse) (hq : Fintype.card K % 4 = 1) {r : ℕ} (hn : r ≠ 0) :
    let H := fun i => ((quadTensor ι w m n hw hl).compactlySupportedCohomology i).tateTwist
      (Nat.card K) (-4)
    (signedSum n 1 (algebraMap K (L r) w) : E) = LinearMap.trace E _ ((H 2).frobeniusEnd ^ r) -
      LinearMap.trace E _ ((H 1).frobeniusEnd ^ r) := by
  intro H
  have := geometricallyConnected_polyOpen _ (curveP_ne w (Ring.two_ne_zero Fact.out))
  have ht : (quadTensor ι w m n hw hl).IsLisse := hl.tensorObj hr
  rw [← tensor_trace ι w hd hw hl hq hn, altTrace,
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
  have := (quadTensor ι w m n hw hl).subsingleton_compactlySupportedCohomology_of_notMem ht hn
  exact hi (by simp only [LinearMap.trace_eq_zero_of_subsingleton, smul_zero])

private lemma signed_model (hd : m + n = 2) (hw : w ≠ 0) (he : 4 * w ≠ 1)
    (hq : q % 4 = 1) :
    ∃ (i : E →+* ℂ) (A T : FrobeniusModule.{1} E),
      A.HasWeightsAtMost i (Nat.card K) 7 ∧ T.HasWeightsAtMost i (Nat.card K) 7 ∧
      Module.finrank E T.carrier ≤ 64 ∧
      ∀ r : ℕ, r ≠ 0 → (signedSum n 1 (algebraMap K (L r) w) : E) =
        LinearMap.trace E _ (T.frobeniusEnd ^ r) - LinearMap.trace E _ (A.frobeniusEnd ^ r) := by
  obtain ⟨j⟩ := PadicAlgCl.nonempty_ringHom_complex 2
  have hl := quad_lisse j w hq hd hw
  have hr := (pullbacks_lisse j w hq hw).2
  have ht := quad_weight j w hd hq hw he hl
  let H := fun i => (quadTensor j w m n hw hl).compactlySupportedCohomology i
  have hm := (WeilComplex.isMixedOfWeightsAtMost_toComplex_iff _).mpr
    (tensor_mixed j w hd hw hl)
  have h₁ : (H 1).HasWeightsAtMost j (Nat.card K) (-1) := by
    have h := hm.hasWeightsAtMostOver_compactlySupportedCohomology 1
    norm_num at h
    exact h
  refine ⟨j, (H 1).tateTwist (Nat.card K) (-4), (H 2).tateTwist (Nat.card K) (-4), ?_, ?_,
    tensor_rank j w hd hw hl hr hq, fun _ hn =>
      tensor_expansion j w hd hw hl hr hq hn⟩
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

private lemma abs_signed (hq : Fintype.card K % 4 = 1) (hdeg : m + n = 2)
    {w : K} (hw : w ≠ 0) (h₁ : w ≠ 1) (he : 4 * w ≠ 1) :
    |(signedSum n 1 w : ℝ)| ≤ 384 * q ^ 3 * Real.sqrt q := by
  have hk := Basic.ringChar_ne_two_of_card_mod_four hq
  have : Fact (ringChar K ≠ 2) := ⟨hk⟩
  obtain ⟨ι, A, B, ha, hb, hr, h⟩ := signed_model w hdeg hw he hq
  obtain ⟨f, hf, h₀, hh⟩ := signed_series n hk hw h₁ he
  have ht (M : FrobeniusModule.{1} E) := Series.trace M (R := ⊤) (fun _ _ => trivial)
  have eq := hf.eq_zero ((ht B).sub (ht A)) (fun n hn => (hh n hn).trans (h n hn))
  simp only [h₀, pow_zero, Module.End.one_eq_id, LinearMap.trace_id] at eq
  have heq : (Module.finrank E A.carrier : E) = Module.finrank E B.carrier + 256 := by
    linear_combination eq
  have heq' : Module.finrank E A.carrier = Module.finrank E B.carrier + 256 := by
    exact_mod_cast heq
  have hd : (Module.finrank E B.carrier : ℝ) + Module.finrank E A.carrier ≤ 384 := by
    exact_mod_cast (show Module.finrank E B.carrier + Module.finrank E A.carrier ≤ 384 by omega)
  have hx : (signedSum n 1 w : E) =
      LinearMap.trace E _ (B.frobeniusEnd ^ 1) - LinearMap.trace E _ (A.frobeniusEnd ^ 1) :=
    (congrArg (Int.cast : ℤ → E) (signed_one n hk w).symm).trans (h 1 one_ne_zero)
  have ht := (norm_sub_le ..).trans (add_le_add
    (hb.norm_map_trace_frobeniusEnd_pow_le 1) (ha.norm_map_trace_frobeniusEnd_pow_le 1))
  rw [← map_sub, ← hx, map_intCast, ← add_mul, Nat.card_eq_fintype_card, pow_one,
    show (7 : ℝ) / 2 = (↑(3 : ℕ) : ℝ) + 1 / 2 by norm_num,
    Real.rpow_add (by positivity), Real.rpow_natCast, ← Real.sqrt_eq_rpow] at ht
  simpa [mul_assoc] using ht.trans (mul_le_mul_of_nonneg_right hd (by positivity))

local notation "k" => AppendixASheaf.mellinKernel K

private lemma quad_norm (hq : Fintype.card K % 4 = 1) (hd : m + n = 2) :
    Quartet.matOpNormLe (convMat (k hq m n)) 4 := by
  rw [← mellinOp_eq_convMat_mellinKernel]
  have hn := matOpNormLe_mellinOp_uncond hq m n
  rcases degrees hd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num at hn
  · exact Row5DetRuleAndCenterComplete.matOpNormLe_mono' hn (by norm_num)
  · exact hn
  exact Row5DetRuleAndCenterComplete.matOpNormLe_mono' hn (by norm_num)

private lemma quad_id (hq : Fintype.card K % 4 = 1) (hd : m + n = 2) :
    |k hq m n 1| ≤ 5 / Real.sqrt q := by
  have : Fact (ringChar K ≠ 2) := ⟨Basic.ringChar_ne_two_of_card_mod_four hq⟩
  obtain ⟨i⟩ := PadicAlgCl.nonempty_ringHom_complex 2
  rw [Row5ThreeMellinClosurePush.kernel_eq i hq, inv_one]
  refine (Complex.abs_re_le_norm _).trans ?_
  rcases degrees hd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact norm_sumTrace_marginalTerms_two i hq
  · exact norm_sumTrace_marginalTerms_cross i hq
  rw [sumTrace_marginalTerms_comm i hq]
  exact norm_sumTrace_marginalTerms_two i hq

private def term (f g : Kˣ → ℝ) (w t : K) :=
  extendKernel f (w * t ^ 2 / conicV w t) * extendKernel g (conicV w t)

private theorem signed_interior (hq : Fintype.card K % 4 = 1) (hd : m + n = 2)
    {w : K} (hw : w ≠ 0) :
    (∑ t ∈ interior w, term (k hq m n) (k hq 2 0) w t) =
      (signedSum n 1 w : ℝ) / q ^ 4 := by
  rw [signedSum, Int.cast_sum, sum_div]
  refine sum_congr rfl fun t ht => ?_
  obtain ⟨u, v, hu, hv, hu', hv'⟩ := at_interior hw ht
  have he : u.val * v.val = w * t ^ 2 := by
    rw [hu, hv, div_mul_cancel₀ _ (hv ▸ v.ne_zero)]
  have e : intBlock 1 v.val 1 = convSquareInteger v := by simpa using intBlock_one v 1 one_ne_zero
  rw [term, ← hu, ← hv, extendKernel_unit, extendKernel_unit, kernel_signed hq hd _ hu',
    kernel_two_zero_integer, ← he, signed_units n u _ v.ne_zero, e, Int.cast_mul]
  simp only [unitDelta, hv', ↓reduceIte, sub_zero]
  ring

private lemma signed_error (hq : Fintype.card K % 4 = 1) (hd : m + n = 2)
    {w : K} (hw : w ≠ 0) :
    |conicMass (k hq m n) (k hq 2 0) w - χ w * ((signedSum n 1 w : ℝ) / q ^ 4)| ≤
      40 / Real.sqrt q := by
  let f := k hq m n
  let g := k hq 2 0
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
      exact (mul_le_mul (quad_id hq (m := 2) (n := 0) rfl)
        (Row5WitnessConicClosurePush.abs_entry (quad_norm hq hd) u) (abs_nonneg _)
        (by positivity)).trans_eq (by ring)
    have e' : 2 * w * t = 1 := Classical.byContradiction fun hn => he ⟨e, hn⟩
    have eu : u = 1 := by
      apply Units.ext
      change w * t ^ 2 / conicV w t = 1
      rw [div_eq_one_iff_eq hv, conicV, e', sub_self, zero_add]
    rw [eu]
    exact (mul_le_mul (quad_id hq hd)
      (Row5WitnessConicClosurePush.abs_entry (quad_norm hq (m := 2) (n := 0) rfl) v)
      (abs_nonneg _) (by positivity)).trans_eq (by ring)
  rw [conicMass_eq_correlation hq f g hw, ← mul_sub, abs_mul,
    Row5WitnessConicClosurePush.abs_char_unit hw,
    one_mul,
    ← signed_interior hq hd hw]
  have es : conicCorrelation f g w = (∑ t ∈ interior w, term f g w t) +
      ∑ t ∈ S, term f g w t :=
    (sum_filter_add_sum_filter_not (conicDomain w) (fun t => t ≠ 2 ∧ 2 * w * t ≠ 1)
      (term f g w)).symm
  rw [es, add_sub_cancel_left]
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum hb).trans ?_)
  rw [sum_const, nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right (show (S.card : ℝ) ≤ 2 by exact_mod_cast hc)
    (by positivity : 0 ≤ 20 / Real.sqrt q)).trans_eq (by ring)

private lemma abs_left (hq : Fintype.card K % 4 = 1) (hd : m + n = 2)
    {w : K} (hw : w ≠ 0) (h₁ : w ≠ 1) (he : 4 * w ≠ 1) :
    |conicMass (k hq m n) (k hq 2 0) w| ≤ 424 / Real.sqrt q := by
  have hi := abs_signed hq hd hw h₁ he
  have hp : 0 < q := by positivity
  have hh := signed_error hq hd hw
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

private lemma flip_kernel (hq : Fintype.card K % 4 = 1) (a b : ℕ) (x : Kˣ) :
    k hq b a x = χ x.val * k hq a b x := by
  have he := congrFun (congrFun (d0_mellinOp_d0 hq a b) 1) x
  simp only [maskMat, Matrix.mul_diagonal, Matrix.diagonal_mul, maskVal, ↓reduceIte,
    Bool.false_eq_true, mul_one, Units.val_one, map_one, Int.cast_one, one_mul,
    AppendixASheaf.mellinOp_apply, mellinKernel_inv] at he
  rw [mul_comm]
  exact he.symm

/-- Simultaneous conjugation by the quadratic mask has constant sign on a nonzero fiber. -/
theorem conicMass_twist (hq : Fintype.card K % 4 = 1) (a b c d : ℕ)
    {w : K} (hw : w ≠ 0) :
    conicMass (k hq b a) (k hq d c) w = χ w * conicMass (k hq a b) (k hq c d) w := by
  rw [conicMass, conicMass, mul_sum]
  refine sum_congr rfl fun p hp => ?_
  have h₂ := Ring.two_ne_zero (Basic.ringChar_ne_two_of_card_mod_four hq)
  obtain ⟨ht, he, -⟩ := Row5WitnessConicClosurePush.coords h₂ hw p.1.ne_zero p.2.ne_zero
    (mem_filter.mp hp).2
  have hc : χ (p.1.val * p.2.val) = χ w := by
    dsimp only
    rw [← he, map_mul, quadraticChar_sq_one' ht, mul_one]
  rw [flip_kernel hq a b, flip_kernel hq c d, ← hc]
  dsimp only
  rw [map_mul, Int.cast_mul]
  ring

omit [DecidableEq K] in
private lemma reverse_param (hq : Fintype.card K % 4 = 1) (u v : Kˣ) :
    conicParameter v⁻¹ u⁻¹ = conicParameter u v := by
  have h₄ := four_ne (Ring.two_ne_zero (Basic.ringChar_ne_two_of_card_mod_four hq))
  rw [conicParameter, conicParameter, Units.val_inv_eq_inv_val, Units.val_inv_eq_inv_val]
  field_simp
  ring

/-- Interchange the two sides by reversing the order and inverting both coordinates. -/
theorem conicMass_symm (hq : Fintype.card K % 4 = 1) (a b c d : ℕ) (w : K) :
    conicMass (k hq a b) (k hq c d) w = conicMass (k hq c d) (k hq a b) w := by
  let rev := fun p : Kˣ × Kˣ => (p.2⁻¹, p.1⁻¹)
  have hr (p : Kˣ × Kˣ) : rev (rev p) = p := by simp [rev]
  unfold conicMass
  refine sum_bij' (fun p _ => rev p) (fun p _ => rev p) ?_ ?_
    (fun p _ => hr p) (fun p _ => hr p) ?_
  · simp [rev, reverse_param hq]
  · simp [rev, reverse_param hq]
  intro p _
  simp only [rev, mellinKernel_inv, Units.val_inv_eq_inv_val, ← mul_inv]
  rw [quadraticChar_inv_real _ (mul_ne_zero p.2.ne_zero p.1.ne_zero),
    mul_comm p.2.val, mul_comm (k hq c d p.2)]

/-- For two cross terms only square parameters can survive outside zero. -/
theorem conicMass_cross_eq_zero (hq : Fintype.card K % 4 = 1) {w : K} (hw : ¬ IsSquare w) :
    conicMass (k hq 1 1) (k hq 1 1) w = 0 := by
  have hn : w ≠ 0 := fun h => hw (h.symm ▸ IsSquare.zero)
  have ht := conicMass_twist hq 1 1 1 1 hn
  dsimp only at ht
  rw [quadraticChar_neg_one_iff_not_isSquare.mpr hw, Int.cast_neg, Int.cast_one] at ht
  linarith

end Estimate

/-- At least one of the two quadratic blocks lies on an axis. -/
def QuadraticPair (a b c d : ℕ) : Prop :=
  a + b = 2 ∧ c + d = 2 ∧ (a = 0 ∨ b = 0 ∨ c = 0 ∨ d = 0)

section Energy

variable [DecidableEq K] {a b c d : ℕ}
local notation "k" => AppendixASheaf.mellinKernel K
local notation "q" => (Fintype.card K : ℝ)

private lemma axis_right (hq : Fintype.card K % 4 = 1) (h : a + b = 2)
    (h' : c + d = 2) (ha : c = 0 ∨ d = 0)
    {w : K} (hw : w ≠ 0) (h₁ : w ≠ 1) (he : 4 * w ≠ 1) :
    |conicMass (k hq a b) (k hq c d) w| ≤ 424 / Real.sqrt q := by
  rcases ha with rfl | rfl
  · have : d = 2 := by omega
    subst d
    rw [conicMass_twist hq b a 2 0 hw, abs_mul, Row5WitnessConicClosurePush.abs_char_unit hw,
      one_mul]
    exact abs_left hq (by omega) hw h₁ he
  have : c = 2 := by omega
  subst c
  exact abs_left hq h hw h₁ he

theorem abs_twistedConicMass (hq : Fintype.card K % 4 = 1) (h : QuadraticPair a b c d)
    {w : K} (hw : w ≠ 0) (h₁ : w ≠ 1) (he : 4 * w ≠ 1) :
    |conicMass (k hq a b) (k hq c d) w| ≤ 424 / Real.sqrt q := by
  by_cases ht : c = 0 ∨ d = 0
  · exact axis_right hq h.1 h.2.1 ht hw h₁ he
  rw [conicMass_symm]
  exact axis_right hq h.2.1 h.1 (by have := h.2.2; tauto) hw h₁ he

omit [DecidableEq K] in
private lemma energy (hq : Fintype.card K % 4 = 1) (f : K → ℝ) {M N : ℝ}
    (hall : ∀ w, |f w| ≤ M)
    (hreg : ∀ w, w ≠ 0 → w ≠ 1 → 4 * w ≠ 1 → |f w| ≤ N / Real.sqrt q) :
    ∑ w, f w ^ 2 ≤ N ^ 2 + 3 * M ^ 2 := by
  classical
  let S : Finset K := {0, 1, (4 : K)⁻¹}
  have h₄ := four_ne (Ring.two_ne_zero (Basic.ringChar_ne_two_of_card_mod_four hq))
  have hp : 0 < q := by positivity
  have hb (w : K) : f w ^ 2 ≤ N ^ 2 / q + if w ∈ S then M ^ 2 else 0 := by
    by_cases hs : w ∈ S
    · rw [ite_eq_left hs]
      exact (sq_le_sq.mpr ((hall w).trans (le_abs_self _))).trans
        (le_add_of_nonneg_left (by positivity))
    rw [ite_eq_right hs, add_zero]
    simp only [S, mem_insert, mem_singleton, not_or] at hs
    have he : 4 * w ≠ 1 := fun e => hs.2.2 ((mul_eq_one_iff_inv_eq₀ h₄).mp e).symm
    have h' := hreg w hs.1 hs.2.1 he
    refine (sq_le_sq.mpr (h'.trans (le_abs_self _))).trans_eq ?_
    rw [div_pow, Real.sq_sqrt hp.le]
  refine (sum_le_sum fun w _ => hb w).trans ?_
  simp only [sum_add_distrib, ← sum_filter, filter_mem_eq_inter, univ_inter, sum_const,
    card_univ, nsmul_eq_mul, mul_div_cancel₀ _ hp.ne']
  have hc : (S.card : ℝ) ≤ 3 := by exact_mod_cast exceptional_card K
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hc (sq_nonneg _))

theorem sum_sq_twistedConicMass (hq : Fintype.card K % 4 = 1) (h : QuadraticPair a b c d) :
    ∑ w, conicMass (k hq a b) (k hq c d) w ^ 2 ≤ 428 ^ 2 := by
  refine (energy hq _ (abs_conicMass_le hq (quad_norm hq h.1) (quad_norm hq h.2.1))
    (fun _ => abs_twistedConicMass hq h)).trans ?_
  norm_num

private lemma twist_norm (hq : Fintype.card K % 4 = 1) :
    Quartet.matOpNormLe (convMat (k hq 0 2)) 3 := by
  rw [← mellinOp_eq_convMat_mellinKernel]
  have h := matOpNormLe_mellinOp_uncond hq 0 2
  norm_num at h
  exact h

/-- The repeated twist retains the original energy bound. The zero fiber is counted
separately since the constant sign identity only holds on nonzero fibers. -/
theorem sum_sq_doubleTwist (hq : Fintype.card K % 4 = 1) :
    ∑ w, conicMass (k hq 0 2) (k hq 0 2) w ^ 2 ≤ 404 ^ 2 := by
  refine (energy hq _ (N := 402) (abs_conicMass_le hq (twist_norm hq) (twist_norm hq))
    ?_).trans (by norm_num)
  intro w hw h₁ he
  rw [conicMass_twist hq 2 0 2 0 hw, abs_mul, Row5WitnessConicClosurePush.abs_char_unit hw,
    one_mul]
  exact Row5ConicPullbackIrreducibilityPush.abs_conicMass hq hw h₁ he

theorem abs_openPathNormTrace_postWave62BWitnessPath (hq : Fintype.card K % 4 = 1) :
    |openPathNormTrace K hq postWave62BWitnessPath| ≤
      (81 + 1212 * Real.sqrt q) / (Fintype.card Kˣ : ℝ) := by
  have hn := twist_norm hq
  have hh := abs_trace_three_reflections_inv hq hn hn hn
  have he := Real.sqrt_le_iff.mpr (And.intro (by norm_num : (0 : ℝ) ≤ 404)
    (sum_sq_doubleTwist hq))
  rw [openPathNormTrace, abs_div, abs_of_pos card_units_real_pos]
  apply div_le_div_of_nonneg_right _ card_units_real_pos.le
  simp only [evalOpenPath, evalOpenLetter, evalDetLetter,
    Matrix.mul_one, Row5TwoPermMellinClosurePush.perm_j, mellinOp_eq_convMat_mellinKernel,
    ← Matrix.mul_assoc]
  exact hh.trans (by nlinarith [mul_le_mul_of_nonneg_left he (Real.sqrt_nonneg q)])

local notation "turnR" => Row5ThreeMellinClosurePush.orient

/-- The arbitrary first block only needs covariance and an operator norm bound. -/
theorem abs_trace_twistedPair (hq : Fintype.card K % 4 = 1) (hd : QuadraticPair a b c d)
    (i j l t : Bool) {X : Matrix Kˣ Kˣ ℝ} {A : ℝ} (hx : Cov (xor t i) false X)
    (ha : Quartet.matOpNormLe X A) :
    |(X * permTorusMat K (turnR i j) * mellinOp K hq a b *
      permTorusMat K (turnR j l) * mellinOp K hq c d *
      permTorusMat K (turnR l (!t))).trace| ≤ 476 * A * Real.sqrt q := by
  obtain ⟨f, ef, hf⟩ := straightBlock hq t i hx ha
  have h := abs_trace_three_reflections_inv hq hf (quad_norm hq hd.1) (quad_norm hq hd.2.1)
  have ho := Real.sqrt_le_iff.mpr (And.intro (by norm_num : (0 : ℝ) ≤ 428)
    (sum_sq_twistedConicMass hq hd))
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

/-- A reflection can carry a change of coordinates and a quadratic mask at either end. -/
def FramedReflection (i j u v : Bool) (r : OpenPath) : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] (hq : Fintype.card F % 4 = 1),
    evalOpenPath F hq r =
      maskMat F u false * permTorusMat F (turnR i j) * maskMat F v false

theorem bareReflection (i j : Bool) :
    FramedReflection i j false false [markStep (turnR i j)] := by
  intro F _ _ _ hq
  simp [evalOpenPath, evalOpenLetter, evalDetLetter,
    Row5RuleAndCenterClosing.maskMat_false_false]

def moveBits (i : Bool) (a : Bits) : Bits :=
  if i then Row5MaskedInverseArbitraryClosurePush.flipBits a else a

/-- Both bits of each mask are allowed. Inversion changes the first bit before transport. -/
theorem framed_maskedFlank (i j : Bool) (a b : Bits) :
    FramedReflection i j (before (moveBits i a) (moveBits j b))
      (after (moveBits i a) (moveBits j b)) (maskedFlank a (some (turnR i j)) b) := by
  intro F _ _ _ hF
  rw [Row5SalieMaskedHyperbolaClosurePush.evalFlank, Option.getD_some, orient_eq]
  have comm (u : Bool) : permTorusMat F permRj * maskMat F u false =
      maskMat F u false * permTorusMat F permRj := by
    simpa using Row5MaskedInverseArbitraryClosurePush.jmask hF u false
  have comm' (u : Bool) (X : Matrix Fˣ Fˣ ℝ) :
      permTorusMat F permRj * (maskMat F u false * X) =
        maskMat F u false * (permTorusMat F permRj * X) := by
    rw [← Matrix.mul_assoc, comm, Matrix.mul_assoc]
  cases i <;> cases j <;>
    simp only [Row5ThreeMellinClosurePush.orient, moveBits, swapEnds, Bool.false_eq_true,
      ↓reduceIte, one_mul, mul_one, Row5MaskedInverseArbitraryClosurePush.rightJ hF,
      Row5MaskedInverseArbitraryClosurePush.leftJ hF,
      Row5MaskedInverseArbitraryClosurePush.bridgeR_eq hF,
      Row5PunctureAndRuleCombinatorics.permTorusMat_one,
      before, after, Matrix.mul_assoc, comm', comm]

/-- After transporting the masks, the two quadratic blocks have matching signs at their
ends. The first block may have any degree and either dilation parity. -/
def IsTwistedInvertedQuadraticPair := RotClosure fun w =>
  ∃ (p r s z : OpenPath) (a b c d : ℕ) (i j l t u v x y : Bool),
    w = p ++ r ++ [.mellin a b] ++ s ++ [.mellin c d] ++ z ∧ QuadraticPair a b c d ∧
    FramedReflection i j u x r ∧ FramedReflection j l x y s ∧
    FramedReflection l (!t) y v z ∧
    ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] (hq : Fintype.card F % 4 = 1),
      Cov (xor t i) (xor v u) (evalOpenPath F hq p)

/-- A syntactic test for a pure first block and six flanking masks.
Check the transported bits at the middle two letters, then the two parities of the first block. -/
theorem twistedPair_of_masks {p : OpenPath} {a b c d : ℕ} (h : QuadraticPair a b c d)
    (i j l t : Bool) (A B C D E F : Bits) (hp : Pure p)
    (h₁ : after (moveBits i A) (moveBits j B) = before (moveBits j C) (moveBits l D))
    (h₂ : after (moveBits j C) (moveBits l D) = before (moveBits l E) (moveBits (!t) F))
    (hi : parity invBit p = xor t i)
    (hc : parity charBit p =
      xor (after (moveBits l E) (moveBits (!t) F)) (before (moveBits i A) (moveBits j B))) :
    IsTwistedInvertedQuadraticPair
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
theorem twistedPair_of_balanced {p : OpenPath} (i j l t : Bool) {a b c d : ℕ}
    (h : QuadraticPair a b c d) (hp : Row5ArbitraryDegreeMobiusClosurePush.Balanced (xor t i) p) :
    IsTwistedInvertedQuadraticPair (p ++ [markStep (turnR i j), .mellin a b,
      markStep (turnR j l), .mellin c d, markStep (turnR l (!t))]) := by
  refine RotClosure.self ⟨p, _, _, _, a, b, c, d, i, j, l, t, false, false, false, false,
    ?_, h, bareReflection i j, bareReflection j l, bareReflection l (!t), hp⟩
  simp

theorem invertedQuadraticPair_subset {w : OpenPath} (h : IsInvertedQuadraticPair w) :
    IsTwistedInvertedQuadraticPair w := by
  refine RotClosure.mono ?_ h
  rintro _ ⟨p, i, j, l, t, rfl, hp⟩
  refine ⟨p, _, _, _, 2, 0, 2, 0, i, j, l, t, false, false, false, false, ?_,
    by unfold QuadraticPair; decide, bareReflection i j, bareReflection j l,
    bareReflection l (!t), hp⟩
  simp

section Matrix

variable [DecidableEq K]
local notation "D" => fun u : Bool => maskMat K u false
local notation "q" => (Fintype.card K : ℝ)

private lemma dressed_block (hq : Fintype.card K % 4 = 1) {p : OpenPath} (i u v : Bool)
    (hp : Cov i (xor v u) (evalOpenPath K hq p)) :
    Cov i false (D v * evalOpenPath K hq p * D u) ∧
      Quartet.matOpNormLe (D v * evalOpenPath K hq p * D u) (openPathNormBound p) := by
  have hc (b : Bool) : Cov false b (D b) := by
    cases b <;> exact cov_letter hq (s := .det (.mask _ false)) trivial
  constructor
  · simpa only [Bool.false_xor, Bool.xor_false, ← Bool.xor_assoc, Bool.xor_self] using
      ((hc v).mul hp).mul (hc u)
  simpa using Quartet.matOpNormLe_mul (Quartet.matOpNormLe_mul (matOpNormLe_maskMat K v false)
    (matOpNormLe_evalOpenPath_uncond hq p)) (matOpNormLe_maskMat K u false)

private lemma dressed_quad (hq : Fintype.card K % 4 = 1) {a b c d : ℕ}
    (h : QuadraticPair a b c d) (x y : Bool) :
    ∃ m n r s, QuadraticPair m n r s ∧
      D x * mellinOp K hq a b * D x = mellinOp K hq m n ∧
      D y * mellinOp K hq c d * D y = mellinOp K hq r s := by
  have e (i : Bool) (m n : ℕ) : D i * mellinOp K hq m n * D i =
      mellinOp K hq (if i then n else m) (if i then m else n) := by
    cases i
    · simp [Row5RuleAndCenterClosing.maskMat_false_false]
    exact d0_mellinOp_d0 hq m n
  refine ⟨_, _, _, _, ?_, e x a b, e y c d⟩
  unfold QuadraticPair at *
  split_ifs <;> omega

private lemma framed_bound (hq : Fintype.card K % 4 = 1)
    {p r s z : OpenPath} {a b c d : ℕ} {i j l t u v x y : Bool}
    (h : QuadraticPair a b c d) (hr : FramedReflection i j u x r)
    (hs : FramedReflection j l x y s) (hz : FramedReflection l (!t) y v z)
    (hp : Cov (xor t i) (xor v u) (evalOpenPath K hq p)) :
    |(evalOpenPath K hq (p ++ r ++ [.mellin a b] ++ s ++ [.mellin c d] ++ z)).trace| ≤
      476 * openPathNormBound p * Real.sqrt q := by
  obtain ⟨m, n, g, f, hd, ex, ey⟩ := dressed_quad hq h x y
  obtain ⟨hc, hn⟩ := dressed_block hq _ u v hp
  have hb := abs_trace_twistedPair hq hd i j l t hc hn
  rw [← ex, ← ey] at hb
  simp only [evalOpenPath_append, hr K hq, hs K hq, hz K hq, evalOpenPath, evalOpenLetter,
    Matrix.mul_one, ← Matrix.mul_assoc]
  rw [Matrix.trace_mul_comm _ (D v)]
  simpa only [Matrix.mul_assoc] using hb

end Matrix

theorem openWordCancellationOn_twistedInvertedQuadraticPair :
    OpenWordCancellationOn IsTwistedInvertedQuadraticPair := by
  apply openWordCancellationOn_rotClosure
  refine ⟨476 * (5 / 4), 64, by norm_num, by norm_num, ?_⟩
  rintro w ⟨p, r, s, z, a, b, c, d, i, j, l, t, u, v, x, y, rfl, h, hr, hs, hz, hp⟩ F _ _ _ hF _
  have hb := framed_bound hF h hr hs hz (hp F hF)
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
theorem twistedTriple {a b c d : ℕ} (h : QuadraticPair a b c d) (m n : ℕ) :
    IsTwistedInvertedQuadraticPair [.mellin m n, markStep permRr, .mellin a b,
      markStep permRr, .mellin c d, markStep (permRr * permRj)] := by
  have hp : Row5ArbitraryDegreeMobiusClosurePush.Balanced false [.mellin m n] := by
    intro F _ _ _ hF
    exact cov_path hF (w := [.mellin m n]) (by simp [IsOddInvDilationLetter])
  simpa [Row5ThreeMellinClosurePush.orient] using
    twistedPair_of_balanced (p := [.mellin m n]) false false false false h hp

/-- In this orientation the only pair of degree-two indices left to study is the cross
term on both sides. This restriction is independent of the degree of the first letter. -/
theorem surviving_degrees {a b c d m n : ℕ} (h : a + b = 2) (h' : c + d = 2)
    (hn : ¬ IsTwistedInvertedQuadraticPair [.mellin m n, markStep permRr, .mellin a b,
      markStep permRr, .mellin c d, markStep (permRr * permRj)]) :
    a = 1 ∧ b = 1 ∧ c = 1 ∧ d = 1 := by
  have no : ¬ QuadraticPair a b c d := fun hp => hn (twistedTriple hp m n)
  unfold QuadraticPair at no
  omega

theorem witness_twistedPair : IsTwistedInvertedQuadraticPair postWave62BWitnessPath :=
  twistedTriple (a := 0) (b := 2) (c := 0) (d := 2) (by unfold QuadraticPair; decide) 0 2

theorem openWordCancellation_postWave62BWitnessPath :
    OpenWordCancellationOn (fun w => w = postWave62BWitnessPath) :=
  openWordCancellationOn_twistedInvertedQuadraticPair.mono
    (by rintro _ rfl; exact witness_twistedPair)

section Residual

open Row5CombinedWave60ResidualPush

def IsPostWave63BResidualMellinOnlyPath (w : OpenPath) : Prop :=
  IsPostWave62BResidualMellinOnlyPath w ∧ ¬ IsTwistedInvertedQuadraticPair w

theorem postWave62BWitnessPath_removed :
    ¬ IsPostWave63BResidualMellinOnlyPath postWave62BWitnessPath :=
  fun h => h.2 witness_twistedPair

theorem postWave63BResidual_iff {w : OpenPath} :
    IsPostWave63BResidualMellinOnlyPath w ↔
      IsPostWave61CombinedResidualMellinOnlyPath w ∧ ¬ IsTwistedInvertedQuadraticPair w := by
  constructor
  · rintro ⟨⟨h, h₁, h₂, _⟩, hn⟩
    exact ⟨⟨h, ⟨h.1, h₁⟩, h.2, h₂⟩, hn⟩
  rintro ⟨⟨h, h'⟩, hn⟩
  exact ⟨⟨h, h'.1.2, h'.2.2, fun hw => hn (invertedQuadraticPair_subset hw)⟩, hn⟩

theorem openWordCancellationOn_mellinOnly_of_postWave63BResidual
    (hmarg : Mellin.MellinMarginalStmt)
    (hres : OpenWordCancellationOn IsPostWave63BResidualMellinOnlyPath) :
    MellinOnlyOpenWordCancellationStmt := by
  apply openWordCancellationOn_mellinOnly_of_combinedResidual hmarg
  refine (openWordCancellationOn_or openWordCancellationOn_twistedInvertedQuadraticPair
    hres).mono fun w hw => ?_
  exact (em (IsTwistedInvertedQuadraticPair w)).imp_right fun hn =>
    postWave63BResidual_iff.mpr ⟨hw, hn⟩

theorem cliqueBound_c68634297_of_marginal_and_postWave63BResidual
    (hmarg : Mellin.MellinMarginalStmt)
    (hres : OpenWordCancellationOn IsPostWave63BResidualMellinOnlyPath) :
    paleyCliqueConst ≤ ((Real.sqrt (4 * (35330 / 100000 : ℝ) / 3) : ℝ) : EReal) ∧
      Real.sqrt (4 * (35330 / 100000 : ℝ) / 3) < (68634297 / 100000000 : ℝ) :=
  cliqueBound_c68634297_of_mellinOnly_openWord
    (openWordCancellationOn_mellinOnly_of_postWave63BResidual hmarg hres)

theorem row6_of_marginal_modelEdge_and_postWave63BResidual
    (hmarg : Mellin.MellinMarginalStmt)
    (hedge : Row6AmalgArithmeticBridge.Row6ModelEdgeStmt)
    (hres : OpenWordCancellationOn IsPostWave63BResidualMellinOnlyPath) :
    paleyCliqueConst < ((68030 / 100000 : ℝ) : EReal) :=
  paleyCliqueConst_lt_68030_of_mellinOnly_openWord_and_modelEdge
    (openWordCancellationOn_mellinOnly_of_postWave63BResidual hmarg hres) hedge

theorem postWave63BResidual_frozen_statement (hmarg : Mellin.MellinMarginalStmt)
    (hres : OpenWordCancellationOn IsPostWave63BResidualMellinOnlyPath) :
    frozenStatement (cliqueBound_c68634297_of_marginal_and_postWave63BResidual hmarg hres) =
    (paleyCliqueConst ≤ ((Real.sqrt (4 * (35330 / 100000 : ℝ) / 3) : ℝ) : EReal) ∧
      Real.sqrt (4 * (35330 / 100000 : ℝ) / 3) < (68634297 / 100000000 : ℝ)) := rfl

theorem postWave63BResidual_row6_frozen_statement (hmarg : Mellin.MellinMarginalStmt)
    (hedge : Row6AmalgArithmeticBridge.Row6ModelEdgeStmt)
    (hres : OpenWordCancellationOn IsPostWave63BResidualMellinOnlyPath) :
    frozenStatement (row6_of_marginal_modelEdge_and_postWave63BResidual hmarg hedge hres) =
      (paleyCliqueConst < ((68030 / 100000 : ℝ) : EReal)) := rfl

end Residual

/-! Over the field of five elements the cross kernel has two nonzero entries per row.
The resulting row sums exclude the older cuts involving one or two moving permutations. -/

section Witness

open Row5EvenInversionAndPureCovariantClosure (net net_square net_square_rot)
open Row5MaskedMobiusBlocksClosurePush

private abbrev mc := OpenLetter.mellin 1 1

/-- The remaining quadratic pair has both bidegrees equal to $(1,1)$. -/
abbrev postWave63BWitnessPath : OpenPath :=
  [.mellin 1 1, .det (.perm permRr), .mellin 1 1, .det (.perm permRr),
    .mellin 1 1, .det (.perm (permRr * permRj))]

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
local notation "U" => (ZMod 5)ˣ
private abbrev crossOp := mellinOp (ZMod 5) five 1 1

private def crossTab (x y : U) : ℤ :=
  if x = y then -4 else if x.val = -y.val then -8 else 0

private def crossSum (x y : U) : ℤ :=
  ∑ z, integ x z * (quadraticChar (ZMod 5) (y * z⁻¹ : U).val * integ z y)

set_option maxHeartbeats 1800000 in
-- Reduce the two convolutions at all sixteen pairs of units modulo five.
private lemma cross_table : ∀ x y, crossSum x y = crossTab x y := by decide

private lemma cross_value (x y : U) : crossOp x y = (crossTab x y : ℝ) / 25 := by
  have h (u v : U) : convMat legendreKer u v = (integ u v : ℝ) / 5 := by
    simp only [convMat, Matrix.of_apply, legendreKer, ZMod.card, integ, Int.cast_mul]
    push_cast
    ring
  have h' (u v : U) : convMat quadKer u v =
      (quadraticChar (ZMod 5) (v * u⁻¹ : U).val : ℝ) * ((integ u v : ℝ) / 5) := by
    rw [← h]
    rfl
  rw [crossOp, mellinOp_one_one, mellinOp_one_zero_eq, mellinOp_zero_one_eq,
    Matrix.mul_apply, ← cross_table, crossSum, Int.cast_sum, sum_div]
  refine sum_congr rfl fun z _ => ?_
  rw [h, h', Int.cast_mul, Int.cast_mul]
  ring

private lemma cross_rows (x : U) : rows crossOp x = -12 / 25 := by
  have h : ∀ a : U, ∑ b, crossTab a b = -12 := by decide
  unfold Row5ArbitraryDegreeMobiusClosurePush.rows
  simp only [cross_value, ← sum_div, ← Int.cast_sum, h, Int.cast_neg, Int.cast_ofNat]

private def crossTest (π : Equiv.Perm (Fin 3)) (x : U) : ℤ :=
  ∑ y, crossTab x y * (∑ z, intRow π y z * (12 + crossTab z 1))

set_option maxHeartbeats 1200000 in
-- Compare the two row sums after clearing denominators.
private theorem crossTest_ne :
    crossTest permRr two ≠ crossTest permRr 1 ∧
      crossTest cycleP two ≠ crossTest cycleP 1 := by
  decide

private theorem crossPair {π : Equiv.Perm (Fin 3)} (h : π = permRr ∨ π = cycleP)
    (x : U) : rows (crossOp * (permTorusMat (ZMod 5) π * crossOp)) x =
      (12 + (crossTab x 1 : ℝ)) * 12 / 625 := by
  have a (y : U) : rows (permTorusMat (ZMod 5) π * crossOp) y =
      (if y = 1 then 0 else 1) * (-12 / 25) := by
    rw [prod]
    simp_rw [cross_rows, ← sum_mul]
    congr 1
    rcases h with rfl | rfl
    · exact rowsR y
    rw [cycleP, Row5TwoPermMellinClosurePush.perm_j]
    simp only [mul_permRj_apply]
    exact (Equiv.sum_comp (Equiv.inv U) _).trans (rowsR y)
  rw [prod]
  simp_rw [a, ← mul_assoc, ← sum_mul]
  have z (y : U) : crossOp x y * (if y = 1 then 0 else 1) =
      crossOp x y - (if y = 1 then crossOp x y else 0) := by split <;> simp
  simp_rw [z, sum_sub_distrib, sum_ite_eq', ite_eq_left (mem_univ _)]
  rw [← Row5ArbitraryDegreeMobiusClosurePush.rows, cross_rows, cross_value]
  ring

private theorem crossTriple {π σ : Equiv.Perm (Fin 3)} (h : π = permRr ∨ π = cycleP)
    (k : σ = permRr ∨ σ = cycleP) (x : U) :
    rows (crossOp * (permTorusMat (ZMod 5) π * (crossOp * (permTorusMat (ZMod 5) σ * crossOp)))) x =
      (crossTest π x : ℝ) * 12 / 15625 := by
  rw [prod]
  simp only [prod, crossPair k, rowVal h, cross_value, crossTest, Int.cast_sum,
    Int.cast_mul, Int.cast_add, Int.cast_ofNat, sum_mul, sum_div, mul_sum]
  refine sum_congr rfl fun y _ => sum_congr rfl fun z _ => ?_
  ring

private theorem shortBadCross {π : Equiv.Perm (Fin 3)} (h : π = permRr ∨ π = cycleP)
    (i : Bool) : ¬ Row5ArbitraryDegreeMobiusClosurePush.Balanced i [mc, pp π, mc] := by
  apply notBal
  simp only [evalOpenPath, evalOpenLetter, evalDetLetter, Matrix.mul_one]
  rw [crossPair h, crossPair h, show crossTab two 1 = 0 by decide,
    show crossTab 1 1 = -4 by decide]
  norm_num

private theorem longBadCross {π σ : Equiv.Perm (Fin 3)} (h : π = permRr ∨ π = cycleP)
    (k : σ = permRr ∨ σ = cycleP) (i : Bool) :
    ¬ Row5ArbitraryDegreeMobiusClosurePush.Balanced i [mc, pp π, mc, pp σ, mc] := by
  apply notBal
  simp only [evalOpenPath, evalOpenLetter, evalDetLetter, Matrix.mul_one]
  rw [crossTriple h k, crossTriple h k]
  have e : crossTest π two ≠ crossTest π 1 := by
    rcases h with rfl | rfl
    · exact crossTest_ne.1
    exact crossTest_ne.2
  intro he
  exact e (Int.cast_injective (α := ℝ) (by linarith))

private theorem witnessRotCross {π : Equiv.Perm (Fin 3)} {w : OpenPath}
    (h : List.IsRotated postWave63BWitnessPath (pp π :: w)) :
    ∃ σ τ, (σ = permRr ∨ σ = cycleP) ∧ (τ = permRr ∨ τ = cycleP) ∧
      w = [mc, pp σ, mc, pp τ, mc] := by
  rw [List.isRotated_iff_mem_map_range] at h
  obtain ⟨n, hn, e⟩ := List.mem_map.mp h
  have hn' : n < 7 := List.mem_range.mp hn
  interval_cases n <;> revert e <;>
    simp only [postWave63BWitnessPath, pp, List.rotate_cons_succ, List.cons_append,
      List.nil_append, List.rotate_zero, List.cons.injEq, OpenLetter.det.injEq,
      DetLetter.perm.injEq, and_imp, reduceCtorEq, false_implies]
  · rintro rfl rfl
    exact ⟨permRr, cycleP, .inl rfl, .inr rfl, rfl⟩
  · rintro rfl rfl
    exact ⟨cycleP, permRr, .inr rfl, .inl rfl, rfl⟩
  · rintro rfl rfl
    exact ⟨permRr, permRr, .inl rfl, .inl rfl, rfl⟩

private theorem oneBadCross {π : Equiv.Perm (Fin 3)} {p r : OpenPath} {i j : Bool}
    (hp : Row5ArbitraryDegreeMobiusClosurePush.Balanced i p)
    (hr : Row5ArbitraryDegreeMobiusClosurePush.Balanced j r)
    (h : List.IsRotated postWave63BWitnessPath (pp π :: (p ++ r))) : False := by
  obtain ⟨σ, τ, hs, ht, he⟩ := witnessRotCross h
  apply longBadCross hs ht (xor i j)
  rw [← he]
  intro K _ _ _ hq
  rw [evalOpenPath_append]
  exact (hp K hq).mul (hr K hq)

private theorem splitFiveCross {p r : OpenPath} {π σ τ : Equiv.Perm (Fin 3)}
    (h : r ++ pp π :: p = [mc, pp σ, mc, pp τ, mc]) :
    r = [mc, pp σ, mc] ∨ p = [mc, pp τ, mc] := by
  rcases r with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | ⟨u, v⟩⟩⟩⟩⟩⟩ <;>
    revert h <;> simp [mc, pp]
  grind

private theorem noCutCross {π σ : Option (Equiv.Perm (Fin 3))} {p r : OpenPath} {i j : Bool}
    (hp : Row5ArbitraryDegreeMobiusClosurePush.Balanced i p)
    (hr : Row5ArbitraryDegreeMobiusClosurePush.Balanced j r)
    (rot : List.IsRotated postWave63BWitnessPath (p ++ flank π ++ (r ++ flank σ))) :
    π = none ∧ σ = none := by
  cases π with
  | none =>
    cases σ with
    | none => exact ⟨rfl, rfl⟩
    | some σ =>
      simp only [flank, Option.toList_none, List.map_nil, List.append_nil] at rot
      rw [← List.append_assoc] at rot
      exact (oneBadCross (π := σ) hp hr (rot.trans List.isRotated_append)).elim
  | some π =>
    rw [List.append_assoc] at rot
    have h := rot.trans List.isRotated_append
    exfalso
    cases σ with
    | none =>
      apply oneBadCross (π := π) hr hp
      simpa [flank, pp] using h
    | some σ =>
      have a : List.IsRotated postWave63BWitnessPath (pp π :: (r ++ pp σ :: p)) := by
        simpa [flank, pp] using h
      obtain ⟨ρ, τ, hs, ht, he⟩ := witnessRotCross a
      rcases splitFiveCross he with rfl | rfl
      · exact shortBadCross hs j hr
      exact shortBadCross ht i hp

private theorem excludeSixCross {r : OpenPath} (hj : .det (.perm permRr) ∈ r)
    (hc : countMellin r ≠ 1) (hi : OpenLetter.mellin 1 1 ∈ r.tail.dropLast)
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

private theorem interiorCross {r : OpenPath} (h : OpenLetter.mellin 1 1 ∈ r.tail.dropLast) :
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

private theorem postWave63BWitnessPath_prior :
    IsMellinOnlyPath postWave63BWitnessPath ∧ AdmissibleOpenPath postWave63BWitnessPath ∧
      IsPostWave55ResidualMellinOnlyPath postWave63BWitnessPath := by
  have hm : IsMellinOnlyPath postWave63BWitnessPath := fun s hs d h => by subst h; simp at hs
  have ha : AdmissibleOpenPath postWave63BWitnessPath := by
    refine ⟨⟨_, List.mem_cons_self, rfl⟩, ?_⟩
    simp only [AdmissibleFrom, isOutsidePairStabGap, inPairStabGap, List.nil_append]
    decide
  have hx : ∀ x y : OpenPath, postWave63BWitnessPath = x ++ y → Excluded (y ++ x) := by
    intro x y e
    by_contra hn
    rcases rotClosure_six (P := fun r => ¬ Excluded r) ⟨x, y, e, hn⟩ with
       h | h | h | h | h | h <;>
      apply h <;> refine excludeSixCross (by simp) (by decide) (by simp) ?_
        (by simp [collapsingGaps, witnessGap, gapPath])
        (by simp [collapsingGaps, witnessGap, gapPath]) (by decide) (by decide) rfl <;>
      simp [dilationLetter]
  have hn : net postWave63BWitnessPath ^ 2 ≠ 1 := by decide
  refine ⟨hm, ha, ⟨isPostSingleUResidual_of hm ha (.inr (by decide)) hx, ?_⟩, ?_⟩
  · intro h
    rcases rotClosure_six h with h | h | h | h | h | h <;>
      exact not_twoUCollapseShape_of_blocks (by decide) h
  rintro (hs | h | h | h | hs)
  · rcases rotClosure_six hs with h | h | h | h | h | h <;>
      exact (interiorCross (by simp)).1 h
  · exact hn (net_square (.inl h))
  · exact hn (net_square (.inr h))
  · have h' := h.1.1 (.det (.perm permRr)) (by simp)
    exact absurd h' (by change ¬ (permRr = 1 ∨ permRr = permRj); decide)
  · rcases rotClosure_six hs with h | h | h | h | h | h <;>
      exact (interiorCross (by simp)).2 h

private theorem noSlideSixCross {x y : OpenPath} (e : postWave63BWitnessPath = x ++ y)
    {s : OpenLetter} (hs : s ∈ y ++ x) : ¬ SlideLetter s := by
  have hm : s ∈ postWave63BWitnessPath := by
    rw [e, List.mem_append, or_comm]
    exact List.mem_append.mp hs
  simp only [postWave63BWitnessPath, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [SlideLetter, BridgeLetter, show permRr ≠ permRj by decide,
      show permRr ≠ 1 by decide, show permRr * permRj ≠ permRj by decide,
      show permRr * permRj ≠ 1 by decide]

private theorem postWave63BWitnessPath_postWave58 :
    IsMellinOnlyPath postWave63BWitnessPath ∧ AdmissibleOpenPath postWave63BWitnessPath ∧
      IsPostWave58ResidualMellinOnlyPath postWave63BWitnessPath := by
  obtain ⟨hm, ha, hr⟩ := postWave63BWitnessPath_prior
  refine ⟨hm, ha, ⟨⟨hr, ?_⟩, ?_, ?_⟩, ?_⟩
  · rintro ⟨x, y, e, h⟩
    obtain ⟨p, s, v, he, hs⟩ := first_two h
    exact noSlideSixCross e (by rw [he]; simp : s ∈ y ++ x) (.inr hs)
  · rintro ⟨x, y, e, p, i, rev, b, he, _⟩
    have hd : OpenLetter.det (.mask false true) ∈ postWave63BWitnessPath := by
      rw [e, List.mem_append, or_comm, ← List.mem_append, he]
      cases rev <;> simp [tailBlock]
    simp [postWave63BWitnessPath] at hd
  · rintro ⟨x, y, e, p, r, g, u, he, hn, hg, _⟩
    obtain ⟨s, hs⟩ := List.exists_mem_of_ne_nil g hn
    exact noSlideSixCross e (by rw [he]; simp [hs] : s ∈ y ++ x) (hg s hs)
  · rintro ⟨x, y, e, p, i, b, π, σ, he, _⟩
    have hd : letter (axis b) ∈ postWave63BWitnessPath := by
      rw [e, List.mem_append, or_comm, ← List.mem_append, he]
      simp [Row5TwoPermMellinClosurePush.cut]
    cases b <;> simp [postWave63BWitnessPath, letter, axis] at hd

private theorem postWave63BWitnessPath_survives_59 :
    IsMellinOnlyPath postWave63BWitnessPath ∧ AdmissibleOpenPath postWave63BWitnessPath ∧
      IsPostWave59ResidualMellinOnlyPath postWave63BWitnessPath := by
  obtain ⟨hm, ha, hw⟩ := postWave63BWitnessPath_postWave58
  refine ⟨hm, ha, ⟨⟨hw, ?_⟩, ?_⟩, ?_⟩
  · rintro ⟨x, y, e, p, r, i, j, π, σ, eq, hp, hr, h⟩
    obtain ⟨rfl, rfl⟩ := noCutCross (π := π) (σ := σ) hp hr (by
      rw [e, ← eq]
      exact List.isRotated_append)
    have hh := h.imp_right And.left
    cases i <;> cases j <;> revert hh <;>
      unfold IsDegFreeMobiusPair IsInverseMovingPair Moving <;> decide
  · rintro ⟨x, y, e, p, i, π, σ, a, l, b, c, f, he, _⟩
    have hd : letter (axis b) ∈ postWave63BWitnessPath := by
      rw [e, List.mem_append, or_comm, ← List.mem_append, he]
      simp [maskedCut]
    cases b <;> simp [postWave63BWitnessPath, letter, axis] at hd
  · rintro ⟨x, y, e, p, r, i, j, π, σ, eq, hp, hr, h, _⟩
    obtain ⟨rfl, rfl⟩ := noCutCross (π := π) (σ := σ) hp hr (by
      rw [e, ← eq]
      exact List.isRotated_append)
    exact h.elim (fun h => h.1 rfl) (fun h => h.1 rfl)

private theorem postWave63BWitnessPath_survives_59I :
    IsMellinOnlyPath postWave63BWitnessPath ∧ AdmissibleOpenPath postWave63BWitnessPath ∧
      IsPostWave59IResidualMellinOnlyPath postWave63BWitnessPath := by
  obtain ⟨hm, ha, hw⟩ := postWave63BWitnessPath_survives_59
  refine ⟨hm, ha, hw, ?_⟩
  rintro ⟨x, y, e, ⟨a, b, h⟩, _⟩
  have he : OpenLetter.det (.mask a b) ∈ postWave63BWitnessPath := by
    rw [e, List.mem_append, or_comm, ← List.mem_append]
    exact h
  simp [postWave63BWitnessPath] at he

private theorem postWave63BWitnessPath_survives_60I :
    IsMellinOnlyPath postWave63BWitnessPath ∧ AdmissibleOpenPath postWave63BWitnessPath ∧
      IsPostWave60IResidualMellinOnlyPath postWave63BWitnessPath := by
  obtain ⟨hm, ha, hw⟩ := postWave63BWitnessPath_survives_59I
  refine ⟨hm, ha, hw, ?_⟩
  rintro ⟨x, y, e, p, r, i, j, π, σ, a, b, c, d, eq, hp, hr, mov, pair⟩
  have no (u v : Bool) : OpenLetter.det (.mask u v) ∉
      p ++ maskedFlank a π b ++ (r ++ maskedFlank c σ d) := by
    rw [← eq, List.mem_append, or_comm, ← List.mem_append, ← e]
    simp [postWave63BWitnessPath]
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

private theorem middleSplitCross {r s p : OpenPath} {a b c d : Mark}
    (hd : d = permRr ∨ d = cycleP) (hs : Pure s)
    (he : r ++ markStep a :: (s ++ markStep b :: p) =
      [mc, markStep c, mc, markStep d, mc]) : r = [mc] ∧ s = [mc] ∧ p = [mc] := by
  have hl := congrArg List.length he
  simp only [List.length_append, List.length_cons, List.length_nil] at hl
  rcases r with _ | ⟨x, _ | ⟨y, _ | ⟨z, _ | ⟨t, l⟩⟩⟩⟩
  · simp [mc, markStep] at he
  · rcases s with _ | ⟨y, _ | ⟨z, l⟩⟩
    · simp [mc, markStep] at he
    · simp only [List.cons_append, List.nil_append, List.cons.injEq] at he
      exact ⟨by rw [he.1], by rw [he.2.2.1], he.2.2.2.2⟩
    · simp only [List.cons_append, List.nil_append, List.cons.injEq] at he
      have h := hs z (by simp)
      rw [he.2.2.2.1] at h
      change d = 1 ∨ d = permRj at h
      rcases hd with rfl | rfl <;> exact absurd h (by decide)
  · simp [mc, markStep] at he
  · cases s with
    | nil => simp [mc, markStep] at he
    | cons => simp only [List.length_cons, List.length_nil] at hl; omega
  · simp only [List.length_cons] at hl
    omega

private lemma crossParity {i : Bool}
    (h : Row5ArbitraryDegreeMobiusClosurePush.Balanced i [mc]) : i = false := by
  cases i
  · rfl
  have e := h (ZMod 5) five 1 1 two
  simp only [evalOpenPath, evalOpenLetter, scale, twist, ite_true,
    Bool.false_eq_true, ite_false, one_mul, mul_one] at e
  change crossOp _ _ = crossOp _ _ at e
  rw [cross_value, cross_value] at e
  have hi : two⁻¹ = -two := inv_eq_of_mul_eq_one_right (by decide)
  rw [hi, show crossTab two (-two) = -8 by decide, show crossTab 1 1 = -4 by decide] at e
  norm_num at e

private abbrev turnC := Row5ThreeMellinClosurePush.orient

private theorem postWave63BWitnessPath_survives_60 :
    IsMellinOnlyPath postWave63BWitnessPath ∧ AdmissibleOpenPath postWave63BWitnessPath ∧
      IsPostWave60ResidualMellinOnlyPath postWave63BWitnessPath := by
  obtain ⟨hm, ha, hw⟩ := postWave63BWitnessPath_survives_59I
  refine ⟨hm, ha, hw, ?_⟩
  rintro ⟨x, y, e, p, r, s, i, j, k, l, a, b, he, hp, hr, hs, hi, -⟩
  have rot : List.IsRotated postWave63BWitnessPath (markStep (turnC i j) ::
      (r ++ markStep (turnC k l) :: (s ++ markStep (turnC a b) :: p))) := by
    rw [e]
    refine List.isRotated_append.trans ?_
    rw [he]
    simpa using (List.isRotated_append (l := p)
      (l' := [markStep (turnC i j)] ++ r ++
        [markStep (turnC k l)] ++ s ++ [markStep (turnC a b)]))
  obtain ⟨σ, τ, _, hd, h⟩ := witnessRotCross rot
  obtain ⟨rfl, rfl, rfl⟩ := middleSplitCross hd hs h
  have ha : l = a := by
    change false = xor l a at hi
    cases l <;> cases a <;> first | rfl | contradiction
  subst a
  have hp' := crossParity hp
  have hr' := crossParity hr
  apply (by decide : net postWave63BWitnessPath ^ 2 ≠ 1)
  rw [e]
  apply net_square_rot
  rw [he]
  change (turnC i j * turnC k l * turnC l b) ^ 2 = 1
  exact (by decide : ∀ i j k l b : Bool, xor b i = false → xor j k = false →
    (turnC i j * turnC k l * turnC l b) ^ 2 = 1) i j k l b hp' hr'

theorem postWave63BWitnessPath_survives :
    IsMellinOnlyPath postWave63BWitnessPath ∧ AdmissibleOpenPath postWave63BWitnessPath ∧
      IsPostWave63BResidualMellinOnlyPath postWave63BWitnessPath := by
  obtain ⟨hm, ha, hw⟩ := postWave63BWitnessPath_survives_60I
  refine ⟨hm, ha, postWave63BResidual_iff.mpr ⟨⟨hw, postWave63BWitnessPath_survives_60.2.2,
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
    have hz : z ∈ postWave63BWitnessPath := by simp [postWave63BWitnessPath, z]
    rw [he, List.mem_append, or_comm, ← List.mem_append, eq] at hz
    simp only [List.mem_append, hn hp, hn hr, hn hs, hb, or_self] at hz
  rintro ⟨x, y, h, p, r, s, z, a, b, c, d, i, j, l, t, u, v, g, f, eq, hd, _⟩
  have hm : OpenLetter.mellin a b ∈ postWave63BWitnessPath ∧
      OpenLetter.mellin c d ∈ postWave63BWitnessPath := by
    rw [h, List.mem_append, List.mem_append, or_comm, ← List.mem_append, eq]
    constructor
    · simp
    rw [or_comm, ← List.mem_append, eq]
    simp
  simp [postWave63BWitnessPath] at hm
  unfold QuadraticPair at hd
  omega

end Witness

end Paley.Arithmetic.Row5TwistedConicTripleClosurePush
