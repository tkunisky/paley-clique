/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.Row5ThreeMellinClosure
public import Paley.Arithmetic.Row5MaskedInverseArbitraryClosure
import all Paley.Arithmetic.Row5ThreeMellinClosure
import all Paley.Arithmetic.Row5TwoUShiftedLegendre
import all Paley.Arithmetic.Row5KloostermanHyperbolaClosure
import all Paley.Arithmetic.Row5SalieMaskedHyperbolaClosure
import all Paley.Arithmetic.Row5ArbitraryDegreeMobiusClosure
import all Paley.Arithmetic.MellinConvSquareWeightDropSeal
import all Paley.Arithmetic.MellinModTwoEuler
import all Paley.Arithmetic.LegendreSymPowerEuler
import all Paley.Arithmetic.NecklaceKatzSealing
import all Paley.Arithmetic.FourierGeometricIrred
import WeilConjectures.EtaleCohomology.Purity.RealSheaves.SheafCoinvariants
import Mathlib.Tactic

/-!
# Conic coordinates for the inverted Row 5 word

For a nonzero parameter $w$, set $t = (1-v+uv)/(2w)$.
Then $uv = wt^2$ and $v = 1-2wt+wt^2$.
In particular the quadratic character is constant along the whole fiber.
For the two copies of the quadratic Mellin kernel we remove the coordinate-one points.
The error is at most $18/q$.
Clearing the denominators gives a seven-variable integer sum.
Its compactly supported Euler characteristic is $-256$ off $0,1,1/4$.

The estimate for the inverted word is conditional.
On the parameter line we pull back degree one of the convolution square along both maps.
If the two factors are lisse, the tensor has top cohomology of rank at most $64$.
It remains to show lissity and a weight bound of $-1$ in degree two.
It suffices to bound the eigenvalues common to the rational stalks.
The virtual rank calculation then controls degree one without a separate conductor bound.

For three affine reflections the estimate with even sign parity is unconditional.
The two signs remove the fixed point denominator, and two conference sums control the rest.
Only unconditional estimates enter the residual cut.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

noncomputable section

namespace Paley.Arithmetic.Row5WitnessConicClosurePush

open Finset Row5KloostermanHyperbolaClosurePush Row5SalieMaskedHyperbolaClosurePush
open Row5ThreeMellinClosurePush Row5MaskedInverseArbitraryClosurePush
open Paley.FreeProb Row5ExactFrozen Row5ResidualSingleMellin Row5AllSingleUClosed
open Row5TwoUCollapse AppendixAAdmissible AppendixAMellinStep AppendixAMellinMulti
open Paley.FreeProb.Row5PunctureAndRuleCombinatorics AppendixAColumnL2 AppendixAL2
open MellinOnlyPathClassification Paley.FreeProb.Row5FromMellinOnlyOpenWord
open Row5PureCovariantMarginalClosure Row5UnifiedClosureAndResidualPush
open Row5MellinCommutationCollapsePush Row5TwoUShiftedLegendre
open Row5OddInversionCovarianceClosure MellinOpenWord
open Row5CycleWitnessAndBalancedCovClosure Row5TwoPermMellinClosurePush
open Row5ArbitraryDegreeMobiusClosurePush

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

local notation "q" => (Fintype.card K : ℝ)
local notation "N" => (Fintype.card Kˣ : ℝ)
local notation "χ" => fun x : K => (quadraticChar K x : ℝ)

private theorem kernel_ext {a b : ℕ} {f : Kˣ → ℝ} {hq : Fintype.card K % 4 = 1}
    (h : mellinOp K hq a b = convMat f) : AppendixASheaf.mellinKernel K hq a b = f := by
  rw [mellinOp_eq_convMat_mellinKernel] at h
  funext x
  simpa using congrFun (congrFun h 1) x

/-- The three quadratic kernels, with the point mass subtracted on the axes. -/
theorem quadratic_kernels (hq : Fintype.card K % 4 = 1) :
    AppendixASheaf.mellinKernel K hq 2 0 = mconv legendreKer legendreKer - unitDelta ∧
    AppendixASheaf.mellinKernel K hq 1 1 = mconv legendreKer quadKer ∧
    AppendixASheaf.mellinKernel K hq 0 2 = mconv quadKer quadKer - unitDelta := by
  refine ⟨kernel_ext ?_, kernel_ext ?_, kernel_ext ?_⟩
  · rw [mellinOp_two_zero, mellinOp_one_zero_eq, convMat_mul, convMat_sub, convMat_unitDelta]
  · rw [mellinOp_one_one, mellinOp_one_zero_eq, mellinOp_zero_one_eq, convMat_mul]
  rw [mellinOp_zero_two, mellinOp_zero_one_eq, convMat_mul, convMat_sub, convMat_unitDelta]

section Parametrization

omit [Fintype K] [DecidableEq K] in
private theorem four_ne (hk : (2 : K) ≠ 0) : (4 : K) ≠ 0 := by
  rw [show (4 : K) = 2 ^ 2 by ring]
  exact pow_ne_zero _ hk

/-- The second coordinate on the conic. The product of the two coordinates is $wt^2$. -/
def conicV {T : Type} [CommRing T] (w t : T) := 1 - 2 * w * t + w * t ^ 2

/-- We omit both the zero product and the roots of the denominator. -/
def conicDomain (w : K) := univ.filter fun t : K => t ≠ 0 ∧ conicV w t ≠ 0

omit [Fintype K] [DecidableEq K] in
private theorem coords {u v w : K} (h₂ : (2 : K) ≠ 0) (hw : w ≠ 0)
    (hu : u ≠ 0) (hv : v ≠ 0)
    (he : (1 - v + u * v) ^ 2 / (4 * (u * v)) = w) :
    let t := (1 - v + u * v) / (2 * w)
    t ≠ 0 ∧ w * t ^ 2 = u * v ∧ conicV w t = v := by
  intro t
  have ht : w * t ^ 2 = u * v := by
    have he' := (div_eq_iff (mul_ne_zero (four_ne h₂) (mul_ne_zero hu hv))).mp he
    unfold t
    rw [div_pow, he']
    field_simp
    ring
  have ht' : t ≠ 0 := fun e => (mul_ne_zero hu hv) (by simpa [e] using ht.symm)
  refine ⟨ht', ht, ?_⟩
  rw [conicV, ht, show 2 * w * t = 1 - v + u * v from
    mul_div_cancel₀ _ (mul_ne_zero h₂ hw)]
  ring

/-- The inverse map is $(u,v) \mapsto (1-v+uv)/(2w)$. No choice of square root
is needed, even on a nonsquare fiber. -/
theorem sum_conicParameter (hq : Fintype.card K % 4 = 1) {w : K} (hw : w ≠ 0)
    (F : K → K → ℝ) :
    (∑ p ∈ univ.filter (fun p : Kˣ × Kˣ => conicParameter p.1 p.2 = w),
      F p.1.val p.2.val) =
    ∑ t ∈ conicDomain w, F (w * t ^ 2 / conicV w t) (conicV w t) := by
  have h₂ := Ring.two_ne_zero (Basic.ringChar_ne_two_of_card_mod_four hq)
  let A := univ.filter (fun p : Kˣ × Kˣ => conicParameter p.1 p.2 = w)
  let r := fun p : Kˣ × Kˣ => (1 - p.2.val + p.1.val * p.2.val) / (2 * w)
  have hr (p : Kˣ × Kˣ) (hp : p ∈ A) :
      r p ≠ 0 ∧ w * r p ^ 2 / conicV w (r p) = p.1.val ∧ conicV w (r p) = p.2.val := by
    obtain ⟨ht, he, hv⟩ := coords h₂ hw p.1.ne_zero p.2.ne_zero (mem_filter.mp hp).2
    exact ⟨ht, by rw [show conicV w (r p) = _ from hv, show w * r p ^ 2 = _ from he,
      mul_div_cancel_right₀ _ p.2.ne_zero], hv⟩
  refine sum_bij (fun p _ => r p) ?_ ?_ ?_ ?_
  · intro p hp
    exact mem_filter.mpr ⟨mem_univ _, (hr p hp).1,
      (hr p hp).2.2.symm ▸ p.2.ne_zero⟩
  · intro p hp b hb e
    obtain ⟨-, hu, hv⟩ := hr p hp
    rw [e] at hu hv
    exact Prod.ext (Units.ext (hu.symm.trans (hr b hb).2.1))
      (Units.ext (hv.symm.trans (hr b hb).2.2))
  · intro t ht
    obtain ⟨ht, hv⟩ := (mem_filter.mp ht).2
    have hn := mul_ne_zero hw (pow_ne_zero 2 ht)
    let v := Units.mk0 _ hv
    let u := Units.mk0 _ (div_ne_zero hn hv)
    have huv : u.val * v.val = w * t ^ 2 := div_mul_cancel₀ _ hv
    have e : 1 - v.val + w * t ^ 2 = 2 * w * t := by
      change 1 - conicV w t + _ = _
      unfold conicV
      ring
    refine ⟨(u, v), mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
    · change conicParameter u v = w
      rw [conicParameter, huv, e, div_eq_iff (mul_ne_zero (four_ne h₂) hn)]
      ring
    change (1 - v.val + u.val * v.val) / (2 * w) = t
    rw [huv, e, mul_div_cancel_left₀ _ (mul_ne_zero h₂ hw)]
  · intro p hp
    rw [(hr p hp).2.1, (hr p hp).2.2]

/-- Extend a kernel by zero to the affine line. -/
def extendKernel (f : Kˣ → ℝ) (x : K) := if h : x ≠ 0 then f (Units.mk0 x h) else 0

omit [Fintype K] in
private theorem extendKernel_unit (f : Kˣ → ℝ) (x : Kˣ) : extendKernel f x = f x := by
  simp [extendKernel, x.ne_zero]

/-- A single rational correlation for every nonzero parameter. -/
def conicCorrelation (g h : Kˣ → ℝ) (w : K) :=
  ∑ t ∈ conicDomain w, extendKernel g (w * t ^ 2 / conicV w t) * extendKernel h (conicV w t)

theorem conicMass_eq_correlation (hq : Fintype.card K % 4 = 1) (g h : Kˣ → ℝ)
    {w : K} (hw : w ≠ 0) :
    conicMass g h w = χ w * conicCorrelation g h w := by
  have he := sum_conicParameter hq hw (fun u v => extendKernel g u * extendKernel h v * χ (u * v))
  simp only [extendKernel_unit] at he
  rw [conicMass, he, conicCorrelation, mul_sum]
  refine sum_congr rfl fun t ht => ?_
  obtain ⟨ht, hv⟩ := (mem_filter.mp ht).2
  rw [div_mul_cancel₀ _ hv, map_mul, quadraticChar_sq_one' ht, mul_one, mul_comm]

end Parametrization

section TwoSigns

local notation "shiftR" => Row5ThreeMellinClosurePush.step

local notation "R" => permTorusMat K permRr
local notation "D" => maskMat K true false

private def signWeight (t x : Kˣ) : ℝ := χ (x.val * (1 - t.val * x.val))

private theorem twoSignTrace (t u v : Kˣ) :
    (D * shiftR t * (D * shiftR u * shiftR v)).trace =
      (∑ x, signWeight t x * hits false t u v x) - χ (1 - t.val) * missZ t u := by
  have e (x : Kˣ) : (D * shiftR t * (D * shiftR u * shiftR v)) x x =
      signWeight t x * (shiftR t * (shiftR u * shiftR v)) x x := by
    rw [Matrix.mul_apply, Matrix.mul_apply, mul_sum]
    refine sum_congr rfl fun y _ => ?_
    rw [Matrix.mul_assoc]
    simp only [maskMat, Matrix.diagonal_mul, maskVal, ↓reduceIte, Bool.false_eq_true, mul_one]
    by_cases hy : y.val = 1 - t.val * x.val
    · simp only [signWeight, ← quadraticChar_mul_real, ← hy]
      ring
    simp [Row5ThreeMellinClosurePush.step, hy]
  have h (x : Kˣ) := stepEntry false t u v x
  have ez : signWeight t t⁻¹ = 0 := by
    simp [signWeight]
  have eo : signWeight t 1 = χ (1 - t.val) := by simp [signWeight]
  simp only [Row5ThreeMellinClosurePush.turn, Bool.false_eq_true, ↓reduceIte] at h
  simp only [Matrix.trace, Matrix.diag_apply, e, h, mul_sub, sum_sub_distrib, mul_ite,
    mul_zero, sum_ite_eq', mem_univ, ↓reduceIte, ez, eo, zero_mul, sub_zero]

private theorem degenerate_eq (hq : Fintype.card K % 4 = 1) (t : Kˣ) :
    (∑ x, signWeight t x) = -χ t.val := by
  have e := sum_units_eq_sub (fun x : K => χ (x * (1 - t.val * x)))
  unfold signWeight
  simp only [e, zero_mul, quadraticChar_zero, Int.cast_zero, sub_zero]
  have h (x : K) : χ (x * (1 - t.val * x)) =
      χ t.val * χ (x * (x - t.val⁻¹)) := by
    dsimp only
    rw [quadraticChar_mul_real, ← quadraticChar_neg_real hq (t.val * _)]
    congr 2
    field_simp
    ring
  simp_rw [h, ← mul_sum, sum_quadraticChar_mul_sub hq (inv_ne_zero t.ne_zero), mul_neg,
    mul_one]

private def firstSign (v u : Kˣ) : ℝ := χ (1 - v.val + u.val * v.val)
private def secondSign (v t : Kˣ) : ℝ := χ (1 - t.val + t.val * v.val)

/-- The common denominator disappears from the quadratic character of the product. -/
private theorem signedHits (hq : Fintype.card K % 4 = 1) (t u v : Kˣ) :
    (∑ x, signWeight t x * hits false t u v x) =
      firstSign v u * secondSign v t +
      (if v = -(t * u)⁻¹ then -χ t.val else 0) := by
  let a := 1 + t.val * u.val * v.val
  let c := 1 - v.val + u.val * v.val
  have ha : a = 0 ↔ v = -(t * u)⁻¹ := by
    rw [show a = 1 + t.val * u.val * v.val from rfl, add_comm, add_eq_zero_iff_eq_neg,
      ← Units.val_mul, ← Units.val_mul, ← Units.val_one (α := K), ← Units.val_neg,
      Units.val_inj, ← eq_inv_mul_iff_mul_eq, mul_neg_one]
  have hd : a - t.val * c = 1 - t.val + t.val * v.val := by unfold a c; ring
  have he (x : Kˣ) : signWeight t x * hits false t u v x =
      if a * x.val = c then signWeight t x else 0 := by
    simp only [hits, Row5ThreeMellinClosurePush.turn, Bool.false_eq_true, ↓reduceIte,
      mul_ite, mul_one, mul_zero]
    apply if_congr _ rfl rfl
    unfold a c
    constructor <;> intro h <;> linear_combination h
  simp_rw [he]
  rw [firstSign, secondSign, quadraticChar_mul_real, ← hd]
  change _ = χ (c * (a - t.val * c)) + _
  by_cases hz : a = 0
  · dsimp only
    rw [ite_eq_left (ha.mp hz), hz, show c * (0 - t.val * c) = -(t.val * c ^ 2) by ring,
      quadraticChar_neg_real hq]
    by_cases h : c = 0
    · simpa [h] using degenerate_eq hq t
    rw [map_mul, quadraticChar_sq_one' h, mul_one, add_neg_cancel]
    simp [Ne.symm h]
  rw [ite_eq_right (mt ha.mpr hz), add_zero]
  have hh (x : K) : a * x = c ↔ x = c / a := by
    rw [eq_div_iff hz, mul_comm]
  let F := fun x : K => if a * x = c then χ (x * (1 - t.val * x)) else 0
  change (∑ x : Kˣ, F x.val) = _
  rw [sum_units_eq_sub F, show F 0 = 0 by simp [F], sub_zero]
  simp only [F, hh, sum_ite_eq', mem_univ, ↓reduceIte]
  rw [show c * (a - t.val * c) = a ^ 2 * (c / a * (1 - t.val * (c / a))) by
    field_simp, map_mul _ (a ^ 2), quadraticChar_sq_one' hz, one_mul]

private def leftSum (f : Kˣ → ℝ) (v : Kˣ) := ∑ t, f t * secondSign v t
private def rightSum (g : Kˣ → ℝ) (v : Kˣ) := ∑ u, g u * firstSign v u

private theorem expandTwoSigns (hq : Fintype.card K % 4 = 1) (f g h : Kˣ → ℝ) :
    (D * (convMat f * R) * (D * (convMat g * R) * (convMat h * R))).trace =
      (∑ v, h v * (leftSum f v * rightSum g v)) -
      (∑ t, wt true t.val * f t * ∑ u, g u * h (-(t * u)⁻¹)) -
      (∑ t, f t * ∑ u, g u * (χ (1 - t.val) * missZ t u)) * ∑ v, h v := by
  have e (t u v : Kˣ) :
      (D * shiftR t * (D * shiftR u * shiftR v)).trace =
        firstSign v u * secondSign v t +
        (if v = -(t * u)⁻¹ then -χ t.val else 0) - χ (1 - t.val) * missZ t u := by
    rw [twoSignTrace, signedHits hq]
  simp only [expandR, Matrix.sum_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_sum,
    Matrix.trace_smul, smul_eq_mul, e, mul_sum, mul_sub, mul_add, sum_sub_distrib,
    sum_add_distrib]
  rw [sub_eq_add_neg (∑ v, h v * (leftSum f v * rightSum g v))]
  congr 1
  · congr 1
    · refine sum_congr rfl fun v _ => ?_
      simp only [leftSum, rightSum, mul_sum, sum_mul]
      refine sum_congr rfl fun u _ => sum_congr rfl fun t _ => ?_
      ring
    rw [sum_comm]
    simp only [← sum_neg_distrib]
    rw [sum_comm (f := fun t u : Kˣ =>
      -(wt true t.val * f t * (g u * h (-(t * u)⁻¹))))]
    refine sum_congr rfl fun u _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun t _ => ?_
    simp only [mul_ite, mul_zero, sum_ite_eq', mem_univ, ↓reduceIte, wt]
    ring
  simp only [sum_mul]
  refine sum_congr rfl fun v _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun t _ => sum_congr rfl fun u _ => ?_
  ring

variable {f g h : Kˣ → ℝ} {A B C L : ℝ}

private theorem abs_char_unit {x : K} (hx : x ≠ 0) : |χ x| = 1 := by
  have he : (quadraticChar K x : ℝ) ^ 2 = 1 := by exact_mod_cast quadraticChar_sq_one hx
  rw [← sq_abs] at he
  dsimp only
  nlinarith [abs_nonneg (quadraticChar K x : ℝ)]

private theorem abs_entry (hf : Quartet.matOpNormLe (convMat f) A) (x : Kˣ) :
    |f x| ≤ A := by
  apply le_of_sq_le_sq _ hf.1
  rw [sq_abs]
  exact (single_le_sum (f := fun y => f y ^ 2) (fun _ _ => sq_nonneg _) (mem_univ x)).trans
    (sum_sq_le_of_matOpNormLe_convMat hf)

private theorem subsample (hq : Fintype.card K % 4 = 1)
    (hf : Quartet.matOpNormLe (convMat f) A)
    (a : Kˣ → K) (ha : Function.Injective a) (b : Kˣ → ℝ)
    (he : ∀ v : Kˣ, v ≠ 1 → |b v| = |confSum f (a v)|) :
    ∑ v ∈ univ.erase 1, b v ^ 2 ≤ q * A ^ 2 := by
  calc
    _ = ∑ v ∈ univ.erase 1, confSum f (a v) ^ 2 := by
      refine sum_congr rfl fun v hv => ?_
      rw [← sq_abs, he v (mem_erase.mp hv).1, sq_abs]
    _ ≤ _ := by
      rw [← sum_image (f := fun y => confSum f y ^ 2) ha.injOn]
      exact (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)).trans
        (confEnergy hq hf)

private theorem main_le (hq : Fintype.card K % 4 = 1)
    (hf : Quartet.matOpNormLe (convMat f) A) (hg : Quartet.matOpNormLe (convMat g) B)
    (hh : Quartet.matOpNormLe (convMat h) C) (hl : 0 ≤ L) (hs : ∀ v ≠ 1, |h v| ≤ L) :
    |∑ v, h v * (leftSum f v * rightSum g v)| ≤ A * B * C + q * (A * B * L) := by
  have ha := hf.1
  have hb := hg.1
  have h₁ : |leftSum f 1| ≤ A := by
    simpa [leftSum, secondSign] using abs_sum_le_of_matOpNormLe_convMat hf
  have h₂ : |rightSum g 1| ≤ B := by
    simpa [rightSum, firstSign, wt, mul_comm] using
      abs_sum_le_of_matOpNormLe_convMat (masked_conv_norm true hg)
  have le₁ : ∑ v ∈ univ.erase 1, leftSum f v ^ 2 ≤ q * A ^ 2 := by
    refine subsample hq hf (fun v => (1 - v.val)⁻¹)
      (fun _ _ he => Units.ext (sub_right_injective (inv_injective he))) _ ?_
    intro v hv
    have hn : 1 - v.val ≠ 0 := sub_ne_zero.mpr (fun e => hv (Units.ext e.symm))
    have e : leftSum f v = χ (1 - v.val) * confSum f (1 - v.val)⁻¹ := by
      rw [leftSum, confSum, mul_sum]
      refine sum_congr rfl fun t _ => ?_
      simp only [secondSign, ← mul_assoc, quadraticChar_mul_real]
      rw [mul_comm (f t), mul_sub, mul_inv_cancel₀ hn]
      ring_nf
    rw [e, abs_mul, abs_char_unit hn, one_mul]
  have le₂ : ∑ v ∈ univ.erase 1, rightSum g v ^ 2 ≤ q * B ^ 2 := by
    refine subsample hq hg (fun v => 1 - v.val⁻¹)
      (fun _ _ he => Units.ext (inv_injective (sub_right_injective he))) _ ?_
    intro v _
    have e : rightSum g v = χ (-v.val) * confSum g (1 - v.val⁻¹) := by
      rw [rightSum, confSum, mul_sum]
      refine sum_congr rfl fun u _ => ?_
      simp only [firstSign, ← mul_assoc, quadraticChar_mul_real]
      rw [mul_comm (g u), show -v.val * (1 - v.val⁻¹ - u.val) =
        1 - v.val + u.val * v.val by field_simp; ring]
    rw [e, abs_mul, abs_char_unit (neg_ne_zero.mpr v.ne_zero), one_mul]
  rw [← add_sum_erase _ _ (mem_univ 1)]
  refine (abs_add_le ..).trans (add_le_add ?_ ?_)
  · rw [abs_mul, abs_mul, mul_comm _ C]
    exact mul_le_mul (abs_entry hh _) (mul_le_mul h₁ h₂ (by positivity) ha)
      (by positivity) hh.1
  have he : ∑ v ∈ univ.erase 1, |leftSum f v| * |rightSum g v| ≤ q * A * B := by
    apply le_of_sq_le_sq _ (by positivity)
    refine (sum_mul_sq_le_sq_mul_sq ..).trans ?_
    simp only [sq_abs]
    exact (mul_le_mul le₁ le₂ (by positivity) (by positivity)).trans_eq (by ring)
  refine (abs_sum_le_sum_abs ..).trans (le_trans ?_
    ((mul_le_mul_of_nonneg_left he hl).trans_eq (by ring)))
  rw [mul_sum]
  refine sum_le_sum fun v hv => ?_
  rw [abs_mul, abs_mul]
  exact mul_le_mul_of_nonneg_right (hs v (mem_erase.mp hv).1) (by positivity)

/-- Two signs on successive rows suffice to eliminate the affine spike.
Only the block on the unsigned row needs pointwise control. -/
theorem abs_trace_two_signs (hq : Fintype.card K % 4 = 1)
    (hf : Quartet.matOpNormLe (convMat f) A) (hg : Quartet.matOpNormLe (convMat g) B)
    (hh : Quartet.matOpNormLe (convMat h) C) (hl : 0 ≤ L) (hs : ∀ v ≠ 1, |h v| ≤ L) :
    |(D * (convMat f * R) * (D * (convMat g * R) * (convMat h * R))).trace| ≤
      3 * A * B * C + q * (A * B * L) := by
  have h₁ := productSum (masked_conv_norm true hf) hg hh
  have h₂ : |∑ t, f t * ∑ u, g u * (χ (1 - t.val) * missZ t u)| ≤ A * B := by
    have e := matching hf hg (fun t => 1 - t.val) (fun u => u.val⁻¹)
      (fun _ _ he => Units.ext (sub_right_injective he)) (fun _ _ he => Units.ext
        (inv_injective he)) (fun t _ => χ (1 - t.val)) zero_le_one
      (fun t u he => by rw [he]; exact (abs_char_unit (inv_ne_zero u.ne_zero)).le)
    simpa only [missZ, mul_ite, mul_one, mul_zero] using e
  rw [expandTwoSigns hq]
  refine (abs_sub ..).trans ((add_le_add_left (abs_sub ..) _).trans ?_)
  rw [abs_mul]
  exact (add_le_add (add_le_add (main_le hq hf hg hh hl hs) h₁)
    (mul_le_mul h₂ (abs_sum_le_of_matOpNormLe_convMat hh) (abs_nonneg _)
      (mul_nonneg hf.1 hg.1))).trans_eq (by ring)

end TwoSigns

section Masks

local notation "R" => permTorusMat K permRr
local notation "D" => fun i : Bool => maskMat K i false

/-- The bits next to a reflection combine in opposite order. -/
def before (a b : Bits) := xor a.1 b.2

def after (a b : Bits) := xor a.2 b.1

/-- The sign on the row of a block after transporting both neighboring masks. -/
def rowSign (j : Bool) (p : OpenPath) (i : Bool) :=
  xor (xor j (parity charBit p)) i

private theorem undo (i : Bool) : D i * D i = 1 := by
  cases i
  · simp [Row5RuleAndCenterClosing.maskMat_false_false]
  exact maskMat_d0_mul_self

private theorem signedBlock (hq : Fintype.card K % 4 = 1)
    (j : Bool) {p : OpenPath} (hp : Pure p) (hi : parity invBit p = false) (i : Bool) :
    ∃ f, D j * evalOpenPath K hq p * D i = D (rowSign j p i) * convMat f ∧
      Quartet.matOpNormLe (convMat f) (openPathNormBound p) ∧
      ∀ v ≠ 1, |f v| ≤ 10 * 20 ^ wordComplexity p / Real.sqrt q := by
  let a := rowSign j p i
  have hd (b : Bool) : Cov false b (D b) := by
    cases b <;> exact cov_letter hq (s := .det (.mask _ false)) trivial
  have hc := cov_path hq hp
  rw [hi] at hc
  have hc' := (hd a).mul (((hd j).mul hc).mul (hd i))
  change Cov false (xor a a) _ at hc'
  rw [Bool.xor_self] at hc'
  have he := convolution_of_balanced hc'
  refine ⟨fun t => (D a * (D j * evalOpenPath K hq p * D i)) 1 t, ?_, ?_, ?_⟩
  · rw [← he]
    change _ = D a * _
    rw [← Matrix.mul_assoc, undo, Matrix.one_mul]
  · rw [← he]
    have hn (b : Bool) := matOpNormLe_maskMat K b false
    simpa using Quartet.matOpNormLe_mul (hn a) (Quartet.matOpNormLe_mul
      (Quartet.matOpNormLe_mul (hn j) (matOpNormLe_evalOpenPath_uncond hq p)) (hn i))
  intro v hv
  have e (b : Bool) (x : Kˣ) : |maskVal K b false x| = 1 := by
    cases b <;> simp only [maskVal, Bool.false_eq_true, ↓reduceIte, mul_one, abs_one]
    exact abs_char_unit x.ne_zero
  simp only [maskMat, Matrix.diagonal_mul, Matrix.mul_diagonal, abs_mul, e, one_mul, mul_one]
  exact abs_evalOpenPath_one_off_one hq hp v hv

/-- All six masks are allowed. Up to cyclic rotation, even parity means the last
row has no sign and the first two rows have the same sign. -/
def IsEvenMaskedTriple := RotClosure fun w =>
  ∃ (p r s : OpenPath) (a b c d e f : Bits),
    w = p ++ maskedFlank a (some permRr) b ++ r ++ maskedFlank c (some permRr) d ++
      s ++ maskedFlank e (some permRr) f ∧
    Pure p ∧ Pure r ∧ Pure s ∧
    parity invBit p = false ∧ parity invBit r = false ∧ parity invBit s = false ∧
    rowSign (after e f) p (before a b) = rowSign (after a b) r (before c d) ∧
    rowSign (after c d) s (before e f) = false

private theorem unsignedOrTwo (hq : Fintype.card K % 4 = 1)
    {f g h : Kˣ → ℝ} {A B C L : ℝ} (i : Bool)
    (hf : Quartet.matOpNormLe (convMat f) A) (hg : Quartet.matOpNormLe (convMat g) B)
    (hh : Quartet.matOpNormLe (convMat h) C) (hl : 0 ≤ L) (hs : ∀ v ≠ 1, |h v| ≤ L) :
    |(D i * convMat f * R * (D i * convMat g * R) * (D false * convMat h * R)).trace| ≤
      5 * A * B * C + q * (A * B * L) := by
  simp only [Row5RuleAndCenterClosing.maskMat_false_false, Matrix.one_mul]
  cases i
  · simp only [Row5RuleAndCenterClosing.maskMat_false_false, Matrix.one_mul, ← Matrix.mul_assoc]
    exact abs_trace_three_reflections hf hg hh hl hs
  have hb := abs_trace_two_signs hq hf hg hh hl hs
  simp only [Matrix.mul_assoc] at hb ⊢
  exact hb.trans (by linarith [mul_nonneg (mul_nonneg hf.1 hg.1) hh.1])

private theorem maskedEstimate (hq : Fintype.card K % 4 = 1)
    (p r s : OpenPath) (a b c d e f : Bits)
    (hp : Pure p) (hr : Pure r) (hs : Pure s)
    (ip : parity invBit p = false) (ir : parity invBit r = false) (is' : parity invBit s = false)
    (he : rowSign (after e f) p (before a b) = rowSign (after a b) r (before c d))
    (hz : rowSign (after c d) s (before e f) = false) :
    let w := p ++ maskedFlank a (some permRr) b ++ r ++ maskedFlank c (some permRr) d ++
      s ++ maskedFlank e (some permRr) f
    |openPathNormTrace K hq w| ≤ 20 * 64 ^ wordComplexity w / Real.sqrt q := by
  intro w
  obtain ⟨x, hx, nx, -⟩ := signedBlock hq (after e f) hp ip (before a b)
  obtain ⟨y, hy, ny, -⟩ := signedBlock hq (after a b) hr ir (before c d)
  obtain ⟨z, hz', nz, off⟩ := signedBlock hq (after c d) hs is' (before e f)
  rw [he] at hx
  rw [hz] at hz'
  have h := unsignedOrTwo hq (rowSign (after a b) r (before c d)) nx ny nz (by positivity) off
  rw [← hx, ← hy, ← hz'] at h
  have et : |(evalOpenPath K hq w).trace| ≤
      5 * openPathNormBound p * openPathNormBound r * openPathNormBound s +
        q * (openPathNormBound p * openPathNormBound r *
          (10 * 20 ^ wordComplexity s / Real.sqrt q)) := by
    simp only [w, evalOpenPath_append, Row5SalieMaskedHyperbolaClosurePush.evalFlank,
      Option.getD_some, bridgeR_eq hq, ← Matrix.mul_assoc]
    rw [Matrix.trace_mul_comm _ (D (xor e.2 f.1))]
    simpa only [before, after, Matrix.mul_assoc] using h
  rw [openPathNormTrace, abs_div, abs_of_pos card_units_real_pos]
  refine (div_le_div_of_nonneg_right et card_units_real_pos.le).trans ?_
  let A := openPathNormBound p
  let B := openPathNormBound r
  let C := openPathNormBound s
  let L : ℝ := 20 ^ wordComplexity s
  have ha : 0 ≤ A := nx.1
  have hb : 0 ≤ B := ny.1
  have hc : 0 ≤ C := nz.1
  have hl : 0 ≤ L := by unfold L; positivity
  have aux {T : ℝ} (ht : 0 ≤ T) (ht' : T ≤ 64 ^ wordComplexity s) :
      A * B * T ≤ 64 ^ wordComplexity w := by
    refine (mul_le_mul (mul_le_mul (openPathNormBound_le p).2 (openPathNormBound_le r).2
      hb (by positivity)) ht' ht (by positivity)).trans ?_
    rw [← pow_add, ← pow_add]
    simp only [w, wordComplexity_append]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have h₁ := aux hc (openPathNormBound_le s).2
  have h₂ := aux hl (pow_le_pow_left₀ (by norm_num) (by norm_num) _)
  refine le_trans (b := (7 * (A * B * C) + 13 * (A * B * L)) / Real.sqrt q) ?_ ?_
  · convert scaleEstimate hq (mul_nonneg (mul_nonneg ha hb) hc)
      (mul_nonneg (mul_nonneg ha hb) hl) using 1
    unfold A B C L
    ring
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)

theorem openWordCancellationOn_evenMaskedTriple :
    OpenWordCancellationOn IsEvenMaskedTriple := by
  apply openWordCancellationOn_rotClosure
  refine ⟨20, 64, by norm_num, by norm_num, ?_⟩
  rintro w ⟨p, r, s, a, b, c, d, e, f, rfl, hp, hr, hs, ip, ir, is', he, hz⟩ K _ _ _ hq _
  exact maskedEstimate hq p r s a b c d e f hp hr hs ip ir is' he hz

end Masks

section Residual

/-- Combine both previous reductions with the even sign estimate. -/
def IsPostWave61ResidualMellinOnlyPath (w : OpenPath) : Prop :=
  IsPostWave60ResidualMellinOnlyPath w ∧ ¬ IsAllMaskedTwoPermCut w ∧ ¬ IsEvenMaskedTriple w

theorem cliqueBound_c68634297_of_marginal_and_postWave61Residual
    (hmarg : Mellin.MellinMarginalStmt)
    (hres : OpenWordCancellationOn IsPostWave61ResidualMellinOnlyPath) :
    paleyCliqueConst ≤ ((Real.sqrt (4 * (35330 / 100000 : ℝ) / 3) : ℝ) : EReal) ∧
      Real.sqrt (4 * (35330 / 100000 : ℝ) / 3) < (68634297 / 100000000 : ℝ) := by
  apply cliqueBound_c68634297_of_marginal_and_postWave60Residual hmarg
  refine (openWordCancellationOn_or openWordCancellationOn_allMaskedTwoPermCut
    (openWordCancellationOn_or openWordCancellationOn_evenMaskedTriple hres)).mono fun w hw => ?_
  by_cases ht : IsAllMaskedTwoPermCut w
  · exact .inl ht
  by_cases he : IsEvenMaskedTriple w
  · exact .inr (.inl he)
  exact .inr (.inr ⟨hw, ht, he⟩)

private def statementOf {P : Prop} (_ : P) : Prop := P

-- Check the exact rational statement independently of the decimal conversion.
example (hmarg : Mellin.MellinMarginalStmt)
    (hres : OpenWordCancellationOn IsPostWave61ResidualMellinOnlyPath) :
    statementOf (cliqueBound_c68634297_of_marginal_and_postWave61Residual hmarg hres) =
    (paleyCliqueConst ≤ ((Real.sqrt (4 * (35330 / 100000 : ℝ) / 3) : ℝ) : EReal) ∧
      Real.sqrt (4 * (35330 / 100000 : ℝ) / 3) < (68634297 / 100000000 : ℝ)) := rfl

theorem cliqueBound_c68634297_of_marginal_and_postWave61Residual_decimal
    (hmarg : Mellin.MellinMarginalStmt)
    (hres : OpenWordCancellationOn IsPostWave61ResidualMellinOnlyPath) :
    paleyCliqueConst ≤ ((Real.sqrt (4 * (0.35330 : ℝ) / 3) : ℝ) : EReal) ∧
      Real.sqrt (4 * (0.35330 : ℝ) / 3) < 0.68634297 :=
  frozen_decimal_iff.mpr
    (cliqueBound_c68634297_of_marginal_and_postWave61Residual hmarg hres)

/-- Both nontrivial signs are present after moving the masks past the reflections. -/
abbrev twoSignPath : OpenPath :=
  [.mellin 2 0, .det (.perm permRr), .det (.mask true false),
    .mellin 2 0, .det (.perm permRr), .mellin 2 0, .det (.perm permRr),
    .det (.mask true false)]

theorem twoSignPath_closed :
    IsMellinOnlyPath twoSignPath ∧ AdmissibleOpenPath twoSignPath ∧
    IsEvenMaskedTriple twoSignPath ∧ ¬ IsPostWave61ResidualMellinOnlyPath twoSignPath := by
  have hp : Pure [.mellin 2 0] := by
    simp [Row5PureCovariantMarginalClosure.Pure, IsOddInvDilationLetter]
  have hc : IsEvenMaskedTriple twoSignPath :=
    RotClosure.self ⟨[.mellin 2 0], [.mellin 2 0], [.mellin 2 0],
      blank, (true, false), blank, blank, blank, (true, false), rfl, hp, hp, hp,
      rfl, rfl, rfl, rfl, rfl⟩
  refine ⟨fun s hs d h => by subst h; simp at hs, ?_, hc, fun h => h.2.2 hc⟩
  refine ⟨⟨_, List.mem_cons_self, rfl⟩, ?_⟩
  simp only [AdmissibleFrom, isOutsidePairStabGap, inPairStabGap, List.nil_append]
  decide

/-- The last inversion of the twisted triple is still outside the affine cut. -/
abbrev postWave61WitnessPath := postWave59WitnessPath

theorem postWave61WitnessPath_survives :
    IsMellinOnlyPath postWave61WitnessPath ∧ AdmissibleOpenPath postWave61WitnessPath ∧
      IsPostWave61ResidualMellinOnlyPath postWave61WitnessPath := by
  obtain ⟨hm, ha, hw⟩ := postWave59WitnessPath_survives_60
  refine ⟨hm, ha, hw, postWave59WitnessPath_survives_60I.2.2.2, ?_⟩
  rintro ⟨x, y, he, p, r, s, a, b, c, d, e, f, eq, hp, hr, hs, -⟩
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
  have hz : z ∈ postWave61WitnessPath := by simp [postWave61WitnessPath, z]
  rw [he, List.mem_append, or_comm, ← List.mem_append, eq] at hz
  simp only [List.mem_append, hn hp, hn hr, hn hs, hb, or_self] at hz

end Residual

section IntegerSums

open MellinMultConv

/-- The integer model uses no Mellin characters, only signs in the ground field. -/
theorem kernel_two_zero_integer (hq : Fintype.card K % 4 = 1) (x : Kˣ) :
    AppendixASheaf.mellinKernel K hq 2 0 x =
      (convSquareInteger x : ℝ) / q ^ 2 - unitDelta x := by
  rw [(quadratic_kernels hq).1, Pi.sub_apply, convSquareInteger, Int.cast_sum, sum_div]
  congr 1
  refine sum_congr rfl fun s _ => ?_
  simp only [legendreKer, LegendreSecondMoment.legendreTraceSum, Int.cast_mul]
  ring

/-- The two coordinate-one points are at $2$ and $1/(2w)$. -/
def interior (w : K) :=
  (conicDomain w).filter fun t => t ≠ 2 ∧ 2 * w * t ≠ 1

def margin {T : Type} [CommRing T] (w t : T) :=
  t * conicV w t * (t - 2) * (2 * w * t - 1)

private theorem mem_interior (w t : K) : t ∈ interior w ↔ margin w t ≠ 0 := by
  simp [interior, conicDomain, margin, sub_eq_zero, and_assoc]

/-- The omitted roots of the denominator are counted over the ground field. -/
theorem card_interior (hk : ringChar K ≠ 2) {w : K}
    (hw : w ≠ 0) (he : 4 * w ≠ 1) :
    ((interior w).card : ℤ) = (Fintype.card K : ℤ) - 4 -
      quadraticChar K ((-(2 * w)) ^ 2 - 4 * w * 1) := by
  have h₂ := Ring.two_ne_zero hk
  have htw := mul_ne_zero h₂ hw
  have h (t : K) : (if t ∈ interior w then (1 : ℝ) else 0) =
      1 - (if t = 0 then 1 else 0) - (if t = 2 then 1 else 0) -
        (if t = (2 * w)⁻¹ then 1 else 0) -
        (if w * t ^ 2 + -(2 * w) * t + 1 = 0 then 1 else 0) := by
    rw [show w * t ^ 2 + -(2 * w) * t + 1 = conicV w t by unfold conicV; ring]
    have e : t = (2 * w)⁻¹ ↔ 2 * w * t = 1 := by
      rw [mul_eq_one_iff_inv_eq₀ htw, eq_comm]
    simp only [e]
    by_cases h₀ : t = 0
    · simp [h₀, mem_interior, margin, conicV, h₂.symm]
    by_cases h₁ : t = 2
    · have h₃ : 2 * w * 2 ≠ 1 := by rwa [show 2 * w * 2 = 4 * w by ring]
      simp [h₁, interior, h₂, h₃, show conicV w 2 = 1 by unfold conicV; ring]
    by_cases h₃ : 2 * w * t = 1
    · have hn : conicV w t ≠ 0 := by
        rw [conicV, h₃, sub_self, zero_add]
        exact mul_ne_zero hw (pow_ne_zero 2 h₀)
      simp [interior, h₃, h₀, h₁, hn]
    by_cases hn : conicV w t = 0 <;> simp [interior, conicDomain, h₀, h₁, h₃, hn]
  have h' := sum_congr (s₁ := univ) rfl (fun t _ => h t)
  simp only [sum_sub_distrib, quadratic_fiber_count hk hw, sum_const, card_univ,
    nsmul_eq_mul, mul_one, sum_ite_eq', mem_univ, ↓reduceIte, ← sum_filter,
    filter_mem_eq_inter, univ_inter] at h'
  apply Int.cast_injective (α := ℝ)
  push_cast
  rw [mul_one]
  linarith

/-- Clear the two denominators by one square before taking the quadratic character. -/
def legPoly {T : Type} [CommRing T] (a b z : T) :=
  (b - a) * (z * (z - 1) * (b * z - a))

def blockPoly {T : Type} [CommRing T] (a b x y z : T) :=
  x ^ 2 * legPoly x 1 y * legPoly a (b * x) z

def intBlock (e : ℕ) (a b : K) :=
  ∑ x : K, ∑ y : K, ∑ z : K, quadraticChar K (blockPoly a b x y z) ^ e

private def legRow (e : ℕ) (u : Kˣ) := ∑ z : K, quadraticChar K (legPoly u.val 1 z) ^ e

private theorem intBlock_units (e : ℕ) (he : e ≠ 0) (u : Kˣ) (b : K) (hb : b ≠ 0) :
    intBlock e (u.val * b) b = ∑ x : Kˣ, legRow e x * legRow e (u * x⁻¹) := by
  let F := fun x : K => ∑ y : K, ∑ z : K, quadraticChar K (blockPoly (u.val * b) b x y z) ^ e
  have h₀ : F 0 = 0 := by simp [F, blockPoly, he]
  have hs : ∑ x : Kˣ, F x.val = ∑ x, F x := by
    refine Fintype.sum_of_injective Units.val Units.val_injective _ _ (fun x hx => ?_)
      fun _ => rfl
    by_cases hx' : x = 0
    · exact hx' ▸ h₀
    exact (hx ⟨Units.mk0 x hx', rfl⟩).elim
  change ∑ x, F x = _
  rw [← hs]
  refine sum_congr rfl fun x _ => ?_
  unfold legRow
  rw [sum_mul_sum]
  refine sum_congr rfl fun y _ => sum_congr rfl fun z _ => ?_
  have hz : legPoly (u.val * b) (b * x.val) z =
      (b * x.val) ^ 2 * legPoly (u * x⁻¹).val 1 z := by
    rw [Units.val_mul, Units.val_inv_eq_inv_val]
    unfold legPoly
    field_simp
  rw [blockPoly, hz, map_mul, map_mul, quadraticChar_sq_one' x.ne_zero, one_mul,
    map_mul _ ((b * x.val) ^ 2), quadraticChar_sq_one' (mul_ne_zero hb x.ne_zero),
    one_mul, mul_pow]

private theorem intBlock_one (u : Kˣ) (b : K) (hb : b ≠ 0) :
    intBlock 1 (u.val * b) b = convSquareInteger u := by
  rw [intBlock_units _ one_ne_zero _ _ hb]
  simp only [convSquareInteger, legRow, legPoly, pow_one, one_mul, map_mul, mul_sum]

private theorem intBlock_two (u : Kˣ) (hu : u ≠ 1) (b : K) (hb : b ≠ 0) :
    intBlock 2 (u.val * b) b = (Fintype.card K - 3 : ℤ) ^ 3 := by
  have h (v : Kˣ) : legRow 2 v = if v = 1 then 0 else (Fintype.card K : ℤ) - 3 := by
    by_cases hv : v = 1
    · simp [legRow, hv, legPoly]
    have hn : 1 - v.val ≠ 0 := sub_ne_zero.mpr (fun e => hv (Units.ext e.symm))
    simp only [legRow, legPoly, map_mul _ (1 - v.val), one_mul, mul_pow _ _ 2,
      quadraticChar_sq_one hn, ite_eq_right hv]
    simpa only [LegendreSymEuler.cubic, map_mul, mul_pow] using LegendreSymEuler.sum_cubic_sq v hv
  rw [intBlock_units _ (by decide) _ _ hb]
  let C : ℤ := Fintype.card K - 3
  have eq (x : Kˣ) : legRow 2 x * legRow 2 (u * x⁻¹) =
      C ^ 2 - (if x = 1 then C ^ 2 else 0) - (if x = u then C ^ 2 else 0) := by
    simp only [h, mul_inv_eq_one]
    by_cases hx : x = 1
    · simp [hx, hu, Ne.symm hu]
    by_cases hx' : x = u
    · simp [hx', hu]
    simp [hx, hx', Ne.symm hx', C, sq]
  simp only [eq, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, sum_ite_eq',
    mem_univ, ↓reduceIte]
  have hc : (Fintype.card Kˣ : ℤ) = Fintype.card K - 1 := by
    rw [Fintype.card_units, Nat.cast_sub Fintype.card_pos, Nat.cast_one]
  rw [hc]
  unfold C
  ring

def rawSum (e : ℕ) (w : K) :=
  ∑ t ∈ interior w, intBlock e (w * t ^ 2) (conicV w t) * intBlock e (conicV w t) 1

/-- Integer numerator of the interior correlation of the two quadratic kernels. -/
def conicInteger (w : K) : ℤ := rawSum 1 w

private theorem at_interior {w : K} (hw : w ≠ 0) {t : K} (ht : t ∈ interior w) :
    ∃ u v : Kˣ, u.val = w * t ^ 2 / conicV w t ∧ v.val = conicV w t ∧ u ≠ 1 ∧ v ≠ 1 := by
  obtain ⟨hm, ht₂, ht₁⟩ := mem_filter.mp ht
  obtain ⟨ht₀, hv⟩ := (mem_filter.mp hm).2
  have h := mul_ne_zero hw ht₀
  refine ⟨Units.mk0 _ (div_ne_zero (mul_ne_zero hw (pow_ne_zero 2 ht₀)) hv),
    Units.mk0 _ hv, rfl, rfl, ?_, ?_⟩
  · intro hu
    have he := (div_eq_one_iff_eq hv).mp (congrArg Units.val hu)
    unfold conicV at he
    exact ht₁ (by linear_combination he)
  intro hv'
  have he : conicV w t = 1 := congrArg Units.val hv'
  exact mul_ne_zero h (sub_ne_zero.mpr ht₂) (by unfold conicV at he; linear_combination he)

private theorem support_count {w : K} (hw : w ≠ 0) :
    rawSum 2 w = (interior w).card * (Fintype.card K - 3 : ℤ) ^ 6 := by
  rw [rawSum, ← nsmul_eq_mul, ← sum_const]
  refine sum_congr rfl fun t ht => ?_
  obtain ⟨u, v, hu, hv, hu', hv'⟩ := at_interior hw ht
  have he : u.val * v.val = w * t ^ 2 := by
    rw [hu, hv, div_mul_cancel₀ _ (hv ▸ v.ne_zero)]
  rw [← hv, ← he, intBlock_two u hu' _ v.ne_zero,
    show intBlock 2 v.val 1 = _ by simpa using intBlock_two v hv' 1 one_ne_zero]
  ring

private def interiorTerm (f : Kˣ → ℝ) (w t : K) :=
  extendKernel f (w * t ^ 2 / conicV w t) * extendKernel f (conicV w t)

private theorem interior_eq (hq : Fintype.card K % 4 = 1) {w : K} (hw : w ≠ 0) :
    (∑ t ∈ interior w, interiorTerm (AppendixASheaf.mellinKernel K hq 2 0) w t) =
      (conicInteger w : ℝ) / q ^ 4 := by
  rw [conicInteger, rawSum, Int.cast_sum, sum_div]
  refine sum_congr rfl fun t ht => ?_
  obtain ⟨u, v, hu, hv, hu', hv'⟩ := at_interior hw ht
  have he : u.val * v.val = w * t ^ 2 := by
    rw [hu, hv, div_mul_cancel₀ _ (hv ▸ v.ne_zero)]
  have e : intBlock 1 v.val 1 = convSquareInteger v := by simpa using intBlock_one v 1 one_ne_zero
  rw [interiorTerm, ← hu, ← hv, extendKernel_unit, extendKernel_unit, kernel_two_zero_integer,
    kernel_two_zero_integer, ← he, intBlock_one u _ v.ne_zero, e, Int.cast_mul]
  simp only [unitDelta, hu', hv', ↓reduceIte, sub_zero]
  ring

end IntegerSums

section Interpolation

open NecklaceSealing MellinModTwoEuler FiniteField MvPolynomial

attribute [local instance] extensionFintype extensionDecidableEq

local notation "E" => PadicAlgCl 2
local notation "L" n:max => galoisExtension K n

def polynomial7 {T : Type} [CommRing T] (w : T) (a : Fin 7 → T) :=
  margin w (a 0) ^ 2 *
    (blockPoly (w * a 0 ^ 2) (conicV w (a 0)) (a 1) (a 2) (a 3) *
      blockPoly (conicV w (a 0)) 1 (a 4) (a 5) (a 6))

omit [Field K] [DecidableEq K] in
private theorem sum_cons {m : ℕ} (f : (Fin (m + 1) → K) → ℤ) :
    ∑ a, f a = ∑ x : K, ∑ a : Fin m → K, f (Fin.cons x a) := by
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (m + 1) => K)) f, Fintype.sum_prod_type]
  rfl

private theorem polynomial_sum (w : K) (e : ℕ) (he : e ≠ 0) :
    (∑ a : Fin 7 → K, quadraticChar K (polynomial7 w a) ^ e) = rawSum e w := by
  rw [sum_cons, rawSum]
  have H : interior w = univ.filter fun t => t ∈ interior w := by simp
  conv_rhs => rw [H, sum_filter]
  refine sum_congr rfl fun t _ => ?_
  simp only [mem_interior]
  split
  · rename_i ht
    simp only [sum_cons, Fintype.sum_unique, intBlock, sum_mul]
    simp only [mul_sum]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => sum_congr rfl fun z _ =>
      sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun c _ => ?_
    change quadraticChar K (margin w t ^ 2 * (blockPoly (w * t ^ 2) (conicV w t) x y z *
      blockPoly (conicV w t) 1 a b c)) ^ e = _
    rw [map_mul, quadraticChar_sq_one' ht, one_mul, map_mul, mul_pow]
  rename_i ht
  have hz := not_not.mp ht
  apply sum_eq_zero
  intro a _
  simp [polynomial7, hz, he]

private theorem interpolation {K : Type} [Field K] [Finite K]
    (w : K) [Fact (ringChar K ≠ 2)] :
    Vanishes (fun n => (conicInteger (algebraMap K (galoisExtension K n) w) : E) -
      (rawSum 2 (algebraMap K (galoisExtension K n) w) : E)) := by
  let P : MvPolynomial (Fin 7) K := polynomial7 (C w) X
  refine (affine_sign P).congr ?_
  intro n _
  have h (a : Fin 7 → galoisExtension K n) : aeval a P =
      polynomial7 (algebraMap K (galoisExtension K n) w) a := by
    simp only [P, polynomial7, margin, conicV, blockPoly, legPoly, map_mul, map_add, map_sub,
      map_pow, map_one, map_ofNat, aeval_X, aeval_C]
  rw [conicInteger, ← polynomial_sum _ 1 one_ne_zero, ← polynomial_sum _ 2 (by decide)]
  simp only [h, pow_one, Int.cast_sum, Int.cast_pow, sum_sub_distrib]

private def disc {T : Type} [CommRing T] (w : T) := (-(2 * w)) ^ 2 - 4 * w * 1

private theorem support_extension (hk : ringChar K ≠ 2) {w : K} (hw : w ≠ 0)
    (he : 4 * w ≠ 1) {n : ℕ} (hn : n ≠ 0) :
    (rawSum 2 (algebraMap K (L n) w) : E) =
      ((Fintype.card K : E) ^ n - 4 - (quadraticChar K (disc w) : E) ^ n) *
        ((Fintype.card K : E) ^ n - 3) ^ 6 := by
  let φ := algebraMap K (L n)
  have he' : 4 * φ w ≠ 1 := by
    simpa only [map_mul, map_ofNat] using (map_ne_one_iff _ φ.injective).mpr he
  have hk' : ringChar (L n) ≠ 2 := by rw [← Algebra.ringChar_eq K (L n)]; exact hk
  have hd : disc (φ w) = φ (disc w) := by simp [disc, map_ofNat]
  have hc : Fintype.card (L n) = Fintype.card K ^ n := by
    simpa only [Nat.card_eq_fintype_card] using nat_card_galoisExtension K n hn
  have hw' : φ w ≠ 0 := (map_ne_zero φ).mpr hw
  rw [support_count hw', card_interior hk' hw' he', hc]
  unfold disc at hd
  rw [hd, FourierGeom.quadratic_scalar hk, finrank_galoisExtension _ _ hn]
  push_cast
  rfl

private theorem extension_one (hk : ringChar K ≠ 2) (w : K) :
    conicInteger (algebraMap K (L 1) w) = conicInteger w := by
  let φ := algebraMap K (L 1)
  have hb : Function.Bijective φ := Algebra.finrank_eq_one_iff_bijective_algebraMap.mp
    (finrank_galoisExtension K 1 one_ne_zero)
  rw [conicInteger, conicInteger, ← polynomial_sum _ 1 one_ne_zero,
    ← polynomial_sum _ 1 one_ne_zero]
  symm
  refine Fintype.sum_equiv (Equiv.arrowCongr (Equiv.refl (Fin 7)) (Equiv.ofBijective φ hb))
    _ _ fun a => ?_
  have e : polynomial7 (φ w) (fun i => φ (a i)) = φ (polynomial7 w a) := by
    simp only [polynomial7, margin, blockPoly, legPoly, conicV, map_one, map_mul,
      map_ofNat, map_sub, map_add, map_pow]
  change _ = quadraticChar (L 1) (polynomial7 (φ w) (fun i => φ (a i))) ^ 1
  rw [e, FourierGeom.quadratic_scalar hk, finrank_galoisExtension _ _ one_ne_zero, pow_one, pow_one]

private theorem interpolation_data (hk : ringChar K ≠ 2) {w : K} (hw : w ≠ 0)
    (h₁ : w ≠ 1) (he : 4 * w ≠ 1) :
    ∃ f : ℕ → E, Series ⊤ f ∧ f 0 = -256 ∧ f 1 = conicInteger w ∧
      ∀ n, n ≠ 0 → f n = (conicInteger (algebraMap K (L n) w) : E) := by
  have : Fact (ringChar K ≠ 2) := ⟨hk⟩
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
  have pow (d : ℕ) : Series ⊤ (fun n => ((Fintype.card K : E) ^ n - 3) ^ d) := by
    induction d with
    | zero => simpa using const 1
    | succ d ih => simp_rw [pow_succ]; exact mul_series ih (hQ.sub (const 3))
  obtain ⟨g, hg, h₀, h⟩ := interpolation w
  let r := fun n => g n + ((Fintype.card K : E) ^ n - 4 -
    (quadraticChar K (disc w) : E) ^ n) * ((Fintype.card K : E) ^ n - 3) ^ 6
  have er (n : ℕ) (hn : n ≠ 0) : r n = (conicInteger (algebraMap K (L n) w) : E) := by
    unfold r
    simp only [h n hn, support_extension hk hw he hn, sub_add_cancel]
  refine ⟨r, hg.add (mul_series ((hQ.sub (const 4)).sub hX) (pow 6)), ?_, ?_, er⟩
  · norm_num [r, h₀]
  rw [er 1 one_ne_zero, extension_one hk]

open AlgebraicGeometry

/-- Numerator over the extension of degree $n$. Only positive degrees are used. -/
def conicExtension {F : Type} [Field F] [Finite F] (w : F) (n : ℕ) : ℤ :=
  letI : Fintype (galoisExtension F n) := @Fintype.ofFinite _ (Module.finite_of_finite F)
  letI : DecidableEq (galoisExtension F n) := Classical.decEq _
  conicInteger (algebraMap F (galoisExtension F n) w)

/-- An unconditional interpolation at degree zero. In particular any trace formula
for these integer sums has virtual rank $-256$ on the indicated open set. -/
theorem conicInteger_interpolation (hk : ringChar K ≠ 2) {w : K} (hw : w ≠ 0)
    (h₁ : w ≠ 1) (he : 4 * w ≠ 1) :
    ∃ S : Multiset (E × E), (∀ b ∈ S, b.2 ≠ 0) ∧
      (S.map Prod.fst).sum = -256 ∧ (S.map fun b => b.1 * b.2).sum = conicInteger w ∧
      ∀ n, n ≠ 0 → (S.map fun b => b.1 * b.2 ^ n).sum = (conicExtension w n : E) := by
  obtain ⟨f, ⟨S, hs, e⟩, h₀, h, hh⟩ := interpolation_data hk hw h₁ he
  refine ⟨S, fun b hb => (hs b hb).1, ?_, ?_, fun n hn => (e n).symm.trans (hh n hn)⟩
  · simpa using (e 0).symm.trans h₀
  simpa using (e 1).symm.trans h

/-- The rank is forced even if a proposed trace presentation has common summands. -/
theorem conicInteger_virtual_rank {F : Type} [Field F] [Finite F] (hk : ringChar F ≠ 2)
    {w : F} (hw : w ≠ 0) (h₁ : w ≠ 1) (he : 4 * w ≠ 1)
    (A B : FrobeniusModule.{1} E)
    (h : ∀ n : ℕ, n ≠ 0 → (conicExtension w n : E) =
      LinearMap.trace E _ (B.frobeniusEnd ^ n) - LinearMap.trace E _ (A.frobeniusEnd ^ n)) :
    Module.finrank E A.carrier = Module.finrank E B.carrier + 256 := by
  classical
  let := Fintype.ofFinite F
  obtain ⟨f, hf, h₀, -, hh⟩ := interpolation_data hk hw h₁ he
  have ht (M : FrobeniusModule.{1} E) := Series.trace M (R := ⊤) (fun _ _ => trivial)
  have eq := hf.eq_zero ((ht B).sub (ht A)) (fun n hn => (hh n hn).trans (h n hn))
  simp only [h₀, pow_zero, Module.End.one_eq_id, LinearMap.trace_id] at eq
  have heq : (Module.finrank E A.carrier : E) = Module.finrank E B.carrier + 256 := by
    linear_combination eq
  exact_mod_cast heq

/-- A curve calculation has two relevant degrees. We allow a top cohomology
term of rank up to $8^2$, provided it too satisfies the weight bound.
No dimension bound is needed on the negative term. -/
def ConicTraceModel {F : Type} [Field F] [Finite F] (w : F) : Prop :=
  ∃ (ι : E →+* ℂ) (A B : FrobeniusModule.{1} E),
    A.HasWeightsAtMost ι (Nat.card F) 7 ∧ B.HasWeightsAtMost ι (Nat.card F) 7 ∧
    Module.finrank E B.carrier ≤ 64 ∧
    ∀ n : ℕ, n ≠ 0 → (conicExtension w n : E) =
      LinearMap.trace E _ (B.frobeniusEnd ^ n) - LinearMap.trace E _ (A.frobeniusEnd ^ n)

theorem abs_conicInteger_of_model (hk : ringChar K ≠ 2) {w : K} (hw : w ≠ 0)
    (h₁ : w ≠ 1) (he : 4 * w ≠ 1) (h : ConicTraceModel w) :
    |(conicInteger w : ℝ)| ≤ 384 * q ^ 3 * Real.sqrt q := by
  obtain ⟨ι, A, B, ha, hb, hr, h⟩ := h
  have heq := conicInteger_virtual_rank hk hw h₁ he A B h
  have hd : (Module.finrank E B.carrier : ℝ) + Module.finrank E A.carrier ≤ 384 := by
    exact_mod_cast (show Module.finrank E B.carrier + Module.finrank E A.carrier ≤ 384 by omega)
  have hx : (conicInteger w : E) =
      LinearMap.trace E _ (B.frobeniusEnd ^ 1) - LinearMap.trace E _ (A.frobeniusEnd ^ 1) :=
    (congrArg (Int.cast : ℤ → E) (extension_one hk w).symm).trans (h 1 one_ne_zero)
  have ht := (norm_sub_le ..).trans (add_le_add
    (hb.norm_map_trace_frobeniusEnd_pow_le 1) (ha.norm_map_trace_frobeniusEnd_pow_le 1))
  rw [← map_sub, ← hx, map_intCast, ← add_mul, Nat.card_eq_fintype_card, pow_one,
    show (7 : ℝ) / 2 = (↑(3 : ℕ) : ℝ) + 1 / 2 by norm_num,
    Real.rpow_add (by positivity), Real.rpow_natCast, ← Real.sqrt_eq_rpow] at ht
  simpa [mul_assoc] using ht.trans (mul_le_mul_of_nonneg_right hd (by positivity))

end Interpolation

section Cohomology

open AlgebraicGeometry CategoryTheory WeilSheaf QuadraticKummer TameCurveBound
open NecklaceSealing MellinModTwoEuler FiniteField MvPolynomial

attribute [local instance] extensionFintype extensionDecidableEq

local notation "E" => PadicAlgCl 2
local notation "L" n:max => galoisExtension K n
local notation "B" => Spec (CommRingCat.of K)
local notation "V" => 𝔸(Fin 7; B)

/-- One parameter and two triples of integration variables. -/
def conicPolynomial (w : K) : MvPolynomial (Fin 7) K := polynomial7 (C w) X

def conicSection (w : K) : Γ(V, ⊤) :=
  eval₂Hom ((V ↘ B).appTop.hom.comp (Scheme.ΓSpecIso (.of K)).inv.hom)
    (AffineSpace.coord B) (conicPolynomial w)

abbrev conicOpen (w : K) := (V).basicOpen (conicSection w)

variable (w : K)

local notation "U" => Scheme.Opens.toScheme (conicOpen w)

instance : IsAffine U := (isAffineOpen_top (V)).basicOpen _

instance : QuasiCompact (U ↘ B) :=
  (quasiCompact_iff_compactSpace _).mpr inferInstance

instance : LocallyOfFiniteType (U ↘ B) :=
  inferInstanceAs (LocallyOfFiniteType ((conicOpen w).ι ≫ (V) ↘ B))

instance : IsSeparated (U ↘ B) :=
  inferInstanceAs (IsSeparated ((conicOpen w).ι ≫ (V) ↘ B))

def conicMap : U ⟶ gmScheme K :=
  gmOfUnit K _ ((V).isUnit_ι_appTop_basicOpen (conicSection w))

instance : (conicMap w).IsOver B := by unfold conicMap; infer_instance

omit [DecidableEq K]

variable [Fact (ringChar K ≠ 2)]

/-- Quadratic line on the complement of the zero locus of the seven-variable polynomial. -/
def conicSheaf := quadraticKummerPullback 2 (conicMap w)

theorem conic_trace_formula {n : ℕ} (hn : n ≠ 0) :
    altTrace (conicSheaf w) n = (conicExtension w n : E) := by
  let P := conicPolynomial w
  let e : (U ↘ B).fieldPoints (L n) ≃ {x : Fin 7 → L n // aeval x P ≠ 0} := domainPoints P (L n)
  let := Fintype.ofEquiv _ e.symm
  have he (x : Fin 7 → L n) : aeval x P = polynomial7 (algebraMap K (L n) w) x := by
    simp only [P, conicPolynomial, polynomial7, margin, conicV, blockPoly, legPoly, map_mul,
      map_add, map_sub, map_pow, map_one, map_ofNat, aeval_X, aeval_C]
  have hs : (conicExtension w n : E) = ∑ x : Fin 7 → L n,
      (quadraticChar (L n) (aeval x P) : E) := by
    change (conicInteger (algebraMap K (L n) w) : E) = _
    rw [conicInteger, ← polynomial_sum _ 1 one_ne_zero, Int.cast_sum]
    simp only [he, pow_one]
  rw [hs, altTrace_pos _ hn]
  rw [finsum_eq_sum_of_fintype]
  conv_rhs => rw [← Fintype.sum_subtype_add_sum_subtype (fun v => aeval v P ≠ 0)]
  rw [Finset.sum_eq_zero (s := (univ : Finset {v : Fin 7 → L n // ¬aeval v P ≠ 0}))
    (fun i _ => by simp [not_not.mp i.property]), add_zero]
  refine Fintype.sum_equiv e _ _ fun x => ?_
  have hx : (gmPointsEquiv K _ ((conicMap w).mapFieldPoints (L n) x)).val =
      aeval (e x).val P := by
    rw [gmPointsEquiv_val, Scheme.Hom.mapFieldPoints_coe, Scheme.Hom.comp_appTop,
      CommRingCat.comp_apply]
    unfold conicMap
    rw [gmOfUnit_coord]
    exact eval_polyFn P ((conicOpen w).ι.mapFieldPoints _ x)
  rw [conicSheaf, traceFunction_quadraticKummerPullback _ _ hn, hx]

/-- The compactly supported Euler characteristic is uniform on the regular locus. -/
theorem conic_euler (h₀ : w ≠ 0) (h₁ : w ≠ 1) (he : 4 * w ≠ 1) :
    compactlySupportedEulerChar (conicSheaf w) = -256 := by
  classical
  obtain ⟨f, hf, h, -, hs⟩ := interpolation_data Fact.out h₀ h₁ he
  have eq := (geometric_series (conicSheaf w)).eq_zero hf
    (fun n hn => (conic_trace_formula w hn).trans (hs n hn).symm)
  rw [altTrace_zero, h] at eq
  exact_mod_cast eq

theorem conic_weights (ι : E →+* ℂ) (i : ℤ) :
    ((conicSheaf w).compactlySupportedCohomology i).HasWeightsAtMost ι (Nat.card K) i := by
  have hw := isMixedOfWeightsAtMost_toComplex_of_isPunctuallyPureOfWeight
    (isPunctuallyPureOfWeight_quadraticKummerPullback 2 (conicMap w) ι)
  have ht := hw.hasWeightsAtMostOver_compactlySupportedCohomology i
  rw [zero_add] at ht
  exact ht

/-- A sufficient condition on the cohomology of the explicit quadratic line.
The degree-eight term can contain lower-weight boundary contributions. -/
def ConicCohomologyBound : Prop :=
  (∀ i : ℤ, i ≠ 7 → i ≠ 8 →
    Subsingleton ((conicSheaf w).compactlySupportedCohomology i).carrier) ∧
  Module.finrank E ((conicSheaf w).compactlySupportedCohomology 8).carrier ≤ 64 ∧
  ∃ ι : E →+* ℂ, ((conicSheaf w).compactlySupportedCohomology 8).HasWeightsAtMost ι
    (Nat.card K) 7

theorem conicTraceModel_of_cohomology (h : ConicCohomologyBound w) : ConicTraceModel w := by
  obtain ⟨hc, hr, ι, h₈⟩ := h
  refine ⟨ι, (conicSheaf w).compactlySupportedCohomology 7,
    (conicSheaf w).compactlySupportedCohomology 8, by simpa using conic_weights w ι 7,
    h₈, hr, fun n hn => ?_⟩
  rw [← conic_trace_formula w hn, altTrace,
    finsum_eq_sum_of_support_subset _ (s := {7, 8})]
  · norm_num [sub_eq_neg_add]
  intro i hi
  by_contra hn
  simp only [SetLike.mem_coe, mem_insert, mem_singleton, not_or] at hn
  have := hc i hn.1 hn.2
  exact hi (by simp only [LinearMap.trace_eq_zero_of_subsingleton, smul_zero])

end Cohomology

section Witness

private theorem witnessNorm (hq : Fintype.card K % 4 = 1) :
    Quartet.matOpNormLe (convMat (AppendixASheaf.mellinKernel K hq 2 0)) 3 := by
  have h := matOpNormLe_mellinOp_uncond hq 2 0
  rw [mellinOp_eq_convMat_mellinKernel] at h
  norm_num at h
  exact h

private theorem identityBound (hq : Fintype.card K % 4 = 1) :
    |AppendixASheaf.mellinKernel K hq 2 0 1| ≤ 3 / q := by
  rw [← openPathNormTrace_mellin, openPathNormTrace_mellin_two_zero, abs_div, abs_neg,
    abs_of_nonneg (by positivity : 0 ≤ 2 * q + 3), abs_of_nonneg (by positivity : 0 ≤ q ^ 2)]
  have h := five_le_card hq
  field_simp
  linarith

/-- The two punctures contribute at most $18/q$, including when they coincide. -/
theorem conicMass_integer_error (hq : Fintype.card K % 4 = 1) {w : K} (hw : w ≠ 0) :
    let k := AppendixASheaf.mellinKernel K hq 2 0
    |conicMass k k w - χ w * ((conicInteger w : ℝ) / q ^ 4)| ≤ 18 / q := by
  intro k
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
  have hb (t : K) (ht : t ∈ S) : |interiorTerm k w t| ≤ 9 / q := by
    obtain ⟨ht, he⟩ := mem_filter.mp ht
    obtain ⟨ht₀, hv⟩ := (mem_filter.mp ht).2
    let v := Units.mk0 _ hv
    let u := Units.mk0 _ (div_ne_zero (mul_ne_zero hw (pow_ne_zero 2 ht₀)) hv)
    change |extendKernel k u.val * extendKernel k v.val| ≤ _
    rw [extendKernel_unit, extendKernel_unit, abs_mul]
    have a (x : Kˣ) : |k 1| * |k x| ≤ 9 / q :=
      (mul_le_mul (identityBound hq) (abs_entry (witnessNorm hq) x) (abs_nonneg _)
        (by positivity)).trans_eq (by ring)
    by_cases e : t = 2
    · have ev : v = 1 := by
        apply Units.ext
        change conicV w t = 1
        rw [e, conicV]
        ring
      rw [ev, mul_comm]
      exact a _
    have e' : 2 * w * t = 1 := Classical.byContradiction fun hn => he ⟨e, hn⟩
    have eu : u = 1 := by
      apply Units.ext
      change w * t ^ 2 / conicV w t = 1
      rw [div_eq_one_iff_eq hv, conicV, e', sub_self, zero_add]
    rw [eu]
    exact a _
  rw [conicMass_eq_correlation hq k k hw, ← mul_sub, abs_mul, abs_char_unit hw, one_mul,
    ← interior_eq hq hw]
  have es : conicCorrelation k k w = (∑ t ∈ interior w, interiorTerm k w t) +
      ∑ t ∈ S, interiorTerm k w t :=
    (sum_filter_add_sum_filter_not (conicDomain w) (fun t => t ≠ 2 ∧ 2 * w * t ≠ 1)
      (interiorTerm k w)).symm
  rw [es, add_sub_cancel_left]
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum hb).trans ?_)
  rw [sum_const, nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right (show (S.card : ℝ) ≤ 2 by exact_mod_cast hc)
    (by positivity : 0 ≤ 9 / q)).trans_eq (by ring)

/-- A trace model suffices on each regular conic. -/
theorem abs_conicMass_of_model (hq : Fintype.card K % 4 = 1)
    {w : K} (hw : w ≠ 0) (h₁ : w ≠ 1) (he : 4 * w ≠ 1) (h : ConicTraceModel w) :
    let k := AppendixASheaf.mellinKernel K hq 2 0
    |conicMass k k w| ≤ 402 / Real.sqrt q := by
  intro k
  have hi := abs_conicInteger_of_model (Basic.ringChar_ne_two_of_card_mod_four hq)
    hw h₁ he h
  have hp : 0 < q := by positivity
  have hs : 0 < Real.sqrt q := by positivity
  have hq' := five_le_card hq
  have hb : 18 / q ≤ 18 / Real.sqrt q := by
    apply div_le_div_of_nonneg_left (by norm_num) hs
    nlinarith [Real.sq_sqrt hp.le]
  have hh := conicMass_integer_error hq hw
  dsimp only at hh
  have h' := (abs_sub_abs_le_abs_sub _ _).trans hh
  rw [sub_le_iff_le_add] at h'
  refine h'.trans ?_
  rw [abs_mul, abs_char_unit hw, one_mul, abs_div, abs_of_nonneg (by positivity : 0 ≤ q ^ 4)]
  have hd := div_le_div_of_nonneg_right hi (by positivity : 0 ≤ q ^ 4)
  have e : 384 * q ^ 3 * Real.sqrt q / q ^ 4 = 384 / Real.sqrt q := by
    field_simp
    nlinarith [Real.sq_sqrt hp.le]
  rw [e] at hd
  exact (add_le_add hb hd).trans_eq (by ring)

private theorem exceptional_card (K : Type) [Field K] [DecidableEq K] :
    ({0, 1, (4 : K)⁻¹} : Finset K).card ≤ 3 :=
  (card_insert_le ..).trans (Nat.succ_le_succ card_le_two)

/-- All three exceptional parameters together contribute at most $972$. -/
theorem sum_sq_conicMass_of_model (hq : Fintype.card K % 4 = 1)
    (h : ∀ w : K, w ≠ 0 → w ≠ 1 → 4 * w ≠ 1 → ConicTraceModel w) :
    let k := AppendixASheaf.mellinKernel K hq 2 0
    ∑ w, conicMass k k w ^ 2 ≤ 404 ^ 2 := by
  intro k
  let S : Finset K := {0, 1, (4 : K)⁻¹}
  have h₄ := four_ne (Ring.two_ne_zero (Basic.ringChar_ne_two_of_card_mod_four hq))
  have hp : 0 < q := by positivity
  have hb (w : K) : conicMass k k w ^ 2 ≤ 402 ^ 2 / q + if w ∈ S then 324 else 0 := by
    by_cases hs : w ∈ S
    · rw [ite_eq_left hs]
      refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
      have h' : |conicMass k k w| ≤ 18 := by
        exact (abs_conicMass_le hq (witnessNorm hq) (witnessNorm hq) w).trans_eq (by norm_num)
      exact (sq_le_sq.mpr (h'.trans (le_abs_self _))).trans_eq (by norm_num)
    rw [ite_eq_right hs, add_zero]
    simp only [S, mem_insert, mem_singleton, not_or] at hs
    have he : 4 * w ≠ 1 := fun e => hs.2.2 ((mul_eq_one_iff_inv_eq₀ h₄).mp e).symm
    have h' := abs_conicMass_of_model hq hs.1 hs.2.1 he (h w hs.1 hs.2.1 he)
    refine (sq_le_sq.mpr (h'.trans (le_abs_self _))).trans_eq ?_
    rw [div_pow, Real.sq_sqrt hp.le]
  refine (sum_le_sum fun w _ => hb w).trans ?_
  simp only [sum_add_distrib, ← sum_filter, filter_mem_eq_inter, univ_inter, sum_const,
    card_univ, nsmul_eq_mul, mul_div_cancel₀ _ hp.ne']
  have hc : (S.card : ℝ) ≤ 3 := by exact_mod_cast exceptional_card K
  linarith

/-- For small fields the individual operator bounds suffice for this energy threshold. -/
theorem sum_sq_conicMass_small (hq : Fintype.card K % 4 = 1) (hs : Fintype.card K ≤ 503) :
    let k := AppendixASheaf.mellinKernel K hq 2 0
    ∑ w, conicMass k k w ^ 2 ≤ 404 ^ 2 := by
  intro k
  have h (w : K) : conicMass k k w ^ 2 ≤ (18 : ℝ) ^ 2 := by
    apply sq_le_sq.mpr
    exact (abs_conicMass_le hq (witnessNorm hq) (witnessNorm hq) w).trans (by norm_num)
  refine (sum_le_sum fun w _ => h w).trans ?_
  rw [sum_const, card_univ, nsmul_eq_mul]
  linarith [show q ≤ 503 by exact_mod_cast hs]

local notation "turnR" => Row5ThreeMellinClosurePush.orient

/-- The first block can have arbitrary degree. The other two carry the conic mass. -/
def IsInvertedQuadraticPair := RotClosure fun w =>
  ∃ (p : OpenPath) (i j k b : Bool),
    w = p ++ [markStep (turnR i j), .mellin 2 0, markStep (turnR j k), .mellin 2 0,
      markStep (turnR k (!b))] ∧ Row5ArbitraryDegreeMobiusClosurePush.Balanced (xor b i) p

theorem witness_invertedPair : IsInvertedQuadraticPair postWave59WitnessPath := by
  refine RotClosure.self ⟨[.mellin 2 0], false, false, false, false, ?_, ?_⟩
  · simp [postWave59WitnessPath, markStep, Row5ThreeMellinClosurePush.orient]
  intro F _ _ _ hF
  exact cov_path hF (w := [.mellin 2 0]) (by simp [IsOddInvDilationLetter])

private theorem orientedPair (hq : Fintype.card K % 4 = 1)
    (i j k b : Bool) {X : Matrix Kˣ Kˣ ℝ} {A : ℝ} (hx : Cov (xor b i) false X)
    (ha : Quartet.matOpNormLe X A)
    (he : let f := AppendixASheaf.mellinKernel K hq 2 0
          ∑ w, conicMass f f w ^ 2 ≤ 404 ^ 2) :
    |(X * permTorusMat K (turnR i j) * mellinOp K hq 2 0 *
      permTorusMat K (turnR j k) * mellinOp K hq 2 0 *
      permTorusMat K (turnR k (!b))).trace| ≤ 431 * A * Real.sqrt q := by
  obtain ⟨f, ef, hf⟩ := straightBlock hq b i hx ha
  have h := abs_trace_three_reflections_inv hq hf (witnessNorm hq) (witnessNorm hq)
  have ho := Real.sqrt_le_iff.mpr (And.intro (by norm_num : (0 : ℝ) ≤ 404) he)
  have ha' := ha.1
  have hs : 1 ≤ Real.sqrt q := Real.one_le_sqrt.mpr (by linarith [five_le_card hq])
  have hn := h.trans (show _ ≤ 431 * A * Real.sqrt q by
    nlinarith [mul_le_mul_of_nonneg_left ho (show 0 ≤ Real.sqrt q * A by positivity)])
  rw [← ef, ← mellinOp_eq_convMat_mellinKernel] at hn
  have ej : swapEnds K (!b) = permTorusMat K permRj * swapEnds K b := by
    cases b
    · simp [swapEnds, Row5PunctureAndRuleCombinatorics.permTorusMat_one]
    simp only [Bool.not_true, swapEnds, Bool.false_eq_true, ↓reduceIte,
      Row5PunctureAndRuleCombinatorics.permTorusMat_one]
    exact permJ_mul_permJ.symm
  simp only [orient_eq, ej, ← Matrix.mul_assoc]
  rw [Matrix.trace_mul_comm _ (swapEnds K b)]
  have expand (a : Bool) (Y : Matrix Kˣ Kˣ ℝ) :
      swapEnds K a * (mellinOp K hq 2 0 * (swapEnds K a * Y)) =
        mellinOp K hq 2 0 * Y := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, fixMellin]
  simp only [Matrix.mul_assoc, expand]
  simpa only [Matrix.mul_assoc] using hn

/-- The spectral hypothesis is needed only for the two repeated kernels. -/
theorem openWordCancellationOn_invertedQuadraticPair_of_model
    (h : ∀ (F : Type) [Field F] [Fintype F], Fintype.card F % 4 = 1 → 3 < ringChar F →
      503 < Fintype.card F → ∀ w : F, w ≠ 0 → w ≠ 1 → 4 * w ≠ 1 → ConicTraceModel w) :
    OpenWordCancellationOn IsInvertedQuadraticPair := by
  apply openWordCancellationOn_rotClosure
  refine ⟨431 * (5 / 4), 64, by norm_num, by norm_num, ?_⟩
  rintro w ⟨p, i, j, k, b, rfl, hp⟩ F _ _ _ hF hchar
  have hb := orientedPair hF i j k b (hp F hF) (matOpNormLe_evalOpenPath_uncond hF p) (by
    rcases le_or_gt (Fintype.card F) 503 with hs | hs
    · exact sum_sq_conicMass_small hF hs
    exact sum_sq_conicMass_of_model hF (h F hF hchar hs))
  rw [openPathNormTrace, abs_div, abs_of_pos card_units_real_pos]
  simp only [evalOpenPath_append, evalOpenPath, markStep, evalOpenLetter, evalDetLetter,
    Matrix.mul_one, ← Matrix.mul_assoc]
  refine (div_le_div_of_nonneg_right hb card_units_real_pos.le).trans ?_
  rw [card_units_real hF, mul_div_assoc, wordComplexity_append]
  have hpos := (openPathNormBound_le p).1
  refine (mul_le_mul_of_nonneg_left (sqrt_div_card_sub_one_le hF) (by positivity)).trans ?_
  rw [← mul_div_assoc, mul_right_comm]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact (openPathNormBound_le p).2.trans (pow_le_pow_right₀ (by norm_num) (by omega))

theorem openWordCancellation_postWave59WitnessPath_of_model
    (h : ∀ (F : Type) [Field F] [Fintype F], Fintype.card F % 4 = 1 → 3 < ringChar F →
      503 < Fintype.card F → ∀ w : F, w ≠ 0 → w ≠ 1 → 4 * w ≠ 1 → ConicTraceModel w) :
    OpenWordCancellationOn (fun w => w = postWave59WitnessPath) :=
  (openWordCancellationOn_invertedQuadraticPair_of_model h).mono
    (by rintro _ rfl; exact witness_invertedPair)

/-- The required cohomology bounds concern one quadratic line on an explicit affine open. -/
theorem openWordCancellation_postWave59WitnessPath_of_cohomology
    (h : ∀ (F : Type) [Field F] [Fintype F] [Fact (ringChar F ≠ 2)],
      Fintype.card F % 4 = 1 → 3 < ringChar F → 503 < Fintype.card F →
      ∀ w : F, w ≠ 0 → w ≠ 1 → 4 * w ≠ 1 → ConicCohomologyBound w) :
    OpenWordCancellationOn (fun w => w = postWave59WitnessPath) := by
  apply openWordCancellation_postWave59WitnessPath_of_model
  intro F _ _ hF hchar hs w hw h₁ he
  have : Fact (ringChar F ≠ 2) := ⟨Basic.ringChar_ne_two_of_card_mod_four hF⟩
  exact conicTraceModel_of_cohomology w (h F hF hchar hs w hw h₁ he)

end Witness

section Curve

open AlgebraicGeometry CategoryTheory Polynomial QuadraticKummer WeilQuadraticPolyBound
open FiniteField MellinModTwoEuler MellinMultConv NecklaceSealing WeilSheaf TameCurveBound

attribute [local instance] extensionFintype extensionDecidableEq

local notation "E" => PadicAlgCl 2
local notation "L" n:max => galoisExtension K n
local notation "B" => Spec (CommRingCat.of K)

variable (w : K)
omit [DecidableEq K]

/-- The polynomial cutting out the finite punctures of the parameter line. -/
def curveP := margin (C w) X

local notation "D" => polyOpen (curveP w)
local notation "U" => Scheme.Opens.toScheme (D)

section Maps
omit [Fintype K]

private lemma curveP_ne (hk : (2 : K) ≠ 0) : curveP w ≠ 0 := by
  have hv : conicV (C w) X ≠ 0 := by
    intro h
    simpa [conicV] using congrArg (Polynomial.eval 0) h
  have he : 2 * C w * X - 1 ≠ 0 := by
    intro h
    simpa using congrArg (Polynomial.eval 0) h
  have h₂ : X - 2 ≠ (0 : K[X]) := by
    intro h
    simpa [hk] using congrArg (Polynomial.eval 0) h
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero X_ne_zero hv) h₂) he

theorem coord_units :
    IsUnit ((D).ι.appTop (polySection (X : K[X]))) ∧
    IsUnit ((D).ι.appTop (polySection (conicV (C w) X))) := by
  have h := isUnit_polySection (D) (curveP w) le_rfl
  unfold curveP margin polySection at *
  rw [eval₂_mul, eval₂_mul, eval₂_mul, map_mul, map_mul, map_mul] at h
  have h' := isUnit_of_mul_isUnit_left (isUnit_of_mul_isUnit_left h)
  exact ⟨isUnit_of_mul_isUnit_left h', isUnit_of_mul_isUnit_right h'⟩

def curveV : U ⟶ gmScheme K :=
  gmOfUnitPoly (D) _ (coord_units w).2

def curveU (hw : w ≠ 0) : U ⟶ gmScheme K :=
  gmOfUnit K (((D).ι.appTop (polySection (C w * X ^ 2))) *
    ↑(coord_units w).2.unit⁻¹) (by
      apply IsUnit.mul _ (Units.isUnit _)
      have hc := (isUnit_iff_ne_zero.mpr hw).map
        (((affineLine K ↘ B).appTop.hom.comp (Scheme.ΓSpecIso (.of K)).inv.hom))
      rw [polySection, eval₂_mul, eval₂_C, eval₂_pow, map_mul, map_pow]
      exact (hc.map (D).ι.appTop.hom).mul ((coord_units w).1.pow 2))

instance : (curveV w).IsOver B := by unfold curveV; infer_instance
instance (hw : w ≠ 0) : (curveU w hw).IsOver B := by unfold curveU; infer_instance

private lemma curve_coords (hw : w ≠ 0) {T : Type} [Field T] [Algebra K T]
    (x : (U ↘ B).fieldPoints T) :
    let t := lineValue (D) x
    let a := algebraMap K T w
    let u := gmPointsEquiv K T ((curveU w hw).mapFieldPoints T x)
    let v := gmPointsEquiv K T ((curveV w).mapFieldPoints T x)
    u.val * v.val = a * t ^ 2 ∧ v.val = conicV a t := by
  intro t a u v
  constructor
  · unfold u v
    rw [gmPointsEquiv_val, gmPointsEquiv_val, Scheme.Hom.mapFieldPoints_coe,
      Scheme.Hom.mapFieldPoints_coe, Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop,
      CommRingCat.comp_apply, CommRingCat.comp_apply, curveU, curveV, gmOfUnitPoly,
      gmOfUnit_coord, gmOfUnit_coord, ← map_mul, ← map_mul, mul_assoc,
      IsUnit.val_inv_mul, mul_one]
    exact (eval_polySection (C w * X ^ 2) T ((D).ι.mapFieldPoints T x)).trans
      (by simp [t, a, lineValue])
  unfold v curveV
  rw [gmOfUnitPoly_value]
  simp [t, a, conicV, map_ofNat]

end Maps

variable [Fact (ringChar K ≠ 2)] (ι : E →+* ℂ)

def squareSheaf (K : Type) [Field K] [Fintype K] [Fact (ringChar K ≠ 2)]
    (ι : E →+* ℂ) :=
  (WeilComplex.homologySheaf 1).obj (rawProduct K ι 2 0 0)

def leftFactor (hw : w ≠ 0) := (upperStar (curveU w hw)).obj (squareSheaf K ι)
def rightFactor := (upperStar (curveV w)).obj (squareSheaf K ι)

def curveTensor (hw : w ≠ 0) (hl : (leftFactor w ι hw).IsLisse) :=
  (leftFactor w ι hw).tensorObj (rightFactor w ι) hl

theorem curveTensor_mixed (hw : w ≠ 0) (hl : (leftFactor w ι hw).IsLisse) :
    (curveTensor w ι hw hl).IsMixedOfWeightsAtMost ι (-2) := by
  have ht : (squareSheaf K ι).IsMixedOfWeightsAtMost ι (-1) := by
    have h := mixed_rawProduct (K := K) ι 2 0 0 1
    norm_num at h
    exact h
  rw [show (-2 : ℝ) = -1 + -1 by norm_num]
  exact (ht.upperStar (curveU w hw)).tensorObj hl (ht.upperStar (curveV w))

private lemma square_value (hq : Fintype.card K % 4 = 1) {n : ℕ} (hn : n ≠ 0)
    (x : (gmScheme K ↘ B).fieldPoints (L n))
    (hx : gmPointsEquiv K (L n) x ≠ 1) :
    (squareSheaf K ι).traceFunction n x * (Fintype.card (L n) : E) ^ 2 =
      -(convSquareInteger (gmPointsEquiv K (L n) x) : E) := by
  let u := gmPointsEquiv K (L n) x
  have h := square_integer_trace ι hq hn u
  rw [square_off_one ι hq hn u hx, map_neg,
    Complex.ofReal_div, Complex.ofReal_intCast, Complex.ofReal_pow, Complex.ofReal_natCast,
    eq_div_iff (by positivity)] at h
  have eq : gmPoint K n u = x := Equiv.symm_apply_apply _ _
  rw [eq] at h
  apply ι.injective
  rw [map_mul, map_pow, map_natCast, map_neg, map_intCast]
  rw [neg_mul] at h
  rw [← h, neg_neg]
  rfl

omit [Fintype K] [Fact (ringChar K ≠ 2)] in
private lemma param_mem {T : Type} [Field T] [Fintype T] [DecidableEq T] [Algebra K T]
    (t : T) : aeval t (curveP w) ≠ 0 ↔ t ∈ interior (algebraMap K T w) := by
  rw [mem_interior]
  simp only [curveP, margin, conicV, map_mul, map_sub, map_add, map_one, map_ofNat,
    map_pow, aeval_X, aeval_C]

/-- On the open curve each factor is the negative of its integer sum divided by $q^2$. -/
theorem curveTensor_trace (hw : w ≠ 0) (hl : (leftFactor w ι hw).IsLisse)
    (hq : Fintype.card K % 4 = 1) {n : ℕ} (hn : n ≠ 0) :
    altTrace (curveTensor w ι hw hl) n * ((Nat.card K : E) ^ n) ^ 4 =
      (conicExtension w n : E) := by
  classical
  let e := polyOpenPointsEquiv (curveP w) (L n)
  let a := algebraMap K (L n) w
  have hc : (Nat.card K : E) ^ n = Fintype.card (L n) := by
    rw [← Nat.card_eq_fintype_card, nat_card_galoisExtension K n hn, Nat.cast_pow]
  rw [hc, altTrace_pos _ hn, ← finsum_comp_equiv e.symm, finsum_eq_sum_of_fintype,
    sum_mul]
  change _ = (rawSum 1 a : E)
  rw [rawSum, Int.cast_sum]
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
  have h₁ := square_value ι hq hn ((curveU w hw).mapFieldPoints _ x) (by rwa [eu])
  have h₂ := square_value ι hq hn ((curveV w).mapFieldPoints _ x) (by rwa [ev])
  rw [eu] at h₁
  rw [ev] at h₂
  have h₃ : intBlock 1 v.val 1 = convSquareInteger v := by
    simpa using intBlock_one v 1 one_ne_zero
  change (curveTensor w ι hw hl).traceFunction n x * _ =
    ((intBlock 1 (a * t.val ^ 2) (conicV a t.val) * intBlock 1 (conicV a t.val) 1 : ℤ) : E)
  rw [curveTensor, traceFunction_tensorObj, leftFactor, rightFactor, traceFunction_upperStar,
    traceFunction_upperStar, ← hv, ← hu₂, intBlock_one u _ v.ne_zero, h₃, Int.cast_mul,
    ← neg_mul_neg (convSquareInteger u : E), ← h₁, ← h₂]
  ring

open PreGaloisCategory Scheme.FiniteEtale

/-- Top cohomology is a quotient of an eight by eight tensor product, up to twist. -/
theorem curveTensor_rank_two (hw : w ≠ 0) (hl : (leftFactor w ι hw).IsLisse)
    (hr : (rightFactor w ι).IsLisse) (hq : Fintype.card K % 4 = 1) :
    Module.finrank E ((curveTensor w ι hw hl).compactlySupportedCohomology 2).carrier ≤ 64 := by
  have := geometricallyConnected_polyOpen _ (curveP_ne w (Ring.two_ne_zero Fact.out))
  have := nonempty_polyOpen _ (curveP_ne w (Ring.two_ne_zero Fact.out))
  have : IsCurve (U ↘ B) :=
    { krullDim_le_one := by
        exact_mod_cast topologicalKrullDim_le_of_smoothOfRelativeDimension (U ↘ B) 1 }
  obtain ⟨s⟩ := (U ↘ B).nonempty_algebraicClosure_point
  obtain ⟨G, _, _⟩ := exists_isFundamentalGroup s
  let W := WeilGroup.ofFundamentalGroup (U ↘ B) s G
  obtain ⟨e, hs, ht⟩ := W.exists_equivalence_isLisse_compactlySupportedCohomology_two 2
  let F := curveTensor w ι hw hl
  have hf : F.IsLisse := hl.tensorObj hr
  obtain ⟨x⟩ := W.nonempty_finitePoints
  obtain ⟨es, -⟩ := hs ⟨F, hf⟩ x
  obtain ⟨et, -⟩ := ht ⟨F, hf⟩
  have := Module.Finite.equiv es
  have h : Module.finrank E (F.compactlySupportedCohomology 2).carrier ≤
      Module.finrank E (F.stalk x).carrier := by
    rw [et.finrank_eq, es.finrank_eq]
    exact Submodule.finrank_quotient_le _
  refine h.trans ?_
  unfold F curveTensor
  rw [KatzMC.finrank_stalk_tensorObj, leftFactor, rightFactor, finrank_stalk_upperStar,
    finrank_stalk_upperStar]
  exact Nat.mul_le_mul (rawProduct_square_rank_le ι hq _) (rawProduct_square_rank_le ι hq _)

private lemma curveTensor_expansion (hw : w ≠ 0) (hl : (leftFactor w ι hw).IsLisse)
    (hr : (rightFactor w ι).IsLisse) (hq : Fintype.card K % 4 = 1) {n : ℕ} (hn : n ≠ 0) :
    let H := fun i => ((curveTensor w ι hw hl).compactlySupportedCohomology i).tateTwist
      (Nat.card K) (-4)
    (conicExtension w n : E) = LinearMap.trace E _ ((H 2).frobeniusEnd ^ n) -
      LinearMap.trace E _ ((H 1).frobeniusEnd ^ n) := by
  intro H
  have := geometricallyConnected_polyOpen _ (curveP_ne w (Ring.two_ne_zero Fact.out))
  have ht : (curveTensor w ι hw hl).IsLisse := hl.tensorObj hr
  rw [← curveTensor_trace w ι hw hl hq hn, altTrace,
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
  have := (curveTensor w ι hw hl).subsingleton_compactlySupportedCohomology_of_notMem ht hn
  exact hi (by simp only [LinearMap.trace_eq_zero_of_subsingleton, smul_zero])

/-- It suffices to exclude weight zero in the normalized top cohomology of the curve. -/
def CurveCondition (w : K) (hw : w ≠ 0) : Prop :=
  ∃ (ι : E →+* ℂ) (hl : (leftFactor w ι hw).IsLisse),
    (rightFactor w ι).IsLisse ∧
    ((curveTensor w ι hw hl).compactlySupportedCohomology 2).HasWeightsAtMost ι (Nat.card K) (-1)

theorem conicTraceModel_of_curve (hw : w ≠ 0) (hq : Fintype.card K % 4 = 1)
    (hc : CurveCondition w hw) : ConicTraceModel w := by
  obtain ⟨j, hl, hr, ht⟩ := hc
  let H := fun i => (curveTensor w j hw hl).compactlySupportedCohomology i
  have hm := (WeilComplex.isMixedOfWeightsAtMost_toComplex_iff _).mpr
    (curveTensor_mixed w j hw hl)
  have h₁ : (H 1).HasWeightsAtMost j (Nat.card K) (-1) := by
    have h := hm.hasWeightsAtMostOver_compactlySupportedCohomology 1
    norm_num at h
    exact h
  refine ⟨j, (H 1).tateTwist (Nat.card K) (-4), (H 2).tateTwist (Nat.card K) (-4), ?_, ?_,
    curveTensor_rank_two w j hw hl hr hq, fun _ hn =>
      curveTensor_expansion w j hw hl hr hq hn⟩
  · convert h₁.tateTwist Nat.card_pos (-4) using 1
    norm_num
  convert ht.tateTwist Nat.card_pos (-4) using 1
  norm_num

/-- The one-variable route uses the two actual pullbacks of the convolution square. -/
theorem openWordCancellation_postWave59WitnessPath_of_curve
    (h : ∀ (F : Type) [Field F] [Fintype F] [Fact (ringChar F ≠ 2)],
      Fintype.card F % 4 = 1 → 3 < ringChar F → 503 < Fintype.card F →
      ∀ (w : F) (hw : w ≠ 0), w ≠ 1 → 4 * w ≠ 1 → CurveCondition w hw) :
    OpenWordCancellationOn (fun w => w = postWave59WitnessPath) := by
  apply openWordCancellation_postWave59WitnessPath_of_model
  intro F _ _ hF hchar hs w hw h₁ he
  have : Fact (ringChar F ≠ 2) := ⟨Basic.ringChar_ne_two_of_card_mod_four hF⟩
  exact conicTraceModel_of_curve w hw hF (h F hF hchar hs w hw h₁ he)

/-- A local test. Only eigenvalues shared by every rational stalk can contribute.
It is enough to check the intersection for any subset of the rational points. -/
def StalkCondition (hw : w ≠ 0) : Prop :=
  ∃ (j : E →+* ℂ) (hl : (leftFactor w j hw).IsLisse), (rightFactor w j).IsLisse ∧
    ∀ b : E, (∀ x : (U).finitePoints, (U ↘ B).degreeOver x.val = 1 →
      ((curveTensor w j hw hl).stalk x).frobeniusEnd.HasEigenvalue b) →
      ‖j b‖ ≤ (Nat.card K : ℝ) ^ ((-3 : ℝ) / 2)

theorem curveCondition_of_stalk (hw : w ≠ 0) (h : StalkCondition w hw) :
    CurveCondition w hw := by
  obtain ⟨j, hl, hr, ht⟩ := h
  refine ⟨j, hl, hr, ?_⟩
  have := nonempty_polyOpen _ (curveP_ne w (Ring.two_ne_zero Fact.out))
  have : GeometricallyIrreducible (U ↘ B) :=
    GeometricallyIrreducible.comp_of_isOpenImmersion (D).ι (affineLine K ↘ B)
  have := Scheme.Hom.irreducibleSpace_geometricFiber (U ↘ B)
  let F := curveTensor w j hw hl
  have hf : F.IsLisse := hl.tensorObj hr
  have hg : (F.geometricCoinvariants hf).HasWeightsAtMost j (Nat.card K) (-3) := by
    intro b hb
    apply ht
    intro x hx
    let G := F.dual hf
    have he := FrobeniusModule.hasEigenvalue_inv_of_hasEigenvalue_dual
      (M := G.globalSections) hb
    obtain ⟨a, ha⟩ := he.exists_hasEigenvector
    rw [Module.End.hasEigenvector_iff, Module.End.mem_eigenspace_iff] at ha
    obtain ⟨ha, ha₀⟩ := ha
    have hb' : b⁻¹ ≠ 0 := by
      intro hz
      rw [hz, zero_smul] at ha
      exact ha₀ (G.globalSections.frobenius.injective (ha.trans (map_zero _).symm))
    let c := Units.mk0 _ hb'
    let u := homOfGlobalSection G c a ha
    have hu : u ≠ 0 := homOfGlobalSection_ne_zero G c a ha ha₀
    obtain ⟨e⟩ := nonempty_equiv_stalk_dual hf x
    have he' := e.hasEigenvalue (Row5TwoUShiftedLegendre.twist_eigen G hf.dual c u hu x hx)
    have ht' := FrobeniusModule.hasEigenvalue_inv_of_hasEigenvalue_dual he'
    simpa only [c, Units.val_mk0, inv_inv] using ht'
  obtain ⟨e⟩ := F.nonempty_equiv_compactlySupportedCohomology_two hf
  apply FrobeniusModule.HasWeightsAtMost.of_equiv e
  convert hg.tateTwist Nat.card_pos (-1) using 1
  norm_num

theorem openWordCancellation_postWave59WitnessPath_of_stalk
    (h : ∀ (F : Type) [Field F] [Fintype F] [Fact (ringChar F ≠ 2)],
      Fintype.card F % 4 = 1 → 3 < ringChar F → 503 < Fintype.card F →
      ∀ (w : F) (hw : w ≠ 0), w ≠ 1 → 4 * w ≠ 1 → StalkCondition w hw) :
    OpenWordCancellationOn (fun w => w = postWave59WitnessPath) := by
  apply openWordCancellation_postWave59WitnessPath_of_curve
  intro F _ _ _ hF hchar hs w hw h₁ he
  exact curveCondition_of_stalk w hw (h F hF hchar hs w hw h₁ he)

end Curve

end Paley.Arithmetic.Row5WitnessConicClosurePush
