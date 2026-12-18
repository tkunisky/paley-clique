/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.Row5KloostermanHyperbolaClosure
public import Paley.Arithmetic.QuadraticGaussAndConvolution
import all Paley.Arithmetic.Row5KloostermanHyperbolaClosure
import all Paley.Arithmetic.Row5MellinCommutationCollapse
import all Paley.Arithmetic.Row5UnifiedClosureAndResidual
import all Paley.Arithmetic.Row5EvenInversionAndPureCovariantClosure
import all Paley.Arithmetic.Row5TwoUShiftedLegendre
import all Paley.Arithmetic.Row5PureCovariantMarginalClosure
import all Paley.Arithmetic.Toolkit.AdmissiblePaths
import all Paley.Arithmetic.Row5ArbitraryDegreeMobiusClosure
import all Paley.Arithmetic.Row5TwoPermMellinClosure
import Mathlib.Tactic

/-!
# Salié sums and masked two-permutation traces in Row 5

Write R for reflection, J for inversion and X for JRJ. A mask contributes
quadratic characters of the coordinate and its complement.

* For R and X, dilation of the additive plane gives a Kloosterman multiplier
 in even parity and a Salié multiplier in odd parity. The latter vanishes at zero.
* For R and RJ, the two roots in a fiber may carry different signs.
 The identity in `rootTransfer` moves the weights to square roots of the product.
 The resulting sums reduce to the additive conference matrix.
* For R and either J or the identity, the two masks at the second permutation
 may leave one character of a complement. With J, Fourier inversion and
 averaging over square classes lead to a quadratic phase times a quadratic
 character. The proof of `mixBound` uses a cubic character sum and descent
 through quadratic extensions. A repeated complement mask deletes one entry.

Cyclicity and inversion reduce the 28 non-inverse moving pairs to these four
representatives. The norm bounds are independent of the Mellin degrees.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

noncomputable section

namespace Paley.Arithmetic.Row5SalieMaskedHyperbolaClosurePush

open Finset Row5KloostermanHyperbolaClosurePush QuadraticGauss
variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
open Paley.FreeProb Row5ExactFrozen Row5ResidualSingleMellin Row5AllSingleUClosed
open Row5TwoUCollapse AppendixAAdmissible AppendixAMellinStep AppendixAMellinMulti
open Paley.FreeProb.Row5PunctureAndRuleCombinatorics AppendixAColumnL2 AppendixAL2
open MellinOnlyPathClassification Paley.FreeProb.Row5FromMellinOnlyOpenWord
open Row5PureCovariantMarginalClosure
open Row5UnifiedClosureAndResidualPush

open Row5MellinCommutationCollapsePush Row5TwoUShiftedLegendre
open Row5OddInversionCovarianceClosure MellinOpenWord

open Row5CycleWitnessAndBalancedCovClosure Row5TwoPermMellinClosurePush

open Row5ArbitraryDegreeMobiusClosurePush
local notation "q" => (Fintype.card K : ℝ)
local notation "N" => (Fintype.card Kˣ : ℝ)

variable {ψ : AddChar K ℂ} {a b c : K}

/-- The Salié sum on the multiplicative group of a finite field. -/
def salie (ψ : AddChar K ℂ) (a b : K) : ℂ :=
  ∑ u : Kˣ, (quadraticChar K u.val : ℂ) * ψ (a * u.val + b * u.val⁻¹)

private theorem invQ (x : K) (hx : x ≠ 0) : quadraticChar K x⁻¹ = quadraticChar K x := by
  exact_mod_cast quadraticChar_inv_real x hx

theorem salie_eq_zero_of_nonsquare (ψ : AddChar K ℂ) (ha : a ≠ 0) (hb : b ≠ 0)
    (h : quadraticChar K (a * b) = -1) : salie ψ a b = 0 := by
  have e : salie ψ a b = -salie ψ a b := by
    unfold salie
    rw [← sum_neg_distrib]
    refine Fintype.sum_equiv ((Equiv.inv Kˣ).trans
      (Equiv.mulLeft (Units.mk0 (a⁻¹ * b) (mul_ne_zero (inv_ne_zero ha) hb)))) _ _ fun u => ?_
    simp only [Equiv.trans_apply, Equiv.inv_apply, Equiv.coe_mulLeft, Units.val_mul,
      Units.val_inv_eq_inv_val, Units.val_mk0]
    have hu := u.ne_zero
    rw [show a * (a⁻¹ * b * u.val⁻¹) + b * (a⁻¹ * b * u.val⁻¹)⁻¹ =
      a * u.val + b * u.val⁻¹ by field_simp; ring, map_mul, map_mul, invQ a ha,
      invQ _ hu, ← map_mul, h]
    simp
  exact neg_eq_self.mp e.symm

private def tr (u : Kˣ) := u.val + u.val⁻¹

/-- Weighted fibers of the map sending a unit to the sum of the unit and its inverse. -/
private theorem fiber (hk : ringChar K ≠ 2) (t : K) :
    ∑ u ∈ univ.filter (fun u : Kˣ => tr u = t), quadraticChar K u.val =
      quadraticChar K (t - 2) + quadraticChar K (t + 2) := by
  have h2 := Ring.two_ne_zero hk
  let S := univ.filter (fun u : Kˣ => tr u = t)
  have e (u : Kˣ) (hu : u ∈ S) : u.val * t = u.val ^ 2 + 1 := by
    rw [← (mem_filter.mp hu).2, tr, mul_add, mul_inv_cancel₀ u.ne_zero, sq]
  have hc : (S.card : ℤ) = quadraticChar K (t ^ 2 - 4) + 1 := by
    rw [← quadraticChar_card_sqrts hk, Nat.cast_inj, Set.toFinset_ofPred]
    refine card_bij (fun u _ => 2 * u.val - t) ?_ ?_ ?_
    · intro u hu
      simp only [mem_filter, mem_univ, true_and]
      linear_combination -4 * e u hu
    · intro u _ v _ huv
      exact Units.ext (mul_left_cancel₀ h2 (sub_left_inj.mp huv))
    intro x hx
    have hx' := (mem_filter.mp hx).2
    let y := (x + t) / 2
    have hy : y * t = y ^ 2 + 1 := by
      unfold y
      field_simp
      linear_combination -hx'
    have hn : y ≠ 0 := by intro h; simp [h] at hy
    refine ⟨Units.mk0 y hn, mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
    · change y + y⁻¹ = t
      field_simp
      linear_combination -hy
    change 2 * y - t = x
    unfold y
    field_simp
    ring
  rw [show t ^ 2 - 4 = (t - 2) * (t + 2) by ring, map_mul] at hc
  by_cases ht : t = 2
  · subst t
    have hs : S = {1} := by
      ext u
      rw [mem_singleton]
      constructor
      · intro hu
        apply Units.ext
        change u.val = 1
        have : (u.val - 1) ^ 2 = 0 := by linear_combination -e u hu
        exact sub_eq_zero.mp (sq_eq_zero_iff.mp this)
      rintro rfl
      exact mem_filter.mpr ⟨mem_univ _, by simp [tr, one_add_one_eq_two]⟩
    change ∑ u ∈ S, quadraticChar K u.val = _
    rw [hs, sum_singleton, show (2 : K) + 2 = 2 ^ 2 by ring, quadraticChar_sq_one' h2]
    simp
  have hn := sub_ne_zero.mpr ht
  have hw (u : Kˣ) (hu : u ∈ S) : quadraticChar K u.val = quadraticChar K (t - 2) := by
    have he : u.val * (t - 2) = (u.val - 1) ^ 2 := by linear_combination e u hu
    have hu' : u.val - 1 ≠ 0 := by
      intro h
      exact mul_ne_zero u.ne_zero hn (he.trans (by rw [h, zero_pow (by decide)]))
    have hh := quadraticChar_sq_one' hu'
    rw [← he, map_mul] at hh
    linear_combination -quadraticChar K u.val * hh +
      quadraticChar K (t - 2) * quadraticChar_sq_one u.ne_zero
  rw [sum_congr rfl hw, sum_const, nsmul_eq_mul, hc]
  linear_combination quadraticChar K (t + 2) * quadraticChar_sq_one hn

theorem salie_eq_of_square (hk : ringChar K ≠ 2) (ψ : AddChar K ℂ)
    (ha : a ≠ 0) (hc : c ≠ 0) (h : a * b = c ^ 2) :
    salie ψ a b = (quadraticChar K (c / a) : ℂ) * (ψ (2 * c) + ψ (-2 * c)) *
      ∑ s, (quadraticChar K s : ℂ) * ψ (c * s) := by
  have e : salie ψ a b = (quadraticChar K (c / a) : ℂ) *
      ∑ v : Kˣ, (quadraticChar K v.val : ℂ) * ψ (c * tr v) := by
    rw [mul_sum]
    symm
    refine Fintype.sum_equiv (Equiv.mulLeft (Units.mk0 _ (div_ne_zero hc ha))) _ _ fun v => ?_
    simp only [Equiv.coe_mulLeft, Units.val_mul, Units.val_mk0, map_mul, Int.cast_mul,
      mul_assoc, tr]
    have hv := v.ne_zero
    congr 2
    rw [show b = c ^ 2 / a by field_simp; linear_combination h]
    field_simp
  have shift (d : K) :
      ∑ t, (quadraticChar K (t - d) : ℂ) * ψ (c * t) =
        ψ (d * c) * ∑ s, (quadraticChar K s : ℂ) * ψ (c * s) := by
    rw [mul_sum]
    symm
    refine Fintype.sum_equiv (Equiv.addRight d) _ _ fun s => ?_
    simp [mul_add, AddChar.map_add_eq_mul, mul_comm, mul_left_comm]
  rw [e, mul_assoc]
  congr 1
  rw [← sum_fiberwise univ tr, add_mul, ← shift, ← shift, ← sum_add_distrib]
  refine sum_congr rfl fun t _ => ?_
  rw [sub_neg_eq_add, ← add_mul, ← Int.cast_add, ← fiber hk, Int.cast_sum, sum_mul]
  exact sum_congr rfl fun v hv => by rw [(mem_filter.mp hv).2]

private theorem normQ (ha : a ≠ 0) : ‖(quadraticChar K a : ℂ)‖ = 1 := by
  rcases quadraticChar_dichotomy ha with h | h <;> simp [h]

theorem salie_zero_right (hk : ringChar K ≠ 2) (ψ : AddChar K ℂ) (a : K) :
    salie ψ a 0 = (quadraticChar K a : ℂ) * quadGaussSum ψ := by
  simp only [salie, zero_mul, add_zero]
  rw [unitsSum (fun x => (quadraticChar K x : ℂ) * ψ (a * x)) (by simp),
    quadGaussSum_mul_left hk]

theorem salie_zero_left (hk : ringChar K ≠ 2) (ψ : AddChar K ℂ) (b : K) :
    salie ψ 0 b = (quadraticChar K b : ℂ) * quadGaussSum ψ := by
  rw [← salie_zero_right hk]
  exact Fintype.sum_equiv (Equiv.inv Kˣ) _ _ fun u => by simp [invQ _ u.ne_zero]

theorem abs_salie_le_two_sqrt (hk : ringChar K ≠ 2) (hψ : ψ ≠ 1) (a b : K) :
    ‖salie ψ a b‖ ≤ 2 * Real.sqrt q := by
  have hg : ‖quadGaussSum ψ‖ = Real.sqrt q := norm_quadGaussSum hk hψ (RingHom.id ℂ)
  have hz (x : K) : ‖(quadraticChar K x : ℂ) * quadGaussSum ψ‖ ≤ 2 * Real.sqrt q := by
    by_cases hx : x = 0
    · simp [hx]
    rw [norm_mul, normQ hx, hg]
    linarith [Real.sqrt_nonneg q]
  by_cases ha : a = 0
  · rw [ha, salie_zero_left hk]; exact hz b
  by_cases hb : b = 0
  · rw [hb, salie_zero_right hk]; exact hz a
  by_cases hs : IsSquare (a * b)
  · obtain ⟨c, hc⟩ := hs
    rw [← sq] at hc
    have hn : c ≠ 0 := fun e => mul_ne_zero ha hb (by simp [hc, e])
    rw [salie_eq_of_square hk ψ ha hn hc, quadGaussSum_mul_left hk, norm_mul, norm_mul,
      normQ (div_ne_zero hn ha), one_mul, norm_mul, normQ hn, one_mul, hg]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    simpa only [AddChar.norm_apply, one_add_one_eq_two] using norm_add_le (ψ (2*c)) (ψ (-2*c))
  rw [salie_eq_zero_of_nonsquare ψ ha hb (quadraticChar_neg_one_iff_not_isSquare.mpr hs),
    norm_zero]
  positivity

def wt (i : Bool) (x : K) : ℝ := if i then quadraticChar K x else 1

private theorem wt_mul (i : Bool) (x y : K) : wt i (x * y) = wt i x * wt i y := by
  cases i <;> simp [wt, map_mul]

private theorem wt_inv (i : Bool) (x : Kˣ) : wt i x.val⁻¹ = wt i x.val := by
  simp [wt, invQ _ x.ne_zero]

private theorem wt_sq (i : Bool) (x : Kˣ) : wt i x.val ^ 2 = 1 := by
  cases i
  · simp [wt]
  exact (show (quadraticChar K x.val : ℝ) ^ 2 = 1 by
    exact_mod_cast quadraticChar_sq_one x.ne_zero)

private theorem wt_xor (i j : Bool) (x : Kˣ) :
    wt (xor i j) x.val = wt i x.val * wt j x.val := by
  cases i <;> cases j
  · exact (one_mul _).symm
  · exact (one_mul _).symm
  · exact (mul_one _).symm
  exact ((pow_two _).symm.trans (wt_sq true x)).symm

local notation "D" => fun i : Bool => maskMat K i false
local notation "R" => permTorusMat K permRr
local notation "J" => permTorusMat K permRj
variable {f g : Kˣ → ℝ} {M L : ℝ}

theorem mask_conjugate_conv (i : Bool) (f : Kˣ → ℝ) :
    maskMat K i false * convMat f * maskMat K i false =
      convMat (fun x => wt i x.val * f x) := by
  ext x y
  simp only [maskMat, Matrix.mul_diagonal, Matrix.diagonal_mul, convMat_apply, Units.val_mul,
    Units.val_inv_eq_inv_val, wt_mul, wt_inv]
  cases i <;> simp [wt, maskVal]
  ring

theorem masked_conv_norm (i : Bool) (hf : Quartet.matOpNormLe (convMat f) M) :
    Quartet.matOpNormLe (convMat (fun x => wt i x.val * f x)) M := by
  rw [← mask_conjugate_conv]
  have h := matOpNormLe_maskMat K i false
  simpa using Quartet.matOpNormLe_mul (Quartet.matOpNormLe_mul h hf) h

private def sheet (i j : Bool) (f : Kˣ → ℝ) (p : K × K) :=
  wt i p.1 * wt j p.2 * plane f p

private def dil (u : Kˣ) :=
  (Equiv.mulLeft₀ u.val u.ne_zero).prodCongr (Equiv.mulLeft₀ u.val⁻¹ (inv_ne_zero u.ne_zero))

private theorem dil_sheet (i j : Bool) (f : Kˣ → ℝ) (u : Kˣ) (p : K × K) :
    sheet i j f (dil u p) = wt (xor i j) u.val * sheet i j f p := by
  simp only [sheet, plane, dil, Equiv.prodCongr_apply, Equiv.mulLeft₀_apply,
    Prod.map_fst, Prod.map_snd, wt_mul, wt_inv, wt_xor]
  have hu := u.ne_zero
  rw [show u.val * p.1 * (u.val⁻¹ * p.2) = p.1 * p.2 by field_simp]
  ring

private theorem sheetControl (hk : ringChar K ≠ 2) (i j : Bool)
    (hf : Quartet.matOpNormLe (convMat f) M) : control (sheet i j f) M := by
  by_cases he : i = j
  · subst j
    have e : sheet i i f = plane (fun x => wt i x.val * f x) := by
      funext p
      simp only [sheet, plane, extZero]
      split <;> simp [wt_mul]
    rw [e]
    exact planeControl (masked_conv_norm i hf)
  obtain ⟨u, hu⟩ := quadraticChar_exists_neg_one' hk
  have h := Equiv.sum_comp (dil u) (sheet i j f)
  have he' : xor i j = true := by cases i <;> cases j <;> simp_all
  simp only [dil_sheet, he', wt, ↓reduceIte, hu, Int.cast_neg, Int.cast_one,
    neg_one_mul, sum_neg_distrib] at h
  have hm := hf.1
  refine ⟨hm, by rw [neg_eq_self.mp h, abs_zero]; positivity, ?_⟩
  refine le_trans (le_of_eq ?_) (planeControl hf).2.2
  refine sum_congr rfl fun p _ => ?_
  by_cases hp : p.1 * p.2 = 0
  · simp [sheet, plane, hp, extZero]
  obtain ⟨h₁, h₂⟩ := mul_ne_zero_iff.mp hp
  rw [sheet, mul_pow, mul_pow, show wt i p.1 ^ 2 = 1 from wt_sq i (Units.mk0 _ h₁),
    show wt j p.2 ^ 2 = 1 from wt_sq j (Units.mk0 _ h₂), one_mul, one_mul]

private theorem weighted (hk : ringChar K ≠ 2) (hψ : ψ ≠ 1)
    {F G : K × K → ℝ} (hf : control F M) (hg : control G L) (i : Bool) :
    ‖(Fintype.card K : ℂ) ^ 2 * ∑ u : Kˣ, (wt i u.val : ℂ) *
      ∑ x, (F x : ℂ) * G (x - torus u)‖ ≤
      (if i then 0 else N ^ 3 * M * L) + 2 * Real.sqrt q * (q ^ 2 * N * M * L) := by
  cases i
  · simpa [wt, average hψ] using fourierBound hk hψ hf hg
  have hm := hf.1
  have hl := hg.1
  have cs : ∑ p, ‖ft ψ F p‖ * ‖ft ψ G p‖ ≤ q ^ 2 * N * M * L := by
    apply le_of_sq_le_sq _ (by positivity)
    refine (sum_mul_sq_le_sq_mul_sq univ _ _).trans ?_
    rw [parseval hψ, parseval hψ]
    refine (mul_le_mul (mul_le_mul_of_nonneg_left hf.2.2 (sq_nonneg q))
      (mul_le_mul_of_nonneg_left hg.2.2 (sq_nonneg q)) (by positivity) (by positivity)).trans ?_
    exact le_of_eq (by ring)
  have e : (Fintype.card K : ℂ) ^ 2 * ∑ u : Kˣ, (wt true u.val : ℂ) *
      ∑ x, (F x : ℂ) * G (x - torus u) =
      ∑ p, ft ψ F p * starRingEnd ℂ (ft ψ G p) * starRingEnd ℂ (salie ψ p.1 p.2) := by
    rw [mul_sum]
    simp_rw [mul_left_comm ((Fintype.card K : ℂ) ^ 2) (↑(wt true _)), ← correlation hψ, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun p _ => ?_
    rw [salie, map_sum, mul_sum]
    refine sum_congr rfl fun u _ => ?_
    simp [wt, dot, torus, ← AddChar.map_neg_eq_conj, mul_left_comm]
  rw [e, ite_eq_left rfl, zero_add]
  refine (norm_sum_le ..).trans
    (le_trans ?_ (mul_le_mul_of_nonneg_left cs (by positivity : 0 ≤ 2 * Real.sqrt q)))
  rw [mul_sum]
  refine sum_le_sum fun p _ => ?_
  rw [norm_mul, norm_mul, RCLike.norm_conj, RCLike.norm_conj, mul_comm (2 * _)]
  exact mul_le_mul_of_nonneg_left (abs_salie_le_two_sqrt hk hψ _ _) (by positivity)

private theorem correlationBound (hq : Fintype.card K % 4 = 1)
    (hf : Quartet.matOpNormLe (convMat f) M) (hg : Quartet.matOpNormLe (convMat g) L)
    (i j k l : Bool) :
    |∑ x, sheet i j f x * sheet k l g (x - (1, 1))| / N ≤
      M * L * ((if xor (xor i j) (xor k l) then 0 else N / q ^ 2) + 2 * Real.sqrt q / N) := by
  let ψ := AddChar.FiniteField.primitiveChar_to_Complex K
  have hψ : ψ ≠ 1 := by
    have h := AddChar.FiniteField.primitiveChar_to_Complex_isPrimitive K (one_ne_zero (α := K))
    simpa [ψ] using h
  have hk := Basic.ringChar_ne_two_of_card_mod_four hq
  let b := xor (xor i j) (xor k l)
  have h := weighted hk hψ (sheetControl hk i j hf) (sheetControl hk k l hg) b
  have e (u : Kˣ) : wt b u.val * ∑ x, sheet i j f x * sheet k l g (x - torus u) =
      ∑ x, sheet i j f x * sheet k l g (x - (1, 1)) := by
    rw [mul_sum]
    symm
    refine Fintype.sum_equiv (dil u) _ _ fun x => ?_
    have he : dil u x - torus u = dil u (x - (1, 1)) := by
      ext <;> simp [dil, torus, mul_sub]
    rw [he, dil_sheet, dil_sheet]
    have hw : wt (xor i j) u.val * wt (xor k l) u.val = wt b u.val := (wt_xor ..).symm
    rw [mul_mul_mul_comm (wt _ _) _ (wt _ _), hw, ← mul_assoc, ← sq, wt_sq, one_mul]
  simp only [← Complex.ofReal_mul, ← Complex.ofReal_sum, e, sum_const, card_univ,
    nsmul_eq_mul, norm_mul, norm_pow, Complex.norm_natCast, Complex.norm_real,
    Real.norm_eq_abs] at h
  have hn : 0 < N := card_units_real_pos
  apply le_of_mul_le_mul_left _ (show 0 < q ^ 2 * N ^ 2 by positivity)
  unfold b at h
  split
  · rename_i he
    rw [ite_eq_left he, zero_add] at h
    rw [zero_add]
    convert h using 1 <;> field_simp
  · rename_i he
    rw [ite_eq_right he] at h
    convert h using 1 <;> field_simp

private theorem traceSheet (hq : Fintype.card K % 4 = 1) (f g : Kˣ → ℝ) (i j k l : Bool) :
    ((D j * convMat f * D i) * (R * (D k * convMat g * J * D l) * R * J)).trace =
      ∑ x, sheet i j f x * sheet k l (fun u => g u⁻¹) (x - (1, 1)) := by
  let m := fun u => g u⁻¹
  let H := D k * convMat g * J * D l
  have hd (a : Bool) (x : Kˣ) : maskVal K a false x = wt a x.val := by simp [maskVal, wt]
  have he (x y : Kˣ) : H x y = sheet k l m (x.val, y.val) := by
    dsimp only [H]
    rw [maskMat, maskMat, Matrix.mul_diagonal, mul_permRj_apply, Matrix.diagonal_mul,
      hd, hd, sheet, plane, ← Units.val_mul, ext_unit, convMat_apply]
    simp only [m, mul_inv, mul_comm x⁻¹]
    ring
  have e := reflect H (fun x y => sheet k l m (x, y)) he
    (by simp [sheet, plane, extZero]) (by simp [sheet, plane, extZero])
  have neg (a : Bool) (x : K) : wt a (-x) = wt a x := by
    unfold wt
    rw [quadraticChar_neg_real hq]
  have h (y z : K) : sheet k l m ((y, z) - (1, 1)) = sheet k l m (1 - y, 1 - z) := by
    simp only [sheet, plane, Prod.fst_sub, Prod.snd_sub]
    rw [← neg_sub 1 y, ← neg_sub 1 z, neg, neg, neg_mul_neg]
  rw [Matrix.trace, Fintype.sum_prod_type, sum_comm (f := fun y z : K =>
    sheet i j f (y, z) * sheet k l m ((y, z) - (1, 1)))]
  simp only [Matrix.diag_apply, h]
  let t := fun z y : K => sheet i j f (y, z) * sheet k l m (1 - y, 1 - z)
  have tz : ∑ y, t 0 y = 0 := by simp [t, sheet, plane, extZero]
  have ty (z : K) : t z 0 = 0 := by simp [t, sheet, plane, extZero]
  have et (z : K) : ∑ y, t z y = ∑ y : Kˣ, t z y := by rw [sum_units_eq_sub, ty, sub_zero]
  have ez := sum_units_eq_sub (fun z => ∑ y, t z y)
  rw [tz, sub_zero] at ez
  rw [← ez]
  refine Fintype.sum_equiv (Equiv.inv Kˣ) _ _ fun x => ?_
  rw [et, Matrix.mul_apply]
  refine sum_congr rfl fun y _ => ?_
  rw [mul_permRj_apply, e, maskMat, maskMat, Matrix.mul_diagonal, Matrix.diagonal_mul, hd, hd]
  simp only [t, Equiv.inv_apply, sheet, plane, ← Units.val_mul, ext_unit, convMat_apply]
  simp only [Units.val_inv_eq_inv_val, wt_inv]
  ring

abbrev Bits := Bool × Bool

/-- The two masks flanking a single permutation are independent. -/
def bridge (K : Type) [Field K] [Fintype K] [DecidableEq K] (a : Bits)
    (π : Equiv.Perm (Fin 3)) (b : Bits) :=
  maskMat K a.1 a.2 * permTorusMat K π * maskMat K b.1 b.2

private theorem jmask (hq : Fintype.card K % 4 = 1) (a b : Bool) :
    J * maskMat K a b = maskMat K (xor a b) b * J := by
  rw [Row5RuleAndCenterClosing.permTorusMat_mul_maskMat hq, maskPermB_permRj]

private def flipBits (a : Bits) : Bits := (xor a.1 a.2, a.2)

private theorem leftJ (hq : Fintype.card K % 4 = 1) (a b : Bits)
    (π : Equiv.Perm (Fin 3)) :
    bridge K a (permRj * π) b = J * bridge K (flipBits a) π b := by
  simp only [bridge, flipBits, j_perm, ← Matrix.mul_assoc, jmask hq, Bool.xor_assoc,
    Bool.xor_self, Bool.xor_false]

private theorem rightJ (hq : Fintype.card K % 4 = 1) (a b : Bits)
    (π : Equiv.Perm (Fin 3)) :
    bridge K a (π * permRj) b = bridge K a π (flipBits b) * J := by
  simp only [bridge, flipBits, perm_j, Matrix.mul_assoc, jmask hq]

private theorem bridgeR_eq (hq : Fintype.card K % 4 = 1) (a b : Bits) :
    bridge K a permRr b = D (xor a.1 b.2) * R * D (xor a.2 b.1) := by
  have hr (u v : Bool) : maskMat K u v * R = D u * R * D v := by
    rw [Matrix.mul_assoc, Row5RuleAndCenterClosing.permTorusMat_mul_maskMat hq,
      maskPermB_permRr, ← Matrix.mul_assoc]
    simp [maskMat_mul_maskMat]
  unfold bridge
  rw [hr, Matrix.mul_assoc, maskMat_mul_maskMat]
  simp only [Bool.false_and, Bool.false_xor, Bool.false_eq_true, ite_false, sub_zero]
  rw [Matrix.mul_assoc, Row5RuleAndCenterClosing.permTorusMat_mul_maskMat hq,
    maskPermB_permRr, hr, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
  simp [maskMat_mul_maskMat]

private theorem bridgeR (hq : Fintype.card K % 4 = 1) (a b : Bits) :
    ∃ i j : Bool, bridge K a permRr b = D i * R * D j :=
  ⟨_, _, bridgeR_eq hq a b⟩

theorem abs_trace_masked_hyperbola (hq : Fintype.card K % 4 = 1)
    (hf : Quartet.matOpNormLe (convMat f) M) (hg : Quartet.matOpNormLe (convMat g) L)
    (a b c d : Bits) :
    |(convMat f * bridge K a permRr b * (convMat g * bridge K c permRx d)).trace| / N ≤
      3 * M * L / Real.sqrt q := by
  obtain ⟨i, k, e⟩ := bridgeR hq a b
  obtain ⟨l, j, h⟩ := bridgeR hq (flipBits c) (flipBits d)
  have hg' := matOpNormLe_transpose hg
  rw [Row5ArbitraryDegreeMobiusClosurePush.trans] at hg'
  have hnum : (if xor (xor i j) (xor k l) then 0 else N / q ^ 2) + 2 * Real.sqrt q / N ≤
      3 / Real.sqrt q := by
    refine le_trans ?_ (numeric hq)
    split
    · exact add_le_add_left (by positivity) _
    exact le_rfl
  have hb := (correlationBound hq hf hg' i j k l).trans
    ((mul_le_mul_of_nonneg_left hnum (mul_nonneg hf.1 hg.1)).trans
      (le_of_eq (show M * L * (3 / Real.sqrt q) = 3 * M * L / Real.sqrt q by ring)))
  rw [← traceSheet hq, Matrix.mul_assoc (D j), Matrix.mul_assoc (D j),
    Matrix.trace_mul_comm (D j)] at hb
  rw [e, show permRx = permRj * permRr * permRj by decide, rightJ hq, leftJ hq, h]
  have hj : J * D j = D j * J := by simpa using jmask hq j false
  simpa only [← Matrix.mul_assoc, Matrix.mul_assoc _ (J) (D j), hj] using hb

private theorem convCov (f : Kˣ → ℝ) : Cov false false (convMat f) := by
  intro x y u
  simp only [convMat, scale, twist, Matrix.of_apply, Bool.false_eq_true, ite_false, one_mul]
  congr 1
  rw [mul_inv, mul_mul_mul_comm, mul_inv_cancel, one_mul]

private theorem singleEnergy (i j r : Bool) :
    Bound ((3 * (2 / 3)) ^ 2 * q) ((if r then J else 1) * (D i * R * D j)) := by
  let H := (if r then J else 1) * (D i * R * D j)
  have h (t : Kˣ) : |diagSum H t| ≤ 2 := by
    let S := univ.filter fun x : Kˣ =>
      x.val = 1 - (if r then (t.val * x.val)⁻¹ else t.val * x.val)
    have hs : S.card ≤ 2 := by
      by_cases h : S.Nonempty
      · obtain ⟨u, hu⟩ := h
        have sub : S.image Units.val ⊆ {u.val, 1 - u.val} := by
          intro y hy
          obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
          have e := (mem_filter.mp hx).2
          have d := (mem_filter.mp hu).2
          have ht := t.ne_zero
          have hu' := u.ne_zero
          have hx' := x.ne_zero
          cases r
          · simp only [Bool.false_eq_true, ite_false] at e d
            apply mem_insert.mpr
            left
            have hh : (x.val - u.val) * (1 + t.val) = 0 := by linear_combination e - d
            exact sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_right fun hn => by
              have : (1 : K) = 0 := by linear_combination x.val * hn - e
              exact one_ne_zero this)
          simp only [ite_true] at e d
          field_simp at e d
          have hh : t.val * ((x.val - u.val) * (x.val - (1 - u.val))) = 0 := by
            linear_combination e - d
          simpa [sub_eq_zero] using mul_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left ht)
        rw [← card_image_of_injective S Units.val_injective]
        exact (card_le_card sub).trans card_le_two
      simp [not_nonempty_iff_eq_empty.mp h]
    have he (x : Kˣ) : H (t * x) x = maskVal K i false (if r then (t * x)⁻¹ else t * x) *
        (if x ∈ S then 1 else 0) * maskVal K j false x := by
      cases r <;> simp [H, permRj_mul_apply, maskMat, Matrix.mul_diagonal, Matrix.diagonal_mul,
        AppendixASheaf.permTorusMat_permRr_apply, S, Units.val_mul]
    refine (abs_sum_le_sum_abs ..).trans (le_trans (b := ∑ x : Kˣ, if x ∈ S then (1 : ℝ) else 0)
      (sum_le_sum fun x _ => ?_) ?_)
    · rw [he]
      by_cases hx : x ∈ S
      · rw [ite_eq_left hx, mul_one, abs_mul]
        exact (mul_le_mul (AppendixAMellinStep.abs_maskVal_le_one ..)
          (AppendixAMellinStep.abs_maskVal_le_one ..) (abs_nonneg _) zero_le_one).trans
            (one_mul (1 : ℝ)).le
      simp [hx]
    simpa using (show (S.card : ℝ) ≤ 2 by exact_mod_cast hs)
  unfold Bound
  refine le_trans (b := ∑ _t : Kˣ, (2 : ℝ) ^ 2) (sum_le_sum fun t _ => ?_) ?_
  · rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (h t) _
  rw [sum_const, card_univ, nsmul_eq_mul]
  have hh : N ≤ q := by exact_mod_cast Fintype.card_le_of_injective _ Units.val_injective
  linarith [show 0 ≤ q by positivity]

private theorem dmul (i j : Bool) : D i * D j = D (xor i j) := by
  simp [maskMat_mul_maskMat]

private theorem singleBound (hq : Fintype.card K % 4 = 1)
    (hf : Quartet.matOpNormLe (convMat f) M) (hg : Quartet.matOpNormLe (convMat g) L)
    (a b : Bits) (u v r : Bool) :
    |(convMat f * bridge K a permRr b *
      (convMat g * (D u * (if r then J else 1) * D v))).trace| / N ≤
      4 * (L * M) * (2 / 3) / Real.sqrt q := by
  let P := if r then J else 1
  have hp : Cov r false P := by
    cases r
    · simpa [P, evalOpenLetter, evalDetLetter, invBit, charBit,
        Row5PunctureAndRuleCombinatorics.permTorusMat_one, show (1 : Equiv.Perm (Fin 3)) ≠
          permRj by decide] using cov_letter hq (K := K) (s := .det (.perm 1)) (.inl rfl)
    exact cov_letter hq (s := .det (.perm permRj)) (.inr rfl)
  have hn : Quartet.matOpNormLe P 1 := by
    cases r
    · simpa [P, Row5PunctureAndRuleCombinatorics.permTorusMat_one] using
        (matOpNormLe_permTorusMat' (K := K) 1)
    exact matOpNormLe_permTorusMat' permRj
  have hd (i : Bool) : Cov false i (D i) := by
    cases i <;> exact cov_letter hq (s := .det (.mask _ false)) trivial
  let T := convMat g * (D u * P * D v) * convMat f
  let w := xor u v
  have hc : Cov r false (T * D w) := by
    have h := ((convCov g).mul (((hd u).mul hp).mul (hd v))).mul (convCov f)
    simpa [w, T] using h.mul (hd w)
  have ht : Quartet.matOpNormLe (T * D w) (L * M) := by
    have d (x : Bool) := matOpNormLe_maskMat K x false
    simpa [T] using Quartet.matOpNormLe_mul (Quartet.matOpNormLe_mul
      (Quartet.matOpNormLe_mul hg (Quartet.matOpNormLe_mul
        (Quartet.matOpNormLe_mul (d u) hn) (d v))) hf) (d w)
  obtain ⟨i, j, he⟩ := bridgeR hq a b
  obtain ⟨hc', ht'⟩ := straight hq hc ht
  have h := traceBound hq hc' ht' (by norm_num : (0 : ℝ) ≤ 2 / 3)
    (singleEnergy (K := K) (xor w i) j r)
  have e : straighten r (T * D w) * P = T * D w := by
    cases r <;> simp [straighten, P, Matrix.mul_assoc, show (J) * J = 1 from permJ_mul_permJ]
  rw [← Matrix.mul_assoc, e, ← dmul w i, Matrix.mul_assoc T, ← Matrix.mul_assoc (D w),
    ← Matrix.mul_assoc (D w), ← Matrix.mul_assoc (D w), dmul, Bool.xor_self,
    show D false = 1 from Row5RuleAndCenterClosing.maskMat_false_false, Matrix.one_mul] at h
  rw [he, Matrix.trace_mul_comm]
  simpa only [T, P, Matrix.mul_assoc] using h

local notation "χ" => fun t : K => (quadraticChar K t : ℝ)

/-- A weighted quadratic fiber can be evaluated on the square roots of its product. -/
private theorem rootTransfer (hk : ringChar K ≠ 2) (r n : K) :
    ∑ y ∈ univ.filter (fun y : K => y * (r - y) = n), χ y =
      ∑ z ∈ univ.filter (fun z : K => z ^ 2 = n), χ (r + 2 * z) := by
  by_cases hn : n = 0
  · subst n
    have e : univ.filter (fun y : K => y * (r - y) = 0) = {0, r} := by
      ext y
      simp [sub_eq_zero, eq_comm]
    rw [e, show univ.filter (fun z : K => z ^ 2 = 0) = {0} by ext; simp, sum_singleton]
    by_cases hr : r = 0
    · simp [hr]
    simp [Ne.symm hr]
  by_cases hs : IsSquare n
  · obtain ⟨c, hc⟩ := hs
    rw [← sq] at hc
    have h : c ≠ 0 := fun e => hn (by simp [hc, e])
    have e : univ.filter (fun z : K => z ^ 2 = n) = {c, -c} := by
      ext z
      simp [hc, sq_eq_sq_iff_eq_or_eq_neg]
    have ne : c ≠ -c := fun he => mul_ne_zero (Ring.two_ne_zero hk) h
      (by rw [two_mul]; exact eq_neg_iff_add_eq_zero.mp he)
    rw [e, sum_pair ne]
    have hq := congrArg (fun x : ℤ => (x : ℝ)) (fiber hk (r / c))
    rw [Int.cast_sum, Int.cast_add] at hq
    have ht : ∑ y ∈ univ.filter (fun y : K => y * (r - y) = n), χ y =
        χ c * ∑ u ∈ univ.filter (fun u : Kˣ => tr u = r / c), χ u.val := by
      rw [mul_sum]
      symm
      refine sum_bij (fun u _ => c * u.val) ?_ ?_ ?_ ?_
      · intro u hu
        have hv := (mem_filter.mp hu).2
        unfold tr at hv
        have hu' := u.ne_zero
        field_simp at hv
        refine mem_filter.mpr ⟨mem_univ _, ?_⟩
        rw [hc]
        linear_combination -c * hv
      · intro u _ v _ huv
        exact Units.ext (mul_left_cancel₀ h huv)
      · intro y hy
        have he := (mem_filter.mp hy).2
        have hy' : y ≠ 0 := (mul_ne_zero_iff.mp (he.symm ▸ hn : y * (r - y) ≠ 0)).1
        refine ⟨Units.mk0 (y / c) (div_ne_zero hy' h), mem_filter.mpr ⟨mem_univ _, ?_⟩,
          mul_div_cancel₀ _ h⟩
        simp only [tr, Units.val_mk0]
        field_simp
        rw [hc] at he
        linear_combination -he
      · intro u _
        rw [map_mul, Int.cast_mul]
    rw [ht, hq, mul_add, ← Int.cast_mul, ← Int.cast_mul, ← map_mul, ← map_mul,
      show c * (r / c - 2) = r + 2 * -c by field_simp; ring,
      show c * (r / c + 2) = r + 2 * c by field_simp, add_comm]
  have hz : univ.filter (fun z : K => z ^ 2 = n) = ∅ := by
    ext z
    simp [show z ^ 2 ≠ n from fun e => hs (e ▸ IsSquare.sq z)]
  rw [hz, sum_empty]
  let S := univ.filter (fun y : K => y * (r - y) = n)
  have e : ∑ y ∈ S, χ y = -∑ y ∈ S, χ y := by
    rw [← sum_neg_distrib]
    refine sum_bij' (fun y _ => r - y) (fun y _ => r - y)
      (fun y hy => mem_filter.mpr ⟨mem_univ _, by rw [sub_sub_cancel, mul_comm,
        (mem_filter.mp hy).2]⟩)
      (fun y hy => mem_filter.mpr ⟨mem_univ _, by rw [sub_sub_cancel, mul_comm,
        (mem_filter.mp hy).2]⟩) (fun _ _ => sub_sub_cancel ..) (fun _ _ => sub_sub_cancel ..) ?_
    intro y hy
    have he := (mem_filter.mp hy).2
    have hh := quadraticChar_neg_one_iff_not_isSquare.mpr hs
    rw [← he, map_mul] at hh
    have hy' : y ≠ 0 := fun e => hn (by rw [← he, e, zero_mul])
    exact_mod_cast (show quadraticChar K y = -quadraticChar K (r - y) by
      linear_combination quadraticChar K y * hh -
        quadraticChar K (r - y) * quadraticChar_sq_one hy')
  exact neg_eq_self.mp e.symm

private theorem transfer (hk : ringChar K ≠ 2) (r : K) (F : K → ℝ) :
    ∑ y : K, χ y * F (y * (r - y)) = ∑ z : K, χ (r + 2 * z) * F (z ^ 2) := by
  rw [← sum_fiberwise univ (fun y : K => y * (r - y)),
    ← sum_fiberwise univ (fun z : K => z ^ 2) (fun z => χ (r + 2 * z) * F (z ^ 2))]
  refine sum_congr rfl fun n _ => ?_
  refine Eq.trans (b := (∑ y ∈ univ.filter (fun y : K => y * (r - y) = n), χ y) * F n)
    ?_ ?_
  · rw [sum_mul]
    exact sum_congr rfl fun y hy => by rw [(mem_filter.mp hy).2]
  rw [rootTransfer hk, sum_mul]
  exact sum_congr rfl fun z hz => by rw [(mem_filter.mp hz).2]

private def conf (F : K → ℝ) (w : K) := ∑ t, χ (w - t) * F t

private theorem confL2 (hq : Fintype.card K % 4 = 1) (F : K → ℝ) :
    ∑ w, conf F w ^ 2 ≤ q * ∑ t, F t ^ 2 := by
  let A := (Spectral.projU K).submatrix some some
  have ha : Quartet.matOpNormLe A 1 :=
    Quartet.matOpNormLe_submatrix (matOpNormLe_projU hq) some (Option.some_injective K)
  have he (w : K) : conf F w = Real.sqrt q * (A.mulVec F) w := by
    simp only [conf, Matrix.mulVec, dotProduct, A, Matrix.submatrix_apply, Spectral.projU,
      Matrix.smul_apply, smul_eq_mul, one_div, Spectral.projConfR_some_some hq, mul_sum]
    refine sum_congr rfl fun t _ => ?_
    field_simp
  have h := ha.2 F
  simp only [dotProduct, ← sq, one_pow, one_mul] at h
  simp only [he, mul_pow, Real.sq_sqrt (by positivity : 0 ≤ q), ← mul_sum]
  exact mul_le_mul_of_nonneg_left h (by positivity)

omit [Field K] [DecidableEq K] in
private theorem twice {α : Type} [Fintype α] (p : α → K) (g : K → ℝ)
    (h : ∀ x y : α, p y = p x → y = x ∨
      ∀ w, p w = p x → w ≠ x → w = y) :
    ∑ x, g (p x) ^ 2 ≤ 2 * ∑ t, g t ^ 2 := by
  classical
  rw [← sum_fiberwise univ p, mul_sum]
  refine sum_le_sum fun t _ => ?_
  let S := univ.filter fun x => p x = t
  have hc : S.card ≤ 2 := by
    by_cases hu : S.Nonempty
    · obtain ⟨x, hx⟩ := hu
      have he := h x
      have e (w : α) (hw : w ∈ S) := (mem_filter.mp hw).2.trans (mem_filter.mp hx).2.symm
      by_cases hv : ∃ y ∈ S, y ≠ x
      · obtain ⟨y, hy, hn⟩ := hv
        have sub : S ⊆ {x, y} := by
          intro w hw
          by_cases hw' : w = x
          · simp [hw']
          simp [((he y (e y hy)).resolve_left hn) w (e w hw) hw']
        exact (card_le_card sub).trans card_le_two
      exact (card_le_card (show S ⊆ {x, x} from fun y hy =>
        mem_insert.mpr (.inl (by by_contra hn; exact hv ⟨y, hy, hn⟩)))).trans card_le_two
    simp [not_nonempty_iff_eq_empty.mp hu]
  calc
    _ = ∑ _x ∈ S, g t ^ 2 := sum_congr rfl fun x hx => by rw [(mem_filter.mp hx).2]
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (sq_nonneg _)

private def rowQ (F : K → ℝ) (c : K) (s : Kˣ) :=
  ∑ y : K, χ y * F (y * (s.val + c - s.val * y))

/-- Write the leading coefficient as `d * v ^ 2` and average over all such presentations.
For fixed `d`, the two maps into the conference matrix have fibers of size at most two. -/
private theorem rowEnergy (hq : Fintype.card K % 4 = 1) (F : K → ℝ) (c : K) :
    ∑ s, rowQ F c s ^ 2 ≤ 2 * (q * (2 * ∑ x, F x ^ 2)) := by
  have hk := Basic.ringChar_ne_two_of_card_mod_four hq
  have h2 := Ring.two_ne_zero hk
  have aux (d : Kˣ) : ∑ v : Kˣ, rowQ F c (d * v ^ 2) ^ 2 ≤
      2 * (q * (2 * ∑ x, F x ^ 2)) := by
    let W := fun v : Kˣ => -(v.val + c / (d.val * v.val)) / 2
    let H := fun z : K => F (d.val * z ^ 2)
    have hd := d.ne_zero
    have e (v : Kˣ) : rowQ F c (d * v ^ 2) ^ 2 = conf H (W v) ^ 2 := by
      let s := d * v ^ 2
      let r := (s.val + c) / s.val
      have hv := v.ne_zero
      have hs := s.ne_zero
      have ee : rowQ F c s = ∑ z : K, χ (r + 2 * z) * F (s.val * z ^ 2) := by
        rw [← transfer hk r (fun z => F (s.val * z))]
        refine sum_congr rfl fun y _ => ?_
        unfold r
        congr 2
        field_simp
      have he : conf H (W v) = χ (-v.val / 2) * rowQ F c s := by
        rw [ee, mul_sum]
        symm
        refine Fintype.sum_equiv (Equiv.mulLeft₀ v.val hv) _ _ fun z => ?_
        rw [← mul_assoc, ← Int.cast_mul, ← map_mul]
        simp only [W, H, r, s, Units.val_mul, Units.val_pow_eq_pow_val, Equiv.mulLeft₀_apply]
        congr 1
        · congr 2
          field_simp
          ring
        congr 1
        ring
      have hu : χ (-v.val / 2) ^ 2 = 1 := by
        rw [← Int.cast_pow, quadraticChar_sq_one (div_ne_zero (neg_ne_zero.mpr hv) h2),
          Int.cast_one]
      rw [he, mul_pow, hu, one_mul]
    simp_rw [e]
    have hh : ∑ z, H z ^ 2 ≤ 2 * ∑ x, F x ^ 2 := by
      apply twice (fun z => d.val * z ^ 2) F
      intro x y hy
      have hu {z : K} (hz : d.val * z ^ 2 = d.val * x ^ 2) (hn : z ≠ x) :=
        (sq_eq_sq_iff_eq_or_eq_neg.mp (mul_left_cancel₀ hd hz)).resolve_left hn
      exact or_iff_not_imp_left.mpr fun hn w hw hw' => (hu hw hw').trans
        (hu hy hn).symm
    refine (twice W (conf H) ?_).trans (mul_le_mul_of_nonneg_left
      ((confL2 hq H).trans (mul_le_mul_of_nonneg_left hh (by positivity))) (by norm_num))
    intro x
    have hu (z : Kˣ) (hz : W z = W x) (hn : z ≠ x) : d.val * z.val * x.val = c := by
      have hx := x.ne_zero
      have hz' := z.ne_zero
      unfold W at hz
      field_simp at hz
      have he : (z.val - x.val) * (d.val * z.val * x.val - c) = 0 := by
        linear_combination -hz
      exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left
        (sub_ne_zero.mpr fun h => hn (Units.ext h)))
    exact fun y hy => or_iff_not_imp_left.mpr fun hn w hw hw' => by
      exact Units.ext (mul_left_cancel₀ hd (mul_right_cancel₀ x.ne_zero
        ((hu w hw hw').trans (hu y hy hn).symm)))
  have h := sum_le_sum (s := univ) fun d _ => aux d
  rw [sum_comm] at h
  have e (v : Kˣ) : ∑ d, rowQ F c (d * v ^ 2) ^ 2 = ∑ s, rowQ F c s ^ 2 :=
    Equiv.sum_comp (Equiv.mulRight (v ^ 2)) (fun s => rowQ F c s ^ 2)
  simp only [e, sum_const, card_univ, nsmul_eq_mul] at h
  exact (mul_le_mul_iff_right₀ card_units_real_pos).mp h

private def arg (s : Kˣ) (y : K) := y * (1 + s.val * (1 - y))

/-- For the product of the two signs, fix the value `t` and shift the root to `t - y`.
The new root product is `t * (t - 1)`, independent of the slope. -/
private theorem doubleTransfer (hk : ringChar K ≠ 2) (s : Kˣ) (F : K → ℝ) :
    ∑ y : K, χ y * χ (1 - y) * F (arg s y) =
      χ s.val * ∑ v : Kˣ, χ (v.val - s.val⁻¹) * F (vertex 1 v) := by
  have h2 := Ring.two_ne_zero hk
  have h4 : (4 : K) ≠ 0 := by rw [show (4 : K) = 2 * 2 by ring]; exact mul_ne_zero h2 h2
  have hs := s.ne_zero
  rw [← sum_fiberwise univ (arg s), ← sum_fiberwise univ (vertex 1), mul_sum]
  refine sum_congr rfl fun t _ => ?_
  let r := 2 * t - 1 - s.val⁻¹
  have e (y : K) : arg s y = t ↔ (t - y) * (r - (t - y)) = t * (t - 1) := by
    unfold arg r
    field_simp
    constructor <;> intro he <;> linear_combination he
  refine Eq.trans (b := χ s.val *
    ((∑ x ∈ univ.filter (fun x : K => x * (r - x) = t * (t - 1)), χ x) * F t)) ?_ ?_
  · rw [sum_mul, mul_sum]
    refine sum_bij' (fun y _ => t - y) (fun x _ => t - x) ?_ ?_
      (fun _ _ => sub_sub_cancel ..) (fun _ _ => sub_sub_cancel ..) ?_
    · exact fun y hy => mem_filter.mpr ⟨mem_univ _, (e y).mp (mem_filter.mp hy).2⟩
    · intro x hx
      refine mem_filter.mpr ⟨mem_univ _, (e _).mpr ?_⟩
      rw [sub_sub_cancel]
      exact (mem_filter.mp hx).2
    intro y hy
    have he := (mem_filter.mp hy).2
    rw [he, show t - y = s.val * (y * (1 - y)) by rw [← he, arg]; ring,
      map_mul, map_mul, Int.cast_mul, Int.cast_mul, ← mul_assoc, ← mul_assoc,
      ← sq, ← Int.cast_pow, quadraticChar_sq_one hs, Int.cast_one, one_mul]
  rw [rootTransfer hk, sum_mul]
  congr 1
  have hn (z : K) (hz : z ^ 2 = t * (t - 1)) : 2 * t - 1 + 2 * z ≠ 0 := by
    intro he
    have h : (1 : K) = 0 := by linear_combination (2 * t - 1 - 2 * z) * he + 4 * hz
    exact one_ne_zero h
  have hv (v : Kˣ) (he : vertex 1 v = t) : (v.val + 1) ^ 2 = t * (4 * v.val) :=
    (div_eq_iff (mul_ne_zero h4 v.ne_zero)).mp he
  refine sum_bij' (fun z hz => Units.mk0 _ (hn z (mem_filter.mp hz).2))
    (fun v _ => (v.val - (2 * t - 1)) / 2) ?_ ?_ ?_ ?_ ?_
  · intro z hz
    refine mem_filter.mpr ⟨mem_univ _, (div_eq_iff (mul_ne_zero h4
      (hn z (mem_filter.mp hz).2))).mpr ?_⟩
    rw [Units.val_mk0]
    linear_combination 4 * (mem_filter.mp hz).2
  · intro v he
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    field_simp
    linear_combination hv v (mem_filter.mp he).2
  · intro z _
    simp only [Units.val_mk0]
    field_simp
    ring
  · intro v _
    apply Units.ext
    simp only [Units.val_mk0]
    field_simp
    ring
  intro z hz
  have h : vertex 1 (Units.mk0 _ (hn z (mem_filter.mp hz).2)) = t := by
    unfold vertex
    rw [Units.val_mk0, div_eq_iff (mul_ne_zero h4 (hn z (mem_filter.mp hz).2))]
    linear_combination 4 * (mem_filter.mp hz).2
  rw [h, Units.val_mk0, show r + 2 * z = 2 * t - 1 + 2 * z - s.val⁻¹ by unfold r; ring]

private theorem extL2 (hf : Quartet.matOpNormLe (convMat f) M) :
    ∑ t, extZero f t ^ 2 ≤ M ^ 2 := by
  have e := sum_units_eq_sub (fun t => extZero f t ^ 2)
  simp only [ext_unit, show extZero f 0 = 0 by simp [extZero], zero_pow (by decide : 2 ≠ 0),
    sub_zero] at e
  rw [← e]
  exact sum_sq_le_of_matOpNormLe_convMat hf

private theorem doubleEnergy (hq : Fintype.card K % 4 = 1) (F : K → ℝ) :
    ∑ s : Kˣ, (∑ y : K, χ y * χ (1 - y) * F (arg s y)) ^ 2 ≤
      2 * (q * (2 * ∑ x, F x ^ 2)) := by
  have hk := Basic.ringChar_ne_two_of_card_mod_four hq
  let H := fun v : Kˣ => F (vertex 1 v)
  have h2 := Ring.two_ne_zero hk
  have h4 : (4 : K) ≠ 0 := by rw [show (4 : K) = 2 * 2 by ring]; exact mul_ne_zero h2 h2
  have hh : ∑ t, extZero H t ^ 2 ≤ 2 * ∑ t, F t ^ 2 := by
    have e := sum_units_eq_sub (fun t => extZero H t ^ 2)
    simp only [ext_unit, show extZero H 0 = 0 by simp [extZero], zero_pow (by decide : 2 ≠ 0),
      sub_zero] at e
    rw [← e]
    refine twice (vertex 1) F ?_
    intro x y hy
    have hu (z : Kˣ) (hz : vertex 1 z = vertex 1 x) (hn : z ≠ x) : z.val * x.val = 1 := by
      have hx := x.ne_zero
      have hz' := z.ne_zero
      unfold vertex at hz
      field_simp at hz
      have he : (z.val - x.val) * (z.val * x.val - 1) = 0 := by linear_combination hz
      exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left
        (sub_ne_zero.mpr fun h => hn (Units.ext h)))
    exact or_iff_not_imp_left.mpr fun hn w hw hw' =>
      Units.ext (mul_right_cancel₀ x.ne_zero ((hu w hw hw').trans (hu y hy hn).symm))
  refine le_trans (b := ∑ t, conf (extZero H) t ^ 2) ?_
    (((confL2 hq _).trans (mul_le_mul_of_nonneg_left hh (by positivity))).trans
      (by exact le_mul_of_one_le_left (by positivity) (by norm_num)))
  have e (s : Kˣ) : ∑ v : Kˣ, χ (v.val - s.val⁻¹) * F (vertex 1 v) =
      conf (extZero H) s.val⁻¹ := by
    have he := sum_units_eq_sub (fun t => χ (s.val⁻¹ - t) * extZero H t)
    simp only [ext_unit, show extZero H 0 = 0 by simp [extZero], mul_zero, sub_zero] at he
    rw [conf, ← he]
    refine sum_congr rfl fun v _ => ?_
    rw [← quadraticChar_neg_real hq, neg_sub]
  have sqc (s : Kˣ) : χ s.val ^ 2 = 1 := wt_sq true s
  simp only [doubleTransfer hk, e, mul_pow, sqc, one_mul]
  have hi := Equiv.sum_comp (Equiv.inv Kˣ) (fun s => conf (extZero H) s.val ^ 2)
  simp only [Equiv.inv_apply, Units.val_inv_eq_inv_val] at hi
  rw [hi]
  rw [sum_units_eq_sub (fun t => conf (extZero H) t ^ 2)]
  exact sub_le_self _ (sq_nonneg _)

private def maskQ (i j : Bool) (y : K) := wt i y * wt j (1 - y)

private def rowMask (i j : Bool) (f : Kˣ → ℝ) (s : Kˣ) :=
  ∑ y : K, maskQ i j y * extZero f (arg s y)

private theorem maskEnergy (hq : Fintype.card K % 4 = 1)
    (hf : Quartet.matOpNormLe (convMat f) M) (i j : Bool) (h : i ∨ j) :
    ∑ s, rowMask i j f s ^ 2 ≤ 2 * (q * (2 * M ^ 2)) := by
  have e {F : K → ℝ} (he : ∑ t, F t ^ 2 ≤ M ^ 2) :
      2 * (q * (2 * ∑ t, F t ^ 2)) ≤ 2 * (q * (2 * M ^ 2)) := by gcongr
  cases i <;> cases j
  · simp at h
  · let F := fun t => extZero f (1 + t)
    have he : ∑ t, F t ^ 2 ≤ M ^ 2 :=
      (Equiv.sum_comp (Equiv.addLeft (1 : K)) (fun t => extZero f t ^ 2)).le.trans (extL2 hf)
    refine le_trans (le_of_eq ?_) ((rowEnergy hq F (-1)).trans (e he))
    refine sum_congr rfl fun s _ => congrArg (fun x : ℝ => x ^ 2) ?_
    symm
    refine Fintype.sum_equiv (Equiv.subLeft (1 : K)) _ _ fun y => ?_
    simp only [maskQ, wt, Bool.false_eq_true, ite_false, ite_true, one_mul, F, arg,
      Equiv.subLeft_apply, sub_sub_cancel]
    congr 2
    ring
  · refine le_trans (le_of_eq ?_) ((rowEnergy hq (extZero f) 1).trans (e (extL2 hf)))
    refine sum_congr rfl fun s _ => congrArg (fun x : ℝ => x ^ 2) ?_
    refine sum_congr rfl fun y _ => ?_
    simp only [maskQ, wt, Bool.false_eq_true, ite_false, ite_true, mul_one, arg]
    congr 2
    ring
  exact (doubleEnergy hq (extZero f)).trans (e (extL2 hf))

private theorem traceMaskQ (f g : Kˣ → ℝ) (i j : Bool) :
    (convMat f * (maskMat K i j * (Row5ArbitraryDegreeMobiusClosurePush.block g true *
      J))).trace = ∑ s, (rowMask i j f s - maskQ i j (1 : K) * extZero f 1) * signed true g s := by
  let H := maskMat K i j * (Row5ArbitraryDegreeMobiusClosurePush.block g true * J)
  let F := fun y z : K => maskQ i j y * extZero f (y * z) *
    extZero (signed true g) ((z - 1) / (1 - y))
  have he (x y : Kˣ) : convMat f x y * H y x = F y (x⁻¹ : Kˣ) := by
    unfold H
    rw [maskMat, Matrix.diagonal_mul, mul_permRj_apply]
    have e := entry g true (y * x) x⁻¹
    rw [mul_inv_cancel_right, Units.val_mul, Units.val_inv_eq_inv_val,
      mul_inv_cancel_right₀ x.ne_zero] at e
    rw [e]
    unfold F
    rw [← Units.val_mul, ext_unit, signedExt, ← neg_div, neg_sub, Units.val_inv_eq_inv_val]
    rw [show maskVal K i j y = maskQ i j y.val by rfl, convMat_apply, ite_eq_left rfl]
    ring
  have hz (y : K) : F y 0 = 0 := by simp [F, extZero]
  have e (y : K) : ∑ z : K, F y z = ∑ s : Kˣ,
      (maskQ i j y * extZero f (arg s y) - if y = 1 then maskQ i j (1 : K) * extZero f 1 else 0) *
        signed true g s := by
    by_cases hy : y = 1
    · simp [hy, F, extZero, arg]
    let T := fun s : K => maskQ i j y * extZero f (y * (1 + s * (1 - y))) *
      extZero (signed true g) s
    have h := sum_units_eq_sub T
    rw [show T 0 = 0 by simp [T, extZero], sub_zero] at h
    refine Eq.trans (b := ∑ s, T s) ?_ (by rw [← h]; simp [T, hy, ext_unit, arg])
    symm
    have h1 : 1 - y ≠ 0 := sub_ne_zero.mpr (Ne.symm hy)
    refine Fintype.sum_equiv ((Equiv.mulRight₀ (1 - y) h1).trans (Equiv.addLeft 1)) _ _
      fun s => ?_
    simp [T, F, mul_div_cancel_right₀ _ h1]
  change (convMat f * H).trace = _
  rw [Matrix.trace]
  simp only [Matrix.diag_apply]
  have step (x : Kˣ) : (convMat f * H) x x =
      ∑ y : Kˣ, F y (x⁻¹ : Kˣ) := by rw [Matrix.mul_apply]; simp_rw [he]
  simp_rw [step]
  rw [sum_comm]
  have ez (y : Kˣ) : ∑ x : Kˣ, F y (x⁻¹ : Kˣ) = ∑ z : K, F y z := by
    refine (Equiv.sum_comp (Equiv.inv Kˣ) (fun x => F y x)).trans ?_
    rw [sum_units_eq_sub, hz, sub_zero]
  simp_rw [ez, e]
  rw [sum_comm]
  refine sum_congr rfl fun s _ => ?_
  rw [← sum_mul]
  let T := fun y : K => maskQ i j y * extZero f (arg s y) -
    if y = 1 then maskQ i j (1 : K) * extZero f 1 else 0
  have h := sum_units_eq_sub T
  rw [show T 0 = 0 by simp [T, arg, extZero], sub_zero] at h
  rw [h]
  simp [T, sum_sub_distrib, rowMask]

private theorem parMask (hq : Fintype.card K % 4 = 1)
    (hf : Quartet.matOpNormLe (convMat f) M) (hg : Quartet.matOpNormLe (convMat g) L)
    (i j : Bool) :
    |(convMat f * (maskMat K i j * (Row5ArbitraryDegreeMobiusClosurePush.block g true *
      J))).trace| / N ≤ 4 * M * L / Real.sqrt q := by
  by_cases h : i ∨ j
  swap
  · obtain ⟨hi, hj⟩ := not_or.mp h
    simp only [Bool.not_eq_true] at hi hj
    rw [hi, hj, Row5RuleAndCenterClosing.maskMat_false_false, Matrix.one_mul]
    exact parabolicBound hq true hf hg
  let T := rowMask i j f
  have hm := hf.1
  have hl := hg.1
  have hs := maskEnergy hq hf i j h
  have ht : |∑ s, T s * signed true g s| ≤ 2 * Real.sqrt q * M * L := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_abs]
    refine (sum_mul_sq_le_sq_mul_sq univ T (signed true g)).trans ((mul_le_mul hs
      ((signedSum true g (fun t => t ^ 2)).le.trans (sum_sq_le_of_matOpNormLe_convMat hg))
        (by positivity) (by positivity)).trans ?_)
    simp only [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ q)]
    nlinarith [show 0 ≤ q * M ^ 2 * L ^ 2 by positivity]
  have hb : |extZero f 1| ≤ M := by
    apply le_of_sq_le_sq _ hm
    rw [sq_abs]
    exact (single_le_sum (f := fun u => extZero f u ^ 2) (fun _ _ => sq_nonneg _)
      (mem_univ _)).trans (extL2 hf)
  have hk : |maskQ i j (1 : K) * extZero f 1 * ∑ s, signed true g s| ≤ M * L := by
    rw [abs_mul, abs_mul, signedSum true g (fun t => t)]
    have he : |maskQ i j (1 : K)| ≤ 1 := AppendixAMellinStep.abs_maskVal_le_one i j (1 : Kˣ)
    exact mul_le_mul ((mul_le_mul he hb (abs_nonneg _) zero_le_one).trans (one_mul M).le)
      (abs_sum_le_of_matOpNormLe_convMat hg) (by positivity) hm
  rw [traceMaskQ]
  simp_rw [sub_mul, sum_sub_distrib, ← mul_sum]
  have hr : 2 ≤ Real.sqrt q := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    linarith [five_le_card hq]
  refine (div_le_div_of_nonneg_right ((abs_sub ..).trans (add_le_add ht hk))
    card_units_real_pos.le).trans ?_
  rw [card_units_real hq]
  calc
    _ ≤ 3 * M * L * (Real.sqrt q / (q - 1)) := by
      rw [← mul_div_assoc]
      have he := mul_le_mul_of_nonneg_right hr (mul_nonneg hm hl)
      exact div_le_div_of_nonneg_right (by nlinarith) (by linarith [five_le_card hq])
    _ ≤ 3 * M * L * ((5 / 4) / Real.sqrt q) :=
      mul_le_mul_of_nonneg_left (sqrt_div_card_sub_one_le hq) (by positivity)
    _ ≤ _ := by
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (by nlinarith [mul_nonneg hm hl]) (by positivity)

private theorem allPar (hq : Fintype.card K % 4 = 1)
    (hf : Quartet.matOpNormLe (convMat f) M) (hg : Quartet.matOpNormLe (convMat g) L)
    (i j k l : Bool) :
    |(convMat f * (D i * R * D j) * (convMat g * (D k * R * D l * J))).trace| / N ≤
      4 * M * L / Real.sqrt q := by
  have h := parMask hq (masked_conv_norm l hf) (masked_conv_norm k hg) (xor l i) (xor j k)
  have hr (u v : Bool) : maskMat K u v * R = D u * R * D v := by
    rw [Matrix.mul_assoc, Row5RuleAndCenterClosing.permTorusMat_mul_maskMat hq,
      maskPermB_permRr, ← Matrix.mul_assoc]
    simp [maskMat_mul_maskMat]
  unfold Row5ArbitraryDegreeMobiusClosurePush.block at h
  rw [← mask_conjugate_conv, ← mask_conjugate_conv] at h
  simp only [ite_true, ← Matrix.mul_assoc] at h
  rw [Matrix.mul_assoc _ (maskMat K (xor l i) (xor j k)) (R), hr] at h
  have hm (a b : Bool) : D a * D (xor a b) = D b := by
    rw [dmul, ← Bool.xor_assoc, Bool.xor_self, Bool.false_xor]
  have hn (a b : Bool) : D (xor a b) * D b = D a := by
    rw [dmul, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
  dsimp only at hm hn h
  simp only [Matrix.mul_assoc] at h
  rw [← Matrix.mul_assoc (maskMat K l false) (maskMat K (xor l i) false), hm,
    ← Matrix.mul_assoc (maskMat K (xor j k) false) (maskMat K k false), hn,
    Matrix.trace_mul_comm (maskMat K l false)] at h
  have hj : J * D l = D l * J := by simpa using jmask hq l false
  dsimp only at hj
  simpa only [Matrix.mul_assoc, hj] using h

section Chirp
open Polynomial

private def mix (ψ : AddChar K ℂ) (a b : K) :=
  ∑ x : K, (quadraticChar K x : ℂ) * ψ (a * x ^ 2 + b * x)

private theorem gaussEval (hk : ringChar K ≠ 2) (hψ : ψ ≠ 1) (ha : a ≠ 0) (b : K) :
    ∑ x, ψ (a * x ^ 2 + b * x) =
      ψ (-(b ^ 2) / (4 * a)) * ((quadraticChar K a : ℂ) * quadGaussSum ψ) := by
  have h2 := Ring.two_ne_zero hk
  have e : ∑ x, ψ (a * x ^ 2) = (quadraticChar K a : ℂ) * quadGaussSum ψ := by
    rw [squares hk (fun t => ψ (a * t))]
    simp only [add_mul, one_mul, sum_add_distrib, ortho hψ ha, add_zero, quadGaussSum_mul_left hk]
  rw [← e, mul_sum]
  refine Fintype.sum_equiv (Equiv.addRight (b / (2 * a))) _ _ fun x => ?_
  rw [← AddChar.map_add_eq_mul, Equiv.coe_addRight]
  congr 1
  rw [show (4 : K) = 2 * 2 by ring]
  field_simp
  ring

private theorem cubicBound (hk : ringChar K ≠ 2) {m : ℕ} (hm : 1 < m) (ho : Odd m)
    (v : K) :
    ‖∑ x : K, (quadraticChar K ((x ^ m - x + v) * (1 - (x ^ m - x + v) ^ 2)) : ℂ)‖ ≤
      (3 * (m : ℝ)) * Real.sqrt q := by
  let T : K[X] := X ^ m - X + C v
  have ht : T.natDegree = m := by
    have he : (X ^ m - X : K[X]).natDegree = m := by
      rw [natDegree_sub_eq_left_of_natDegree_lt (by simpa using hm), natDegree_X_pow]
    unfold T
    rw [natDegree_add_eq_left_of_natDegree_lt (by simp [he]; omega), he]
  have hn : (1 - T ^ 2).natDegree = 2 * m := by
    rw [natDegree_sub_eq_right_of_natDegree_lt (by simp [ht]; omega), natDegree_pow, ht]
  have hd : (T * (1 - T ^ 2)).natDegree = 3 * m := by
    rw [natDegree_mul (by intro h; simp [h] at ht; omega)
      (by intro h; rw [h, natDegree_zero] at hn; omega), ht, hn]
    omega
  have hs (c : K) (P : K[X]) : T * (1 - T ^ 2) ≠ C c * P ^ 2 := by
    intro h
    by_cases hc : c = 0
    · simp [h, hc] at hd
      omega
    rw [h, natDegree_mul (by simp [hc]) (by
      intro he
      rw [he, mul_zero, natDegree_zero] at hd
      omega), natDegree_C, natDegree_pow] at hd
    obtain ⟨n, e⟩ := ho
    omega
  have h := WeilQuadraticPolyBound.norm_sum_quadraticChar_poly_le hk hs
  rw [hd] at h
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (show ((3 * m - 1 : ℕ) : ℝ) ≤ 3 * m by exact_mod_cast Nat.sub_le _ _) (by positivity))
  simpa [T] using h

private theorem cubicUniform (hk : ringChar K ≠ 2) {m : ℕ} (hm : 1 < m) (ho : Odd m)
    (hi : ∀ x : K, ψ (c * (x ^ m - x)) = 1) :
    ‖∑ t : K, ψ (c * t) * (quadraticChar K (t * (1 - t ^ 2)) : ℂ)‖ ≤
      (3 * (m : ℝ)) * Real.sqrt q := by
  let H := fun t : K => (quadraticChar K (t * (1 - t ^ 2)) : ℂ)
  have e (x : K) : ∑ v : K, ψ (c * v) * H (x ^ m - x + v) = ∑ t, ψ (c * t) * H t := by
    refine Fintype.sum_equiv (Equiv.addLeft (x ^ m - x)) _ _ fun v => ?_
    simp [mul_add, AddChar.map_add_eq_mul, hi]
  apply le_of_mul_le_mul_left _ (Nat.cast_pos (α := ℝ) |>.mpr (Fintype.card_pos (α := K)))
  rw [← Complex.norm_natCast, ← norm_mul, ← nsmul_eq_mul, ← card_univ, ← sum_const]
  rw [← sum_congr rfl (fun x _ => e x), sum_comm]
  refine (norm_sum_le ..).trans ?_
  simp only [← mul_sum, norm_mul, AddChar.norm_apply, one_mul]
  exact (sum_le_card_nsmul _ _ _ fun v _ => cubicBound hk hm ho v).trans (by simp)

private theorem mixSquare (hk : ringChar K ≠ 2) (ψ : AddChar K ℂ) (a b : K) :
    mix ψ a b * starRingEnd ℂ (mix ψ a b) =
      ∑ h : K, ∑ k : K, (quadraticChar K ((k + h) * (k - h)) : ℂ) *
        ψ (a * (4 * k * h) + b * (2 * h)) := by
  unfold mix
  rw [map_sum, sum_mul]
  simp only [mul_sum]
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  let e : K × K ≃ K × K :=
    { toFun := fun p => (p.2 + p.1, p.2 - p.1)
      invFun := fun p => ((p.1 - p.2) / 2, (p.1 + p.2) / 2)
      left_inv := by
        have h := Ring.two_ne_zero hk
        intro p
        ext <;> dsimp <;> field_simp <;> ring
      right_inv := by
        have h := Ring.two_ne_zero hk
        intro p
        ext <;> dsimp <;> field_simp <;> ring }
  symm
  refine Fintype.sum_equiv e _ _ fun p => ?_
  rw [show e p = (p.2 + p.1, p.2 - p.1) from rfl]
  simp only [map_mul, map_intCast, Int.cast_mul, ← AddChar.map_neg_eq_conj]
  rw [mul_mul_mul_comm (_ : ℂ) (ψ _) (_ : ℂ) (ψ _), ← AddChar.map_add_eq_mul]
  congr 2
  ring

/-- In the absolute square, rescale the sum coordinate by the difference coordinate.
Completing the square leaves a linear phase against a cubic character. -/
private theorem mixUniform (hk : ringChar K ≠ 2) (hψ : ψ ≠ 1) (ha : a ≠ 0) (b : K)
    {m : ℕ} (hm : 1 < m) (ho : Odd m)
    (hi : ∀ x : K, ψ ((-((2 * b) ^ 2) / (4 * (4 * a))) * (x ^ m - x)) = 1) :
    ‖mix ψ a b‖ ≤ (2 + 3 * m) * Real.sqrt q := by
  let A := 4 * a
  let B := 2 * b
  let c := -(B ^ 2) / (4 * A)
  let G := quadGaussSum ψ
  let F := fun h k : K => (quadraticChar K ((k + h) * (k - h)) : ℂ) *
    ψ (a * (4 * k * h) + b * (2 * h))
  let H := fun k h : K => (quadraticChar K (k ^ 2 - 1) : ℂ) *
    ψ (A * k * h ^ 2 + B * h)
  have h2 := Ring.two_ne_zero hk
  have h4 : (4 : K) ≠ 0 := by rw [show (4 : K) = 2 * 2 by ring]; exact mul_ne_zero h2 h2
  have hA := mul_ne_zero h4 ha
  have e (h : K) (hh : h ≠ 0) : ∑ k, H k h = ∑ k, F h k := by
    refine Fintype.sum_equiv (Equiv.mulLeft₀ h hh) _ _ fun k => ?_
    simp only [F, H, Equiv.mulLeft₀_apply, A, B]
    rw [show (h * k + h) * (h * k - h) = h ^ 2 * (k ^ 2 - 1) by ring, map_mul,
      quadraticChar_sq_one' hh, one_mul]
    congr 2
    ring
  have unit (x : K) : ‖(quadraticChar K x : ℂ)‖ ≤ 1 := by
    by_cases hx : x = 0
    · simp [hx]
    exact (normQ hx).le
  have small (T : K → ℂ) (ht : ∀ k, ‖T k‖ ≤ 1) : ‖∑ k, T k‖ ≤ q := by
    exact (norm_sum_le ..).trans ((sum_le_card_nsmul _ _ _ (fun k _ => ht k)).trans (by simp))
  let U := fun t : K => ψ (c * t) * (quadraticChar K (t * (1 - t ^ 2)) : ℂ)
  have key (k : K) (hk' : k ≠ 0) :
      ∑ h, H k h = U k⁻¹ * ((quadraticChar K A : ℂ) * G) := by
    unfold H U G
    rw [← mul_sum, gaussEval hk hψ (mul_ne_zero hA hk'), map_mul (quadraticChar K) A,
      show -(B ^ 2) / (4 * (A * k)) = c * k⁻¹ by unfold c; field_simp,
      show k⁻¹ * (1 - (k⁻¹) ^ 2) = (k ^ 3)⁻¹ * (k ^ 2 - 1) by field_simp,
      map_mul (quadraticChar K) (k ^ 3)⁻¹, invQ _ (pow_ne_zero _ hk'),
      show k ^ 3 = k ^ 2 * k by ring, map_mul (quadraticChar K) (k ^ 2),
      quadraticChar_sq_one' hk', one_mul, Int.cast_mul, Int.cast_mul]
    ring
  have err {P Q : K → ℂ} (he : ∀ x, x ≠ 0 → P x = Q x) :
      ∑ x, P x = ∑ x, Q x + P 0 - Q 0 := by
    have h := sum_congr (s₁ := univ.erase 0) rfl fun x hx => he x (mem_erase.mp hx).1
    rw [← add_sum_erase _ P (mem_univ 0), ← add_sum_erase _ Q (mem_univ 0), h]
    ring
  have eq : ∑ h, ∑ k, F h k =
      ((∑ x, U x) * ((quadraticChar K A : ℂ) * G) + ∑ h, H 0 h) +
        ∑ k, F 0 k - ∑ k, H k 0 := by
    rw [err (P := fun h => ∑ k, F h k) (Q := fun h => ∑ k, H k h) (fun h hh => (e h hh).symm),
      sum_comm, err (P := fun k => ∑ h, H k h)
        (Q := fun k => U k⁻¹ * ((quadraticChar K A : ℂ) * G)) key, ← sum_mul,
      show ∑ i, U i⁻¹ = ∑ i, U i from Equiv.sum_comp (Equiv.inv K) U]
    simp [U]
  have hG : ‖G‖ = Real.sqrt q := norm_quadGaussSum hk hψ (RingHom.id ℂ)
  have hh : ‖mix ψ a b‖ ^ 2 ≤ 3 * m * Real.sqrt q * (1 * Real.sqrt q) + q + q + q := by
    rw [sq]
    have he := congrArg norm (mixSquare hk ψ a b)
    rw [norm_mul, RCLike.norm_conj] at he
    change _ = ‖∑ h, ∑ k, F h k‖ at he
    rw [he, eq]
    refine (norm_sub_le ..).trans (add_le_add ((norm_add_le ..).trans
      (add_le_add ((norm_add_le ..).trans (add_le_add ?_ ?_)) ?_)) ?_)
    · rw [norm_mul, norm_mul, hG, normQ hA]
      exact mul_le_mul_of_nonneg_right (cubicUniform hk hm ho hi) (by positivity)
    · exact small _ fun h => by simp only [H, norm_mul, AddChar.norm_apply, mul_one]; exact unit _
    · exact small _ fun k => by simp only [F, norm_mul, AddChar.norm_apply, mul_one]; exact unit _
    · exact small _ fun k => by simp only [H, norm_mul, AddChar.norm_apply, mul_one]; exact unit _
  apply le_of_sq_le_sq _ (by positivity)
  refine hh.trans ?_
  rw [one_mul, mul_assoc, ← sq, mul_pow, Real.sq_sqrt (by positivity : 0 ≤ q)]
  nlinarith [show 0 ≤ q by positivity, show 0 ≤ (m : ℝ) * q by positivity,
    show 0 ≤ (m : ℝ) ^ 2 * q by positivity]

private def phaseQ (ψ : AddChar K ℂ) (a b s n : K) :=
  (quadraticChar K n : ℂ) * ψ (a * (s ^ 2 - 2 * n) + b * s)

private theorem phaseBound (hk : ringChar K ≠ 2) (hψ : ψ ≠ 1) (ha : a ≠ 0) (b : K) :
    ‖∑ x : K, ∑ t : K, phaseQ ψ a b (2 * x) (x ^ 2 - t)‖ ≤ q := by
  have e (x : K) : ∑ t : K, phaseQ ψ a b (2 * x) (x ^ 2 - t) =
      ∑ n, phaseQ ψ a b (2 * x) n := Equiv.sum_comp (Equiv.subLeft (x ^ 2)) _
  simp_rw [e]
  have h (x n : K) : phaseQ ψ a b (2 * x) n = ψ ((4 * a) * x ^ 2 + 2 * b * x) *
      ((quadraticChar K n : ℂ) * ψ ((-(2 * a)) * n)) := by
    rw [phaseQ, mul_left_comm (ψ _) (_ : ℂ), ← AddChar.map_add_eq_mul]
    congr 2
    ring
  have h2 := Ring.two_ne_zero hk
  have h4 : (4 : K) ≠ 0 := by rw [show (4 : K) = 2 * 2 by ring]; exact mul_ne_zero h2 h2
  have hg : ‖quadGaussSum ψ‖ = Real.sqrt q := norm_quadGaussSum hk hψ (RingHom.id ℂ)
  simp_rw [h, ← mul_sum, ← sum_mul]
  rw [quadGaussSum_mul_left hk, gaussEval hk hψ (mul_ne_zero h4 ha)]
  simp only [norm_mul, AddChar.norm_apply, normQ (mul_ne_zero h4 ha),
    normQ (neg_ne_zero.mpr (mul_ne_zero h2 ha)), hg, one_mul,
    Real.mul_self_sqrt (by positivity : 0 ≤ q), le_refl]

section Extension
open QuadraticAlgebra

variable {d : K} [Fact (¬ IsSquare d)]
local notation "E" => QuadraticAlgebra K d 0
local notation "ι" => algebraMap K E

variable [Fintype (QuadraticAlgebra K d 0)] [DecidableEq (QuadraticAlgebra K d 0)]

private theorem normChar (hq : Fintype.card K % 4 = 1) (z : E) :
    quadraticChar K (QuadraticAlgebra.norm z) = quadraticChar E z := by
  let w : E := ⟨0, 1⟩
  have hw : quadraticChar K (QuadraticAlgebra.norm w) = -1 := by
    have hd := quadraticChar_neg_one_iff_not_isSquare.mpr (Fact.out : ¬ IsSquare d)
    rw [show QuadraticAlgebra.norm w = -1 * d by simp [w, norm_def], map_mul,
      Basic.quadraticChar_neg_one_of_card_mod_four hq, one_mul, hd]
  have e (x : E) (hx : quadraticChar E x = 1) :
      quadraticChar K (QuadraticAlgebra.norm x) = 1 := by
    have h : x ≠ 0 := by intro he; simp [he] at hx
    obtain ⟨y, hy⟩ := (quadraticChar_one_iff_isSquare h).mp hx
    apply (quadraticChar_one_iff_isSquare (mt norm_eq_zero_iff_eq_zero.mp h)).mpr
    exact ⟨QuadraticAlgebra.norm y, by rw [hy, map_mul]⟩
  have hn : w ≠ 0 := by intro he; simp [he] at hw
  have hneg := (quadraticChar_dichotomy hn).resolve_left fun he => by
    have := e w he
    omega
  by_cases hz : z = 0
  · simp [hz]
  rcases quadraticChar_dichotomy hz with h | h
  · exact (e z h).trans h.symm
  have he := e (w * z) (by rw [map_mul, hneg, h]; norm_num)
  rw [map_mul, map_mul, hw] at he
  omega

private theorem mixDouble (hq : Fintype.card K % 4 = 1) (hψ : ψ ≠ 1)
    (ha : a ≠ 0) (b : K) :
    ‖mix ψ a b ^ 2 + mix (liftChar d ψ) (ι a) (ι b)‖ ≤ 2 * q := by
  have hk := Basic.ringChar_ne_two_of_card_mod_four hq
  have e : mix ψ a b ^ 2 = ∑ x : K, ∑ y : K, phaseQ ψ a b (2 * x) (x ^ 2 - y ^ 2) := by
    rw [← splitPair hk, sq, mix, sum_mul]
    refine sum_congr rfl fun x _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun y _ => ?_
    rw [phaseQ, map_mul, Int.cast_mul, mul_mul_mul_comm, ← AddChar.map_add_eq_mul]
    congr 2
    ring
  have he : mix (liftChar d ψ) (ι a) (ι b) =
      ∑ x : K, ∑ y : K, phaseQ ψ a b (2 * x) (x ^ 2 - d * y ^ 2) := by
    unfold mix
    rw [← Equiv.sum_comp (equivProd d 0).symm, Fintype.sum_prod_type]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    rw [← normChar hq]
    change _ * ψ (trace _) = _
    simp [phaseQ, equivProd, trace_def, norm_def, pow_two, mul_assoc]
    ring_nf
    exact .inl trivial
  rw [e, he, ← sum_add_distrib]
  have h (x : K) := complement hk (Fact.out : ¬ IsSquare d)
    (fun t => phaseQ ψ a b (2 * x) (x ^ 2 - t))
  simp_rw [h, ← mul_sum]
  rw [norm_mul, Complex.norm_ofNat]
  exact mul_le_mul_of_nonneg_left (phaseBound hk hψ ha b) (by norm_num)

end Extension

open QuadraticAlgebra in
private theorem mixIter (m : ℕ) (hm : 1 < m) (ho : Odd m) (n : ℕ)
    (hq : Fintype.card K % 4 = 1) (hψ : ψ ≠ 1) (ha : a ≠ 0) (b : K)
    (hp : ∃ r : ℕ, m = ringChar K ^ (r + 1))
    (hi : ∀ x : K, ψ ((-((2 * b) ^ 2) / (4 * (4 * a))) * (x ^ m - x)) = 1) :
    ‖mix ψ a b‖ ≤ (2 + (3 * (m : ℝ)) / 4 ^ n) * Real.sqrt q := by
  induction n generalizing K with
  | zero =>
    simpa using mixUniform (Basic.ringChar_ne_two_of_card_mod_four hq) hψ ha b hm ho hi
  | succ n ih =>
    have hk := Basic.ringChar_ne_two_of_card_mod_four hq
    obtain ⟨d, hd⟩ := FiniteField.exists_nonsquare hk
    let : Fact (¬ IsSquare d) := ⟨hd⟩
    let L := QuadraticAlgebra K d 0
    let : Fintype L := Fintype.ofEquiv (K × K) (equivProd d 0).symm
    classical
    let i := algebraMap K L
    have hchar : ringChar K = ringChar L := Algebra.ringChar_eq K L
    have hψ' : liftChar d ψ ≠ 1 := by
      intro e
      apply hψ
      ext x
      have h : ψ (trace (i (x / 2))) = 1 := DFunLike.congr_fun e (i (x / 2))
      rw [trace_algebraMap, mul_div_cancel₀ _ (Ring.two_ne_zero hk)] at h
      exact h
    have ht (z : L) : trace (z ^ m) = trace z ^ m := by
      apply i.injective
      unfold i
      rw [map_pow (algebraMap K L), algebraMap_trace_eq_add_star,
        algebraMap_trace_eq_add_star, star_pow]
      obtain ⟨r, hr⟩ := hp
      obtain ⟨_, hprime, _⟩ := FiniteField.card L (ringChar L)
      let : Fact (ringChar L).Prime := ⟨hprime⟩
      rw [hr, hchar, add_pow_expChar_pow]
    have hi' (z : L) : liftChar d ψ
        ((-((2 * i b) ^ 2) / (4 * (4 * i a))) * (z ^ m - z)) = 1 := by
      change ψ (trace _) = 1
      rw [show -((2 * i b) ^ 2) / (4 * (4 * i a)) =
        i (-((2 * b) ^ 2) / (4 * (4 * a))) by simp [map_ofNat],
        ← Algebra.smul_def, map_smul, map_sub, ht]
      exact hi _
    rw [hchar] at hp
    have hcard : Fintype.card L = Fintype.card K ^ 2 := by
      rw [Fintype.card_congr (equivProd d 0), Fintype.card_prod, pow_two]
    have hq' : Fintype.card L % 4 = 1 := by rw [hcard, sq, Nat.mul_mod, hq]
    have h := ih hq' hψ' ((_root_.map_ne_zero i).mpr ha) (i b) hp hi'
    change ‖mix _ _ _‖ ≤ _ * Real.sqrt (Fintype.card L) at h
    rw [hcard, Nat.cast_pow, Real.sqrt_sq (by positivity)] at h
    rw [pow_succ, ← div_div]
    apply le_of_sq_le_sq _ (by positivity)
    let T := mix (liftChar d ψ) (i a) (i b)
    have he := (norm_sub_le (mix ψ a b ^ 2 + T) T).trans
      (add_le_add (mixDouble (d := d) hq hψ ha b) h)
    rw [add_sub_cancel_right, norm_pow] at he
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    refine he.trans ?_
    rw [← add_mul]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    nlinarith [sq_nonneg (3 * (m : ℝ) / 4 ^ n / 4)]

open Filter in
private theorem mixBound (hq : Fintype.card K % 4 = 1) (hψ : ψ ≠ 1)
    (ha : a ≠ 0) (b : K) : ‖mix ψ a b‖ ≤ 2 * Real.sqrt q := by
  obtain ⟨r, _, hr⟩ := FiniteField.card K (ringChar K)
  have hp : ∃ s : ℕ, Fintype.card K = ringChar K ^ (s + 1) :=
    ⟨r.val - 1, by rw [Nat.sub_add_cancel r.pos, hr]⟩
  have ho : Odd (Fintype.card K) := by rw [Nat.odd_iff]; omega
  have h := mixIter (ψ := ψ) (a := a) (Fintype.card K) Fintype.one_lt_card ho
  have ht := (tendsto_const_nhds (x := (2 : ℝ))).add
    (tendsto_const_nhds (x := 3 * q) |>.div_atTop
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 4)))
  rw [add_zero] at ht
  exact ge_of_tendsto (ht.mul_const _) (Filter.Eventually.of_forall fun n =>
    h n hq hψ ha b hp (fun x => by simp [FiniteField.pow_card]))

/-- The multiplier needed when a complement mask meets an inversion. -/
theorem abs_sum_quadraticChar_mul_quadratic_phase_le (hq : Fintype.card K % 4 = 1)
    (hψ : ψ ≠ 1) (ha : a ≠ 0) (b : K) :
    ‖∑ x : K, (quadraticChar K x : ℂ) * ψ (a * x ^ 2 + b * x)‖ ≤ 2 * Real.sqrt q :=
  mixBound hq hψ ha b

end Chirp

private def freq (ψ : AddChar K ℂ) (F : K → ℂ) (p : K) :=
  ∑ x, F x * ψ (p * x)

omit [DecidableEq K] in
private theorem invertFreq (hψ : ψ ≠ 1) (F : K → ℂ) (t : K) :
    ∑ p, freq ψ F p * ψ (-(p * t)) = (Fintype.card K : ℂ) * F t := by
  classical
  have e (x : K) : ∑ p, ψ (p * (x - t)) =
      if x = t then (Fintype.card K : ℂ) else 0 := by
    split
    · next h => simp [h]
    · next h => simpa [mul_comm] using ortho hψ (sub_ne_zero.mpr h)
  simp only [freq, sum_mul, mul_assoc, ← AddChar.map_add_eq_mul, ← sub_eq_add_neg, ← mul_sub]
  rw [sum_comm]
  simp only [← mul_sum, e]
  simp [mul_ite, mul_comm]

omit [DecidableEq K] in
private theorem pl (hψ : ψ ≠ 1) (F : K → ℂ) :
    ∑ p, ‖freq ψ F p‖ ^ 2 = q * ∑ t, ‖F t‖ ^ 2 := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj,
    Complex.ofReal_mul, Complex.ofReal_natCast]
  have e (p : K) : starRingEnd ℂ (freq ψ F p) =
      ∑ t, ψ (-(p * t)) * starRingEnd ℂ (F t) := by
    simp [freq, map_sum, AddChar.map_neg_eq_conj, mul_comm]
  simp only [e, mul_sum, ← mul_assoc]
  rw [sum_comm]
  simp only [← sum_mul, invertFreq hψ]

omit [DecidableEq K] in
private theorem bilinear (hψ : ψ ≠ 1) (F G H : K → ℂ)
    (hh : ∀ p, ‖freq ψ H p‖ ≤ 2 * Real.sqrt q) :
    ‖∑ v, ∑ w, F v * G w * H (v - w)‖ ≤
      2 * Real.sqrt q * Real.sqrt (∑ v, ‖F v‖ ^ 2) * Real.sqrt (∑ w, ‖G w‖ ^ 2) := by
  let T := fun v => ∑ w, G w * H (v - w)
  have e (p : K) : freq ψ T p = freq ψ G p * freq ψ H p := by
    unfold freq T
    simp only [sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun w _ => ?_
    rw [mul_sum]
    symm
    refine Fintype.sum_equiv (Equiv.addLeft w) _ _ fun z => ?_
    simp [mul_add, AddChar.map_add_eq_mul]
    ring
  have ht : ∑ v, ‖T v‖ ^ 2 ≤ (2 * Real.sqrt q) ^ 2 * ∑ w, ‖G w‖ ^ 2 := by
    apply le_of_mul_le_mul_left _ (show 0 < q by positivity)
    rw [← pl hψ, mul_left_comm q, ← pl hψ, mul_sum]
    refine sum_le_sum fun p _ => ?_
    rw [e, norm_mul, mul_pow, mul_comm]
    gcongr
    exact hh p
  simp_rw [mul_assoc, ← mul_sum]
  change ‖∑ v, F v * T v‖ ≤ _
  refine (norm_sum_le ..).trans ?_
  simp only [norm_mul]
  apply le_of_sq_le_sq _ (by positivity)
  refine (sum_mul_sq_le_sq_mul_sq univ _ _).trans ?_
  rw [mul_pow, mul_pow, mul_pow _ (Real.sqrt (∑ w, ‖G w‖ ^ 2)), Real.sq_sqrt (by positivity),
    Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  exact (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ ∑ v, ‖F v‖ ^ 2)).trans
    (le_of_eq (by rw [mul_pow, Real.sq_sqrt (by positivity)]; ring))

private def pad (F : Kˣ → ℂ) (x : K) := if h : x ≠ 0 then F (Units.mk0 x h) else 0

private theorem unitBilinear (hψ : ψ ≠ 1) (F G : Kˣ → ℂ) (H : K → ℂ)
    (hh : ∀ p, ‖freq ψ H p‖ ≤ 2 * Real.sqrt q) :
    ‖∑ v, ∑ w, F v * G w * H (v.val - w.val)‖ ≤
      2 * Real.sqrt q * Real.sqrt (∑ v, ‖F v‖ ^ 2) * Real.sqrt (∑ w, ‖G w‖ ^ 2) := by
  have e (A : Kˣ → ℂ) (x : Kˣ) : pad A x.val = A x := by simp [pad, x.ne_zero]
  have z (A : Kˣ → ℂ) : pad A 0 = 0 := by simp [pad]
  have eq (A : Kˣ → ℂ) : ∑ v, ‖pad A v‖ ^ 2 = ∑ v, ‖A v‖ ^ 2 := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_sum, Complex.ofReal_sum]
    simpa only [e] using (unitsSum (fun x => (↑(‖pad A x‖ ^ 2) : ℂ)) (by simp [z])).symm
  have h := bilinear hψ (pad F) (pad G) H hh
  rw [eq, eq] at h
  refine le_trans (le_of_eq ?_) h
  congr 1
  rw [← unitsSum (fun v => ∑ w, pad F v * pad G w * H (v - w)) (by simp [z])]
  refine sum_congr rfl fun v _ => ?_
  rw [← unitsSum (fun w => pad F v.val * pad G w * H (v.val - w)) (by simp [z])]
  simp only [e]

private def weight (i : Bool) (x : K) : ℂ :=
  (wt i x : ℂ) * (quadraticChar K (1 - x) : ℂ)

private theorem wtNorm (i : Bool) (x : Kˣ) : ‖(wt i x.val : ℂ)‖ = 1 := by
  cases i
  · simp [wt]
  simpa only [wt, ite_true, Complex.ofReal_intCast] using normQ x.ne_zero

/-- Put `p = d * v ^ 2` and `w = v * z`. Completing the square in the cross term
leaves a convolution in the difference `v - w`. -/
private theorem slice (hq : Fintype.card K % 4 = 1) (hψ : ψ ≠ 1)
    (A B : K → ℂ) (i : Bool) (d : Kˣ) :
    ‖∑ v : Kˣ, ∑ z : Kˣ, weight i z.val * A (d.val * v.val ^ 2) *
      ψ (-(d.val * v.val ^ 2 * z.val)) * B (d.val * v.val ^ 2 * z.val ^ 2)‖ ≤
      2 * Real.sqrt q * Real.sqrt (∑ v : Kˣ, ‖A (d.val * v.val ^ 2)‖ ^ 2) *
        Real.sqrt (∑ w : Kˣ, ‖B (d.val * w.val ^ 2)‖ ^ 2) := by
  let F := fun v : Kˣ => (wt i v.val : ℂ) * (quadraticChar K v.val : ℂ) *
    A (d.val * v.val ^ 2) * ψ (-(d.val / 2 * v.val ^ 2))
  let G := fun w : Kˣ => (wt i w.val : ℂ) * B (d.val * w.val ^ 2) *
    ψ (-(d.val / 2 * w.val ^ 2))
  let H := fun x : K => (quadraticChar K x : ℂ) * ψ (d.val / 2 * x ^ 2)
  have h2 := Ring.two_ne_zero (Basic.ringChar_ne_two_of_card_mod_four hq)
  have h := unitBilinear hψ F G H fun p => by
    simpa only [freq, H, mix, mul_assoc, AddChar.map_add_eq_mul] using
      mixBound hq hψ (div_ne_zero d.ne_zero h2) p
  have he (v : Kˣ) : ‖F v‖ = ‖A (d.val * v.val ^ 2)‖ := by
    simp only [F, norm_mul, wtNorm, normQ v.ne_zero, AddChar.norm_apply, mul_one, one_mul]
  have hg (w : Kˣ) : ‖G w‖ = ‖B (d.val * w.val ^ 2)‖ := by
    simp only [G, norm_mul, wtNorm, AddChar.norm_apply, mul_one, one_mul]
  simp only [he, hg] at h
  refine le_trans (le_of_eq ?_) h
  congr 1
  refine sum_congr rfl fun v _ => ?_
  symm
  refine Fintype.sum_equiv (Equiv.mulLeft v⁻¹) _ _ fun w => ?_
  have hv := v.ne_zero
  have ew : weight i (v.val⁻¹ * w.val) = (wt i v.val : ℂ) * wt i w.val *
      ((quadraticChar K v.val : ℂ) * quadraticChar K (v.val - w.val)) := by
    rw [weight, wt_mul, wt_inv, show 1 - v.val⁻¹ * w.val = v.val⁻¹ * (v.val - w.val) by
      field_simp, map_mul, invQ _ hv, Complex.ofReal_mul, Int.cast_mul]
  simp only [Equiv.coe_mulLeft, Units.val_mul, Units.val_inv_eq_inv_val, ew, F, G, H]
  rw [show d.val * v.val ^ 2 * (v.val⁻¹ * w.val) ^ 2 = d.val * w.val ^ 2 by field_simp,
    show -(d.val * v.val ^ 2 * (v.val⁻¹ * w.val)) =
      -(d.val / 2 * v.val ^ 2) + -(d.val / 2 * w.val ^ 2) + d.val / 2 * (v.val - w.val) ^ 2 by
        field_simp
        ring,
    AddChar.map_add_eq_mul, AddChar.map_add_eq_mul]
  ring

private theorem slices (hq : Fintype.card K % 4 = 1) (hψ : ψ ≠ 1)
    (A B : K → ℂ) (i : Bool) :
    ‖∑ p : Kˣ, ∑ z : Kˣ, weight i z.val * A p.val *
      ψ (-(p.val * z.val)) * B (p.val * z.val ^ 2)‖ ≤
      2 * Real.sqrt q * Real.sqrt (∑ v : K, ‖A v‖ ^ 2) *
        Real.sqrt (∑ w : K, ‖B w‖ ^ 2) := by
  let T := fun p : Kˣ => ∑ z : Kˣ, weight i z.val * A p.val *
    ψ (-(p.val * z.val)) * B (p.val * z.val ^ 2)
  let U := fun (C : K → ℂ) (d : Kˣ) => Real.sqrt (∑ v : Kˣ, ‖C (d.val * v.val ^ 2)‖ ^ 2)
  have he (C : K → ℂ) : ∑ d, U C d ^ 2 ≤ N * ∑ t : K, ‖C t‖ ^ 2 := by
    have e (d : Kˣ) : U C d ^ 2 = ∑ v : Kˣ, ‖C (d.val * v.val ^ 2)‖ ^ 2 :=
      Real.sq_sqrt (by positivity)
    simp_rw [e]
    rw [sum_comm, ← nsmul_eq_mul, ← card_univ, ← sum_const]
    refine sum_le_sum fun v _ => ?_
    have eq := Equiv.sum_comp (Equiv.mulRight (v ^ 2)) (fun u : Kˣ => ‖C u.val‖ ^ 2)
    simp only [Equiv.coe_mulRight, Units.val_mul, Units.val_pow_eq_pow_val] at eq
    rw [eq, sum_units_eq_sub (fun x => ‖C x‖ ^ 2)]
    exact sub_le_self _ (sq_nonneg _)
  have cs : ∑ d, U A d * U B d ≤ N * Real.sqrt (∑ x, ‖A x‖ ^ 2) *
      Real.sqrt (∑ x, ‖B x‖ ^ 2) := by
    apply le_of_sq_le_sq _ (by positivity)
    refine (sum_mul_sq_le_sq_mul_sq univ _ _).trans
      ((mul_le_mul (he A) (he B) (by positivity) (by positivity)).trans ?_)
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    exact le_of_eq (by ring)
  apply le_of_mul_le_mul_left _ (show 0 < N from card_units_real_pos)
  change N * ‖∑ p, T p‖ ≤ _
  have e (v : Kˣ) : ∑ d, T (d * v ^ 2) = ∑ p, T p := Equiv.sum_comp (Equiv.mulRight _) T
  rw [← Complex.norm_natCast, ← norm_mul, ← nsmul_eq_mul, ← card_univ, ← sum_const,
    ← sum_congr rfl (fun v _ => e v), sum_comm, Complex.norm_natCast, card_univ]
  refine (norm_sum_le ..).trans (le_trans (b := ∑ d, 2 * Real.sqrt q * (U A d * U B d))
    (sum_le_sum fun d _ => ?_) ?_)
  · simpa only [T, U, Units.val_mul, Units.val_pow_eq_pow_val, ← mul_assoc] using
      slice hq hψ A B i d
  rw [← mul_sum]
  exact (mul_le_mul_of_nonneg_left cs (by positivity : 0 ≤ 2 * Real.sqrt q)).trans
    (le_of_eq (by ring))

private theorem weightZero (hq : Fintype.card K % 4 = 1) (i : Bool) :
    ∑ z : Kˣ, weight i z.val = -1 := by
  cases i
  · have e : ∑ x : K, (quadraticChar K (1 - x) : ℂ) = 0 := by
      refine (Equiv.sum_comp (Equiv.subLeft (1 : K)) (fun x => (quadraticChar K x : ℂ))).trans ?_
      rw [← Int.cast_sum, quadraticChar_sum_zero (Basic.ringChar_ne_two_of_card_mod_four hq)]
      simp
    have h := unitsSum (fun x : K => (quadraticChar K (1 - x) : ℂ) -
      if x = 0 then 1 else 0) (by simp)
    rw [sum_sub_distrib, sum_sub_distrib, e] at h
    simpa [weight, wt, Units.ne_zero] using h
  have h := Basic.sum_quadraticChar_mul_sub hq (one_ne_zero : (1 : K) ≠ 0)
  rw [unitsSum (weight true) (by simp [weight, wt])]
  simpa [weight, wt, mul_comm] using congrArg (fun z : ℤ => (z : ℂ)) h

private theorem linearWeight (hq : Fintype.card K % 4 = 1) (hψ : ψ ≠ 1)
    (i : Bool) (p : K) :
    ‖∑ z : Kˣ, weight i z.val * ψ (p * z.val)‖ ≤ 2 * Real.sqrt q := by
  have hk := Basic.ringChar_ne_two_of_card_mod_four hq
  have hs : 1 ≤ Real.sqrt q := Real.one_le_sqrt.mpr (by linarith [five_le_card hq])
  by_cases hp : p = 0
  · simp only [hp, zero_mul, AddChar.map_zero_eq_one, mul_one, weightZero hq, norm_neg, norm_one]
    linarith
  cases i
  · let F := fun z : K => weight false z * ψ (p * z)
    have e : ∑ z, F z = ψ p * ((quadraticChar K (-p) : ℂ) * quadGaussSum ψ) := by
      rw [← quadGaussSum_mul_left hk, mul_sum]
      symm
      refine Fintype.sum_equiv (Equiv.subLeft (1 : K)) _ _ fun z => ?_
      simp only [F, weight, wt, Bool.false_eq_true, ite_false, Complex.ofReal_one, one_mul,
        Equiv.subLeft_apply, sub_sub_cancel, mul_sub, mul_one, neg_mul]
      rw [sub_eq_add_neg, AddChar.map_add_eq_mul]
      ring
    have h := unitsSum (fun x : K => F x - if x = 0 then 1 else 0) (by simp [F, weight, wt])
    simp only [Units.ne_zero, ite_false, sub_zero, sum_sub_distrib, sum_ite_eq', mem_univ,
      ite_true, e] at h
    change ‖∑ z : Kˣ, F z.val‖ ≤ _
    rw [h]
    refine (norm_sub_le ..).trans ?_
    have hg : ‖quadGaussSum ψ‖ = Real.sqrt q := norm_quadGaussSum hk hψ (RingHom.id ℂ)
    rw [norm_mul, norm_mul, AddChar.norm_apply, normQ (neg_ne_zero.mpr hp), hg, norm_one]
    linarith
  have h2 := Ring.two_ne_zero hk
  have ha := div_ne_zero hp h2
  have hb := mul_ne_zero ha (pow_ne_zero 2 (inv_ne_zero h2))
  have e : ∑ z : Kˣ, weight true z.val * ψ (p * z.val) =
      ψ (p / 2) * kloosterman ψ (p / 2) (p / 2 * (2⁻¹) ^ 2) := by
    rw [unitsSum (fun z => weight true z * ψ (p * z)) (by simp [weight, wt]),
      kloosterman_discriminant hk hψ ha hb, mul_sum]
    symm
    refine Fintype.sum_equiv (Equiv.addRight (2 : K)⁻¹) _ _ fun x => ?_
    simp only [Equiv.coe_addRight, weight, wt, ite_true, Complex.ofReal_intCast]
    rw [← mul_assoc, ← AddChar.map_add_eq_mul, ← Int.cast_mul, ← map_mul,
      mul_div_cancel_left₀ _ ha, show p / 2 + 2 * (p / 2) * x = p * (x + 2⁻¹) by
        field_simp
        ring,
      show (x + 2⁻¹) * (1 - (x + 2⁻¹)) = -1 * (x ^ 2 - (2⁻¹) ^ 2) by field_simp; ring,
      map_mul (quadraticChar K), Basic.quadraticChar_neg_one_of_card_mod_four hq, one_mul,
      mul_comm]
  rw [e, norm_mul, AddChar.norm_apply, one_mul]
  exact abs_kloosterman_le_two_sqrt hk hψ ha hb

private def fac (r : Bool) (z : K) := if r then z ^ 2 else 1

private theorem freqBound (hq : Fintype.card K % 4 = 1) (hψ : ψ ≠ 1)
    (A B : K → ℂ) (i r : Bool) :
    ‖∑ p : K, ∑ z : Kˣ, weight i z.val * A p *
      ψ (-(p * z.val)) * B (p * fac r z.val)‖ ≤
      (2 * Real.sqrt q + 1) * Real.sqrt (∑ v : K, ‖A v‖ ^ 2) *
        Real.sqrt (∑ w : K, ‖B w‖ ^ 2) := by
  let U := fun (C : K → ℂ) => Real.sqrt (∑ v, ‖C v‖ ^ 2)
  rw [add_mul, add_mul, one_mul]
  cases r
  · refine le_add_of_le_of_nonneg ?_ (by positivity)
    refine (norm_sum_le ..).trans ?_
    have cs : ∑ p, ‖A p‖ * ‖B p‖ ≤ U A * U B := by
      unfold U
      apply le_of_sq_le_sq _ (by positivity)
      rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      exact sum_mul_sq_le_sq_mul_sq ..
    refine le_trans ?_ ((mul_le_mul_of_nonneg_left cs
      (by positivity : 0 ≤ 2 * Real.sqrt q)).trans (le_of_eq (mul_assoc ..).symm))
    rw [mul_sum]
    refine sum_le_sum fun p _ => ?_
    have e (x : Kˣ) : weight i x.val * A p * ψ (-(p * x.val)) * B (p * fac false x.val) =
        weight i x.val * ψ (-p * x.val) * (A p * B p) := by simp [fac]; ring
    simp only [e, ← sum_mul, norm_mul]
    exact mul_le_mul_of_nonneg_right (linearWeight hq hψ i (-p)) (by positivity)
  let T := fun p : K => ∑ z : Kˣ, weight i z.val * A p * ψ (-(p * z.val)) * B (p * z.val ^ 2)
  have e : ∑ p, T p = ∑ p : Kˣ, T p.val + T 0 := by
    have h := unitsSum (fun p => T p - if p = 0 then T 0 else 0) (by simp)
    simp only [Units.ne_zero, ite_false, sub_zero, sum_sub_distrib, sum_ite_eq',
      mem_univ, ite_true] at h
    exact (sub_eq_iff_eq_add.mp h.symm)
  change ‖∑ p, T p‖ ≤ _
  rw [e]
  refine (norm_add_le ..).trans (add_le_add (slices hq hψ A B i) ?_)
  have le (C : K → ℂ) : ‖C 0‖ ≤ U C := by
    apply Real.le_sqrt_of_sq_le
    exact single_le_sum (f := fun x => ‖C x‖ ^ 2) (fun _ _ => sq_nonneg _) (mem_univ _)
  simp only [T, zero_mul, neg_zero, AddChar.map_zero_eq_one, mul_one, ← sum_mul, weightZero hq,
    norm_mul, norm_neg, norm_one, one_mul]
  exact mul_le_mul (le A) (le B) (by positivity) (by positivity)

private theorem lineBound (hq : Fintype.card K % 4 = 1) (F G : K → ℝ)
    (hf : ∑ t, F t ^ 2 ≤ M ^ 2) (hg : ∑ t, G t ^ 2 ≤ L ^ 2) (hm : 0 ≤ M) (hl : 0 ≤ L)
    (i r : Bool) :
    ‖∑ u : K, ∑ z : Kˣ, weight i z.val * F (z.val - u * fac r z.val) * G u‖ ≤
      (2 * Real.sqrt q + 1) * M * L := by
  let ψ := AddChar.FiniteField.primitiveChar_to_Complex K
  have hψ : ψ ≠ 1 := by
    have h := AddChar.FiniteField.primitiveChar_to_Complex_isPrimitive K (one_ne_zero (α := K))
    simpa [ψ] using h
  let A := freq ψ (fun t => (F t : ℂ))
  let B := freq ψ (fun t => (G t : ℂ))
  have e (u : K) (z : Kˣ) : (Fintype.card K : ℂ) *
      (weight i z.val * F (z.val - u * fac r z.val) * G u) =
      ∑ p, weight i z.val * A p * ψ (-(p * z.val)) * (G u * ψ (p * fac r z.val * u)) := by
    have he := invertFreq hψ (fun t => (F t : ℂ)) (z.val - u * fac r z.val)
    rw [← mul_assoc, mul_left_comm _ (weight _ _), ← he, mul_sum, sum_mul]
    refine sum_congr rfl fun p _ => ?_
    rw [show -(p * (z.val - u * fac r z.val)) = -(p * z.val) + p * fac r z.val * u by ring,
      AddChar.map_add_eq_mul]
    unfold A
    ring
  have ht (C : K → ℝ) (m : ℝ) (hn : 0 ≤ m) (h : ∑ t, C t ^ 2 ≤ m ^ 2) :
      Real.sqrt (∑ x, ‖freq ψ (fun t => (C t : ℂ)) x‖ ^ 2) ≤ Real.sqrt q * m := by
    rw [pl hψ, Real.sqrt_mul (by positivity)]
    simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_iff.mpr ⟨hn, h⟩) (by positivity)
  apply le_of_mul_le_mul_left _ (show 0 < q by positivity)
  rw [← Complex.norm_natCast, ← norm_mul, mul_sum]
  simp_rw [mul_sum, e]
  rw [sum_comm]
  conv_lhs => arg 1; arg 2; ext; rw [sum_comm]; simp only [← mul_sum]
  rw [sum_comm]
  refine le_trans ?_ ((mul_le_mul (mul_le_mul_of_nonneg_left (ht F M hm hf)
    (by positivity : 0 ≤ 2 * Real.sqrt q + 1)) (ht G L hl hg) (by positivity)
      (by positivity)).trans ?_)
  · exact freqBound hq hψ A B i r
  rw [Complex.norm_natCast]
  apply le_of_eq
  linear_combination (2 * Real.sqrt q + 1) * M * L * Real.sq_sqrt (by positivity : 0 ≤ q)

private def dir (r : Bool) (z : Kˣ) : K := if r then z.val else z.val⁻¹

omit [Fintype K] [DecidableEq K] in
private theorem dirNe (r : Bool) (z : Kˣ) : dir r z ≠ 0 := by
  cases r <;> simp [dir, z.ne_zero]

private theorem maskFactor (hq : Fintype.card K % 4 = 1) (i j l r : Bool) (y : K) (z : Kˣ) :
    maskQ i j y * maskVal K l true z⁻¹ =
      wt (xor (xor i j) (xor l true)) z.val * χ (1 - z.val) *
        wt i (y * z.val) * wt j ((1 - y) * (dir r z)⁻¹) := by
  have hz := z.ne_zero
  have e : χ (1 - z.val⁻¹) = χ z.val * χ (1 - z.val) := by
    dsimp only
    rw [← quadraticChar_neg_real hq, show -(1 - z.val⁻¹) = z.val⁻¹ * (1 - z.val) by
      field_simp
      ring, map_mul, invQ _ hz, Int.cast_mul]
  have ed : wt j (dir r z)⁻¹ = wt j z.val := by
    cases r <;> simp only [dir, Bool.false_eq_true, ite_false, ite_true, inv_inv, wt_inv]
  have h : maskVal K l true z⁻¹ = wt l z.val * (χ z.val * χ (1 - z.val)) := by
    change wt l (↑(z⁻¹ : Kˣ) : K) * χ ((1 : K) - ↑(z⁻¹ : Kˣ)) = _
    rw [Units.val_inv_eq_inv_val, e, wt_inv]
  rw [h, wt_xor, wt_xor, wt_xor, wt_mul i, wt_mul j (1 - y), ed, maskQ]
  change _ = wt i z.val * wt j z.val * (wt l z.val * χ z.val) * _ * _ * _
  calc
    _ = maskQ i j y * (wt l z.val * (χ z.val * χ (1 - z.val))) *
        (wt i z.val ^ 2 * wt j z.val ^ 2) := by rw [wt_sq, wt_sq, one_mul, mul_one]; rfl
    _ = _ := by unfold maskQ; ring

private def twisted (i : Bool) (f : Kˣ → ℝ) (x : K) := wt i x * extZero f x

private theorem twistedL2 (i : Bool) (hf : Quartet.matOpNormLe (convMat f) M) :
    ∑ x, twisted i f x ^ 2 ≤ M ^ 2 := by
  have e : twisted i f = extZero (fun u => wt i u.val * f u) := by
    funext x
    unfold twisted extZero
    split <;> simp
  rw [e]
  exact extL2 (masked_conv_norm i hf)

private def side (K : Type) [Field K] [Fintype K] [DecidableEq K] (r : Bool) :=
  if r then permTorusMat K permRj else 1

private theorem traceLine (hq : Fintype.card K % 4 = 1) (f g : Kˣ → ℝ) (i j l r : Bool) :
    ((convMat f * (maskMat K i j * R) * (convMat g * (side K r * maskMat K l true))).trace :
      ℂ) =
      ∑ u : K, ∑ z : Kˣ, weight (xor (xor i j) (xor l true)) z.val *
        twisted i f (z.val - u * fac r z.val) * twisted j (fun t => g t⁻¹) u := by
  let V := Row5ArbitraryDegreeMobiusClosurePush.block g false * side K r
  let H := maskMat K i j * V * maskMat K l true
  let G := fun u => g u⁻¹
  let W := fun (y : K) (z : Kˣ) =>
    extZero f (y * z.val) * (maskQ i j y * extZero G ((1 - y) * (dir r z)⁻¹) *
      maskVal K l true z⁻¹)
  have ev (y z : Kˣ) : V y z⁻¹ = extZero G ((1 - y.val) * (dir r z)⁻¹) := by
    let x := if r then z else z⁻¹
    have he : V y z⁻¹ = Row5ArbitraryDegreeMobiusClosurePush.block g false y x := by
      cases r <;> simp [V, side, x, mul_permRj_apply]
    have e := entry g false (y * x⁻¹) x
    rw [inv_mul_cancel_right, Units.val_mul, Units.val_inv_eq_inv_val, mul_assoc,
      inv_mul_cancel₀ x.ne_zero, mul_one, ite_eq_right (by decide : ¬false = true)] at e
    rw [he, e, show dir r z = x.val by cases r <;> simp [dir, x]]
    by_cases hy : 1 - y.val = 0
    · simp [extZero, hy]
    let u := Units.mk0 _ hy
    change extZero g (x.val / u.val) = extZero G (u.val * x.val⁻¹)
    rw [div_eq_mul_inv, ← Units.val_inv_eq_inv_val, ← Units.val_inv_eq_inv_val,
      ← Units.val_mul, ← Units.val_mul, ext_unit, ext_unit]
    simp [G, mul_comm]
  have et (z y : Kˣ) : convMat f z⁻¹ y * H y z⁻¹ = W y z := by
    unfold H W
    rw [maskMat, maskMat, Matrix.mul_diagonal, Matrix.diagonal_mul, ev, ← Units.val_mul,
      ext_unit, convMat_apply, inv_inv]
    rfl
  have trEq : convMat f * (maskMat K i j * R) * (convMat g * (side K r * maskMat K l true)) =
      convMat f * H := by
    simp [H, V, Row5ArbitraryDegreeMobiusClosurePush.block, Matrix.mul_assoc]
  rw [trEq, Matrix.trace, Complex.ofReal_sum, sum_comm (f := fun u (z : Kˣ) =>
    weight (xor (xor i j) (xor l true)) z.val * twisted i f (z.val - u * fac r z.val) *
      twisted j G u)]
  symm
  refine Fintype.sum_equiv (Equiv.inv Kˣ) _ _ fun z => ?_
  rw [Equiv.inv_apply, Matrix.diag_apply, Matrix.mul_apply]
  simp_rw [et]
  rw [sum_units_eq_sub (fun y => W y z), show W 0 z = 0 by simp [W, extZero], sub_zero,
    Complex.ofReal_sum]
  symm
  refine Fintype.sum_equiv ((Equiv.subLeft (1 : K)).trans
    (Equiv.mulRight₀ (dir r z)⁻¹ (inv_ne_zero (dirNe r z)))) _ _ fun y => ?_
  have he : z.val - ((1 - y) * (dir r z)⁻¹) * fac r z.val = y * z.val := by
    have hz := z.ne_zero
    cases r <;> simp [dir, fac] <;> field_simp <;> ring
  simp only [Equiv.trans_apply, Equiv.subLeft_apply, Equiv.mulRight₀_apply, he, W,
    twisted, weight]
  have hm := congrArg (fun x : ℝ => (x : ℂ)) (maskFactor hq i j l r y z)
  simp only [Complex.ofReal_mul, Complex.ofReal_intCast] at hm ⊢
  linear_combination (extZero f (y * z.val) : ℂ) *
    extZero G ((1 - y) * (dir r z)⁻¹) * hm

private theorem lineTraceBound (hq : Fintype.card K % 4 = 1)
    (hf : Quartet.matOpNormLe (convMat f) M) (hg : Quartet.matOpNormLe (convMat g) L)
    (a b : Bits) (l r : Bool) :
    |(convMat f * bridge K a permRr b * (convMat g * (side K r * maskMat K l true))).trace| /
      N ≤ 4 * M * L / Real.sqrt q := by
  obtain ⟨i, j, he⟩ := bridgeR hq a b
  have hr : maskMat K i j * R = D i * R * D j := by
    rw [Matrix.mul_assoc, Row5RuleAndCenterClosing.permTorusMat_mul_maskMat hq,
      maskPermB_permRr, ← Matrix.mul_assoc]
    simp [maskMat_mul_maskMat]
  have ht := matOpNormLe_transpose hg
  rw [Row5ArbitraryDegreeMobiusClosurePush.trans] at ht
  rw [he, ← hr, ← Real.norm_eq_abs, ← Complex.norm_real, traceLine hq]
  have hm := hf.1
  have hl := hg.1
  refine (div_le_div_of_nonneg_right (lineBound hq _ _ (twistedL2 i hf) (twistedL2 j ht)
    hm hl _ _) card_units_real_pos.le).trans ?_
  rw [card_units_real hq]
  have hs : 1 ≤ Real.sqrt q := Real.one_le_sqrt.mpr (by linarith [five_le_card hq])
  calc
    _ ≤ 3 * M * L * (Real.sqrt q / (q - 1)) := by
      rw [← mul_div_assoc, show 3 * M * L * Real.sqrt q = 3 * Real.sqrt q * M * L by ring]
      gcongr
      · linarith [five_le_card hq]
      · linarith
    _ ≤ 3 * M * L * ((5 / 4) / Real.sqrt q) :=
      mul_le_mul_of_nonneg_left (sqrt_div_card_sub_one_le hq) (by positivity)
    _ ≤ _ := by
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (by nlinarith [mul_nonneg hm hl]) (by positivity)

private theorem sideBound (hq : Fintype.card K % 4 = 1)
    (hf : Quartet.matOpNormLe (convMat f) M) (hg : Quartet.matOpNormLe (convMat g) L)
    (a b c d : Bits) (r : Bool) :
    |(convMat f * bridge K a permRr b *
      (convMat g * (maskMat K c.1 c.2 * side K r * maskMat K d.1 d.2))).trace| / N ≤
      4 * M * L / Real.sqrt q := by
  let u := if r then xor c.1 c.2 else c.1
  let l := xor u d.1
  have e : maskMat K c.1 c.2 * side K r = side K r * maskMat K u c.2 := by
    cases r
    · simp [side, u]
    simp [side, u, jmask hq]
  rw [e, Matrix.mul_assoc (side K r), maskMat_mul_maskMat]
  by_cases hj : xor c.2 d.2 = true
  · have hn : (c.2 && d.2) = false := by
      revert hj
      cases c.2 <;> cases d.2 <;> decide
    rw [hj, hn, ite_eq_right (by decide : ¬false = true), sub_zero]
    exact lineTraceBound hq hf hg a b l r
  simp only [Bool.not_eq_true] at hj
  rw [hj]
  have hm := hf.1
  have hl := hg.1
  have h0 : |(convMat f * bridge K a permRr b *
      (convMat g * (side K r * maskMat K l false))).trace| / N ≤
      4 * (L * M) * (2 / 3) / Real.sqrt q := by
    simpa only [side, Row5RuleAndCenterClosing.maskMat_false_false, Matrix.one_mul] using
      singleBound hq hf hg a b false l r
  by_cases hp : (c.2 && d.2) = true
  · rw [ite_eq_left hp, Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_sub, Matrix.trace_sub]
    have hn : Quartet.matOpNormLe (side K r) 1 := by
      cases r
      · exact Quartet.matOpNormLe_one
      exact matOpNormLe_permTorusMat' permRj
    have hb : Quartet.matOpNormLe (convMat f * bridge K a permRr b *
        (convMat g * side K r)) (M * L) := by
      have hv := Quartet.matOpNormLe_mul (Quartet.matOpNormLe_mul (matOpNormLe_maskMat K a.1 a.2)
        (matOpNormLe_permTorusMat' permRr)) (matOpNormLe_maskMat K b.1 b.2)
      simpa only [bridge, one_mul, mul_one] using Quartet.matOpNormLe_mul
        (Quartet.matOpNormLe_mul hf hv) (Quartet.matOpNormLe_mul hg hn)
    have ht := (remBound_unitPunct.mul_left hb).abs_trace_le
    rw [mul_one, Matrix.mul_assoc _ (convMat g * side K r),
      Matrix.mul_assoc (convMat g)] at ht
    refine (div_le_div_of_nonneg_right (abs_sub ..) card_units_real_pos.le).trans ?_
    rw [add_div]
    refine (add_le_add h0 (div_le_div_of_nonneg_right ht card_units_real_pos.le)).trans ?_
    rw [card_units_real hq, ← mul_one_div (M * L)]
    have hv : 1 / (q - 1) ≤ (5 / 4) / Real.sqrt q := by
      refine le_trans ?_ (sqrt_div_card_sub_one_le hq)
      gcongr
      · linarith [five_le_card hq]
      · exact Real.one_le_sqrt.mpr (by linarith [five_le_card hq])
    refine (add_le_add_right (mul_le_mul_of_nonneg_left hv (mul_nonneg hm hl)) _).trans ?_
    rw [← mul_div_assoc (M * L), ← add_div]
    exact div_le_div_of_nonneg_right (by nlinarith [mul_nonneg hm hl]) (by positivity)
  rw [ite_eq_right hp, sub_zero]
  exact h0.trans (div_le_div_of_nonneg_right (by nlinarith [mul_nonneg hm hl]) (by positivity))

abbrev Mark := Equiv.Perm (Fin 3)

def blank : Bits := (false, false)

private inductive Covered : Mark → Mark → Prop
  | hyperbola : Covered permRr permRx
  | single {σ : Mark} (hs : σ = 1 ∨ σ = permRj) : Covered permRr σ
  | parabola : Covered permRr (permRr * permRj)
  | swap {π σ : Mark} (h : Covered π σ) : Covered σ π
  | right {π σ : Mark} (h : Covered π σ) : Covered (π * permRj) (permRj * σ)

variable {π σ : Mark} {a₁ a₂ b₁ b₂ : Bits}

private theorem Covered.left (h : Covered π σ) : Covered (permRj * π) (σ * permRj) :=
  h.swap.right.swap

private theorem Covered.orbit (h : Covered π σ) {ρ τ : Equiv.Perm (Fin 3)}
    (he : (ρ = π ∧ τ = σ) ∨ (ρ = π * permRj ∧ τ = permRj * σ) ∨
      (ρ = permRj * π ∧ τ = σ * permRj) ∨
      (ρ = permRj * (π * permRj) ∧ τ = permRj * σ * permRj)) : Covered ρ τ := by
  rcases he with e | e | e | e <;> obtain ⟨rfl, rfl⟩ := e
  · exact h
  · exact h.right
  · exact h.left
  · exact h.right.left

set_option maxHeartbeats 2000000 in
-- The two permutation case splits generate 36 goals.
private theorem allCovered
    (hm : Moving π ∨ Moving σ) (hne : π * σ ≠ 1) : Covered π σ := by
  have a : Covered permRr 1 := .single (.inl rfl)
  have b : Covered permRr permRj := .single (.inr rfl)
  have c : Covered permRr (permRr * permRj) := .parabola
  have d : Covered permRr permRx := .hyperbola
  rcases perm_cases π with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases perm_cases σ with rfl | rfl | rfl | rfl | rfl | rfl <;>
    first
    | exact (hne (by decide)).elim
    | exact (absurd hm (by unfold Moving; decide))
    | exact a.orbit (by decide)
    | exact a.swap.orbit (by decide)
    | exact b.orbit (by decide)
    | exact b.swap.orbit (by decide)
    | exact c.orbit (by decide)
    | exact c.swap.orbit (by decide)
    | exact d.orbit (by decide)

private theorem coveredBound (hq : Fintype.card K % 4 = 1)
    (h : Covered π σ)
    (hf : Quartet.matOpNormLe (convMat f) M) (hg : Quartet.matOpNormLe (convMat g) L) :
    |(convMat f * bridge K a₁ π a₂ * (convMat g * bridge K b₁ σ b₂)).trace| / N ≤
      4 * M * L / Real.sqrt q := by
  induction h generalizing a₁ a₂ b₁ b₂ f g M L with
  | hyperbola =>
    exact (abs_trace_masked_hyperbola hq hf hg a₁ a₂ b₁ b₂).trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) hf.1) hg.1)
      (by positivity))
  | single hs =>
    rcases hs with rfl | rfl
    · simpa only [bridge, Row5PunctureAndRuleCombinatorics.permTorusMat_one,
        side, Bool.false_eq_true, ite_false] using sideBound hq hf hg a₁ a₂ b₁ b₂ false
    exact sideBound hq hf hg a₁ a₂ b₁ b₂ true
  | parabola =>
    rw [rightJ hq, bridgeR_eq hq, bridgeR_eq hq]
    exact allPar hq hf hg _ _ _ _
  | swap _ ih =>
    rw [Matrix.trace_mul_comm, mul_right_comm 4 M L]
    exact ih hg hf
  | right _ ih =>
    have ht := matOpNormLe_transpose hg
    rw [Row5ArbitraryDegreeMobiusClosurePush.trans] at ht
    have e := ih (a₁ := a₁) (a₂ := flipBits a₂) (b₁ := flipBits b₁) (b₂ := b₂) hf ht
    rw [← Row5ArbitraryDegreeMobiusClosurePush.trans, ← flipConv] at e
    rw [rightJ hq, leftJ hq]
    simpa only [Matrix.mul_assoc] using e

theorem abs_trace_masked_conv_Rr_conv_J_le (hq : Fintype.card K % 4 = 1)
    (hf : Quartet.matOpNormLe (convMat f) M) (hg : Quartet.matOpNormLe (convMat g) L)
    (a b c d : Bits) :
    |(convMat f * bridge K a permRr b * (convMat g * bridge K c permRj d)).trace| / N ≤
      4 * M * L / Real.sqrt q :=
  coveredBound hq (.single (.inr rfl)) hf hg

theorem abs_trace_masked_conv_Rr_conv_Rr_J_le (hq : Fintype.card K % 4 = 1)
    (hf : Quartet.matOpNormLe (convMat f) M) (hg : Quartet.matOpNormLe (convMat g) L)
    (a b c d : Bits) :
    |(convMat f * bridge K a permRr b *
      (convMat g * bridge K c (permRr * permRj) d)).trace| / N ≤ 4 * M * L / Real.sqrt q :=
  coveredBound hq .parabola hf hg

private def adjust (i : Bool) (a : Bits) := if i then flipBits a else a

private theorem absorbBridge (hq : Fintype.card K % 4 = 1) (i : Bool)
    (A : Matrix Kˣ Kˣ ℝ) (a b : Bits) (π : Mark) :
    A * bridge K a π b = straighten i A * bridge K (adjust i a) (absorb i π) b := by
  cases i
  · rfl
  simp only [straighten, adjust, absorb, ite_true, leftJ hq, ← Matrix.mul_assoc]
  rw [Matrix.mul_assoc A (J) (J), show (J) * J = 1 from permJ_mul_permJ, Matrix.mul_one]
  simp [flipBits]

/-- The product test uses the permutations after absorbing both inversion parities.
Each of the four masks ranges independently over all four choices. -/
theorem abs_trace_masked_two_perm_noninverse (hq : Fintype.card K % 4 = 1)
    {A B : Matrix Kˣ Kˣ ℝ} {i j : Bool}
    (ha : Cov i false A) (hop : Quartet.matOpNormLe A M)
    (hb : Cov j false B) (hn : Quartet.matOpNormLe B L)
    (hm : Moving π ∨ Moving σ) (he : absorb i π * absorb j σ ≠ 1) :
    |(A * bridge K a₁ π a₂ * (B * bridge K b₁ σ b₂)).trace| / N ≤
      4 * M * L / Real.sqrt q := by
  obtain ⟨xa, ya⟩ := straight hq ha hop
  obtain ⟨xb, yb⟩ := straight hq hb hn
  rw [absorbBridge hq i, absorbBridge hq j B]
  rw [convolution_of_balanced xa] at ya ⊢
  rw [convolution_of_balanced xb] at yb ⊢
  have mov (k : Bool) (τ : Mark) : Moving τ → Moving (absorb k τ) := by
    revert k τ
    unfold Moving Row5ArbitraryDegreeMobiusClosurePush.absorb
    decide
  exact coveredBound hq (allCovered (hm.imp (mov i π) (mov j σ)) he) ya yb

open Row5MaskedMobiusBlocksClosurePush

def maskedFlank (a : Bits) (π : Option Mark) (b : Bits) : OpenPath :=
  optMask a.1 a.2 ++ flank π ++ optMask b.1 b.2

private theorem evalFlank (hq : Fintype.card K % 4 = 1) (a b : Bits) (π : Option Mark) :
    evalOpenPath K hq (maskedFlank a π b) = bridge K a (π.getD 1) b := by
  have em (j k : Bool) : evalOpenPath K hq (optMask j k) = maskMat K j k := by
    cases j <;> cases k <;> simp [optMask, evalOpenPath, evalOpenLetter, evalDetLetter,
      Row5RuleAndCenterClosing.maskMat_false_false]
  have ev : evalOpenPath K hq (flank π) = permTorusMat K (π.getD 1) := by
    cases π <;> simp [flank, evalOpenPath, evalOpenLetter, evalDetLetter,
      Row5PunctureAndRuleCombinatorics.permTorusMat_one]
  simp only [maskedFlank, evalOpenPath_append, em, ev, bridge]

/-- The previous reduction already handles the words with no mask. -/
def IsMaskedArbitraryConvTwoPermCutPath := RotClosure fun w =>
  (∃ u v, OpenLetter.det (.mask u v) ∈ w) ∧
    ∃ (p r : OpenPath) (i j : Bool) (π σ : Option Mark) (a b c d : Bits),
      w = p ++ maskedFlank a π b ++ (r ++ maskedFlank c σ d) ∧
      Row5ArbitraryDegreeMobiusClosurePush.Balanced i p ∧
      Row5ArbitraryDegreeMobiusClosurePush.Balanced j r ∧
      (Moving (π.getD 1) ∨ Moving (σ.getD 1)) ∧
      absorb i (π.getD 1) * absorb j (σ.getD 1) ≠ 1

def IsPostWave59IResidualMellinOnlyPath (w : OpenPath) : Prop :=
  IsPostWave59ResidualMellinOnlyPath w ∧ ¬ IsMaskedArbitraryConvTwoPermCutPath w

theorem openWordCancellationOn_maskedArbitraryConvTwoPermCut :
    OpenWordCancellationOn IsMaskedArbitraryConvTwoPermCutPath := by
  apply openWordCancellationOn_rotClosure
  refine ⟨4, 64, by norm_num, by norm_num, ?_⟩
  rintro w ⟨_, p, r, i, j, π, σ, a, b, c, d, rfl, hp, hr, hm, he⟩ K _ _ _ hq _
  rw [openPathNormTrace, abs_div, abs_of_pos card_units_real_pos, evalOpenPath_append,
    evalOpenPath_append, evalOpenPath_append, evalFlank, evalFlank]
  refine (abs_trace_masked_two_perm_noninverse hq (hp K hq)
    (matOpNormLe_evalOpenPath_uncond hq p) (hr K hq)
    (matOpNormLe_evalOpenPath_uncond hq r) hm he).trans ?_
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine (mul_le_mul (openPathNormBound_le p).2 (openPathNormBound_le r).2
    (openPathNormBound_le r).1 (by positivity)).trans ?_
  rw [← pow_add]
  simp only [wordComplexity_append]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

def maskedHyperbolaPath : OpenPath :=
  [.mellin 2 0, .det (.mask false true), .det (.perm permRr),
    .mellin 2 0, .det (.perm (Equiv.swap 0 2))]

theorem maskedHyperbolaPath_closed : IsMaskedArbitraryConvTwoPermCutPath maskedHyperbolaPath := by
  refine RotClosure.self ⟨⟨false, true, by simp [maskedHyperbolaPath]⟩,
    [.mellin 2 0], [.mellin 2 0], false, false, some permRr, some (Equiv.swap 0 2),
    (false, true), blank, blank, blank, rfl, balTwo, balTwo, ?_⟩
  rw [show Equiv.swap (0 : Fin 3) 2 = permRx by decide]
  exact ⟨.inl ⟨by decide, by decide⟩, by unfold absorb; decide⟩

theorem maskedHyperbolaPath_removed :
    ¬ IsPostWave59IResidualMellinOnlyPath maskedHyperbolaPath :=
  fun h => h.2 maskedHyperbolaPath_closed

theorem abs_openPathNormTrace_maskedHyperbolaPath (hq : Fintype.card K % 4 = 1) :
    |openPathNormTrace K hq maskedHyperbolaPath| ≤ 27 / Real.sqrt q := by
  have hc := balTwo K hq
  simp only [evalOpenPath, evalOpenLetter, Matrix.mul_one] at hc
  have h := matOpNormLe_mellinOp_uncond hq 2 0
  simp only [openPathNormTrace, maskedHyperbolaPath, evalOpenPath, evalOpenLetter,
    evalDetLetter, Matrix.mul_one, abs_div, abs_of_pos card_units_real_pos]
  rw [convolution_of_balanced hc] at h ⊢
  rw [show Equiv.swap (0 : Fin 3) 2 = permRx by decide]
  have e := abs_trace_masked_hyperbola hq h h (false, true) blank blank blank
  simp only [bridge, blank, Row5RuleAndCenterClosing.maskMat_false_false, Matrix.one_mul,
    Matrix.mul_one, Matrix.mul_assoc] at e
  convert e using 1
  norm_num

theorem openWordCancellation_maskedHyperbolaPath :
    OpenWordCancellationOn (fun w => w = maskedHyperbolaPath) := by
  refine ⟨27, 1, by norm_num, le_rfl, ?_⟩
  rintro _ rfl K _ _ _ hq _
  simpa using abs_openPathNormTrace_maskedHyperbolaPath hq

theorem postWave59WitnessPath_survives_59I :
    IsMellinOnlyPath postWave59WitnessPath ∧ AdmissibleOpenPath postWave59WitnessPath ∧
      IsPostWave59IResidualMellinOnlyPath postWave59WitnessPath := by
  obtain ⟨hm, ha, hw⟩ := postWave59WitnessPath_survives
  refine ⟨hm, ha, hw, ?_⟩
  rintro ⟨x, y, e, ⟨a, b, h⟩, _⟩
  have he : OpenLetter.det (.mask a b) ∈ postWave59WitnessPath := by
    rw [e, List.mem_append, or_comm, ← List.mem_append]
    exact h
  simp [postWave59WitnessPath] at he

theorem cliqueBound_c68634297_of_marginal_and_postWave59IResidual
    (hmarg : Mellin.MellinMarginalStmt)
    (hres : OpenWordCancellationOn IsPostWave59IResidualMellinOnlyPath) :
    paleyCliqueConst ≤ ((Real.sqrt (4 * (35330 / 100000 : ℝ) / 3) : ℝ) : EReal) ∧
      Real.sqrt (4 * (35330 / 100000 : ℝ) / 3) < (68634297 / 100000000 : ℝ) := by
  apply cliqueBound_c68634297_of_marginal_and_postWave59Residual hmarg
  refine (openWordCancellationOn_or openWordCancellationOn_maskedArbitraryConvTwoPermCut
    hres).mono fun w hw => ?_
  by_cases h : IsMaskedArbitraryConvTwoPermCutPath w
  · exact .inl h
  exact .inr ⟨hw, h⟩

theorem cliqueBound_c68634297_of_marginal_and_postWave59IResidual_decimal
    (hmarg : Mellin.MellinMarginalStmt)
    (hres : OpenWordCancellationOn IsPostWave59IResidualMellinOnlyPath) :
    paleyCliqueConst ≤ ((Real.sqrt (4 * (0.35330 : ℝ) / 3) : ℝ) : EReal) ∧
      Real.sqrt (4 * (0.35330 : ℝ) / 3) < 0.68634297 :=
  frozen_decimal_iff.mpr
    (cliqueBound_c68634297_of_marginal_and_postWave59IResidual hmarg hres)

end Paley.Arithmetic.Row5SalieMaskedHyperbolaClosurePush
