/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.Toolkit.MovingBettiControl
import all Paley.Arithmetic.Toolkit.MovingBettiControl
import all Paley.Arithmetic.Toolkit.MovingAutomatonClosure
import all Paley.Arithmetic.Toolkit.MultiStepDilatedChains
import all Paley.Arithmetic.Toolkit.DilatedLegendreChains
import all Paley.Arithmetic.Toolkit.RankOneTransitions
import all Paley.Arithmetic.Row5TwoUShiftedLegendre

/-!
# Quadratic exits and restarts of moving columns

The torus omits zero. We keep its contribution separate from the contribution
at infinity in the quartic change of variables. Both can matter after scaling.

* `quadratic_transform` gives the eight exact values.
* `quartic_model` constructs the pullback. The corrected error is in `quartic_restart`,
 and `quartic_uncorrected` bounds the norm before correction from both sides.
* `QuadraticLine.restart` accepts any mask and permutation word. Its output
 retains the scalar and the witness for further geometric steps.
* `multi_restart_trace` charges exceptional columns separately. The example
 `closing_return` explains why a point returning to the tested index matters.
* `TransportedGap.remove` accounts for the punctures when sliding across a
 permutation paired with its transported mask.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

noncomputable section

namespace Paley.Arithmetic.AppendixAColumnL2

open AlgebraicGeometry CategoryTheory WeilSheaf FiniteField Matrix
open TameCurveBound LegendreSheaf LegendreSymPower QuadraticGauss QuadraticKummer
open AppendixAAdmissible AppendixASheaf AppendixAS3 AppendixAL2 AppendixATameFourier
open NecklaceMC NecklaceLocalFourier NecklaceSealing AppendixAMellinMulti AppendixAMellinStep
open Row5ExactFrozen Row5TwoUShiftedLegendre Row5TwoUCollapse
open Paley.FreeProb.Row5PunctureAndRuleCombinatorics

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
local notation "E" => PadicAlgCl 2
local notation "q" => (Fintype.card K : ℝ)
local notation "N" => (Fintype.card Kˣ : ℝ)
local notation "χ" => fun z : K ↦ (quadraticChar K z : ℝ)
local notation "U" => confTorusOp K
local notation "Q" => confTorusOp K * maskMat K true false * confTorusOp K

section Quartic

/-- The unscaled sum, before column normalization. -/
def fourSum (x y : K) : ℝ := ∑ z : K, χ (z * (1 - z) * (x - z) * (z - y))

omit [Fintype K] [DecidableEq K] in
private lemma four_coord {x y : K} (hx : x ≠ 0) (h : x ≠ y) :
    ∃ e : K ≃ K, e x = x ∧ ∀ z, z ≠ x → e z = x * (z - y) / (z - x) := by
  let f := fun z ↦ x + x * (x - y) / (z - x)
  have hf : Function.Involutive f := by
    intro z
    by_cases hz : z = x
    · simp [f, hz]
    have hd := sub_ne_zero.mpr hz
    have ht := sub_ne_zero.mpr h
    simp only [f, add_sub_cancel_left]
    field_simp
    ring
  refine ⟨hf.toPerm, by change f x = x; simp [f], fun z hz ↦ ?_⟩
  change f z = _
  have hd := sub_ne_zero.mpr hz
  unfold f
  field_simp
  ring

/-- Send the pole to the omitted value at infinity. Its contribution is exactly one.
The coefficient is also written as χ(y)χ(1-x) when the field size is one modulo four. -/
theorem quartic_to_legendre {x y : K} (hx : x ≠ 0) (hy : y ≠ 0)
    (hx1 : x ≠ 1) (h : x ≠ y) :
    fourSum x y = χ (y * (x - 1)) * cubic (x * (1 - y) / (y * (1 - x))) - 1 := by
  classical
  obtain ⟨e, he, hz⟩ := four_coord hx h
  let t := e.trans (Equiv.mulRight₀ y hy).symm
  let l := x * (1 - y) / (y * (1 - x))
  have ht (z : K) : t z = e z / y := by simp [t, div_eq_mul_inv]
  have hd := sub_ne_zero.mpr hx1.symm
  have hn := sub_ne_zero.mpr h
  have hs : (∑ z : K, (χ (z * (1 - z) * (x - z) * (z - y)) +
      if z = x then (1 : ℝ) else 0)) = χ (y * (x - 1)) * cubic l := by
    rw [cubic, Finset.mul_sum]
    apply Fintype.sum_equiv t
    intro z
    dsimp only
    rw [← Int.cast_mul, ← map_mul, ht]
    by_cases hzx : z = x
    · subst z
      rw [he, show y * (x - 1) * (x / y * (x / y - 1) * (x / y - l)) =
          (x * (x - y) / y) ^ 2 by unfold l; field_simp; ring,
        quadraticChar_sq_one' (by positivity)]
      simp
    have hv := sub_ne_zero.mpr hzx
    let w := x * (z - y) / (z - x) / y
    rw [ite_eq_right hzx, add_zero, hz z hzx,
      show y * (x - 1) * (w * (w - 1) * (w - l)) =
        (x * (x - y) / (y * (z - x) ^ 2)) ^ 2 * (z * (1 - z) * (x - z) * (z - y)) by
          unfold w l
          field_simp
          ring,
      map_mul _ (_ ^ 2), quadraticChar_sq_one' (by positivity), one_mul]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ x)] at hs
  exact eq_sub_of_add_eq hs

private lemma four_repeat (hq : Fintype.card K % 4 = 1) (a b : K) (hb : b ≠ 0) :
    (∑ z : K, χ ((z - a) ^ 2 * (z * (z - b)))) = -1 - χ (a * (a - b)) := by
  rw [← sum_quadraticChar_mul_sub hq hb, ← Finset.sum_ite_eq' Finset.univ a
    (fun z ↦ χ (z * (z - b))) |>.trans (ite_eq_left (Finset.mem_univ a)), ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  by_cases h : z = a
  · simp [h]
  dsimp only
  rw [map_mul _ (_ ^ 2), quadraticChar_sq_one' (sub_ne_zero.mpr h), one_mul,
    ite_eq_right h, sub_zero]

theorem fourSum_one (hq : Fintype.card K % 4 = 1) (y : Kˣ) :
    fourSum 1 (y : K) = -1 - χ (1 - (y : K)) := by
  rw [← one_mul (1 - (y : K)), ← four_repeat hq 1 y y.ne_zero]
  exact Finset.sum_congr rfl fun z _ ↦ by dsimp only; congr 2; ring

theorem fourSum_diag (hq : Fintype.card K % 4 = 1) (y : Kˣ) :
    fourSum (y : K) (y : K) = -1 - χ ((y : K) * (y - 1)) := by
  rw [← four_repeat hq y 1 one_ne_zero]
  exact Finset.sum_congr rfl fun z _ ↦ by dsimp only; congr 2; ring

end Quartic

section Table

/-- Natural values at the punctures, before restriction to a geometric open. -/
def quadraticVec (y : Kˣ) (a b c : Bool) : Kˣ → ℝ :=
  maskVal K a b * (if c then transKummerVec K y else 1)

/-- The point is normalized by √q, with a separate defect from each missing row. -/
def deltaValue (z x : Kˣ) : ℝ :=
  Real.sqrt q * (if x = z then 1 else 0) - (1 + χ x * χ z) / Real.sqrt q

/-- Exact values on the entire torus, including the marked rows. -/
def quadraticValue (y : Kˣ) (x : Kˣ) : Bool → Bool → Bool → ℝ
  | false, false, false => -(χ x) / Real.sqrt q
  | true, false, false => -1 / Real.sqrt q
  | false, true, false => deltaValue 1 x
  | false, false, true => deltaValue y x
  | true, true, false => dilatedLegendreVec K 1 x
  | true, false, true => dilatedLegendreVec K y x
  | false, true, true =>
    χ (1 - (y : K)) * legendreV K ((1 - (x : K)) / (1 - y)) - χ x * χ y / Real.sqrt q
  | true, true, true => fourSum (x : K) y / Real.sqrt q

private lemma move_mask (hq : Fintype.card K % 4 = 1) (x y : Kˣ) (a b : Bool) :
    (U *ᵥ quadraticVec y a b true) x =
      Real.sqrt q * (U * maskMat K a b * U) x y := by
  rw [quadraticVec, ite_eq_left rfl, Matrix.mul_apply, Finset.mul_sum, mulVec, dotProduct]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [Pi.mul_apply, maskMat, Matrix.mul_diagonal, AppendixASheaf.confTorusOp_apply hq z y,
    transKummerVec]
  field_simp

private lemma move_delta (hq : Fintype.card K % 4 = 1) (x y : Kˣ) :
    (U *ᵥ quadraticVec y false false true) x = deltaValue y x := by
  have h : maskMat K false false = 1 := by
    ext
    simp [maskMat, maskVal, Matrix.diagonal_apply, Matrix.one_apply]
  rw [move_mask hq, h, Matrix.mul_one, conf_square_apply hq, deltaValue, mul_sub]
  congr 1
  field_simp
  rw [Real.sq_sqrt (by positivity), mul_comm]

private lemma move_dilation (hq : Fintype.card K % 4 = 1) (x y : Kˣ) :
    (U *ᵥ quadraticVec y true false true) x = dilatedLegendreVec K y x := by
  have h := prepCol_conf_mask_conf hq y x
  rw [prepCol, Real.sqrt_div (by positivity)] at h
  rw [move_mask hq]
  field_simp at h
  rwa [mul_comm]

private lemma move_origin (hq : Fintype.card K % 4 = 1) (x y : Kˣ) :
    (U *ᵥ quadraticVec y true false false) x = -1 / Real.sqrt q := by
  have he := sum_units_eq_sub (fun z : K ↦ χ (z * (z - x)))
  dsimp only at he
  rw [sum_quadraticChar_mul_sub hq x.ne_zero, zero_mul, quadraticChar_zero, Int.cast_zero,
    sub_zero] at he
  rw [← he, Finset.sum_div, quadraticVec, mulVec, dotProduct]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  simp only [AppendixASheaf.confTorusOp_apply hq, Bool.false_eq_true, ite_false, mul_one,
    maskVal, ite_true, map_mul, Int.cast_mul, Basic.quadraticChar_sub_comm hq (x : K) z]
  ring

/-- Eight cases. A line through the origin has no missing affine summand. -/
theorem quadratic_transform (hq : Fintype.card K % 4 = 1) (y : Kˣ) (hy : y ≠ 1)
    (a b c : Bool) (x : Kˣ) :
    (U *ᵥ quadraticVec y a b c) x = quadraticValue y x a b c := by
  have h (d : Bool) : quadraticVec y d true false = quadraticVec 1 d false true := by
    ext z
    simp [quadraticVec, maskVal, transKummerVec, Basic.quadraticChar_sub_comm hq 1 (z : K)]
  cases a <;> cases b <;> cases c <;> rw [quadraticValue]
  · have ht (z : Kˣ) : U x z = U z x := congrFun (congrFun (confTorusOp_transpose hq) z) x
    simp only [quadraticVec, Bool.false_eq_true, ite_false, mul_one, mulVec, dotProduct,
      maskVal, ht, sum_confTorusOp_col hq]
    ring
  · exact move_delta hq x y
  · rw [h, move_delta hq]
  · rw [move_mask hq, Row5UnifiedClosureAndResidualPush.U_d1_U_apply hq x y hy]
    change _ = _ * (cubic _ / Real.sqrt q) - _
    field_simp
    rw [Real.sq_sqrt (by positivity)]
  · exact move_origin hq x y
  · exact move_dilation hq x y
  · rw [h, move_dilation hq]
  · rw [move_mask hq, (quartic_transition hq x y).1, fourSum]
    field_simp
    rw [Real.sq_sqrt (by positivity)]

end Table

local notation "T" y:max => ({0, 1, (y : K)} : Finset K)
local notation "Act" π:max => Spectral.pgl2Act (Quartet.permPGL (K := K) π)

private lemma perm_apply {π : Equiv.Perm (Fin 3)} {z x : Kˣ}
    (h : (Act π) (some (z : K)) = some (x : K)) (v : Kˣ → ℝ) :
    (permTorusMat K π *ᵥ v) x = v z := by
  rw [mulVec, dotProduct, Finset.sum_eq_single z, permTorusMat_apply, ite_eq_left h, one_mul]
  · intro w _ hw
    rw [permTorusMat_apply, ite_eq_right, zero_mul]
    exact fun e ↦ hw (Units.ext (Option.some.inj
      ((Spectral.pgl2Act_bijective _).injective (e.trans h.symm))))
  · simp

section Geometry

variable [Fact (ringChar K ≠ 2)] {ι : E →+* ℂ} {y : Kˣ} {r : ℕ}

/-- Preserve the witness used to propagate all-extension expansions through permutations. -/
@[no_expose] def Restartable {S : Finset K}
    (F : WeilSheaf K 2 (puncturedAffineLine K S)) : Prop := Paired F

omit [DecidableEq K] in
theorem Restartable.expansion {S : Finset K} {F : WeilSheaf K 2 (puncturedAffineLine K S)}
    (u : Restartable F) : MovingExpansion F := Paired.regular u

/-- A trace model away from the three marked points. The values at deleted points are zero. -/
def LegendreModel (ι : E →+* ℂ) (y : Kˣ) (f : Kˣ → ℝ) : Prop :=
  ∃ F : WeilSheaf K 2 (puncturedAffineLine K (T y)), MovingProfile ι F 2 ∧ Restartable F ∧
    ∀ x : Kˣ, x ≠ 1 → x ≠ y → movingTrace ι F x = f x

private lemma marked_profile (ι : E →+* ℂ) (y : Kˣ) (hy : y ≠ 1) :
    MovingProfile ι (markedLegendreSheaf ι y) 2 := by
  obtain ⟨h, k, l⟩ := markedLegendreSheaf_properties ι y
  have ha := not_mem_punctures_of_ne_one (val_ne_one_of_ne_one hy)
  exact ⟨h, k, l, by rw [marked_euler, ite_eq_right hy, card_marks ha]; norm_num⟩

private lemma legendre_pull (ι : E →+* ℂ) (hq : Fintype.card K % 4 = 1)
    (hy : y ≠ 1) (a : Kˣ) {π : Equiv.Perm (Fin 3)} (ha : a ≠ 1)
    (h : (Act π) (some (a : K)) = some (y : K))
    (f : Kˣ → ℝ) (hf : ∀ x : Kˣ, x ≠ 1 → x ≠ y → ∃ z : Kˣ,
      (Act π) (some (z : K)) = some (x : K) ∧ f x = dilatedLegendreVec K a z) :
    LegendreModel ι y f := by
  obtain ⟨G, p, u, he⟩ := permuted π
    (not_mem_punctures_of_ne_one (val_ne_one_of_ne_one ha))
    (not_mem_punctures_of_ne_one (val_ne_one_of_ne_one hy)) h
    (marked_profile ι a ha) (paired_seed ι a)
  refine ⟨G, p, u, fun x hx hxy ↦ ?_⟩
  obtain ⟨z, hz, ht⟩ := hf x hx hxy
  have hn : z ≠ 1 := by
    rintro rfl
    exact not_isMark_some (not_mem_punctures_of_ne_one (val_ne_one_of_ne_one hx))
      (hz ▸ (isMark_pgl2Act_iff π _).mpr ⟨2, rfl⟩)
  have hza : z ≠ a := fun e ↦ hxy (Units.ext (Option.some.inj
    (hz.symm.trans (e.symm ▸ h))))
  rw [he _ (val_ne_one_of_ne_one hx), perm_apply hz, ht, movingTrace, marked_trace ι a z hn,
    dilatedLegendreVec_eq_trace ι hq hza]
  rfl

omit [Fact (ringChar K ≠ 2)] [Fintype K] [DecidableEq K] in
private lemma act_back {π : Equiv.Perm (Fin 3)} (hi : π⁻¹ = π) {z x : K}
    (h : (Act π) (some x) = some z) : (Act π) (some z) = some x :=
  (pgl2Act_permPGL_inv_iff π _ _).mp (by rwa [hi])

omit [Fact (ringChar K ≠ 2)] [Fintype K] [DecidableEq K] in
private lemma off_one {x : Kˣ} (hx : x ≠ 1) : unitOneSub hx ≠ 1 := by
  intro h
  have he : 1 - (x : K) = 1 := congrArg Units.val h
  simp at he

omit [Fact (ringChar K ≠ 2)] [Fintype K] [DecidableEq K] in
private lemma rx_val {x : Kˣ} (hx : x ≠ 1) :
    ((unitRx hx : Kˣ) : K) = (x : K) / (x - 1) := by
  have h := sub_ne_zero.mpr (val_ne_one_of_ne_one hx)
  change (1 - (x : K)⁻¹)⁻¹ = _
  rw [show 1 - (x : K)⁻¹ = (x.val - 1) / x.val by field_simp, inv_div]

theorem shifted_model (ι : E →+* ℂ) (hq : Fintype.card K % 4 = 1) (hy : y ≠ 1) :
    LegendreModel ι y (fun x ↦ χ (1 - (y : K)) * legendreV K ((1 - (x : K)) / (1 - y))) :=
  legendre_pull ι hq hy _ (off_one hy)
    (act_back (by decide : permRr⁻¹ = permRr) (pgl2Act_permRr_unit hy)) _
    fun _ hx _ ↦ ⟨unitOneSub hx,
      act_back (by decide : permRr⁻¹ = permRr) (pgl2Act_permRr_unit hx), rfl⟩

private lemma sign_model (hy : y ≠ 1) {f : Kˣ → ℝ} (hf : LegendreModel ι y f) :
    LegendreModel ι y (fun x ↦ χ (1 - (y : K)) * f x) := by
  obtain ⟨H, w, u, ht⟩ := hf
  let b := -columnSign (unitOneSub hy)
  have hb : ι (b : E) = ((χ (1 - (y : K))) : ℂ) := by
    simp [b, map_columnSign, unitOneSub]
  refine ⟨H.constantTwist b, ⟨w.geom, w.pure.constantTwist_zero (b := b) ?_,
    fun z ↦ (finrank_stalk_constantTwist H _ z).trans (w.rank z),
    (TameEulerChar.eulerChar_constantTwist H b).trans w.euler⟩,
    Paired.twist u b, fun x hx hxy ↦ ?_⟩
  · unfold b columnSign
    split <;> simp
  have h₁ := val_ne_one_of_ne_one hx
  have h₂ : (x : K) ≠ y := fun e ↦ hxy (Units.ext e)
  have hx' : (x : K) ∉ T y := by simp [h₁, h₂]
  dsimp only
  rw [← ht x hx hxy]
  rw [movingTrace, movingTrace, h_raw, h_raw, dite_eq_left hx', dite_eq_left hx',
    one_mul, one_mul, traceFunction_constantTwist, pow_one, map_mul, hb, Complex.re_ofReal_mul]

private lemma twist_model (hy : y ≠ 1) {f : Kˣ → ℝ} (hf : LegendreModel ι y f) :
    LegendreModel ι y (fun x ↦ χ (1 - (y : K)) * (χ ((x : K) - 1) * f x)) := by
  apply sign_model hy (f := fun x ↦ χ ((x : K) - 1) * f x)
  obtain ⟨F, p, u, ht⟩ := hf
  have hs : ({1} : Finset K) ⊆ T y := by simp
  let H := maskTwistOnPunctured _ _ hs F
  have w : MovingProfile ι H 2 :=
    ⟨isGeometricallyIrreducible_maskTwistOnPunctured _ _ hs p.geom,
      isPunctuallyPureOfWeight_maskTwistOnPunctured _ _ hs p.pure,
      fun z ↦ (finrank_stalk_maskTwistOnPunctured _ _ hs F z).trans (p.rank z),
      ((Paired.regular u).masked hs).2.trans p.euler⟩
  refine ⟨H, w, Paired.mask u _ hs, fun x hx hxy ↦ ?_⟩
  have h₁ := val_ne_one_of_ne_one hx
  have h₂ : (x : K) ≠ y := fun e ↦ hxy (Units.ext e)
  have hx' : (x : K) ∉ T y := by simp [h₁, h₂]
  dsimp only
  rw [← ht x hx hxy]
  unfold H
  rw [movingTrace, movingTrace, h_raw, h_raw, dite_eq_left hx', dite_eq_left hx',
    one_mul, one_mul, map_traceFunction_maskTwistOnPunctured,
    Complex.re_ofReal_mul, mask, Finset.prod_singleton]

/-- Pull back the dilated seed by x ↦ x/(x-1), then twist by the second mask and
a constant sign. The expression on the open is the normalized quartic plus 1/√q. -/
theorem quartic_model (ι : E →+* ℂ) (hq : Fintype.card K % 4 = 1) (hy : y ≠ 1) :
    LegendreModel ι y (fun x ↦ (fourSum (x : K) y + 1) / Real.sqrt q) := by
  have hi : permRx⁻¹ = permRx := by decide
  have ha : unitRx hy ≠ 1 := by
    intro e
    have he : ((unitRx hy : Kˣ) : K) = 1 := congrArg Units.val e
    rw [rx_val, div_eq_iff (sub_ne_zero.mpr (val_ne_one_of_ne_one hy)), one_mul] at he
    exact one_ne_zero (sub_eq_self.mp he.symm)
  let f (x : Kˣ) := χ (unitRx hy) *
    legendreV K ((x : K) * (1 - y) / ((y : K) * (1 - x)))
  have hf : LegendreModel ι y f := by
    apply legendre_pull ι hq hy _ ha (act_back hi (pgl2Act_permRx_unit hy))
    intro x hx _
    refine ⟨unitRx hx, act_back hi (pgl2Act_permRx_unit hx), ?_⟩
    unfold f dilatedLegendreVec
    rw [rx_val, rx_val]
    have h₁ := val_ne_one_of_ne_one hx
    have h₂ := val_ne_one_of_ne_one hy
    congr 2
    field_simp
    ring
  obtain ⟨F, p, u, he⟩ := twist_model hy hf
  refine ⟨F, p, u, fun x hx hxy ↦ ?_⟩
  have h₁ := val_ne_one_of_ne_one hx
  have h₂ : (x : K) ≠ y := fun e ↦ hxy (Units.ext e)
  rw [he _ hx hxy]
  dsimp only
  rw [quartic_to_legendre x.ne_zero y.ne_zero h₁ h₂, sub_add_cancel]
  have hsign : χ (1 - (y : K)) * χ (unitRx hy) = χ y := by
    dsimp only
    rw [Basic.quadraticChar_sub_comm hq, ← Int.cast_mul, ← map_mul, rx_val,
      mul_div_cancel₀ _ (sub_ne_zero.mpr (val_ne_one_of_ne_one hy))]
  unfold f
  dsimp only
  dsimp only at hsign
  rw [map_mul, Int.cast_mul, ← hsign]
  change _ * (_ * (_ * (cubic _ / Real.sqrt q))) = _
  ring

end Geometry

section Estimates

variable [Fact (ringChar K ≠ 2)] {ι : E →+* ℂ} {y : Kˣ}

omit [Fact (ringChar K ≠ 2)] in
private lemma inv_sqrt_bound : 1 / Real.sqrt q ≤ 1 / Real.sqrt N :=
  div_le_div_of_nonneg_left zero_le_one (by positivity) sqrt_card_units_le

omit [Fact (ringChar K ≠ 2)] in
private lemma inv_card_bound : 1 / q ≤ 1 / Real.sqrt N := by
  refine le_trans ?_ inv_sqrt_bound
  apply div_le_div_of_nonneg_left zero_le_one (by positivity)
  have h : 1 ≤ q := by exact_mod_cast Fintype.card_pos
  nlinarith [Real.sq_sqrt (show 0 ≤ q by positivity)]

omit [Fact (ringChar K ≠ 2)] in
private lemma sq_cost (hq : Fintype.card K % 4 = 1) :
    Real.sqrt q / N ≤ 2 / Real.sqrt q := by
  rw [div_le_div_iff₀ (by positivity) (by positivity), Real.mul_self_sqrt (by positivity),
    card_units_real hq]
  linarith [five_le_card hq]

omit [Fact (ringChar K ≠ 2)] in
private lemma two_points (hq : Fintype.card K % 4 = 1) (y : Kˣ)
    {f : Kˣ → ℝ} (h : ∀ x : Kˣ, x ≠ 1 → x ≠ y → f x = 0)
    (h₁ : |f 1| ≤ 1 / Real.sqrt q) (hy : |f y| ≤ 1 / Real.sqrt q) :
    torusL2 f ≤ 4 / q := by
  let g (x : Kˣ) := if x = 1 then f x else 0
  have ht : 1 / Real.sqrt q / Real.sqrt N ≤ 2 / q := by
    have hu := two_div_sqrt_card_units_le hq
    rw [div_right_comm]
    have hv : 1 / Real.sqrt N ≤ 2 / Real.sqrt q := by
      simp only [div_eq_mul_inv] at hu ⊢
      linarith [inv_nonneg.mpr (Real.sqrt_nonneg q)]
    refine (div_le_div_of_nonneg_right hv (by positivity)).trans_eq ?_
    field_simp
    rw [Real.sq_sqrt (by positivity)]
  have hg : torusL2 g ≤ 2 / q := by
    refine (torusL2_le_of_eq_zero_off 1 (v := g) (fun _ hx ↦ ite_eq_right hx)).trans ?_
    rw [show g 1 = f 1 from ite_eq_left rfl]
    exact (div_le_div_of_nonneg_right h₁ (by positivity)).trans ht
  have hf : torusL2 (f - g) ≤ 2 / q := by
    have hz (x : Kˣ) (hx : x ≠ y) : (f - g) x = 0 := by
      by_cases he : x = 1 <;> simp [g, he, h, hx]
    refine (torusL2_le_of_eq_zero_off y hz).trans ?_
    have hw : |(f - g) y| ≤ 1 / Real.sqrt q := by
      by_cases he : y = 1
      · simp [g, he]
      simpa [g, he] using hy
    exact (div_le_div_of_nonneg_right hw (by positivity)).trans ht
  have ht := torusL2_add_le (f - g) g
  rw [sub_add_cancel] at ht
  exact ht.trans ((add_le_add hf hg).trans_eq (by ring))

private lemma mark_zero {F : WeilSheaf K 2 (puncturedAffineLine K (T y))}
    {x : Kˣ} (hx : x = 1 ∨ x = y) : movingTrace ι F x = 0 := by
  rcases hx with rfl | rfl <;> simp [movingTrace, h_raw]

/-- Restoring the projective term leaves only two rows of size at most 1/√q. -/
theorem quartic_restart (ι : E →+* ℂ) (hq : Fintype.card K % 4 = 1) (hy : y ≠ 1) :
    ∃ F : WeilSheaf K 2 (puncturedAffineLine K (T y)),
      MovingProfile ι F 2 ∧ Restartable F ∧ MovingExpansion F ∧
      torusL2 (movingTrace ι F - fun x ↦
        (U *ᵥ quadraticVec y true true true) x + 1 / Real.sqrt q) ≤ 4 / q := by
  obtain ⟨F, p, u, ht⟩ := quartic_model ι hq hy
  refine ⟨F, p, u, u.expansion, two_points hq y ?_ ?_ ?_⟩
  · intro x hx hxy
    rw [Pi.sub_apply, ht _ hx hxy, quadratic_transform hq y hy, quadraticValue]
    dsimp only
    rw [add_div, sub_self]
  · rw [Pi.sub_apply, mark_zero (.inl rfl), quadratic_transform hq y hy, quadraticValue,
      Units.val_one, fourSum_one hq, ← add_div, show ∀ t : ℝ, -1 - t + 1 = -t by intro; ring,
      zero_sub, abs_neg, abs_div, abs_neg, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact div_le_div_of_nonneg_right (abs_quadraticChar_le_one _) (by positivity)
  · rw [Pi.sub_apply, mark_zero (.inr rfl), quadratic_transform hq y hy, quadraticValue,
      fourSum_diag hq, ← add_div, show ∀ t : ℝ, -1 - t + 1 = -t by intro; ring,
      zero_sub, abs_neg, abs_div, abs_neg, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact div_le_div_of_nonneg_right (abs_quadraticChar_le_one _) (by positivity)

end Estimates

section Transport

/-- A constant sign can occur when the pole moves. -/
private def LineCov (π : Equiv.Perm (Fin 3)) : Prop :=
  ∀ y w : K, y ∉ punctures K → (Act π) (some y) = some w →
    ∃ (a b : Bool) (s : ℝ), |s| = 1 ∧ ∀ z x : K, z ∉ punctures K →
      (Act π) (some z) = some x → χ (z - y) = s * maskFun a b x * χ (x - w)

private lemma cov_mul (hq : Fintype.card K % 4 = 1) {π σ : Equiv.Perm (Fin 3)}
    (p : LineCov (K := K) π) (t : LineCov (K := K) σ) : LineCov (K := K) (π * σ) := by
  intro y w hy h
  obtain ⟨v, hv, hyv⟩ := exists_pgl2Act_some σ hy
  rw [pgl2Act_permPGL_mul, hyv] at h
  obtain ⟨a, b, s, hs, he⟩ := t y v hy hyv
  obtain ⟨i, j, r, hr, hu⟩ := p v w hv h
  obtain ⟨c, d, hm⟩ := maskCov hq π a b
  refine ⟨xor c i, xor d j, s * r, by rw [abs_mul, hs, hr, one_mul], fun z x hz hx ↦ ?_⟩
  obtain ⟨u, hou, hzu⟩ := exists_pgl2Act_some σ hz
  rw [pgl2Act_permPGL_mul, hzu] at hx
  obtain ⟨x', hx', e⟩ := exists_pgl2Act_some π hou
  obtain rfl := Option.some.inj (hx.symm.trans e)
  obtain ⟨h0, h1⟩ := (not_mem_punctures_iff _).mp hx'
  rw [he _ _ hz hzu, hu _ _ hou hx, hm _ _ hou hx, ← maskFun_mul h0 h1]
  ring

private lemma cov_all (hq : Fintype.card K % 4 = 1) (π : Equiv.Perm (Fin 3)) :
    LineCov (K := K) π := by
  have hr : LineCov (K := K) permRr := by
    intro y w _ hw
    rw [pgl2Act_permPGL_permRr, Option.some_inj] at hw
    subst w
    refine ⟨false, false, 1, abs_one, fun z x _ hx ↦ ?_⟩
    rw [pgl2Act_permPGL_permRr, Option.some_inj] at hx
    subst x
    simp [maskFun, sub_sub_sub_cancel_left, Basic.quadraticChar_sub_comm hq z y]
  have hj : LineCov (K := K) permRj := by
    intro y w hy hw
    have h₀ := ne_zero_of_not_mem_punctures hy
    rw [pgl2Act_permPGL_permRj h₀, Option.some_inj] at hw
    subst w
    refine ⟨true, false, χ y, ?_, fun z x hz hx ↦ ?_⟩
    · have hs := quadraticChar_mul_self_unit y h₀
      rw [← Real.sqrt_sq_eq_abs, sq, hs, Real.sqrt_one]
    have h₁ := ne_zero_of_not_mem_punctures hz
    rw [pgl2Act_permPGL_permRj h₁, Option.some_inj] at hx
    subst x
    simp only [maskFun, ite_true, Bool.false_eq_true, ite_false, mul_one,
      quadraticChar_inv_real _ h₁]
    rw [Basic.quadraticChar_sub_comm hq z y, ← Int.cast_mul, ← Int.cast_mul,
      ← map_mul, ← map_mul, show y * z * (z⁻¹ - y⁻¹) = y - z by field_simp]
  obtain ⟨a, rfl⟩ := S3Word.equivPerm.surjective π
  cases a
  · intro y w _ hw
    change (Act (1 : Equiv.Perm (Fin 3))) (some y) = some w at hw
    rw [pgl2Act_permPGL_one, Option.some_inj] at hw
    subst w
    refine ⟨false, false, 1, abs_one, fun z x _ hx ↦ ?_⟩
    change (Act (1 : Equiv.Perm (Fin 3))) (some z) = some x at hx
    rw [pgl2Act_permPGL_one, Option.some_inj] at hx
    simp [hx, maskFun]
  · exact hr
  · exact hj
  · exact cov_mul hq hj hr
  · exact cov_mul hq hr hj
  · exact cov_mul hq (cov_mul hq hj hr) hj

private lemma vec_bound (y : Kˣ) (a b c : Bool) (x : Kˣ) :
    |quadraticVec y a b c x| ≤ 1 := by
  rw [quadraticVec, Pi.mul_apply, abs_mul]
  refine (mul_le_of_le_one_right (abs_nonneg _) ?_).trans (abs_maskVal_le_one _ _ _)
  split
  · exact abs_quadraticChar_le_one _
  simp

/-- Normalize an arbitrary gap. Away from one the transport is exact, even at
the moving mark. The possible discrepancy at one has norm at most 2/√(q-1). -/
theorem quadratic_transport (hq : Fintype.card K % 4 = 1) {g : List DetLetter}
    (hg : IsMaskPermWord g) {y : Kˣ} (hy : y ≠ 1) (a b c : Bool) :
    let v := evalOpenPath K hq (g.map .det) *ᵥ quadraticVec y a b c
    ∃ (w : Kˣ) (i j : Bool) (s : ℝ), w ≠ 1 ∧
      (Act (gapPerm g)) (some (y : K)) = some (w : K) ∧ |s| = 1 ∧
      (∀ x : Kˣ, x ≠ 1 → v x = s * quadraticVec w i j c x) ∧
      torusL2 (s • quadraticVec w i j c - v) ≤ 2 / Real.sqrt N := by
  intro v
  let π := gapPerm g
  have hy' := not_mem_punctures_of_ne_one (val_ne_one_of_ne_one hy)
  obtain ⟨w, hw, hyw⟩ := exists_pgl2Act_some π hy'
  obtain ⟨m, n, hm⟩ := gap_row hq hg
  obtain ⟨i, j, hi⟩ := maskCov hq π a b
  obtain ⟨k, l, s, hs, he⟩ := cov_all hq π y w hy' hyw
  let e := if c then s else 1
  let A := xor m i
  let B := xor n j
  let I := if c then xor A k else A
  let J := if c then xor B l else B
  let W := torusUnit hw
  have hW : W ≠ 1 := fun h ↦ ne_one_of_not_mem_punctures hw (congrArg Units.val h)
  have hc : |e| = 1 := by cases c <;> simp [e, hs]
  have hv (x : Kˣ) (hx : x ≠ 1) : v x = e * quadraticVec W I J c x := by
    have h₁ := val_ne_one_of_ne_one hx
    obtain ⟨z, hz, hxz⟩ := exists_pgl2Act_some π⁻¹ (not_mem_punctures_of_ne_one h₁)
    rw [pgl2Act_permPGL_inv_iff] at hxz
    have hv : v x = maskVal K m n x * quadraticVec y a b c (torusUnit hz) := by
      rw [← perm_apply (π := π) (z := torusUnit hz) (x := x) hxz (quadraticVec y a b c)]
      unfold v
      rw [mulVec, mulVec, dotProduct, dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun t _ ↦ by rw [hm _ _ h₁, mul_assoc]
    rw [hv]
    cases c <;> simp only [quadraticVec, Pi.mul_apply, maskVal_eq_maskFun, ite_true,
      Bool.false_eq_true, ite_false, Pi.one_apply, transKummerVec, W, torusUnit_val,
      hi z _ hz hxz, he z _ hz hxz, I, J, A, B, e, ← maskFun_mul x.ne_zero h₁] <;> ring
  refine ⟨W, I, J, e, hW, hyw, hc, hv, ?_⟩
  refine (torusL2_le_of_eq_zero_off 1 (v := e • quadraticVec W I J c - v)
    (fun x hx ↦ sub_eq_zero.mpr (hv _ hx).symm)).trans ?_
  obtain ⟨_, _, _, _, hr⟩ := exists_rowForm_evalOpenPath hq g hg
  have hb : |v 1| ≤ 1 := by
    unfold v
    rw [mulVec, dotProduct]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans (Finset.sum_le_sum ?_) (hr 1))
    intro z _
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (vec_bound _ _ _ _ _)
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  rw [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, hc, one_mul]
  linarith [vec_bound W I J c 1]

end Transport

/-- All subsets of the marks, including lines supported on fewer punctures. -/
theorem quadratic_mask (hq : Fintype.card K % 4 = 1) {y : Kˣ} {Z : Finset K}
    (hz : Z ⊆ T y) :
    ∃ a b c : Bool, (fun x : Kˣ ↦ mask Z x) = quadraticVec y a b c := by
  let W := Z.erase (y : K)
  have hW : W ⊆ punctures K := by
    intro x hx
    obtain ⟨hn, hm⟩ := Finset.mem_erase.mp hx
    simpa [mem_punctures_iff, hn] using hz hm
  obtain ⟨i, j, he⟩ : ∃ i j : Bool, W = maskSet i j := by
    refine ⟨decide (0 ∈ W), decide (1 ∈ W), ?_⟩
    ext x
    have hx : x ∈ W ↔ (x = 0 ∧ 0 ∈ W) ∨ (x = 1 ∧ 1 ∈ W) := by
      constructor
      · intro h
        rcases (mem_punctures_iff _).mp (hW h) with rfl | rfl <;> simp [h]
      · rintro (⟨rfl, h⟩ | ⟨rfl, h⟩) <;> exact h
    rw [hx]
    by_cases h0 : 0 ∈ W <;> by_cases h1 : 1 ∈ W <;>
      simp [h0, h1, maskSet, mem_punctures_iff]
  by_cases h : (y : K) ∈ Z
  · refine ⟨i, j, true, funext fun x ↦ ?_⟩
    rw [mask, ← Finset.mul_prod_erase _ _ h, show Z.erase (y : K) = _ from he,
      prod_maskSet_eq_maskVal hq, mul_comm]
    rfl
  refine ⟨i, j, false, funext fun x ↦ ?_⟩
  rw [show Z = maskSet i j from (Finset.erase_eq_of_notMem h).symm.trans he,
    mask, prod_maskSet_eq_maskVal hq, quadraticVec]
  simp

section Models

variable [Fact (ringChar K ≠ 2)] {ι : E →+* ℂ} {y : Kˣ}

omit [DecidableEq K] in
theorem Restartable.cut {S B : Finset K} {F : WeilSheaf K 2 (puncturedAffineLine K S)}
    (u : Restartable F) (hf : F.IsLisse) (h : S ⊆ B) : Restartable (cutColumn F hf h) := by
  obtain ⟨g, a, r, he⟩ := Paired.direct u hf
  refine ⟨_, ⟨g, a, r, fun n hn x hx ↦ he n hn x fun z hz ↦ hx z (h hz)⟩, ?_⟩
  exact fun n _ z ↦ column_all _ _ (covers_cut hf h) n z

/-- Both masks involving zero come from the same dilated column, at one or at y. -/
theorem dilation_model (ι : E →+* ℂ) (hq : Fintype.card K % 4 = 1)
    {a : Kˣ} (ha : a = 1 ∨ a = y) : LegendreModel ι y (dilatedLegendreVec K a) := by
  have p : MovingProfile ι (markedLegendreSheaf ι a) 2 := by
    by_cases h : a = 1
    · subst a
      obtain ⟨g, w, d⟩ := markedLegendreSheaf_properties ι (1 : Kˣ)
      refine ⟨g, w, d, ?_⟩
      rw [marked_euler]
      norm_num
    exact marked_profile ι a h
  have h : T a ⊆ T y := by rcases ha with rfl | rfl <;> simp
  refine ⟨_, p.cut h, Restartable.cut (paired_seed ι a) p.geom.1 h, fun x hx hxy ↦ ?_⟩
  have hn : x ≠ a := fun e ↦ ha.elim (fun t ↦ hx (e.trans t)) (fun t ↦ hxy (e.trans t))
  have ht : (x : K) ∉ T y := by
    simp [val_ne_one_of_ne_one hx, show (x : K) ≠ y from fun e ↦ hxy (Units.ext e)]
  refine (cut_value ι p.geom.1 h x ht).trans ?_
  rw [movingTrace, marked_trace ι a x hx, dilatedLegendreVec_eq_trace ι hq hn]
  rfl

theorem shifted_restart (ι : E →+* ℂ) (hq : Fintype.card K % 4 = 1) (hy : y ≠ 1) :
    ∃ F : WeilSheaf K 2 (puncturedAffineLine K (T y)),
      MovingProfile ι F 2 ∧ Restartable F ∧ MovingExpansion F ∧
      torusL2 (movingTrace ι F - fun x ↦
        (U *ᵥ quadraticVec y false true true) x + χ x * χ y / Real.sqrt q) ≤ 4 / q := by
  obtain ⟨F, p, u, ht⟩ := shifted_model ι hq hy
  have he (x : Kˣ) : (U *ᵥ quadraticVec y false true true) x + χ x * χ y / Real.sqrt q =
      χ (1 - (y : K)) * legendreV K ((1 - (x : K)) / (1 - y)) := by
    rw [quadratic_transform hq y hy, quadraticValue, sub_add_cancel]
  have hb : |χ (1 - (y : K)) * (-1 / Real.sqrt q)| ≤ 1 / Real.sqrt q := by
    rw [abs_mul, abs_div, abs_neg, abs_one, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_of_le_one_left (by positivity) (abs_quadraticChar_le_one _)
  refine ⟨F, p, u, u.expansion, two_points hq y ?_ ?_ ?_⟩
  · intro x hx hxy
    rw [Pi.sub_apply, he, ht _ hx hxy, sub_self]
  · rw [Pi.sub_apply, he, mark_zero (.inl rfl), Units.val_one, sub_self, zero_div, zero_sub,
      abs_neg, show legendreV K 0 = -1 / Real.sqrt q from
        congrArg (· / Real.sqrt q) (cubic_origin hq)]
    exact hb
  · rw [Pi.sub_apply, he, mark_zero (.inr rfl), div_self (one_sub_ne_zero_of_ne_one hy),
      legendreV_one, zero_sub, abs_neg]
    exact hb

private lemma dilation_cost (ι : E →+* ℂ) (hq : Fintype.card K % 4 = 1)
    {a : Kˣ} (ha : a = 1 ∨ a = y) :
    ∃ F : WeilSheaf K 2 (puncturedAffineLine K (T y)), MovingProfile ι F 2 ∧ Restartable F ∧
      torusL2 (movingTrace ι F - dilatedLegendreVec K a) ≤ 4 / Real.sqrt N := by
  obtain ⟨F, p, u, ht⟩ := dilation_model ι hq ha
  refine ⟨F, p, u, ?_⟩
  have h := torusL2_restore_sub_le (v := dilatedLegendreVec K a) (s := dilatedLegendreVec K a)
    (s' := movingTrace ι F) {1, y} (by norm_num : (0 : ℝ) ≤ 2)
    (fun x hx ↦ ht x (fun e ↦ hx (by simp [e])) (fun e ↦ hx (by simp [e])))
  have he (x : Kˣ) (hx : x ∈ ({1, y} : Finset Kˣ)) :
      |movingTrace ι F x - dilatedLegendreVec K a x| ≤ 2 := by
    rw [mark_zero (by simpa using hx), zero_sub, abs_neg, dilatedLegendreVec, abs_mul]
    refine (mul_le_of_le_one_left (abs_nonneg _) (abs_quadraticChar_le_one _)).trans ?_
    have hv := abs_torusVertexV_le_two hq (x / a)
    rwa [torusVertexV_eq_legendreV hq, Units.val_div_eq_div_val] at hv
  refine (h he).trans ?_
  have hz : Real.sqrt (({1, y} : Finset Kˣ).card : ℝ) ≤ 2 := by
    rw [Real.sqrt_le_iff]
    exact ⟨by norm_num, by norm_num; exact_mod_cast
      (Finset.card_insert_le (1 : Kˣ) {y}).trans (by simp)⟩
  simp only [sub_self, show torusL2 (0 : Kˣ → ℝ) = 0 by simp [torusL2, torusL2Sq], zero_add]
  exact div_le_div_of_nonneg_right (by linarith) (by positivity)

end Models

local notation "Gap" h:max g:max => evalOpenPath K h (List.map OpenLetter.det g)

section Exit

variable {hq : Fintype.card K % 4 = 1} {v w f : Kˣ → ℝ} {ε δ s : ℝ}

private lemma cost_add (h : torusL2 (v - w) ≤ ε) (k : torusL2 (w - f) ≤ δ) :
    torusL2 (v - f) ≤ ε + δ := by
  rw [← sub_add_sub_cancel _ w _]
  exact (torusL2_add_le _ _).trans (add_le_add h k)

private lemma cost_scale (hs : |s| ≤ 1) (h : torusL2 (v - w) ≤ ε) :
    torusL2 (s • v - s • w) ≤ ε := by
  rw [← smul_sub]
  exact (scale_contract hs _).trans h

private lemma step_cost (hq : Fintype.card K % 4 = 1) (g : List DetLetter)
    (hs : |s| ≤ 1) (h : torusL2 (s • v - w) ≤ ε)
    (k : torusL2 (f - U *ᵥ ((Gap hq g) *ᵥ v)) ≤ δ) :
    torusL2 (s • f - U *ᵥ ((Gap hq g) *ᵥ w)) ≤ δ + ε := by
  refine (torusL2_step_sub_le (matOpNormLe_confTorusOp hq)
    ((Gap hq g) *ᵥ (s • v)) _ _).trans ?_
  rw [one_mul, ← mulVec_sub, mulVec_smul, mulVec_smul]
  exact add_le_add (cost_scale hs k) ((torusL2_evalOpenPath_det_mulVec_le hq g _).trans h)

private lemma correction_cost {d : Kˣ → ℝ}
    (h : torusL2 (f - fun x ↦ v x + d x) ≤ 4 / q) (hd : ∀ x, |d x| ≤ 1 / Real.sqrt q) :
    torusL2 (f - v) ≤ 5 / Real.sqrt N := by
  have he : torusL2 ((fun x ↦ v x + d x) - v) ≤ 1 / Real.sqrt q := by
    exact torusL2_le_of_abs_le fun x ↦ by simpa using hd x
  refine (cost_add h he).trans ?_
  have h₁ := inv_card_bound (K := K)
  have h₂ := inv_sqrt_bound (K := K)
  simp only [div_eq_mul_inv] at *
  linarith

private lemma point_cost_bound : 2 * Real.sqrt N / q + 1 / q ≤ 3 / Real.sqrt N := by
  have h : Real.sqrt N / q ≤ 1 / Real.sqrt N := by
    rw [div_le_div_iff₀ (by positivity) (by positivity), Real.mul_self_sqrt (by positivity),
      one_mul, Fintype.card_units]
    gcongr
    omega
  have h₁ := inv_card_bound (K := K)
  simp only [div_eq_mul_inv] at *
  linarith

variable [Fact (ringChar K ≠ 2)] {ι : E →+* ℂ} {y : Kˣ}

/-- The ideal outputs. In the point branch the center can equal the tested column. -/
inductive RestartExit (ι : E →+* ℂ) (y : Kˣ) : (Kˣ → ℝ) → Prop
  | small : RestartExit ι y 0
  | point {z : Kˣ} (hz : z = 1 ∨ z = y) : RestartExit ι y (prepCol 1 z)
  | higher {F : WeilSheaf K 2 (puncturedAffineLine K (T y))}
      (p : MovingProfile ι F 2) (u : Restartable F) : RestartExit ι y (movingTrace ι F)

/-- Classify the unscaled transform, with the affine and projective corrections
charged to the norm budget. The sharper corrected costs are given separately. -/
theorem quadratic_exit (ι : E →+* ℂ) (hq : Fintype.card K % 4 = 1)
    (hy : y ≠ 1) (a b c : Bool) :
    ∃ f, RestartExit ι y f ∧ torusL2 (f - U *ᵥ quadraticVec y a b c) ≤ 5 / Real.sqrt N := by
  have h₁ : 1 / Real.sqrt q ≤ 5 / Real.sqrt N :=
    inv_sqrt_bound.trans (by gcongr; norm_num)
  have h₂ : 3 / Real.sqrt N ≤ 5 / Real.sqrt N := by gcongr; norm_num
  have h₃ : 4 / Real.sqrt N ≤ 5 / Real.sqrt N := by gcongr; norm_num
  have hp (z : Kˣ) : torusL2 (prepCol 1 z - U *ᵥ transKummerVec K z) ≤ 5 / Real.sqrt N :=
    (identity_point hq z).trans (point_cost_bound.trans h₂)
  have hv (d : Bool) : quadraticVec y d true false = quadraticVec 1 d false true := by
    ext z
    simp [quadraticVec, maskVal, transKummerVec, Basic.quadraticChar_sub_comm hq 1 (z : K)]
  have ht (z : Kˣ) : quadraticVec z false false true = transKummerVec K z := by
    ext
    simp [quadraticVec, maskVal]
  have hd (z : Kˣ) : U *ᵥ quadraticVec z true false true = dilatedLegendreVec K z :=
    funext fun x ↦ move_dilation hq x z
  cases a <;> cases b <;> cases c
  · refine ⟨_, .small, ?_⟩
    rw [zero_sub, torusL2_neg]
    refine (torusL2_le_of_abs_le ?_).trans h₁
    intro x
    rw [quadratic_transform hq y hy, quadraticValue, abs_div, abs_neg,
      abs_of_nonneg (Real.sqrt_nonneg _)]
    exact div_le_div_of_nonneg_right (abs_quadraticChar_le_one _) (by positivity)
  · rw [ht]
    exact ⟨_, .point (.inr rfl), hp _⟩
  · rw [hv, ht]
    exact ⟨_, .point (.inl rfl), hp _⟩
  · obtain ⟨F, p, u, _, h⟩ := shifted_restart ι hq hy
    refine ⟨_, .higher p u, correction_cost (d := fun x ↦ χ x * χ y / Real.sqrt q) h ?_⟩
    intro x
    rw [abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact div_le_div_of_nonneg_right (pair_le _ _) (by positivity)
  · refine ⟨_, .small, ?_⟩
    rw [zero_sub, torusL2_neg]
    refine (torusL2_le_of_abs_le ?_).trans h₁
    intro x
    rw [move_origin hq, abs_div, abs_neg, abs_one, abs_of_nonneg (Real.sqrt_nonneg _)]
  · rw [hd]
    obtain ⟨F, p, u, h⟩ := dilation_cost ι hq (y := y) (.inr rfl)
    exact ⟨_, .higher p u, h.trans h₃⟩
  · rw [hv, hd]
    obtain ⟨F, p, u, h⟩ := dilation_cost ι hq (y := y) (.inl rfl)
    exact ⟨_, .higher p u, h.trans h₃⟩
  · obtain ⟨F, p, u, _, h⟩ := quartic_restart ι hq hy
    exact ⟨_, .higher p u, correction_cost (d := fun _ ↦ 1 / Real.sqrt q) h
      (fun _ ↦ (abs_of_nonneg (by positivity)).le)⟩

/-- The gap may contain any number of letters in any order. -/
theorem quadratic_restart (ι : E →+* ℂ) (hq : Fintype.card K % 4 = 1)
    {g : List DetLetter} (hg : IsMaskPermWord g) (hy : y ≠ 1) (a b c : Bool) :
    ∃ (z : Kˣ) (s : ℝ) (f : Kˣ → ℝ), z ≠ 1 ∧
      (Act (gapPerm g)) (some (y : K)) = some (z : K) ∧ |s| = 1 ∧ RestartExit ι z f ∧
      torusL2 (s • f - U *ᵥ ((Gap hq g) *ᵥ quadraticVec y a b c)) ≤ 7 / Real.sqrt N := by
  obtain ⟨z, i, j, s, hz, hyz, hs, _, h⟩ := quadratic_transport hq hg hy a b c
  obtain ⟨f, p, he⟩ := quadratic_exit ι hq hz i j c
  refine ⟨z, s, f, hz, hyz, hs, p, ?_⟩
  refine (torusL2_step_sub_le (matOpNormLe_confTorusOp hq)
    (s • quadraticVec z i j c) _ _).trans ?_
  rw [one_mul, mulVec_smul]
  exact (add_le_add (cost_scale hs.le he) h).trans_eq (by ring)

theorem mask_perm_restart (ι : E →+* ℂ) (hq : Fintype.card K % 4 = 1)
    (hy : y ≠ 1) (a b c m n : Bool) (π : Equiv.Perm (Fin 3)) :
    ∃ (z : Kˣ) (s : ℝ) (f : Kˣ → ℝ), z ≠ 1 ∧
      (Act π) (some (y : K)) = some (z : K) ∧ |s| = 1 ∧ RestartExit ι z f ∧
      torusL2 (s • f - (U * maskMat K m n * permTorusMat K π) *ᵥ quadraticVec y a b c) ≤
        7 / Real.sqrt N := by
  have hg : IsMaskPermWord [.mask m n, .perm π] := by simp [IsMaskPermWord]
  simpa only [gapPerm, mul_one, List.map_cons, List.map_nil, evalOpenPath, evalOpenLetter,
    evalDetLetter, Matrix.mul_one, mulVec_mulVec, Matrix.mul_assoc] using
    quadratic_restart ι hq hg hy a b c

theorem QuadraticLine.restart {S : Finset K} {F : WeilSheaf K 2 (puncturedAffineLine K S)}
    (l : QuadraticLine F) (p : MovingStage ι F 1 v ε) (hS : S ⊆ T y) (hy : y ≠ 1)
    (hq : Fintype.card K % 4 = 1) {g : List DetLetter} (hg : IsMaskPermWord g) :
    ∃ (z : Kˣ) (s : ℝ) (f : Kˣ → ℝ), z ≠ 1 ∧
      (Act (gapPerm g)) (some (y : K)) = some (z : K) ∧ |s| ≤ 1 ∧ RestartExit ι z f ∧
      torusL2 (s • f - U *ᵥ ((Gap hq g) *ᵥ v)) ≤ 7 / Real.sqrt N +
        (ε + Real.sqrt S.card / Real.sqrt N) := by
  obtain ⟨Z, hz, r, hr, h⟩ := l.model p
  obtain ⟨a, b, c, he⟩ := quadratic_mask hq (hz.trans hS)
  rw [he] at h
  obtain ⟨z, s, f, hn, hm, hs, hu, hk⟩ := quadratic_restart ι hq hg hy a b c
  refine ⟨z, r * s, f, hn, hm, by rwa [abs_mul, hs, mul_one], hu, ?_⟩
  rw [mul_smul]
  exact step_cost hq g hr h hk

end Exit

section Iteration

variable {hq : Fintype.card K % 4 = 1} {ψ : AddChar K E}
  {g : List DetLetter} {gs : List (List DetLetter)} {n r : ℕ} {y : Kˣ}
  {v f : Kˣ → ℝ} {s : ℝ}

/-- A gap either kills a point or sends it to a single point, including at one. -/
theorem point_transport (hq : Fintype.card K % 4 = 1) (hg : IsMaskPermWord g) (z : Kˣ) :
    ∃ (w : Kˣ) (s : ℝ), |s| ≤ 1 ∧ (Gap hq g) *ᵥ prepCol 1 z = s • prepCol 1 w := by
  induction g with
  | nil => exact ⟨z, 1, abs_one.le, by simp⟩
  | cons l g ih =>
    obtain ⟨w, s, hs, he⟩ := ih fun u hu ↦ hg u (List.mem_cons_of_mem _ hu)
    rw [List.map_cons, evalOpenPath, ← mulVec_mulVec, he, mulVec_smul]
    cases l with
    | confStep => exact absurd rfl (hg _ List.mem_cons_self)
    | mask a b =>
      refine ⟨w, s * maskVal K a b w, ?_, ?_⟩
      · rw [abs_mul]
        exact (mul_le_of_le_one_right (abs_nonneg _) (abs_maskVal_le_one _ _ _)).trans hs
      funext x
      by_cases h : x = w <;>
        simp [evalOpenLetter, evalDetLetter, maskMat, mulVec_diagonal, prepCol,
          h, mul_assoc]
    | perm π =>
      by_cases h : ∃ x : Kˣ, (Act π) (some (w : K)) = some (x : K)
      · obtain ⟨x, hx⟩ := h
        refine ⟨x, s, hs, ?_⟩
        change s • (permTorusMat K π *ᵥ prepCol 1 w) = _
        rw [← prep_mul, Matrix.mul_one]
        congr 1
        funext t
        rw [prepCol, prepCol, Matrix.one_apply, permTorusMat_apply, hx]
        simp [Units.val_injective.eq_iff, eq_comm]
      push Not at h
      refine ⟨w, 0, by simp, ?_⟩
      change s • (permTorusMat K π *ᵥ prepCol 1 w) = _
      rw [← prep_mul, Matrix.mul_one]
      funext t
      simp [prepCol, permTorusMat_apply, h t]

/-- Per-column error budget after n gaps. -/
def restartCost (K : Type) [Field K] [Fintype K] [DecidableEq K] (n : ℕ) : ℝ :=
  20 * 3 ^ n / Real.sqrt (Fintype.card Kˣ)

private lemma base_cost : 20 / Real.sqrt N ≤ restartCost K n := by
  unfold restartCost
  exact div_le_div_of_nonneg_right (le_mul_of_one_le_right (by norm_num)
    (one_le_pow₀ (by norm_num))) (by positivity)

private lemma next_cost :
    40 * 3 ^ n / Real.sqrt N + restartCost K n = restartCost K (n + 1) := by
  unfold restartCost
  rw [pow_succ]
  ring

private lemma mc_cost (hr : r ≤ 2 * 3 ^ n) {t : ℕ} (ht : t ≤ 3 * r) :
    movingStepError K 2 ((3 * r + 1) / 2) t ≤ 40 * 3 ^ n / Real.sqrt N := by
  have h : movingStepError K 2 ((3 * r + 1) / 2) t ≤
      movingStepError K 2 (3 * 3 ^ n) (6 * 3 ^ n) := by
    unfold movingStepError
    gcongr <;> omega
  refine h.trans ?_
  unfold movingStepError
  push_cast
  have h₂ : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_iff]; norm_num
  refine (add_le_add (div_le_div_of_nonneg_left (by positivity) (by positivity)
    sqrt_card_units_le) (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right h₂ (by positivity)) (by positivity))).trans ?_
  rw [← add_div]
  exact div_le_div_of_nonneg_right (by linarith [show (0 : ℝ) ≤ 3 ^ n by positivity])
    (by positivity)

variable [Fact (ringChar K ≠ 2)] {ι : E →+* ℂ}

/-- The state retains the expansion of the actual sheaf produced at that step. -/
inductive RestartState (ι : E →+* ℂ) (n : ℕ) : (Kˣ → ℝ) → Prop
  | small : RestartState ι n 0
  | point (z : Kˣ) : RestartState ι n (prepCol 1 z)
  | line (z : Kˣ) : RestartState ι n (transKummerVec K z)
  | sheaf {z : Kˣ} {r : ℕ} {F : WeilSheaf K 2 (puncturedAffineLine K (T z))}
      (hz : z ≠ 1) (p : MovingProfile ι F r) (u : Restartable F) (hr : r ≤ 2 * 3 ^ n) :
      RestartState ι n (movingTrace ι F)

private lemma state_of_exit (hy : y ≠ 1) (h : RestartExit ι y f) :
    RestartState ι n f := by
  cases h with
  | small => exact .small
  | point => exact .point _
  | higher p u => exact .sheaf hy p u (le_mul_of_one_le_right (by decide) (one_le_pow₀ (by decide)))

/-- The remaining local obstruction is a line without a split quadratic description. -/
def OtherLine (ι : E →+* ℂ) (v : Kˣ → ℝ) : Prop :=
  ∃ (z : Kˣ) (F : WeilSheaf K 2 (puncturedAffineLine K (T z))), z ≠ 1 ∧
    MovingProfile ι F 1 ∧ Restartable F ∧ ¬ QuadraticLine F ∧ v = movingTrace ι F

private lemma trace_rank_zero {F : WeilSheaf K 2 (puncturedAffineLine K (T y))}
    (p : MovingProfile ι F 0) : movingTrace ι F = 0 := by
  funext x
  rw [movingTrace, h_raw, Pi.zero_apply]
  split
  · rw [one_mul]
    apply abs_nonpos_iff.mp
    refine (Complex.abs_re_le_norm _).trans ?_
    simpa [p.rank] using norm_map_traceFunction_le p.pure.hasWeightsAtMost 1
      (puncturedAffineLinePoint K (T y) x ‹_›)
  simp

/-- One arbitrary gap. After a point the next conference step can start a new line. -/
theorem RestartState.step (hq : Fintype.card K % 4 = 1) (hψ : ψ ≠ 1)
    (hy : y ≠ 1) (hg : IsMaskPermWord g) (h : RestartState ι n v) :
    OtherLine ι v ∨ ∃ (w : Kˣ → ℝ) (s : ℝ), RestartState ι (n + 1) w ∧ |s| ≤ 1 ∧
      torusL2 (s • w - U *ᵥ ((Gap hq g) *ᵥ v)) ≤ 40 * 3 ^ n / Real.sqrt N := by
  have hb : 9 / Real.sqrt N ≤ 40 * 3 ^ n / Real.sqrt N := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    linarith [one_le_pow₀ (n := n) (show (1 : ℝ) ≤ 3 by norm_num)]
  have h0 : torusL2 ((0 : ℝ) • (0 : Kˣ → ℝ) - U *ᵥ ((Gap hq g) *ᵥ 0)) ≤
      40 * 3 ^ n / Real.sqrt N := by
    simp only [zero_smul, mulVec_zero, sub_self,
      show torusL2 (0 : Kˣ → ℝ) = 0 by simp [torusL2, torusL2Sq]]
    positivity
  cases h with
  | small => exact .inr ⟨_, 0, .small, by simp, h0⟩
  | point z =>
    obtain ⟨w, c, hc, he⟩ := point_transport hq hg z
    refine .inr ⟨_, c, .line w, hc, ?_⟩
    rw [he, mulVec_smul, ← prep_mul, Matrix.mul_one]
    exact (cost_scale hc (torusL2_transKummerVec_sub_le hq w)).trans
      ((inv_card_bound.trans (by gcongr; norm_num)).trans hb)
  | line z =>
    obtain ⟨a, ha, i, j, k, he⟩ : ∃ a : Kˣ, a ≠ 1 ∧ ∃ i j k,
        transKummerVec K z = quadraticVec a i j k := by
      by_cases hz : z = 1
      · refine ⟨y, hy, false, true, false, ?_⟩
        ext x
        simp [quadraticVec, hz, transKummerVec, maskVal, Basic.quadraticChar_sub_comm hq 1 (x : K)]
      exact ⟨z, hz, false, false, true, by ext; simp [quadraticVec, maskVal]⟩
    obtain ⟨w, c, f, hw, _, hc, hf, ht⟩ := quadratic_restart ι hq hg ha i j k
    rw [he]
    exact .inr ⟨_, c, state_of_exit hw hf, hc.le, ht.trans ((by gcongr; norm_num :
      7 / Real.sqrt N ≤ 9 / Real.sqrt N).trans hb)⟩
  | @sheaf z r F hz p u hr =>
    rcases r with _ | _ | r
    · rw [trace_rank_zero p]
      exact .inr ⟨_, 0, .small, by simp, h0⟩
    · by_cases l : QuadraticLine F
      · have m : MovingStage ι F 1 (movingTrace ι F) 0 :=
          ⟨p.geom, p.pure, p.rank, by simp [torusL2, torusL2Sq]⟩
        obtain ⟨w, c, f, hw, _, hc, hf, ht⟩ := l.restart m (Finset.Subset.refl _) hz hq hg
        refine .inr ⟨_, c, state_of_exit hw hf, hc, ht.trans (le_trans ?_ hb)⟩
        rw [card_marks (not_mem_punctures_of_ne_one (val_ne_one_of_ne_one hz)), zero_add,
          ← add_div]
        push_cast
        have h₃ : Real.sqrt 3 ≤ 2 := by rw [Real.sqrt_le_iff]; norm_num
        exact div_le_div_of_nonneg_right (by linarith) (by positivity)
      exact .inl ⟨z, F, hz, p, u, l, rfl⟩
    obtain ⟨b, t, d, h₁, ht, _, he, hu⟩ := extend_gap hq hψ
      (not_mem_punctures_of_ne_one (val_ne_one_of_ne_one hz)) p u (by omega) hg
    have h₂ := ne_one_of_not_mem_punctures h₁
    have h₃ : torusUnit h₁ ≠ 1 := fun e ↦ h₂ (congrArg Units.val e)
    have hk : ({1, b} : Finset K).card = 2 := by simp [h₂.symm]
    refine .inr ⟨_, 1, .sheaf h₃ d.output hu (by rw [pow_succ]; omega), abs_one.le, ?_⟩
    rw [one_smul, ← he]
    have h := d.error hq
    rw [hk] at h
    exact h.trans (mc_cost hr (by omega))

end Iteration

section Runs

variable [Fact (ringChar K ≠ 2)] {ι : E →+* ℂ} {hq : Fintype.card K % 4 = 1}
  {ψ : AddChar K E} {gs : List (List DetLetter)} {n : ℕ} {y : Kˣ} {v f : Kˣ → ℝ}

/-- The scalar records the real part of all the constant twists encountered so far. -/
def RestartApprox (ι : E →+* ℂ) (n : ℕ) (v : Kˣ → ℝ) : Prop :=
  ∃ (f : Kˣ → ℝ) (s : ℝ), RestartState ι n f ∧ |s| ≤ 1 ∧
    torusL2 (s • f - v) ≤ restartCost K n

/-- A nonterminal obstruction must have a nonquadratic line and a nonsmall column. -/
def BlockedAt (ι : E →+* ℂ) (n : ℕ) (v : Kˣ → ℝ) : Prop :=
  restartCost K n < torusL2 v ∧ ∃ (f : Kˣ → ℝ) (s : ℝ), OtherLine ι f ∧ |s| ≤ 1 ∧
    torusL2 (s • f - v) ≤ restartCost K n

theorem RestartApprox.step (hq : Fintype.card K % 4 = 1) (hψ : ψ ≠ 1)
    (hy : y ≠ 1) {g : List DetLetter} (hg : IsMaskPermWord g) (h : RestartApprox ι n v) :
    BlockedAt ι n v ∨ RestartApprox ι (n + 1) (U *ᵥ ((Gap hq g) *ᵥ v)) := by
  obtain ⟨f, s, p, hs, ht⟩ := h
  rcases p.step hq hψ hy hg with ho | ⟨w, c, m, hc, he⟩
  · rcases lt_or_ge (restartCost K n) (torusL2 v) with h | h
    · exact .inl ⟨h, f, s, ho, hs, ht⟩
    refine .inr ⟨_, 0, .small, by simp, ?_⟩
    rw [zero_smul, zero_sub, torusL2_neg, ← next_cost]
    refine (torusL2_mulVec_le (matOpNormLe_confTorusOp hq) _).trans ?_
    rw [one_mul]
    exact ((torusL2_evalOpenPath_det_mulVec_le hq g _).trans h).trans
      (le_add_of_nonneg_left (by positivity))
  refine .inr ⟨w, s * c, m, ?_, ?_⟩
  · rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) hc).trans hs
  rw [mul_smul, ← next_cost]
  exact step_cost hq g hs ht he

/-- Arbitrarily many visits are allowed. Only a proper suffix can interrupt the run.
The final line, even if nonquadratic, can be tested against the closing column. -/
theorem multi_restart (ι : E →+* ℂ) (hq : Fintype.card K % 4 = 1) (hψ : ψ ≠ 1)
    (hy : y ≠ 1) (hg : ∀ g ∈ gs, IsMaskPermWord g) :
    (∃ pre rest, gs = pre ++ rest ∧ pre ≠ [] ∧ BlockedAt ι rest.length
      (evalOpenPath K hq (chainPath rest) *ᵥ prepCol (Q) y)) ∨
    RestartApprox ι gs.length (evalOpenPath K hq (chainPath gs) *ᵥ prepCol (Q) y) := by
  induction gs with
  | nil =>
    refine .inr ⟨_, 1, .sheaf hy (marked_profile ι y hy) (paired_seed ι y) (by simp),
      abs_one.le, ?_⟩
    rw [one_smul, chainPath, evalOpenPath, Matrix.one_mulVec]
    refine (markedColumn_error ι hq y).trans (le_trans ?_ base_cost)
    have h := inv_card_bound (K := K)
    simp only [div_eq_mul_inv] at h ⊢
    linarith [inv_nonneg.mpr (Real.sqrt_nonneg N)]
  | cons g gs ih =>
    rcases ih (fun a ha ↦ hg a (List.mem_cons_of_mem _ ha)) with ⟨pre, rest, e, _, h⟩ | h
    · exact .inl ⟨g :: pre, rest, congrArg (g :: ·) e, List.cons_ne_nil _ _, h⟩
    rcases h.step hq hψ hy (hg g List.mem_cons_self) with k | k
    · exact .inl ⟨[g], gs, rfl, by simp, k⟩
    right
    rwa [List.length_cons, evalOpenPath_chainPath_cons]

/-- Start directly at a certified drop anywhere in the signed suffix. -/
theorem SignedOutput.restart {hψ : ψ ≠ 1} {S : Finset K}
    {F : WeilSheaf K 2 (puncturedAffineLine K S)} {δ : ℝ}
    (c : SignedOutput ι hq hψ y gs F 1 δ) (l : QuadraticLine F)
    {g : List DetLetter} (hg : IsMaskPermWord g) :
    RestartApprox ι (gs.length + 1)
      (evalOpenPath K hq (chainPath (g :: gs)) *ᵥ prepCol (Q) y) := by
  obtain ⟨a, hs, ha⟩ := c.marks
  have hn : torusUnit ha ≠ 1 := fun e ↦ ne_one_of_not_mem_punctures ha (congrArg Units.val e)
  obtain ⟨z, s, f, hz, _, hu, p, he⟩ := l.restart c.stage hs.subset hn hq hg
  refine ⟨f, s, state_of_exit hz p, hu, ?_⟩
  rw [evalOpenPath_chainPath_cons]
  refine he.trans ?_
  rw [hs, card_marks ha, restartCost, pow_succ]
  push_cast
  have h₃ : Real.sqrt 3 ≤ 2 := by rw [Real.sqrt_le_iff]; norm_num
  have h₁ := inv_card_bound (K := K)
  have h₂ := movingChainError_le_exp hq gs.length
  have hp := one_le_pow₀ (n := gs.length) (show (1 : ℝ) ≤ 3 by norm_num)
  have ht := h₂.trans (div_le_div_of_nonneg_left (by linarith) (by positivity)
    (sqrt_card_units_le (K := K)))
  have hv := div_le_div_of_nonneg_right h₃ (Real.sqrt_nonneg N)
  have hw := mul_le_mul_of_nonneg_right hp (inv_nonneg.mpr (Real.sqrt_nonneg N))
  simp only [div_eq_mul_inv] at h₁ ht hv ⊢
  linarith [inv_nonneg.mpr (Real.sqrt_nonneg N)]

end Runs

section Terminal

variable [Fact (ringChar K ≠ 2)] {ι : E →+* ℂ} {n r : ℕ} {y : Kˣ} {v f : Kˣ → ℝ}

/-- Betti control applies to any restart, independently of the earlier drops. -/
theorem restart_high_pair (hq : Fintype.card K % 4 = 1) (hy : y ≠ 1)
    {F : WeilSheaf K 2 (puncturedAffineLine K (T y))}
    (p : MovingProfile ι F r) (u : MovingExpansion F) (hr : 2 ≤ r)
    (hd : r ≤ 2 * 3 ^ n) (x : Kˣ) :
    |npair (transKummerVec K x) (movingTrace ι F)| ≤ 6 * 3 ^ n * Real.sqrt q / N := by
  let k := kummerStart_stage ι hq x
  have he : movingTrace ι (kummerStart x) = transKummerVec K x := by
    funext z
    by_cases h : z = x
    · simp [movingTrace, h_raw, h, transKummerVec]
    have hz : (z : K) ∉ ({0, (x : K)} : Finset K) := by
      simp [show (z : K) ≠ x from fun e ↦ h (Units.ext e)]
    rw [movingTrace, h_raw, dite_eq_left hz, one_mul, kummerStart,
      traceFunction_shiftKummerOnPunctured, map_intCast, Complex.intCast_re]
    rfl
  let B := ({0, (x : K)} : Finset K) ∪ T y
  have hl : ({0, (x : K)} : Finset K) ⊆ B := Finset.subset_union_left
  have ht : T y ⊆ B := Finset.subset_union_right
  have hc : B.card ≤ 4 := by
    unfold B
    rw [Finset.insert_union, Finset.singleton_union, Finset.insert_eq_of_mem
      (Finset.mem_insert_of_mem (by simp))]
    exact (Finset.card_insert_le _ _).trans_eq
      (by rw [card_marks (not_mem_punctures_of_ne_one (val_ne_one_of_ne_one hy))])
  obtain ⟨g, w, d⟩ := columnSheaf_properties _ _ (covers_cut k.geom.1 hl) k.geom k.pure k.rank
  have hb := movingBetti_le_of_profile (quadraticLine_cut_kummerStart x k.geom.1 hl)
    g.1 w d (p.cut ht) (u.cut p.geom.1 ht) hr
  have ht' := p.cut ht
  rw [← he, ← npair_cutColumn ι k.geom.1 p.geom.1]
  refine (abs_npair_movingTrace_le (by simp [B]) g ht'.geom w ht'.pure
    (moving_not_iso_of_rank_ne d ht'.rank (by omega)) (moving_not_iso_of_rank_ne d
      (fun z ↦ (finrankStalk_dual ht'.geom.1 z).trans (ht'.rank z)) (by omega))).trans ?_
  refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (hb.trans ?_)
    (Real.sqrt_nonneg _)) (by positivity)
  exact_mod_cast (show (B.card - 1) * r ≤ 6 * 3 ^ n from
    (Nat.mul_le_mul_right r (show B.card - 1 ≤ 3 by omega)).trans (by omega))

omit [Fact (ringChar K ≠ 2)] in
private lemma final_cost (hq : Fintype.card K % 4 = 1) :
    6 * 3 ^ n * Real.sqrt q / N ≤ restartCost K n := by
  have h : Real.sqrt q / N ≤ 2 / Real.sqrt N :=
    (sq_cost hq).trans (div_le_div_of_nonneg_left (by positivity) (by positivity)
      sqrt_card_units_le)
  rw [mul_div_assoc]
  refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 6 * (3 : ℝ) ^ n)).trans ?_
  unfold restartCost
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  linarith [show (0 : ℝ) ≤ 3 ^ n by positivity]

omit [Fact (ringChar K ≠ 2)] in
private lemma pair_point (x z : Kˣ) :
    |npair (transKummerVec K x) (prepCol 1 z)| ≤ 1 / Real.sqrt N := by
  simp only [npair, prepCol, Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, abs_mul, abs_inv, Nat.abs_cast, abs_of_nonneg (Real.sqrt_nonneg _)]
  refine (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (Real.sqrt_nonneg N)
    (show |transKummerVec K x z| ≤ 1 from abs_quadraticChar_le_one _)) (by positivity)).trans_eq ?_
  field_simp
  rw [Real.sq_sqrt (by positivity)]

/-- A closing test either cancels or returns to the tested point after one more U. -/
theorem RestartState.pair (hq : Fintype.card K % 4 = 1) (x : Kˣ) (h : RestartState ι n f) :
    |npair (transKummerVec K x) f| ≤ restartCost K n ∨
      ∃ c : ℝ, |c| ≤ 1 ∧ torusL2 (c • prepCol 1 x - U *ᵥ f) ≤ restartCost K n := by
  have h₁ : 1 / Real.sqrt N ≤ restartCost K n :=
    (show 1 / Real.sqrt N ≤ 20 / Real.sqrt N by gcongr; norm_num).trans base_cost
  have h₂ : 2 / N ≤ restartCost K n := by
    have hh : 1 ≤ N := by exact_mod_cast Fintype.card_pos
    have hs : Real.sqrt N ≤ N := by nlinarith [Real.sq_sqrt (show 0 ≤ N by positivity)]
    exact (div_le_div₀ (by norm_num) (by norm_num) (by positivity) hs).trans base_cost
  cases h with
  | small => exact .inl (by simpa [npair] using (le_trans (by positivity) h₁ : 0 ≤ restartCost K n))
  | point z => exact .inl ((pair_point x z).trans h₁)
  | line z =>
    by_cases hx : x = z
    · subst z
      refine .inr ⟨1, abs_one.le, ?_⟩
      rw [one_smul]
      exact (identity_point hq x).trans (point_cost_bound.trans
        ((show 3 / Real.sqrt N ≤ 20 / Real.sqrt N by gcongr; norm_num).trans base_cost))
    exact .inl ((abs_npair_transKummerVec_le hx).trans h₂)
  | @sheaf z r F hz p u hr =>
    rcases r with _ | _ | r
    · rw [trace_rank_zero p]
      left
      simpa [npair] using (le_trans (by positivity) h₁ : 0 ≤ restartCost K n)
    · have h₃ := card_marks (not_mem_punctures_of_ne_one (val_ne_one_of_ne_one hz))
      rcases rank_one_pair_or_point hq x p u.expansion (by simp)
          (v := movingTrace ι F) (ε := 0) (by simp [torusL2, torusL2Sq]) with
        h | ⟨c, hc, _, he⟩
      · left
        rw [h₃, zero_add] at h
        refine h.trans (le_trans ?_ (final_cost hq))
        push_cast
        gcongr
        linarith [one_le_pow₀ (n := n) (show (1 : ℝ) ≤ 3 by norm_num)]
      right
      refine ⟨c, hc, he.trans (le_trans ?_ base_cost)⟩
      have hs : Real.sqrt ((insert (x : K) (T z)).card : ℝ) ≤ 2 := by
        rw [Real.sqrt_le_iff]
        refine ⟨by norm_num, ?_⟩
        norm_num
        exact_mod_cast (Finset.card_insert_le (x : K) (T z)).trans (by omega)
      refine (add_le_add point_cost_bound (add_le_add le_rfl
        (div_le_div_of_nonneg_right hs (by positivity)))).trans ?_
      rw [zero_add, ← add_div, ← add_div]
      gcongr
      norm_num
    exact .inl ((restart_high_pair hq hz p u.expansion (by omega) hr x).trans (final_cost hq))

end Terminal

section Trace

variable {n : ℕ} {y : Kˣ} {v f : Kˣ → ℝ} {ε δ s : ℝ}

private lemma pair_scale (s : ℝ) (v f : Kˣ → ℝ) :
    npair v (s • f) = s * npair v f := by
  simp only [npair, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun z _ ↦ by ring

private lemma pair_near {w : Kˣ → ℝ} (hw : torusL2 w ≤ 1) (hs : |s| ≤ 1)
    (h : torusL2 (s • f - v) ≤ ε) (k : |npair w f| ≤ δ) : |npair w v| ≤ ε + δ := by
  have he : |npair w (s • f) - npair w v| ≤ ε := by
    rw [npair_comm, npair_comm w]
    exact (abs_pairing_sub_le _ _ _).trans ((mul_le_of_le_one_right (torusL2_nonneg _) hw).trans h)
  have hu : |npair w (s • f)| ≤ δ := by
    rw [pair_scale, abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hs).trans k
  exact abs_le.mpr (by constructor <;> linarith [abs_le.mp he, abs_le.mp hu])

private lemma point_pair (x : Kˣ) (f : Kˣ → ℝ) :
    npair (prepCol 1 x) f = f x / Real.sqrt N := by
  simp only [npair, prepCol, Matrix.one_apply, mul_ite, ite_mul, mul_one, mul_zero, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  field_simp
  rw [Real.sq_sqrt (by positivity)]

/-- A point at a different index gives only the error in a diagonal test.
At the same index the leading coefficient is retained exactly. -/
theorem point_diagonal (x z : Kˣ) (h : torusL2 (s • prepCol 1 z - v) ≤ ε) :
    |(if x = z then s else 0) - v x / Real.sqrt N| ≤ ε := by
  have hw : torusL2 (prepCol (1 : Matrix Kˣ Kˣ ℝ) x) ≤ 1 :=
    torusL2_prepCol_le Quartet.matOpNormLe_one x
  have he : |npair (prepCol 1 x) (s • prepCol 1 z) - npair (prepCol 1 x) v| ≤ ε := by
    rw [npair_comm, npair_comm (prepCol 1 x)]
    exact (abs_pairing_sub_le _ _ _).trans ((mul_le_of_le_one_right (torusL2_nonneg _) hw).trans h)
  rw [pair_scale, point_pair, point_pair, prepCol, Matrix.one_apply] at he
  split_ifs at he ⊢ <;> simpa using he

private lemma closing_pair (x : Kˣ) (v : Kˣ → ℝ) :
    npair (prepCol Uᵀ x) v = (U *ᵥ v) x / Real.sqrt N := by
  simp only [npair, prepCol, Matrix.transpose_apply, mulVec, dotProduct, mul_assoc,
    ← Finset.mul_sum]
  field_simp
  rw [Real.sq_sqrt (by positivity)]

/-- A large point return in the diagonal test, with its sign and norm error. -/
def PointCollision (x : Kˣ) (n : ℕ) (v : Kˣ → ℝ) : Prop :=
  ∃ c : ℝ, restartCost K n < |c| ∧ |c| ≤ 1 ∧
    torusL2 (c • prepCol 1 x - U *ᵥ v) ≤ 2 * restartCost K n

variable [Fact (ringChar K ≠ 2)] {ι : E →+* ℂ} {ψ : AddChar K E}
  {gs : List (List DetLetter)}

theorem RestartApprox.pair (hq : Fintype.card K % 4 = 1) (x : Kˣ)
    (p : RestartApprox ι n v) :
    |npair (prepCol Uᵀ x) v| ≤ 3 * restartCost K n ∨ PointCollision x n v := by
  obtain ⟨w, a, h, ha, he⟩ := p
  rcases h.pair hq x with k | ⟨c, hc, ht⟩
  · left
    have hw : torusL2 (prepCol Uᵀ x) ≤ 1 := by
      rw [confTorusOp_transpose hq]
      exact torusL2_prepCol_le (matOpNormLe_confTorusOp hq) x
    refine (pair_near hw ha he (δ := restartCost K n) ?_).trans ?_
    · rw [confTorusOp_transpose hq, show prepCol U x =
        Real.sqrt (N / q) • transKummerVec K x from funext (prepCol_confTorusOp hq x),
        npair_comm, pair_scale, npair_comm w, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      exact (mul_le_of_le_one_left (abs_nonneg _) scale_le).trans k
    linarith [(abs_nonneg _).trans k]
  have hu : torusL2 ((a * c) • prepCol 1 x - U *ᵥ v) ≤ 2 * restartCost K n := by
    rw [mul_smul, two_mul]
    refine (torusL2_step_sub_le (matOpNormLe_confTorusOp hq) (a • w) _ _).trans ?_
    rw [one_mul, mulVec_smul]
    exact add_le_add (cost_scale ha ht) he
  rcases lt_or_ge (restartCost K n) |a * c| with hl | hl
  · right
    refine ⟨_, hl, ?_, hu⟩
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) hc).trans ha
  left
  have hd := point_diagonal x x hu
  rw [ite_eq_left rfl, ← closing_pair] at hd
  exact abs_le.mpr (by constructor <;> linarith [abs_le.mp hl, abs_le.mp hd])

/-- Columns requiring separate treatment. A quadratic visit alone never puts a
column on this list. -/
def RestartException (ι : E →+* ℂ) (hq : Fintype.card K % 4 = 1)
    (gs : List (List DetLetter)) (y : Kˣ) : Prop :=
  y = 1 ∨ (∃ pre rest, gs = pre ++ rest ∧ pre ≠ [] ∧ BlockedAt ι rest.length
    (evalOpenPath K hq (chainPath rest) *ᵥ prepCol (Q) y)) ∨
  PointCollision y gs.length (evalOpenPath K hq (chainPath gs) *ᵥ prepCol (Q) y)

/-- Arbitrary signed chains, with no Betti hypothesis and no charge for the
number of quadratic visits. Coincident point returns are charged as exceptions. -/
theorem multi_restart_trace (ι : E →+* ℂ) (hq : Fintype.card K % 4 = 1)
    (hψ : ψ ≠ 1) (hg : ∀ g ∈ gs, IsMaskPermWord g) :
    let bad := {y : Kˣ | RestartException ι hq gs y}
    |(U * (evalOpenPath K hq (chainPath gs) * (Q))).trace / N| ≤
      (Nat.card bad : ℝ) / N + 90 * 3 ^ gs.length / Real.sqrt q := by
  classical
  let B := Finset.univ.filter (RestartException ι hq gs)
  have hB : (↑B : Set Kˣ) = {y : Kˣ | RestartException ι hq gs y} := by ext; simp [B]
  dsimp only
  rw [← hB, Nat.card_coe_set_eq, Set.ncard_coe_finset]
  have ht : 3 * restartCost K gs.length ≤ 90 * 3 ^ gs.length / Real.sqrt q := by
    have h := mul_le_mul_of_nonneg_left (two_div_sqrt_card_units_le hq)
      (by positivity : 0 ≤ 30 * (3 : ℝ) ^ gs.length)
    unfold restartCost
    convert h using 1 <;> ring
  rw [show (B.card : ℝ) / N = B.card * ((1 : ℝ) * 1) / N by simp]
  refine abs_product_trace_le (matOpNormLe_confTorusOp hq) (signed_norm hq gs)
    B (by positivity) ?_
  intro y hy
  have hn : ¬ RestartException ι hq gs y :=
    fun h ↦ hy (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
  obtain ⟨h₁, h₂, h₃⟩ := not_or.mp hn |>.imp_right not_or.mp
  have h := (multi_restart ι hq hψ h₁ hg).resolve_left h₂
  rw [prep_mul]
  exact ((h.pair hq y).resolve_right h₃).trans ht

end Trace

section Sliding

local notation "u" => OpenLetter.det DetLetter.confStep

/-- A transported mask is certified by the rewrite of the permutation across U.
The extra unit of cost accounts for the possible hole in the square of the mask. -/
inductive TransportedGap : ℕ → OpenPath → OpenPath → Prop
  | exactGap {g h : OpenPath} (s : SlidingGap g h) : TransportedGap 0 g h
  | perm {π : Equiv.Perm (Fin 3)} {a b : Bool} {n : ℕ}
      (s : CollapseSteps n [.perm π, .confStep]
        [.mask a b, .confStep, .mask a b, .perm π]) :
      TransportedGap (3 * n + 1) [.det (.mask a b), .det (.perm π)]
        [.det (.mask a b), .det (.perm π)]
  | append {g h i j : OpenPath} {n m : ℕ}
      (s : TransportedGap n g h) (t : TransportedGap m i j) :
      TransportedGap (n + m) (g ++ i) (h ++ j)

/-- The identity and reflection take the trivial mask. Inversion and jr take the
first mask, while rj and the cross transformation take the second. -/
theorem transported_mask (π : Equiv.Perm (Fin 3)) :
    ∃ (a b : Bool) (n : ℕ), n ≤ 40 ∧
      TransportedGap n [.det (.mask a b), .det (.perm π)] [.det (.mask a b), .det (.perm π)] := by
  rcases Row5AllSingleUClosed.perm_cases π with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, _, _, by decide, .perm steps_one⟩
  · exact ⟨_, _, _, by decide, .perm steps_Rj⟩
  · exact ⟨_, _, _, by decide, .perm steps_Rr⟩
  · exact ⟨_, _, _, by decide, .perm steps_RjRr⟩
  · exact ⟨_, _, _, by decide, .perm steps_RrRj⟩
  · exact ⟨_, _, _, by decide, .perm steps_Rx⟩

variable {n : ℕ} {g h : OpenPath}

theorem TransportedGap.cost (s : TransportedGap n g h) :
    openPathNormBound g = openPathNormBound h ∧ wordComplexity g = wordComplexity h := by
  induction s with
  | exactGap h => exact h.cost
  | perm => exact ⟨rfl, rfl⟩
  | append _ _ i j =>
    constructor
    · simp only [openPathNormBound, List.map_append, List.prod_append] at *
      rw [i.1, j.1]
    · rw [wordComplexity_append, wordComplexity_append, i.2, j.2]

private lemma perm_slide (hq : Fintype.card K % 4 = 1) {π : Equiv.Perm (Fin 3)}
    {a b : Bool} (s : CollapseSteps n [.perm π, .confStep]
      [.mask a b, .confStep, .mask a b, .perm π]) :
    let M := maskMat K a b
    let P := permTorusMat K π
    RemBound (U * (M * P) - M * P * U) (3 * n + 1 : ℝ) := by
  intro M P
  have h : RemBound (P * U - M * (U * (M * P))) (3 * n : ℝ) := by
    simpa only [List.map_cons, List.map_nil, evalOpenPath, evalOpenLetter, evalDetLetter,
      Matrix.mul_one] using remBound_of_collapseSteps hq s
  have hm : Quartet.matOpNormLe M 1 := matOpNormLe_maskMat K _ _
  have hp : Quartet.matOpNormLe P 1 := matOpNormLe_permTorusMat K _
  have hv : Quartet.matOpNormLe (U * (M * P)) 1 := by
    simpa only [mul_one] using Quartet.matOpNormLe_mul (matOpNormLe_confTorusOp hq)
      (Quartet.matOpNormLe_mul hm hp)
  have he : maskMat K false false = 1 := by
    ext
    simp [maskMat, maskVal, Matrix.diagonal_apply, Matrix.one_apply]
  have ht : RemBound (1 - M * M) 1 := by
    unfold M
    rw [maskMat_mul_maskMat, Bool.xor_self, Bool.xor_self, he, sub_sub_cancel]
    exact remBound_maskRem b b
  have k := (h.neg.mul_left hm).add (ht.mul_right hv)
  rw [one_mul, mul_one] at k
  convert k using 1
  simp only [Matrix.mul_neg, Matrix.mul_sub, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc]
  abel

/-- Accumulate puncture errors while sliding across arbitrary concatenations. -/
theorem TransportedGap.slide (hq : Fintype.card K % 4 = 1) (s : TransportedGap n g h) :
    RemBound (U * evalOpenPath K hq g - evalOpenPath K hq h * U)
      (n * openPathNormBound g) := by
  induction s with
  | exactGap s =>
    rw [s.slide hq, sub_self, Nat.cast_zero, zero_mul]
    exact remBound_zero
  | perm s =>
    simpa [evalOpenPath, evalOpenLetter, evalDetLetter, openPathNormBound,
      openLetterNormBound] using perm_slide hq s
  | @append g h i j n m s _ ih ik =>
    have ht := (ih.mul_right (matOpNormLe_evalOpenPath_uncond hq i)).add
      (ik.mul_left (matOpNormLe_evalOpenPath_uncond hq h))
    rw [evalOpenPath_append, evalOpenPath_append]
    convert ht using 1
    · simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
      abel
    rw [← s.cost.1, Nat.cast_add]
    simp only [openPathNormBound, List.map_append, List.prod_append]
    ring

/-- Remove the two conference steps in unrestricted contexts. The two additional
units come from the exact defect of the conference square. -/
theorem TransportedGap.remove (hq : Fintype.card K % 4 = 1) (s : TransportedGap n g h)
    (a b : OpenPath) :
    |openPathNormTrace K hq (a ++ [u] ++ g ++ [u] ++ b) -
      openPathNormTrace K hq (a ++ h ++ b)| ≤
        (n + 2 : ℝ) * openPathNormBound (a ++ [u] ++ g ++ [u] ++ b) / N := by
  have hu : RemBound (U * U - 1) 2 := by
    rw [confTorusOp_mul_self hq, sub_sub_cancel_left]
    exact (remBound_confRem hq).neg
  have ht := ((s.slide hq).mul_right (matOpNormLe_confTorusOp hq)).add
    (hu.mul_left (matOpNormLe_evalOpenPath_uncond hq h))
  have hd : RemBound (U * evalOpenPath K hq g * U - evalOpenPath K hq h)
      ((n + 2 : ℝ) * openPathNormBound g) := by
    convert ht using 1
    · simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_assoc]
      abel
    rw [← s.cost.1]
    ring
  have he := hd.abs_normTrace_mul_mul_le (matOpNormLe_evalOpenPath_uncond hq a)
    (matOpNormLe_evalOpenPath_uncond hq b)
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.trace_sub, sub_div] at he
  simp only [openPathNormTrace, evalOpenPath_append, evalOpenPath, evalOpenLetter,
    evalDetLetter, Matrix.mul_one, Matrix.mul_assoc] at he ⊢
  refine he.trans_eq ?_
  simp only [openPathNormBound, List.map_append, List.prod_append, List.map_cons,
    List.map_nil, List.prod_cons, List.prod_nil, openLetterNormBound]
  ring

end Sliding

section Normalizations

/-- On the matrix scale each point defect is at most 2/q. -/
theorem delta_normalized (x y : Kˣ) :
    |deltaValue y x / Real.sqrt q - (if x = y then 1 else 0)| ≤ 2 / q := by
  have he : deltaValue y x / Real.sqrt q - (if x = y then 1 else 0) =
      -((1 + χ x * χ y) / q) := by
    rw [deltaValue, sub_div, mul_div_cancel_left₀ _ (by positivity : Real.sqrt q ≠ 0),
      sub_right_comm, sub_self, zero_sub]
    congr 1
    field_simp
    rw [Real.sq_sqrt (by positivity)]
  rw [he, abs_neg, abs_div, Nat.abs_cast]
  refine div_le_div_of_nonneg_right ((abs_add_le _ _).trans ?_) (by positivity)
  rw [abs_one]
  linarith [pair_le (x : K) y]

theorem quartic_transition_pullback (hq : Fintype.card K % 4 = 1)
    {x y : Kˣ} (hx : x ≠ 1) (hxy : x ≠ y) :
    (U * maskMat K true true * U) x y =
      (χ y * χ (1 - (x : K)) * cubic
        ((x : K) * (1 - y) / ((y : K) * (1 - x))) - 1) / q := by
  rw [(quartic_transition hq x y).1, ← fourSum, quartic_to_legendre x.ne_zero y.ne_zero
    (val_ne_one_of_ne_one hx) (fun e ↦ hxy (Units.ext e)), inv_mul_eq_div]
  simp only [map_mul, Int.cast_mul, Basic.quadraticChar_sub_comm hq (x : K) 1]

/-- On the vector scale the infinity term has norm 1/√q. In particular no fixed
multiple of 1/q bounds the uncorrected error of this pullback as q grows. -/
theorem quartic_uncorrected [Fact (ringChar K ≠ 2)] (ι : E →+* ℂ)
    (hq : Fintype.card K % 4 = 1) {y : Kˣ} (hy : y ≠ 1) :
    let v := U *ᵥ quadraticVec y true true true
    ∃ F : WeilSheaf K 2 (puncturedAffineLine K (T y)),
      MovingProfile ι F 2 ∧ Restartable F ∧
      torusL2 (movingTrace ι F - fun x ↦ v x + 1 / Real.sqrt q) ≤ 4 / q ∧
      |torusL2 (movingTrace ι F - v) - 1 / Real.sqrt q| ≤ 4 / q := by
  intro v
  obtain ⟨F, p, u, _, h⟩ := quartic_restart ι hq hy
  refine ⟨F, p, u, h, ?_⟩
  let w := fun x ↦ v x + 1 / Real.sqrt q
  have hw : torusL2 (w - v) = 1 / Real.sqrt q := by
    simp only [torusL2, torusL2Sq, Pi.sub_apply, w, add_sub_cancel_left, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ (by positivity : N ≠ 0),
      one_mul, Real.sqrt_sq (by positivity : 0 ≤ 1 / Real.sqrt q)]
  have he : torusL2 (movingTrace ι F - w) ≤ 4 / q := h
  have hl := torusL2_add_le (w - movingTrace ι F) (movingTrace ι F - v)
  rw [sub_add_sub_cancel, torusL2_sub_comm w (movingTrace ι F), hw] at hl
  have hu := cost_add he hw.le
  exact abs_le.mpr (by constructor <;> linarith)

/-- Three legal gaps can close to the identity up to puncture errors. In
particular an unrestricted trace cancellation assertion would be false. -/
theorem closing_return (hq : Fintype.card K % 4 = 1) :
    let gs : List (List DetLetter) := [[], [.mask true false], []]
    |(U * (evalOpenPath K hq (chainPath gs) * (Q))).trace / N - 1| ≤ 15 / N := by
  let d := DetLetter.mask true false
  let u := DetLetter.confStep
  have s : CollapseSteps 5 [u, u, u, d, u, u, d, u] [] :=
    .step' [] [u, d, u, u, d, u] (.base .conf) rfl rfl <|
    .step' [u, d] [d, u] (.base .conf) rfl rfl <|
    .step' [u] [u] (.base (.mask true false true false)) rfl rfl <|
    .step' [u] [u] .maskOne rfl rfl <|
    .step' [] [] (.base .conf) rfl rfl <| .refl' rfl
  have he := abs_openPathNormTrace_sub_le_of_collapseSteps hq s [] []
  rw [List.nil_append, List.append_nil, List.map_nil, List.nil_append, List.nil_append,
    openPathNormTrace_nil, ← card_units_real hq] at he
  norm_num [openPathNormTrace, chainPath, evalOpenPath, evalOpenLetter, evalDetLetter,
    d, u, Matrix.mul_assoc, openPathNormBound] at he ⊢
  exact he

end Normalizations

end Paley.Arithmetic.AppendixAColumnL2
