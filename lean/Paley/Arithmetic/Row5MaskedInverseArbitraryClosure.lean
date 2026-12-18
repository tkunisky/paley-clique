/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.Row5SalieMaskedHyperbolaClosure

/-!
# Masked inverse permutation pairs

After commuting masks past the reflections, put `t = y / x` and
`u = (1 - y) / (1 - x)`. Off the diagonal, `x = (1 - u) / (t - u)`.
The four character bits `i, j, k, l` give exponents `i, b, j, a, a ^^ b` on
`t, 1 - t, u, 1 - u, t - u`, where `a = l ^^ i` and `b = k ^^ j`.

Unequal bits give the conference kernel. Two false bits leave the diagonal
product, and two true bits leave the product of the two conference moments.
The conference operator picks up a quadratic character under dilation, so
its moment needs a final quadratic mask to recover the entry at one.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

noncomputable section

namespace Paley.Arithmetic.Row5MaskedInverseArbitraryClosurePush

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

open Row5SalieMaskedHyperbolaClosurePush
local notation "U" => confTorusOp K
local notation "χ" => fun x : K => (quadraticChar K x : ℝ)
private theorem invQ (x : K) (hx : x ≠ 0) : quadraticChar K x⁻¹ = quadraticChar K x := by
  exact_mod_cast quadraticChar_inv_real x hx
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

private theorem jmask (hq : Fintype.card K % 4 = 1) (a b : Bool) :
    J * maskMat K a b = maskMat K (xor a b) b * J := by
  rw [Row5RuleAndCenterClosing.permTorusMat_mul_maskMat hq, maskPermB_permRj]

def flipBits (a : Bits) : Bits := (xor a.1 a.2, a.2)

private theorem perm_j (π : Equiv.Perm (Fin 3)) :
    permTorusMat K (π * permRj) = permTorusMat K π * J := by
  ext x y
  rw [mul_permRj_apply]
  simp [permTorusMat, AppendixAS3.pgl2Act_permPGL_mul,
    AppendixAS3.pgl2Act_permPGL_permRj y.ne_zero, Units.val_inv_eq_inv_val]

private theorem j_perm (π : Equiv.Perm (Fin 3)) :
    permTorusMat K (permRj * π) = J * permTorusMat K π := by
  have e := congrArg Matrix.transpose (perm_j (K := K) π⁻¹)
  simpa only [Matrix.transpose_mul, permTorusMat_transpose, mul_inv_rev, inv_inv,
    show permRj⁻¹ = permRj by decide] using e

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

private def extZero (f : Kˣ → ℝ) (x : K) : ℝ :=
  if h : x ≠ 0 then f (Units.mk0 x h) else 0

omit [Fintype K] in
private theorem ext_unit (f : Kˣ → ℝ) (x : Kˣ) : extZero f x = f x := by
  simp [extZero, x.ne_zero]
omit [Fintype K] [DecidableEq K] in
private theorem trans (f : Kˣ → ℝ) :
    (convMat f).transpose = convMat (fun u => f u⁻¹) := by
  ext
  simp

private theorem flipConv (f : Kˣ → ℝ) :
    J * convMat f * J = (convMat f).transpose := by
  ext x y
  rw [mul_permRj_apply, permRj_mul_apply]
  simp [mul_comm]

private theorem reflect (H : Matrix Kˣ Kˣ ℝ) (h : K → K → ℝ)
    (he : ∀ x y : Kˣ, H x y = h x y) (hz : ∀ x, h 0 x = 0) (hz' : ∀ x, h x 0 = 0)
    (x y : Kˣ) : (R * H * R) x y = h (1 - x) (1 - y) := by
  have aux (v : Kˣ) : (R * H) x v = h (1 - x) v := by
    rw [Matrix.mul_apply]
    simp only [AppendixASheaf.permTorusMat_permRr_apply, ite_mul, one_mul, zero_mul, he]
    by_cases hx : 1 - x.val = 0
    · simp [hx, Units.ne_zero, hz]
    let u := Units.mk0 _ hx
    rw [sum_eq_single u
      (fun w _ hw => ite_eq_right fun e : w.val = 1 - x => hw (Units.ext e)) (by simp)]
    exact ite_eq_left rfl
  have hr (w : Kˣ) : R w y = if w.val = 1 - y then 1 else 0 := by
    rw [← Matrix.transpose_apply (R), permTorusMat_transpose,
      show permRr⁻¹ = permRr by decide, AppendixASheaf.permTorusMat_permRr_apply]
  rw [Matrix.mul_apply]
  simp only [hr, mul_ite, mul_one, mul_zero, aux]
  by_cases hy : 1 - y.val = 0
  · simp [hy, Units.ne_zero, hz']
  let u := Units.mk0 _ hy
  rw [sum_eq_single u
    (fun w _ hw => ite_eq_right fun e : w.val = 1 - y => hw (Units.ext e)) (by simp)]
  exact ite_eq_left rfl


open MellinMultConv LegendreSymPower Row5DetRuleAndCenterComplete
private theorem pell (n : ℕ) : pellWeight n ≤ 5 ^ n ∧ pellDegree n ≤ 5 ^ n := by
  induction n using Nat.twoStepInduction with
  | zero => decide
  | one => decide
  | more n h k =>
    rw [pellWeight, pellDegree, pow_succ]
    rw [pow_succ] at k ⊢
    constructor <;> omega

theorem abs_mellin_conf_entry_le (hq : Fintype.card K % 4 = 1) (a b : ℕ) :
    |(mellinOp K hq a b * U) 1 1| ≤ 4 * 5 ^ (a + b) / Real.sqrt q := by
  have : Fact (ringChar K ≠ 2) := ⟨Basic.ringChar_ne_two_of_card_mod_four hq⟩
  obtain ⟨ι⟩ := PadicAlgCl.nonempty_ringHom_complex 2
  have e := abs_mellin_conf_diag ι hq a b [0] ⟨by decide, trivial⟩ (by simp) 1
  have h0 : maskOf K 0 = 1 := Row5RuleAndCenterClosing.maskMat_false_false
  simp only [confWordMat, confLetter, h0, Matrix.one_mul, Matrix.mul_one,
    List.length_singleton, Int.natCast_one] at e
  rw [e]
  refine (Complex.abs_re_le_norm _).trans ((norm_marginal_le_betti_of_lt_one ι a b 1
    ?_).trans (div_le_div_of_nonneg_right ((marginalSpectrum_totalVariation_le ι hq a b 1).trans
      ?_) (by positivity)))
  · intro z hz
    by_cases h : 3 ≤ a + b
    · exact marginalSpectrum_lt_one_unconditional ι hq a b 1 h z hz
    exact marginalSpectrum_lt_one_of_min_le_one ι hq a b 1 (by omega) (by decide) hz
  suffices marginalBettiBound a b 1 ≤ 4 * 5 ^ (a + b) by exact_mod_cast this
  simp only [marginalBettiBound, Int.natAbs_one, pow_add]
  have h1 := Nat.mul_le_mul (pell a).1 (pell b).1
  have h2 := Nat.mul_le_mul (pell a).2 (pell b).1
  have h3 := Nat.mul_le_mul (pell a).1 (pell b).2
  omega

/-- Twisted kernel with the identity removed. -/
def punct (i b : Bool) (f : Kˣ → ℝ) (t : Kˣ) :=
  if t = 1 then 0 else wt i t.val * f t * wt b (1 - t.val)

private def rowTerm (a b j : Bool) (g : Kˣ → ℝ) (t x : Kˣ) :=
  wt a x.val * wt b (1 - x.val) * wt j (1 - t.val * x.val) *
    extZero g ((1 - t.val * x.val) / (1 - x.val))

private theorem rows (f g : Kˣ → ℝ) (i j k l : Bool) :
    (convMat f * (D i * R * D j) * ((convMat g).transpose * (D k * R * D l))).trace =
      ∑ t, wt i t.val * f t * ∑ x, rowTerm (xor l i) k j g t x := by
  let H := D j * (convMat g).transpose * D k
  let h := fun y x : K => wt j y * wt k x * extZero g (y / x)
  have hd (a : Bool) (x : Kˣ) : maskVal K a false x = wt a x.val := by simp [maskVal, wt]
  have he (x y : Kˣ) : H x y = h x y := by
    simp only [H, maskMat, Matrix.mul_diagonal, Matrix.diagonal_mul, hd, h, div_eq_mul_inv,
      ← Units.val_inv_eq_inv_val, ← Units.val_mul, ext_unit, Matrix.transpose_apply, convMat_apply]
    ring
  have e := reflect H h he (by simp [h, extZero]) (by simp [h, extZero])
  have eq : convMat f * (D i * R * D j) * ((convMat g).transpose * (D k * R * D l)) =
      (convMat f * D i) * (R * H * R) * D l := by simp only [H, Matrix.mul_assoc]
  rw [eq, Matrix.trace]
  simp only [mul_sum]
  rw [sum_comm (f := fun t x : Kˣ => wt i t.val * f t * rowTerm (xor l i) k j g t x)]
  refine sum_congr rfl fun x _ => ?_
  rw [Matrix.diag_apply, maskMat, maskMat, Matrix.mul_diagonal, Matrix.mul_apply, sum_mul]
  refine (Fintype.sum_equiv (Equiv.mulRight x) _ _ fun t => ?_).symm
  simp only [Equiv.coe_mulRight, Matrix.mul_diagonal, hd, e, h, convMat_apply,
    mul_inv_cancel_right, Units.val_mul, wt_mul, rowTerm, wt_xor]
  ring

private theorem delta (g : Kˣ → ℝ) (x y : K) (hx : x ≠ 0 ∨ y ≠ 0) :
    extZero g (y / x) = ∑ u : Kˣ, if y = u.val * x then g u else 0 := by
  by_cases e : x = 0
  · simp [e, hx.resolve_left (not_not.mpr e), extZero]
  by_cases d : y = 0
  · simp [d, e, Units.ne_zero, extZero]
  let v := Units.mk0 _ (div_ne_zero d e)
  rw [sum_eq_single v]
  · rw [ite_eq_left ((div_eq_iff e).mp (show y / x = v.val from rfl))]
    exact ext_unit g v
  · intro u _ hu
    exact ite_eq_right fun h => hu (Units.ext ((div_eq_iff e).mpr h).symm)
  simp

private theorem wt_div (a : Bool) (x y : K) (hy : y ≠ 0) :
    wt a (x / y) = wt a x * wt a y := by
  rw [div_eq_mul_inv, wt_mul]
  exact congrArg (wt a x * ·) (wt_inv a (Units.mk0 y hy))

private theorem offRow (hq : Fintype.card K % 4 = 1) (a k j : Bool) (g : Kˣ → ℝ)
    (t : Kˣ) (ht : t ≠ 1) :
    ∑ x, rowTerm a k j g t x =
      wt (xor k j) (1 - t.val) *
        ∑ u, if t = u then 0 else punct j a g u * wt (xor a (xor k j)) (t.val - u.val) := by
  have ht' : t.val ≠ 1 := fun h => ht (Units.ext h)
  have hn (x : Kˣ) : 1 - x.val ≠ 0 ∨ 1 - t.val * x.val ≠ 0 := by
    by_cases h : 1 = x.val
    · simp [← h, sub_ne_zero.mpr ht'.symm]
    exact .inl (sub_ne_zero.mpr h)
  simp only [rowTerm, delta g _ _ (hn _), mul_sum, mul_ite, mul_zero]
  rw [sum_comm]
  refine sum_congr rfl fun u _ => ?_
  have iff (x : Kˣ) : 1 - t.val * x.val = u.val * (1 - x.val) ↔
      1 - u.val = (t.val - u.val) * x.val := by constructor <;> intro e <;> linear_combination e
  simp only [iff]
  by_cases h : t = u
  · subst u
    simp [sub_ne_zero.mpr ht'.symm]
  have hd : t.val - u.val ≠ 0 := sub_ne_zero.mpr fun e => h (Units.ext e)
  by_cases hu : u = 1
  · subst u
    simp [punct, ht, sub_ne_zero.mpr ht', Units.ne_zero]
  have hu' : 1 - u.val ≠ 0 := sub_ne_zero.mpr fun e => hu (Units.ext e.symm)
  let v := Units.mk0 _ (div_ne_zero hu' hd)
  have hv : v.val = (1 - u.val) / (t.val - u.val) := rfl
  have eq (x : Kˣ) : 1 - u.val = (t.val - u.val) * x.val ↔ x = v := by
    rw [mul_comm, ← div_eq_iff hd, ← hv, eq_comm, Units.ext_iff]
  simp only [eq, sum_ite_eq', mem_univ, ite_true, ite_eq_right h, punct, ite_eq_right hu]
  have hx := (iff v).mpr ((eq v).mpr rfl)
  have hy : 1 - v.val = (t.val - 1) / (t.val - u.val) := by rw [hv]; field_simp; ring
  have neg (b : Bool) : wt b (t.val - 1) = wt b (1 - t.val) := by
    rw [← neg_sub, wt, quadraticChar_neg_real hq, ← wt]
  rw [hx, wt_mul, hy, hv]
  have wx (b c : Bool) (z : K) (hz : z ≠ 0) :
      wt (xor b c) z = wt b z * wt c z := wt_xor b c (Units.mk0 z hz)
  simp only [wt_div _ _ _ hd, neg, wx _ _ _ hd, wx _ _ _ (sub_ne_zero.mpr ht'.symm)]
  ring

private theorem oneRow (hq : Fintype.card K % 4 = 1) (a k j : Bool) (g : Kˣ → ℝ) :
    ∑ x, rowTerm a k j g 1 x =
      ((if a || xor k j then 0 else N) - 1) * g 1 := by
  have e (x : Kˣ) : rowTerm a k j g 1 x =
      (maskVal K a (xor k j) x - if x = 1 then (if xor k j then 0 else 1) else 0) * g 1 := by
    by_cases h : x = 1
    · subst x
      simp [rowTerm, extZero, maskVal, wt]
    have hx : 1 - x.val ≠ 0 := sub_ne_zero.mpr fun e => h (Units.ext e.symm)
    have he : extZero g 1 = g 1 := ext_unit g 1
    have hw : wt (xor k j) (1 - x.val) = wt k (1 - x.val) * wt j (1 - x.val) :=
      wt_xor k j (Units.mk0 _ hx)
    have hm : maskVal K a (xor k j) x = wt a x.val * wt (xor k j) (1 - x.val) := rfl
    simp only [rowTerm, Units.val_one, one_mul, div_self hx, he, hm, hw, ite_eq_right h,
      sub_zero, mul_assoc]
  simp only [e, ← sum_mul, sum_sub_distrib, sum_ite_eq', mem_univ, ite_true]
  cases xor k j
  · cases a
    · simp [maskVal]
    simp only [maskVal, ite_true, Bool.false_eq_true, ite_false, mul_one,
      Row5ResidualSingleMellin.sum_units_quadraticChar hq]
    simp
  simp [sum_maskVal_d1 hq]

/-- The indices are the four unshifted mask bits in cyclic order around the reflections.
The second convolution is transposed so both ratios point from the same endpoint. -/
def expansion (f g : Kˣ → ℝ) (i j k l : Bool) : ℝ :=
  let a := xor l i
  let b := xor k j
  ((if a || b then 0 else N) - 1) * (f 1 * g 1) +
    ∑ t, punct i b f t *
      ∑ u, if t = u then 0 else punct j a g u * wt (xor a b) (t.val - u.val)

private theorem expandCore (hq : Fintype.card K % 4 = 1) (f g : Kˣ → ℝ) (i j k l : Bool) :
    (convMat f * (D i * R * D j) * ((convMat g).transpose * (D k * R * D l))).trace =
      expansion f g i j k l := by
  rw [rows, expansion]
  dsimp only
  rw [← sum_ite_eq' univ (1 : Kˣ)
    (fun _ => ((if xor l i || xor k j then 0 else N) - 1) * (f 1 * g 1)) |>.trans
      (ite_eq_left (mem_univ _)), ← sum_add_distrib]
  refine sum_congr rfl fun t _ => ?_
  by_cases h : t = 1
  · subst t
    simp [oneRow hq, punct, wt]
    ring
  rw [offRow hq _ _ _ _ _ h, ite_eq_right h, zero_add, punct, ite_eq_right h]
  ring

theorem trace_masked_reflections (hq : Fintype.card K % 4 = 1)
    (f g : Kˣ → ℝ) (a b c d : Bits) :
    (convMat f * bridge K a permRr b * (convMat g * bridge K c permRr d)).trace =
      expansion f (fun u => g u⁻¹) (xor a.1 b.2) (xor a.2 b.1)
        (xor c.1 d.2) (xor c.2 d.1) := by
  rw [bridgeR_eq hq, bridgeR_eq hq, ← expandCore hq, ← trans, Matrix.transpose_transpose]

private theorem cs {v w : Kˣ → ℝ} {X Y : ℝ} (hx : 0 ≤ X) (hy : 0 ≤ Y)
    (hv : ∑ x, v x ^ 2 ≤ X ^ 2) (hw : ∑ x, w x ^ 2 ≤ Y ^ 2) :
    |∑ x, v x * w x| ≤ X * Y := by
  apply le_of_sq_le_sq _ (mul_nonneg hx hy)
  rw [sq_abs, mul_pow]
  exact (sum_mul_sq_le_sq_mul_sq univ _ _).trans
    (mul_le_mul hv hw (by positivity) (sq_nonneg _))

private theorem energy (hf : Quartet.matOpNormLe (convMat f) M) (i b : Bool) :
    ∑ t, punct i b f t ^ 2 ≤ M ^ 2 := by
  refine le_trans (sum_le_sum fun t _ => ?_) (sum_sq_le_of_matOpNormLe_convMat hf)
  rw [← sq_abs, ← sq_abs (f t)]
  apply pow_le_pow_left₀ (abs_nonneg _)
  unfold punct
  split
  · simp
  rw [mul_right_comm, abs_mul]
  apply mul_le_of_le_one_left (abs_nonneg _)
  have e : wt i t.val * wt b (1 - t.val) = maskVal K i b t := rfl
  rw [e]
  exact Row5ResidualSingleMellin.abs_maskVal_le_one _ _ _

private theorem atOne (hf : Quartet.matOpNormLe (convMat f) M) : |f 1| ≤ M := by
  simpa [convMat_apply] using AppendixAColumnL2.abs_diag_le_of_matOpNormLe hf 1

private theorem small (hf : Quartet.matOpNormLe (convMat f) M) (i : Bool) :
    |∑ t, punct i false f t| ≤ 2 * M := by
  have e (t : Kˣ) : punct i false f t =
      wt i t.val * f t - if t = 1 then f 1 else 0 := by
    by_cases h : t = 1 <;> simp [punct, h, wt]
  simp only [e, sum_sub_distrib, sum_ite_eq', mem_univ, ite_true, two_mul]
  exact (abs_sub _ _).trans (add_le_add
    (abs_sum_le_of_matOpNormLe_convMat (masked_conv_norm i hf)) (atOne hf))

/-- The final character cancels the dilation sign of the conference operator. -/
def moment (i : Bool) (A : Matrix Kˣ Kˣ ℝ) :=
  (D i * A * D i * U * D true).trace / N

private theorem diagU (hq : Fintype.card K % 4 = 1) (f : Kˣ → ℝ) (x : Kˣ) :
    (convMat f * U) x x * χ x.val =
      (Real.sqrt q)⁻¹ * ∑ t : Kˣ, f t * χ (1 - t.val) := by
  rw [Matrix.mul_apply, sum_mul, mul_sum]
  symm
  refine Fintype.sum_equiv (Equiv.mulRight x) _ _ fun t => ?_
  simp only [Equiv.coe_mulRight, convMat_apply, mul_inv_cancel_right,
    AppendixASheaf.confTorusOp_apply hq, Units.val_mul, ← sub_one_mul,
    map_mul, Int.cast_mul]
  have he : χ x.val ^ 2 = 1 := wt_sq true x
  rw [← neg_sub 1 t.val, quadraticChar_neg_real hq]
  linear_combination -(Real.sqrt q)⁻¹ * f t * χ (1 - t.val) * he

theorem moment_eq_entry (hq : Fintype.card K % 4 = 1)
    {A : Matrix Kˣ Kˣ ℝ} (ha : Cov false false A) (i : Bool) :
    moment i A = (D i * A * D i * U) 1 1 := by
  rw [convolution_of_balanced ha, moment, mask_conjugate_conv]
  generalize (fun x : Kˣ => wt i x.val * A 1 x) = v
  have e := diagU hq v 1
  simp only [Units.val_one, map_one, Int.cast_one, mul_one] at e
  rw [e, Matrix.trace]
  simp only [Matrix.diag_apply, maskMat, Matrix.mul_diagonal, maskVal, ite_true,
    Bool.false_eq_true, ite_false, mul_one, diagU hq, sum_const, card_univ, nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ card_units_real_pos.ne'

theorem sum_eq_sqrt_mul_moment (hq : Fintype.card K % 4 = 1) (f : Kˣ → ℝ) (i : Bool) :
    ∑ t, punct i true f t = Real.sqrt q * moment i (convMat f) := by
  have hc : Cov false false (convMat f) := by
    intro x y u
    simp only [convMat, scale, twist, Matrix.of_apply, Bool.false_eq_true, ite_false, one_mul]
    congr 1
    rw [mul_inv, mul_mul_mul_comm, mul_inv_cancel, one_mul]
  rw [moment_eq_entry hq hc, mask_conjugate_conv]
  have e := diagU hq (fun t => wt i t.val * f t) 1
  simp only [Units.val_one, map_one, Int.cast_one, mul_one] at e
  rw [e, mul_inv_cancel_left₀ (by positivity : Real.sqrt q ≠ 0)]
  refine sum_congr rfl fun t _ => ?_
  by_cases h : t = 1
  · simp [h, punct]
  exact ite_eq_right h

private def off (c : Bool) (v w : Kˣ → ℝ) :=
  ∑ t, v t * ∑ u, if t = u then 0 else w u * wt c (t.val - u.val)

private theorem confBound (hq : Fintype.card K % 4 = 1)
    {v w : Kˣ → ℝ} (hm : 0 ≤ M) (hl : 0 ≤ L)
    (hv : ∑ x, v x ^ 2 ≤ M ^ 2) (hw : ∑ x, w x ^ 2 ≤ L ^ 2) :
    |off true v w| ≤ Real.sqrt q * (M * L) := by
  have he : off true v w = Real.sqrt q * ∑ t, v t * (Matrix.mulVec U w) t := by
    rw [off, mul_sum]
    refine sum_congr rfl fun t _ => ?_
    rw [mul_left_comm, Matrix.mulVec, dotProduct, mul_sum _ _ (Real.sqrt q)]
    congr 1
    refine sum_congr rfl fun u _ => ?_
    rw [AppendixASheaf.confTorusOp_apply hq, ← mul_assoc, mul_inv_cancel_left₀
      (by positivity : Real.sqrt q ≠ 0)]
    by_cases h : t = u
    · simp [h]
    rw [ite_eq_right h, mul_comm]
    rfl
  rw [he, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  apply mul_le_mul_of_nonneg_left (cs hm hl hv _) (Real.sqrt_nonneg _)
  have h := (matOpNormLe_confTorusOp hq).2 w
  simpa only [dotProduct, ← sq, one_pow, one_mul] using h.trans
    (mul_le_mul_of_nonneg_left (show w ⬝ᵥ w ≤ L ^ 2 by simpa [dotProduct, sq] using hw)
      (sq_nonneg _))

private theorem facBound {v w : Kˣ → ℝ} (hm : 0 ≤ M) (hl : 0 ≤ L)
    (hv : ∑ x, v x ^ 2 ≤ M ^ 2) (hw : ∑ x, w x ^ 2 ≤ L ^ 2) :
    |off false v w| ≤ |(∑ x, v x) * ∑ x, w x| + M * L := by
  have he : off false v w = (∑ x, v x) * (∑ x, w x) - ∑ x, v x * w x := by
    rw [off, sum_mul, ← sum_sub_distrib]
    refine sum_congr rfl fun t _ => ?_
    rw [← mul_sub]
    congr 1
    have e (u : Kˣ) : (if t = u then 0 else w u * wt false (t.val - u.val)) =
        w u - if t = u then w u else 0 := by split <;> simp [wt]
    simp only [e, sum_sub_distrib, sum_ite_eq, mem_univ, ite_true]
  rw [he]
  exact (abs_sub _ _).trans (add_le_add_right (cs hm hl hv hw) _)

/-- Only equal shifted exponents need extra information. -/
def Control (a b i j : Bool) (A B : Matrix Kˣ Kˣ ℝ) (C : ℝ) : Prop :=
  (a = false → b = false → |A 1 1 * B 1 1| ≤ C / Real.sqrt q) ∧
  (a = true → b = true → |moment i A * moment j B| ≤ C / Real.sqrt q)

private theorem expandBound (hq : Fintype.card K % 4 = 1) {C : ℝ} (hc : 0 ≤ C)
    (hf : Quartet.matOpNormLe (convMat f) M) (hg : Quartet.matOpNormLe (convMat g) L)
    (i j k l : Bool) (h : Control (xor l i) (xor k j) i j (convMat f) (convMat g) C) :
    |expansion f g i j k l| / N ≤ 2 * (5 * (M * L) + C) / Real.sqrt q := by
  let a := xor l i
  let b := xor k j
  have hm := hf.1
  have hl := hg.1
  have hs : 1 ≤ Real.sqrt q := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    linarith [five_le_card hq]
  have hs' : 0 < Real.sqrt q := by positivity
  have hp : M * L ≤ Real.sqrt q * (M * L) := le_mul_of_one_le_left (by positivity) hs
  have hv := energy hf i b
  have hw := energy hg j a
  have hd : |f 1 * g 1| ≤ M * L := by
    rw [abs_mul]
    exact mul_le_mul (atOne hf) (atOne hg) (abs_nonneg _) hm
  have aux : q * (C / Real.sqrt q) = Real.sqrt q * C := by
    rw [← mul_div_assoc, div_eq_iff hs'.ne']
    nlinarith only [congrArg (· * C) (Real.sq_sqrt (by positivity : 0 ≤ q))]
  have hmain : |expansion f g i j k l| ≤ Real.sqrt q * (5 * (M * L) + C) := by
    change |((if a || b then 0 else N) - 1) * (f 1 * g 1) +
      off (xor a b) (punct i b f) (punct j a g)| ≤ _
    change Control a b i j _ _ _ at h
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    have hn : 2 ≤ N := by rw [card_units_real hq]; linarith [five_le_card hq]
    generalize a = x at h hw ⊢
    generalize b = y at h hv ⊢
    cases x <;> cases y
    · have h1 := h.1 rfl rfl
      simp only [convMat_apply, inv_one, one_mul] at h1
      have h2 := mul_le_mul (small hf i) (small hg j) (abs_nonneg _) (by positivity)
      rw [← abs_mul] at h2
      have h3 := (facBound hm hl hv hw).trans (add_le_add_left h2 _)
      have h4 := (mul_le_mul (show N - 1 ≤ q by rw [card_units_real hq]; linarith)
        h1 (abs_nonneg _) (by positivity))
      rw [aux] at h4
      simp only [Bool.or_self, Bool.false_eq_true, ite_false, Bool.xor_self,
        abs_of_nonneg (show 0 ≤ N - 1 by linarith)]
      nlinarith only [h3, h4, hp]
    · simp only [Bool.false_or, ite_true, zero_sub, abs_neg, abs_one, one_mul, Bool.false_xor]
      nlinarith only [hd, hp, confBound hq hm hl hv hw, mul_nonneg hs'.le hc,
        mul_nonneg hm hl]
    · simp only [Bool.true_or, ite_true, zero_sub, abs_neg, abs_one, one_mul, Bool.xor_false]
      nlinarith only [hd, hp, confBound hq hm hl hv hw, mul_nonneg hs'.le hc,
        mul_nonneg hm hl]
    have h3 := facBound hm hl hv hw
    rw [sum_eq_sqrt_mul_moment hq, sum_eq_sqrt_mul_moment hq, mul_mul_mul_comm,
      Real.mul_self_sqrt (by positivity),
      abs_mul q, abs_of_nonneg (by positivity : 0 ≤ q)] at h3
    have h4 := mul_le_mul_of_nonneg_left (h.2 rfl rfl) (by positivity : 0 ≤ q)
    rw [aux] at h4
    simp only [Bool.true_or, ite_true, zero_sub, abs_neg, abs_one, one_mul, Bool.xor_self]
    nlinarith only [h3, h4, hd, hp, mul_nonneg hm hl]
  refine (div_le_div_of_nonneg_right hmain (by positivity)).trans ?_
  rw [mul_comm, mul_div_assoc, mul_comm 2, mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [card_units_real hq]
  exact (sqrt_div_card_sub_one_le hq).trans (div_le_div_of_nonneg_right
    (by norm_num) hs'.le)

def adjust (i : Bool) (a : Bits) := if i then flipBits a else a

private theorem absorbBridge (hq : Fintype.card K % 4 = 1) (i : Bool)
    (A : Matrix Kˣ Kˣ ℝ) (a b : Bits) (π : Mark) :
    A * bridge K a π b = straighten i A * bridge K (adjust i a) (absorb i π) b := by
  cases i
  · rfl
  simp only [straighten, adjust, absorb, ite_true, leftJ hq, ← Matrix.mul_assoc]
  rw [Matrix.mul_assoc A (J) (J), show (J) * J = 1 from permJ_mul_permJ, Matrix.mul_one]
  simp [flipBits]

variable {A B : Matrix Kˣ Kˣ ℝ} {i j : Bool} {π σ : Mark} {C : ℝ}

private theorem straight (hq : Fintype.card K % 4 = 1)
    (ha : Cov i false A) (hop : Quartet.matOpNormLe A M) :
    Cov false false (straighten i A) ∧ Quartet.matOpNormLe (straighten i A) M := by
  cases i
  · exact ⟨ha, hop⟩
  have hj : Cov true false (J) := cov_letter hq (s := .det (.perm permRj)) (.inr rfl)
  have hb := Quartet.matOpNormLe_mul hop (matOpNormLe_permTorusMat' permRj)
  rw [mul_one] at hb
  exact ⟨ha.mul hj, hb⟩

def oriented (r s : Bool) : Mark :=
  if s then absorb r permRr * permRj else absorb r permRr

def turn (r : Bool) (A : Matrix Kˣ Kˣ ℝ) := if r then A.transpose else A

private theorem turnNorm (r : Bool) (ha : Quartet.matOpNormLe A M) :
    Quartet.matOpNormLe (turn r A) M := by
  cases r
  · exact ha
  exact matOpNormLe_transpose ha

private theorem turnCov (r : Bool) (ha : Cov false false A) : Cov false false (turn r A) := by
  cases r
  · exact ha
  intro x y u
  exact ha y x u

private theorem orientTrace (hq : Fintype.card K % 4 = 1) (ha : Cov false false A)
    (hb : Cov false false B) (r s : Bool) (a b c d : Bits) :
    (A * bridge K a (oriented r s) b * (B * bridge K c (oriented s r) d)).trace =
      (turn r A * bridge K (adjust r a) permRr (adjust s b) *
        (turn s B * bridge K (adjust s c) permRr (adjust r d))).trace := by
  rw [convolution_of_balanced ha, convolution_of_balanced hb]
  cases r <;> cases s
  · rfl
  · simp only [oriented, absorb, adjust, turn, Bool.false_eq_true, ite_false, ite_true,
      rightJ hq, leftJ hq, ← flipConv, Matrix.mul_assoc]
  all_goals
    simp only [oriented, absorb, adjust, turn, Bool.false_eq_true, ite_false, ite_true,
      rightJ hq, leftJ hq, ← flipConv, Matrix.mul_assoc]
    rw [Matrix.trace_mul_comm (J)]
    simp only [Matrix.mul_assoc]

/-- After absorbing inversion parities, write the first moving permutation as
`J^r R J^s`. The second kernel runs backwards in the ratio coordinates. -/
def InverseControl (i j : Bool) (π : Mark) (a b c d : Bits)
    (A B : Matrix Kˣ Kˣ ℝ) (C : ℝ) : Prop :=
  ∀ r s, absorb i π = oriented r s →
    let x := adjust r (adjust i a)
    let y := adjust s b
    let z := adjust s (adjust j c)
    let w := adjust r d
    let I := xor x.1 y.2
    let J' := xor x.2 y.1
    let k := xor z.1 w.2
    let l := xor z.2 w.1
    Control (xor l I) (xor k J') I J' (turn r (straighten i A))
      (turn s (straighten j B)).transpose C

theorem abs_trace_masked_inverse_pair (hq : Fintype.card K % 4 = 1)
    (ha : Cov i false A) (hop : Quartet.matOpNormLe A M)
    (hb : Cov j false B) (hn : Quartet.matOpNormLe B L)
    (hp : IsInverseMovingPair (absorb i π) (absorb j σ))
    (a b c d : Bits) (hc : 0 ≤ C) (h : InverseControl i j π a b c d A B C) :
    |(A * bridge K a π b * (B * bridge K c σ d)).trace| / N ≤
      2 * (5 * (M * L) + C) / Real.sqrt q := by
  obtain ⟨xa, ya⟩ := straight hq ha hop
  obtain ⟨xb, yb⟩ := straight hq hb hn
  have rep : ∀ p q' : Mark, IsInverseMovingPair p q' →
      ∃ r s, p = oriented r s ∧ q' = oriented s r := by
    unfold IsInverseMovingPair Moving oriented Row5ArbitraryDegreeMobiusClosurePush.absorb
    decide
  obtain ⟨r, s, er, es⟩ := rep _ _ hp
  specialize h r s er
  dsimp only at h
  rw [absorbBridge hq i, absorbBridge hq j B, er, es, orientTrace hq xa xb,
    bridgeR_eq hq, bridgeR_eq hq]
  have va := turnNorm r ya
  have vb := matOpNormLe_transpose (turnNorm s yb)
  have ea := convolution_of_balanced (turnCov r xa)
  have eb := convolution_of_balanced (turnCov true (turnCov s xb))
  simp only [turn, ite_true] at eb
  have eb' : (turn s (straighten j B)).transpose =
      convMat (fun t => (turn s (straighten j B)).transpose 1 t) := eb
  rw [ea] at va h ⊢
  rw [eb'] at vb h
  rw [← Matrix.transpose_transpose (turn s (straighten j B)), eb']
  rw [expandCore hq]
  exact expandBound hq hc va vb _ _ _ _ h

private theorem momentNorm (hq : Fintype.card K % 4 = 1)
    (ha : Cov false false A) (hn : Quartet.matOpNormLe A M) (b : Bool) :
    |moment b A| ≤ M := by
  rw [moment_eq_entry hq ha]
  have h := matOpNormLe_maskMat K b false
  have e := Quartet.matOpNormLe_mul (Quartet.matOpNormLe_mul
    (Quartet.matOpNormLe_mul h hn) h) (matOpNormLe_confTorusOp hq)
  simpa using AppendixAColumnL2.abs_diag_le_of_matOpNormLe e 1

private theorem mellinCov (hq : Fintype.card K % 4 = 1) (a b : ℕ) :
    Cov false false (mellinOp K hq a b) := by
  rw [mellinOp_eq_convMat_mellinKernel]
  intro x y u
  simp only [convMat, scale, twist, Matrix.of_apply, Bool.false_eq_true, ite_false, one_mul]
  congr 1
  rw [mul_inv, mul_mul_mul_comm, mul_inv_cancel, one_mul]

private theorem fixed (hq : Fintype.card K % 4 = 1) (a b : ℕ)
    (hb : Cov j false (mellinOp K hq a b)) (s : Bool) :
    (turn s (straighten j (mellinOp K hq a b))).transpose = mellinOp K hq a b := by
  have h : straighten j (mellinOp K hq a b) = mellinOp K hq a b := by
    rw [convolution_of_balanced (straight hq hb (matOpNormLe_mellinOp_uncond hq a b)).1]
    cases j
    · exact (convolution_of_balanced (mellinCov hq a b)).symm
    have e (t : Kˣ) : straighten true (mellinOp K hq a b) 1 t = mellinOp K hq a b 1 t := by
      rw [straighten, ite_eq_left rfl, mul_permRj_apply]
      have hh := mellinCov hq a b t 1 t⁻¹
      simp only [scale, twist, Bool.false_eq_true, ite_false, inv_mul_cancel, mul_one,
        one_mul] at hh
      rw [hh, ← Matrix.transpose_apply (mellinOp K hq a b), mellinOp_transpose hq]
    simp only [e]
    exact (convolution_of_balanced (mellinCov hq a b)).symm
  rw [h]
  cases s <;> simp [turn, mellinOp_transpose hq]

theorem mellinControl (hq : Fintype.card K % 4 = 1)
    (ha : Cov false false A) (hn : Quartet.matOpNormLe A M)
    (m n : ℕ) (hp : 0 < m + n) (a b u v : Bool) :
    Control a b u v A (mellinOp K hq m n) (M * (10000 * 5 ^ (m + n))) := by
  have hb := mellinCov hq m n
  simp only [Control, mul_div_assoc M]
  constructor
  · intro _ _
    rw [abs_mul]
    refine mul_le_mul (AppendixAColumnL2.abs_diag_le_of_matOpNormLe hn 1) ?_
      (abs_nonneg _) hn.1
    have e := abs_openPathNormTrace_positive_mellin hq m n hp
    simp only [openPathNormTrace, evalOpenPath, evalOpenLetter, Matrix.mul_one] at e
    rw [convolution_of_balanced hb] at e
    rw [← convMat_apply_one_eq_normTrace] at e
    exact e
  intro _ _
  rw [abs_mul]
  refine mul_le_mul (momentNorm hq ha hn u) ?_ (abs_nonneg _) hn.1
  rw [moment_eq_entry hq hb]
  refine le_trans (b := 4 * 5 ^ (m + n) / Real.sqrt q) ?_
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num)
      (by positivity)) (by positivity))
  cases v
  · simpa [Row5RuleAndCenterClosing.maskMat_false_false] using abs_mellin_conf_entry_le hq m n
  rw [d0_mellinOp_d0 hq, add_comm m n]
  exact abs_mellin_conf_entry_le hq n m

open Row5MaskedMobiusBlocksClosurePush

private theorem evalFlank (hq : Fintype.card K % 4 = 1) (a b : Bits) (π : Option Mark) :
    evalOpenPath K hq (maskedFlank a π b) = bridge K a (π.getD 1) b := by
  have em (j k : Bool) : evalOpenPath K hq (optMask j k) = maskMat K j k := by
    cases j <;> cases k <;> simp [optMask, evalOpenPath, evalOpenLetter, evalDetLetter,
      Row5RuleAndCenterClosing.maskMat_false_false]
  have ev : evalOpenPath K hq (flank π) = permTorusMat K (π.getD 1) := by
    cases π <;> simp [flank, evalOpenPath, evalOpenLetter, evalDetLetter,
      Row5PunctureAndRuleCombinatorics.permTorusMat_one]
  simp only [maskedFlank, evalOpenPath_append, em, ev, bridge]

/-- Rotation lets either block be the positive Mellin singleton in the inverse case.
The non-inverse case allows two arbitrary balanced paths. -/
def IsAllMaskedTwoPermCut := RotClosure fun w =>
  ∃ (p r : OpenPath) (i j : Bool) (π σ : Option Mark) (a b c d : Bits),
    w = p ++ maskedFlank a π b ++ (r ++ maskedFlank c σ d) ∧
    Row5ArbitraryDegreeMobiusClosurePush.Balanced i p ∧
    Row5ArbitraryDegreeMobiusClosurePush.Balanced j r ∧
    (Moving (π.getD 1) ∨ Moving (σ.getD 1)) ∧
    (absorb i (π.getD 1) * absorb j (σ.getD 1) = 1 → PositiveSingleton r)

def IsPostWave60IResidualMellinOnlyPath (w : OpenPath) : Prop :=
  IsPostWave59IResidualMellinOnlyPath w ∧ ¬ IsAllMaskedTwoPermCut w

private theorem combined (hq : Fintype.card K % 4 = 1)
    (ha : Cov i false A) (hn : Quartet.matOpNormLe A M)
    (r : OpenPath) (hb : Cov j false (evalOpenPath K hq r))
    (a b c d : Bits) (hm : Moving π ∨ Moving σ)
    (hp : absorb i π * absorb j σ = 1 → PositiveSingleton r) :
    |(A * bridge K a π b * (evalOpenPath K hq r * bridge K c σ d)).trace| / N ≤
      20010 * (M * 64 ^ wordComplexity r) / Real.sqrt q := by
  have hr := matOpNormLe_evalOpenPath_uncond hq r
  obtain ⟨h0, h1⟩ := openPathNormBound_le r
  have h2 := mul_le_mul_of_nonneg_left h1 hn.1
  have hm' := hn.1
  by_cases he : absorb i π * absorb j σ = 1
  · have mov : IsInverseMovingPair (absorb i π) (absorb j σ) := by
      refine ⟨?_, he⟩
      have aux : ∀ (u : Bool) (x : Mark), Moving x → Moving (absorb u x) := by
        unfold Moving Row5ArbitraryDegreeMobiusClosurePush.absorb
        decide
      have inv : ∀ x y : Mark, x * y = 1 → Moving y → Moving x := by
        unfold Moving
        decide
      exact hm.elim (aux i π) (fun h => inv _ _ he (aux j σ h))
    obtain ⟨m, n, hmn, er⟩ := hp he
    have h3 : (5 : ℝ) ^ (m + n) ≤ 64 ^ wordComplexity r := by
      refine (pow_le_pow_left₀ (by norm_num) (show (5 : ℝ) ≤ 64 by norm_num) _).trans ?_
      apply pow_le_pow_right₀ (by norm_num)
      rw [er]
      simp only [wordComplexity_cons, wordComplexity_nil, OpenLetter.complexity]
      split_ifs <;> omega
    refine (abs_trace_masked_inverse_pair hq ha hn hb hr mov a b c d
      (C := M * (10000 * 5 ^ (m + n))) (by positivity) ?_).trans ?_
    · intro x y _
      dsimp only
      have hs := straight hq ha hn
      rw [er] at hb ⊢
      simp only [evalOpenPath, evalOpenLetter, Matrix.mul_one] at hb ⊢
      rw [fixed hq m n hb y]
      exact mellinControl hq (turnCov x hs.1) (turnNorm x hs.2) m n hmn _ _ _ _
    apply div_le_div_of_nonneg_right _ (by positivity)
    nlinarith only [h2, mul_le_mul_of_nonneg_left h3 hn.1]
  refine (abs_trace_masked_two_perm_noninverse hq ha hn hb hr hm he).trans ?_
  apply div_le_div_of_nonneg_right _ (by positivity)
  nlinarith only [h2, mul_nonneg hm' h0]

theorem openWordCancellationOn_allMaskedTwoPermCut :
    OpenWordCancellationOn IsAllMaskedTwoPermCut := by
  apply openWordCancellationOn_rotClosure
  refine ⟨20010, 64, by norm_num, by norm_num, ?_⟩
  rintro w ⟨p, r, i, j, π, σ, a, b, c, d, rfl, hp, hr, hm, he⟩ K _ _ _ hq _
  rw [openPathNormTrace, abs_div, abs_of_pos card_units_real_pos, evalOpenPath_append,
    evalOpenPath_append, evalOpenPath_append, evalFlank, evalFlank]
  refine (combined hq (hp K hq) (matOpNormLe_evalOpenPath_uncond hq p)
    r (hr K hq) a b c d hm he).trans ?_
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine (mul_le_mul_of_nonneg_right (openPathNormBound_le p).2 (by positivity)).trans ?_
  rw [← pow_add]
  simp only [wordComplexity_append]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

def maskedInversePath : OpenPath :=
  [.mellin 2 0, .det (.mask false true), .det (.perm permRr),
    .mellin 2 0, .det (.mask false true), .det (.perm permRr)]

theorem maskedInversePath_closed : IsAllMaskedTwoPermCut maskedInversePath := by
  have hb : Row5ArbitraryDegreeMobiusClosurePush.Balanced false [.mellin 2 0] := by
    intro K _ _ _ hq
    simpa [evalOpenPath, evalOpenLetter] using mellinCov hq 2 0
  exact RotClosure.self ⟨[.mellin 2 0], [.mellin 2 0], false, false, some permRr,
    some permRr, (false, true), blank, (false, true), blank, rfl, hb, hb,
    .inl ⟨by decide, by decide⟩, fun _ => ⟨2, 0, by decide, rfl⟩⟩

theorem maskedInversePath_removed : ¬ IsPostWave60IResidualMellinOnlyPath maskedInversePath :=
  fun h => h.2 maskedInversePath_closed

theorem openWordCancellation_maskedInversePath :
    OpenWordCancellationOn (fun w => w = maskedInversePath) :=
  openWordCancellationOn_allMaskedTwoPermCut.mono fun _ e => e.symm ▸ maskedInversePath_closed

theorem postWave59WitnessPath_survives_60I :
    IsMellinOnlyPath postWave59WitnessPath ∧ AdmissibleOpenPath postWave59WitnessPath ∧
      IsPostWave60IResidualMellinOnlyPath postWave59WitnessPath := by
  obtain ⟨hm, ha, hw⟩ := postWave59WitnessPath_survives_59I
  refine ⟨hm, ha, hw, ?_⟩
  rintro ⟨x, y, e, p, r, i, j, π, σ, a, b, c, d, eq, hp, hr, mov, pair⟩
  have no (u v : Bool) : OpenLetter.det (.mask u v) ∉
      p ++ maskedFlank a π b ++ (r ++ maskedFlank c σ d) := by
    rw [← eq, List.mem_append, or_comm, ← List.mem_append, ← e]
    simp [postWave59WitnessPath]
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

theorem cliqueBound_c68634297_of_marginal_and_postWave60IResidual
    (hmarg : Mellin.MellinMarginalStmt)
    (hres : OpenWordCancellationOn IsPostWave60IResidualMellinOnlyPath) :
    paleyCliqueConst ≤ ((Real.sqrt (4 * (35330 / 100000 : ℝ) / 3) : ℝ) : EReal) ∧
      Real.sqrt (4 * (35330 / 100000 : ℝ) / 3) < (68634297 / 100000000 : ℝ) := by
  apply cliqueBound_c68634297_of_marginal_and_postWave59IResidual hmarg
  refine (openWordCancellationOn_or openWordCancellationOn_allMaskedTwoPermCut
    hres).mono fun w hw => ?_
  by_cases h : IsAllMaskedTwoPermCut w
  · exact .inl h
  exact .inr ⟨hw, h⟩

theorem cliqueBound_c68634297_of_marginal_and_postWave60IResidual_decimal
    (hmarg : Mellin.MellinMarginalStmt)
    (hres : OpenWordCancellationOn IsPostWave60IResidualMellinOnlyPath) :
    paleyCliqueConst ≤ ((Real.sqrt (4 * (0.35330 : ℝ) / 3) : ℝ) : EReal) ∧
      Real.sqrt (4 * (0.35330 : ℝ) / 3) < 0.68634297 :=
  frozen_decimal_iff.mpr
    (cliqueBound_c68634297_of_marginal_and_postWave60IResidual hmarg hres)

end Paley.Arithmetic.Row5MaskedInverseArbitraryClosurePush
