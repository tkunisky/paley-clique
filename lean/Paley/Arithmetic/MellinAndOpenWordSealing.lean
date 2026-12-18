/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.MellinHigherDegree
public import Paley.Arithmetic.Toolkit.L2ErrorAndLisseness
public import Paley.Arithmetic.Toolkit.S3AndMCChiStep
public import Paley.Arithmetic.NecklaceSealingComplete
public import Paley.Arithmetic.TwistedNonRetainedClosing
public import Paley.FreeProb.Rows6To23FiniteFieldBridges
import all Paley.Arithmetic.MellinHigherDegree
import all Paley.Arithmetic.MellinSealing
import all Paley.Arithmetic.MellinMixedGeneral
import all Paley.Arithmetic.MellinMixedMiddle
import all Paley.Arithmetic.MellinPhaseAndMixed
import all Paley.Arithmetic.MellinMultConv
import all Paley.Arithmetic.MellinRankBound

/-!
# Cubic Mellin moments and open words with one Mellin insertion

On the projective line the trace of three triangle matrices is proportional
to the triangle sign of their anchors. Pair two fixed anchors with the signed
Legendre kernel to find the proportionality constant. This gives an exact
formula for the third moment, including the two deleted rows and columns.
The power sums give a uniform bound of four on the spectral excess on
both unphased cubic axes.

If the mixed cubic has a unit root, all five tests of total degree four
have the same peripheral spectrum. See `fourth_spectrum_of_cubicIndex_ne_zero`.
The reduction `remainingMixedHigh_of_fourth_test` uses this restriction.
For the weight problem `marginalSpectrum_large_root` locates each possible
exception above the middle degree in an actual convolution.

For one Mellin insertion, `abs_openPathNormTrace_single_mellin` treats every
cyclic deterministic gap with conference labels in {0, 2} in degrees one
and two, and arbitrary degrees for a nontrivial permutation or residual mask.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

noncomputable section

open AlgebraicGeometry

namespace Paley.Arithmetic.MellinMultConv

open Paley.Spectral LegendreSymPower MellinSheaf FiniteField Filter Topology

variable {K : Type} [Field K] [Fintype K]
local notation "q" => Fintype.card K
local notation "E" => PadicAlgCl 2
local notation "χ" => MulChar.ringHomComp (quadraticChar K) (Int.castRingHom ℂ)

section Triangle

variable [DecidableEq K] (hq : Fintype.card K % 4 = 1)
include hq

private def edge (hq : q % 4 = 1) (x y : Option K) : ℂ := projConferenceMatrix K hq x y

private def tri (hq : q % 4 = 1) (a x y : Option K) : ℂ := edge hq a x * edge hq x y * edge hq y a

local notation "C" => edge hq
local notation "G" => tri hq
local notation "O" => (some (0 : K))
local notation "I₀" => (none : Option K)

private lemma edge_comm (x y : Option K) : C x y = C y x := by
  unfold edge
  rw [Basic.projConferenceMatrix_symm hq x y]

private lemma edge_diag (x : Option K) : C x x = 0 := by
  simp [edge, Basic.projConferenceMatrix_diag]

private lemma edge_sq {x y : Option K} (h : x ≠ y) : C x y ^ 2 = 1 := by
  unfold edge
  exact_mod_cast Basic.projConferenceMatrix_sq_eq_one_of_ne hq h

private lemma edge_finite (x y : K) : C (some x) (some y) = χ (x - y) := by
  rw [edge, Basic.projConferenceMatrix_some_some]
  rfl

private lemma edge_inf (x : K) : C none (some x) = 1 := by
  rw [edge, Basic.projConferenceMatrix_none_some, Int.cast_one]

private lemma edge_inf' (x : K) : C (some x) none = 1 := by
  rw [edge_comm, edge_inf]

private lemma tri_symm (a x y : Option K) : G a x y = G a y x := by
  unfold tri
  rw [edge_comm hq a x, edge_comm hq x y, edge_comm hq y a]
  ring

private lemma tri_rot (a x y : Option K) : G a x y = G x y a := by
  unfold tri
  ring

private lemma edge_orth {x y : Option K} (h : x ≠ y) :
    ∑ z, C x z * C z y = 0 := by
  have ht := congrFun (congrFun (Basic.projConferenceMatrix_mul_self hq) x) y
  simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, ite_eq_right h, smul_zero] at ht
  unfold edge
  exact_mod_cast ht

private lemma tri_sum (a b : Option K) : ∑ x, G a x b = 0 := by
  by_cases h : a = b
  · subst b
    simp [tri, edge_diag]
  rw [show (∑ x, G a x b) = (∑ x, C a x * C x b) * C b a by rw [Finset.sum_mul]; rfl,
    edge_orth hq h, zero_mul]

private def cycleSum {α : Type} [Fintype α] (A B D : α → α → ℂ) : ℂ :=
  ∑ x, ∑ y, ∑ z, A x y * B y z * D z x

omit hq in
private lemma cycle_rot {α : Type} [Fintype α] (A B D : α → α → ℂ) :
    cycleSum A B D = cycleSum B D A := by
  unfold cycleSum
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma tri_square {x z : Option K} (h : x ≠ z) (a : Option K) :
    ∑ y, G a x y * G a y z = -(C a x ^ 2 * C a z ^ 2) := by
  have he (y : Option K) :
      G a x y * G a y z = C a x * C a z * (C x y * C y z) -
        if y = a then C a x ^ 2 * C a z ^ 2 else 0 := by
    unfold tri
    rw [edge_comm hq y a, edge_comm hq z a]
    by_cases hy : y = a
    · subst y
      rw [edge_diag, edge_comm hq x a, ite_eq_left rfl]
      ring
    rw [ite_eq_right hy]
    linear_combination C a x * C a z * C x y * C y z * edge_sq hq (Ne.symm hy)
  simp_rw [he]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, edge_orth hq h]
  simp

private lemma cycle_repeat (a b : Option K) : cycleSum (G a) (G a) (G b) = 0 := by
  have h (x z : Option K) :
      ∑ y, G a x y * G a y z * G b z x =
        -(G b z x) + (if x = a then G b z a else 0) + if z = a then G b a x else 0 := by
    by_cases he : x = z
    · subst z
      by_cases ha : x = a
      · subst x
        simp [tri, edge_diag]
      simp [ha, tri, edge_diag]
    rw [← Finset.sum_mul, tri_square hq he]
    by_cases hx : x = a
    · subst x
      simp [edge_diag, Ne.symm he]
    by_cases hz : z = a
    · subst z
      simp [edge_diag, hx]
    simp [hx, hz, edge_sq hq (Ne.symm hx), edge_sq hq (Ne.symm hz)]
  have hs : ∑ z, G b a z = 0 := by
    simp_rw [tri_symm hq b a]
    exact tri_sum hq b a
  unfold cycleSum
  conv_lhs =>
    arg 2
    ext x
    rw [Finset.sum_comm]
  simp_rw [h, Finset.sum_add_distrib, Finset.sum_neg_distrib, tri_sum, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Finset.sum_const_zero, neg_zero, zero_add]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, tri_sum, hs, add_zero]

private def coeff : ℂ := cycleSum (G I₀) (G O) (G (some 1))

private lemma cycle_tri (a b c : Option K) :
    cycleSum (G a) (G b) (G c) = coeff hq * G a b c := by
  by_cases hab : a = b
  · subst b
    rw [cycle_repeat]
    simp [tri, edge_diag]
  by_cases hac : a = c
  · subst c
    rw [← cycle_rot, cycle_repeat]
    simp [tri, edge_diag]
  by_cases hbc : b = c
  · subst c
    rw [cycle_rot, cycle_repeat]
    simp [tri, edge_diag]
  obtain ⟨g, hg⟩ := Matrix.ProjGenLinGroup.mk_surjective (tripleChart hab hac hbc)
  let e := Equiv.ofBijective _ (pgl2Act_bijective (Matrix.ProjGenLinGroup.mk g))
  let d : ℂ := quadraticChar K (g : Matrix (Fin 2) (Fin 2) K).det
  have hd : d ^ 2 = 1 := by
    unfold d
    exact_mod_cast quadraticChar_sq_one (Matrix.GeneralLinearGroup.det_ne_zero g)
  have ht (x y z : Option K) : G (e x) (e y) (e z) = d * G x y z := by
    unfold tri edge d
    exact_mod_cast projConferenceMatrix_triangle_switching hq g x y z
  have ha : e a = none ∧ e b = O ∧ e c = some 1 := by
    unfold e
    simp only [Equiv.ofBijective_apply, hg]
    exact tripleChart_spec hab hac hbc
  have hs := ht a b c
  rw [ha.1, ha.2.1, ha.2.2, tri, edge_inf, edge_inf', edge_finite, chi_sub hq,
    sub_zero, map_one, one_mul, mul_one] at hs
  have hc : coeff hq = d ^ 3 * cycleSum (G a) (G b) (G c) := by
    unfold coeff
    rw [← ha.1, ← ha.2.1, ← ha.2.2]
    simp only [cycleSum, Finset.mul_sum]
    symm
    refine Fintype.sum_equiv e _ _ fun x ↦ Fintype.sum_equiv e _ _ fun y ↦
      Fintype.sum_equiv e _ _ fun z ↦ ?_
    rw [ht, ht, ht]
    ring
  rw [hc, pow_succ, hd, one_mul, mul_right_comm, ← hs, one_mul]

private def pairKernel (x y : Option K) : ℂ :=
  ∑ t, G I₀ O t * G t x y

local notation "W" => pairKernel hq
local notation "u" x:max => (some (Units.val (x : Kˣ)))

private lemma pair_symm (x y : Option K) : W x y = W y x := by
  unfold pairKernel
  simp_rw [tri_symm hq _ x y]

private lemma pair_diag (x : Option K) : W x x = 0 := by
  simp [pairKernel, tri, edge_diag]

private lemma pair_expand (x y : Option K) :
    W x y = C x y * ∑ z : K, χ z * C (some z) x * C (some z) y := by
  rw [pairKernel, Fintype.sum_option, show G I₀ O I₀ = 0 by simp [tri, edge_diag],
    zero_mul, zero_add, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [tri, tri, edge_inf, edge_inf', edge_finite, chi_sub hq, sub_zero, edge_comm hq y]
  ring

private lemma pair_inf (x : Kˣ) : W I₀ (u x) = -1 := by
  rw [pair_expand, edge_inf, one_mul]
  simp only [edge_inf', mul_one, edge_finite]
  have h := Basic.sum_quadraticChar_mul_sub hq (Ne.symm x.ne_zero)
  simp_rw [Basic.quadraticChar_sub_comm hq 0, sub_zero] at h
  simp only [MulChar.ringHomComp_apply, eq_intCast]
  exact_mod_cast h

private lemma pair_zero (x : Kˣ) : W O (u x) = -1 := by
  rw [pair_expand, edge_finite, chi_sub hq, sub_zero]
  simp only [edge_finite, sub_zero, ← sq]
  have he : ∑ z, χ (z - x.val) = 0 := by
    refine ((Equiv.subRight x.val).sum_comp χ).trans ?_
    simp only [MulChar.ringHomComp_apply, eq_intCast, ← Int.cast_sum,
      quadraticChar_sum_zero (Basic.ringChar_ne_two_of_card_mod_four hq), Int.cast_zero]
  have hh (z : K) : χ z ^ 2 * χ (z - x.val) =
      χ (z - x.val) - if z = 0 then χ x.val else 0 := by
    by_cases hz : z = 0
    · subst z
      rw [chi_sub hq, sub_zero]
      simp
    rw [ite_eq_right hz, sub_zero, ← map_pow]
    simp [quadraticChar_sq_one' hz]
  simp_rw [hh]
  rw [Finset.sum_sub_distrib, he, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _),
    zero_sub, mul_neg, ← sq, chi_unit_sq]

private lemma pair_corner : W I₀ O = (Fintype.card Kˣ : ℂ) := by
  rw [pair_expand, edge_inf, one_mul]
  simp only [edge_inf', edge_finite, sub_zero, mul_one, ← sq]
  rw [← sum_units_eq (fun x : K ↦ χ x ^ 2) (by simp)]
  simp only [chi_unit_sq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]

omit hq in
private lemma sum_chart (f : Option K → ℂ) :
    ∑ x, f x = f none + (f O + ∑ x : Kˣ, f (u x)) := by
  rw [Fintype.sum_option, AppendixAS3.sum_eq_zero_add_sum_units]

private lemma tri_char (t : Kˣ) : G I₀ O (u t) = χ t.val := by
  rw [tri, edge_inf, edge_inf', edge_finite, chi_sub hq, sub_zero, one_mul, mul_one]

private lemma cycle_linear (A B : Option K → Option K → ℂ) :
    cycleSum A B W = ∑ t, G I₀ O t * cycleSum A B (G t) := by
  simp only [cycleSum, pairKernel, Finset.mul_sum]
  rw [Finset.sum_comm (f := fun t x ↦ ∑ y, ∑ z, G I₀ O t * (A x y * B y z * G t z x))]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma cycle_pair (a b : Option K) :
    cycleSum (G a) (G b) W = coeff hq * W a b := by
  rw [cycle_linear, pairKernel, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [cycle_tri, tri_rot hq t a b]
  ring

private lemma cycle_cube :
    cycleSum W W W = coeff hq * ∑ x, ∑ y, G I₀ O x * G I₀ O y * W x y := by
  rw [cycle_linear, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [cycle_rot, cycle_linear, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [cycle_rot, cycle_pair]
  ring

private def legSum (x y : Option K) : ℂ :=
  ∑ z : K, χ z * C (some z) x * C (some z) y

private lemma legSum_mul (y t : Kˣ) :
    legSum hq (u (t * y)) (u y) = χ y.val * cubic t.val := by
  simp only [legSum, edge_finite, cubic, Finset.mul_sum, Units.val_mul]
  symm
  refine Fintype.sum_equiv (Equiv.mulRight₀ y.val y.ne_zero) _ _ fun z ↦ ?_
  rw [Equiv.mulRight₀_apply, ← sub_mul, show z * y.val - y.val = (z - 1) * y.val by ring]
  simp only [map_mul]
  linear_combination -(χ z * χ (z - 1) * χ (z - t.val) * χ y.val) * chi_unit_sq y

private def valK (x : Kˣ) : ℂ := χ (1 - x.val) * cubic x.val

private lemma pair_mul (y t : Kˣ) : W (u (t * y)) (u y) = valK t := by
  rw [pair_expand, ← legSum, legSum_mul, edge_finite, chi_sub hq, Units.val_mul,
    show y.val - t.val * y.val = (1 - t.val) * y.val by ring, map_mul, valK]
  linear_combination χ (1 - t.val) * cubic t.val * chi_unit_sq y

private lemma pair_units (x y : Kˣ) : W (u x) (u y) = valK (x * y⁻¹) := by
  simpa only [inv_mul_cancel_right] using pair_mul hq y (x * y⁻¹)

private def bridge (x y : Option K) : ℂ := ∑ z, G I₀ x z * G O z y

private lemma bridge_expand (x y : Option K) :
    bridge hq x y = C I₀ x * C y O * legSum hq x y := by
  rw [bridge, Fintype.sum_option, show G I₀ x I₀ = 0 by simp [tri, edge_diag],
    zero_mul, zero_add, legSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [tri, tri, edge_inf', edge_finite, chi_sub hq, sub_zero, edge_comm hq x]
  ring

private lemma bridge_zero (y : K) : bridge hq O (some y) = W O (some y) := by
  rw [bridge_expand, edge_inf, one_mul, pair_expand, edge_comm hq (some y)]
  rfl

private lemma bridge_inf (x : K) : bridge hq (some x) I₀ = W (some x) I₀ := by
  rw [bridge_expand, edge_inf, edge_inf, one_mul, pair_expand, edge_inf']
  rfl

private lemma bridge_row (y : Kˣ) :
    ∑ x : Kˣ, bridge hq (u x) (u y) * W (u x) (u y) =
      ∑ t : Kˣ, χ (1 - t.val) * cubic t.val ^ 2 := by
  symm
  refine Fintype.sum_equiv (Equiv.mulRight y) _ _ fun t ↦ ?_
  rw [show (Equiv.mulRight y) t = t * y from rfl, bridge_expand, edge_inf,
    edge_finite, sub_zero, one_mul,
    legSum_mul, pair_mul, valK]
  linear_combination -(χ (1 - t.val) * cubic t.val ^ 2) * chi_unit_sq y

private lemma coeff_formula :
    coeff hq = (∑ t : Kˣ, χ (1 - t.val) * cubic t.val ^ 2) + q + 1 := by
  let s := ∑ t : Kˣ, χ (1 - t.val) * cubic t.val ^ 2
  have he : (∑ y, ∑ x, bridge hq x y * W x y) = coeff hq * (Fintype.card Kˣ : ℂ) := by
    rw [← pair_corner hq, ← cycle_pair, cycleSum, Finset.sum_comm]
    simp only [bridge, Finset.sum_mul]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [pair_symm hq x y]
  have hi (y : Option K) : bridge hq I₀ y = 0 := by rw [bridge_expand, edge_diag]; ring
  have ho (x : Option K) : bridge hq x O = 0 := by rw [bridge_expand, edge_diag]; ring
  have hf (y : Kˣ) : ∑ x, bridge hq x (u y) * W x (u y) = 1 + s := by
    rw [sum_chart, hi, bridge_zero, pair_zero, bridge_row]
    unfold s
    ring
  have hn (x : Kˣ) : bridge hq (u x) I₀ * W (u x) I₀ = 1 := by
    rw [bridge_inf, pair_symm, pair_inf]
    ring
  rw [sum_chart, sum_chart, hi, bridge_inf, pair_symm hq O, pair_corner] at he
  simp only [ho, hf, hn, zero_mul, Finset.sum_const_zero, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul] at he
  have hc : (Fintype.card Kˣ : ℂ) = (q : ℂ) - 1 := by
    rw [Fintype.card_units, Nat.cast_sub Fintype.card_pos, Nat.cast_one]
  apply mul_right_cancel₀ (by positivity : (Fintype.card Kˣ : ℂ) ≠ 0)
  change coeff hq * _ = (s + q + 1) * _
  rw [← he, hc]
  ring

private lemma cube_rhs :
    cycleSum W W W =
      coeff hq * ((Fintype.card Kˣ : ℂ) * ∑ t : Kˣ, χ t.val * valK t) := by
  have hi : G I₀ O I₀ = 0 := by simp [tri, edge_diag]
  have ho : G I₀ O O = 0 := by simp [tri, edge_diag]
  have hr (y : Kˣ) : ∑ x, G I₀ O x * G I₀ O (u y) * W x (u y) =
      ∑ t : Kˣ, χ t.val * valK t := by
    rw [sum_chart, hi, ho]
    simp only [zero_mul, zero_add]
    symm
    refine Fintype.sum_equiv (Equiv.mulRight y) _ _ fun t ↦ ?_
    rw [show (Equiv.mulRight y) t = t * y from rfl, tri_char, tri_char, pair_mul,
      Units.val_mul, map_mul, mul_assoc (χ t.val), ← sq, chi_unit_sq, mul_one]
  rw [cycle_cube, Finset.sum_comm, sum_chart]
  simp only [hi, ho, hr, mul_zero, zero_mul, Finset.sum_const_zero, zero_add,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

private lemma cube_lhs :
    cycleSum W W W =
      (∑ x : Kˣ, ∑ y : Kˣ, ∑ z : Kˣ, W (u x) (u y) * W (u y) (u z) * W (u z) (u x)) +
      6 * ∑ x : Kˣ, ∑ y : Kˣ, W (u x) (u y) + 6 * (Fintype.card Kˣ : ℂ) ^ 2 := by
  have hn (x : Kˣ) : W (u x) I₀ = -1 := (pair_symm hq _ _).trans (pair_inf hq x)
  have hz (x : Kˣ) : W (u x) O = -1 := (pair_symm hq _ _).trans (pair_zero hq x)
  have hc : W O I₀ = (Fintype.card Kˣ : ℂ) := (pair_symm hq _ _).trans (pair_corner hq)
  have ht : ∑ x : Kˣ, ∑ y : Kˣ, W (u y) (u x) = ∑ x : Kˣ, ∑ y : Kˣ, W (u x) (u y) :=
    Finset.sum_comm
  simp only [cycleSum, sum_chart, hn, hz, pair_inf, pair_zero, pair_corner, hc, pair_diag,
    zero_mul, mul_zero, neg_mul, mul_neg, neg_neg, one_mul, mul_one, Finset.sum_add_distrib,
    Finset.sum_const_zero, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ht]
  ring

variable [Fact (ringChar K ≠ 2)] (ι : E →+* ℂ)
local notation "N" => trace ι (Kernel.extend (legendreKernel K 2 ι))
local notation "T" m:max n:max j:max => sumTrace ι (marginalTerms K ι m n j) 1

omit hq in
private lemma valK_trace (x : Kˣ) : valK x = (q : ℂ) * N x := by
  rw [trace_legendreKernel, valK, mul_div_cancel₀ _ (by positivity)]

include ι in
private lemma valK_sum (η : MulChar K ℂ) :
    ∑ t : Kˣ, η t.val * valK t = (q : ℂ) * mellinSignedSum K hq η := by
  have h : mellinSignedSum K hq η = twistedMellin ι η :=
    mellinSignedSum_eq_traceFunction ι hq η
  rw [h, ← mellinTransform_legendreKernel, mellinTransform, Finset.mul_sum]
  exact Finset.sum_congr rfl fun t _ ↦ by rw [valK_trace ι]; ring

include ι in
private lemma pair_total (y : Kˣ) : ∑ x : Kˣ, W (u x) (u y) = 2 := by
  have h := valK_sum hq ι 1
  rw [mellinSignedSum_one_eq, mul_div_cancel₀ _ (by positivity)] at h
  rw [← h]
  symm
  refine Fintype.sum_equiv (Equiv.mulRight y) _ _ fun t ↦ ?_
  rw [show (Equiv.mulRight y) t = t * y from rfl, pair_mul, MulChar.one_apply t.isUnit, one_mul]

omit hq in
private lemma cubic_trace :
    T 3 0 0 = ∑ y, ∑ z, N y * N z * N (y⁻¹ * z⁻¹) := by
  let B := legendreKernel K 2 ι
  let U := unitComplex K 2
  change ((1 : ℤ) : ℂ) * trace ι (multConv B (multConv B (multConv B U))) 1 +
    (((-1 : ℤ) : ℂ) * trace ι (multConv B U) 1 +
      (((-1 : ℤ) : ℂ) * trace ι (multConv B U) 1 + 0)) = _
  have h : N 1 = 0 := by rw [trace_legendreKernel]; simp
  simp only [B, U, trace_multConv, trace_unitComplex, conv_delta, h, mul_zero, add_zero,
    Int.cast_one, one_mul]
  simp only [conv, one_mul, Finset.mul_sum, mul_assoc]

private lemma pair_cube_row (x : Kˣ) :
    ∑ y : Kˣ, ∑ z : Kˣ, W (u x) (u y) * W (u y) (u z) * W (u z) (u x) =
      (q : ℂ) ^ 3 * T 3 0 0 := by
  rw [cubic_trace]
  simp only [Finset.mul_sum]
  symm
  refine Fintype.sum_equiv (Equiv.mulRight x) _ _ fun y ↦
    Fintype.sum_equiv (Equiv.mulRight (y * x)) _ _ fun z ↦ ?_
  change _ = W (u x) (u (y * x)) * W (u (y * x)) (u (z * (y * x))) * W (u (z * (y * x))) (u x)
  rw [pair_symm hq (u x), pair_mul, pair_symm hq (u (y * x)), pair_mul, pair_units,
    ← mul_assoc z y x, mul_inv_cancel_right, valK_trace ι, valK_trace ι, valK_trace ι,
    ← mul_inv_rev, trace_legendreKernel_inv ι hq]
  ring

private lemma coeff_phase :
    coeff hq = (q : ℂ) ^ 2 * jacobiPower K ι 4 1 + q := by
  have h : ∑ x : Kˣ, χ x.val * cubic x.val ^ 2 =
      ∑ a : K, χ (1 - a) * cubic a ^ 2 := by
    rw [sum_units_eq (fun x : K ↦ χ x * cubic x ^ 2) (by simp)]
    refine Fintype.sum_equiv (Equiv.subLeft (1 : K)) _ _ fun x ↦ ?_
    rw [Equiv.subLeft_apply, sub_sub_cancel, cubic_complement hq]
  rw [coeff_formula, jacobiPower_four_one ι hq, ← weighted_square hq, h,
    AppendixAS3.sum_eq_zero_add_sum_units (K := K), sub_zero, map_one, cubic_zero hq]
  field_simp
  ring

/-- The third moment on one axis is a product of the quadratic-character value
and the corrected fourth Jacobi moment, plus an explicit boundary term. -/
theorem sumTrace_marginalTerms_cubic_axis :
    T 3 0 0 = (jacobiPower K ι 4 1 + (q : ℂ)⁻¹) * mellinSignedSum K hq χ -
      6 * ((q : ℂ) + 1) / (q : ℂ) ^ 3 := by
  have ht := (cube_lhs hq).symm.trans (cube_rhs hq)
  have hr : ∑ x : Kˣ, ∑ y : Kˣ, W (u x) (u y) = (Fintype.card Kˣ : ℂ) * 2 := by
    rw [Finset.sum_comm]
    simp only [pair_total hq ι, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [hr, coeff_phase hq ι, valK_sum hq ι] at ht
  simp only [pair_cube_row hq ι, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at ht
  have hc : (Fintype.card Kˣ : ℂ) = (q : ℂ) - 1 := by
    rw [Fintype.card_units, Nat.cast_sub Fintype.card_pos, Nat.cast_one]
  apply mul_left_cancel₀ (by positivity : (Fintype.card Kˣ : ℂ) ≠ 0)
  rw [hc] at ht ⊢
  field_simp
  linear_combination ht

omit [DecidableEq K] in
/-- A uniform square-root bound for the pure cubic at the trivial phase. -/
theorem norm_sumTrace_cubic_axis :
    ‖T 3 0 0‖ ≤ 16 / Real.sqrt q := by
  classical
  rw [sumTrace_marginalTerms_cubic_axis hq]
  have hq₁ : 5 ≤ (q : ℝ) := by exact_mod_cast Basic.card_ge_five_of_card_mod_four hq
  have hs := Real.sqrt_le_self_iff.mpr (Or.inr (show 1 ≤ (q : ℝ) by linarith))
  have hi : ‖(q : ℂ)⁻¹‖ ≤ 1 / Real.sqrt q := by
    rw [norm_inv, Complex.norm_natCast, one_div]
    gcongr
  have hb : ‖6 * ((q : ℂ) + 1) / (q : ℂ) ^ 3‖ ≤ 6 / Real.sqrt q := by
    rw [norm_div, norm_mul, Complex.norm_ofNat, norm_pow, Complex.norm_natCast]
    have he := norm_add_le (q : ℂ) 1
    rw [Complex.norm_natCast, norm_one] at he
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc
      _ ≤ 6 * ((q : ℝ) ^ 2) * q := by gcongr; nlinarith
      _ = _ := by ring
  have ha := (norm_add_le _ _).trans (add_le_add (norm_jacobiPower_four_one_le ι hq) hi)
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul]
  refine (add_le_add (mul_le_mul ha (norm_mellinSignedSum_quad_le hq)
    (norm_nonneg _) (by positivity)) hb).trans_eq ?_
  ring

end Triangle

section Moments

open MellinModTwoEuler NecklaceMC NecklaceSealing QuadraticKummer

variable [Fact (ringChar K ≠ 2)] (ι : E →+* ℂ)
local notation "L" i:max => galoisExtension K i
local notation "M" m:max n:max j:max => marginalTerms K ι m n j
local notation "T" m:max n:max j:max => sumTrace ι (M m n j) 1
local notation "A" m:max n:max j:max i:max => ι (combinationPowerTrace (M m n j) i)
local notation "S₀" m:max n:max j:max => marginalSpectrum K ι m n j
attribute [local instance] extensionFintype extensionDecidableEq

/-- A common bound for all linear and quadratic tests and the unphased cubic axes. -/
theorem norm_sumTrace_through_cubic_axis (hq : q % 4 = 1) (m n : ℕ) (j : ℤ)
    (hp : 0 < m + n) (hd : m + n ≤ 2 ∨ (m + n = 3 ∧ min m n = 0 ∧ j = 0)) :
    ‖T m n j‖ ≤ 16 * (1 + |(j : ℝ)|) / Real.sqrt q := by
  rcases hd with h | ⟨h, he, rfl⟩
  · by_cases hi : m + n = 1
    · refine (norm_sumTrace_single_legendre ι hq m n j hi).trans ?_
      gcongr <;> linarith [abs_nonneg (j : ℝ)]
    refine (norm_quadratic_sumTrace ι hq m n j (by omega)).trans ?_
    gcongr
    norm_num
  norm_num
  rcases (by omega : m = 3 ∧ n = 0 ∨ m = 0 ∧ n = 3) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact norm_sumTrace_cubic_axis hq ι
  rw [sumTrace_marginalTerms_comm ι hq]
  exact norm_sumTrace_cubic_axis hq ι

/-- The square-root gap for every surviving root in these degrees, without a
weight-integrality hypothesis. -/
theorem marginalSpectrum_through_cubic_axis (hq : q % 4 = 1) (m n : ℕ) (j : ℤ)
    (hp : 0 < m + n) (hd : m + n ≤ 2 ∨ (m + n = 3 ∧ min m n = 0 ∧ j = 0)) :
    ∀ z ∈ (S₀ m n j).support, ‖z‖ ≤ 1 / Real.sqrt q := by
  apply (marginalSpectrum_radius_iff ι m n j (by positivity : 0 < 1 / Real.sqrt q)).mpr
  refine ⟨16 * (1 + |(j : ℝ)|), fun i hi ↦ ?_⟩
  have he := extension_card hq hi
  have : Fact (ringChar (L i) ≠ 2) := ⟨Basic.ringChar_ne_two_of_card_mod_four he⟩
  rw [norm_extension ι _ _ _ hi, div_pow, one_pow, ← div_eq_mul_one_div]
  have ht := norm_sumTrace_through_cubic_axis ι he m n j hp hd
  have hs : Real.sqrt ((q : ℝ) ^ i) = Real.sqrt q ^ i := by
    rw [← Real.sqrt_sq (show 0 ≤ Real.sqrt q ^ i by positivity), ← pow_mul,
      mul_comm i, pow_mul, Real.sq_sqrt (by positivity)]
  rwa [ext_card hi, Nat.cast_pow, hs] at ht

/-- In particular the pure cubic contributes nothing to the cubic index. -/
theorem cubicIndex_eq_mixed (hq : q % 4 = 1) :
    cubicIndex K ι = (S₀ 2 1 0) 1 + (S₀ 2 1 0) (-1) := by
  have ha : ∀ z ∈ (S₀ 3 0 0).support, ‖z‖ < 1 := by
    intro z hz
    refine (marginalSpectrum_through_cubic_axis ι hq 3 0 0 (by decide)
      (.inr (by decide)) z hz).trans_lt ?_
    rw [div_lt_one (by positivity), Real.lt_sqrt (by norm_num : (0 : ℝ) ≤ 1), one_pow]
    exact_mod_cast Fintype.one_lt_card (α := K)
  rw [cubicIndex, zero_at_signs _ ha, zero_add]

/-- A pointwise sum of two squares forces a large *signed* fourth moment
if the absolute mixed third moment is close to one. -/
theorem mixed_cubic_le_fourth (hq : q % 4 = 1) :
    6 * ‖T 2 1 0‖ ≤ 5 + (T 4 0 0).re + 67 / Real.sqrt q := by
  classical
  let := Fintype.ofFinite (MulChar K ℂ)
  let x (η : MulChar K ℂ) := (mellinSignedSum K hq η).re
  let y (η : MulChar K ℂ) := x (η * χ)
  let R (a b : ℕ) := ∑ η, realTest a b (x η) (y η)
  let N : ℝ := Fintype.card (MulChar K ℂ)
  have hp : 0 < N := by unfold N; positivity
  have hr (a b : ℕ) : |R a b| = N * ‖sumTrace ι (M a b 0) 1‖ := by
    have h := congrArg norm (real_zero_average ι hq a b)
    rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_natCast] at h
    exact h
  have hc (a b : ℕ) : R a b = R b a := by
    apply Complex.ofReal_injective
    exact (real_zero_average ι hq a b).trans (by
      rw [sumTrace_marginalTerms_comm ι hq, ← real_zero_average ι hq])
  have h₁ : R 1 0 = 0 := by
    rw [← abs_eq_zero, hr, sumTrace_marginalTerms_first, norm_zero, mul_zero]
  have h₄ : R 4 0 = N * (T 4 0 0).re := by
    simpa [R, N, x, y] using congrArg Complex.re (real_zero_average ι hq 4 0)
  have ha : |R 3 0| ≤ N * (16 / Real.sqrt q) := by
    rw [hr]
    exact mul_le_mul_of_nonneg_left (norm_sumTrace_cubic_axis hq ι) hp.le
  have hb (a b : ℕ) (h : a + b = 2) : R a b ≤ N * (5 / Real.sqrt q) := by
    refine (le_abs_self _).trans ?_
    rw [hr]
    exact mul_le_mul_of_nonneg_left (by simpa using norm_quadratic_sumTrace ι hq a b 0 h) hp.le
  have hs : |2 * R 3 0 + 2 * R 0 3 - 6 * R 2 1 - 6 * R 1 2 - 2 * R 1 0 - 2 * R 0 1| ≤
      10 * N + R 4 0 + R 0 4 + 6 * R 2 0 + 6 * R 0 2 + 2 * R 1 1 := by
    simp only [R, show 10 * N = ∑ _i : MulChar K ℂ, (10 : ℝ) by simp [N, mul_comm],
      Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    have e (k : ℕ) : realTest 0 k (x i) (y i) = realTest k 0 (y i) (x i) := mul_comm _ _
    obtain ⟨ha, hb, hc, hd, he, hf, hg, hh⟩ := cubic_polys (x i) (y i)
    rw [ha, hb, hc, hd, he, hf, hg, hh, e 3, e 4, (cubic_polys (y i) (x i)).1,
      (higher_polys (x i) (y i)).1, (higher_polys (y i) (x i)).1]
    apply abs_le.mpr
    constructor
    · linarith only [sq_nonneg (x i ^ 2 - y i ^ 2 + (x i - y i)),
        sq_nonneg (x i * y i - (x i + y i))]
    linarith only [sq_nonneg (x i ^ 2 - y i ^ 2 - (x i - y i)),
      sq_nonneg (x i * y i + (x i + y i))]
  rw [hc 0 3, hc 1 2, hc 0 1, hc 0 4, hc 0 2] at hs
  apply (mul_le_mul_iff_right₀ hp).mp
  rw [← mul_assoc, mul_comm N, mul_assoc, ← hr]
  rw [← abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 6), ← abs_mul]
  apply abs_le.mpr
  have h₂ := hb 2 0 rfl
  have hm := hb 1 1 rfl
  simp only [div_eq_mul_inv] at ha h₂ hm ⊢
  constructor <;> linarith only [abs_le.mp hs, h₁, h₄, abs_le.mp ha, h₂, hm]

private lemma fourth_mean (hq : q % 4 = 1) :
    Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ i ∈ Finset.range N, (A 4 0 0 i).re)
      atTop (𝓝 (-((S₀ 4 0 0) 1 : ℝ))) := by
  classical
  let c := S₀ 4 0 0
  have ht := tendsto_finsetSum c.support fun z hz ↦
    mean_geometric (c z : ℂ) z (marginalSpectrum_support ι hq 4 0 0 hz).2
  have hl : (∑ z ∈ c.support, if z = 1 then (c z : ℂ).re else 0) = (c 1 : ℝ) := by
    by_cases he : 1 ∈ c.support
    · simp [he]
    simp [he, Finsupp.notMem_support_iff.mp he]
  rw [hl] at ht
  refine ht.neg.congr' (Eventually.of_forall fun N ↦ ?_)
  dsimp only
  rw [← Finset.mul_sum, Finset.sum_comm, ← mul_neg, ← Finset.sum_neg_distrib]
  apply congrArg ((N : ℝ)⁻¹ * ·)
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Complex.re_sum, show c = S₀ 4 0 0 from rfl, ← marginalSpectrum_powers]
  norm_num

/-- A mixed cubic obstruction forces a negative signed multiplicity at the
specific root +1 in bidegree (4,0). No fifth moment or other phase is needed. -/
theorem fourth_one_neg_of_cubicIndex_ne_zero (hq : q % 4 = 1)
    (hi : cubicIndex K ι ≠ 0) : (S₀ 4 0 0) 1 < 0 := by
  rcases cubic_zero_norm_dichotomy ι hq 2 1 rfl with h | h
  · exact (hi ((cubicIndex_eq_mixed ι hq).trans (zero_at_signs _ h))).elim
  let f (i : ℕ) := 6 * ‖A 2 1 0 i‖ - 5 - 67 / Real.sqrt ((q : ℝ) ^ i)
  have hf : Tendsto f atTop (𝓝 1) := by
    have ht := ((h.const_mul 6).sub_const 5).sub
      ((tendsto_const_nhds (x := (67 : ℝ))).div_atTop (tower_growth K))
    norm_num at ht
    exact ht
  have hl : Tendsto (fun i ↦ min (f i) (A 4 0 0 i).re) atTop (𝓝 1) := by
    refine hf.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with i hi
    have he := extension_card hq hi.ne'
    have : Fact (ringChar (L i) ≠ 2) := ⟨Basic.ringChar_ne_two_of_card_mod_four he⟩
    dsimp only [f]
    symm
    apply min_eq_left
    rw [norm_extension ι _ _ _ hi.ne', combinationPowerTrace_extension ι hi.ne',
      Nat.add_zero, show ((-1 : ℂ) ^ (i + 1)) ^ 4 = 1 by
        rw [← pow_mul, mul_comm, pow_mul]; norm_num, one_mul]
    have ht := mixed_cubic_le_fourth ι he
    rw [ext_card hi.ne', Nat.cast_pow] at ht
    linarith only [ht]
  have hh := le_of_tendsto_of_tendsto hl.cesaro (fourth_mean ι hq)
    (Eventually.of_forall fun N ↦ mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun i _ ↦ min_le_right _ _) (by positivity))
  have : ((S₀ 4 0 0) 1 : ℝ) < 0 := by linarith
  exact_mod_cast this

/-- One sign test on one fourth-degree coefficient suffices for all cubic phases. -/
theorem cubicIndex_eq_zero_of_fourth_one (hq : q % 4 = 1)
    (h : 0 ≤ (S₀ 4 0 0) 1) : cubicIndex K ι = 0 :=
  by_contra fun hi ↦ (fourth_one_neg_of_cubicIndex_ne_zero ι hq hi).not_ge h

end Moments

/-- The real weight formalism alone cannot yield the missing gap. Even with
purity at a real weight and an upper bound of zero, a rank-one module can
have an eigenvalue strictly between the proposed radii. -/
theorem real_purity_allows_intermediate_norm (ι : E →+* ℂ) :
    ∃ (V : FrobeniusModule.{1} E) (w : ℝ) (a : E), Module.finrank E V.carrier = 1 ∧
      V.IsPureOfWeight ι 5 w ∧ V.HasWeightsAtMost ι 5 0 ∧
      V.frobeniusEnd.HasEigenvalue a ∧ ‖ι a‖ < 1 ∧ 1 < Real.sqrt 5 * ‖ι a‖ ∧
      ¬ ∃ k : ℤ, ‖ι a‖ ^ 2 = (5 : ℝ) ^ k := by
  let a : E := 2⁻¹
  have ha : a ≠ 0 := by unfold a; norm_num
  let V := scalarModule a ha 1
  have he (b : E) (h : V.frobeniusEnd.HasEigenvalue b) : a = b := by
    obtain ⟨x, hx⟩ := h.exists_hasEigenvector
    apply smul_left_injective E hx.2
    exact Module.End.mem_eigenspace_iff.mp hx.1
  have hn : ‖ι a‖ = (2 : ℝ)⁻¹ := by norm_num [a, map_ofNat]
  have hl : ‖ι a‖ < 1 := by rw [hn]; norm_num
  have hu : 1 < Real.sqrt 5 * ‖ι a‖ := by
    rw [hn, ← div_eq_mul_inv, lt_div_iff₀ (by norm_num), one_mul,
      Real.lt_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  refine ⟨V, 2 * Real.logb 5 (2 : ℝ)⁻¹, a, finrank_scalarModule .., ?_, ?_, ?_, hl, hu,
    fun hw ↦ hu.not_ge (sqrt_mul_norm_le_one_of_integral_weight (by decide : 1 < 5) hl hw)⟩
  · intro b h
    rw [← he b h, hn, mul_div_cancel_left₀ _ (by norm_num), Nat.cast_ofNat,
      Real.rpow_logb (by norm_num) (by norm_num) (by norm_num)]
  · intro b h
    rw [← he b h, zero_div, Real.rpow_zero]
    exact hl.le
  refine Module.End.hasEigenvalue_of_hasEigenvector
    (x := ULift.up (fun _ : Fin 1 ↦ (1 : E))) ⟨Module.End.mem_eigenspace_iff.mpr rfl, ?_⟩
  intro h
  exact one_ne_zero (congrArg (fun x : ULift.{1} (Fin 1 → E) ↦ x.down 0) h)

end Paley.Arithmetic.MellinMultConv

namespace Paley.Arithmetic.MellinMultConv

open MellinModTwoEuler FiniteField NecklaceMC NecklaceSealing Filter Topology

variable {K : Type} [Field K] [Fintype K] [Fact (ringChar K ≠ 2)]
  (ι : PadicAlgCl 2 →+* ℂ)
local notation "q" => Fintype.card K
local notation "M" m:max n:max => marginalTerms K ι m n 0
local notation "T" m:max n:max => sumTrace ι (M m n) 1
local notation "A" m:max n:max i:max => ι (combinationPowerTrace (M m n) i)
local notation "S" m:max n:max => marginalSpectrum K ι m n 0
local notation "L" i:max => galoisExtension K i
local notation "χ" => MulChar.ringHomComp (quadraticChar K) (Int.castRingHom ℂ)
attribute [local instance] extensionFintype extensionDecidableEq

/-! ## What a nonzero cubic index would force in degree four -/

private def defect (x : ℝ) := x ^ 2 * (4 - x ^ 2)

private lemma defect_nonneg (x : ℝ) (hx : |x| ≤ 2) : 0 ≤ defect x := by
  exact mul_nonneg (sq_nonneg _) (by nlinarith [abs_le.mp hx])

private lemma mask_product_lower (x y : ℝ) (hx : |x| ≤ 2) (hy : |y| ≤ 2) :
    -(1 / 4) - 64 * (defect x + defect y) ≤ (x ^ 2 - 2 * x) * (y ^ 2 - 2 * y) := by
  have h (u : ℝ) (hn : u ^ 2 - 2 * u ≤ 0) :
      -(1 / 4) - 64 * defect u ≤ 8 * (u ^ 2 - 2 * u) := by
    have hp : (u ^ 2 - 2 * u) ^ 2 ≤ defect u := by
      unfold defect
      linarith only [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg u) hn]
    linarith only [hp, sq_nonneg (8 * (u ^ 2 - 2 * u) + 1 / 2)]
  have hu (u : ℝ) (hu : |u| ≤ 2) : u ^ 2 - 2 * u ≤ 8 := by
    nlinarith [sq_abs u, abs_le.mp hu]
  have hp := defect_nonneg x hx
  have hq := defect_nonneg y hy
  rcases le_total 0 (x ^ 2 - 2 * x) with ha | ha <;>
    rcases le_total 0 (y ^ 2 - 2 * y) with hb | hb
  · linarith only [hp, hq, mul_nonneg ha hb]
  · linarith only [hp, h y hb, mul_le_mul_of_nonpos_right (hu x hx) hb]
  · linarith only [hq, h x ha, mul_le_mul_of_nonpos_left (hu y hy) ha]
  linarith only [hp, hq, mul_nonneg_of_nonpos_of_nonpos ha hb]

private lemma fourth_bounds (x y : ℝ) (hx : |x| ≤ 2) (hy : |y| ≤ 2)
    (s : ℝ) (hs : s = 1 ∨ s = -1) :
    let r := fun a b ↦ realTest a b x y
    let t := r 2 1 + r 1 2 + r 1 0 + r 0 1
    2 * s * t ≤ r 2 2 + 3 * r 0 0 + 2 * (r 2 0 + r 0 2) + 2 * r 1 1 ∧
    2 * s * (t - r 3 0 - r 0 3 - 2 * (r 1 0 + r 0 1)) ≤
      r 4 0 + r 0 4 - 2 * r 2 2 + 4 * r 0 0 + 2 * (r 2 0 + r 0 2) - 2 * r 1 1 ∧
    2 * s * t ≤ r 2 2 + 65 * (r 2 0 + r 0 2) + 4 * r 1 1 + 1029 / 4 * r 0 0 -
      64 * (r 4 0 + r 0 4) := by
  dsimp only
  have h₀ : realTest 0 0 x y = 1 := by norm_num [realTest]
  have h₂ : realTest 2 2 x y = (x ^ 2 - 1) * (y ^ 2 - 1) := by
    norm_num [realTest, Polynomial.Chebyshev.U_two]
    ring
  have e (k : ℕ) : realTest 0 k x y = realTest k 0 y x := mul_comm _ _
  obtain ⟨ha, hb, hc, hd, he, hf, hg, hh⟩ := cubic_polys x y
  rw [ha, hb, hc, hd, he, hf, hg, hh, h₀, h₂, e 3, e 4, (cubic_polys y x).1,
    (higher_polys x y).1, (higher_polys y x).1]
  have h := mask_product_lower (s * x) (s * y) (by rcases hs with rfl | rfl <;> simpa)
    (by rcases hs with rfl | rfl <;> simpa)
  unfold defect at h
  have hm := sq_nonneg (x * y - s * (x + y))
  have hn := sq_nonneg (x ^ 2 - y ^ 2 + s * (x - y))
  rcases hs with rfl | rfl <;> exact
    ⟨by linarith only [hm], by linarith only [hn], by linarith only [h]⟩

private lemma fourth_sum_bounds {I : Type} [Fintype I] (x y : I → ℝ)
    (hx : ∀ i, |x i| ≤ 2) (hy : ∀ i, |y i| ≤ 2)
    (R : ℕ → ℕ → ℝ) (hr : ∀ a b, R a b = ∑ i, realTest a b (x i) (y i))
    (hc : ∀ a b, R a b = R b a) (h₁ : R 1 0 = 0)
    (h₂ : |R 2 0| ≤ R 0 0 / 10000) (hxy : |R 1 1| ≤ R 0 0 / 10000)
    (h₃ : |R 3 0| ≤ R 0 0 / 10000) (hm : 9999 / 10000 * R 0 0 ≤ |R 2 1|) :
    |R 4 0 - R 0 0| ≤ R 0 0 * (999 / 1000) ∧
    |R 2 2 - R 0 0| ≤ R 0 0 * (999 / 1000) := by
  obtain ⟨s, hs, h⟩ : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ |R 2 1| = s * R 2 1 := by
    rcases le_total 0 (R 2 1) with he | he
    · exact ⟨1, .inl rfl, by rw [abs_of_nonneg he, one_mul]⟩
    exact ⟨-1, .inr rfl, by rw [abs_of_nonpos he, neg_one_mul]⟩
  have h₀ (i : I) := fourth_bounds (x i) (y i) (hx i) (hy i) s hs
  have ha := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ (h₀ i).1
  have hb := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ (h₀ i).2.1
  have hd := Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ (h₀ i).2.2
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← hr,
    hc 0 4, hc 0 3, hc 0 2, hc 0 1, hc 1 2, h₁, add_zero, mul_zero, sub_zero] at ha hb hd
  have ht : s * R 3 0 ≤ R 0 0 / 10000 := by
    rcases hs with rfl | rfl <;> linarith only [abs_le.mp h₃]
  rw [h] at hm
  constructor <;> apply abs_le.mpr <;> constructor <;>
    linarith only [ha, hb, hd, ht, hm, abs_le.mp h₂, abs_le.mp hxy]

private lemma off_axis_bounds (x y : ℝ) (s : ℝ) (hs : s = 1 ∨ s = -1) :
    let r := fun a b ↦ realTest a b x y
    |8 * (r 3 1 + 2 * r 1 1 - s * (r 3 0 + r 2 1 + 2 * r 1 0 + r 0 1))| ≤
      r 4 0 + 3 * r 2 0 + 2 * r 0 0 + 16 * (r 2 2 + 3 * r 0 0 + 2 * (r 2 0 + r 0 2) +
        2 * r 1 1 - 2 * s * (r 2 1 + r 1 2 + r 1 0 + r 0 1)) := by
  dsimp only
  have h₀ : realTest 0 0 x y = 1 := by norm_num [realTest]
  have h₂ : realTest 2 2 x y = (x ^ 2 - 1) * (y ^ 2 - 1) := by
    norm_num [realTest, Polynomial.Chebyshev.U_two]
    ring
  have h₃ : realTest 3 1 x y = (x ^ 3 - 2 * x) * y := by
    rw [← (cubic_polys x y).1]
    norm_num [realTest]
    left
    ring
  obtain ⟨ha, hb, hc, hd, he, hf, hg, hh⟩ := cubic_polys x y
  rw [h₃, ha, hb, hc, hd, he, hf, hg, hh, h₀, h₂, (higher_polys x y).1]
  have hm := sq_nonneg (x ^ 2 + 4 * (x * y - s * (x + y)))
  have hn := sq_nonneg (x ^ 2 - 4 * (x * y - s * (x + y)))
  rcases hs with rfl | rfl <;> apply abs_le.mpr <;>
    exact ⟨by linarith only [hm], by linarith only [hn]⟩

private lemma off_axis_sum {I : Type} [Fintype I] (x y : I → ℝ)
    (R : ℕ → ℕ → ℝ) (hr : ∀ a b, R a b = ∑ i, realTest a b (x i) (y i))
    (hc : ∀ a b, R a b = R b a) (h₁ : R 1 0 = 0)
    (h₂ : |R 2 0| ≤ R 0 0 / 10000) (hxy : |R 1 1| ≤ R 0 0 / 10000)
    (h₃ : |R 3 0| ≤ R 0 0 / 10000) (hm : 9999 / 10000 * R 0 0 ≤ |R 2 1|)
    (hm' : |R 2 1| ≤ 10001 / 10000 * R 0 0) (ha : |R 4 0 - R 0 0| ≤ R 0 0 * (999 / 1000))
    (hb : |R 2 2 - R 0 0| ≤ R 0 0 * (1 / 10000)) :
    |R 3 1 - R 0 0| ≤ R 0 0 * (999 / 1000) := by
  obtain ⟨s, hs, h⟩ : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ |R 2 1| = s * R 2 1 := by
    rcases le_total 0 (R 2 1) with he | he
    · exact ⟨1, .inl rfl, by rw [abs_of_nonneg he, one_mul]⟩
    exact ⟨-1, .inr rfl, by rw [abs_of_nonpos he, neg_one_mul]⟩
  have ht := Finset.sum_le_sum (s := Finset.univ)
    fun i _ ↦ off_axis_bounds (x i) (y i) s hs
  have hh := (Finset.abs_sum_le_sum_abs _ _).trans ht
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← hr,
    hc 0 2, hc 0 1, hc 1 2, h₁, add_zero, mul_zero] at hh
  have hu : |s * R 3 0| ≤ R 0 0 / 10000 := by rcases hs with rfl | rfl <;> simpa
  rw [h] at hm hm'
  apply abs_le.mpr
  constructor <;> linarith only [hm, hm', abs_le.mp hu, abs_le.mp ha, abs_le.mp hb,
    abs_le.mp h₂, abs_le.mp hxy, abs_le.mp hh]

private lemma shifted_fourth (hq : q % 4 = 1)
    (hl : ∀ a b : ℕ, a + b = 2 → ‖T a b‖ ≤ 1 / 10000)
    (h₃ : ‖T 3 0‖ ≤ 1 / 10000) (hm : 9999 / 10000 ≤ ‖T 2 1‖) :
    ‖T 4 0 - 1‖ ≤ 999 / 1000 ∧ ‖T 2 2 - 1‖ ≤ 999 / 1000 ∧
      (‖T 2 1‖ ≤ 10001 / 10000 → ‖T 2 2 - 1‖ ≤ 1 / 10000 →
        ‖T 3 1 - 1‖ ≤ 999 / 1000) := by
  classical
  let := Fintype.ofFinite (MulChar K ℂ)
  let x (η : MulChar K ℂ) := (mellinSignedSum K hq η).re
  let y (η : MulChar K ℂ) := x (η * χ)
  let R (a b : ℕ) := ∑ η, realTest a b (x η) (y η)
  let N : ℝ := Fintype.card (MulChar K ℂ)
  have hp : 0 < N := by unfold N; positivity
  have h₀ : R 0 0 = N := by simp [R, realTest, N]
  have hr (a b : ℕ) : |R a b| = N * ‖T a b‖ := by
    have h := congrArg norm (real_zero_average ι hq a b)
    rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_natCast] at h
    exact h
  have hc (a b : ℕ) : R a b = R b a := by
    apply Complex.ofReal_injective
    exact (real_zero_average ι hq a b).trans (by
      rw [sumTrace_marginalTerms_comm ι hq, ← real_zero_average ι hq])
  have h₁ : R 1 0 = 0 := by
    rw [← abs_eq_zero, hr, sumTrace_marginalTerms_first, norm_zero, mul_zero]
  have hx (η : MulChar K ℂ) : |x η| ≤ 2 :=
    (Complex.abs_re_le_norm _).trans (norm_mellinSignedSum_le_two hq η)
  have he (a b : ℕ) (h : ‖T a b‖ ≤ 1 / 10000) : |R a b| ≤ R 0 0 / 10000 := by
    rw [hr, h₀, ← mul_one_div]
    exact mul_le_mul_of_nonneg_left h hp.le
  have ht := fourth_sum_bounds x y hx (fun η ↦ hx (η * χ)) R (fun _ _ ↦ rfl)
    hc h₁ (he 2 0 (hl 2 0 rfl)) (he 1 1 (hl 1 1 rfl)) (he 3 0 h₃)
    (by rw [hr, h₀, mul_comm]; exact mul_le_mul_of_nonneg_left hm hp.le)
  have hu (a b : ℕ) (h : |R a b - R 0 0| ≤ R 0 0 * (999 / 1000)) : ‖T a b - 1‖ ≤ 999 / 1000 := by
    have hh : (R a b : ℂ) = (N : ℂ) * T a b := by
      simpa only [N, Complex.ofReal_natCast] using real_zero_average ι hq a b
    rw [h₀, ← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_sub, hh,
      ← mul_sub_one, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp] at h
    exact (mul_le_mul_iff_right₀ hp).mp h
  refine ⟨hu 4 0 ht.1, hu 2 2 ht.2, fun hm' hb ↦ hu 3 1 ?_⟩
  refine off_axis_sum x y R (fun _ _ ↦ rfl) hc h₁ (he 2 0 (hl 2 0 rfl))
    (he 1 1 (hl 1 1 rfl)) (he 3 0 h₃) ?_ ?_ ht.1 ?_
  · rw [hr, h₀, mul_comm]
    exact mul_le_mul_of_nonneg_left hm hp.le
  · rw [hr, h₀, mul_comm _ N]
    exact mul_le_mul_of_nonneg_left hm' hp.le
  have hh : (R 2 2 : ℂ) = (N : ℂ) * T 2 2 := by
    simpa only [N, Complex.ofReal_natCast] using real_zero_average ι hq 2 2
  rw [h₀, ← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_sub, hh,
    ← mul_sub_one, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp]
  exact mul_le_mul_of_nonneg_left hb hp.le

/-- If a fourth-degree trace is eventually within a fixed distance less
than one of 1, integrality determines its entire unit-circle part. -/
private lemma rigid_fourth (hq : q % 4 = 1) (m n : ℕ) (hd : m + n = 4)
    (hb : ∀ᶠ i in atTop, ‖A m n i - 1‖ ≤ 999 / 1000) :
    (∀ z : ℂ, ‖z‖ = 1 → (S m n) z = if z = 1 then -1 else 0) ∧
      Tendsto (fun i ↦ A m n i) atTop (𝓝 1) := by
  classical
  let c := S m n
  let s := insert 1 c.support
  let d (z : ℂ) := c z + if z = 1 then 1 else 0
  have hs (z : ℂ) (hz : z ∈ s) : ‖z‖ ≤ 1 := by
    rcases Finset.mem_insert.mp hz with rfl | h
    · exact norm_one.le
    exact (marginalSpectrum_support ι hq m n 0 h).2
  have he (i : ℕ) : ∑ z ∈ s, (d z : ℂ) * z ^ i = -(A m n i - 1) := by
    have hl : ∑ z ∈ s, (c z : ℂ) * z ^ i = -A m n i := by
      rw [← Finset.sum_subset (show c.support ⊆ s from Finset.subset_insert _ _)
        (fun z _ hz ↦ by rw [Finsupp.notMem_support_iff.mp hz, Int.cast_zero, zero_mul])]
      simpa only [hd, Int.natAbs_zero, Nat.add_zero, show (-1 : ℂ) ^ (4 + 1) = -1 by norm_num,
        neg_one_mul] using (marginalSpectrum_powers ι (K := K) m n 0 i).symm
    simp only [d, Int.cast_add, Int.cast_ite, Int.cast_one, Int.cast_zero, add_mul, ite_mul,
      zero_mul, one_mul, Finset.sum_add_distrib, hl, Finset.sum_ite_eq', show 1 ∈ s by simp [s],
      ite_true, one_pow]
    ring
  have hu : ∑ z ∈ s with ‖z‖ = 1, (d z : ℝ) ^ 2 ≤ (999 / 1000 : ℝ) ^ 2 := by
    refine mean_le (mean_square s d hs)
      (tendsto_const_nhds (x := (999 / 1000 : ℝ) ^ 2) (f := atTop (α := ℕ))).cesaro ?_
    filter_upwards [hb] with i hi
    rw [he, norm_neg]
    exact pow_le_pow_left₀ (norm_nonneg _) hi _
  have hz (z : ℂ) (h : ‖z‖ = 1) : d z = 0 := by
    by_cases hm : z ∈ s
    · have ht := (Finset.single_le_sum (f := fun w ↦ (d w : ℝ) ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_filter.mpr ⟨hm, h⟩)).trans hu
      by_contra hn
      have ha : (1 : ℝ) ≤ |(d z : ℝ)| := by exact_mod_cast Int.one_le_abs hn
      nlinarith [sq_abs (d z : ℝ)]
    simp only [s, Finset.mem_insert, not_or] at hm
    simp [d, hm.1, Finsupp.notMem_support_iff.mp hm.2]
  constructor
  · intro z h
    have ht := hz z h
    unfold d c at ht
    split_ifs at ht ⊢ <;> omega
  have ht : Tendsto (fun i : ℕ ↦ ∑ z ∈ s, (d z : ℂ) * z ^ i) atTop (𝓝 0) := by
    rw [← show ∑ _z ∈ s, (0 : ℂ) = 0 by simp]
    refine tendsto_finsetSum s fun z hm ↦ ?_
    rcases (hs z hm).eq_or_lt with h | h
    · simp [hz z h]
    simpa using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one h).const_mul (d z : ℂ)
  simpa only [he, neg_neg, sub_add_cancel, neg_zero, zero_add] using ht.neg.add_const 1

private lemma fourth_extension (m n : ℕ) (hd : m + n = 4) {i : ℕ} (hi : i ≠ 0)
    [Fact (ringChar (L i) ≠ 2)] :
    A m n i = sumTrace ι (marginalTerms (L i) ι m n 0) 1 := by
  rw [combinationPowerTrace_extension ι hi, hd, ← pow_mul, mul_comm _ 4, pow_mul]
  norm_num

/-- If the mixed cubic survives, **every** degree-four test at zero phase
has exactly one unit root, at +1 with signed coefficient −1. In particular
each fourth-degree trace then tends to 1 along the full extension tower. -/
theorem fourth_spectrum_of_cubicIndex_ne_zero (hq : q % 4 = 1) (hi : cubicIndex K ι ≠ 0)
    (m n : ℕ) (hd : m + n = 4) :
    (∀ z : ℂ, ‖z‖ = 1 → (S m n) z = if z = 1 then -1 else 0) ∧
      Tendsto (fun i ↦ A m n i) atTop (𝓝 1) := by
  have ht : Tendsto (fun i ↦ ‖A 2 1 i‖) atTop (𝓝 1) := by
    rcases cubic_zero_norm_dichotomy ι hq 2 1 rfl with h | h
    · exact (hi ((cubicIndex_eq_mixed ι hq).trans (zero_at_signs _ h))).elim
    exact h
  have he : ∀ᶠ i in atTop, ‖A 4 0 i - 1‖ ≤ 999 / 1000 ∧ ‖A 2 2 i - 1‖ ≤ 999 / 1000 ∧
      (‖A 2 2 i - 1‖ ≤ 1 / 10000 → ‖A 3 1 i - 1‖ ≤ 999 / 1000) := by
    filter_upwards [ht.eventually_const_le (by norm_num : (9999 : ℝ) / 10000 < 1),
      ht.eventually_le_const (by norm_num : (1 : ℝ) < 10001 / 10000), eventually_gt_atTop 0,
      (tower_growth K).eventually (eventually_ge_atTop 160000)] with i hl hu hn hg
    have hq' := extension_card hq hn.ne'
    have : Fact (ringChar (L i) ≠ 2) := ⟨Basic.ringChar_ne_two_of_card_mod_four hq'⟩
    have hs : 160000 ≤ Real.sqrt (Fintype.card (L i)) := by
      rw [ext_card hn.ne', Nat.cast_pow]
      exact hg
    rw [norm_extension ι _ _ _ hn.ne'] at hl hu
    have hb := shifted_fourth ι hq' (fun a b h ↦ (norm_quadratic_sumTrace ι hq' a b 0 h).trans
      (by norm_num; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith))
      ((norm_sumTrace_cubic_axis hq' ι).trans
        (by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith)) hl
    rw [fourth_extension ι 4 0 rfl hn.ne', fourth_extension ι 2 2 rfl hn.ne',
      fourth_extension ι 3 1 rfl hn.ne']
    exact ⟨hb.1, hb.2.1, hb.2.2 hu⟩
  have hb := (rigid_fourth ι hq 2 2 rfl (he.mono fun _ h ↦ h.2.1)).2
  have hz := (tendsto_iff_norm_sub_tendsto_zero.mp hb).eventually_le_const
    (by norm_num : (0 : ℝ) < 1 / 10000)
  apply rigid_fourth ι hq m n hd
  filter_upwards [he, hz, eventually_gt_atTop 0] with i h he hi
  have h₁ := h.2.2 he
  have hq' := extension_card hq hi.ne'
  have : Fact (ringChar (L i) ≠ 2) := ⟨Basic.ringChar_ne_two_of_card_mod_four hq'⟩
  suffices hh : ∀ a b : ℕ, a + b = 4 → b ≤ a → ‖A a b i - 1‖ ≤ 999 / 1000 by
    rcases le_total n m with hn | hn
    · exact hh m n hd hn
    rw [fourth_extension ι m n hd hi.ne', sumTrace_marginalTerms_comm ι hq',
      ← fourth_extension ι n m (by omega) hi.ne']
    exact hh n m (by omega) hn
  intro a b ha hb
  rcases (by omega : a = 4 ∧ b = 0 ∨ a = 3 ∧ b = 1 ∨ a = 2 ∧ b = 2) with
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact h.1
  · exact h₁
  exact h.2.1

/-- A single deviation from the forced peripheral coefficients in any
fourth-degree bidegree suffices to eliminate the cubic obstruction. -/
theorem cubicIndex_eq_zero_of_fourth (hq : q % 4 = 1) (m n : ℕ) (hd : m + n = 4)
    {z : ℂ} (hz : ‖z‖ = 1) (h : (S m n) z ≠ if z = 1 then -1 else 0) :
    cubicIndex K ι = 0 :=
  by_contra fun hi ↦ h ((fourth_spectrum_of_cubicIndex_ne_zero ι hq hi m n hd).1 z hz)

end Paley.Arithmetic.MellinMultConv

namespace Paley.Arithmetic.MellinMultConv

open QuadraticKummer NecklaceMC MellinModTwoEuler

variable {K : Type} [Field K] [Fintype K] [Fact (ringChar K ≠ 2)]
local notation "E" => PadicAlgCl 2
local notation "q" => Fintype.card K
variable (ι : E →+* ℂ)
local notation "C" => WeilComplex K 2 (gmScheme K)
local notation "S" m:max n:max j:max => marginalSpectrum K ι m n j

/-! ## Locating the possible exceptions to the square-root gap -/

private lemma chebyshev_member (B : Kernel K 2) (D : Combination K 2) (m : ℕ)
    {d : ℤ × C} (hd : d ∈ chebyshev B D m) :
    ∃ (a r : ℕ) (u : ℤ × C), a + 2 * r = m ∧ u ∈ D ∧ d.1 = (-1) ^ r * u.1 ∧
      d.2 = iteratedMultConv (List.replicate a B) u.2 := by
  induction m using Nat.twoStepInduction generalizing d with
  | zero => exact ⟨0, 0, d, rfl, hd, by simp, rfl⟩
  | one =>
    rw [chebyshev, prepend, List.mem_map] at hd
    obtain ⟨u, hu, rfl⟩ := hd
    exact ⟨1, 0, u, rfl, hu, by simp, rfl⟩
  | more m ih ih' =>
    rw [chebyshev, List.mem_append] at hd
    rcases hd with h | h
    · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp h
      obtain ⟨a, r, u, he, hu, hf, hg⟩ := ih' hv
      refine ⟨a + 1, r, u, by omega, hu, hf, ?_⟩
      simp only [List.replicate_succ, iteratedMultConv, List.foldr_cons]
      rw [hg]
      rfl
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp h
    obtain ⟨a, r, u, he, hu, hf, hg⟩ := ih hv
    exact ⟨a, r + 1, u, by omega, hu, by simp [hf, pow_succ], hg⟩

private lemma marginal_member (m n : ℕ) (j : ℤ) {d : ℤ × C}
    (hd : d ∈ marginalTerms K ι m n j) :
    ∃ a b r s : ℕ, a + 2 * r = m ∧ b + 2 * s = n ∧ d.1 = (-1) ^ (r + s) ∧
      d.2 = rawProduct K ι a b j := by
  unfold marginalTerms at hd
  obtain ⟨a, r, v, ha, hv, he, hf⟩ := chebyshev_member _ _ _ hd
  obtain ⟨b, s, u, hb, hu, hg, hh⟩ := chebyshev_member _ _ _ hv
  obtain rfl := List.mem_singleton.mp hu
  exact ⟨a, b, r, s, ha, hb, by simp [he, hg, pow_add], by rw [hf, hh]; rfl⟩

private def signedPowers (k : ℕ) (D : Combination K 2) (i : ℕ) : ℂ :=
  (-1 : ℂ) ^ k * ι (combinationPowerTrace D i)

private def shiftedTrace (k : ℕ) (B : C) (i : ℕ) : ℂ :=
  (-1 : ℂ) ^ k * ι (B.traceFunction i (gmPoint K i 1))

private lemma positive_member (k : ℕ) (D : Combination K 2) (c : ℝ)
    (F : (ℕ → ℂ) →ₗ[ℂ] ℂ) (h : 0 < c * (F (signedPowers ι k D)).re) :
    ∃ d ∈ D, 0 < c * d.1 * (F (shiftedTrace ι k d.2)).re := by
  induction D with
  | nil =>
    rw [show signedPowers ι k ([] : Combination K 2) = 0 by
      funext i; simp [signedPowers, combinationPowerTrace]] at h
    simp at h
  | cons d D ih =>
    have he : signedPowers ι k (d :: D) =
        (d.1 : ℂ) • shiftedTrace ι k d.2 + signedPowers ι k D := by
      funext i
      simp only [signedPowers, combinationPowerTrace, shiftedTrace, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, List.map_cons, List.sum_cons, map_add, map_mul, map_intCast]
      ring
    rw [he, map_add, map_smul, smul_eq_mul, Complex.add_re, Complex.mul_re,
      Complex.intCast_re, Complex.intCast_im, zero_mul, sub_zero, mul_add, ← mul_assoc] at h
    rcases lt_or_ge 0 (c * d.1 * (F (shiftedTrace ι k d.2)).re) with ha | ha
    · exact ⟨d, List.mem_cons_self, ha⟩
    obtain ⟨u, hu, hh⟩ := ih (by linarith)
    exact ⟨u, List.mem_cons_of_mem _ hu, hh⟩

private lemma raw_root_of_positive_test (a b : ℕ) (j : ℤ) (c : ℝ) (z : ℂ)
    (F : (ℕ → ℂ) →ₗ[ℂ] ℂ) (hf : ∀ w : ℂ, F (fun i ↦ w ^ i) = if w = z then 1 else 0)
    (hp : 0 < c * (F (rawPowers K ι a b j)).re) :
    ∃ (i : ℤ) (x : E), (stalkOne (rawProduct K ι a b j) i).frobeniusEnd.HasEigenvalue x ∧
      ι x = z ∧ 0 < c * ((((a + b + j.natAbs + 1 : ℕ) : ℤ).negOnePow * i.negOnePow).val : ℝ) := by
  let B := rawProduct K ι a b j
  let ε (r : ℤ) := ((a + b + j.natAbs + 1 : ℕ) : ℤ).negOnePow * r.negOnePow
  let V (r : ℤ) := stalkOne B r
  let t (r : ℤ) (i : ℕ) := ι (LinearMap.trace E _ ((V r).frobeniusEnd ^ i))
  obtain ⟨s, hs⟩ := B.exists_finset_isZero_homologySheaf
  have he : rawPowers K ι a b j = ∑ r ∈ s, ((ε r).val : ℂ) • t r := by
    funext i
    change (-1 : ℂ) ^ (a + b + j.natAbs + 1) * ι (B.traceFunction i (gmPoint K i 1)) = _
    rw [WeilComplex.traceFunction, finsum_eq_sum_of_support_subset _ (s := s)]
    · rw [map_sum, Finset.mul_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [WeilSheaf.traceFunction_eq_trace, finitePoint_one, degree_one, Nat.div_one,
        zsmul_eq_mul, map_mul, map_intCast, Pi.smul_apply, smul_eq_mul]
      unfold ε
      rw [Units.val_mul, Int.coe_negOnePow_natCast, Int.cast_mul, Int.cast_pow, Int.cast_neg,
        Int.cast_one, mul_assoc]
      rfl
    intro r hr
    by_contra hn
    exact hr (by simp only [WeilSheaf.traceFunction_eq_zero_of_isZero _ (hs r hn), smul_zero])
  rw [he, map_sum, Complex.re_sum, Finset.mul_sum] at hp
  have hpos : ∃ i ∈ s, 0 < c * (F (((ε i).val : ℂ) • t i)).re := by
    by_contra! hn
    exact hp.not_ge (Finset.sum_nonpos hn)
  obtain ⟨i, -, hi⟩ := hpos
  rw [map_smul, smul_eq_mul, Complex.mul_re, Complex.intCast_re, Complex.intCast_im, zero_mul,
    sub_zero, ← mul_assoc] at hi
  have ht : 0 ≤ (F (t i)).re ∧ ((F (t i)).re ≠ 0 →
      ∃ x, (V i).frobeniusEnd.HasEigenvalue x ∧ ι x = z) := by
    unfold t
    rw [test_trace ι F _ hf]
    constructor
    · generalize (V i).frobeniusEnd.charpoly.roots = u
      induction u using Multiset.induction_on with
      | empty => simp
      | cons x u ih =>
        rw [Multiset.map_cons, Multiset.sum_cons, Complex.add_re]
        exact add_nonneg (by split <;> simp) ih
    intro hn
    by_contra! h
    apply hn
    rw [Multiset.sum_eq_zero, Complex.zero_re]
    intro v hv
    obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp hv
    exact ite_eq_right (h x ((Module.End.hasEigenvalue_iff_isRoot_charpoly _ _).mpr
      (Polynomial.isRoot_of_mem_roots hx)))
  obtain ⟨x, hx, hz⟩ := ht.2 (right_ne_zero_of_mul hi.ne')
  exact ⟨i, x, hx, hz, pos_of_mul_pos_left hi ht.1⟩

private lemma positive_test (m n : ℕ) (j : ℤ) {z : ℂ} (hz : z ∈ (S m n j).support)
    (F : (ℕ → ℂ) →ₗ[ℂ] ℂ) (hf : ∀ w : ℂ, F (fun i ↦ w ^ i) = if w = z then 1 else 0) :
    0 < ((S m n j) z : ℝ) *
      (F (signedPowers ι (m + n + j.natAbs + 1) (marginalTerms K ι m n j))).re := by
  let c := S m n j
  have he : signedPowers ι (m + n + j.natAbs + 1) (marginalTerms K ι m n j) =
      ∑ w ∈ c.support, (c w : ℂ) • (fun i : ℕ ↦ w ^ i) := by
    funext i
    simp only [signedPowers, marginalSpectrum_powers, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rfl
  rw [he, map_sum]
  simp only [map_smul, smul_eq_mul, hf, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    show z ∈ c.support from hz, ite_true, Complex.intCast_re]
  exact mul_self_pos.mpr (by exact_mod_cast Finsupp.mem_support_iff.mp hz)

/-- Every eigenvalue through the middle degree satisfies the square-root
bound, even in the degrees with negative sign. -/
theorem raw_eigenvalue_through_middle (a b : ℕ) (j : ℤ) (i : ℤ)
    (hi : i < (a + b + j.natAbs : ℕ)) {x : E}
    (hx : (stalkOne (rawProduct K ι a b j) i).frobeniusEnd.HasEigenvalue x) :
    Real.sqrt q * ‖ι x‖ ≤ 1 := by
  have hw : (stalkOne (rawProduct K ι a b j) i).HasWeightsAtMost ι q (-1) := by
    have h := (mixed_rawProduct (K := K) ι a b j i).hasWeightsAtMost
      (WeilSheaf.finitePointOfFieldPoint (gmBasePoint K 1))
    rw [Scheme.Hom.residueCard, degree_one, pow_one, Nat.card_eq_fintype_card] at h
    apply h.mono Fintype.card_pos
    have h' : (i : ℝ) + 1 ≤ ((a + b + j.natAbs : ℕ) : ℝ) := by
      have ht := Int.cast_le (R := ℝ) |>.mpr
        (show i + 1 ≤ ((a + b + j.natAbs : ℕ) : ℤ) by omega)
      simpa only [Int.cast_add, Int.cast_one, Int.cast_natCast] using ht
    linarith
  have he := hw x hx
  rwa [neg_div, Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow, ← one_div,
    le_div_iff₀' (by positivity)] at he

section Small

open FiniteField NecklaceSealing LegendreSymPower MellinSheaf
attribute [local instance] extensionFintype extensionDecidableEq

private lemma moment_empty (hq : q % 4 = 1) :
    momentSeq K ι 0 0 0 = (-1 : ℂ) • (fun i : ℕ ↦ (1 : ℂ) ^ i) := by
  funext i
  rw [Pi.smul_apply, smul_eq_mul, one_pow, mul_one, momentSeq]
  by_cases hi : i = 0
  · subst i
    rw [marginalSpectrum_powers]
    simp only [pow_zero, mul_one, ← Int.cast_sum, marginalSpectrum_mass, rankBound_phase]
    norm_num
  have he := extension_card hq hi
  have : Fact (ringChar (galoisExtension K i) ≠ 2) :=
    ⟨Basic.ringChar_ne_two_of_card_mod_four he⟩
  rw [combinationPowerTrace_extension ι hi]
  norm_num [sumTrace, marginalTerms, chebyshev, phasePower, iteratedMultConv,
    trace_unitComplex, delta]

private lemma phase_gap (hq : q % 4 = 1) {j : ℤ} (hj : j ≠ 0) :
    ∀ z ∈ (S 0 0 j).support, ‖z‖ ≤ 1 / Real.sqrt q := by
  apply (marginalSpectrum_radius_iff ι 0 0 j (by positivity : 0 < 1 / Real.sqrt q)).mpr
  refine ⟨j.natAbs - (1 : ℝ), fun i hi ↦ ?_⟩
  have he := extension_card hq hi
  have : Fact (ringChar (galoisExtension K i) ≠ 2) :=
    ⟨Basic.ringChar_ne_two_of_card_mod_four he⟩
  rw [norm_extension ι _ _ _ hi, div_pow, one_pow, ← div_eq_mul_one_div]
  have ht := norm_phasePower_one ι he j hj
  have hs : Real.sqrt ((q : ℝ) ^ i) = Real.sqrt q ^ i := by
    rw [← Real.sqrt_sq (show 0 ≤ Real.sqrt q ^ i by positivity), ← pow_mul,
      mul_comm i, pow_mul, Real.sq_sqrt (by positivity)]
  rw [ext_card hi, Nat.cast_pow, hs] at ht
  simpa [sumTrace, marginalTerms, chebyshev] using ht

private lemma vanishes_of_gap (m n : ℕ) (j : ℤ) (z : ℂ) (hl : 1 < Real.sqrt q * ‖z‖)
    (F : (ℕ → ℂ) →ₗ[ℂ] ℂ) (hf : ∀ w : ℂ, F (fun i ↦ w ^ i) = if w = z then 1 else 0)
    (hg : ∀ w ∈ (S m n j).support, ‖w‖ ≤ 1 / Real.sqrt q) :
    F (momentSeq K ι m n j) = 0 := by
  let c := S m n j
  have he : momentSeq K ι m n j = ∑ w ∈ c.support, (c w : ℂ) • (fun i : ℕ ↦ w ^ i) := by
    funext i
    simp only [momentSeq, marginalSpectrum_powers, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rfl
  rw [he, map_sum]
  refine Finset.sum_eq_zero fun w hw ↦ ?_
  have hn : w ≠ z := by
    rintro rfl
    exact hl.not_ge ((le_div_iff₀' (by positivity)).mp (hg w hw))
  rw [map_smul, hf, ite_eq_right hn, smul_zero]

private lemma raw_at_most_two (j : ℤ) :
    rawPowers K ι 2 0 j = momentSeq K ι 2 0 j + momentSeq K ι 0 0 j ∧
    rawPowers K ι 0 2 j = momentSeq K ι 0 2 j + momentSeq K ι 0 0 j := by
  let f (x : E) := ((1 : ℤ) : E) * x
  let g (x : E) := ((-1 : ℤ) : E) * x
  let e (k : ℕ) := (-1 : ℂ) ^ (k + j.natAbs + 1)
  have he : e 2 = e 0 := by simp [e, pow_add]
  let u (a b i : ℕ) := (rawProduct K ι a b j).traceFunction i (gmPoint K i 1)
  have h (a b i : ℕ) : e 2 * ι (u a b i) =
      e 2 * ι (f (u a b i) + (g (u 0 0 i) + 0)) + e 0 * ι (f (u 0 0 i) + 0) := by
    simp only [he, f, g, Int.cast_neg, Int.cast_one, one_mul, neg_mul, add_zero, map_add, map_neg]
    ring
  exact ⟨funext (h 2 0), funext (h 0 2)⟩

private lemma raw_single (a b : ℕ) (j : ℤ) (ha : a ≤ 1) (hb : b ≤ 1) :
    rawPowers K ι a b j = momentSeq K ι a b j := by
  funext i
  change _ = (-1 : ℂ) ^ (a + b + j.natAbs + 1) * ι (combinationPowerTrace _ i)
  interval_cases a <;> interval_cases b <;>
    simp [rawPowers, rawProduct, marginalTerms, combinationPowerTrace, chebyshev, prepend,
      iteratedMultConv]

private lemma raw_right_cubic (j : ℤ) :
    momentSeq K ι 0 3 j = rawPowers K ι 0 3 j - momentSeq K ι 0 1 j - momentSeq K ι 0 1 j := by
  let u (b i : ℕ) := (rawProduct K ι 0 b j).traceFunction i (gmPoint K i 1)
  let f (x : E) := ((1 : ℤ) : E) * x
  let g (x : E) := ((-1 : ℤ) : E) * x
  let e (k : ℕ) := (-1 : ℂ) ^ (k + j.natAbs + 1)
  have he : e 3 = e 1 := by
    change (-1 : ℂ) ^ (1 + 2 + j.natAbs + 1) = _
    simp only [e, pow_add]
    ring
  funext i
  change e 3 * ι (f (u 3 i) + (g (u 1 i) + (g (u 1 i) + 0))) =
    e 3 * ι (u 3 i) - e 1 * ι (f (u 1 i) + 0) - e 1 * ι (f (u 1 i) + 0)
  simp only [he, f, g, Int.cast_neg, Int.cast_one, one_mul, neg_mul, add_zero, map_add, map_neg]
  ring

end Small

/-- In the Chebyshev expansion, only the constant term at zero phase can
carry a large root from total degree at most two. Pure cubics at zero phase
are also excluded. -/
def RawCandidate (a b : ℕ) (j : ℤ) (z : ℂ) : Prop :=
  (3 ≤ a + b ∨ (j = 0 ∧ z = 1 ∧ (a = 0 ∨ b = 0) ∧ a + b ≠ 1)) ∧
    (a + b = 3 → min a b = 0 → j ≠ 0)

private lemma candidate_of_nonzero (hq : q % 4 = 1) (a b : ℕ) (j : ℤ) (z : ℂ)
    (hl : 1 < Real.sqrt q * ‖z‖)
    (F : (ℕ → ℂ) →ₗ[ℂ] ℂ) (hf : ∀ w : ℂ, F (fun i ↦ w ^ i) = if w = z then 1 else 0)
    (hn : F (rawPowers K ι a b j) ≠ 0) : RawCandidate a b j z := by
  have h (u v : ℕ) (hp : 0 < u + v)
      (hd : u + v ≤ 2 ∨ (u + v = 3 ∧ min u v = 0 ∧ j = 0)) :
      F (momentSeq K ι u v j) = 0 :=
    vanishes_of_gap ι u v j z hl F hf (marginalSpectrum_through_cubic_axis ι hq u v j hp hd)
  constructor
  · by_cases hd : 3 ≤ a + b
    · exact .inl hd
    have ht : a + b = 0 ∨ a = 2 ∧ b = 0 ∨ a = 0 ∧ b = 2 := by
      by_contra! he
      rw [raw_single ι a b j (by omega) (by omega)] at hn
      exact hn (h a b (by omega) (.inl (by omega)))
    have he : F (momentSeq K ι 0 0 j) ≠ 0 := by
      intro hh
      apply hn
      rcases ht with he | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [show a = 0 by omega, show b = 0 by omega, raw_single ι 0 0 j (by decide) (by decide)]
        exact hh
      · rw [(raw_at_most_two ι j).1, map_add, hh, h 2 0 (by decide) (.inl (by decide)), add_zero]
      rw [(raw_at_most_two ι j).2, map_add, hh, h 0 2 (by decide) (.inl (by decide)), add_zero]
    have hj : j = 0 := by
      by_contra hj
      exact he (vanishes_of_gap ι 0 0 j z hl F hf (phase_gap ι hq hj))
    subst j
    refine .inr ⟨rfl, ?_, by omega, by omega⟩
    by_contra hz
    apply he
    rw [moment_empty ι hq, map_smul, hf, ite_eq_right (Ne.symm hz), smul_zero]
  intro ht hm hj
  subst j
  have he := h a b (by omega) (.inr ⟨ht, hm, rfl⟩)
  rcases (by omega : a = 3 ∧ b = 0 ∨ a = 0 ∧ b = 3) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [(moment_cubics ι 0).1, map_sub, map_sub, h 1 0 (by decide) (.inl (by decide)),
      sub_zero, sub_zero] at he
    exact hn he
  rw [raw_right_cubic, map_sub, map_sub, h 0 1 (by decide) (.inl (by decide)),
    sub_zero, sub_zero] at he
  exact hn he

/-- Any exception to the square-root bound comes from an actual stalk
strictly above the middle degree of one of the indicated raw products.
The sign tracks both the Chebyshev subtractions and the cohomology degree.
The statement applies also to unit roots. -/
theorem marginalSpectrum_large_root (hq : q % 4 = 1) (m n : ℕ) (j : ℤ)
    {z : ℂ} (hz : z ∈ (S m n j).support)
    (hl : 1 < Real.sqrt q * ‖z‖) :
    ∃ (a b r s : ℕ) (i : ℤ) (x : E), a + 2 * r = m ∧ b + 2 * s = n ∧
      RawCandidate a b j z ∧ ((a + b + j.natAbs : ℕ) : ℤ) ≤ i ∧
      (stalkOne (rawProduct K ι a b j) i).frobeniusEnd.HasEigenvalue x ∧ ι x = z ∧
      0 < ((S m n j) z : ℝ) * (-1) ^ (r + s) *
        ((((a + b + j.natAbs + 1 : ℕ) : ℤ).negOnePow * i.negOnePow).val : ℝ) := by
  obtain ⟨F, hf⟩ := exists_power_test fun w ↦ if w = z then 1 else 0
  obtain ⟨d, hd, hp⟩ := positive_member ι _ _ _ F (positive_test ι m n j hz F hf)
  obtain ⟨a, b, r, s, ha, hb, he, hh⟩ := marginal_member ι m n j hd
  have ht : shiftedTrace ι (m + n + j.natAbs + 1) d.2 = rawPowers K ι a b j := by
    funext u
    rw [shiftedTrace, hh, rawPowers, show m + n + j.natAbs + 1 =
      2 * (r + s) + (a + b + j.natAbs + 1) by omega, pow_add, pow_mul]
    simp
  rw [ht, he, Int.cast_pow, Int.cast_neg, Int.cast_one] at hp
  obtain ⟨i, x, hx, hxz, hs⟩ := raw_root_of_positive_test ι a b j _ z F hf hp
  have hn : F (rawPowers K ι a b j) ≠ 0 := by
    intro h
    rw [h, Complex.zero_re, mul_zero] at hp
    exact lt_irrefl _ hp
  refine ⟨a, b, r, s, i, x, ha, hb, candidate_of_nonzero ι hq a b j z hl F hf hn, ?_,
    hx, hxz, hs⟩
  by_contra! hi
  exact hl.not_ge (hxz ▸ raw_eigenvalue_through_middle ι a b j i hi hx)

/-- For interior roots only the upper stalks in the finite Chebyshev
expansion need a weight theorem. Integral weights elsewhere are unnecessary. -/
theorem marginalSpectrum_gap_of_upper_stalks (hq : q % 4 = 1) (m n : ℕ) (j : ℤ)
    (hw : ∀ a b r s : ℕ, a + 2 * r = m → b + 2 * s = n → 3 ≤ a + b →
      (a + b = 3 → min a b = 0 → j ≠ 0) → ∀ i : ℤ,
      ((a + b + j.natAbs : ℕ) : ℤ) ≤ i → ∀ x : E,
      (stalkOne (rawProduct K ι a b j) i).frobeniusEnd.HasEigenvalue x →
      ‖ι x‖ < 1 → ∃ k : ℤ, ‖ι x‖ ^ 2 = (q : ℝ) ^ k)
    {z : ℂ} (hz : z ∈ (S m n j).support) (hi : ‖z‖ < 1) : Real.sqrt q * ‖z‖ ≤ 1 := by
  by_contra! h
  obtain ⟨a, b, r, s, i, x, ha, hb, ⟨hc, he⟩, hd, hx, rfl, -⟩ :=
    marginalSpectrum_large_root ι hq m n j hz h
  have ha' : 3 ≤ a + b := hc.resolve_right fun hh ↦ hi.ne (by rw [hh.2.1, norm_one])
  exact h.not_ge (sqrt_mul_norm_le_one_of_integral_weight Fintype.one_lt_card hi
    (hw a b r s ha hb ha' he i hd x hx hi))

/-- In degrees three and four no contractions can account for an interior
exception. For the pure fifth test at phase zero this holds as well. -/
theorem large_interior_root_top (hq : q % 4 = 1) (m n : ℕ) (j : ℤ)
    (hd : m + n ≤ 4 ∨ m + n = 5 ∧ min m n = 0 ∧ j = 0)
    {z : ℂ} (hz : z ∈ (S m n j).support) (hi : ‖z‖ < 1) (hl : 1 < Real.sqrt q * ‖z‖) :
    ∃ (i : ℤ) (x : E), ((m + n + j.natAbs : ℕ) : ℤ) ≤ i ∧
      (stalkOne (rawProduct K ι m n j) i).frobeniusEnd.HasEigenvalue x ∧ ι x = z ∧
      0 < ((S m n j) z : ℝ) *
        ((((m + n + j.natAbs + 1 : ℕ) : ℤ).negOnePow * i.negOnePow).val : ℝ) := by
  obtain ⟨a, b, r, s, i, x, ha, hb, ⟨hc, he⟩, ht, hx, heq, hs⟩ :=
    marginalSpectrum_large_root ι hq m n j hz hl
  have ha' : 3 ≤ a + b := hc.resolve_right fun hh ↦ hi.ne (by rw [hh.2.1, norm_one])
  obtain ⟨rfl, rfl⟩ : r = 0 ∧ s = 0 := by
    by_contra h
    exact he (by omega) (by omega) (by omega)
  simp only [mul_zero, add_zero] at ha hb
  subst m n
  exact ⟨i, x, ht, hx, heq, by simpa using hs⟩

end Paley.Arithmetic.MellinMultConv

namespace Paley.Arithmetic.MellinMultConv

open QuadraticKummer LegendreSymPower MellinSheaf LegendreSheaf FiniteField
open NecklaceMC MellinModTwoEuler NecklaceSealing

variable {K : Type} [Field K] [Fintype K] [Fact (ringChar K ≠ 2)]
local notation "q" => Fintype.card K
local notation "E" => PadicAlgCl 2
local notation "L" i:max => galoisExtension K i
attribute [local instance] extensionFintype extensionDecidableEq

/-! ## Signed multiplicities and uniform excess on the cubic axes -/

private def powers (s : Multiset ℂ) (i : ℕ) : ℂ := (s.map fun z ↦ z ^ i).sum

private lemma test_powers (F : (ℕ → ℂ) →ₗ[ℂ] ℂ)
    (hf : ∀ z : ℂ, (F (fun i ↦ z ^ i)).re ∈ Set.Icc (0 : ℝ) 1)
    (v : Multiset ℂ) (w : ℂ) :
    (F (fun i ↦ w ^ i * powers v i)).re ∈ Set.Icc (0 : ℝ) v.card := by
  induction v using Multiset.induction_on with
  | empty => simp [powers, ← Pi.zero_def]
  | cons z v ih =>
    have he : (fun i ↦ w ^ i * powers (z ::ₘ v) i) =
        (fun i : ℕ ↦ (w * z) ^ i) + (fun i ↦ w ^ i * powers v i) := by
      funext i
      simp [powers, mul_add, mul_pow]
    rw [he, map_add, Complex.add_re, Multiset.card_cons, Nat.cast_add, Nat.cast_one]
    exact ⟨add_nonneg (hf _).1 ih.1, (add_le_add (hf _).2 ih.2).trans_eq (add_comm _ _)⟩

private lemma test_product (F : (ℕ → ℂ) →ₗ[ℂ] ℂ)
    (hf : ∀ z : ℂ, (F (fun i ↦ z ^ i)).re ∈ Set.Icc (0 : ℝ) 1)
    (u v : Multiset ℂ) :
    0 ≤ (F (fun i ↦ (-1 : ℂ) ^ i * powers u i * powers v i)).re := by
  induction u using Multiset.induction_on with
  | empty => simp [powers, ← Pi.zero_def]
  | cons z u ih =>
    have he : (fun i ↦ (-1 : ℂ) ^ i * powers (z ::ₘ u) i * powers v i) =
        (fun i ↦ (-z) ^ i * powers v i) +
          (fun i ↦ (-1 : ℂ) ^ i * powers u i * powers v i) := by
      funext i
      rw [Pi.add_apply, neg_pow z]
      simp [powers, mul_add, add_mul]
    rw [he, map_add, Complex.add_re]
    exact add_nonneg (test_powers F hf _ _).1 ih

private lemma test_axis (F : (ℕ → ℂ) →ₗ[ℂ] ℂ)
    (hf : ∀ z : ℂ, (F (fun i ↦ z ^ i)).re ∈ Set.Icc (0 : ℝ) 1)
    (u v : Multiset ℂ) (w : ℂ) (hv : v.card = 2) :
    -2 ≤ (F (fun i ↦ (-1 : ℂ) ^ i * ((powers u i - w ^ i) * powers v i +
      6 * ((w ^ 2) ^ i + (w ^ 3) ^ i)))).re := by
  have he : (fun i ↦ (-1 : ℂ) ^ i * ((powers u i - w ^ i) * powers v i +
      6 * ((w ^ 2) ^ i + (w ^ 3) ^ i))) =
      (fun i ↦ (-1 : ℂ) ^ i * powers u i * powers v i) -
        (fun i ↦ (-w) ^ i * powers v i) +
          (6 : ℂ) • ((fun i : ℕ ↦ (-(w ^ 2)) ^ i) + (fun i ↦ (-(w ^ 3)) ^ i)) := by
    funext i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [neg_pow w, neg_pow (w ^ 2), neg_pow (w ^ 3)]
    ring
  rw [he, map_add, map_sub, map_smul, map_add, smul_eq_mul, Complex.add_re, Complex.sub_re,
    Complex.mul_re, Complex.add_re, show (6 : ℂ).re = 6 by norm_num,
    show (6 : ℂ).im = 0 by norm_num, zero_mul, sub_zero]
  have ht := (test_powers F hf v (-w)).2
  rw [hv, Nat.cast_ofNat] at ht
  linarith only [test_product F hf u v, ht, (hf (-(w ^ 2))).1, (hf (-(w ^ 3))).1]

variable (ι : E →+* ℂ)

local notation "Z" m:max n:max j:max => momentSeq K ι m n j

private lemma fibre_power (hq : q % 4 = 1) {i : ℕ} (hi : i ≠ 0) :
    mellinSignedSum (L i) (extension_card hq hi)
      ((quadraticChar (L i)).ringHomComp (Int.castRingHom ℂ)) =
      ι (LinearMap.trace E _ ((fibre K).frobeniusEnd ^ (2 * i))) / (q : ℂ) ^ i := by
  have he := extension_card hq hi
  have hc : ∑ x : L i, (quadraticChar (L i) (x * (1 - x ^ 2)) : ℂ) =
      (LegendreIrred.cubic (-1 : L i) : ℂ) := by
    rw [LegendreIrred.cubic, Int.cast_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [show x * (1 - x ^ 2) = -1 * (x * (x - 1) * (x - -1)) by ring,
      map_mul, Basic.quadraticChar_neg_one_of_card_mod_four he, one_mul]
  have ht := (fibre_traces hq hi).2
  rw [sum_signed_quad he, neg_inj] at ht
  rw [mellinSignedSum_quad_eq he, hc, ← ht, map_sub, map_pow, map_intCast,
    map_mul, map_ofNat, map_natCast, ext_card hi, Nat.cast_pow]
  field_simp

private lemma cubic_families (hq : q % 4 = 1) :
    ∃ u v : Multiset ℂ, u.card = 3 ∧ v.card = 2 ∧
      (∀ (i : ℕ) [Fact (ringChar (L i) ≠ 2)], i ≠ 0 → powers u i = -jacobiPower (L i) ι 4 1) ∧
      ∀ (i : ℕ) (hi : i ≠ 0), powers v i = mellinSignedSum (L i) (extension_card hq hi)
        ((quadraticChar (L i)).ringHomComp (Int.castRingHom ℂ)) := by
  obtain ⟨V, -, hv, he⟩ := phase_stalk_model ι hq 3
  let u := V.frobeniusEnd.charpoly.roots.map ι
  let v := (fibre K).frobeniusEnd.charpoly.roots.map fun x ↦ ι x ^ 2 / (q : ℂ)
  refine ⟨u, v, ?_, ?_, ?_, ?_⟩
  · unfold u
    rw [Multiset.card_map, LinearMap.card_roots_charpoly, hv]
  · unfold v
    rw [Multiset.card_map, LinearMap.card_roots_charpoly]
    exact finrank_stalk_legendreSheaf K 2 _
  · intro i _ hi
    have ht : powers u i = ι (LinearMap.trace E _ (V.frobeniusEnd ^ i)) := by
      simp only [powers, u, LinearMap.trace_pow_eq_sum_pow_roots_charpoly, map_multiset_sum,
        Multiset.map_map, Function.comp_def, map_pow]
    have h := moment_ext (K := K) ι hi 0 0 (↑(3 + 1 : ℕ))
    simp only [sumTrace, marginalTerms, chebyshev, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, trace_phasePower_one] at h
    rw [ht]
    simp only [momentSeq, combinationPowerTrace, marginalTerms, chebyshev, List.map_cons,
      List.map_nil, List.sum_cons, List.sum_nil, he] at h
    norm_num at h
    exact h
  intro i hi
  unfold v
  rw [fibre_power ι hq hi, LinearMap.trace_pow_eq_sum_pow_roots_charpoly, map_multiset_sum,
    powers, Multiset.map_map, Multiset.map_map]
  generalize (fibre K).frobeniusEnd.charpoly.roots = u'
  induction u' using Multiset.induction_on with
  | empty => simp
  | cons x t ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, Multiset.map_cons, Multiset.sum_cons, ih, add_div]
    simp only [Function.comp_apply, map_pow, div_pow, pow_mul]

/-- The two unphased cubic axes have six positive product roots, twelve
boundary roots and only two subtracted roots before cancellation. -/
private lemma cubic_axis_model (hq : q % 4 = 1) (m n : ℕ) (hd : m + n = 3) (hm : min m n = 0) :
    ∃ u v : Multiset ℂ, u.card = 3 ∧ v.card = 2 ∧
      Z m n 0 = fun i ↦ (-1 : ℂ) ^ i * ((powers u i - (q : ℂ)⁻¹ ^ i) * powers v i +
        6 * (((q : ℂ)⁻¹ ^ 2) ^ i + ((q : ℂ)⁻¹ ^ 3) ^ i)) := by
  obtain ⟨u, v, hu, hv, he, hf⟩ := cubic_families ι hq
  refine ⟨u, v, hu, hv, ?_⟩
  funext i
  by_cases hi : i = 0
  · subst i
    rw [momentSeq, marginalSpectrum_powers]
    simp only [powers, pow_zero, mul_one, ← Int.cast_sum, marginalSpectrum_mass]
    rcases (by omega : m = 3 ∧ n = 0 ∨ m = 0 ∧ n = 3) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      norm_num [rankBound, Nat.choose, hu, hv]
  have hq' := extension_card hq hi
  have : Fact (ringChar (L i) ≠ 2) := ⟨Basic.ringChar_ne_two_of_card_mod_four hq'⟩
  have hs : sumTrace ι (marginalTerms (L i) ι m n 0) 1 =
      sumTrace ι (marginalTerms (L i) ι 3 0 0) 1 := by
    rcases (by omega : m = 3 ∧ n = 0 ∨ m = 0 ∧ n = 3) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    exact sumTrace_marginalTerms_comm ι hq' 0 3 0
  rw [moment_ext ι hi, hs, sumTrace_marginalTerms_cubic_axis hq' ι, he i hi, hf i hi,
    ext_card hi, Nat.cast_pow, hd, Int.natAbs_zero, Nat.add_zero, pow_succ (-1 : ℂ) i,
    mul_pow, ← pow_mul ((q : ℂ)⁻¹) 2, mul_comm 2 i,
    pow_mul, ← pow_mul ((q : ℂ)⁻¹) 3, mul_comm 3 i, pow_mul, inv_pow]
  have h : ((-1 : ℂ) ^ i) ^ 3 = (-1 : ℂ) ^ i := by
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  simp only [h]
  field_simp
  ring

/-- Exact signed power sums on the two cubic axes, including power zero.
The two multisets are furnished by the fourth Jacobi model and the
Legendre fibre at −1. -/
theorem cubic_axis_powers (hq : q % 4 = 1) (m n : ℕ) (hd : m + n = 3) (hm : min m n = 0) :
    ∃ u v : Multiset ℂ, u.card = 3 ∧ v.card = 2 ∧ ∀ i : ℕ,
      ι (combinationPowerTrace (marginalTerms K ι m n 0) i) =
        (-1 : ℂ) ^ i * (((u.map fun x ↦ x ^ i).sum - (q : ℂ)⁻¹ ^ i) *
          (v.map fun x ↦ x ^ i).sum + 6 * (((q : ℂ)⁻¹ ^ 2) ^ i + ((q : ℂ)⁻¹ ^ 3) ^ i)) := by
  obtain ⟨u, v, hu, hv, he⟩ := cubic_axis_model ι hq m n hd hm
  refine ⟨u, v, hu, hv, fun i ↦ ?_⟩
  simpa only [momentSeq, hd, Int.natAbs_zero, Nat.add_zero, powers,
    show (-1 : ℂ) ^ (3 + 1) = 1 by norm_num, one_mul] using congrFun he i

/-- Absolute control of the negative multiplicity, including all cancellations. -/
theorem cubic_axis_negative_mass (hq : q % 4 = 1) (m n : ℕ) (hd : m + n = 3)
    (hm : min m n = 0) :
    ∑ z ∈ (marginalSpectrum K ι m n 0).support,
      max 0 (-(marginalSpectrum K ι m n 0 z : ℝ)) ≤ 2 := by
  classical
  let c := marginalSpectrum K ι m n 0
  obtain ⟨F, hf⟩ := exists_power_test fun z ↦ if c z < 0 then 1 else 0
  have ht (z : ℂ) : (F (fun i ↦ z ^ i)).re ∈ Set.Icc (0 : ℝ) 1 := by
    rw [hf]
    split <;> simp
  have he : Z m n 0 = ∑ z ∈ c.support, (c z : ℂ) • (fun i : ℕ ↦ z ^ i) := by
    funext i
    simp only [momentSeq, marginalSpectrum_powers, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rfl
  have hh : ∑ z ∈ c.support, max 0 (-(c z : ℝ)) = -(F (Z m n 0)).re := by
    rw [he, map_sum, Complex.re_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [map_smul, smul_eq_mul, hf]
    split
    next h =>
      have h' : (c z : ℝ) < 0 := by exact_mod_cast h
      rw [mul_one, Complex.intCast_re, max_eq_right (by linarith)]
    next h =>
      have h' : 0 ≤ (c z : ℝ) := by exact_mod_cast not_lt.mp h
      rw [mul_zero, Complex.zero_re, neg_zero, max_eq_left (by linarith)]
  obtain ⟨u, v, -, hv, hu⟩ := cubic_axis_model ι hq m n hd hm
  rw [hu] at hh
  exact hh.le.trans (neg_le.mpr (test_axis F ht u v _ hv))

/-- Uniform spectral excess on both cubic axes at phase zero. -/
theorem spectralExcess_cubic_axis (hq : q % 4 = 1) (m n : ℕ) (hd : m + n = 3)
    (hm : min m n = 0) : spectralExcess q (marginalSpectrum K ι m n 0) ≤ 4 := by
  have h := marginalSpectrum_through_cubic_axis ι hq m n 0 (by omega) (.inr ⟨hd, hm, rfl⟩)
  refine (spectralExcess_le_of_weights _ _ fun z hz ↦
    (le_div_iff₀' (by positivity)).mp (h z hz)).trans ?_
  linarith only [cubic_axis_negative_mass ι hq m n hd hm]

local notation "S₀" m:max n:max j:max => marginalSpectrum K ι m n j
local notation "D" m:max n:max => ((m + 1 : ℝ) * (n + 1 : ℝ))

/-- The pure unphased cubic requires no raw cohomology estimate. The mixed
one requires one exception to the forced spectrum in any bidegree of total
degree four when the usual fourth-degree cutoff does not apply. The extra axis tests
are for balanced phase pairs. -/
theorem remainingMixedHigh_of_fourth_test {C : ℝ} (hq : q % 4 = 1)
    (hC : 0 ≤ C)
    (hc : ∀ m n : ℕ, ∀ j : ℤ, n ≤ m → 0 ≤ j → m + n = 3 → (n ≠ 0 ∨ j ≠ 0) →
      24 * (1 + (3 + C)) * marginalCost m n j < Real.sqrt q →
      rawLoss K ι m n j ≤ C * marginalCost m n j * D m n)
    (h₄ : 24 * (1 + (3 + C)) * 12 < Real.sqrt q →
      ∃ m n : ℕ, m + n = 4 ∧ ∃ z : ℂ, ‖z‖ = 1 ∧ (S₀ m n 0) z ≠ if z = 1 then -1 else 0)
    (hu : ∀ m n : ℕ, n ≤ m → 4 ≤ m + n →
      (24 * (1 + (3 + C)) * marginalCost m n 0 < Real.sqrt q ∨
        ∃ r : ℕ, m = 2 * r ∧ n = 0 ∧
          24 * (1 + (3 + C)) * marginalCost r r 1 < Real.sqrt q) →
      ∀ z ∈ (S₀ m n 0).support, ‖z‖ < 1)
    (he : ∀ m n : ℕ, ∀ j : ℤ, n ≤ m → 0 ≤ j → 4 ≤ m + n →
      24 * (1 + (3 + C)) * marginalCost m n j < Real.sqrt q →
      interiorExcess q (S₀ m n j) ≤ (2 + C) * marginalCost m n j * D m n) :
    RemainingMixedHigh K ι (3 + C) := by
  refine ⟨fun m n j hn hj hm hs ↦ ⟨MiddleWithError.ofNormLe ι ?_⟩⟩
  by_cases ht : m + n = 3
  · by_cases hz : n ≠ 0 ∨ j ≠ 0
    · have hs' : 24 * (1 + (3 + C)) * 12 < Real.sqrt q := by
        refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ (by positivity)) hs
        rcases (by omega : m = 3 ∧ n = 0 ∨ m = 2 ∧ n = 1) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          norm_num [marginalCost] <;> linarith [abs_nonneg (j : ℝ)]
      obtain ⟨u, v, hd, z, hunit, hdiff⟩ := h₄ hs'
      have hi := cubicIndex_eq_zero_of_fourth ι hq u v hd hunit hdiff
      refine (norm_cubic_le_of_no_unit ι m n j hq ht hn
        ((cubicIndex_spec ι hq).2.mp hi m n ht hn j)).trans
        (div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _))
      have hb := hc m n j hn hj ht hz hs
      rw [← Int.cast_natCast j.natAbs, Int.natCast_natAbs, Int.cast_abs]
      rcases (by omega : m = 3 ∧ n = 0 ∨ m = 2 ∧ n = 1) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        norm_num [marginalCost] at hb ⊢ <;>
        linarith only [hb, abs_nonneg (j : ℝ)]
    push Not at hz
    obtain ⟨rfl, rfl⟩ := hz
    have : m = 3 := by omega
    subst m
    refine (norm_sumTrace_cubic_axis hq ι).trans
      (div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _))
    norm_num [marginalCost]
    linarith
  have hd : 4 ≤ m + n := by omega
  have h : ∀ z ∈ (S₀ m n j).support, ‖z‖ < 1 := by
    by_cases hb : j = 0
    · subst j
      exact hu m n hn hd (.inl hs)
    have ha (r : ℕ) (hr : 2 ≤ r) (hr' : r ≤ min m n) :
        ∀ z ∈ (S₀ (2 * r) 0 0).support, ‖z‖ < 1 := by
      refine hu _ _ (by omega) (by omega)
        (.inr ⟨r, rfl, rfl, lt_of_le_of_lt ?_ hs⟩)
      have h₁ : (1 : ℝ) ≤ |(j : ℝ)| := (by exact_mod_cast Int.one_le_abs hb)
      obtain ⟨hrm, hrn⟩ := le_min_iff.mp hr'
      unfold marginalCost
      rw [Int.cast_one, abs_one]
      gcongr
    exact fun _ hz ↦ marginalSpectrum_lt_one_of_even_axis ι hq m n j hb ha hz
  refine (norm_marginal_le_of_spectrum ι m n j).trans
    (div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _))
  rw [excess_eq_interior h]
  have hr : (rankBound m n j : ℝ) ≤ D m n * marginalCost m n j := by
    refine (rankBound_le m n j).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    unfold marginalCost
    linarith [show 0 ≤ (m : ℝ) * (m + 2) by positivity,
      show 0 ≤ (n : ℝ) * (n + 2) by positivity]
  linarith only [hr, he m n j hn hj hd hs, show 0 ≤ D m n by positivity]

end Paley.Arithmetic.MellinMultConv

namespace Paley.Arithmetic.MellinOpenWord

open AppendixAAdmissible MellinMultConv Paley.Tree Paley.Spectral
open Paley.FreeProb.Row5DetRuleAndCenterComplete
open scoped Matrix

/-! ## Alternating conference chains and single Mellin insertions -/

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
local notation "q" => Fintype.card K
local notation "E" => PadicAlgCl 2
local notation "χ" => MulChar.ringHomComp (quadraticChar K) (Int.castRingHom ℂ)
local notation "D" => maskMat K true false
local notation "U" => confTorusOp K

private lemma mask_sq : D * D = 1 := by
  rw [maskMat, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext x
  simp only [maskVal, ite_true, Bool.false_eq_true, ite_false, mul_one]
  rw [← sq]
  exact_mod_cast quadraticChar_sq_one x.ne_zero

private def step (K : Type) [Field K] [Fintype K] [DecidableEq K] (e : Bool) :=
  if e then confTorusOp K * maskMat K true false else maskMat K true false * confTorusOp K

private def alt (e : Bool) (k : ℕ) : List (Fin 4) :=
  if e then altWordList 0 2 k else altWordList 2 0 k

private lemma alt_factor (e : Bool) (k : ℕ) :
    confWordMat K (alt e k) * D ^ k = step K e ^ k := by
  induction k using Nat.twoStepInduction with
  | zero => cases e <;> simp [alt, altWordList, confWordMat]
  | one =>
    cases e <;> simp only [alt, altWordList, confWordMat, Matrix.mul_one,
      step, Bool.false_eq_true, ↓reduceIte, pow_one, confLetter, maskOf_two, maskOf_zero,
      Matrix.one_mul, Matrix.mul_assoc, mask_sq]
  | more k ih _ =>
    have h : confWordMat K (alt e (k + 2)) = step K e ^ 2 * confWordMat K (alt e k) := by
      cases e <;> simp only [alt, altWordList, confWordMat, step, sq,
        Bool.false_eq_true, ↓reduceIte, confLetter, maskOf_two, maskOf_zero,
        Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
    rw [h, pow_add, sq D, mask_sq, Matrix.mul_one, Matrix.mul_assoc, ih, ← pow_add, add_comm 2]

private def phase (hq : q % 4 = 1) (e : Bool) (η : MulChar K ℂ) : ℂ :=
  jacobiPhase K hq (if e then η * χ else η)

private lemma step_entry (hq : q % 4 = 1) (e : Bool) (t y : Kˣ) :
    (step K e (y * t⁻¹) y : ℂ) =
      (if e then χ t.val else 1) * (χ (1 - t.val) / (Real.sqrt q : ℂ)) := by
  let x := y * t⁻¹
  have hx : x.val - y.val = x.val * (1 - t.val) := by
    rw [mul_sub, mul_one, ← Units.val_mul, show x * t = y by simp [x]]
  have hs : (quadraticChar K x.val : ℂ) * quadraticChar K x.val = 1 := by
    rw [← sq]
    exact_mod_cast quadraticChar_sq_one x.ne_zero
  have hy : quadraticChar K y.val = quadraticChar K x.val * quadraticChar K t.val := by
    rw [← map_mul, ← Units.val_mul, show x * t = y by simp [x]]
  change (step K e x y : ℂ) = _
  cases e <;> simp only [step, Bool.false_eq_true, ↓reduceIte, maskMat, Matrix.mul_diagonal,
    Matrix.diagonal_mul, maskVal, mul_one, AppendixASheaf.confTorusOp_apply hq, hx, map_mul, hy,
    MulChar.ringHomComp_apply, eq_intCast, Complex.ofReal_mul, Complex.ofReal_inv,
    Complex.ofReal_intCast, Int.cast_mul] <;> rw [div_eq_mul_inv] <;>
    ring_nf <;> rw [← sq] at hs <;> rw [hs] <;> ring

variable [Fact (ringChar K ≠ 2)] (ι : E →+* ℂ)

include ι in
private lemma phase_action (hq : q % 4 = 1) (e : Bool) (η : MulChar K ℂ) (x y : Kˣ) :
    ∑ z : Kˣ, η (x.val / z.val) * (step K e z y : ℂ) =
      η (x.val / y.val) * phase hq e η := by
  rw [phase, ← mellinTransform_jacobiKernel ι hq, LegendreSymPower.mellinTransform,
    Finset.mul_sum]
  symm
  refine Fintype.sum_equiv ((Equiv.inv Kˣ).trans (Equiv.mulLeft y)) _ _ fun t ↦ ?_
  rw [show ((Equiv.inv Kˣ).trans (Equiv.mulLeft y)) t = y * t⁻¹ from rfl,
    step_entry hq, trace_jacobiKernel, show x.val / (y * t⁻¹).val = x.val / y.val * t.val by
      simp [div_eq_mul_inv, mul_comm, mul_left_comm], map_mul]
  cases e <;> simp only [Bool.false_eq_true, ↓reduceIte, MulChar.mul_apply] <;> ring

private def fourier (f : MulChar K ℂ → ℂ) : Matrix Kˣ Kˣ ℝ :=
  let _ := mulCharFintype K
  Matrix.of fun x y ↦ ((Fintype.card Kˣ : ℂ)⁻¹ * ∑ η, f η * η (x.val / y.val)).re

include ι in
private lemma fourier_step (hq : q % 4 = 1) (e : Bool) (f : MulChar K ℂ → ℂ) :
    fourier f * step K e = fourier (fun η ↦ f η * phase hq e η) := by
  let _ := mulCharFintype K
  ext x y
  have hr (z : ℂ) (r : ℝ) : z.re * r = (z * (r : ℂ)).re := by simp
  rw [Matrix.mul_apply]
  simp only [fourier, Matrix.of_apply, hr, ← Complex.re_sum,
    mul_assoc, ← Finset.mul_sum]
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [mul_assoc, ← Finset.mul_sum, phase_action ι hq, mul_comm (phase hq e _)]

include ι in
private lemma fourier_alt (hq : q % 4 = 1) (a b : ℕ) (e : Bool) (k : ℕ) :
    mellinOp K hq a b * confWordMat K (alt e k) * D ^ k =
      fourier (fun η ↦ (mellinMult K hq a b η : ℂ) * phase hq e η ^ k) := by
  rw [Matrix.mul_assoc, alt_factor]
  induction k with
  | zero =>
    simp only [pow_zero, mul_one]
    rfl
  | succ k ih =>
    rw [pow_succ, ← Matrix.mul_assoc, ih, fourier_step ι hq]
    simp [pow_succ, mul_assoc]

omit [Fact (ringChar K ≠ 2)] in
private lemma phase_real (hq : q % 4 = 1) (e : Bool) (η : MulChar K ℂ) (k : ℕ) :
    (phase hq e η ^ k).re = (jacobiPhase K hq η ^ k).re := by
  cases e
  · rfl
  have h : (starRingEnd ℂ) (jacobiPhase K hq η) = phase hq true η := by
    rw [jacobiPhase, map_div₀, jacobi_conj, jacobi_inv_twist hq, Complex.conj_ofReal]
    rfl
  rw [← h, ← map_pow, Complex.conj_re]

private lemma fourier_diag (hq : q % 4 = 1) (a b : ℕ) (e : Bool) (k : ℕ) (x : Kˣ) :
    fourier (fun η ↦ (mellinMult K hq a b η : ℂ) * phase hq e η ^ k) x x =
      (sumTrace ι (marginalTerms K ι a b k) 1).re := by
  let _ := mulCharFintype K
  have hc : Fintype.card (MulChar K ℂ) = Fintype.card Kˣ := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
    exact MulChar.card_eq_card_units_of_hasEnoughRootsOfUnity K ℂ
  have hr (r : ℝ) (z : ℂ) : ((r : ℂ) * z).re = r * z.re := by simp
  have h := congrArg Complex.re (real_test_average ι hq a b k)
  rw [hc, Complex.ofReal_re, ← Complex.ofReal_natCast, hr] at h
  simp only [fourier, Matrix.of_apply, div_self x.ne_zero, map_one, mul_one,
    ← Complex.ofReal_natCast, ← Complex.ofReal_inv, hr, Complex.re_sum,
    phase_real]
  change (Fintype.card Kˣ : ℝ)⁻¹ * (∑ η : MulChar K ℂ, realTest a b
    (mellinSignedSum K hq η).re (mellinSignedSum K hq (η * χ)).re *
    (jacobiPhase K hq η ^ k).re) = _
  rw [h, inv_mul_cancel_left₀ (by positivity)]

omit [Fact (ringChar K ≠ 2)] in
private lemma abs_mask (b c : Bool) (x : Kˣ) : |maskVal K b c x| ≤ 1 := by
  have h (a : Bool) (t : K) : |if a then (quadraticChar K t : ℝ) else 1| ≤ 1 := by
    cases a
    · simp
    exact Paley.FreeProb.Row5FiniteFieldChart.abs_quadraticChar_le_one _
  rw [maskVal, abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (h _ _)).trans (h _ _)

omit [Fact (ringChar K ≠ 2)] in
private lemma abs_mask_pow (k : ℕ) (x : Kˣ) : |(maskVal K true false ^ k) x| = 1 := by
  rw [Pi.pow_apply, abs_pow]
  rcases quadraticChar_dichotomy x.ne_zero with h | h <;> simp [maskVal, h]

private lemma abs_alt (hq : q % 4 = 1) (a b : ℕ) (e : Bool) (k : ℕ) (x y : Kˣ) :
    |(mellinOp K hq a b * confWordMat K (alt e k)) x y| =
      |fourier (fun η ↦ (mellinMult K hq a b η : ℂ) * phase hq e η ^ k) x y| := by
  obtain ⟨ι⟩ := PadicAlgCl.nonempty_ringHom_complex 2
  rw [← fourier_alt ι hq, maskMat, Matrix.diagonal_pow, Matrix.mul_diagonal, abs_mul,
    abs_mask_pow, mul_one]

omit [Fact (ringChar K ≠ 2)] in
private lemma alt_of_reduced : ∀ w : List (Fin 4), ReducedWord w →
    (∀ d ∈ w, d = 0 ∨ d = 2) → ∃ e, w = alt e w.length
  | [], _, _ => ⟨true, rfl⟩
  | [a], _, h => by
    rcases h a (by simp) with rfl | rfl
    · exact ⟨true, rfl⟩
    · exact ⟨false, rfl⟩
  | a :: b :: w, hr, h => by
    obtain ⟨hab, hred⟩ := hr
    obtain ⟨e, he⟩ := alt_of_reduced (b :: w) hred fun d hd ↦ h d (List.mem_cons_of_mem a hd)
    have hb : b = if e then 0 else 2 := by
      cases e <;> exact (List.cons.inj he).1
    refine ⟨!e, ?_⟩
    simp only [List.length_cons] at he ⊢
    rw [he]
    have hne : b ≠ a := fun h ↦ hab (by simp [h])
    rcases h a (by simp) with rfl | rfl <;> cases e <;> first | rfl | simp_all

/-- On either alternating chain, the absolute diagonal of a Mellin insertion
is exactly the real part of the corresponding marginal in absolute value. -/
theorem abs_mellin_conf_diag (hq : q % 4 = 1) (a b : ℕ) (w : List (Fin 4))
    (hr : ReducedWord w) (hw : ∀ d ∈ w, d = 0 ∨ d = 2) (x : Kˣ) :
    |(mellinOp K hq a b * confWordMat K w) x x| =
      |(sumTrace ι (marginalTerms K ι a b w.length) 1).re| := by
  obtain ⟨e, he⟩ := alt_of_reduced w hr hw
  conv_lhs => rw [he, abs_alt hq, fourier_diag ι hq]

private lemma abs_ratio (hq : q % 4 = 1) (a b : ℕ) (w : List (Fin 4))
    (hr : ReducedWord w) (hw : ∀ d ∈ w, d = 0 ∨ d = 2) (x t : Kˣ) :
    |(mellinOp K hq a b * confWordMat K w) x (t⁻¹ * x)| =
      |(mellinOp K hq a b * confWordMat K w) t 1| := by
  obtain ⟨e, he⟩ := alt_of_reduced w hr hw
  rw [he, abs_alt hq, abs_alt hq]
  simp only [fourier, Matrix.of_apply, Units.val_one, div_one,
    show x.val / (t⁻¹ * x).val = t.val by
      rw [Units.val_mul, Units.val_inv_eq_inv_val]; field_simp]

section Permutation

omit [Fact (ringChar K ≠ 2)]

/-- A nonidentity mark permutation agrees with a prescribed dilation on
at most two points. This also counts ratios far from the diagonal. -/
theorem card_perm_ratio_le_two (π : Equiv.Perm (Fin 3)) (hπ : π ≠ 1) (t : Kˣ) :
    (Finset.univ.filter fun x : Kˣ ↦
      pgl2Act (Quartet.permPGL π) (some x.val) = some (t * x).val).card ≤ 2 := by
  by_contra! h
  obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := Finset.two_lt_card.mp h
  let G := Matrix.GeneralLinearGroup.mkOfDetNeZero !![t.val, 0; 0, 1] (by simp)
  let g := Matrix.ProjGenLinGroup.mk G
  have hg (x : K) : pgl2Act g (some x) = some (t.val * x) := by
    rw [show g = Matrix.ProjGenLinGroup.mk G from rfl,
      AppendixASheaf.pgl2Act_mk_some _ _ (by simp [G])]
    simp [G]
  have hn : ∀ {u v : Kˣ}, u ≠ v → (some u.val : Option K) ≠ some v.val :=
    fun huv h ↦ huv (Units.ext (Option.some_inj.mp h))
  have he : Quartet.permPGL (K := K) π = g := by
    apply pgl2Act_eq_of_eq_three (hn hab) (hn hac) (hn hbc)
    · rw [hg, (Finset.mem_filter.mp ha).2, Units.val_mul]
    · rw [hg, (Finset.mem_filter.mp hb).2, Units.val_mul]
    · rw [hg, (Finset.mem_filter.mp hc).2, Units.val_mul]
  have h₀ : π 0 = 0 := by
    apply Quartet.refMark_injective (K := K)
    rw [← Quartet.pgl2Act_permPGL, he]
    exact AppendixASheaf.pgl2Act_mk_none G (by simp [G])
  have h₁ : π 1 = 1 := by
    apply Quartet.refMark_injective (K := K)
    rw [← Quartet.pgl2Act_permPGL, he]
    change pgl2Act g (some 0) = some 0
    rw [hg, mul_zero]
  have h₂ : π 2 = 2 := by
    have ha := π.injective.ne (by decide : (2 : Fin 3) ≠ 0)
    have hb := π.injective.ne (by decide : (2 : Fin 3) ≠ 1)
    rw [h₀] at ha
    rw [h₁] at hb
    omega
  exact hπ (Equiv.ext fun i ↦ by fin_cases i <;> assumption)

private lemma column_bound {A : Matrix Kˣ Kˣ ℝ} {B : ℝ} (h : Quartet.matOpNormLe A B) :
    ∑ t, |A t 1| ≤ Real.sqrt (Fintype.card Kˣ) * B := by
  have he := h.2 (Pi.single 1 1)
  rw [Matrix.mulVec_single_one, single_dotProduct, Pi.single_eq_same, mul_one, mul_one] at he
  have hc := Quartet.abs_dotProduct_le_sqrt (fun _ : Kˣ ↦ (1 : ℝ)) (fun x ↦ |A x 1|)
  simp only [dotProduct, one_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_one, ← abs_mul, abs_of_nonneg (mul_self_nonneg (_ : ℝ))] at hc
  refine (le_abs_self _).trans (hc.trans (mul_le_mul_of_nonneg_left ?_ (by positivity)))
  exact (Real.sqrt_le_sqrt he).trans_eq (Real.sqrt_sq h.1)

private lemma perm_trace_bound {A : Matrix Kˣ Kˣ ℝ} {B : ℝ} (h : Quartet.matOpNormLe A B)
    (hr : ∀ x t : Kˣ, |A x (t⁻¹ * x)| = |A t 1|) (d : Fin 4)
    (π : Equiv.Perm (Fin 3)) (hπ : π ≠ 1) :
    |(A * maskOf K d * permTorusMat K π).trace| ≤ 2 * (Real.sqrt (Fintype.card Kˣ) * B) := by
  let P (x t : Kˣ) := pgl2Act (Quartet.permPGL π) (some x.val) = some (t⁻¹ * x).val
  let : DecidableRel P := fun _ _ ↦ inferInstanceAs (Decidable (_ = _))
  change |∑ x, ∑ y, (A * maskOf K d) x y * permTorusMat K π y x| ≤ _
  refine le_trans (b := ∑ x, ∑ t, if P x t then |A t 1| else 0) ?_ ?_
  · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ ↦ ?_)
    rw [← Fintype.sum_equiv ((Equiv.inv Kˣ).trans (Equiv.mulRight x))
      (fun t ↦ (A * maskOf K d) x (t⁻¹ * x) * permTorusMat K π (t⁻¹ * x) x)
      _ (fun _ ↦ rfl)]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun t _ ↦ ?_)
    rw [maskOf, maskMat, Matrix.mul_diagonal, AppendixAS3.permTorusMat_apply]
    by_cases hp : P x t
    · rw [ite_eq_left hp, ite_eq_left hp, mul_one, abs_mul, hr]
      exact mul_le_of_le_one_right (abs_nonneg _) (abs_mask _ _ _)
    rw [ite_eq_right hp, ite_eq_right hp, mul_zero, abs_zero]
  rw [Finset.sum_comm]
  refine le_trans (b := 2 * ∑ t, |A t 1|) ?_
    (mul_le_mul_of_nonneg_left (column_bound h) (by norm_num))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun t _ ↦ ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_perm_ratio_le_two π hπ t⁻¹)
    (abs_nonneg _)

end Permutation

open Paley.FreeProb.Row5PunctureAndRuleCombinatorics NonRetainedDetSheafPush

/-- The quadratic mask contributed by the alternating chain is nontrivial
exactly in odd length. Combine it with the terminal mask. -/
def residualMask (w : List (Fin 4)) (d : Fin 4) : Fin 4 :=
  if Even w.length then d else xorFin4 2 d

omit [Fact (ringChar K ≠ 2)] in
private lemma residual_matrix (w : List (Fin 4)) (d : Fin 4) :
    D ^ w.length * maskOf K d = maskOf K (residualMask w d) := by
  have hs : D ^ 2 = 1 := by rw [sq, mask_sq]
  unfold residualMask
  split
  next h =>
    obtain ⟨n, hn⟩ := h
    rw [hn, ← two_mul, pow_mul, hs, one_pow, Matrix.one_mul]
  next h =>
    obtain ⟨n, hn⟩ := Nat.not_even_iff_odd.mp h
    rw [hn, pow_succ, pow_mul, hs, one_pow, Matrix.one_mul, maskOf, maskMat_mul_maskMat,
      maskOf, fin4ToMask_xorFin4, Bool.false_and,
      ite_eq_right (by decide : ¬ false = true), sub_zero]
    rfl

private lemma phase_diag (hq : q % 4 = 1) (a b : ℕ) (w : List (Fin 4))
    (hr : ReducedWord w) (hw : ∀ d ∈ w, d = 0 ∨ d = 2) (x : Kˣ) :
    (mellinOp K hq a b * confWordMat K w * D ^ w.length) x x =
      (sumTrace ι (marginalTerms K ι a b w.length) 1).re := by
  obtain ⟨e, he⟩ := alt_of_reduced w hr hw
  have hh := fourier_alt ι hq a b e w.length
  rw [← he] at hh
  rw [hh, fourier_diag ι hq]

/-- Exact trace for identity mark permutation. The terminal mask can cancel
the entire main term, even in high Mellin degree. -/
theorem trace_mellin_conf_mask (hq : q % 4 = 1) (a b : ℕ) (w : List (Fin 4))
    (hr : ReducedWord w) (hw : ∀ d ∈ w, d = 0 ∨ d = 2) (d : Fin 4) :
    (mellinOp K hq a b * confWordMat K w * maskOf K d).trace =
      (sumTrace ι (marginalTerms K ι a b w.length) 1).re *
        (maskOf K (residualMask w d)).trace := by
  have hs : D ^ w.length * D ^ w.length = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, sq, mask_sq, one_pow]
  have he : maskOf K d = D ^ w.length * maskOf K (residualMask w d) := by
    rw [← residual_matrix, ← Matrix.mul_assoc, hs, Matrix.one_mul]
  conv_lhs => rw [he, ← Matrix.mul_assoc]
  rw [Matrix.trace, Matrix.trace, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hm (A : Matrix Kˣ Kˣ ℝ) (e : Fin 4) :
      (A * maskOf K e) x x = A x x * maskOf K e x x := by
    rw [maskOf, maskMat, Matrix.mul_diagonal, Matrix.diagonal_apply_eq]
  rw [Matrix.diag_apply, Matrix.diag_apply, hm, phase_diag ι hq a b w hr hw]

local notation "B" a:max b:max => (((a : ℝ) + 1) * ((b : ℝ) + 1))

omit [Fact (ringChar K ≠ 2)] in
private lemma op_bound (hq : q % 4 = 1) (a b : ℕ) :
    Quartet.matOpNormLe (mellinOp K hq a b) (B a b) := by
  simpa using matOpNormLe_mellinOp hq (norm_mellinSignedSum_le_two hq) a b

/-- The cases in which the unmasked diagonal requires no higher mixed estimate. -/
def Covered (a b : ℕ) (nf : DetNormalForm) : Prop :=
  nf.perm ≠ 1 ∨ residualMask nf.confWord nf.mask ≠ 0 ∨
    (0 < a + b ∧ (a + b ≤ 2 ∨ (a + b = 3 ∧ min a b = 0 ∧ nf.confWord = [])))

private lemma abs_trace_nf (hq : q % 4 = 1) (a b : ℕ) (nf : DetNormalForm)
    (hr : ReducedWord nf.confWord) (hw : ∀ d ∈ nf.confWord, d = 0 ∨ d = 2)
    (hc : Covered a b nf) :
    |(mellinOp K hq a b * nfMat K nf).trace| ≤
      16 * (1 + (nf.confWord.length : ℝ)) * B a b * Real.sqrt q := by
  obtain ⟨ι⟩ := PadicAlgCl.nonempty_ringHom_complex 2
  have hop : Quartet.matOpNormLe (mellinOp K hq a b * confWordMat K nf.confWord) (B a b) := by
    simpa using Quartet.matOpNormLe_mul (op_bound hq a b) (matOpNormLe_confWordMat hq nf.confWord)
  have hb : 1 ≤ B a b := one_le_mul_of_one_le_of_one_le (by simp) (by simp)
  have hs : 1 ≤ Real.sqrt q := by
    rw [Real.le_sqrt (by norm_num) (by positivity), one_pow]
    exact_mod_cast Fintype.card_pos
  have hh : 2 * B a b * Real.sqrt q ≤
      16 * (1 + (nf.confWord.length : ℝ)) * B a b * Real.sqrt q := by
    gcongr
    linarith [Nat.cast_nonneg (α := ℝ) nf.confWord.length]
  rw [nfMat, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
  by_cases hp : nf.perm = 1
  · rw [hp, AppendixAS3.permTorusMat_one_eq, Matrix.mul_one,
      trace_mellin_conf_mask ι hq a b _ hr hw, abs_mul]
    rcases hc with h | h | ⟨h, hd⟩
    · exact (h hp).elim
    · have hd := hop.abs_dotProduct_mulVec_le (Pi.single 1 1) (Pi.single 1 1)
      simp only [Matrix.mulVec_single_one, single_dotProduct, Matrix.col_apply, Pi.single_eq_same,
        mul_one, one_mul, Real.sqrt_one] at hd
      rw [abs_mellin_conf_diag ι hq a b _ hr hw] at hd
      refine (mul_le_mul hd (abs_trace_maskOf_le hq h) (abs_nonneg _) hop.1).trans (le_trans ?_ hh)
      nlinarith [mul_le_mul_of_nonneg_left hs hop.1]
    have ht := norm_sumTrace_through_cubic_axis ι hq a b (nf.confWord.length : ℤ) h
      (hd.imp_right fun ⟨ha, hm, he⟩ ↦ ⟨ha, hm, by simp [he]⟩)
    rw [Int.cast_natCast, abs_of_nonneg (by positivity)] at ht
    have hm : |(maskOf K (residualMask nf.confWord nf.mask)).trace| ≤ q := by
      rw [maskOf, maskMat, Matrix.trace_diagonal]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum
        fun x _ ↦ abs_mask _ _ x).trans ?_)
      simp [Fintype.card_units]
    refine (mul_le_mul ((Complex.abs_re_le_norm _).trans ht) hm (abs_nonneg _)
      (by positivity)).trans ?_
    conv_lhs => arg 2; rw [← Real.sq_sqrt (by positivity : (0 : ℝ) ≤ q)]
    rw [sq, ← mul_assoc, div_mul_cancel₀ _ (by positivity)]
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) hb) (by positivity)
  refine (perm_trace_bound hop (abs_ratio hq _ _ _ hr hw) nf.mask nf.perm hp).trans ?_
  rw [mul_comm (Real.sqrt _), ← mul_assoc]
  refine le_trans ?_ hh
  gcongr
  rw [Fintype.card_units]
  exact Nat.sub_le _ _

omit [Fact (ringChar K ≠ 2)]

private lemma normalize_trace (hq : q % 4 = 1) {s A R : ℝ}
    (ha : 0 ≤ A) (hr : 0 ≤ R) (h : |s| ≤ A * Real.sqrt q + R) :
    |s / (Fintype.card Kˣ : ℝ)| ≤ (2 * A + R) / Real.sqrt q := by
  have hq' : 5 ≤ (q : ℝ) := by exact_mod_cast Basic.card_ge_five_of_card_mod_four hq
  have hs := Real.sq_sqrt (show 0 ≤ (q : ℝ) by positivity)
  have ht : Real.sqrt q ≤ (q : ℝ) - 1 := by nlinarith
  rw [Fintype.card_units, Nat.cast_sub Fintype.one_lt_card.le, Nat.cast_one, abs_div,
    abs_of_pos (by linarith : 0 < (q : ℝ) - 1), div_le_div_iff₀ (by linarith) (by positivity)]
  refine (mul_le_mul_of_nonneg_right h (Real.sqrt_nonneg _)).trans ?_
  rw [add_mul, mul_assoc, ← sq, hs, add_mul]
  exact add_le_add (by nlinarith) (mul_le_mul_of_nonneg_left ht hr)

private lemma growth (a b n : ℕ) :
    2 * (16 * (1 + (n : ℝ)) * B a b) + B a b * (22 * (n : ℝ) ^ 2) ≤
      54 * 4 ^ (n + (OpenLetter.mellin a b).complexity) := by
  have h (k : ℕ) : (k : ℝ) + 1 ≤ 2 ^ k := by
    exact_mod_cast Nat.lt_pow_self (n := k) (show 1 < 2 by decide)
  have hd : B a b ≤ 4 ^ (OpenLetter.mellin a b).complexity := by
    refine (mul_le_mul (h a) (h b) (by positivity) (by positivity)).trans ?_
    rw [← pow_add]
    apply le_trans (pow_le_pow_left₀ (by norm_num) (by norm_num : (2 : ℝ) ≤ 4) (a + b))
    apply pow_le_pow_right₀ (by norm_num)
    simp only [OpenLetter.complexity]
    split_ifs <;> omega
  have hn : (n : ℝ) ^ 2 ≤ 4 ^ n ∧ 1 + (n : ℝ) ≤ 4 ^ n := by
    have he : ((n : ℝ) + 1) ^ 2 ≤ 4 ^ n := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, mul_comm 2, pow_mul]
      gcongr
      exact h n
    constructor <;> nlinarith [Nat.cast_nonneg (α := ℝ) n]
  rw [pow_add]
  calc
    _ ≤ (2 : ℝ) * (16 * 4 ^ n * 4 ^ (OpenLetter.mellin a b).complexity) +
        4 ^ (OpenLetter.mellin a b).complexity * (22 * 4 ^ n) := by
      gcongr 2 * (16 * ?_ * ?_) + ?_ * (22 * ?_) <;> first | exact hn.2 | exact hn.1
    _ = _ := by ring

/-- The open-word estimate with explicit constants for a single Mellin insertion.
The two outside words may have any length. Only their cyclic product is tested.
All masks and permutations are allowed in degree one or two. -/
theorem abs_openPathNormTrace_single_mellin (hq : q % 4 = 1)
    (g₁ g₂ : List DetLetter) (a b : ℕ)
    (hw : ∀ d ∈ (detNormalForm (g₂ ++ g₁)).confWord, d = 0 ∨ d = 2)
    (hc : Covered a b (detNormalForm (g₂ ++ g₁))) :
    let w := g₁.map OpenLetter.det ++ [.mellin a b] ++ g₂.map OpenLetter.det
    |openPathNormTrace K hq w| ≤ 54 * 4 ^ wordComplexity w / Real.sqrt q := by
  have : Fact (ringChar K ≠ 2) := ⟨Basic.ringChar_ne_two_of_card_mod_four hq⟩
  let g := g₂ ++ g₁
  have ht := abs_trace_nf hq a b (detNormalForm g) (detNormalForm_reduced g) hw hc
  have hr := abs_trace_sub_le_of_near ((near_evalDetPath_nfMat hq g).mul_left
    (op_bound hq a b))
  have hl : ((detNormalForm g).confWord.length : ℝ) ≤ g.length := by
    exact_mod_cast length_detNormalForm_confWord_le g
  have hlen (l : List DetLetter) : wordComplexity (l.map OpenLetter.det) = l.length := by
    induction l with
    | nil => rfl
    | cons d l ih => rw [List.map_cons, wordComplexity_cons, ih, List.length_cons, add_comm]; rfl
  dsimp only [openPathNormTrace]
  rw [evalOpenPath_append, evalOpenPath_append, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
    Matrix.trace_mul_comm, ← evalOpenPath_append, ← List.map_append,
    wordComplexity_append, wordComplexity_append, hlen, hlen, wordComplexity_cons,
    wordComplexity_nil, show g₁.length + ((OpenLetter.mellin a b).complexity + 0) + g₂.length =
      g.length + (OpenLetter.mellin a b).complexity by simp [g]; omega]
  simp only [evalOpenPath, evalOpenLetter, Matrix.mul_one]
  refine le_trans ?_ (div_le_div_of_nonneg_right (growth a b g.length) (by positivity))
  apply normalize_trace hq (by positivity) (by positivity)
  have h (X Y : ℝ) {u v : ℝ} (h₁ : |X - Y| ≤ v) (h₂ : |Y| ≤ u) : |X| ≤ u + v := by
    linarith only [abs_sub_abs_le_abs_sub X Y, h₁, h₂]
  refine (h _ _ hr ht).trans ?_
  gcongr

/-- In particular the first Mellin insertion admits all terminal masks
and permutations subject only to the conference labels of the cyclic gap. -/
theorem abs_openPathNormTrace_mellin_one_zero (hq : q % 4 = 1)
    (g₁ g₂ : List DetLetter)
    (hw : ∀ d ∈ (detNormalForm (g₂ ++ g₁)).confWord, d = 0 ∨ d = 2) :
    let w := g₁.map OpenLetter.det ++ [.mellin 1 0] ++ g₂.map OpenLetter.det
    |openPathNormTrace K hq w| ≤ 54 * 4 ^ wordComplexity w / Real.sqrt q :=
  abs_openPathNormTrace_single_mellin hq g₁ g₂ 1 0 hw (.inr (.inr ⟨by decide, .inl (by decide)⟩))

end Paley.Arithmetic.MellinOpenWord
