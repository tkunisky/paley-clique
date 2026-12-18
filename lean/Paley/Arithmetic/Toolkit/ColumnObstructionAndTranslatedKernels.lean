/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.Toolkit.TameFourierLisseness
public import Paley.Arithmetic.LegendreSecondMoment
import Paley.Arithmetic.Toolkit.MellinMultiStep
import Paley.Arithmetic.NecklaceRankInduction
import all Paley.Arithmetic.MellinPhaseAndMixed
import all Paley.Arithmetic.NecklaceLocalFourier
import all Paley.Arithmetic.NecklaceKatzSealing
import all Paley.Arithmetic.Toolkit.TameFourierLisseness
import all Paley.Arithmetic.LegendreSeedFlatLines
import all Paley.Arithmetic.LegendreSymPowerEuler
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Column obstructions and moving kernels

A contraction with small Gram defect cannot have many columns close to a fixed
low-dimensional space. Mask and permutation words at fixed symmetric degree give
at most four traces. The conference preparations below instead move a puncture
with the column.

We keep the Legendre base as the source of the open immersion and multiply
the immersion by the column parameter. Dilation preserves each line in
frequency space, so the line-sum argument for Fourier lisseness applies.
Traces over the quartic extension distinguish the rank-two direct images.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

noncomputable section

namespace Paley.Arithmetic.AppendixAColumnL2

open Matrix AlgebraicGeometry CategoryTheory WeilSheaf FiniteField
open AppendixAAdmissible AppendixASheaf AppendixAS3 AppendixAL2 AppendixATameFourier
open TameCurveBound LegendreSheaf LegendreSymPower
open Paley.FreeProb.Row5PunctureAndRuleCombinatorics (matOpNormLe_transpose)
open scoped RealInnerProductSpace

local notation "E" => PadicAlgCl 2

section Projection

variable {α : Type*} [Fintype α]

private lemma sum_projection_sq_le {Q : Matrix α α ℝ} (hQ : Quartet.matOpNormLe Q 1)
    (W : Submodule ℝ (EuclideanSpace ℝ α)) :
    ∑ y, ‖W.orthogonalProjectionOnto (WithLp.toLp 2 (fun x ↦ Q x y))‖ ^ 2 ≤
      (Module.finrank ℝ W : ℝ) := by
  let b := stdOrthonormalBasis ℝ W
  simp_rw [← b.sum_sq_inner_right, Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]
  rw [Finset.sum_comm]
  refine (Finset.sum_le_sum (g := fun _ ↦ (1 : ℝ)) fun i _ ↦ ?_).trans (by simp)
  let u : EuclideanSpace ℝ α := b i
  have hn : u.ofLp ⬝ᵥ u.ofLp = 1 := by
    have h : ‖u‖ = 1 := b.orthonormal.norm_eq_one i
    have he := real_inner_self_eq_norm_sq u
    rw [EuclideanSpace.inner_eq_star_dotProduct, h, one_pow] at he
    simpa using he
  have h := (matOpNormLe_transpose hQ).2 u.ofLp
  rw [hn, one_pow, mul_one] at h
  simpa [EuclideanSpace.inner_eq_star_dotProduct, Matrix.mulVec, dotProduct, sq, u] using h

variable [Nonempty α] [DecidableEq α] {Q : Matrix α α ℝ} {δ ε₀ : ℝ}

omit [Nonempty α] in
private lemma GramDefect.trace_lower (hQ : GramDefect Q δ) :
    (Fintype.card α : ℝ) - δ ≤ ∑ y, ∑ x, Q x y ^ 2 := by
  obtain ⟨D, he, hd⟩ := hQ.2
  have h := (le_abs_self _).trans (hd 1 1 Quartet.matOpNormLe_one)
  rw [Matrix.one_mul, one_mul] at h
  have ht := congrArg Matrix.trace he
  rw [Matrix.trace_sub, Matrix.trace_one, Matrix.trace_mul_comm] at ht
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, ← sq] at ht h
  linarith

/-- The total captured squared column norm costs at most one per dimension.
Only the good columns need a witness in the subspace. -/
theorem GramDefect.span_obstruction (hQ : GramDefect Q δ) (Bad : Finset α)
    (W : Submodule ℝ (α → ℝ)) {d : ℕ} (hd : Module.finrank ℝ W ≤ d)
    (v : α → α → ℝ) (hv : ∀ y ∉ Bad, v y ∈ W)
    (he : ∀ y ∉ Bad, torusL2 (v y - prepCol Q y) ≤ ε₀) :
    ((Fintype.card α : ℝ) - Bad.card) * (1 - ε₀ ^ 2) ≤ δ + d := by
  let e := (EuclideanSpace.equiv α ℝ).symm.toLinearEquiv
  let S := W.map e.toLinearMap
  let c (y : α) := e (fun x ↦ Q x y)
  have hdim : (Module.finrank ℝ S : ℝ) ≤ d := by
    exact_mod_cast (Submodule.finrank_map_le e.toLinearMap W).trans hd
  have hN : (0 : ℝ) < Fintype.card α := Nat.cast_pos.mpr Fintype.card_pos
  have hcol (y : α) : ∑ x, Q x y ^ 2 = ‖c y‖ ^ 2 := by
    simp [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, c, e]
  have herr (y : α) (hy : y ∉ Bad) :
      ‖Sᗮ.orthogonalProjectionOnto (c y)‖ ^ 2 ≤ ε₀ ^ 2 := by
    have hv' : e (v y) ∈ S := Submodule.mem_map_of_mem (hv y hy)
    have hp : prepCol Q y = Real.sqrt (Fintype.card α) • (fun x ↦ Q x y) := rfl
    have h := Sᗮ.norm_orthogonalProjectionOnto_apply_le (e (v y - prepCol Q y))
    rw [map_sub, map_sub, Submodule.orthogonalProjectionOnto_orthogonal_apply_eq_zero hv',
      zero_sub, norm_neg, hp, map_smul, map_smul, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), ← map_smul e, ← hp, ← map_sub e] at h
    have hs := he y hy
    rw [torusL2_eq, div_le_iff₀ (Real.sqrt_pos.mpr hN)] at hs
    have hn (w : α → ℝ) : ‖e w‖ =
        Paley.FreeProb.Row5PunctureAndRuleCombinatorics.vecNorm w := by
      rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.norm_sq_eq]
      simp [e, Paley.FreeProb.Row5PunctureAndRuleCombinatorics.vecNorm, dotProduct, ← sq]
    rw [hn] at h
    rw [mul_comm] at hs
    exact pow_le_pow_left₀ (norm_nonneg _)
      (le_of_mul_le_mul_left (h.trans hs) (Real.sqrt_pos.mpr hN)) 2
  have ht (y : α) : ∑ x, Q x y ^ 2 ≤ ‖S.orthogonalProjectionOnto (c y)‖ ^ 2 +
      ((if y ∈ Bad then 1 - ε₀ ^ 2 else 0) + ε₀ ^ 2) := by
    split_ifs with hy
    · have hb := torusL2_prepCol_le hQ.1 y
      rw [torusL2, torusL2Sq_prepCol, Real.sqrt_le_iff] at hb
      linarith [sq_nonneg ‖S.orthogonalProjectionOnto (c y)‖]
    · rw [hcol, Submodule.norm_sq_eq_add_norm_sq_projection (c y) S, zero_add]
      exact add_le_add le_rfl (herr y hy)
  have hu := hQ.trace_lower.trans (Finset.sum_le_sum (fun y _ ↦ ht y))
  simp only [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
    Finset.univ_inter, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hu
  have hp : ∑ y, ‖S.orthogonalProjectionOnto (c y)‖ ^ 2 ≤ (d : ℝ) :=
    (sum_projection_sq_le hQ.1 S).trans hdim
  linarith only [hu, hp]

end Projection

section Masks

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Fact (ringChar K ≠ 2)]
  (ι : E →+* ℂ) (s : ℕ)

/-- All four mask choices, with the same symmetric power and constant twist. -/
def maskTraceSpace (K : Type) [Field K] [Fintype K] [DecidableEq K]
    [Fact (ringChar K ≠ 2)] (ι : E →+* ℂ) (s : ℕ) : Submodule ℝ (Kˣ → ℝ) :=
  Submodule.span ℝ (Set.range fun b : Bool × Bool ↦
    realTrace ι (openMaskSheaf b.1 b.2 (normSymPower ι s)))

theorem finrank_maskTraceSpace_le : Module.finrank ℝ (maskTraceSpace K ι s) ≤ 4 := by
  refine (finrank_range_le_card (R := ℝ) (fun b : Bool × Bool ↦
    realTrace ι (openMaskSheaf b.1 b.2 (normSymPower (K := K) ι s)))).trans ?_
  simp

theorem realTrace_word_mem_maskTraceSpace (hq : Fintype.card K % 4 = 1)
    (g : List DetLetter) :
    realTrace ι (openMaskPermSheaf g (normSymPower ι s)) ∈ maskTraceSpace K ι s := by
  obtain ⟨a, b, h⟩ := symPowerTrace_word hq s (MellinMultConv.halfTwist K 2 ι ^ s) g
  refine Submodule.subset_span ⟨(a, b), ?_⟩
  funext x
  simp only [realTrace, normSymPower]
  by_cases hx : (x : K) ∈ punctures K
  · rw [torusTrace_of_mem ι _ hx, torusTrace_of_mem ι _ hx]
  rw [torusTrace_of_not_mem ι _ hx, torusTrace_of_not_mem ι _ hx, h 1 one_ne_zero]

variable {Q : Matrix Kˣ Kˣ ℝ} {δ ε₀ : ℝ}

/-- Allowing the mask and permutation word to depend arbitrarily on the column
still costs at most four dimensions at fixed degree. -/
theorem GramDefect.word_obstruction (hq : Fintype.card K % 4 = 1) (hQ : GramDefect Q δ)
    (Bad : Finset Kˣ) (g₀ : Kˣ → List DetLetter)
    (he : ∀ y ∉ Bad, torusL2 (realTrace ι (openMaskPermSheaf (g₀ y)
      (normSymPower ι s)) - prepCol Q y) ≤ ε₀) :
    ((Fintype.card Kˣ : ℝ) - Bad.card) * (1 - ε₀ ^ 2) ≤ δ + 4 := by
  simpa using hQ.span_obstruction Bad (maskTraceSpace K ι s) (finrank_maskTraceSpace_le ι s)
    _ (fun y _ ↦ realTrace_word_mem_maskTraceSpace ι s hq (g₀ y)) he

theorem GramDefect.no_word_approximation (hq : Fintype.card K % 4 = 1) (hQ : GramDefect Q δ)
    (Bad : Finset Kˣ)
    (hlt : δ + 4 < ((Fintype.card Kˣ : ℝ) - Bad.card) * (1 - ε₀ ^ 2)) :
    ¬ ∃ g₀ : Kˣ → List DetLetter, ∀ y ∉ Bad,
      torusL2 (realTrace ι (openMaskPermSheaf (g₀ y) (normSymPower ι s)) -
        prepCol Q y) ≤ ε₀ := by
  rintro ⟨g₀, he⟩
  exact hlt.not_ge (hQ.word_obstruction ι s hq Bad g₀ he)

end Masks

section Kernels

open AppendixAMellinMulti (sum_units_eq_sub)
open Paley.FreeProb.Row5PunctureAndRuleCombinatorics (quadraticChar_mul_self_unit)

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

local notation "q" => (Fintype.card K : ℝ)
local notation "N" => (Fintype.card Kˣ : ℝ)
local notation "χ" => fun z : K ↦ (quadraticChar K z : ℝ)
local notation "U" => confTorusOp K

variable (K) in
private lemma scale_error :
    |1 - Real.sqrt ((Fintype.card Kˣ : ℝ) / Fintype.card K)| ≤
      1 / (Fintype.card K : ℝ) := by
  have hq : 0 < q := by positivity
  have hN : N = q - 1 := by
    rw [Fintype.card_units, Nat.cast_sub Fintype.card_pos, Nat.cast_one]
  have ht : N / q ≤ 1 := (div_le_iff₀ hq).mpr (by linarith)
  have hs := Real.sqrt_le_one.mpr ht
  have he := Real.sq_sqrt (show 0 ≤ N / q by positivity)
  rw [abs_of_nonneg (sub_nonneg.mpr hs)]
  have h : N / q = 1 - 1 / q := by rw [hN]; field_simp
  nlinarith [Real.sqrt_nonneg (N / q)]

/-- A translated Kummer trace with its zero at the moving puncture. -/
def transKummerVec (K : Type) [Field K] [Fintype K] [DecidableEq K] (y : Kˣ) : Kˣ → ℝ :=
  fun x ↦ (quadraticChar K ((x : K) - y) : ℝ)

theorem prepCol_confTorusOp (hq : Fintype.card K % 4 = 1) (y x : Kˣ) :
    prepCol U y x = Real.sqrt (N / q) * transKummerVec K y x := by
  rw [prepCol, confTorusOp_apply hq, transKummerVec, Real.sqrt_div (by positivity)]
  ring

theorem torusL2_transKummerVec_sub_le (hq : Fintype.card K % 4 = 1) (y : Kˣ) :
    torusL2 (transKummerVec K y - prepCol U y) ≤ 1 / q := by
  apply torusL2_le_of_abs_le
  intro x
  rw [Pi.sub_apply, prepCol_confTorusOp hq, ← one_sub_mul, abs_mul]
  exact (mul_le_mul (scale_error K) (abs_quadraticChar_le_one ((x : K) - y))
    (abs_nonneg _) (by positivity)).trans (mul_one _).le

/-- The single conference step has defect at most two and needs no bad columns. -/
theorem transKummer_preparation (hq : Fintype.card K % 4 = 1) :
    GramDefect U 2 ∧ ∀ y, torusL2 (transKummerVec K y - prepCol U y) ≤ 1 / q :=
  ⟨gramDefect_confTorusOp hq, torusL2_transKummerVec_sub_le hq⟩

/-- Removing zero from the affine sum changes the correlation by just one term. -/
theorem npair_transKummerVec [Fact (ringChar K ≠ 2)] {a b : Kˣ} (hab : a ≠ b) :
    npair (transKummerVec K a) (transKummerVec K b) =
      N⁻¹ * (-1 - χ (0 - a) * χ (0 - b)) := by
  have hn : (a : K) ≠ b := fun h ↦ hab (Units.ext h)
  have h := LegendreSecondMoment.sum_quadraticChar_mul_sub_eq
    (Fact.out : ringChar K ≠ 2) (a : K) (b : K)
  rw [ite_eq_right_iff.mpr (fun he ↦ (hn he).elim)] at h
  unfold npair transKummerVec
  rw [sum_units_eq_sub (fun x : K ↦ χ (x - a) * χ (x - b))]
  have he (x : K) : χ (x - a) * χ (x - b) = χ (((a : K) - x) * ((b : K) - x)) := by
    dsimp only
    rw [← Int.cast_mul, ← map_mul]
    congr 2
    ring
  simp_rw [he]
  rw [← Int.cast_sum, h, Int.cast_neg, Int.cast_one]

theorem abs_npair_transKummerVec_le [Fact (ringChar K ≠ 2)] {a b : Kˣ} (hab : a ≠ b) :
    |npair (transKummerVec K a) (transKummerVec K b)| ≤ 2 / N := by
  rw [npair_transKummerVec hab, abs_mul, abs_of_nonneg (by positivity : 0 ≤ N⁻¹),
    div_eq_inv_mul]
  refine mul_le_mul_of_nonneg_left ((abs_sub _ _).trans ?_) (by positivity)
  rw [abs_neg, abs_one, abs_mul]
  have h := mul_le_mul (abs_quadraticChar_le_one (0 - (a : K)))
    (abs_quadraticChar_le_one (0 - (b : K))) (abs_nonneg _) zero_le_one
  linarith

/-- The positive normalized cubic sum, including the singular parameter. -/
def dilatedLegendreVec (K : Type) [Field K] [Fintype K] [DecidableEq K] (y : Kˣ) : Kˣ → ℝ :=
  fun x ↦ (quadraticChar K (y : K) : ℝ) * legendreV K ((x : K) / y)

theorem gramDefect_conf_mask_conf (hq : Fintype.card K % 4 = 1) :
    GramDefect (U * maskMat K true false * U) 5 := by
  have h := gramDefect_confTorusOp hq
  exact ((h.mul (gramDefect_maskMat true false)).mul h).mono (by norm_num)

private lemma cubic_dilation (hq : Fintype.card K % 4 = 1) (x y : Kˣ) :
    (∑ z : Kˣ, χ ((x : K) - z) * χ z * χ ((z : K) - y)) =
      χ y * ∑ u : K, χ (u * (u - 1) * (u - (x : K) / y)) := by
  rw [sum_units_eq_sub (fun z : K ↦ χ ((x : K) - z) * χ z * χ (z - y))]
  simp only [quadraticChar_zero, Int.cast_zero, mul_zero, zero_mul, sub_zero, Finset.mul_sum]
  symm
  refine Fintype.sum_equiv (Equiv.mulLeft₀ (y : K) y.ne_zero) _ _ fun u ↦ ?_
  change _ = χ ((x : K) - y * u) * χ ((y : K) * u) * χ ((y : K) * u - y)
  dsimp only
  rw [Basic.quadraticChar_sub_comm hq, ← mul_sub_one,
    show (y : K) * u - x = y * (u - (x : K) / y) by field_simp]
  simp only [map_mul, Int.cast_mul]
  linear_combination -(χ y * χ u * χ (u - 1) * χ (u - (x : K) / y)) *
    quadraticChar_mul_self_unit _ y.ne_zero

/-- The formula at the moving puncture is included. -/
theorem prepCol_conf_mask_conf (hq : Fintype.card K % 4 = 1) (y x : Kˣ) :
    prepCol (U * maskMat K true false * U) y x =
      Real.sqrt (N / q) * dilatedLegendreVec K y x := by
  rw [prepCol, dilatedLegendreVec, legendreV, Real.sqrt_div (by positivity),
    ← mul_div_assoc, ← cubic_dilation hq, Matrix.mul_apply, Finset.mul_sum, Finset.sum_div,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [maskMat, Matrix.mul_diagonal, confTorusOp_apply hq, confTorusOp_apply hq]
  simp only [maskVal, ite_true, Bool.false_eq_true, ite_false, mul_one]
  ring

variable [Fact (ringChar K ≠ 2)] (ι : E →+* ℂ)

/-- The signed sheaf trace extended by zero at the moving puncture. -/
def dilatedLegendreSheafTrace (ι : E →+* ℂ) (y : Kˣ) : Kˣ → ℝ :=
  fun x ↦ -(χ y) * realTrace ι (normSymPower ι 1) (x * y⁻¹)

omit [DecidableEq K] [Fintype K] [Fact (ringChar K ≠ 2)] in
lemma ratio_not_mem {x y : Kˣ} (h : x ≠ y) :
    ((x * y⁻¹ : Kˣ) : K) ∉ punctures K := by
  have h₁ : ((x * y⁻¹ : Kˣ) : K) ≠ 1 := fun e ↦
    h (mul_inv_eq_one.mp (Units.ext e))
  simp only [punctures, Finset.mem_cons, Finset.mem_singleton]
  exact fun he ↦ he.elim (x * y⁻¹).ne_zero h₁

theorem dilatedLegendreVec_eq_trace (hq : Fintype.card K % 4 = 1)
    {x y : Kˣ} (h : x ≠ y) :
    dilatedLegendreVec K y x =
      -(χ y) * realTrace ι (normSymPower ι 1) (x * y⁻¹) := by
  rw [realTrace_normSymPower ι 1 hq, Pi.smul_apply, smul_eq_mul, ordinaryOp,
    Matrix.mulVec_diagonal, yInd, ite_eq_right_iff.mpr (fun h' ↦ (ratio_not_mem h h').elim),
    torusVertexV_eq_legendreV hq, dilatedLegendreVec]
  simp only [Nat.add_sub_cancel, Nat.cast_one, Polynomial.Chebyshev.U_one,
    Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X, Units.val_mul,
    Units.val_inv_eq_inv_val, div_eq_mul_inv]
  ring

/-- The puncture costs exactly the scale of one entry of size at most
`√(q-1)/q`. Its normalized Euclidean contribution is at most `1/q`. -/
theorem torusL2_dilatedLegendreSheafTrace_sub_le_div_card (hq : Fintype.card K % 4 = 1)
    (y : Kˣ) :
    torusL2 (dilatedLegendreSheafTrace ι y - prepCol (U * maskMat K true false * U) y) ≤
      3 / q := by
  let f := dilatedLegendreSheafTrace ι y
  let g := Real.sqrt (N / q) • f
  let p := prepCol (U * maskMat K true false * U) y
  have hf (x : Kˣ) : |f x| ≤ 2 := by
    by_cases hx : x = y
    · simp [f, hx, dilatedLegendreSheafTrace, realTrace_one]
    change |-(χ y) * realTrace ι (normSymPower ι 1) (x * y⁻¹)| ≤ 2
    rw [← dilatedLegendreVec_eq_trace ι hq hx, dilatedLegendreVec, abs_mul,
      div_eq_mul_inv, ← Units.val_inv_eq_inv_val, ← Units.val_mul, ← torusVertexV_eq_legendreV hq]
    exact (mul_le_mul (abs_quadraticChar_le_one (y : K))
      (abs_torusVertexV_le_two hq _) (abs_nonneg _) (by norm_num)).trans (one_mul _).le
  have hfg : torusL2 (f - g) ≤ 2 / q := by
    apply torusL2_le_of_abs_le
    intro x
    rw [Pi.sub_apply, show g x = Real.sqrt (N / q) * f x from rfl, ← one_sub_mul, abs_mul]
    exact (mul_le_mul (scale_error K) (hf x) (abs_nonneg _) (by positivity)).trans_eq
      (by ring)
  have hgp : torusL2 (g - p) ≤ 1 / q := by
    have he (x : Kˣ) (hx : x ≠ y) : (g - p) x = 0 := by
      simp only [g, f, p, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, prepCol_conf_mask_conf hq,
        dilatedLegendreVec_eq_trace ι hq hx, dilatedLegendreSheafTrace, sub_self]
    refine (torusL2_le_of_eq_zero_off y he).trans ?_
    simp only [g, f, p, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, prepCol_conf_mask_conf hq,
      dilatedLegendreSheafTrace, mul_inv_cancel, realTrace_one, mul_zero, zero_sub, abs_neg,
      dilatedLegendreVec, div_self y.ne_zero, legendreV_one, abs_mul, abs_div, abs_one,
      abs_of_nonneg (Real.sqrt_nonneg _)]
    rw [Real.sqrt_div (by positivity)]
    have hs : 0 < Real.sqrt q := by positivity
    have hn : 0 < Real.sqrt N := by positivity
    field_simp
    nlinarith [Real.sq_sqrt (by positivity : 0 ≤ q), abs_quadraticChar_le_one (y : K)]
  change torusL2 (f - p) ≤ _
  rw [← sub_add_sub_cancel f g p]
  exact (torusL2_add_le _ _).trans ((add_le_add hfg hgp).trans_eq (by ring))

theorem torusL2_dilatedLegendreSheafTrace_sub_le (hq : Fintype.card K % 4 = 1) (y : Kˣ) :
    torusL2 (dilatedLegendreSheafTrace ι y - prepCol (U * maskMat K true false * U) y) ≤
      3 / Real.sqrt q := by
  apply (torusL2_dilatedLegendreSheafTrace_sub_le_div_card ι hq y).trans
  exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
    (Real.sqrt_le_self_iff.mpr (Or.inr (by exact_mod_cast Fintype.card_pos (α := K))))

end Kernels

section Geometry

open NecklaceMC NecklaceLocalFourier NecklaceSealing QuadraticKummer

variable {K : Type} [Field K] [Fintype K] [Fact (ringChar K ≠ 2)]
local notation "L" n:max => galoisExtension K n

/-- Multiplication by a unit on the whole affine line. -/
def dilateIso (y : Kˣ) : affineLine K ≅ affineLine K where
  hom := affineLine.smul K y
  inv := affineLine.smul K (y : K)⁻¹
  hom_inv_id := by rw [← affineLine.smul_mul, mul_inv_cancel₀ y.ne_zero, affineLine.smul_one]
  inv_hom_id := by rw [← affineLine.smul_mul, inv_mul_cancel₀ y.ne_zero, affineLine.smul_one]

instance (y : Kˣ) : (dilateIso y).hom.IsOver (Spec (.of K)) :=
  inferInstanceAs ((affineLine.smul K (y : K)).IsOver (Spec (.of K)))

/-- Change the embedding of the open by multiplication by `y`. In these
coordinates the old sheaf is evaluated at `x/y`. -/
def dilateDatum (y : Kˣ) (D : LisseOnDenseOpen K 2) : LisseOnDenseOpen K 2 where
  U := D.U
  j := D.j ≫ (dilateIso y).hom
  sheaf := D.sheaf
  lisse := D.lisse

theorem dilateDatum_trace (y : Kˣ) (D : LisseOnDenseOpen K 2) (n : ℕ) (x : L n) :
    (dilateDatum y D).directImage.affineLineTraceFunction n (algebraMap K _ y * x) =
      D.directImage.affineLineTraceFunction n x := by
  let z := (AffineSpace.fieldPointsEquiv K (L n)).symm x
  let i := (dilateIso y).hom
  have h : (AffineSpace.fieldPointsEquiv K (L n)).symm (algebraMap K _ y * x) =
      i.mapFieldPoints (L n) z := by
    apply (Equiv.symm_apply_eq _).mpr
    conv_lhs => rhs; rw [← (AffineSpace.fieldPointsEquiv K (L n)).apply_symm_apply x]
    exact (affineLine.pointCoord_comp_smul z.val z.property y).symm
  rw [affineLineTraceFunction, h]
  exact MellinMultConv.restrict_composite (i := i) (f := D.j) rfl D.sheaf n z

variable (ι : E →+* ℂ)

/-- The normalized symmetric power in the moving coordinates. -/
def dilatedLegendreDatum (y : Kˣ) (s : ℕ) : LisseOnDenseOpen K 2 :=
  dilateDatum y (puncturedDatum (punctures K) (normSymPower ι s)
    (isLisse_constantTwist.mpr (isLisse_legendreSymPower K 2 s)))

theorem dilatedLegendreDatum_properties (y : Kˣ) (s : ℕ) :
    let D := dilatedLegendreDatum ι y s
    D.sheaf.IsLisse ∧ D.sheaf.IsGeometricallyIrreducible ∧
      D.sheaf.IsPunctuallyPureOfWeight ι 0 ∧
      ∀ z, Module.finrank E (D.sheaf.stalk z).carrier = s + 1 := by
  refine ⟨(dilatedLegendreDatum ι y s).lisse,
    LegendreSymIrred.isGeometricallyIrreducible_legendreSymPower K 2 s,
    (isPunctuallyPureOfWeight_legendreSymPower K 2 ι s).constantTwist_zero
      (norm_map_halfTwist_pow ι s), fun z ↦ ?_⟩
  obtain ⟨e⟩ := (legendreSymPower K 2 s).nonempty_equiv_stalk_constantTwist
    (MellinMultConv.halfTwist K 2 ι ^ s) z
  exact e.toLinearEquiv.finrank_eq.trans (finrank_stalk_legendreSymPower K 2 s z)

/-- Evaluation of the middle extension on the moving open, over any extension. -/
theorem dilatedLegendreDatum_trace (y : Kˣ) (s n : ℕ)
    (z : (legendreBase K ↘ Spec (.of K)).fieldPoints (L n)) :
    (dilatedLegendreDatum ι y s).directImage.affineLineTraceFunction n
      (algebraMap K _ y * (puncturedAffineLinePointsEquiv K (punctures K) (L n) z).val) =
      (normSymPower ι s).traceFunction n z := by
  rw [dilatedLegendreDatum, dilateDatum_trace]
  exact direct_trace (F := normSymPower ι s) (dilatedLegendreDatum ι y s).lisse n z

omit [Fintype K] [Fact (ringChar K ≠ 2)] in
private lemma section_mul (y : Kˣ) (a : K) :
    affineLineSection K a ≫ (dilateIso y).hom = affineLineSection K (y * a) := by
  change affineLine.homOfSection K ((Scheme.ΓSpecIso (.of K)).inv.hom a) ≫
    affineLine.smul K y = _
  rw [affineLine.homOfSection_comp_smul, affineLineSection, map_mul]
  rfl

omit [Fintype K] [Fact (ringChar K ≠ 2)] in
private lemma two_punctures (a : K) (ha : a ≠ 0) :
    Set.range (puncturedAffineLineIncl K (Finset.cons 0 {a} (by simpa using ha.symm))) =
      (Set.range (affineLineSection K 0))ᶜ ∩ (Set.range (affineLineSection K a))ᶜ := by
  rw [range_affineLineSection, range_affineLineSection, compl_compl, compl_compl,
    range_puncturedAffineLineIncl]
  simp only [puncturedAffineLineOpen, puncturePolynomial, Finset.prod_cons,
    Finset.prod_singleton, Scheme.basicOpen_mul]
  rfl

/-- The image of the immersion as a subset of the scheme, including non-rational points. -/
theorem range_dilateDatum_legendre [DecidableEq K] (y : Kˣ)
    (F : WeilSheaf K 2 (legendreBase K)) (hF : F.IsLisse) :
    Set.range (dilateDatum y (puncturedDatum (punctures K) F hF)).j =
      (puncturedAffineLineOpen K {0, (y : K)} : Set (affineLine K)) := by
  let i := (dilateIso y).hom
  have hi : Function.Bijective i := i.homeomorph.bijective
  have he (a : K) : i ⁻¹' Set.range (affineLineSection K (y * a)) =
      Set.range (affineLineSection K a) := by
    rw [← section_mul]
    change i ⁻¹' Set.range (i ∘ affineLineSection K a) = _
    rw [Set.range_comp, Set.preimage_image_eq _ hi.injective]
  change Set.range (i ∘ puncturedAffineLineIncl K (punctures K)) = _
  rw [← range_puncturedAffineLineIncl,
    show ({0, (y : K)} : Finset K) = Finset.cons 0 {y.val} (by simpa using y.ne_zero.symm)
      from (Finset.cons_eq_insert _ _ _).symm, two_punctures _ y.ne_zero]
  apply Set.preimage_injective.mpr hi.surjective
  rw [Set.range_comp, Set.preimage_image_eq _ hi.injective, Set.preimage_inter,
    Set.preimage_compl, Set.preimage_compl, show i ⁻¹' Set.range (affineLineSection K 0) =
      Set.range (affineLineSection K 0) by simpa using he 0,
    show i ⁻¹' Set.range (affineLineSection K y) =
      Set.range (affineLineSection K 1) by simpa using he 1]
  exact two_punctures 1 one_ne_zero

theorem range_dilatedLegendreDatum [DecidableEq K] (y : Kˣ) (s : ℕ) :
    Set.range (dilatedLegendreDatum ι y s).j =
      (puncturedAffineLineOpen K {0, (y : K)} : Set (affineLine K)) :=
  range_dilateDatum_legendre y _ _

/-- Distinct columns have distinct domains of presentation. -/
theorem dilatedLegendreDatum_range_ne {a b : Kˣ} (hab : a ≠ b) (s : ℕ) :
    Set.range (dilatedLegendreDatum ι a s).j ≠ Set.range (dilatedLegendreDatum ι b s).j := by
  classical
  rw [range_dilatedLegendreDatum, range_dilatedLegendreDatum,
    ← range_puncturedAffineLineIncl, ← range_puncturedAffineLineIncl]
  have h : (a : K) ∉ ({0, (b : K)} : Finset K) := by
    simp [show (a : K) ≠ b from fun e ↦ hab (Units.ext e)]
  have hs := range_affineLineSection_subset K h
  intro e
  rw [← e, show ({0, (a : K)} : Finset K) =
    Finset.cons 0 {a.val} (by simpa using a.ne_zero.symm) from
      (Finset.cons_eq_insert _ _ _).symm, two_punctures _ a.ne_zero] at hs
  obtain ⟨x, hx⟩ := Set.range_nonempty (affineLineSection K a)
  exact (hs hx).2 hx

open FourierGeom
attribute [local instance] extensionFintype

/-- Fourier dilation on every finite extension, including contributions at punctures. -/
theorem fourierTransform_dilateDatum (y : Kˣ) (D : LisseOnDenseOpen K 2)
    (ψ : AddChar K E) (n : ℕ) (t : L n) :
    FiniteField.fourierTransform ψ ((dilateDatum y D).directImage.affineLineTraceFunction n) t =
      FiniteField.fourierTransform ψ (D.directImage.affineLineTraceFunction n)
        (algebraMap K _ y * t) := by
  unfold FiniteField.fourierTransform
  symm
  have hy : algebraMap K (L n) y ≠ 0 := (map_ne_zero_iff _ (algebraMap K _).injective).mpr
    y.ne_zero
  refine Fintype.sum_equiv (Equiv.mulLeft₀ _ hy) _ _ fun x ↦ ?_
  change _ = (dilateDatum y D).directImage.affineLineTraceFunction n
    (algebraMap K _ y * x) * ψ (Algebra.trace K _ (algebraMap K _ y * x * t))
  rw [dilateDatum_trace, mul_assoc, mul_left_comm x]

private lemma lineSum_dilate (y : Kˣ) (D : LisseOnDenseOpen K 2)
    (ψ : AddChar K E) {d : ℕ} (hd : d ≠ 0) (b : L d) (n : ℕ) :
    lineSum ψ (dilateDatum y D).directImage.affineLineTraceFunction hd b n =
      lineSum ψ D.directImage.affineLineTraceFunction hd b n := by
  unfold lineSum
  refine Fintype.sum_equiv (Equiv.mulLeft₀ _ y.ne_zero) _ _ fun a ↦ ?_
  rw [fourierTransform_dilateDatum, Equiv.mulLeft₀_apply, map_mul, mul_assoc]

/-- A scalar permutes each frequency line. The line-sum criterion for lisseness
thus gives a genuine Fourier partner on the multiplicative group. -/
theorem exists_forward_dilate_generated (y : Kˣ) {ψ : AddChar K E} (hψ : ψ ≠ 1)
    {s : ℕ} {F : WeilSheaf K 2 (legendreBase K)} (hf : Generated ψ s F)
    (hg : F.IsGeometricallyIrreducible) (hw : F.IsPunctuallyPureOfWeight ι 0)
    (hr : ∀ z, 2 ≤ Module.finrank E (F.stalk z).carrier) :
    ∃ P : LisseOnDenseOpen K 2, (gmOpen K : Set _) ⊆ Set.range P.j.base ∧
      (dilateDatum y (puncturedDatum (punctures K) F hg.1)).IsFourierPartner ψ P := by
  let D := puncturedDatum (punctures K) F hg.1
  have hflat : flatLines ψ (dilateDatum y D).directImage.affineLineTraceFunction := by
    obtain ⟨_, _, h⟩ := hf.data hψ
    intro d hd b c hb hc
    simp_rw [lineSum_dilate]
    exact h.flat d hd b c hb hc
  obtain ⟨z, hz⟩ := (legendreBase K ↘ Spec (.of K)).exists_mem_finitePoints
  obtain ⟨P, -, hp, -⟩ := exists_middleConvolution_geometricallyIrreducible
    (D := dilateDatum y D) hψ hg (hr ⟨z, hz⟩) hw
  obtain ⟨a, ha⟩ := (P.U ↘ Spec (.of K)).exists_mem_finitePoints
  obtain ⟨Q, ho, ⟨e⟩⟩ := exists_presentation_of_full_rank P (gmOpen K) ⟨a, ha⟩
    (fun x hx ↦ full_of_flat hp hflat x hx _)
  exact ⟨Q, ho, change_partner hp e⟩

theorem dilatedLegendreDatum_exists_forward (y : Kˣ) {ψ : AddChar K E} (hψ : ψ ≠ 1)
    {s : ℕ} (hs : 1 ≤ s) :
    ∃ P : LisseOnDenseOpen K 2, (gmOpen K : Set _) ⊆ Set.range P.j.base ∧
      (dilatedLegendreDatum ι y s).IsFourierPartner ψ P := by
  obtain ⟨_, hg, hw, hr⟩ := dilatedLegendreDatum_properties ι y s
  exact exists_forward_dilate_generated ι y hψ (F := normSymPower ι s)
    (Generated.sym.twist _) hg hw (fun z ↦ (show 2 ≤ s + 1 by omega).trans_eq (hr z).symm)

variable [DecidableEq K]

/-- Constant Frobenius factor for the first symmetric power, with its trace sign. -/
def columnSign (y : Kˣ) : Eˣ := if quadraticChar K y = 1 then -1 else 1

omit [Fact (ringChar K ≠ 2)] in
theorem map_columnSign (y : Kˣ) :
    ι (columnSign y : E) = ((-(quadraticChar K y : ℝ) : ℝ) : ℂ) := by
  unfold columnSign
  split_ifs with h
  · simp [h]
  simp [(quadraticChar_eq_neg_one_iff_not_one y.ne_zero).mpr h]

/-- The actual signed rank-two datum for the prepared column. -/
def signedLegendreDatum (y : Kˣ) : LisseOnDenseOpen K 2 :=
  dilateDatum y (puncturedDatum (punctures K)
    ((normSymPower ι 1).constantTwist (columnSign y))
    (isLisse_constantTwist.mpr (dilatedLegendreDatum ι y 1).lisse))

private lemma signed_properties (y : Kˣ) (F : WeilSheaf K 2 (legendreBase K))
    (hg : F.IsGeometricallyIrreducible) (hw : F.IsPunctuallyPureOfWeight ι 0)
    (hr : ∀ z, Module.finrank E (F.stalk z).carrier = 2) :
    let G := F.constantTwist (columnSign y)
    G.IsGeometricallyIrreducible ∧ G.IsPunctuallyPureOfWeight ι 0 ∧
      ∀ z, Module.finrank E (G.stalk z).carrier = 2 := by
  refine ⟨hg, hw.constantTwist_zero (b := columnSign y) ?_, fun z ↦
    (finrank_stalk_constantTwist F _ z).trans (hr z)⟩
  unfold columnSign
  split <;> simp

theorem signedLegendreDatum_properties (y : Kˣ) :
    let D := signedLegendreDatum ι y
    Set.range D.j = (puncturedAffineLineOpen K {0, (y : K)} : Set (affineLine K)) ∧
      D.sheaf.IsLisse ∧ D.sheaf.IsGeometricallyIrreducible ∧
      D.sheaf.IsPunctuallyPureOfWeight ι 0 ∧
      ∀ z, Module.finrank E (D.sheaf.stalk z).carrier = 2 := by
  obtain ⟨_, hg, hw, hr⟩ := dilatedLegendreDatum_properties ι y 1
  refine ⟨range_dilateDatum_legendre y _ _, (signedLegendreDatum ι y).lisse,
    signed_properties ι y (normSymPower ι 1) hg hw hr⟩

theorem signedLegendreDatum_exists_forward (y : Kˣ) {ψ : AddChar K E} (hψ : ψ ≠ 1) :
    ∃ P : LisseOnDenseOpen K 2, (gmOpen K : Set _) ⊆ Set.range P.j.base ∧
      (signedLegendreDatum ι y).IsFourierPartner ψ P := by
  obtain ⟨_, _, hg, hw, hr⟩ := signedLegendreDatum_properties ι y
  exact exists_forward_dilate_generated ι y hψ
    (F := (normSymPower ι 1).constantTwist (columnSign y))
    ((Generated.sym.twist _).twist _) hg hw (fun z ↦ (hr z).ge)

omit [DecidableEq K] in
/-- Rational-point trace on the open before imposing the zero-extension convention. -/
theorem dilateDatum_trace_ratio (y x : Kˣ) (h : x ≠ y)
    (F : WeilSheaf K 2 (legendreBase K)) (hF : F.IsLisse) :
    (dilateDatum y (puncturedDatum (punctures K) F hF)).directImage.affineLineTraceFunction 1
      (algebraMap K _ x) =
        F.traceFunction 1 (puncturedAffineLinePoint K (punctures K) (x * y⁻¹ : Kˣ)
          (ratio_not_mem h)) := by
  let z := puncturedAffineLinePoint K (punctures K) (x * y⁻¹ : Kˣ) (ratio_not_mem h)
  have he : algebraMap K (L 1) x = algebraMap K _ y *
      (puncturedAffineLinePointsEquiv K (punctures K) (L 1) z).val := by
    change _ = _ * AffineSpace.fieldPointsEquiv K _
      ((puncturedAffineLineIncl K (punctures K)).mapFieldPoints _ z)
    rw [fieldPointsEquiv_puncturedAffineLinePoint, ← map_mul, Units.val_mul,
      Units.val_inv_eq_inv_val, mul_left_comm, mul_inv_cancel₀ y.ne_zero, mul_one]
  rw [he, dilateDatum_trace]
  exact direct_trace hF 1 z

/-- Restricting the direct image to the open and extending its trace by zero
recovers the vector used in the column bound. -/
theorem signedLegendreDatum_trace (y x : Kˣ) :
    (if x = y then 0 else
      (ι ((signedLegendreDatum ι y).directImage.affineLineTraceFunction 1
        (algebraMap K _ x))).re) = dilatedLegendreSheafTrace ι y x := by
  split_ifs with h
  · simp [h, dilatedLegendreSheafTrace, realTrace_one]
  rw [signedLegendreDatum, dilateDatum_trace_ratio y x h, traceFunction_constantTwist,
    pow_one, map_mul, map_columnSign, Complex.re_ofReal_mul, dilatedLegendreSheafTrace,
    realTrace, torusTrace_of_not_mem ι _ (ratio_not_mem h)]

/-- Every column uses the same error bound and no exceptional set. -/
theorem signedLegendreDatum_column_bound (hq : Fintype.card K % 4 = 1) (y : Kˣ) :
    torusL2 ((fun x : Kˣ ↦ if x = y then 0 else
      (ι ((signedLegendreDatum ι y).directImage.affineLineTraceFunction 1
        (algebraMap K _ x))).re) -
      prepCol (confTorusOp K * maskMat K true false * confTorusOp K) y) ≤
      3 / (Fintype.card K : ℝ) := by
  rw [funext (signedLegendreDatum_trace ι y)]
  exact torusL2_dilatedLegendreSheafTrace_sub_le_div_card ι hq y

open QuadraticGauss in
theorem transKummerVec_eq_trace (y x : Kˣ) (h : x ≠ y) :
    transKummerVec K y x =
      (ι ((shiftKummerOnPunctured K 2 {(y : K)} y (Finset.mem_singleton_self _)).traceFunction 1
        (puncturedAffineLinePoint K {(y : K)} x (fun he ↦
          h (Units.ext (Finset.mem_singleton.mp he)))))).re := by
  rw [traceFunction_shiftKummerOnPunctured, map_intCast, transKummerVec, Complex.intCast_re]

end Geometry

section Separation

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
local notation "q" => (Fintype.card K : ℝ)
local notation "N" => (Fintype.card Kˣ : ℝ)
local notation "Q" => confTorusOp K * maskMat K true false * confTorusOp K
local notation "χ" => fun y : Kˣ ↦ (quadraticChar K (y : K) : ℝ)

private lemma conf_mask_conf_entry (hq : Fintype.card K % 4 = 1) (x y : Kˣ) :
    (Q) x y = χ y * legendreV K ((x : K) / y) / Real.sqrt q := by
  have h := prepCol_conf_mask_conf hq y x
  rw [prepCol, Real.sqrt_div (by positivity), dilatedLegendreVec] at h
  apply mul_left_cancel₀ (show Real.sqrt N ≠ 0 by positivity)
  rw [h]
  ring

private lemma conf_mask_conf_sq (hq : Fintype.card K % 4 = 1) (x y : Kˣ) :
    (Q) x y ^ 2 = legendreV K ((x : K) / y) ^ 2 / q := by
  have h : (quadraticChar K (y : K) : ℝ) ^ 2 = 1 := by
    exact_mod_cast quadraticChar_sq_one y.ne_zero
  rw [conf_mask_conf_entry hq, div_pow, mul_pow, Real.sq_sqrt (by positivity)]
  dsimp only
  rw [h, one_mul]

private lemma col_energy_lower (hq : Fintype.card K % 4 = 1) (a : Kˣ) :
    N - 5 ≤ N * ∑ x, (Q) x a ^ 2 := by
  have he (y : Kˣ) : ∑ x, (Q) x y ^ 2 = ∑ x, (Q) x a ^ 2 := by
    refine Fintype.sum_equiv (Equiv.mulRight (a / y)) _ _ fun x ↦ ?_
    rw [conf_mask_conf_sq hq, conf_mask_conf_sq hq, Equiv.coe_mulRight,
      Units.val_mul, Units.val_div_eq_div_val]
    field_simp
  have h := (gramDefect_conf_mask_conf hq).trace_lower
  simpa only [he, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using h

/-- The two dilated cubic sums differ somewhere outside their two punctures.
Otherwise a signed sum of two columns would violate contractivity. -/
theorem exists_legendreV_ratio_ne (hq : Fintype.card K % 4 = 1)
    (hl : 27 < Fintype.card K) {a b : Kˣ} (hab : a ≠ b) :
    ∃ x : Kˣ, x ≠ a ∧ x ≠ b ∧ legendreV K ((x : K) / a) ≠ legendreV K ((x : K) / b) := by
  by_contra! he
  let v : Kˣ → ℝ := Pi.single a (χ a) + Pi.single b (χ b)
  have hc (y : Kˣ) : (quadraticChar K (y : K) : ℝ) ^ 2 = 1 := by
    exact_mod_cast quadraticChar_sq_one y.ne_zero
  have hv : v ⬝ᵥ v = 2 := by
    simp only [v, dotProduct_add, dotProduct_single, Pi.add_apply, Pi.single_eq_same,
      Pi.single_eq_of_ne hab, Pi.single_eq_of_ne hab.symm, zero_add, add_zero, ← sq, hc]
    norm_num
  have hu := (gramDefect_conf_mask_conf hq).1.2 v
  rw [hv, one_pow, one_mul, dotProduct] at hu
  let S : Finset Kˣ := {a, b}
  have hS : S.card = 2 := by simp [S, hab]
  have hpt (x : Kˣ) : 4 * (Q) x a ^ 2 ≤ ((Q) *ᵥ v) x * ((Q) *ᵥ v) x +
      if x ∈ S then 16 / q else 0 := by
    split_ifs with hx
    · have ht := abs_torusVertexV_le_two hq (x / a)
      rw [torusVertexV_eq_legendreV hq, Units.val_div_eq_div_val] at ht
      rw [conf_mask_conf_sq hq, ← mul_div_assoc]
      refine le_add_of_nonneg_of_le (mul_self_nonneg _) (div_le_div_of_nonneg_right ?_
        (by positivity))
      have hsq := pow_le_pow_left₀ (abs_nonneg _) ht 2
      rw [sq_abs] at hsq
      linarith
    have ha : x ≠ a := fun h ↦ hx (by simp [S, h])
    have hb : x ≠ b := fun h ↦ hx (by simp [S, h])
    have hz : ((Q) *ᵥ v) x = 2 * legendreV K ((x : K) / b) / Real.sqrt q := by
      simp only [v, Matrix.mulVec_add, Matrix.mulVec_single, Pi.add_apply,
        Pi.smul_apply, op_smul_eq_mul, Matrix.col_apply, conf_mask_conf_entry hq, he x ha hb]
      linear_combination legendreV K ((x : K) / b) / Real.sqrt q * hc a +
        legendreV K ((x : K) / b) / Real.sqrt q * hc b
    rw [hz, add_zero, ← sq, div_pow, mul_pow, Real.sq_sqrt (by positivity),
      conf_mask_conf_sq hq, he x ha hb]
    exact le_of_eq (by ring)
  have h := Finset.sum_le_sum (s := Finset.univ) fun x _ ↦ hpt x
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_filter,
    Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const, hS, nsmul_eq_mul] at h
  have hn : N = q - 1 := by
    rw [Fintype.card_units, Nat.cast_sub Fintype.card_pos, Nat.cast_one]
  have hq' : 27 < q := by exact_mod_cast hl
  have ht : 4 * (∑ x, (Q) x a ^ 2) ≤ 2 + 2 * (16 / q) := by push_cast at h; linarith
  have hm := mul_le_mul_of_nonneg_left ht (show 0 ≤ N by positivity)
  have hx : N * (16 / q) ≤ 16 := by rw [← mul_div_assoc, div_le_iff₀ (by positivity)]; linarith
  linarith [col_energy_lower hq a]

end Separation

section Quartic

open NecklaceSealing NecklaceMC
attribute [local instance] extensionFintype extensionDecidableEq

variable {K : Type} [Field K] [Fintype K] [Fact (ringChar K ≠ 2)]
local notation "R" => galoisExtension K 4
local notation "j" => algebraMap K (galoisExtension K 4)

omit [Fintype K] in
private lemma quartic_card [Finite K] : Fintype.card R % 4 = 1 ∧ 27 < Fintype.card R := by
  let := Fintype.ofFinite K
  rw [← Nat.card_eq_fintype_card, nat_card_galoisExtension K 4 (by decide),
    Nat.card_eq_fintype_card]
  have h := FiniteField.odd_card_of_char_ne_two (Fact.out : ringChar K ≠ 2)
  constructor
  · rw [Nat.pow_mod]
    have ht : Fintype.card K % 4 = 1 ∨ Fintype.card K % 4 = 3 := by omega
    rcases ht with ht | ht <;> rw [ht]
  · exact lt_of_lt_of_le (by decide : 27 < 3 ^ 4)
      (Nat.pow_le_pow_left (LegendreSecondMoment.three_le_card_of_ringChar_ne_two
        (Fact.out : ringChar K ≠ 2)) 4)

variable (ι : E →+* ℂ)

variable [DecidableEq K]

private lemma quartic_trace (y : Kˣ) (x : Rˣ) (hx : x ≠ Units.map (j : K →* R) y) :
    (signedLegendreDatum ι y).directImage.affineLineTraceFunction 4 x =
      (dilatedLegendreDatum ι y 1).directImage.affineLineTraceFunction 4 x ∧
    (dilatedLegendreDatum ι y 1).directImage.affineLineTraceFunction 4 x =
      ((MellinMultConv.halfTwist K 2 ι : E) ^ 4) *
        (-(LegendreSymEuler.legSum ((x : R) / j y) : E)) := by
  let t := (x : R) / j y
  have hy : j y ≠ 0 := (map_ne_zero_iff _ (j).injective).mpr y.ne_zero
  have ht : ∀ a ∈ punctures K, t ≠ j a := by
    intro a ha
    rcases (mem_punctures_iff _).mp ha with rfl | rfl
    · rw [map_zero]
      exact div_ne_zero x.ne_zero hy
    rw [map_one]
    exact fun h ↦ hx (Units.ext ((div_eq_one_iff_eq hy).mp h))
  let e := puncturedAffineLinePointsEquiv K (punctures K) R
  let z := e.symm ⟨t, ht⟩
  have hz : (e z).val = t := congrArg Subtype.val (e.apply_symm_apply ⟨t, ht⟩)
  have h := dilatedLegendreDatum_trace ι y 1 4 z
  have hs := direct_trace (F := (normSymPower ι 1).constantTwist (columnSign y))
    (signedLegendreDatum ι y).lisse 4 z
  have hsgn : (columnSign y : E) ^ 4 = 1 := by
    unfold columnSign
    split <;> norm_num
  rw [traceFunction_constantTwist, hsgn, one_mul, hz] at hs
  rw [hz, show j y * t = x from mul_div_cancel₀ _ hy] at h
  rw [h]
  constructor
  · rw [signedLegendreDatum, ← show j y * t = x from mul_div_cancel₀ _ hy,
      dilateDatum_trace]
    exact hs
  rw [normSymPower, traceFunction_constantTwist, pow_one]
  exact congrArg (_ * ·) (LegendreSymEuler.trace_sym K 1 (by decide : 4 ≠ 0) t ht)

/-- Degree four removes both constant signs and puts even the smallest odd field
in the range of the separation estimate. -/
theorem exists_quartic_trace_ne {a b : Kˣ} (hab : a ≠ b) :
    ∃ x : Rˣ,
      (signedLegendreDatum ι a).directImage.affineLineTraceFunction 4 x ≠
        (signedLegendreDatum ι b).directImage.affineLineTraceFunction 4 x ∧
      (dilatedLegendreDatum ι a 1).directImage.affineLineTraceFunction 4 x ≠
        (dilatedLegendreDatum ι b 1).directImage.affineLineTraceFunction 4 x := by
  let i := Units.map (j : K →* R)
  have hne : i a ≠ i b := fun e ↦ hab (Units.ext ((j).injective (congrArg Units.val e)))
  obtain ⟨hq, hl⟩ := quartic_card (K := K)
  obtain ⟨x, ha, hb, h⟩ := exists_legendreV_ratio_ne hq hl hne
  obtain ⟨ea, fa⟩ := quartic_trace ι a x ha
  obtain ⟨eb, fb⟩ := quartic_trace ι b x hb
  refine ⟨x, ?_⟩
  rw [ea, eb, fa, fb, and_self]
  intro e
  have hc := neg_injective (mul_left_cancel₀ (pow_ne_zero 4
    (MellinMultConv.halfTwist K 2 ι).ne_zero) e)
  have he := Int.cast_injective hc
  apply h
  unfold legendreV
  rw [← Int.cast_sum, ← Int.cast_sum]
  exact congrArg (fun z : ℤ ↦ (z : ℝ) / Real.sqrt (Fintype.card R)) he

theorem signedLegendreDatum_not_iso {a b : Kˣ} (hab : a ≠ b) :
    ¬ Nonempty ((signedLegendreDatum ι a).directImage ≅
      (signedLegendreDatum ι b).directImage) := by
  rintro ⟨e⟩
  obtain ⟨x, hn, _⟩ := exists_quartic_trace_ne ι hab
  exact hn (traceFunction_eq_of_iso e 4 ((AffineSpace.fieldPointsEquiv K R).symm x))

omit [DecidableEq K] in
theorem dilatedLegendreDatum_not_iso {a b : Kˣ} (hab : a ≠ b) :
    ¬ Nonempty ((dilatedLegendreDatum ι a 1).directImage ≅
      (dilatedLegendreDatum ι b 1).directImage) := by
  classical
  rintro ⟨e⟩
  obtain ⟨x, _, hn⟩ := exists_quartic_trace_ne ι hab
  exact hn (traceFunction_eq_of_iso e 4 ((AffineSpace.fieldPointsEquiv K R).symm x))

end Quartic

end Paley.Arithmetic.AppendixAColumnL2
