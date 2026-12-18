/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.Row5ExactFrozenAndMixedPerm
import Mathlib.Tactic

/-!
# Exact zeros and mask lists in `1`-`U` Mellin words

This module extends `Row5ExactFrozenAndMixedPermPush` . Everything here is
unconditional and holds over every finite field with `q ≡ 1 (mod 4)`. Nothing uses that `q` is
prime, so no statement here distinguishes `p` from `p²`. No Weil bound is used.

* Section 1 (exact zeros). For every `t`, `∑_{x ∈ Kˣ} U(t x, x) = q^{-1/2} χ(t - 1) ∑ₓ χ(x) = 0`
 (`diagSum_conf_eq_zero`). Likewise `χ(t x) χ(t x - x) χ(x) = χ(t (t - 1)) χ(x)` gives
 `diagSum_d0_conf_d0_eq_zero`. Since `Tr(C_h M) = ∑_t h(t) ∑ₓ M(t x, x)`, and `E_{c,d} E_{a,b}`
 is again a convolution, the normalized traces of `E_{a,b} U`, `E_{a,b} d₀ U d₀`,
 `E_{a,b} U E_{c,d}` and `E_{a,b} d₀ U d₀ E_{c,d}` vanish for all `a, b, c, d`
 (`trace_mellin_conf_eq_zero`, `trace_mellin_d0_conf_d0_eq_zero`,
 `trace_mellin_conf_mellin_eq_zero`, `trace_mellin_d0_conf_d0_mellin_eq_zero`).
* Section 2 (mask lists). `splitMasks` reads off the leading masks of a deterministic word and
 their Klein product. Off the puncture `x = 1` a product of masks equals the mask of the Klein
 product (`maskVal_mul_of_ne_one`); at `x = 1` they differ exactly when two `d₁` factors meet.
 `IsMaskListGap g k₁ k₂ π` says `g = h₁ U h₂` or `h₁ U h₂ R_π` with Klein products `k₁`, `k₂`.
* Section 3 (puncture comparison). Changing the two masks of `m₁ U m₂ R_π` only at `x = 1`, by
 functions bounded by `1`, changes every diagonal sum by at most `4 / √q`
 (`abs_diagSum_sub_le`). The two puncture contributions are a column and a row of `R_π`, each
 with at most one entry `1`.
* Section 4. A gap is good (`GoodMaskGap`) when its Klein triple is one of the six collapsing
 triples of `collapsingGaps` or one of the zero triples `(1, 1, 1)`, `(d₀, d₀, 1)`. Its diagonal
 sums are then at most `7 / √q` (`abs_diagSum_of_goodMaskGap`), so
 `|τ(E_{a,b} g)| ≤ 7 (a + 1)(b + 1) / √(q (q - 1))` and the two-Mellin analogue hold for all
 degrees.
* Section 5. `MaskListShape` (`E_{a,b} g` or `E_{a,b} g E_{c,d}` with `g` good) satisfies
 `thm:open` under every rotation (`openWordCancellationOn_maskList`) and contains the earlier
 `CollapseShape` (`isMaskList_of_isCollapse`). The ultra-residual family
 `IsUltraResidualMellinOnlyPath` is the strict residual family minus the mask-list paths, split
 by the number of Mellin insertions, and `thm:open` on it gives `thm:open` on the strict and old
 residual families.
* Section 6 (witnesses). `[E_{1,0}, d₁, U, d₀, d₀, R_r]` was strictly residual and is now closed
 (`isStrictResidualSingle_closedSinglePath`, `isMaskList_closedSinglePath`), so the new family
 is strictly smaller. `[E_{1,0}, d₁, U, R_j]` and `[E_{1,0}, d₁, U, R_j, E_{1,0}]` remain
 ultra-residual (`isUltraResidualSingle_openSinglePath`, `isUltraResidualMulti_openMultiPath`).
* Section 7. The literal frozen Row 5 conjunction
 `c_* ≤ √(4 · 0.35330 / 3) ∧ √(4 · 0.35330 / 3) < 0.68634297` from `lem:marginal` and
 `thm:open` on the ultra-residual family
 (`cliqueBound_c68634297_of_marginal_and_ultraResidual`, with a decimal form).

What this module does not do.
* It does not close the triples whose diagonal sums grow, and so it does not close
 `[E_{1,0}, d₁, U, R_j]` or its two-Mellin form. A Python survey (`p = 13, 29, 37, 53, 61, 101`,
 with squarefree kernels factored over `ℚ(t)`) reduces each of the `96` diagonal sums to
 `∑ₓ χ(P_t(x))`. The kernel `P_t` has degree `0` for `2` triples, `1` for `10`, `2` for `24`,
 `3` for `32`, `4` for `22` and `5` for `6`. The `60` triples whose maxima grow like `√q` are
 exactly those of degree `3`, `4` or `5`, so they need Hasse's bound (genus one) or Weil's
 bound (genus two). This is numerical evidence, not a proof.
 Many of their kernels contain irreducible quadratics such as `t x² - 1`. For `(d₁, 1, R_j)`
 the kernel is `x (t x - 1)(t x² - 1)`.
* Neither bound is constructed inside this module (the general finite-field polynomial Weil bound
 is subsequently proved in `Paley.Arithmetic.WeilQuadraticPolyBound` and used to close all `94`
 non-degenerate single-`U` triples in `Paley.Arithmetic.Row5AllSingleUClosed`). `TameCurveBound`
 reduces trace sums of lisse Weil sheaves to Euler characteristics, but no Kummer sheaf `ℒ_χ(P)`
 with its purity, coinvariant and Euler-characteristic inputs is built inside this module.
 `LegendreHasse.legendre_hasse` covers only `ZMod p` and the split Legendre cubic
 `z (z - 1)(z - λ)`. `OpenWordCancellationOn` quantifies over all finite fields of
 characteristic above `3`, so it cannot use either. Neither module is imported.
* Of the `38` growing triples with `m₁ ∈ {d₁, d₀ d₁}`, the ones not already in a closed shape,
 `14` have kernels that split over `ℚ(t)` into `3` or `4` linear factors. Over `ZMod p` those
 `14` would follow from `legendre_hasse` with an affine or projective change of variable, but
 only over prime fields; that is not formalized.
* The `8` triples bounded except at one value of `t` all have `m₁ ∈ {1, d₀}`. Their single-Mellin
 words, and every rotation `E_{c,d} E_{a,b} m₁ U m₂ R_π` of their two-Mellin words, are already
 `DilationPermShape`, so they add nothing to the classification and are not treated here.
* The exact zeros of Section 1 hold for the literal gaps `U` and `d₀ U d₀`. Mask-list gaps with
 zero Klein triples get the bound `4 / √q`, not an exact zero.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

noncomputable section

namespace Paley.Arithmetic.Row5ResidualSingleMellin

open Paley.FreeProb Paley.Arithmetic.Row5ExactFrozen
open AppendixAAdmissible AppendixAMellinStep AppendixAMellinMulti

section Arithmetic

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

/-! ## Section 1: exact zeros -/

section ExactZero

open Paley.Arithmetic.AppendixAS3

/-- `∑_{x ∈ Kˣ} χ(x) = 0`. -/
theorem sum_units_quadraticChar (hq : Fintype.card K % 4 = 1) :
    ∑ x : Kˣ, (quadraticChar K (x : K) : ℝ) = 0 := by
  have h := quadraticChar_sum_zero (Paley.Basic.ringChar_ne_two_of_card_mod_four hq)
  have h' : ∑ z : K, (quadraticChar K z : ℝ) = 0 := by exact_mod_cast h
  rw [sum_units_eq_sub (fun z : K => (quadraticChar K z : ℝ)), h']
  simp

/-- The trivial mark permutation acts on the torus as the identity matrix. -/
theorem permTorusMat_one : permTorusMat K 1 = 1 := by
  ext y x
  simp only [permTorusMat, Matrix.of_apply, pgl2Act_permPGL_one, Option.some_inj,
    Matrix.one_apply]
  by_cases h : y = x
  · subst h
    simp
  · have h' : (x : K) ≠ y := fun e => h (Units.ext e).symm
    simp [h, h']

/-- Diagonal entries of a gap `[m, U, m', 1]` with trivial permutation. -/
theorem gapPath_one_diag (hq : Fintype.card K % 4 = 1) (b₀ b₁ c₀ c₁ : Bool) (t x : Kˣ) :
    evalOpenPath K hq (gapPath b₀ b₁ c₀ c₁ 1) (t * x) x =
      (Real.sqrt (Fintype.card K))⁻¹ * (maskVal K b₀ b₁ (t * x) *
        (quadraticChar K ((t : K) * x - x) : ℝ) * maskVal K c₀ c₁ x) :=
  gapPath_diag_of_eq hq _ _ _ _ _ t x x (pgl2Act_one_unit x)

/-- **The gap `U` has vanishing diagonal sums**: `∑_x U(t x, x) = q^{-1/2} χ(t - 1) ∑_x χ(x)`. -/
theorem diagSum_conf_eq_zero (hq : Fintype.card K % 4 = 1) (t : Kˣ) :
    ∑ x, evalOpenPath K hq (gapPath false false false false 1) (t * x) x = 0 := by
  have h (x : Kˣ) : evalOpenPath K hq (gapPath false false false false 1) (t * x) x =
      (Real.sqrt (Fintype.card K))⁻¹ * (quadraticChar K ((t : K) - 1) : ℝ) *
        quadraticChar K (x : K) := by
    rw [gapPath_one_diag hq]
    simp only [maskVal, Bool.false_eq_true, ite_false, one_mul, mul_one]
    rw [mul_assoc, quadraticChar_mul_real, show (t : K) * x - x = ((t : K) - 1) * x by ring]
  simp_rw [h]
  rw [← Finset.mul_sum, sum_units_quadraticChar hq, mul_zero]

/-- **The gap `d₀ U d₀` has vanishing diagonal sums**:
`χ(t x) χ(t x - x) χ(x) = χ(t (t - 1)) χ(x)`. -/
theorem diagSum_d0_conf_d0_eq_zero (hq : Fintype.card K % 4 = 1) (t : Kˣ) :
    ∑ x, evalOpenPath K hq (gapPath true false true false 1) (t * x) x = 0 := by
  have h (x : Kˣ) : evalOpenPath K hq (gapPath true false true false 1) (t * x) x =
      (Real.sqrt (Fintype.card K))⁻¹ * (quadraticChar K ((t : K) * ((t : K) - 1)) : ℝ) *
        quadraticChar K (x : K) := by
    rw [gapPath_one_diag hq]
    simp only [maskVal, Bool.false_eq_true, ite_false, ite_true, mul_one, Units.val_mul,
      quadraticChar_mul_real]
    rw [mul_assoc ((Real.sqrt (Fintype.card K : ℝ))⁻¹), quadraticChar_mul_real]
    congr 1
    exact quadraticChar_eq_of_eq_sq_mul x.ne_zero (by ring)
  simp_rw [h]
  rw [← Finset.mul_sum, sum_units_quadraticChar hq, mul_zero]

/-- A Mellin letter before a gap whose diagonal sums all vanish gives trace zero. -/
theorem openPathNormTrace_mellin_cons_eq_zero (hq : Fintype.card K % 4 = 1) (a b : ℕ)
    (g : OpenPath) (h0 : ∀ t : Kˣ, ∑ x : Kˣ, evalOpenPath K hq g (t * x) x = 0) :
    openPathNormTrace K hq (.mellin a b :: g) = 0 := by
  rw [openPathNormTrace]
  simp only [evalOpenPath, evalOpenLetter]
  rw [mellinOp_eq_convMat_mellinKernel, trace_convMat_mul_eq]
  simp [h0]

/-- Two Mellin letters around a gap whose diagonal sums all vanish give trace zero, since
`E_{c,d} E_{a,b}` is a convolution. -/
theorem openPathNormTrace_mellin_gap_mellin_eq_zero (hq : Fintype.card K % 4 = 1)
    (a b c d : ℕ) (g : OpenPath)
    (h0 : ∀ t : Kˣ, ∑ x : Kˣ, evalOpenPath K hq g (t * x) x = 0) :
    openPathNormTrace K hq ([.mellin a b] ++ g ++ [.mellin c d]) = 0 := by
  obtain ⟨h, he, -⟩ := exists_convMat_mellin_mul hq a b c d
  have htr : (evalOpenPath K hq ([.mellin a b] ++ g ++ [.mellin c d])).trace =
      (convMat h * evalOpenPath K hq g).trace := by
    rw [evalOpenPath_append, evalOpenPath_append, Matrix.trace_mul_comm, ← Matrix.mul_assoc]
    simp only [evalOpenPath, evalOpenLetter, Matrix.mul_one]
    rw [he]
  rw [openPathNormTrace, htr, trace_convMat_mul_eq]
  simp [h0]

theorem evalOpenPath_conf (hq : Fintype.card K % 4 = 1) :
    evalOpenPath K hq [.det .confStep] =
      evalOpenPath K hq (gapPath false false false false 1) := by
  simp only [gapPath, evalOpenPath, evalOpenLetter, evalDetLetter,
    Row5RuleAndCenterClosing.maskMat_false_false, permTorusMat_one, Matrix.one_mul,
    Matrix.mul_one]

theorem evalOpenPath_d0_conf_d0 (hq : Fintype.card K % 4 = 1) :
    evalOpenPath K hq [.det (.mask true false), .det .confStep, .det (.mask true false)] =
      evalOpenPath K hq (gapPath true false true false 1) := by
  simp only [gapPath, evalOpenPath, evalOpenLetter, evalDetLetter, permTorusMat_one,
    Matrix.mul_one]

/-- **`τ(E_{a,b} U) = 0`** for all `a, b`. -/
theorem trace_mellin_conf_eq_zero (hq : Fintype.card K % 4 = 1) (a b : ℕ) :
    openPathNormTrace K hq [.mellin a b, .det .confStep] = 0 :=
  openPathNormTrace_mellin_cons_eq_zero hq a b _ fun t => by
    rw [evalOpenPath_conf]
    exact diagSum_conf_eq_zero hq t

/-- **`τ(E_{a,b} d₀ U d₀) = 0`** for all `a, b`. -/
theorem trace_mellin_d0_conf_d0_eq_zero (hq : Fintype.card K % 4 = 1) (a b : ℕ) :
    openPathNormTrace K hq
      [.mellin a b, .det (.mask true false), .det .confStep, .det (.mask true false)] = 0 :=
  openPathNormTrace_mellin_cons_eq_zero hq a b _ fun t => by
    rw [evalOpenPath_d0_conf_d0]
    exact diagSum_d0_conf_d0_eq_zero hq t

/-- **`τ(E_{a,b} U E_{c,d}) = 0`** for all `a, b, c, d`. -/
theorem trace_mellin_conf_mellin_eq_zero (hq : Fintype.card K % 4 = 1) (a b c d : ℕ) :
    openPathNormTrace K hq [.mellin a b, .det .confStep, .mellin c d] = 0 :=
  openPathNormTrace_mellin_gap_mellin_eq_zero hq a b c d [.det .confStep] fun t => by
    rw [evalOpenPath_conf]
    exact diagSum_conf_eq_zero hq t

/-- **`τ(E_{a,b} d₀ U d₀ E_{c,d}) = 0`** for all `a, b, c, d`. -/
theorem trace_mellin_d0_conf_d0_mellin_eq_zero (hq : Fintype.card K % 4 = 1) (a b c d : ℕ) :
    openPathNormTrace K hq [.mellin a b, .det (.mask true false), .det .confStep,
      .det (.mask true false), .mellin c d] = 0 :=
  openPathNormTrace_mellin_gap_mellin_eq_zero hq a b c d
    [.det (.mask true false), .det .confStep, .det (.mask true false)] fun t => by
    rw [evalOpenPath_d0_conf_d0]
    exact diagSum_d0_conf_d0_eq_zero hq t

end ExactZero

/-! ## Section 2: lists of masks -/

section MaskLists

/-- The leading masks of a deterministic word: their Klein product (as `(b₀, b₁)` for
`d₀^{b₀} d₁^{b₁}`) and the remaining letters. -/
def splitMasks : List DetLetter → (Bool × Bool) × List DetLetter
  | [] => ((false, false), [])
  | .mask b c :: g =>
      ((Bool.xor b (splitMasks g).1.1, Bool.xor c (splitMasks g).1.2), (splitMasks g).2)
  | .perm π :: g => ((false, false), .perm π :: g)
  | .confStep :: g => ((false, false), .confStep :: g)

omit [Field K] [Fintype K] [DecidableEq K] in
theorem abs_mul_le_one {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) : |a * b| ≤ 1 := by
  rw [abs_mul]
  nlinarith [abs_nonneg a, abs_nonneg b]

theorem abs_maskVal_le_one (b₀ b₁ : Bool) (x : Kˣ) : |maskVal K b₀ b₁ x| ≤ 1 := by
  unfold maskVal
  have h₀ := Row5FiniteFieldChart.abs_quadraticChar_le_one (x : K)
  have h₁ := Row5FiniteFieldChart.abs_quadraticChar_le_one (1 - (x : K))
  refine abs_mul_le_one ?_ ?_ <;> split_ifs <;> first | exact h₀ | exact h₁ | simp

theorem quadraticChar_mul_self_of_ne {z : K} (hz : z ≠ 0) :
    (quadraticChar K z : ℝ) * quadraticChar K z = 1 := by
  rw [← Int.cast_mul, ← map_mul, ← sq, quadraticChar_sq_one' hz, Int.cast_one]

/-- **Klein multiplication of masks off the puncture**: for `x ≠ 1`,
`d₀^{b₀} d₁^{b₁}(x) d₀^{c₀} d₁^{c₁}(x) = d₀^{b₀ ⊕ c₀} d₁^{b₁ ⊕ c₁}(x)`. At `x = 1` the two sides
differ exactly when `b₁ = c₁ = true`. -/
theorem maskVal_mul_of_ne_one (b₀ b₁ c₀ c₁ : Bool) {x : Kˣ} (hx : x ≠ 1) :
    maskVal K b₀ b₁ x * maskVal K c₀ c₁ x = maskVal K (Bool.xor b₀ c₀) (Bool.xor b₁ c₁) x := by
  have hA := quadraticChar_mul_self_of_ne x.ne_zero
  have hB := quadraticChar_mul_self_of_ne (one_sub_ne_zero_of_ne_one hx)
  unfold maskVal
  generalize (quadraticChar K (x : K) : ℝ) = A at hA
  generalize (quadraticChar K (1 - (x : K)) : ℝ) = B at hB
  cases b₀ <;> cases b₁ <;> cases c₀ <;> cases c₁ <;>
    simp only [Bool.xor, Bool.false_eq_true, ite_false, ite_true, Bool.true_xor,
      Bool.false_xor, Bool.not_true, Bool.not_false] <;>
    first
      | ring1
      | linear_combination hA
      | linear_combination B * hA
      | linear_combination hB
      | linear_combination A * hB
      | linear_combination B * B * hA + hB

/-- **Evaluating leading masks.** The leading masks of `g` act as one diagonal matrix that is
bounded by `1` and agrees with the mask of their Klein product off the puncture `x = 1`. -/
theorem evalOpenPath_map_splitMasks (hq : Fintype.card K % 4 = 1) :
    ∀ g : List DetLetter, ∃ f : Kˣ → ℝ, (∀ x, |f x| ≤ 1) ∧
      (∀ x, x ≠ 1 → f x = maskVal K (splitMasks g).1.1 (splitMasks g).1.2 x) ∧
      evalOpenPath K hq (g.map OpenLetter.det) =
        Matrix.diagonal f * evalOpenPath K hq ((splitMasks g).2.map OpenLetter.det)
  | [] => ⟨fun _ => 1, by simp, fun x _ => by simp [splitMasks, maskVal], by
      simp [splitMasks, Matrix.diagonal_one]⟩
  | .mask b c :: g => by
    obtain ⟨f, hf1, hf, he⟩ := evalOpenPath_map_splitMasks hq g
    refine ⟨fun x => maskVal K b c x * f x, fun x => ?_, fun x hx => ?_, ?_⟩
    · exact abs_mul_le_one (abs_maskVal_le_one _ _ _) (hf1 x)
    · simp only [splitMasks]
      rw [hf x hx, maskVal_mul_of_ne_one _ _ _ _ hx]
    · simp only [List.map_cons, evalOpenPath, evalOpenLetter, evalDetLetter, maskMat,
        splitMasks]
      rw [he, ← Matrix.mul_assoc, Matrix.diagonal_mul_diagonal]
  | .perm π :: g => ⟨fun _ => 1, by simp, fun x _ => by simp [splitMasks, maskVal], by
      simp [splitMasks, Matrix.diagonal_one]⟩
  | .confStep :: g => ⟨fun _ => 1, by simp, fun x _ => by simp [splitMasks, maskVal], by
      simp [splitMasks, Matrix.diagonal_one]⟩

/-- `g` is a mask-list gap `h₁ U h₂` or `h₁ U h₂ R_π` (each `hᵢ` a list of masks) with Klein
products `k₁`, `k₂` and permutation `π` (`π = 1` when there is no permutation letter). -/
def IsMaskListGap (g : List DetLetter) (k₁ k₂ : Bool × Bool) (π : Equiv.Perm (Fin 3)) :
    Prop :=
  ∃ g' : List DetLetter, splitMasks g = (k₁, .confStep :: g') ∧
    ((splitMasks g' = (k₂, []) ∧ π = 1) ∨ splitMasks g' = (k₂, [.perm π]))

/-- The matrix of a mask-list gap. -/
theorem evalOpenPath_maskListGap (hq : Fintype.card K % 4 = 1) {g : List DetLetter}
    {k₁ k₂ : Bool × Bool} {π : Equiv.Perm (Fin 3)} (h : IsMaskListGap g k₁ k₂ π) :
    ∃ f₁ f₂ : Kˣ → ℝ, (∀ x, |f₁ x| ≤ 1) ∧ (∀ x, |f₂ x| ≤ 1) ∧
      (∀ x, x ≠ 1 → f₁ x = maskVal K k₁.1 k₁.2 x) ∧
      (∀ x, x ≠ 1 → f₂ x = maskVal K k₂.1 k₂.2 x) ∧
      evalOpenPath K hq (g.map OpenLetter.det) =
        Matrix.diagonal f₁ * (confTorusOp K * (Matrix.diagonal f₂ * permTorusMat K π)) := by
  obtain ⟨g', hs, ht⟩ := h
  obtain ⟨f₁, hf₁, he₁, hg⟩ := evalOpenPath_map_splitMasks hq g
  obtain ⟨f₂, hf₂, he₂, hg'⟩ := evalOpenPath_map_splitMasks hq g'
  rw [hs] at he₁ hg
  refine ⟨f₁, f₂, hf₁, hf₂, he₁, ?_, ?_⟩
  · rcases ht with ⟨ht, -⟩ | ht <;> rw [ht] at he₂ <;> exact he₂
  · rw [hg]
    simp only [List.map_cons, evalOpenPath, evalOpenLetter, evalDetLetter]
    rw [hg']
    rcases ht with ⟨ht, rfl⟩ | ht <;> rw [ht] <;>
      simp [evalOpenPath, evalOpenLetter, evalDetLetter, permTorusMat_one]

theorem evalOpenPath_gapPath_eq (hq : Fintype.card K % 4 = 1) (b₀ b₁ c₀ c₁ : Bool)
    (π : Equiv.Perm (Fin 3)) :
    evalOpenPath K hq (gapPath b₀ b₁ c₀ c₁ π) = Matrix.diagonal (maskVal K b₀ b₁) *
      (confTorusOp K * (Matrix.diagonal (maskVal K c₀ c₁) * permTorusMat K π)) := by
  simp only [gapPath, evalOpenPath, evalOpenLetter, evalDetLetter, maskMat, Matrix.mul_one]

end MaskLists

/-! ## Section 3: the puncture comparison -/

section Puncture

open Paley.Arithmetic.AppendixAS3

theorem triple_entry (f₁ f₂ : Kˣ → ℝ) (π : Equiv.Perm (Fin 3)) (y x : Kˣ) :
    (Matrix.diagonal f₁ * (confTorusOp K * (Matrix.diagonal f₂ * permTorusMat K π))) y x =
      ∑ z, f₁ y * f₂ z * (confTorusOp K y z * permTorusMat K π z x) := by
  rw [Matrix.diagonal_mul, Matrix.mul_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Matrix.diagonal_mul]
  ring

theorem abs_confTorusOp_le (hq : Fintype.card K % 4 = 1) (y z : Kˣ) :
    |confTorusOp K y z| ≤ (Real.sqrt (Fintype.card K))⁻¹ := by
  rw [AppendixASheaf.confTorusOp_apply hq, abs_mul,
    abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
  exact mul_le_of_le_one_right (inv_nonneg.mpr (Real.sqrt_nonneg _))
    (Row5FiniteFieldChart.abs_quadraticChar_le_one _)

theorem permTorusMat_nonneg (π : Equiv.Perm (Fin 3)) (z x : Kˣ) :
    0 ≤ permTorusMat K π z x := by
  unfold permTorusMat
  simp only [Matrix.of_apply]
  split_ifs <;> norm_num

/-- Each column of `R_π` on the torus has at most one entry `1`. -/
theorem sum_col_permTorusMat_le (π : Equiv.Perm (Fin 3)) (x : Kˣ) :
    ∑ z, permTorusMat K π z x ≤ 1 := by
  by_cases h : ∃ z₀ : Kˣ, Spectral.pgl2Act (Quartet.permPGL π) (some (x : K)) = some (z₀ : K)
  · obtain ⟨z₀, hz₀⟩ := h
    have := sum_mul_permTorusMat_of_eq π (fun _ => 1) hz₀
    simp only [one_mul] at this
    rw [this]
  · simp only [not_exists] at h
    have := sum_mul_permTorusMat_of_ne π (fun _ => 1) h
    simp only [one_mul] at this
    rw [this]
    norm_num

/-- Each row of `R_π` on the torus has at most one entry `1`, since `R_π` is injective. -/
theorem sum_row_permTorusMat_le (π : Equiv.Perm (Fin 3)) (z : Kˣ) :
    ∑ x, permTorusMat K π z x ≤ 1 := by
  have he : ∑ x, permTorusMat K π z x = ((Finset.univ.filter fun x : Kˣ =>
      Spectral.pgl2Act (Quartet.permPGL π) (some (x : K)) = some (z : K)).card : ℝ) := by
    simp [permTorusMat]
  rw [he]
  have hc : (Finset.univ.filter fun x : Kˣ =>
      Spectral.pgl2Act (Quartet.permPGL π) (some (x : K)) = some (z : K)).card ≤ 1 := by
    refine Finset.card_le_one.mpr fun a ha b hb => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    exact Units.ext (Option.some_injective _
      ((Spectral.pgl2Act_bijective (Quartet.permPGL π)).1 (ha.trans hb.symm)))
  exact_mod_cast hc

/-- The point mass at the puncture `1`. -/
def punct (y : Kˣ) : ℝ := if y = 1 then 1 else 0

omit [Fintype K] in
theorem punct_nonneg (y : Kˣ) : 0 ≤ punct y := by
  unfold punct
  split_ifs <;> norm_num

theorem sum_punct_mul (t : Kˣ) : ∑ x : Kˣ, punct (t * x) = 1 := by
  rw [show ∑ x : Kˣ, punct (t * x) = ∑ y : Kˣ, punct y from
    Fintype.sum_equiv (Equiv.mulLeft t) _ _ fun _ => rfl]
  simp [punct]

omit [Fintype K] in
theorem abs_mul_sub_le {f₁ f₂ g₁ g₂ : Kˣ → ℝ} (hf₁ : ∀ x, |f₁ x| ≤ 1) (hf₂ : ∀ x, |f₂ x| ≤ 1)
    (hg₁ : ∀ x, |g₁ x| ≤ 1) (hg₂ : ∀ x, |g₂ x| ≤ 1) (h₁ : ∀ x, x ≠ 1 → f₁ x = g₁ x)
    (h₂ : ∀ x, x ≠ 1 → f₂ x = g₂ x) (y z : Kˣ) :
    |f₁ y * f₂ z - g₁ y * g₂ z| ≤ 2 * (punct y + punct z) := by
  have hb : |f₁ y * f₂ z - g₁ y * g₂ z| ≤ 2 := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul]
    nlinarith [hf₁ y, hf₂ z, hg₁ y, hg₂ z, abs_nonneg (f₁ y), abs_nonneg (g₁ y),
      abs_nonneg (f₂ z), abs_nonneg (g₂ z)]
  have hy := punct_nonneg y
  have hz := punct_nonneg z
  by_cases hy1 : y = 1
  · have h1 : punct y = 1 := by simp [punct, hy1]
    linarith
  by_cases hz1 : z = 1
  · have h1 : punct z = 1 := by simp [punct, hz1]
    linarith
  rw [h₁ y hy1, h₂ z hz1, sub_self, abs_zero]
  positivity

/-- **Puncture comparison.** Changing the two masks of a gap `m₁ U m₂ R_π` at the puncture
`x = 1` only, by functions bounded by `1`, changes each diagonal sum by at most `4 / √q`. -/
theorem abs_diagSum_sub_le (hq : Fintype.card K % 4 = 1) {f₁ f₂ g₁ g₂ : Kˣ → ℝ}
    (π : Equiv.Perm (Fin 3)) (hf₁ : ∀ x, |f₁ x| ≤ 1) (hf₂ : ∀ x, |f₂ x| ≤ 1)
    (hg₁ : ∀ x, |g₁ x| ≤ 1) (hg₂ : ∀ x, |g₂ x| ≤ 1) (h₁ : ∀ x, x ≠ 1 → f₁ x = g₁ x)
    (h₂ : ∀ x, x ≠ 1 → f₂ x = g₂ x) (t : Kˣ) :
    |∑ x, (Matrix.diagonal f₁ * (confTorusOp K * (Matrix.diagonal f₂ * permTorusMat K π)))
        (t * x) x -
      ∑ x, (Matrix.diagonal g₁ * (confTorusOp K * (Matrix.diagonal g₂ * permTorusMat K π)))
        (t * x) x| ≤ 4 * (Real.sqrt (Fintype.card K))⁻¹ := by
  set s := (Real.sqrt (Fintype.card K))⁻¹ with hs_def
  have hs : 0 ≤ s := inv_nonneg.mpr (Real.sqrt_nonneg _)
  simp_rw [triple_entry, ← Finset.sum_sub_distrib]
  set R := permTorusMat K π
  have hterm (x z : Kˣ) :
      |f₁ (t * x) * f₂ z * (confTorusOp K (t * x) z * R z x) -
          g₁ (t * x) * g₂ z * (confTorusOp K (t * x) z * R z x)| ≤
        2 * s * (punct (t * x) * R z x) + 2 * s * (punct z * R z x) := by
    rw [← sub_mul, abs_mul, abs_mul, abs_of_nonneg (permTorusMat_nonneg π z x)]
    have h1 := abs_mul_sub_le hf₁ hf₂ hg₁ hg₂ h₁ h₂ (t * x) z
    have h2 := abs_confTorusOp_le hq (t * x) z
    have h3 := permTorusMat_nonneg π z x
    calc |f₁ (t * x) * f₂ z - g₁ (t * x) * g₂ z| * (|confTorusOp K (t * x) z| * R z x)
        ≤ (2 * (punct (t * x) + punct z)) * (s * R z x) :=
          mul_le_mul h1 (mul_le_mul_of_nonneg_right h2 h3) (mul_nonneg (abs_nonneg _) h3)
            (by linarith [punct_nonneg (t * x), punct_nonneg z])
      _ = 2 * s * (punct (t * x) * R z x) + 2 * s * (punct z * R z x) := by ring
  have hA : ∑ x : Kˣ, ∑ z : Kˣ, punct (t * x) * R z x ≤ 1 := by
    calc ∑ x : Kˣ, ∑ z : Kˣ, punct (t * x) * R z x
        = ∑ x : Kˣ, punct (t * x) * ∑ z, R z x := by simp only [Finset.mul_sum]
      _ ≤ ∑ x : Kˣ, punct (t * x) * 1 := by
          gcongr with x _
          · exact punct_nonneg _
          · exact sum_col_permTorusMat_le π x
      _ = 1 := by simp only [mul_one]; exact sum_punct_mul t
  have hB : ∑ x : Kˣ, ∑ z : Kˣ, punct z * R z x ≤ 1 := by
    rw [Finset.sum_comm]
    calc ∑ z : Kˣ, ∑ x : Kˣ, punct z * R z x
        = ∑ z : Kˣ, punct z * ∑ x, R z x := by simp only [Finset.mul_sum]
      _ ≤ ∑ z : Kˣ, punct z * 1 := by
          gcongr with z _
          · exact punct_nonneg _
          · exact sum_row_permTorusMat_le π z
      _ = 1 := by simp [punct]
  calc |∑ x, ∑ z, (f₁ (t * x) * f₂ z * (confTorusOp K (t * x) z * R z x) -
          g₁ (t * x) * g₂ z * (confTorusOp K (t * x) z * R z x))|
      ≤ ∑ x, ∑ z, |f₁ (t * x) * f₂ z * (confTorusOp K (t * x) z * R z x) -
          g₁ (t * x) * g₂ z * (confTorusOp K (t * x) z * R z x)| :=
        (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun x _ => Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ x, ∑ z, (2 * s * (punct (t * x) * R z x) + 2 * s * (punct z * R z x)) :=
        Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun z _ => hterm x z
    _ = 2 * s * (∑ x : Kˣ, ∑ z : Kˣ, punct (t * x) * R z x) +
          2 * s * (∑ x : Kˣ, ∑ z : Kˣ, punct z * R z x) := by
        simp only [Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ 2 * s * 1 + 2 * s * 1 := by gcongr
    _ = 4 * s := by ring

end Puncture

/-! ## Section 4: good Klein triples and Mellin bounds -/

section GoodGaps

/-- The Klein triples `(m₁, m₂, π)` of the gaps in `collapsingGaps`. -/
def collapseTriples : List ((Bool × Bool) × (Bool × Bool) × Equiv.Perm (Fin 3)) :=
  [((false, true), (false, false), permRr), ((true, true), (false, true), permRr),
    ((false, true), (true, false), permRx), ((true, true), (false, true), permRx),
    ((false, true), (true, true), 1), ((true, true), (false, true), 1)]

/-- The Klein triples `(1, 1, 1)` and `(d₀, d₀, 1)` of the gaps `U` and `d₀ U d₀`. -/
def zeroTriples : List ((Bool × Bool) × (Bool × Bool) × Equiv.Perm (Fin 3)) :=
  [((false, false), (false, false), 1), ((true, false), (true, false), 1)]

/-- The Klein triples whose literal gaps `[m₁, U, m₂, R_π]` have diagonal sums `O(q^{-1/2})`
by the collapse engine or vanish identically. -/
def goodTriples : List ((Bool × Bool) × (Bool × Bool) × Equiv.Perm (Fin 3)) :=
  collapseTriples ++ zeroTriples

/-- A mask-list gap `h₁ U h₂ [R_π]` whose Klein triple is good. -/
def GoodMaskGap (g : List DetLetter) : Prop :=
  ∃ (k₁ k₂ : Bool × Bool) (π : Equiv.Perm (Fin 3)), IsMaskListGap g k₁ k₂ π ∧
    (k₁, k₂, π) ∈ goodTriples

theorem abs_diagSum_gapPath_good_le (hq : Fintype.card K % 4 = 1) {k₁ k₂ : Bool × Bool}
    {π : Equiv.Perm (Fin 3)} (h : (k₁, k₂, π) ∈ goodTriples) (t : Kˣ) :
    |∑ x, evalOpenPath K hq (gapPath k₁.1 k₁.2 k₂.1 k₂.2 π) (t * x) x| ≤
      3 * (Real.sqrt (Fintype.card K))⁻¹ := by
  have hs : (0 : ℝ) ≤ 3 * (Real.sqrt (Fintype.card K))⁻¹ := by positivity
  simp only [goodTriples, collapseTriples, zeroTriples, List.cons_append, List.nil_append,
    List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  all_goals dsimp only
  · exact abs_diagSum_le_of_mem_collapsingGaps hq (by simp [collapsingGaps]) t
  · exact abs_diagSum_le_of_mem_collapsingGaps hq (by simp [collapsingGaps]) t
  · exact abs_diagSum_le_of_mem_collapsingGaps hq (by simp [collapsingGaps]) t
  · exact abs_diagSum_le_of_mem_collapsingGaps hq (by simp [collapsingGaps]) t
  · exact abs_diagSum_le_of_mem_collapsingGaps hq (by simp [collapsingGaps]) t
  · exact abs_diagSum_le_of_mem_collapsingGaps hq (by simp [collapsingGaps]) t
  · rw [diagSum_conf_eq_zero hq t, abs_zero]
    exact hs
  · rw [diagSum_d0_conf_d0_eq_zero hq t, abs_zero]
    exact hs

/-- **Diagonal sums of good mask-list gaps**: at most `7 / √q`, from `3 / √q` for the Klein
gap and `4 / √q` for the punctures. -/
theorem abs_diagSum_of_goodMaskGap (hq : Fintype.card K % 4 = 1) {g : List DetLetter}
    (hg : GoodMaskGap g) (t : Kˣ) :
    |∑ x, evalOpenPath K hq (g.map OpenLetter.det) (t * x) x| ≤
      7 * (Real.sqrt (Fintype.card K))⁻¹ := by
  obtain ⟨k₁, k₂, π, hgap, hmem⟩ := hg
  obtain ⟨f₁, f₂, hf₁, hf₂, he₁, he₂, he⟩ := evalOpenPath_maskListGap hq hgap
  have hcmp := abs_diagSum_sub_le hq π hf₁ hf₂ (abs_maskVal_le_one k₁.1 k₁.2)
    (abs_maskVal_le_one k₂.1 k₂.2) he₁ he₂ t
  rw [← evalOpenPath_gapPath_eq hq, ← he] at hcmp
  have hb := abs_diagSum_gapPath_good_le hq hmem t
  set A := ∑ x, evalOpenPath K hq (g.map OpenLetter.det) (t * x) x
  set B := ∑ x, evalOpenPath K hq (gapPath k₁.1 k₁.2 k₂.1 k₂.2 π) (t * x) x
  calc |A| = |(A - B) + B| := by rw [sub_add_cancel]
    _ ≤ |A - B| + |B| := abs_add_le _ _
    _ ≤ 4 * (Real.sqrt (Fintype.card K))⁻¹ + 3 * (Real.sqrt (Fintype.card K))⁻¹ :=
        add_le_add hcmp hb
    _ = 7 * (Real.sqrt (Fintype.card K))⁻¹ := by ring

theorem const_mul_inv_sqrt_div (hq : Fintype.card K % 4 = 1) (C X : ℝ) :
    C * (Real.sqrt (Fintype.card K))⁻¹ * X / Real.sqrt (Fintype.card Kˣ) =
      C * X / Real.sqrt ((Fintype.card K : ℝ) * ((Fintype.card K : ℝ) - 1)) := by
  rw [card_units_real hq, Real.sqrt_mul (Nat.cast_nonneg _)]
  field_simp

omit [DecidableEq K] in
theorem div_sqrt_mul_le_const (hq : Fintype.card K % 4 = 1) {X : ℝ} (hX : 0 ≤ X) :
    X / Real.sqrt ((Fintype.card K : ℝ) * ((Fintype.card K : ℝ) - 1)) ≤
      X / Real.sqrt (Fintype.card K) := by
  have h5 := five_le_card hq
  exact div_le_div_of_nonneg_left hX (Real.sqrt_pos.mpr (by linarith))
    (Real.sqrt_le_sqrt (by nlinarith))

/-- **One Mellin letter before a good mask-list gap**, for all degrees:
`|τ(E_{a,b} h₁ U h₂ R_π)| ≤ 7 (a + 1)(b + 1) / √(q (q - 1))`. -/
theorem abs_openPathNormTrace_mellin_maskList_le (hq : Fintype.card K % 4 = 1) (a b : ℕ)
    {g : List DetLetter} (hg : GoodMaskGap g) :
    |openPathNormTrace K hq (.mellin a b :: g.map OpenLetter.det)| ≤
      7 * (((a : ℝ) + 1) * ((b : ℝ) + 1)) /
        Real.sqrt ((Fintype.card K : ℝ) * ((Fintype.card K : ℝ) - 1)) := by
  rw [← const_mul_inv_sqrt_div hq]
  exact abs_openPathNormTrace_mellin_cons_le hq a b _ (abs_diagSum_of_goodMaskGap hq hg)

/-- **Two Mellin letters around a good mask-list gap**, for all degrees:
`|τ(E_{a,b} h₁ U h₂ R_π E_{c,d})| ≤ 7 (a + 1)(b + 1)(c + 1)(d + 1) / √(q (q - 1))`. -/
theorem abs_openPathNormTrace_mellin_maskList_mellin_le (hq : Fintype.card K % 4 = 1)
    (a b c d : ℕ) {g : List DetLetter} (hg : GoodMaskGap g) :
    |openPathNormTrace K hq ([.mellin a b] ++ g.map OpenLetter.det ++ [.mellin c d])| ≤
      7 * ((((c : ℝ) + 1) * ((d : ℝ) + 1)) * (((a : ℝ) + 1) * ((b : ℝ) + 1))) /
        Real.sqrt ((Fintype.card K : ℝ) * ((Fintype.card K : ℝ) - 1)) := by
  rw [← const_mul_inv_sqrt_div hq]
  exact abs_openPathNormTrace_mellin_gap_mellin_le hq a b c d _
    (abs_diagSum_of_goodMaskGap hq hg)

end GoodGaps

/-! ## Section 5: the mask-list shapes and the ultra-residual family -/

section Classification

open MellinOnlyPathClassification Paley.FreeProb.Row5FromMellinOnlyOpenWord MellinOpenWord

/-- **The new closed shapes:** one Mellin letter followed by a good mask-list gap, or two Mellin
letters around one. -/
def MaskListShape (w : OpenPath) : Prop :=
  ∃ g : List DetLetter, GoodMaskGap g ∧ ((∃ a b : ℕ, w = .mellin a b :: g.map OpenLetter.det) ∨
    ∃ a b c d : ℕ, w = [.mellin a b] ++ g.map OpenLetter.det ++ [.mellin c d])

/-- Some cyclic rotation has a `MaskListShape`. -/
def IsMaskListMellinOnlyPath (w : OpenPath) : Prop := RotClosure MaskListShape w

theorem bounded_maskListShape : Bounded64 7 MaskListShape := by
  rintro w ⟨g, hg, ⟨a, b, rfl⟩ | ⟨a, b, c, d, rfl⟩⟩ F _ _ _ hq
  · refine (abs_openPathNormTrace_mellin_maskList_le hq a b hg).trans
      ((div_sqrt_mul_le_const hq (by positivity)).trans (div_sqrt_le_of_le le_rfl ?_))
    refine mul_le_mul_of_nonneg_left ((mellin_factor_le_sixtyFour a b).trans
      (pow_le_pow_right₀ (by norm_num) ?_)) (by norm_num)
    rw [wordComplexity_cons]
    omega
  · refine (abs_openPathNormTrace_mellin_maskList_mellin_le hq a b c d hg).trans
      ((div_sqrt_mul_le_const hq (by positivity)).trans (div_sqrt_le_of_le le_rfl ?_))
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    calc (((c : ℝ) + 1) * ((d : ℝ) + 1)) * (((a : ℝ) + 1) * ((b : ℝ) + 1))
        ≤ 64 ^ (OpenLetter.mellin c d).complexity * 64 ^ (OpenLetter.mellin a b).complexity :=
          mul_le_mul (mellin_factor_le_sixtyFour c d) (mellin_factor_le_sixtyFour a b)
            (by positivity) (by positivity)
      _ = 64 ^ ((OpenLetter.mellin a b).complexity + (OpenLetter.mellin c d).complexity) := by
          rw [← pow_add, add_comm]
      _ ≤ 64 ^ wordComplexity ([.mellin a b] ++ g.map OpenLetter.det ++ [.mellin c d]) := by
          refine pow_le_pow_right₀ (by norm_num) ?_
          simp only [wordComplexity_append, wordComplexity_cons, wordComplexity_nil]
          omega

/-- **`thm:open` holds on every rotation of a mask-list shape, with no hypothesis.** -/
theorem openWordCancellationOn_maskList : OpenWordCancellationOn IsMaskListMellinOnlyPath :=
  bounded_maskListShape.rot.openWordCancellationOn (by norm_num)

/-- Every collapsing gap of the earlier module is a good mask-list gap. -/
theorem exists_goodMaskGap_of_mem_collapsingGaps {g : OpenPath} (hg : g ∈ collapsingGaps) :
    ∃ g' : List DetLetter, g = g'.map OpenLetter.det ∧ GoodMaskGap g' := by
  simp only [collapsingGaps, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨[.mask false true, .confStep, .perm permRr], rfl, (false, true), (false, false),
      permRr, ⟨[.perm permRr], rfl, .inr rfl⟩, by simp [goodTriples, collapseTriples]⟩
  · exact ⟨[.mask false true, .confStep, .mask false false, .perm permRr], rfl, (false, true),
      (false, false), permRr, ⟨[.mask false false, .perm permRr], rfl, .inr rfl⟩,
      by simp [goodTriples, collapseTriples]⟩
  · exact ⟨[.mask true true, .confStep, .mask false true, .perm permRr], rfl, (true, true),
      (false, true), permRr, ⟨[.mask false true, .perm permRr], rfl, .inr rfl⟩,
      by simp [goodTriples, collapseTriples]⟩
  · exact ⟨[.mask false true, .confStep, .mask true false, .perm permRx], rfl, (false, true),
      (true, false), permRx, ⟨[.mask true false, .perm permRx], rfl, .inr rfl⟩,
      by simp [goodTriples, collapseTriples]⟩
  · exact ⟨[.mask true true, .confStep, .mask false true, .perm permRx], rfl, (true, true),
      (false, true), permRx, ⟨[.mask false true, .perm permRx], rfl, .inr rfl⟩,
      by simp [goodTriples, collapseTriples]⟩
  · exact ⟨[.mask false true, .confStep, .mask true true, .perm 1], rfl, (false, true),
      (true, true), 1, ⟨[.mask true true, .perm 1], rfl, .inr rfl⟩,
      by simp [goodTriples, collapseTriples]⟩
  · exact ⟨[.mask true true, .confStep, .mask false true, .perm 1], rfl, (true, true),
      (false, true), 1, ⟨[.mask false true, .perm 1], rfl, .inr rfl⟩,
      by simp [goodTriples, collapseTriples]⟩

/-- The mask-list shapes contain the collapse shapes. -/
theorem maskListShape_of_collapseShape {w : OpenPath} (h : CollapseShape w) : MaskListShape w := by
  obtain ⟨g, hg, hw⟩ := h
  obtain ⟨g', rfl, hg'⟩ := exists_goodMaskGap_of_mem_collapsingGaps hg
  exact ⟨g', hg', hw⟩

theorem isMaskList_of_isCollapse {w : OpenPath} (h : IsCollapseMellinOnlyPath w) :
    IsMaskListMellinOnlyPath w :=
  h.mono fun _ => maskListShape_of_collapseShape

/-- Strict residual single-Mellin paths outside the mask-list family. -/
def IsUltraResidualSingleMellinPath (w : OpenPath) : Prop :=
  IsStrictResidualSingleMellinPath w ∧ ¬ IsMaskListMellinOnlyPath w

/-- Strict residual multi-Mellin paths outside the mask-list family. -/
def IsUltraResidualMultiMellinPath (w : OpenPath) : Prop :=
  IsStrictResidualMultiMellinPath w ∧ ¬ IsMaskListMellinOnlyPath w

/-- **The ultra-residual family**: the strict residual family minus the mask-list paths. -/
def IsUltraResidualMellinOnlyPath (w : OpenPath) : Prop :=
  IsUltraResidualSingleMellinPath w ∨ IsUltraResidualMultiMellinPath w

/-- `thm:open` on the ultra-residual family gives it on the strict residual family. -/
theorem openWordCancellationOn_strict_of_ultra
    (hres : OpenWordCancellationOn IsUltraResidualMellinOnlyPath) :
    OpenWordCancellationOn IsStrictResidualMellinOnlyPath := by
  refine (openWordCancellationOn_or openWordCancellationOn_maskList hres).mono fun w hw => ?_
  by_cases hm : IsMaskListMellinOnlyPath w
  · exact .inl hm
  · rcases hw with hw | hw
    · exact .inr (.inl ⟨hw, hm⟩)
    · exact .inr (.inr ⟨hw, hm⟩)

/-- `thm:open` on the ultra-residual family gives it on the old residual family. -/
theorem openWordCancellationOn_residual_of_ultra
    (hres : OpenWordCancellationOn IsUltraResidualMellinOnlyPath) :
    OpenWordCancellationOn IsResidualMellinOnlyPath :=
  openWordCancellationOn_residual_of_strict (openWordCancellationOn_strict_of_ultra hres)

end Classification

/-! ## Section 6: witnesses -/

section Witness

open MellinOnlyPathClassification Paley.FreeProb.Row5FromMellinOnlyOpenWord MellinOpenWord

/-- A mask-list shape is `E_{a,b}` followed by a good gap, or two Mellin letters around one. -/
theorem not_maskListShape_of {r : OpenPath}
    (h₁ : ∀ g : List DetLetter, GoodMaskGap g → r.tail ≠ g.map OpenLetter.det)
    (h₂ : ∀ g : List DetLetter, GoodMaskGap g → r.tail.dropLast ≠ g.map OpenLetter.det) :
    ¬ MaskListShape r := by
  rintro ⟨g, hg, ⟨a, b, rfl⟩ | ⟨a, b, c, d, rfl⟩⟩
  · exact h₁ g hg rfl
  · exact h₂ g hg (by simp)

theorem ne_map_det_of_mellin_mem {l : OpenPath} {a b : ℕ} (h : OpenLetter.mellin a b ∈ l)
    (g : List DetLetter) : l ≠ g.map OpenLetter.det := by
  rintro rfl
  simp at h

theorem ne_map_det_of_not_good {g₀ : List DetLetter} (h : ¬ GoodMaskGap g₀)
    (g : List DetLetter) (hg : GoodMaskGap g) : g₀.map OpenLetter.det ≠ g.map OpenLetter.det :=
  fun e => h (map_det_injective e ▸ hg)

/-- `[d₁, U, R_j]` has Klein triple `(d₁, 1, R_j)`, which is not good. -/
theorem not_good_d1_conf_Rj : ¬ GoodMaskGap [.mask false true, .confStep, .perm permRj] := by
  rintro ⟨k₁, k₂, π, ⟨g', h1, h2⟩, hmem⟩
  simp only [splitMasks, Bool.xor_false, Prod.mk.injEq, List.cons.injEq, true_and] at h1
  obtain ⟨rfl, rfl⟩ := h1
  simp only [splitMasks, Prod.mk.injEq, reduceCtorEq, and_false, false_and, false_or,
    List.cons.injEq, DetLetter.perm.injEq, and_true] at h2
  obtain ⟨rfl, rfl⟩ := h2
  revert hmem
  decide

/-- `[d₁, U]` has Klein triple `(d₁, 1, 1)`, which is not good. -/
theorem not_good_d1_conf : ¬ GoodMaskGap [.mask false true, .confStep] := by
  rintro ⟨k₁, k₂, π, ⟨g', h1, h2⟩, hmem⟩
  simp only [splitMasks, Bool.xor_false, Prod.mk.injEq, List.cons.injEq, true_and] at h1
  obtain ⟨rfl, rfl⟩ := h1
  simp only [splitMasks, Prod.mk.injEq, and_true, reduceCtorEq, and_false, or_false] at h2
  obtain ⟨rfl, rfl⟩ := h2
  revert hmem
  decide

/-- `[U, R_j]` has Klein triple `(1, 1, R_j)`, which is not good. -/
theorem not_good_conf_Rj : ¬ GoodMaskGap [.confStep, .perm permRj] := by
  rintro ⟨k₁, k₂, π, ⟨g', h1, h2⟩, hmem⟩
  simp only [splitMasks, Prod.mk.injEq, List.cons.injEq, true_and] at h1
  obtain ⟨rfl, rfl⟩ := h1
  simp only [splitMasks, Prod.mk.injEq, reduceCtorEq, and_false, false_and, false_or,
    List.cons.injEq, DetLetter.perm.injEq, and_true] at h2
  obtain ⟨rfl, rfl⟩ := h2
  revert hmem
  decide

/-- No rotation of `[E_{1,0}, d₁, U, R_j]` is a mask-list shape. -/
theorem openSingle_not_maskList : ¬ IsMaskListMellinOnlyPath openSinglePath := by
  have hm {l : OpenPath} (h : OpenLetter.mellin 1 0 ∈ l) :
      ∀ g : List DetLetter, GoodMaskGap g → l ≠ g.map OpenLetter.det :=
    fun g _ => ne_map_det_of_mellin_mem h g
  intro h
  rcases rotClosure_four h with h | h | h | h
  · refine not_maskListShape_of ?_ ?_ h
    · exact ne_map_det_of_not_good not_good_d1_conf_Rj
    · exact ne_map_det_of_not_good not_good_d1_conf
  · refine not_maskListShape_of (hm (by simp)) ?_ h
    exact ne_map_det_of_not_good not_good_conf_Rj
  · exact not_maskListShape_of (hm (by simp)) (hm (by simp)) h
  · exact not_maskListShape_of (hm (by simp)) (hm (by simp)) h

/-- No rotation of `[E_{1,0}, d₁, U, R_j, E_{1,0}]` is a mask-list shape. -/
theorem openMulti_not_maskList : ¬ IsMaskListMellinOnlyPath openMultiPath := by
  have hm {l : OpenPath} (h : OpenLetter.mellin 1 0 ∈ l) :
      ∀ g : List DetLetter, GoodMaskGap g → l ≠ g.map OpenLetter.det :=
    fun g _ => ne_map_det_of_mellin_mem h g
  intro h
  rcases rotClosure_five h with h | h | h | h | h
  · refine not_maskListShape_of (hm (by simp)) ?_ h
    exact ne_map_det_of_not_good not_good_d1_conf_Rj
  all_goals exact not_maskListShape_of (hm (by simp)) (hm (by simp)) h

/-- **`[E_{1,0}, d₁, U, R_j]` is still residual.** Its Klein triple `(d₁, 1, R_j)` has diagonal
sums `q^{-1/2} ∑ₓ χ(x (t x - 1)(t x² - 1))` (degree four, genus one), so the elementary
collapse does not apply. -/
theorem isUltraResidualSingle_openSinglePath :
    IsUltraResidualSingleMellinPath openSinglePath :=
  ⟨isStrictResidualSingle_openSinglePath, openSingle_not_maskList⟩

/-- **`[E_{1,0}, d₁, U, R_j, E_{1,0}]` is still residual.** -/
theorem isUltraResidualMulti_openMultiPath : IsUltraResidualMultiMellinPath openMultiPath :=
  ⟨isStrictResidualMulti_openMultiPath, openMulti_not_maskList⟩

/-- The cyclic rotations of a six-letter path. -/
theorem rotClosure_six {P : OpenPath → Prop} {s₁ s₂ s₃ s₄ s₅ s₆ : OpenLetter} :
    RotClosure P [s₁, s₂, s₃, s₄, s₅, s₆] →
      P [s₁, s₂, s₃, s₄, s₅, s₆] ∨ P [s₂, s₃, s₄, s₅, s₆, s₁] ∨ P [s₃, s₄, s₅, s₆, s₁, s₂] ∨
        P [s₄, s₅, s₆, s₁, s₂, s₃] ∨ P [s₅, s₆, s₁, s₂, s₃, s₄] ∨
          P [s₆, s₁, s₂, s₃, s₄, s₅] := by
  rintro ⟨x, y, h, hP⟩
  rcases x with _ | ⟨x₁, _ | ⟨x₂, _ | ⟨x₃, _ | ⟨x₄, _ | ⟨x₅, _ | ⟨x₆, _ | ⟨x₇, x⟩⟩⟩⟩⟩⟩⟩ <;>
    simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
  · subst h; simp_all
  · obtain ⟨rfl, rfl⟩ := h; simp_all
  · obtain ⟨rfl, rfl, rfl⟩ := h; simp_all
  · obtain ⟨rfl, rfl, rfl, rfl⟩ := h; simp_all
  · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h; simp_all
  · obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := h; simp_all
  · obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h; simp_all
  · simp at h

/-- `[E_{1,0}, d₁, U, d₀, d₀, R_r]`: the mask list `d₀ d₀` has Klein product `1`, so the gap is
`[d₁, U, R_r]` off the punctures. -/
abbrev closedSinglePath : OpenPath :=
  [.mellin 1 0, .det (.mask false true), .det .confStep, .det (.mask true false),
    .det (.mask true false), .det (.perm permRr)]

/-- The gap of `closedSinglePath`. -/
abbrev closedGap : List DetLetter :=
  [.mask false true, .confStep, .mask true false, .mask true false, .perm permRr]

theorem not_evenLabels_closedNF : ¬ EvenLabels (detNormalForm closedGap) := by
  intro h
  have := h 1 (by decide)
  revert this
  decide

/-- A rotation `p E_{1,0} s` of `closedSinglePath` (with `s p` its gap) is in no closed,
marginal or collapse shape. -/
theorem closedSingle_aux {r : OpenPath} (p s : List DetLetter)
    (hr : r = p.map OpenLetter.det ++ [.mellin 1 0] ++ s.map OpenLetter.det)
    (hgap : s ++ p = closedGap) (hperm : .det (.perm permRr) ∈ r) (hcount : countMellin r = 1)
    {l : OpenLetter} (hl : ¬ dilationLetter l) (hmem : l ∈ r.dropLast.dropLast)
    (h₁ : r.tail ∉ collapsingGaps) (h₂ : r.tail.dropLast ∉ collapsingGaps) :
    (¬ ClosedShape r ∧ ¬ MarginalShape r) ∧ ¬ CollapseShape r := by
  subst hr
  refine ⟨not_closed_marginal_of_single (π := permRr) not_evenLabels_closedNF (by decide) hperm
    hcount (fun _ h => hgap ▸ singleGapShape_split h) (not_dilationPermShape_of_mem hl hmem),
    not_collapseShape_of h₁ h₂⟩

theorem closedSingle_rot :
    ((¬ ClosedShape closedSinglePath ∧ ¬ MarginalShape closedSinglePath) ∧
      ¬ CollapseShape closedSinglePath) ∧
    ((¬ ClosedShape (closedSinglePath.rotate 1) ∧ ¬ MarginalShape (closedSinglePath.rotate 1)) ∧
      ¬ CollapseShape (closedSinglePath.rotate 1)) ∧
    ((¬ ClosedShape (closedSinglePath.rotate 2) ∧ ¬ MarginalShape (closedSinglePath.rotate 2)) ∧
      ¬ CollapseShape (closedSinglePath.rotate 2)) ∧
    ((¬ ClosedShape (closedSinglePath.rotate 3) ∧ ¬ MarginalShape (closedSinglePath.rotate 3)) ∧
      ¬ CollapseShape (closedSinglePath.rotate 3)) ∧
    ((¬ ClosedShape (closedSinglePath.rotate 4) ∧ ¬ MarginalShape (closedSinglePath.rotate 4)) ∧
      ¬ CollapseShape (closedSinglePath.rotate 4)) ∧
    ((¬ ClosedShape (closedSinglePath.rotate 5) ∧ ¬ MarginalShape (closedSinglePath.rotate 5)) ∧
      ¬ CollapseShape (closedSinglePath.rotate 5)) := by
  have hd1 : ¬ dilationLetter (.det (.mask false true)) := id
  have hRr : ¬ dilationLetter (.det (.perm permRr)) := id
  refine ⟨closedSingle_aux [] closedGap rfl rfl (by simp) rfl hd1 (by simp)
      (by simp [collapsingGaps, witnessGap, gapPath])
      (by simp [collapsingGaps, witnessGap, gapPath]),
    closedSingle_aux closedGap [] rfl rfl (by simp) rfl hd1 (by simp)
      (by simp [collapsingGaps, witnessGap, gapPath])
      (by simp [collapsingGaps, witnessGap, gapPath]),
    closedSingle_aux [.confStep, .mask true false, .mask true false, .perm permRr]
      [.mask false true] rfl rfl (by simp) rfl hRr (by simp)
      (by simp [collapsingGaps, witnessGap, gapPath])
      (by simp [collapsingGaps, witnessGap, gapPath]),
    closedSingle_aux [.mask true false, .mask true false, .perm permRr]
      [.mask false true, .confStep] rfl rfl (by simp) rfl hRr (by simp)
      (by simp [collapsingGaps, witnessGap, gapPath])
      (by simp [collapsingGaps, witnessGap, gapPath]),
    closedSingle_aux [.mask true false, .perm permRr]
      [.mask false true, .confStep, .mask true false] rfl rfl (by simp) rfl hRr (by simp)
      (by simp [collapsingGaps, witnessGap, gapPath])
      (by simp [collapsingGaps, witnessGap, gapPath]),
    closedSingle_aux [.perm permRr]
      [.mask false true, .confStep, .mask true false, .mask true false] rfl rfl (by simp) rfl
      hRr (by simp) (by simp [collapsingGaps, witnessGap, gapPath])
      (by simp [collapsingGaps, witnessGap, gapPath])⟩

/-- **`[E_{1,0}, d₁, U, d₀, d₀, R_r]` was strictly residual**: admissible, Mellin-only, and no
rotation is closed, marginal or a literal collapse shape. -/
theorem isStrictResidualSingle_closedSinglePath :
    IsStrictResidualSingleMellinPath closedSinglePath := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := closedSingle_rot
  refine ⟨⟨fun s hs d h => by subst h; simp at hs,
    ⟨⟨.mellin 1 0, List.mem_cons_self, rfl⟩, by simp [AdmissibleFrom]⟩, fun h => ?_,
    fun h => ?_⟩, fun h => ?_, rfl⟩
  · rcases rotClosure_six h with h | h | h | h | h | h
    exacts [h₁.1.1 h, h₂.1.1 h, h₃.1.1 h, h₄.1.1 h, h₅.1.1 h, h₆.1.1 h]
  · rcases rotClosure_six h with h | h | h | h | h | h
    exacts [h₁.1.2 h, h₂.1.2 h, h₃.1.2 h, h₄.1.2 h, h₅.1.2 h, h₆.1.2 h]
  · rcases rotClosure_six h with h | h | h | h | h | h
    exacts [h₁.2 h, h₂.2 h, h₃.2 h, h₄.2 h, h₅.2 h, h₆.2 h]

/-- **`[E_{1,0}, d₁, U, d₀, d₀, R_r]` is now closed**: it is a mask-list shape. -/
theorem isMaskList_closedSinglePath : IsMaskListMellinOnlyPath closedSinglePath :=
  RotClosure.self ⟨closedGap, ⟨(false, true), (false, false), permRr,
    ⟨[.mask true false, .mask true false, .perm permRr], rfl, .inr rfl⟩,
    by simp [goodTriples, collapseTriples]⟩, .inl ⟨1, 0, rfl⟩⟩

/-- So the ultra-residual family is strictly smaller than the strict residual family. -/
theorem not_isUltraResidual_closedSinglePath :
    ¬ IsUltraResidualMellinOnlyPath closedSinglePath := by
  rintro (⟨-, h⟩ | ⟨-, h⟩) <;> exact h isMaskList_closedSinglePath

end Witness

end Arithmetic

/-! ## Section 7: the frozen Row 5 conjunction from the ultra-residual family -/

section FrozenRow5

open MellinOnlyPathClassification Paley.FreeProb.Row5FromMellinOnlyOpenWord

/-- **The literal frozen Row 5 conjunction** from `lem:marginal` and `thm:open` on the
ultra-residual family. -/
theorem cliqueBound_c68634297_of_marginal_and_ultraResidual (hmarg : Mellin.MellinMarginalStmt)
    (hres : OpenWordCancellationOn IsUltraResidualMellinOnlyPath) :
    paleyCliqueConst ≤ ((Real.sqrt (4 * (35330 / 100000 : ℝ) / 3) : ℝ) : EReal) ∧
      Real.sqrt (4 * (35330 / 100000 : ℝ) / 3) < (68634297 / 100000000 : ℝ) :=
  cliqueBound_c68634297_of_marginal_and_strictResidual hmarg
    (openWordCancellationOn_strict_of_ultra hres)

/-- The same with the decimal literals `0.35330` and `0.68634297`. -/
theorem cliqueBound_c68634297_of_marginal_and_ultraResidual_decimal
    (hmarg : Mellin.MellinMarginalStmt)
    (hres : OpenWordCancellationOn IsUltraResidualMellinOnlyPath) :
    paleyCliqueConst ≤ ((Real.sqrt (4 * (0.35330 : ℝ) / 3) : ℝ) : EReal) ∧
      Real.sqrt (4 * (0.35330 : ℝ) / 3) < 0.68634297 :=
  frozen_decimal_iff.mpr (cliqueBound_c68634297_of_marginal_and_ultraResidual hmarg hres)

end FrozenRow5

end Paley.Arithmetic.Row5ResidualSingleMellin
