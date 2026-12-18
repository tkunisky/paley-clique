/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.Toolkit.MellinSheafStep
public import Paley.Arithmetic.MellinAndOpenWordSealing

/-!
# Mellin open words with `d₁`-masked conference steps and mask-permutation gaps

This module extends the single- and two-Mellin open-path bounds of
`AppendixAMellinSheafStep` and `MellinAndOpenWordSealingPush` toward
`MellinOnlyOpenWordCancellationStmt`, for every finite field with `q ≡ 1 (mod 4)`.
Nothing here uses that `q` is prime, and every bound is unconditional.

1. **Hadamard collapse (Section 1).** By `mellinOp_one_zero_eq_hadamard`,
 `(E_{1,0})_{x,y} = √q U_{x,y} (U d₀ U)_{x,y}`, and `U_{x,y} U_{y,x} = q⁻¹ [x ≠ y]` because
 `χ(-1) = 1` (`confTorusOp_mul_swap`). So for diagonal weights `D, D'`,
 `Tr(E_{1,0} D U D') = q^{-1/2} ∑_{x ≠ y} D'(x) (U d₀ U)_{x,y} D(y)`
 (`trace_mellin_one_zero_diag_conf_diag`), and if `|D|, |D'| ≤ 1` this is at most
 `2 (q - 1) / √q` (`abs_trace_mellin_one_zero_diag_conf_diag_le`), from `‖U d₀ U‖ ≤ 1`.
2. **One Mellin letter, one conference step (Section 2).** If the cyclic gap of `E_{1,0}` or
 `E_{0,1}` is `h₁ U h₂` with `h₁, h₂` lists of Klein masks, the normalized trace is at most
 `2 / √q` (`abs_openPathNormTrace_mellin_maskConf_le`). This covers the conference labels
 `1` and `3` (`d₁ U d₁`, `d₀ d₁ U d₀ d₁`) left open by `abs_openPathNormTrace_single_mellin`,
 for example `[E_{1,0}, d₁, U]`. `E_{0,1}` reduces to `E_{1,0}` through `E_{0,1} = d₀ E_{1,0} d₀`.
3. **Permutation support (Section 3).** A deterministic list without conference steps evaluates
 to a matrix supported on the graph of the Möbius map of its total mark permutation `gapPerm`,
 with entries of absolute value at most one (`permSupported_evalOpenPath`). If that permutation
 is not the identity, the trace against any convolution `C_h` is at most `2 ∑ |h|`
 (`abs_trace_convMat_mul_le`, from `card_perm_ratio_le_two`), and `∑ |h| ≤ √(q - 1) ‖C_h‖`
 (`sum_abs_le_of_matOpNormLe`).
4. **Mask-permutation gaps (Section 4).** For all degrees `(a, b)` and `(c, d)`:
 - one Mellin letter whose cyclic gap is a mask-permutation list with nontrivial total
 permutation has normalized trace at most `2 (a + 1)(b + 1) / √(q - 1)`
 (`abs_openPathNormTrace_mellin_maskPerm_le`);
 - `[E_{a,b}] ++ g ++ [E_{c,d}]` with `g` such a list has normalized trace at most
 `2 (a + 1)(b + 1)(c + 1)(d + 1) / √(q - 1) ≤ 3 (a + 1)(b + 1)(c + 1)(d + 1) / √q`
 (`abs_openPathNormTrace_mellin_maskPerm_mellin_le`, `..._le_sqrt`), since `E_{c,d} E_{a,b}`
 is a convolution. With `g = m R_π`, `π ≠ 1`, this is every `0`-`U` gap with a
 nontrivial permutation (`20` pairs, including all `16` non-stabilizer pairs with
 `π ∉ {1, R_j}` and the `2` non-stabilizer pairs `(d₁, R_j)`, `(d₀ d₁, R_j)`);
 - `[E_{a,b}, m, E_{c,d}]` with `m = d₁` or `d₀ d₁` has normalized trace exactly
 `-k(1) / (q - 1)`, where `k` is the kernel of `E_{c,d} E_{a,b}`, so at most
 `(a + 1)(b + 1)(c + 1)(d + 1) / (q - 1)` (`abs_openPathNormTrace_mellin_d1_mellin_le`),
 from `∑_{x ∈ Kˣ} d₀^ε d₁ (x) = -1` (`sum_maskVal_d1`).
 Together these cover `22` of the `24` mask-permutation pairs `m R_π`, including all `20`
 non-stabilizer pairs, for all degrees.
5. **Exact traces (Section 5).** `Tr(E_{1,0} D U) = 2 q^{-3/2} ∑ₓ χ(x) D(x)` for every diagonal
 weight `D` (`trace_mellin_one_zero_diag_conf`), from the column sums `χ(y) / q` and the
 diagonal `-χ(x) / q` of `U d₀ U`. In particular `[E_{1,0}, d₁, U]` and `[E_{1,0}, d₀ d₁, U]`
 have normalized trace exactly `-2 / (q^{3/2} (q - 1))` (`openPathNormTrace_mellin_d1_conf`),
 which matches a direct computation for `p = 13, 29, 37, 53, 61`.

Not done here:
- The Hadamard collapse uses one conference step: for a gap with two or more conference steps,
 `U ⊙ Mᵀ` is no longer of rank one off the diagonal, and the same argument gives only the trivial
 bound `|Tr(E_{1,0} M)| ≤ (q - 1) ‖M‖`. So it does not apply to arbitrary deterministic words.
- One Mellin letter with a conference step and a nontrivial permutation in the same cyclic gap
 (labels `1, 3`), and `E_{a,b}` with `a + b ≥ 2` against a `d₁`-masked conference step.
- Two Mellin letters across a gap with a conference step (note that `[E_{1,0}, d₁, U, E_{1,0}]`
 was subsequently closed by the one-`d₁` dilation theorem of `MellinDegreeFourAndOpenPush`,
 while multi-`d₁` / non-dilation gaps remain open):
 `E E'` is a convolution but not a Hadamard product, and the mask-only case leads to mixed
 character sums `∑ₓ η(x) χ(y - x) χ(1 - x)` that need a Weil bound.
- Paths with three or more Mellin letters, and the full `MellinOnlyOpenWordCancellationStmt`.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

noncomputable section

namespace Paley.Arithmetic.AppendixAMellinMulti

open AppendixAAdmissible AppendixAMellinStep
open scoped Matrix

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

/-! ## Section 1: the Hadamard collapse of `E_{1,0}` against one conference step -/

section Hadamard

/-- The word `U d₀ U` whose Hadamard product with `U` is `q^{-1/2} E_{1,0}`. -/
def hadW (K : Type) [Field K] [Fintype K] [DecidableEq K] : Matrix Kˣ Kˣ ℝ :=
  confTorusOp K * maskMat K true false * confTorusOp K

/-- `U_{x,y} U_{y,x} = q⁻¹` off the diagonal and `0` on it, since `χ(-1) = 1`. -/
theorem confTorusOp_mul_swap (hq : Fintype.card K % 4 = 1) (x y : Kˣ) :
    confTorusOp K x y * confTorusOp K y x =
      if x = y then 0 else (Fintype.card K : ℝ)⁻¹ := by
  rw [AppendixASheaf.confTorusOp_apply hq, AppendixASheaf.confTorusOp_apply hq]
  split_ifs with h
  · subst h
    simp
  · have hxy : (x : K) - y ≠ 0 := sub_ne_zero.mpr fun h' ↦ h (Units.ext h')
    have h1 : (quadraticChar K ((x : K) - y) : ℝ) * (quadraticChar K ((y : K) - x) : ℝ) = 1 := by
      rw [← Int.cast_mul, ← map_mul,
        show ((x : K) - y) * (y - x) = -1 * ((x : K) - y) ^ 2 by ring, map_mul,
        Paley.Basic.quadraticChar_neg_one_of_card_mod_four hq, quadraticChar_sq_one' hxy]
      simp
    have hs := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) (Fintype.card K))
    calc (Real.sqrt (Fintype.card K))⁻¹ * (quadraticChar K ((x : K) - y) : ℝ) *
          ((Real.sqrt (Fintype.card K))⁻¹ * (quadraticChar K ((y : K) - x) : ℝ)) =
        ((Real.sqrt (Fintype.card K)) ^ 2)⁻¹ *
          ((quadraticChar K ((x : K) - y) : ℝ) * (quadraticChar K ((y : K) - x) : ℝ)) := by
          rw [sq, mul_inv]
          ring
      _ = _ := by rw [h1, hs, mul_one]

theorem mellinOp_one_zero_apply_hadamard (hq : Fintype.card K % 4 = 1) (x y : Kˣ) :
    mellinOp K hq 1 0 x y = Real.sqrt (Fintype.card K) * (confTorusOp K x y * hadW K x y) := by
  rw [mellinOp_one_zero_eq_hadamard hq]
  rfl

/-- **Hadamard collapse.** For all diagonal weights `D, D'`, the trace of `E_{1,0} D U D'` is
`q^{-1/2}` times the off-diagonal part of the bilinear form `D'ᵀ (U d₀ U) D`: the factor `χ(x - y)`
of `E_{1,0}` cancels against `U_{y,x}`. -/
theorem trace_mellin_one_zero_diag_conf_diag (hq : Fintype.card K % 4 = 1) (D D' : Kˣ → ℝ) :
    (mellinOp K hq 1 0 * Matrix.diagonal D * confTorusOp K * Matrix.diagonal D').trace =
      (Real.sqrt (Fintype.card K))⁻¹ *
        ∑ x, ∑ y, if x = y then 0 else D' x * hadW K x y * D y := by
  have hq0 : (0 : ℝ) < Fintype.card K := by linarith [five_le_card hq]
  have hs : Real.sqrt (Fintype.card K) * (Fintype.card K : ℝ)⁻¹ =
      (Real.sqrt (Fintype.card K))⁻¹ := by
    rw [← Real.sq_sqrt hq0.le, Real.sqrt_sq (Real.sqrt_nonneg _), sq, mul_inv, ← mul_assoc,
      mul_inv_cancel₀ (Real.sqrt_pos.mpr hq0).ne', one_mul]
  rw [Matrix.trace, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Matrix.diag_apply, Matrix.mul_diagonal, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [Matrix.mul_diagonal, mellinOp_one_zero_apply_hadamard hq]
  have hc := confTorusOp_mul_swap hq x y
  split_ifs at hc ⊢ with h
  · subst h
    rw [AppendixAS3.confTorusOp_apply_self hq]
    ring
  · calc Real.sqrt (Fintype.card K) * (confTorusOp K x y * hadW K x y) * D y *
          confTorusOp K y x * D' x =
        Real.sqrt (Fintype.card K) * (confTorusOp K x y * confTorusOp K y x) *
          (D' x * hadW K x y * D y) := by ring
      _ = _ := by rw [hc, hs]

theorem matOpNormLe_hadW (hq : Fintype.card K % 4 = 1) : Quartet.matOpNormLe (hadW K) 1 := by
  have h := Quartet.matOpNormLe_mul (Quartet.matOpNormLe_mul (matOpNormLe_confTorusOp hq)
    (matOpNormLe_maskMat K true false)) (matOpNormLe_confTorusOp hq)
  simpa only [one_mul, hadW] using h

theorem abs_diag_le_of_matOpNormLe {M : Matrix Kˣ Kˣ ℝ} {B : ℝ} (hM : Quartet.matOpNormLe M B)
    (x : Kˣ) : |M x x| ≤ B := by
  have h := hM.abs_dotProduct_mulVec_le (Pi.single x 1) (Pi.single x 1)
  simpa [Matrix.mulVec_single_one, single_dotProduct] using h

theorem dotProduct_self_le_card {D : Kˣ → ℝ} (hD : ∀ x, |D x| ≤ 1) :
    dotProduct D D ≤ Fintype.card Kˣ := by
  have h : ∀ x ∈ Finset.univ, D x * D x ≤ 1 := fun x _ ↦ by
    rw [← sq, ← sq_abs]
    exact (sq_le_one_iff₀ (abs_nonneg _)).mpr (hD x)
  refine (Finset.sum_le_sum h).trans ?_
  simp

/-- **One conference step between Klein-type masks after `E_{1,0}`.** For all weights
`|D|, |D'| ≤ 1`, `|Tr(E_{1,0} D U D')| ≤ 2 (q - 1) / √q`. -/
theorem abs_trace_mellin_one_zero_diag_conf_diag_le (hq : Fintype.card K % 4 = 1)
    {D D' : Kˣ → ℝ} (hD : ∀ x, |D x| ≤ 1) (hD' : ∀ x, |D' x| ≤ 1) :
    |(mellinOp K hq 1 0 * Matrix.diagonal D * confTorusOp K * Matrix.diagonal D').trace| ≤
      2 * (Fintype.card Kˣ : ℝ) / Real.sqrt (Fintype.card K) := by
  have hq0 : (0 : ℝ) < Fintype.card K := by linarith [five_le_card hq]
  have hsq : 0 < Real.sqrt (Fintype.card K) := Real.sqrt_pos.mpr hq0
  have hW := matOpNormLe_hadW (K := K) hq
  set f : Kˣ → Kˣ → ℝ := fun x y ↦ D' x * hadW K x y * D y
  have hsplit : (∑ x, ∑ y, if x = y then 0 else f x y) =
      dotProduct D' (hadW K *ᵥ D) - ∑ x, f x x := by
    have hdot : dotProduct D' (hadW K *ᵥ D) = ∑ x, ∑ y, f x y := by
      simp only [f, Matrix.mulVec, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
      ring
    rw [hdot, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have he : (∑ y, if x = y then 0 else f x y) = ∑ y, f x y - ∑ y, if x = y then f x y else 0 := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      split_ifs <;> ring
    rw [he, Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ _)]
  have hcard : Real.sqrt (dotProduct D' D') * Real.sqrt (dotProduct D D) ≤ Fintype.card Kˣ := by
    rw [← Real.sqrt_mul (Quartet.dotProduct_self_nonneg _)]
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    rw [sq]
    exact mul_le_mul (dotProduct_self_le_card hD') (dotProduct_self_le_card hD)
      (Quartet.dotProduct_self_nonneg _) (by positivity)
  have h1 : |dotProduct D' (hadW K *ᵥ D)| ≤ Fintype.card Kˣ := by
    refine (hW.abs_dotProduct_mulVec_le D' D).trans ?_
    rw [one_mul]
    exact hcard
  have h2 : |∑ x, f x x| ≤ Fintype.card Kˣ := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hx : ∀ x ∈ Finset.univ, |f x x| ≤ 1 := fun x _ ↦ by
      simp only [f, abs_mul]
      have := abs_diag_le_of_matOpNormLe hW x
      have h₁ := hD' x
      have h₂ := hD x
      calc |D' x| * |hadW K x x| * |D x| ≤ 1 * 1 * 1 := by gcongr
        _ = 1 := by ring
    refine (Finset.sum_le_sum hx).trans ?_
    simp
  rw [trace_mellin_one_zero_diag_conf_diag hq, hsplit, abs_mul, abs_inv,
    abs_of_pos hsq, inv_mul_le_iff₀ hsq, mul_div_cancel₀ _ hsq.ne']
  calc |dotProduct D' (hadW K *ᵥ D) - ∑ x, f x x| ≤
        |dotProduct D' (hadW K *ᵥ D)| + |∑ x, f x x| := abs_sub _ _
    _ ≤ _ := by linarith

end Hadamard

/-! ## Section 2: one Mellin letter and one conference step between mask lists -/

section OneConf

/-- A deterministic list made only of Klein masks. -/
def IsMaskList (g : List DetLetter) : Prop := ∀ l ∈ g, ∃ b₀ b₁, l = .mask b₀ b₁

theorem abs_mul_le_one {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) : |a * b| ≤ 1 := by
  rw [abs_mul]
  exact (mul_le_mul ha hb (abs_nonneg _) zero_le_one).trans (by norm_num)

/-- A mask list evaluates to a diagonal matrix with entries of absolute value at most one. -/
theorem evalOpenPath_maskList (hq : Fintype.card K % 4 = 1) :
    ∀ g : List DetLetter, IsMaskList g →
      ∃ D : Kˣ → ℝ, (∀ x, |D x| ≤ 1) ∧
        evalOpenPath K hq (g.map OpenLetter.det) = Matrix.diagonal D
  | [], _ => ⟨fun _ ↦ 1, fun _ ↦ by simp, by simp⟩
  | l :: g, hg => by
    obtain ⟨b₀, b₁, rfl⟩ := hg l List.mem_cons_self
    obtain ⟨D, hD, he⟩ :=
      evalOpenPath_maskList hq g fun l hl ↦ hg l (List.mem_cons_of_mem _ hl)
    refine ⟨fun x ↦ maskVal K b₀ b₁ x * D x,
      fun x ↦ abs_mul_le_one (abs_maskVal_le_one b₀ b₁ x) (hD x), ?_⟩
    rw [List.map_cons, evalOpenPath, he]
    simp only [evalOpenLetter, evalDetLetter, maskMat, Matrix.diagonal_mul_diagonal]

/-- Rotating the deterministic letters around one letter `s` does not change the trace. -/
theorem trace_evalOpenPath_rotate (hq : Fintype.card K % 4 = 1) (g₁ g₂ : List DetLetter)
    (s : OpenLetter) :
    (evalOpenPath K hq (g₁.map OpenLetter.det ++ [s] ++ g₂.map OpenLetter.det)).trace =
      (evalOpenLetter K hq s * evalOpenPath K hq ((g₂ ++ g₁).map OpenLetter.det)).trace := by
  rw [evalOpenPath_append, evalOpenPath_append, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
    Matrix.trace_mul_comm, ← evalOpenPath_append, ← List.map_append]
  simp only [evalOpenPath, Matrix.mul_one]

/-- `Tr(E_{a,b} D U D')` for the two first Mellin letters `E_{1,0}` and `E_{0,1}`. -/
theorem abs_trace_mellin_diag_conf_diag_le (hq : Fintype.card K % 4 = 1) (a b : ℕ)
    (hab : (a = 1 ∧ b = 0) ∨ (a = 0 ∧ b = 1))
    {D D' : Kˣ → ℝ} (hD : ∀ x, |D x| ≤ 1) (hD' : ∀ x, |D' x| ≤ 1) :
    |(mellinOp K hq a b * (Matrix.diagonal D * confTorusOp K * Matrix.diagonal D')).trace| ≤
      2 * (Fintype.card Kˣ : ℝ) / Real.sqrt (Fintype.card K) := by
  rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · simpa only [Matrix.mul_assoc] using abs_trace_mellin_one_zero_diag_conf_diag_le hq hD hD'
  set d := maskMat K true false
  have he : (d * mellinOp K hq 1 0 * d * (Matrix.diagonal D * confTorusOp K *
      Matrix.diagonal D')).trace = (mellinOp K hq 1 0 *
        Matrix.diagonal (fun x ↦ maskVal K true false x * D x) * confTorusOp K *
        Matrix.diagonal (fun x ↦ D' x * maskVal K true false x)).trace := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.trace_mul_comm]
    congr 1
    simp only [d, maskMat, Matrix.mul_assoc, ← Matrix.diagonal_mul_diagonal]
  rw [mellinOp_zero_one_eq_d0_conj hq, he]
  exact abs_trace_mellin_one_zero_diag_conf_diag_le hq
    (fun x ↦ abs_mul_le_one (abs_maskVal_le_one _ _ x) (hD x))
    (fun x ↦ abs_mul_le_one (hD' x) (abs_maskVal_le_one _ _ x))

/-- **One Mellin letter and one masked conference step.** Let the cyclic deterministic gap of
`E_{a,b}`, with `(a, b) = (1, 0)` or `(0, 1)`, be `h₁ U h₂` with `h₁, h₂` lists of Klein masks.
Then the normalized trace is at most `2 / √q`, unconditionally. This covers every conference label
in `{0, 1, 2, 3}`, for example `[E_{1,0}, d₁, U]` and `[E_{0,1}, d₀ d₁, U, d₁]`. -/
theorem abs_openPathNormTrace_mellin_maskConf_le (hq : Fintype.card K % 4 = 1)
    (g₁ g₂ h₁ h₂ : List DetLetter) (a b : ℕ) (hab : (a = 1 ∧ b = 0) ∨ (a = 0 ∧ b = 1))
    (hh₁ : IsMaskList h₁) (hh₂ : IsMaskList h₂) (hg : g₂ ++ g₁ = h₁ ++ .confStep :: h₂) :
    |openPathNormTrace K hq
        (g₁.map OpenLetter.det ++ [.mellin a b] ++ g₂.map OpenLetter.det)| ≤
      2 / Real.sqrt (Fintype.card K) := by
  obtain ⟨D, hD, hDe⟩ := evalOpenPath_maskList hq h₁ hh₁
  obtain ⟨D', hD', hD'e⟩ := evalOpenPath_maskList hq h₂ hh₂
  have hG : evalOpenPath K hq ((g₂ ++ g₁).map OpenLetter.det) =
      Matrix.diagonal D * confTorusOp K * Matrix.diagonal D' := by
    rw [hg, List.map_append, evalOpenPath_append, List.map_cons, evalOpenPath, hDe, hD'e]
    simp only [evalOpenLetter, evalDetLetter, Matrix.mul_assoc]
  have hc := card_units_real_pos (K := K)
  rw [openPathNormTrace, trace_evalOpenPath_rotate, hG, abs_div, abs_of_pos hc,
    div_le_iff₀ hc]
  refine (abs_trace_mellin_diag_conf_diag_le hq a b hab hD hD').trans (le_of_eq ?_)
  ring

end OneConf

/-! ## Section 3: deterministic matrices supported on the graph of a Möbius map -/

section Support

/-- `M` is supported on the graph of `σ` (`M y x ≠ 0` only when `σ x = y`) and has entries of
absolute value at most one. -/
def PermSupported (M : Matrix Kˣ Kˣ ℝ) (σ : Matrix.ProjGenLinGroup (Fin 2) K) : Prop :=
  (∀ x y : Kˣ, M y x ≠ 0 → Spectral.pgl2Act σ (some (x : K)) = some (y : K)) ∧
    ∀ x y : Kˣ, |M y x| ≤ 1

theorem PermSupported.mul {A B : Matrix Kˣ Kˣ ℝ} {σ τ : Matrix.ProjGenLinGroup (Fin 2) K}
    (hA : PermSupported A σ) (hB : PermSupported B τ) : PermSupported (A * B) (σ * τ) := by
  have key (x y : Kˣ) : (∃ w : Kˣ, Spectral.pgl2Act τ (some (x : K)) = some (w : K) ∧
      (A * B) y x = A y w * B w x) ∨ (A * B) y x = 0 := by
    by_cases h : ∃ w : Kˣ, Spectral.pgl2Act τ (some (x : K)) = some (w : K)
    · obtain ⟨w, hw⟩ := h
      refine Or.inl ⟨w, hw, ?_⟩
      rw [Matrix.mul_apply, Finset.sum_eq_single w]
      · intro z _ hz
        by_cases hb : B z x = 0
        · rw [hb, mul_zero]
        · have h' := hB.1 x z hb
          rw [hw] at h'
          exact absurd (Units.ext (Option.some_inj.mp h').symm) hz
      · simp
    · right
      rw [Matrix.mul_apply]
      refine Finset.sum_eq_zero fun z _ ↦ ?_
      by_cases hb : B z x = 0
      · rw [hb, mul_zero]
      · exact absurd ⟨z, hB.1 x z hb⟩ h
  refine ⟨fun x y hxy ↦ ?_, fun x y ↦ ?_⟩
  · rcases key x y with ⟨w, hw, he⟩ | he
    · rw [he] at hxy
      rw [Spectral.pgl2Act_mul, hw, hA.1 w y (left_ne_zero_of_mul hxy)]
    · exact absurd he hxy
  · rcases key x y with ⟨w, _, he⟩ | he
    · rw [he]
      exact abs_mul_le_one (hA.2 w y) (hB.2 x w)
    · rw [he, abs_zero]
      exact zero_le_one

omit [Fintype K] in
theorem permSupported_diagonal {D : Kˣ → ℝ} (hD : ∀ x, |D x| ≤ 1) :
    PermSupported (Matrix.diagonal D) 1 := by
  refine ⟨fun x y h ↦ ?_, fun x y ↦ ?_⟩
  · rw [Spectral.pgl2Act_one]
    by_contra hne
    exact h (Matrix.diagonal_apply_ne _ fun hyx ↦ hne (by rw [hyx]))
  · by_cases h : y = x
    · subst h
      simpa using hD y
    · simp [Matrix.diagonal_apply_ne _ h]

theorem permSupported_permTorusMat (π : Equiv.Perm (Fin 3)) :
    PermSupported (permTorusMat K π) (Quartet.permPGL π) := by
  refine ⟨fun x y h ↦ ?_, fun x y ↦ ?_⟩
  · rw [AppendixAS3.permTorusMat_apply] at h
    split_ifs at h with h'
    · exact h'
    · exact absurd rfl h
  · rw [AppendixAS3.permTorusMat_apply]
    split_ifs <;> simp

/-- A deterministic list with no conference step. -/
def IsMaskPermList (g : List DetLetter) : Prop := ∀ l ∈ g, l ≠ .confStep

/-- The product of the mark permutations of a deterministic list, in list order. -/
def gapPerm : List DetLetter → Equiv.Perm (Fin 3)
  | [] => 1
  | .perm π :: g => π * gapPerm g
  | .mask _ _ :: g => gapPerm g
  | .confStep :: g => gapPerm g

/-- A mask-permutation list evaluates to a matrix supported on the graph of its total mark
permutation, with entries of absolute value at most one. -/
theorem permSupported_evalOpenPath (hq : Fintype.card K % 4 = 1) :
    ∀ g : List DetLetter, IsMaskPermList g →
      PermSupported (evalOpenPath K hq (g.map OpenLetter.det)) (Quartet.permPGL (gapPerm g))
  | [], _ => by
    rw [gapPerm, Quartet.permPGL_one, List.map_nil, evalOpenPath, ← Matrix.diagonal_one]
    exact permSupported_diagonal fun _ ↦ by simp
  | .mask b₀ b₁ :: g, hg => by
    have ih := permSupported_evalOpenPath hq g fun l hl ↦ hg l (List.mem_cons_of_mem _ hl)
    have h := (permSupported_diagonal (abs_maskVal_le_one (K := K) b₀ b₁)).mul ih
    rw [one_mul] at h
    rw [List.map_cons, evalOpenPath, gapPerm]
    exact h
  | .perm π :: g, hg => by
    have ih := permSupported_evalOpenPath hq g fun l hl ↦ hg l (List.mem_cons_of_mem _ hl)
    have h := (permSupported_permTorusMat (K := K) π).mul ih
    rw [← Quartet.permPGL_mul] at h
    rw [List.map_cons, evalOpenPath, gapPerm]
    exact h
  | .confStep :: g, hg => absurd rfl (hg _ List.mem_cons_self)

/-- **Convolution against a permutation-supported matrix.** If `π ≠ 1`, the trace of
`C_h M` is at most `2 ∑ₜ |h(t)|`: each ratio `t` is hit by at most two points. -/
theorem abs_trace_convMat_mul_le (h : Kˣ → ℝ) {M : Matrix Kˣ Kˣ ℝ} {π : Equiv.Perm (Fin 3)}
    (hπ : π ≠ 1) (hM : PermSupported M (Quartet.permPGL π)) :
    |(convMat h * M).trace| ≤ 2 * ∑ t, |h t| := by
  have hstep (x : Kˣ) : |∑ y, convMat h x y * M y x| ≤ ∑ t, if
      Spectral.pgl2Act (Quartet.permPGL π) (some (x : K)) = some ((t * x : Kˣ) : K)
      then |h t| else 0 := by
    rw [← Fintype.sum_equiv (Equiv.mulRight x) (fun t ↦ convMat h x (t * x) * M (t * x) x) _
      fun _ ↦ rfl]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun t _ ↦ ?_)
    rw [convMat_apply, mul_inv_cancel_right, abs_mul]
    split_ifs with hp
    · exact mul_le_of_le_one_right (abs_nonneg _) (hM.2 x (t * x))
    · have h0 : M (t * x) x = 0 := by
        by_contra hne
        exact hp (hM.1 x (t * x) hne)
      rw [h0, abs_zero, mul_zero]
  rw [Matrix.trace]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hx : ∀ x ∈ Finset.univ, |Matrix.diag (convMat h * M) x| ≤ ∑ t, if
      Spectral.pgl2Act (Quartet.permPGL π) (some (x : K)) = some ((t * x : Kˣ) : K)
      then |h t| else 0 := fun x _ ↦ by
    rw [Matrix.diag_apply, Matrix.mul_apply]
    exact hstep x
  refine (Finset.sum_le_sum hx).trans ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun t _ ↦ ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hc : ((Finset.univ.filter fun x : Kˣ ↦ Spectral.pgl2Act (Quartet.permPGL π)
      (some (x : K)) = some ((t * x : Kˣ) : K)).card : ℝ) ≤ 2 := by
    exact_mod_cast MellinOpenWord.card_perm_ratio_le_two π hπ t
  exact mul_le_mul_of_nonneg_right hc (abs_nonneg _)

/-- The `ℓ¹` norm of a convolution kernel is at most `√|Kˣ|` times the operator norm. -/
theorem sum_abs_le_of_matOpNormLe {h : Kˣ → ℝ} {B : ℝ}
    (hB : Quartet.matOpNormLe (convMat h) B) :
    ∑ t, |h t| ≤ Real.sqrt (Fintype.card Kˣ) * B := by
  set v := convMat h *ᵥ Pi.single 1 1
  have hv (t : Kˣ) : v t = h t⁻¹ := by
    simp [v]
  have hre : ∑ t, |h t| = ∑ t, |v t| := by
    simp_rw [hv]
    exact (Fintype.sum_equiv (Equiv.inv Kˣ) _ _ fun _ ↦ rfl).symm
  have hvv : dotProduct v v ≤ B ^ 2 := by
    simpa [v] using hB.2 (Pi.single 1 1)
  have hc := Quartet.abs_dotProduct_le_sqrt (fun _ : Kˣ ↦ (1 : ℝ)) (fun t ↦ |v t|)
  have h1 : dotProduct (fun _ : Kˣ ↦ (1 : ℝ)) (fun t ↦ |v t|) = ∑ t, |v t| := by
    simp [dotProduct]
  have h2 : dotProduct (fun _ : Kˣ ↦ (1 : ℝ)) (fun _ ↦ 1) = Fintype.card Kˣ := by
    simp [dotProduct]
  have h3 : dotProduct (fun t ↦ |v t|) (fun t ↦ |v t|) = dotProduct v v := by
    simp only [dotProduct, abs_mul_abs_self]
  rw [h1, h2, h3] at hc
  rw [hre]
  refine (le_abs_self _).trans (hc.trans (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)))
  exact (Real.sqrt_le_sqrt hvv).trans_eq (Real.sqrt_sq hB.1)

end Support

/-! ## Section 4: Mellin letters across mask-permutation gaps -/

section MaskPermGap

/-- `E_{c,d} E_{a,b}` is a convolution whose operator norm is at most
`(c + 1)(d + 1)(a + 1)(b + 1)`. -/
theorem exists_convMat_mellin_mul (hq : Fintype.card K % 4 = 1) (a b c d : ℕ) :
    ∃ h : Kˣ → ℝ, mellinOp K hq c d * mellinOp K hq a b = convMat h ∧
      Quartet.matOpNormLe (convMat h)
        ((((c : ℝ) + 1) * ((d : ℝ) + 1)) * (((a : ℝ) + 1) * ((b : ℝ) + 1))) := by
  have he := (mellinOp_eq_convMat_mellinKernel hq c d).symm ▸
    (mellinOp_eq_convMat_mellinKernel hq a b).symm ▸ (convMat_mul (K := K)
      (AppendixASheaf.mellinKernel K hq c d) (AppendixASheaf.mellinKernel K hq a b))
  refine ⟨_, he, ?_⟩
  rw [← he]
  exact Quartet.matOpNormLe_mul (matOpNormLe_mellinOp_uncond hq c d)
    (matOpNormLe_mellinOp_uncond hq a b)

theorem abs_div_card_le {s β : ℝ}
    (h : |s| ≤ 2 * (Real.sqrt (Fintype.card Kˣ) * β)) :
    |s / (Fintype.card Kˣ : ℝ)| ≤ 2 * β / Real.sqrt (Fintype.card Kˣ) := by
  have hn := card_units_real_pos (K := K)
  have hs : 0 < Real.sqrt (Fintype.card Kˣ) := Real.sqrt_pos.mpr hn
  rw [abs_div, abs_of_pos hn, div_le_div_iff₀ hn hs]
  calc |s| * Real.sqrt (Fintype.card Kˣ) ≤
        2 * (Real.sqrt (Fintype.card Kˣ) * β) * Real.sqrt (Fintype.card Kˣ) :=
        mul_le_mul_of_nonneg_right h hs.le
    _ = 2 * β * (Real.sqrt (Fintype.card Kˣ) * Real.sqrt (Fintype.card Kˣ)) := by ring
    _ = 2 * β * (Fintype.card Kˣ : ℝ) := by rw [Real.mul_self_sqrt hn.le]

/-- **One Mellin letter, mask-permutation gap.** If the cyclic gap of `E_{a,b}` has no
conference step and a nontrivial total mark permutation, the normalized trace is at most
`2 (a + 1)(b + 1) / √(q - 1)`, for every `(a, b)`. -/
theorem abs_openPathNormTrace_mellin_maskPerm_le (hq : Fintype.card K % 4 = 1)
    (g₁ g₂ : List DetLetter) (a b : ℕ) (hg : IsMaskPermList (g₂ ++ g₁))
    (hπ : gapPerm (g₂ ++ g₁) ≠ 1) :
    |openPathNormTrace K hq
        (g₁.map OpenLetter.det ++ [.mellin a b] ++ g₂.map OpenLetter.det)| ≤
      2 * (((a : ℝ) + 1) * ((b : ℝ) + 1)) / Real.sqrt (Fintype.card Kˣ) := by
  have hop := matOpNormLe_mellinOp_uncond hq a b
  rw [mellinOp_eq_convMat_mellinKernel] at hop
  rw [openPathNormTrace, trace_evalOpenPath_rotate]
  refine abs_div_card_le ?_
  simp only [evalOpenLetter]
  rw [mellinOp_eq_convMat_mellinKernel]
  exact (abs_trace_convMat_mul_le _ hπ (permSupported_evalOpenPath hq _ hg)).trans
    (mul_le_mul_of_nonneg_left (sum_abs_le_of_matOpNormLe hop) (by norm_num))

/-- **Two Mellin letters across a mask-permutation gap.** If the gap `g` between `E_{a,b}` and
`E_{c,d}` has no conference step and a nontrivial total mark permutation, the normalized trace of
`[E_{a,b}] ++ g ++ [E_{c,d}]` is at most `2 (a + 1)(b + 1)(c + 1)(d + 1) / √(q - 1)`, for all
degrees. This covers all `20` `0`-`U` gaps `m R_π` with `π ≠ 1` (including all `16` with
`π ∉ {1, R_j}`), and gaps such as `[d₁, R_r, d₀, R_j]`. -/
theorem abs_openPathNormTrace_mellin_maskPerm_mellin_le (hq : Fintype.card K % 4 = 1)
    (a b c d : ℕ) (g : List DetLetter) (hg : IsMaskPermList g) (hπ : gapPerm g ≠ 1) :
    |openPathNormTrace K hq ([.mellin a b] ++ g.map OpenLetter.det ++ [.mellin c d])| ≤
      2 * ((((c : ℝ) + 1) * ((d : ℝ) + 1)) * (((a : ℝ) + 1) * ((b : ℝ) + 1))) /
        Real.sqrt (Fintype.card Kˣ) := by
  obtain ⟨h, he, hop⟩ := exists_convMat_mellin_mul hq a b c d
  have htr : (evalOpenPath K hq ([.mellin a b] ++ g.map OpenLetter.det ++ [.mellin c d])).trace =
      (convMat h * evalOpenPath K hq (g.map OpenLetter.det)).trace := by
    rw [evalOpenPath_append, evalOpenPath_append, Matrix.trace_mul_comm, ← Matrix.mul_assoc]
    simp only [evalOpenPath, evalOpenLetter, Matrix.mul_one]
    rw [he]
  rw [openPathNormTrace, htr]
  refine abs_div_card_le ?_
  exact (abs_trace_convMat_mul_le _ hπ (permSupported_evalOpenPath hq g hg)).trans
    (mul_le_mul_of_nonneg_left (sum_abs_le_of_matOpNormLe hop) (by norm_num))

/-- `2 / √(q - 1) ≤ 3 / √q`. -/
theorem two_div_sqrt_card_units_le (hq : Fintype.card K % 4 = 1) :
    2 / Real.sqrt (Fintype.card Kˣ) ≤ 3 / Real.sqrt (Fintype.card K) := by
  have hq5 := five_le_card hq
  rw [card_units_real hq, div_le_div_iff₀ (Real.sqrt_pos.mpr (by linarith))
    (Real.sqrt_pos.mpr (by linarith))]
  have h2 : (2 : ℝ) = Real.sqrt 4 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h3 : (3 : ℝ) = Real.sqrt 9 := by
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [h2, h3, ← Real.sqrt_mul (by norm_num), ← Real.sqrt_mul (by norm_num)]
  exact Real.sqrt_le_sqrt (by linarith)

/-- The two-Mellin bound in the `C / √q` form of `thm:open`. -/
theorem abs_openPathNormTrace_mellin_maskPerm_mellin_le_sqrt (hq : Fintype.card K % 4 = 1)
    (a b c d : ℕ) (g : List DetLetter) (hg : IsMaskPermList g) (hπ : gapPerm g ≠ 1) :
    |openPathNormTrace K hq ([.mellin a b] ++ g.map OpenLetter.det ++ [.mellin c d])| ≤
      3 * ((((c : ℝ) + 1) * ((d : ℝ) + 1)) * (((a : ℝ) + 1) * ((b : ℝ) + 1))) /
        Real.sqrt (Fintype.card K) := by
  refine (abs_openPathNormTrace_mellin_maskPerm_mellin_le hq a b c d g hg hπ).trans ?_
  rw [mul_div_right_comm, mul_div_right_comm 3]
  exact mul_le_mul_of_nonneg_right (two_div_sqrt_card_units_le hq) (by positivity)

/-- Sum over the torus of a function on `K`. -/
theorem sum_units_eq_sub (f : K → ℝ) : ∑ x : Kˣ, f x = ∑ z : K, f z - f 0 := by
  have h := Fintype.sum_of_injective (Units.val : Kˣ → K) Units.val_injective (fun x ↦ f x)
    (fun z ↦ if z = 0 then 0 else f z) (fun z hz ↦ by
      have hz0 : z = 0 := by
        by_contra h'
        exact hz ⟨Units.mk0 z h', rfl⟩
      simp [hz0]) fun x ↦ by simp [x.ne_zero]
  rw [h, ← Finset.sum_erase_eq_sub (Finset.mem_univ (0 : K)),
    ← Finset.sum_erase_add _ _ (Finset.mem_univ (0 : K))]
  simp only [ite_true, add_zero]
  exact Finset.sum_congr rfl fun z hz ↦ by simp [Finset.ne_of_mem_erase hz]

theorem sum_quadraticChar_shift (hq : Fintype.card K % 4 = 1) (c : K) (ε : Bool) :
    ∑ z : K, (quadraticChar K (if ε then z - c else c - z) : ℝ) = 0 := by
  have h := quadraticChar_sum_zero (Paley.Basic.ringChar_ne_two_of_card_mod_four hq)
  have h' : ∑ z : K, (quadraticChar K z : ℝ) = 0 := by exact_mod_cast h
  cases ε
  · rw [← h']
    exact Fintype.sum_equiv (Equiv.subLeft c) _ _ fun _ ↦ rfl
  · rw [← h']
    exact Fintype.sum_equiv (Equiv.subRight c) _ _ fun _ ↦ rfl

/-- `∑_{x ∈ Kˣ} d₀^ε d₁ (x) = -1`. -/
theorem sum_maskVal_d1 (hq : Fintype.card K % 4 = 1) (b₀ : Bool) :
    ∑ x : Kˣ, maskVal K b₀ true x = -1 := by
  cases b₀
  · have h := sum_units_eq_sub (fun z : K ↦ (quadraticChar K (1 - z) : ℝ))
    have h0 := sum_quadraticChar_shift hq 1 false
    simp only [Bool.false_eq_true, ite_false] at h0
    simp only [maskVal, Bool.false_eq_true, ite_false, ite_true, one_mul]
    rw [h, h0]
    simp
  · have hx (x : Kˣ) : maskVal K true true x = (quadraticChar K (((x⁻¹ : Kˣ) : K) - 1) : ℝ) := by
      have hx0 := x.ne_zero
      simp only [maskVal, ite_true]
      rw [← Int.cast_mul, ← map_mul,
        show (x : K) * (1 - x) = ((x : K)) ^ 2 * (((x⁻¹ : Kˣ) : K) - 1) by
          rw [Units.val_inv_eq_inv_val]
          field_simp,
        map_mul, quadraticChar_sq_one' hx0, one_mul]
    simp_rw [hx]
    rw [Fintype.sum_equiv (Equiv.inv Kˣ)
      (fun x : Kˣ ↦ (quadraticChar K (((x⁻¹ : Kˣ) : K) - 1) : ℝ))
      (fun x : Kˣ ↦ (quadraticChar K ((x : K) - 1) : ℝ)) fun _ ↦ rfl]
    have h := sum_units_eq_sub (fun z : K ↦ (quadraticChar K (z - 1) : ℝ))
    have h0 := sum_quadraticChar_shift hq 1 true
    simp only [ite_true] at h0
    rw [h, h0, zero_sub, zero_sub, Paley.Basic.quadraticChar_neg_one_of_card_mod_four hq]
    simp

/-- **Two Mellin letters across a `d₁`-type mask.** For every `(a, b)`, `(c, d)` and
`m = d₁` or `d₀ d₁`, the normalized trace of `[E_{a,b}, m, E_{c,d}]` is `-k(1) / (q - 1)` for the
kernel `k` of `E_{c,d} E_{a,b}`, so it is at most `(a + 1)(b + 1)(c + 1)(d + 1) / (q - 1)`. -/
theorem abs_openPathNormTrace_mellin_d1_mellin_le (hq : Fintype.card K % 4 = 1)
    (a b c d : ℕ) (b₀ : Bool) :
    |openPathNormTrace K hq [.mellin a b, .det (.mask b₀ true), .mellin c d]| ≤
      ((((c : ℝ) + 1) * ((d : ℝ) + 1)) * (((a : ℝ) + 1) * ((b : ℝ) + 1))) /
        ((Fintype.card K : ℝ) - 1) := by
  obtain ⟨h, he, hop⟩ := exists_convMat_mellin_mul hq a b c d
  have htr : (evalOpenPath K hq [.mellin a b, .det (.mask b₀ true), .mellin c d]).trace =
      -h 1 := by
    simp only [evalOpenPath, evalOpenLetter, evalDetLetter, Matrix.mul_one]
    rw [← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc, he, maskMat,
      Matrix.trace]
    simp only [Matrix.diag_apply, Matrix.mul_diagonal, convMat_apply, mul_inv_cancel]
    rw [← Finset.mul_sum, sum_maskVal_d1 hq, mul_neg_one]
  have h1 : |h 1| ≤ (((c : ℝ) + 1) * ((d : ℝ) + 1)) * (((a : ℝ) + 1) * ((b : ℝ) + 1)) := by
    simpa using abs_diag_le_of_matOpNormLe hop 1
  rw [openPathNormTrace, htr, card_units_real hq, abs_div, abs_neg,
    abs_of_pos (by linarith [five_le_card hq] : (0 : ℝ) < Fintype.card K - 1)]
  exact div_le_div_of_nonneg_right h1 (by linarith [five_le_card hq])

end MaskPermGap

/-! ## Section 5: the exact trace of `[E_{1,0}, D, U]` -/

section Exact

/-- Column sums of `U` on the torus: `∑ₓ U_{x,u} = -q^{-1/2} χ(u)`. -/
theorem sum_confTorusOp_col (hq : Fintype.card K % 4 = 1) (u : Kˣ) :
    ∑ x, confTorusOp K x u =
      -((Real.sqrt (Fintype.card K))⁻¹ * (quadraticChar K (u : K) : ℝ)) := by
  simp_rw [AppendixASheaf.confTorusOp_apply hq]
  rw [sum_units_eq_sub (fun z : K ↦ (Real.sqrt (Fintype.card K))⁻¹ *
    (quadraticChar K (z - u) : ℝ)), ← Finset.mul_sum]
  have h0 := sum_quadraticChar_shift hq (u : K) true
  simp only [ite_true] at h0
  rw [h0, mul_zero, zero_sub, zero_sub, show -(u : K) = -1 * u by ring, map_mul,
    Paley.Basic.quadraticChar_neg_one_of_card_mod_four hq]
  simp

/-- Column sums of `U d₀ U`: `∑ₓ (U d₀ U)_{x,y} = χ(y) / q`. -/
theorem sum_hadW_col (hq : Fintype.card K % 4 = 1) (y : Kˣ) :
    ∑ x, hadW K x y = (quadraticChar K (y : K) : ℝ) / Fintype.card K := by
  have hq0 : (0 : ℝ) < Fintype.card K := by linarith [five_le_card hq]
  have hss : (Real.sqrt (Fintype.card K))⁻¹ * (Real.sqrt (Fintype.card K))⁻¹ =
      (Fintype.card K : ℝ)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt hq0.le]
  have hW (x : Kˣ) : hadW K x y = ∑ u : Kˣ, confTorusOp K x u *
      ((quadraticChar K (u : K) : ℝ) * confTorusOp K u y) := by
    rw [hadW, Matrix.mul_apply]
    simp only [maskMat, Matrix.mul_diagonal, maskVal, ite_true, Bool.false_eq_true, ite_false,
      mul_one]
    exact Finset.sum_congr rfl fun u _ ↦ by ring
  simp_rw [hW]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, sum_confTorusOp_col hq]
  have hu (u : Kˣ) : -((Real.sqrt (Fintype.card K))⁻¹ * (quadraticChar K (u : K) : ℝ)) *
      ((quadraticChar K (u : K) : ℝ) * confTorusOp K u y) =
        -(Real.sqrt (Fintype.card K))⁻¹ * confTorusOp K u y := by
    have h2 : (quadraticChar K (u : K) : ℝ) * (quadraticChar K (u : K) : ℝ) = 1 := by
      rw [← sq]
      exact_mod_cast quadraticChar_sq_one u.ne_zero
    linear_combination (-(Real.sqrt (Fintype.card K))⁻¹ * confTorusOp K u y) * h2
  simp_rw [hu]
  rw [← Finset.mul_sum, sum_confTorusOp_col hq, div_eq_mul_inv, ← hss]
  ring

/-- Diagonal of `U d₀ U`: `(U d₀ U)_{x,x} = -χ(x) / q`. -/
theorem hadW_diag (hq : Fintype.card K % 4 = 1) (x : Kˣ) :
    hadW K x x = -(quadraticChar K (x : K) : ℝ) / Fintype.card K := by
  have hW : hadW K x x = ∑ u : Kˣ, (quadraticChar K (u : K) : ℝ) *
      (confTorusOp K x u * confTorusOp K u x) := by
    rw [hadW, Matrix.mul_apply]
    simp only [maskMat, Matrix.mul_diagonal, maskVal, ite_true, Bool.false_eq_true, ite_false,
      mul_one]
    exact Finset.sum_congr rfl fun u _ ↦ by ring
  simp_rw [hW, confTorusOp_mul_swap hq, mul_ite, mul_zero]
  have he : (∑ u : Kˣ, if x = u then (0 : ℝ) else
      (quadraticChar K (u : K) : ℝ) * (Fintype.card K : ℝ)⁻¹) =
      ∑ u : Kˣ, (quadraticChar K (u : K) : ℝ) * (Fintype.card K : ℝ)⁻¹ -
        (quadraticChar K (x : K) : ℝ) * (Fintype.card K : ℝ)⁻¹ := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ x),
      ← Finset.sum_erase_add _ _ (Finset.mem_univ x)]
    simp only [ite_true, add_zero, add_sub_cancel_right]
    exact Finset.sum_congr rfl fun u hu ↦ by simp [(Finset.ne_of_mem_erase hu).symm]
  rw [he, ← Finset.sum_mul, sum_units_quadraticChar hq]
  ring

/-- **Exact trace of `[E_{1,0}, D, U]`.** For every diagonal weight `D`,
`Tr(E_{1,0} D U) = 2 q^{-3/2} ∑ₓ χ(x) D(x)`. -/
theorem trace_mellin_one_zero_diag_conf (hq : Fintype.card K % 4 = 1) (D : Kˣ → ℝ) :
    (mellinOp K hq 1 0 * Matrix.diagonal D * confTorusOp K).trace =
      2 / (Fintype.card K * Real.sqrt (Fintype.card K)) *
        ∑ x : Kˣ, (quadraticChar K (x : K) : ℝ) * D x := by
  have hq0 : (0 : ℝ) < Fintype.card K := by linarith [five_le_card hq]
  have h := trace_mellin_one_zero_diag_conf_diag hq D (fun _ ↦ 1)
  rw [Matrix.diagonal_one, Matrix.mul_one] at h
  rw [h]
  have hs : (∑ x, ∑ y, if x = y then (0 : ℝ) else 1 * hadW K x y * D y) =
      ∑ y, D y * ∑ x, hadW K x y - ∑ x, hadW K x x * D x := by
    rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    have hf (x : Kˣ) : (if x = y then (0 : ℝ) else 1 * hadW K x y * D y) =
        D y * hadW K x y - if x = y then D y * hadW K x y else 0 := by
      split_ifs <;> ring
    simp_rw [hf]
    rw [Finset.sum_sub_distrib, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _),
      Finset.mul_sum]
    ring
  rw [hs]
  simp_rw [sum_hadW_col hq, hadW_diag hq]
  have hsq := (Real.sqrt_pos.mpr hq0).ne'
  rw [div_eq_mul_inv, mul_inv, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  field_simp
  ring

/-- **`[E_{1,0}, d₁, U]` and `[E_{1,0}, d₀ d₁, U]`** (the uncovered example of ):
the normalized trace is exactly `-2 q^{-3/2} / (q - 1)`. -/
theorem openPathNormTrace_mellin_d1_conf (hq : Fintype.card K % 4 = 1) (b₀ : Bool) :
    openPathNormTrace K hq [.mellin 1 0, .det (.mask b₀ true), .det .confStep] =
      -2 / (Fintype.card K * Real.sqrt (Fintype.card K) * ((Fintype.card K : ℝ) - 1)) := by
  have hq5 := five_le_card hq
  have hsum : ∑ x : Kˣ, (quadraticChar K (x : K) : ℝ) * maskVal K b₀ true x = -1 := by
    rw [← sum_maskVal_d1 hq (!b₀)]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have h2 : (quadraticChar K (x : K) : ℝ) * (quadraticChar K (x : K) : ℝ) = 1 := by
      rw [← sq]
      exact_mod_cast quadraticChar_sq_one x.ne_zero
    cases b₀ <;> simp only [maskVal, ite_true, Bool.not_false, Bool.not_true,
      Bool.false_eq_true, ite_false]
    · ring
    · linear_combination (quadraticChar K (1 - (x : K)) : ℝ) * h2
  simp only [openPathNormTrace, evalOpenPath, evalOpenLetter, evalDetLetter, Matrix.mul_one]
  rw [← Matrix.mul_assoc, maskMat, trace_mellin_one_zero_diag_conf hq, hsum, card_units_real hq]
  have : (0 : ℝ) < Real.sqrt (Fintype.card K) := Real.sqrt_pos.mpr (by linarith)
  have : (Fintype.card K : ℝ) - 1 ≠ 0 := by linarith
  field_simp

end Exact

end Paley.Arithmetic.AppendixAMellinMulti

end
