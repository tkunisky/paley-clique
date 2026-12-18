/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.FreeProb.ChartToOpenPathComparison
public import Paley.FreeProb.Rows6And8And10ChartBridge
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-!
# Open-path lifts of the Row 6, 7, 8 and 10 sign operators

(the manuscript, `lem:chart`, `thm:open`, `thm:semi`).
This module connects the field-uniform formal words of `ChartToOpenPathComparison` to the
shifted sign-chart moments of `Rows6And8And10ChartBridge`.

* Section 1 (`PolyWordPow`): powers `wordPow w k` of formal words, with exact budgets
 `‖w^k‖ ≤ ‖w‖^k`, lift norm `a^k`, weight `W^k`, complexity `1 + k Lc`, and the exponential
 remainder budget `(1/2 + k R) c^k` (`rem_wordPow_le`).
* Section 2 (`ForcingWord`): the forcing operator `Y = B_b + λ X + γ V + η (X V + V X)` is
 exactly the formal word `A + V D + D V` with `A = B_b + λ X`, `D = γ/2 + η X` and
 `V = U_1(V/2)` (`chartCheb_two`, `chartWordMat_forcingWord`), on every finite field; so is
 `(M + Y)^k` (`chartWordMat_shiftedPowWord`), and the finite-alphabet replacement
 `V' = ∑ s_i U_{d_i-1}(V/2)` (`chartWordMat_chebComboWord`). The budgets of `Y` are given in
 closed form, and `(M + Y)^k` lifts with budgets uniform over fields
 (`exists_shiftedPow_lift`).
* Section 3 (`SignProjLift`, `PowLift`): the sign projection is exactly
 `P = E (∑_π (sgn(π)/6) [R_π]) Eᵀ` (`signProj_eq_localRestrict`), so it lifts to deterministic
 paths with remainder `1` (`localOpenLift_signProj`). Compressions `P Y P` and powers lift
 (`localOpenLift_signCompress`, `localOpenLift_pow`), and `(M + P w P)^k` lifts for every
 formal word `w` with field-uniform budgets (`exists_compress_shift_pow_lift`).
* Section 4 (`SignOpLift`): `(M + signOp b λ γ η)^k` lifts with remainder `signPowRem`, lift norm
 `signPowNorm`, weight `signPowWeight` and complexity `1 + 14 k`, all exponential in `k` and
 independent of `p` (`exists_signOp_shift_pow_lift`), with the Row 10, 8 and 7 instances, and
 the `V'` form for Rows 7 and 8 (`exists_vprime_shift_pow_lift`).
* Section 5 (`OpenComboMoments`): `OpenComboShiftMoments` asks for the open-path trace bound
 `torusFactor p · ∑ c_w τ_T(w) ≤ (M + e)^k + C^k / √p` for some lift of `(M + signOp)^k` at
 remainder `signPowRem` and lift norm `signPowNorm` (without requiring `ComboBound`, which is
 supplied separately by `exists_signOp_shift_pow_lift` for future `thm:open` consumers). The
 lifting remainder `6 R_k / (p - 1)` is absorbed into `D^k / √p`
 (`signChartMoments_of_openCombo`), giving Row 10
 (`paleyCliqueConst_lt_64180_of_openCombo_moments`), Row 8 and Row 6 from open-path moments.
* Sections 6 to 8: unconditional low moments on `D` for every finite field with
 `q ≡ 1 (mod 4)`, `q ≥ 13`: `|τ(V)| ≤ 14/√q`, `|τ(V²) - 1| ≤ 21/√q`, `|τ(V³)| ≤ 56/√q`,
 `|τ(V⁴) - 2| ≤ 98/√q`; `τ(X) = τ(B₀) = τ(B₁) = τ(B_β) = τ(X V) = τ(V X) = 0`;
 `τ(X²) = 1/4 - 9/(4q)`; `τ(Y) = γ τ(V)`, so `|τ(M + Y) - M| ≤ 14 |γ| / √q`. Over `ZMod p`
 the compressed operator also satisfies `|τ(signOp)| ≤ (forcingEntryConst + 11 |γ|) / √p`
 (`abs_normTrace_signOp_le`), and `|τ(row10SignOp)| ≤ 2.021 / √p`.

What this module does not do.
The open-path hypothesis of Section 5 is not proved: the general words are lifted with the
trivial path predicate, so `thm:open` (`OpenWordCancellationStmt`) does not yet apply to them,
as in Section 10 of `ChartToOpenPathComparison`. The `k = 2` chart trace of the Row 10 operator
is not computed: only `τ(X²)`, `τ(V²)` and the vanishing first-order terms are. Primality enters
only through `ZMod p` in Sections 4, 5, 7 and 8; Sections 1 to 3 and 6 hold over every finite
field with `q ≡ 1 (mod 4)`.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

noncomputable section

namespace Paley.FreeProb.Row10AndRow7OpenWordBridge

open Paley.FreeProb.AmalgamatedCentering Paley.FreeProb.Row5DetAndAltOpenPaths
open Paley.FreeProb.Row5PunctureAndRuleCombinatorics Paley.Arithmetic.AppendixAAdmissible
open Paley.FreeProb.CliqueFrameArithmeticBridge Paley.FreeProb.ChartToOpenPathComparison
open scoped Matrix

/-! ## Section 1: powers of formal words and their budgets -/

section PolyWordPow

/-- The `k`-th power of a formal word: `w⁰ = 1`, `w^{k+1} = w^k w`. -/
def wordPow (w : PolyWord) : ℕ → PolyWord
  | 0 => .const 1
  | k + 1 => .mul (wordPow w k) w

theorem toChartWord_wordPow (w : PolyWord) (k : ℕ) :
    (wordPow w k).toChartWord = w.toChartWord ^ k := by
  induction k with
  | zero => simp [wordPow, PolyWord.toChartWord]
  | succ k ih => simp [wordPow, PolyWord.toChartWord, ih, pow_succ]

variable (β₀ β₁ : ℝ)

theorem markedNorm_nonneg (β : ℝ) : 0 ≤ markedNorm β := by
  unfold markedNorm; positivity

theorem markedWeight_nonneg (β : ℝ) : 0 ≤ markedWeight β := by
  unfold markedWeight; positivity

theorem markedRem_nonneg (β : ℝ) : 0 ≤ markedRem β := by
  unfold markedRem; positivity

theorem opNorm_nonneg (w : PolyWord) : 0 ≤ w.opNorm β₀ β₁ := by
  induction w with
  | const r => exact abs_nonneg r
  | edge => simp [PolyWord.opNorm]
  | marked₀ => exact markedNorm_nonneg β₀
  | marked₁ => exact markedNorm_nonneg β₁
  | cheb d => simp only [PolyWord.opNorm]; positivity
  | add u v hu hv => exact add_nonneg hu hv
  | mul u v hu hv => exact mul_nonneg hu hv

theorem liftNorm_nonneg (w : PolyWord) : 0 ≤ w.liftNorm β₀ β₁ := by
  induction w with
  | const r => exact abs_nonneg r
  | edge => simp [PolyWord.liftNorm]
  | marked₀ => exact markedWeight_nonneg β₀
  | marked₁ => exact markedWeight_nonneg β₁
  | cheb d => simp only [PolyWord.liftNorm]; positivity
  | add u v hu hv => exact add_nonneg hu hv
  | mul u v hu hv => exact mul_nonneg hu hv

theorem weight_nonneg (w : PolyWord) : 0 ≤ w.weight β₀ β₁ := by
  induction w with
  | const r => exact abs_nonneg r
  | edge => simp [PolyWord.weight]
  | marked₀ => exact markedWeight_nonneg β₀
  | marked₁ => exact markedWeight_nonneg β₁
  | cheb d => simp [PolyWord.weight]
  | add u v hu hv => exact add_nonneg hu hv
  | mul u v hu hv => exact mul_nonneg hu hv

theorem rem_nonneg (w : PolyWord) : 0 ≤ w.rem β₀ β₁ := by
  induction w with
  | const r => simp only [PolyWord.rem]; positivity
  | edge => simp [PolyWord.rem]
  | marked₀ => exact markedRem_nonneg β₀
  | marked₁ => exact markedRem_nonneg β₁
  | cheb d => simp only [PolyWord.rem]; positivity
  | add u v hu hv => exact add_nonneg hu hv
  | mul u v hu hv =>
    exact add_nonneg (mul_nonneg hu (opNorm_nonneg β₀ β₁ v))
      (mul_nonneg (liftNorm_nonneg β₀ β₁ u) hv)

theorem opNorm_wordPow (w : PolyWord) (k : ℕ) :
    (wordPow w k).opNorm β₀ β₁ = w.opNorm β₀ β₁ ^ k := by
  induction k with
  | zero => simp [wordPow, PolyWord.opNorm]
  | succ k ih => simp [wordPow, PolyWord.opNorm, ih, pow_succ]

theorem liftNorm_wordPow (w : PolyWord) (k : ℕ) :
    (wordPow w k).liftNorm β₀ β₁ = w.liftNorm β₀ β₁ ^ k := by
  induction k with
  | zero => simp [wordPow, PolyWord.liftNorm]
  | succ k ih => simp [wordPow, PolyWord.liftNorm, ih, pow_succ]

theorem weight_wordPow (w : PolyWord) (k : ℕ) :
    (wordPow w k).weight β₀ β₁ = w.weight β₀ β₁ ^ k := by
  induction k with
  | zero => simp [wordPow, PolyWord.weight]
  | succ k ih => simp [wordPow, PolyWord.weight, ih, pow_succ]

theorem cplx_wordPow (w : PolyWord) (k : ℕ) : (wordPow w k).cplx = 1 + k * w.cplx := by
  induction k with
  | zero => simp [wordPow, PolyWord.cplx]
  | succ k ih => simp only [wordPow, PolyWord.cplx, ih]; ring

/-- **Exponential remainder budget of a power.** If `c ≥ 1` bounds the norm and lift norm of
`w`, the remainder budget of `w^k` is at most `(1/2 + k R) c^k`, `R = w.rem`. -/
theorem rem_wordPow_le (w : PolyWord) {c : ℝ} (hc : 1 ≤ c) (hn : w.opNorm β₀ β₁ ≤ c)
    (ha : w.liftNorm β₀ β₁ ≤ c) (k : ℕ) :
    (wordPow w k).rem β₀ β₁ ≤ (1 / 2 + k * w.rem β₀ β₁) * c ^ k := by
  induction k with
  | zero => simp [wordPow, PolyWord.rem]
  | succ k ih =>
    have hR := rem_nonneg β₀ β₁ w
    have hRk := rem_nonneg β₀ β₁ (wordPow w k)
    have hn0 := opNorm_nonneg β₀ β₁ w
    have ha0 := liftNorm_nonneg β₀ β₁ w
    have hc0 : 0 ≤ c := by linarith
    have hck : 0 ≤ c ^ k := pow_nonneg hc0 k
    simp only [wordPow, PolyWord.rem, liftNorm_wordPow]
    have h1 : (wordPow w k).rem β₀ β₁ * w.opNorm β₀ β₁ ≤ (1 / 2 + k * w.rem β₀ β₁) * c ^ k * c :=
      mul_le_mul ih hn hn0 (by positivity)
    have h2 : w.liftNorm β₀ β₁ ^ k * w.rem β₀ β₁ ≤ c ^ k * c * w.rem β₀ β₁ := by
      refine mul_le_mul_of_nonneg_right ?_ hR
      calc w.liftNorm β₀ β₁ ^ k ≤ c ^ k := pow_le_pow_left₀ ha0 ha k
        _ ≤ c ^ k * c := le_mul_of_one_le_right hck hc
    rw [pow_succ]
    push_cast
    nlinarith

end PolyWordPow

/-! ## Section 2: the forcing operator as an exact formal word -/

section ForcingWord

open Polynomial.Chebyshev

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

/-- The vertex potential `V = U_1(V/2)` as a formal word. -/
def vWord : PolyWord := .cheb 2

/-- `U_1(t/2) = t`, so the chart matrix of `cheb 2` is the vertex potential `V`. -/
theorem chartCheb_two : chartCheb K 2 = Quartet.opV K := by
  rw [chartCheb, ← diagF_id]
  congr 1
  funext t
  norm_num [U_one]
  ring

theorem chartWordMat_vWord (β₀ β₁ : ℝ) :
    chartWordMat K β₀ β₁ vWord.toChartWord = Quartet.opV K := by
  rw [vWord, PolyWord.toChartWord, chartWordMat_chebVertexWord, chartCheb_two]

/-- The second bilinear letter `D = γ/2 + η X` as a formal word. -/
def dWord (gam eta : ℝ) : PolyWord := .add (.const (gam / 2)) (.mul (.const eta) .edge)

/-- The first bilinear letter `A = B_{β₀} + λ X` as a formal word. -/
def aWord (lam : ℝ) : PolyWord := .add .marked₀ (.mul (.const lam) .edge)

/-- The bilinear formal word `A + V' D + D V'`, for any vertex word `V'`. -/
def bilinWord (v : PolyWord) (lam gam eta : ℝ) : PolyWord :=
  .add (aWord lam) (.add (.mul v (dWord gam eta)) (.mul (dWord gam eta) v))

/-- The forcing operator `Y = B_b + λ X + γ V + η (X V + V X)` as the formal word
`A + V D + D V`. -/
def forcingWord (lam gam eta : ℝ) : PolyWord := bilinWord vWord lam gam eta

theorem chartWordMat_dWord (β₀ β₁ gam eta : ℝ) :
    chartWordMat K β₀ β₁ (dWord gam eta).toChartWord =
      (gam / 2) • (1 : ChartMat K) + eta • Spectral.localX K := by
  simp [dWord, PolyWord.toChartWord, Algebra.algebraMap_eq_smul_one]

theorem chartWordMat_aWord (β₀ β₁ lam : ℝ) :
    chartWordMat K β₀ β₁ (aWord lam).toChartWord = Quartet.opBb K β₀ + lam • Spectral.localX K := by
  simp [aWord, PolyWord.toChartWord, Algebra.algebraMap_eq_smul_one]

theorem chartWordMat_bilinWord (β₀ β₁ : ℝ) (v : PolyWord) (lam gam eta : ℝ) :
    chartWordMat K β₀ β₁ (bilinWord v lam gam eta).toChartWord =
      Quartet.opBb K β₀ + lam • Spectral.localX K +
        (chartWordMat K β₀ β₁ v.toChartWord * ((gam / 2) • 1 + eta • Spectral.localX K) +
          ((gam / 2) • 1 + eta • Spectral.localX K) * chartWordMat K β₀ β₁ v.toChartWord) := by
  rw [bilinWord, PolyWord.toChartWord, PolyWord.toChartWord, PolyWord.toChartWord,
    PolyWord.toChartWord, map_add, map_add, map_mul, map_mul, chartWordMat_aWord,
    chartWordMat_dWord]

/-- **Exact formal word of the forcing operator.** On every finite field, the chart matrix of
`A + V D + D V` with `A = B_b + λ X`, `D = γ/2 + η X` is `forcingY K b λ γ η`. -/
theorem chartWordMat_forcingWord (b β₁ lam gam eta : ℝ) :
    chartWordMat K b β₁ (forcingWord lam gam eta).toChartWord =
      Quartet.forcingY K b lam gam eta := by
  rw [forcingWord, chartWordMat_bilinWord, chartWordMat_vWord, Quartet.forcingY]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
    Matrix.one_mul]
  module

/-- The shifted forcing word `M + Y`. -/
def shiftedWord (M lam gam eta : ℝ) : PolyWord := .add (.const M) (forcingWord lam gam eta)

/-- The shifted power word `(M + Y)^k`. -/
def shiftedPowWord (M lam gam eta : ℝ) (k : ℕ) : PolyWord := wordPow (shiftedWord M lam gam eta) k

theorem chartWordMat_shiftedPowWord (b β₁ M lam gam eta : ℝ) (k : ℕ) :
    chartWordMat K b β₁ (shiftedPowWord M lam gam eta k).toChartWord =
      (M • (1 : ChartMat K) + Quartet.forcingY K b lam gam eta) ^ k := by
  rw [shiftedPowWord, toChartWord_wordPow, map_pow, shiftedWord, PolyWord.toChartWord, map_add,
    chartWordMat_forcingWord, PolyWord.toChartWord, AlgHom.commutes,
    Algebra.algebraMap_eq_smul_one]

/-- The finite-alphabet vertex word `V' = ∑ s_i U_{d_i - 1}(V/2)`. -/
def chebComboWord : List (ℝ × ℕ) → PolyWord
  | [] => .const 0
  | t :: l => .add (.mul (.const t.1) (.cheb t.2)) (chebComboWord l)

theorem chartWordMat_chebComboWord (β₀ β₁ : ℝ) (l : List (ℝ × ℕ)) :
    chartWordMat K β₀ β₁ (chebComboWord l).toChartWord =
      (l.map fun t => t.1 • chartCheb K t.2).sum := by
  induction l with
  | nil => simp [chebComboWord, PolyWord.toChartWord]
  | cons t l ih =>
    simp [chebComboWord, PolyWord.toChartWord, ih, chartWordMat_chebVertexWord,
      Algebra.algebraMap_eq_smul_one]

end ForcingWord

section ForcingBudgets

/-- The cost `|γ/2| + |η|` of the second bilinear letter `D = γ/2 + η X`. -/
def dNorm (gam eta : ℝ) : ℝ := |gam / 2| + |eta|

theorem dNorm_nonneg (gam eta : ℝ) : 0 ≤ dNorm gam eta := by unfold dNorm; positivity

/-- Operator-norm budget of the forcing word: `‖Y‖ ≤ ‖B_b‖ + |λ| + 4 (|γ/2| + |η|)`. -/
theorem opNorm_forcingWord (b β₁ lam gam eta : ℝ) :
    (forcingWord lam gam eta).opNorm b β₁ = markedNorm b + |lam| + 4 * dNorm gam eta := by
  simp [forcingWord, bilinWord, aWord, dWord, vWord, PolyWord.opNorm, dNorm]
  ring

theorem liftNorm_forcingWord (b β₁ lam gam eta : ℝ) :
    (forcingWord lam gam eta).liftNorm b β₁ = markedWeight b + |lam| + 4 * dNorm gam eta := by
  simp [forcingWord, bilinWord, aWord, dWord, vWord, PolyWord.liftNorm, dNorm]
  ring

theorem weight_forcingWord (b β₁ lam gam eta : ℝ) :
    (forcingWord lam gam eta).weight b β₁ = markedWeight b + |lam| + 2 * dNorm gam eta := by
  simp [forcingWord, bilinWord, aWord, dWord, vWord, PolyWord.weight, dNorm]
  ring

theorem rem_forcingWord (b β₁ lam gam eta : ℝ) :
    (forcingWord lam gam eta).rem b β₁ =
      markedRem b + 3 / 2 * |lam| + 4 * dNorm gam eta + 4 * (|gam / 2| / 2 + 3 / 2 * |eta|) := by
  simp [forcingWord, bilinWord, aWord, dWord, vWord, PolyWord.rem, PolyWord.opNorm,
    PolyWord.liftNorm, dNorm]
  ring

theorem cplx_forcingWord (lam gam eta : ℝ) : (forcingWord lam gam eta).cplx = 8 := by
  simp [forcingWord, bilinWord, aWord, dWord, vWord, PolyWord.cplx]

theorem cplx_shiftedPowWord (M lam gam eta : ℝ) (k : ℕ) :
    (shiftedPowWord M lam gam eta k).cplx = 1 + 8 * k := by
  rw [shiftedPowWord, cplx_wordPow, shiftedWord, PolyWord.cplx, cplx_forcingWord]
  simp [PolyWord.cplx, mul_comm]

/-- The constant `c = 1 + |M| + ‖Y‖ + a(Y)` bounding the norm and lift norm of `M + Y`. -/
def shiftConst (b lam gam eta M : ℝ) : ℝ :=
  1 + |M| + (forcingWord lam gam eta).opNorm b b + (forcingWord lam gam eta).liftNorm b b

/-- **Field-uniform budgets of the uncompressed shifted powers `(M + Y)^k`.** On every finite
field with `q ≡ 1 (mod 4)`, the chart matrix `(M + Y)^k` lifts to open paths with remainder
`≤ (1/2 + k R₁) c^k`, lift norm `≤ c^k`, weight `≤ W₁^k` and complexity `≤ 1 + 8k`, where
`R₁, W₁` are the budgets of `M + Y` and `c = shiftConst`; none depends on the field. -/
theorem exists_shiftedPow_lift (b M lam gam eta : ℝ) {K : Type} [Field K] [Fintype K]
    [DecidableEq K] (hq : Fintype.card K % 4 = 1) (k : ℕ) :
    ∃ L : OpenCombo,
      LocalOpenLift hq ((M • (1 : ChartMat K) + Quartet.forcingY K b lam gam eta) ^ k) L
          ((1 / 2 + k * (shiftedWord M lam gam eta).rem b b) * shiftConst b lam gam eta M ^ k)
          (shiftConst b lam gam eta M ^ k) ∧
        ComboBound (fun _ => True) L ((shiftedWord M lam gam eta).weight b b ^ k) (1 + 8 * k) ∧
        Quartet.matOpNormLe ((M • (1 : ChartMat K) + Quartet.forcingY K b lam gam eta) ^ k)
          (shiftConst b lam gam eta M ^ k) := by
  obtain ⟨L, hL, hB, hn⟩ := PolyWord.exists_localOpenLift b b hq (shiftedPowWord M lam gam eta k)
  rw [chartWordMat_shiftedPowWord] at hL hn
  have hc1 : 1 ≤ shiftConst b lam gam eta M := by
    have := opNorm_nonneg b b (forcingWord lam gam eta)
    have := liftNorm_nonneg b b (forcingWord lam gam eta)
    unfold shiftConst; linarith [abs_nonneg M]
  have hn1 : (shiftedWord M lam gam eta).opNorm b b ≤ shiftConst b lam gam eta M := by
    have := liftNorm_nonneg b b (forcingWord lam gam eta)
    simp only [shiftedWord, PolyWord.opNorm, shiftConst]; linarith
  have ha1 : (shiftedWord M lam gam eta).liftNorm b b ≤ shiftConst b lam gam eta M := by
    have := opNorm_nonneg b b (forcingWord lam gam eta)
    simp only [shiftedWord, PolyWord.liftNorm, shiftConst]; linarith
  have hnk : (shiftedPowWord M lam gam eta k).opNorm b b ≤ shiftConst b lam gam eta M ^ k := by
    rw [shiftedPowWord, opNorm_wordPow]
    exact pow_le_pow_left₀ (opNorm_nonneg b b _) hn1 k
  have hak : (shiftedPowWord M lam gam eta k).liftNorm b b ≤ shiftConst b lam gam eta M ^ k := by
    rw [shiftedPowWord, liftNorm_wordPow]
    exact pow_le_pow_left₀ (liftNorm_nonneg b b _) ha1 k
  refine ⟨L, hL.mono (rem_wordPow_le b b _ hc1 hn1 ha1 k) hak, ?_, matOpNormLe_mono hn hnk⟩
  rw [← cplx_shiftedPowWord M lam gam eta k, ← weight_wordPow]
  exact hB

end ForcingBudgets

/-! ## Section 3: the sign projection lifts, and compressed shifted powers -/

section SignProjLift

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

/-- The coefficient `sgn(π) / 6` of `R_π` in the sign projection. -/
def sgnCoef (π : Equiv.Perm (Fin 3)) : ℝ := 1 / 6 * ((Equiv.Perm.sign π : ℤ) : ℝ)

theorem abs_sgnCoef (π : Equiv.Perm (Fin 3)) : |sgnCoef π| = 1 / 6 := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> simp [sgnCoef, h]

/-- The full-torus combination `∑_π (sgn(π) / 6) [R_π]` of the six mark permutations. -/
def signProjTorusCombo : OpenCombo :=
  (Finset.univ : Finset (Equiv.Perm (Fin 3))).toList.flatMap fun π =>
    scaleCombo (sgnCoef π) (permCombo π)

theorem length_perm_toList :
    (Finset.univ : Finset (Equiv.Perm (Fin 3))).toList.length = 6 := by
  rw [Finset.length_toList, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  rfl

theorem evalCombo_signProjTorusCombo (hq : Fintype.card K % 4 = 1) :
    evalCombo K hq signProjTorusCombo = ∑ π, sgnCoef π • permTorusMat K π := by
  rw [evalCombo, signProjTorusCombo, Row5SineDiagonalization.evalLin_flatMap,
    Finset.sum_map_toList]
  refine Finset.sum_congr rfl fun π _ => ?_
  change evalCombo K hq (scaleCombo _ _) = _
  rw [evalCombo_scaleCombo, evalCombo_permCombo]

/-- **The sign projection is the restriction of a full-torus combination**:
`P = E (∑_π (sgn(π) / 6) [R_π]) Eᵀ` exactly. -/
theorem signProj_eq_localRestrict (hq : Fintype.card K % 4 = 1) :
    Quartet.signProj K = localRestrict (evalCombo K hq signProjTorusCombo) := by
  rw [evalCombo_signProjTorusCombo hq, localRestrict_eq_submatrix]
  ext x y
  simp only [Quartet.signProj, Matrix.smul_apply, Matrix.sum_apply, Matrix.submatrix_apply,
    smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun π _ => ?_
  simp only [Quartet.permMat, permTorusMat, Matrix.of_apply, coe_localToUnit, sgnCoef]
  split_ifs with h <;> simp [h]

theorem matOpNormLe_evalCombo_flatMap {α : Type*} (hq : Fintype.card K % 4 = 1) (l : List α)
    (f : α → OpenCombo) {c : ℝ}
    (hf : ∀ x ∈ l, Quartet.matOpNormLe (evalCombo K hq (f x)) c) :
    Quartet.matOpNormLe (evalCombo K hq (l.flatMap f)) (l.length * c) := by
  induction l with
  | nil => simpa using matOpNormLe_zero (ι := Kˣ)
  | cons x l ih =>
    rw [List.flatMap_cons, evalCombo_append]
    have h := Quartet.matOpNormLe_add (hf x List.mem_cons_self)
      (ih fun y hy => hf y (List.mem_cons_of_mem _ hy))
    refine matOpNormLe_mono h (le_of_eq ?_)
    rw [List.length_cons]
    push_cast
    ring

theorem matOpNormLe_signProjTorus (hq : Fintype.card K % 4 = 1) :
    Quartet.matOpNormLe (evalCombo K hq signProjTorusCombo) 1 := by
  have h := matOpNormLe_evalCombo_flatMap hq
    (Finset.univ : Finset (Equiv.Perm (Fin 3))).toList
    (fun π => scaleCombo (sgnCoef π) (permCombo π)) (c := 1 / 6) fun π _ => by
    rw [evalCombo_scaleCombo, evalCombo_permCombo hq]
    simpa [abs_sgnCoef] using
      Quartet.matOpNormLe_smul (matOpNormLe_permTorusMat K π) (sgnCoef π)
  rw [length_perm_toList] at h
  refine matOpNormLe_mono h (by norm_num)

theorem comboBound_signProjTorusCombo : ComboBound IsDetPath signProjTorusCombo 1 1 := by
  have h := ComboBound.flatMap (P := IsDetPath) (W := 1 / 6) (Lc := 1)
    (Finset.univ : Finset (Equiv.Perm (Fin 3))).toList
    (fun π => scaleCombo (sgnCoef π) (permCombo π)) fun π _ => by
      simpa [abs_sgnCoef] using (comboBound_permCombo π).scale (sgnCoef π)
  rw [length_perm_toList] at h
  exact h.mono (by norm_num) le_rfl

/-- The combination `D₊ (∑_π (sgn(π) / 6) [R_π]) D₊` lifting the sign projection. -/
def signProjCombo : OpenCombo := comboMul (comboMul dPlusCombo signProjTorusCombo) dPlusCombo

/-- **The sign projection lifts** to deterministic open paths with remainder `1`. -/
theorem localOpenLift_signProj (hq : Fintype.card K % 4 = 1) :
    LocalOpenLift hq (Quartet.signProj K) signProjCombo 1 1 := by
  rw [signProj_eq_localRestrict hq]
  exact localOpenLift_localRestrict hq rfl (matOpNormLe_signProjTorus hq)

theorem comboBound_signProjCombo : ComboBound IsDetPath signProjCombo 1 3 := by
  have h := (comboBound_dPlusCombo.mul (fun _ _ => isDetPath_append)
    comboBound_signProjTorusCombo).mul (fun _ _ => isDetPath_append) comboBound_dPlusCombo
  exact h.mono (by norm_num) (by omega)

theorem matOpNormLe_signProj (hq : Fintype.card K % 4 = 1) :
    Quartet.matOpNormLe (Quartet.signProj K) 1 :=
  QuartetFreeMoments.matOpNormLe_of_isSymm_idempotent Quartet.signProj_isSymm
    (Quartet.signProj_mul_self hq)

/-- **Compression lift**: if `Y` lifts with remainder `R`, lift norm `a` and `‖Y‖ ≤ n`, then
`P Y P` lifts to `[P] L [P]` with remainder `n + R + a` and lift norm `a`. -/
theorem localOpenLift_signCompress (hq : Fintype.card K % 4 = 1) {Y : ChartMat K}
    {L : OpenCombo} {R a n : ℝ} (hY : LocalOpenLift hq Y L R a) (hn : Quartet.matOpNormLe Y n) :
    LocalOpenLift hq (Quartet.signProj K * Y * Quartet.signProj K)
      (comboMul (comboMul signProjCombo L) signProjCombo) (n + R + a) a := by
  have h := ((localOpenLift_signProj hq).mul hY hn).mul (localOpenLift_signProj hq)
    (matOpNormLe_signProj hq)
  exact h.mono (le_of_eq (by ring)) (le_of_eq (by ring))

theorem matOpNormLe_signCompress (hq : Fintype.card K % 4 = 1) {Y : ChartMat K} {n : ℝ}
    (hn : Quartet.matOpNormLe Y n) :
    Quartet.matOpNormLe (Quartet.signProj K * Y * Quartet.signProj K) n := by
  simpa using Quartet.matOpNormLe_mul (Quartet.matOpNormLe_mul (matOpNormLe_signProj hq) hn)
    (matOpNormLe_signProj hq)

end SignProjLift

section PowLift

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

/-- Powers of an open-path combination, with `L⁰ = D₊`. -/
def comboPow (L : OpenCombo) : ℕ → OpenCombo
  | 0 => dPlusCombo
  | k + 1 => comboMul (comboPow L k) L

theorem matOpNormLe_pow {ι : Type*} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℝ} {n : ℝ}
    (hM : Quartet.matOpNormLe M n) (k : ℕ) : Quartet.matOpNormLe (M ^ k) (n ^ k) := by
  induction k with
  | zero => simpa using Quartet.matOpNormLe_one (α := ι)
  | succ k ih => rw [pow_succ, pow_succ]; exact Quartet.matOpNormLe_mul ih hM

/-- **Power rule** with an exponential budget: if `M` lifts with remainder `R`, lift norm
`a ≤ c` and `‖M‖ ≤ n ≤ c` with `c ≥ 1`, then `M^k` lifts to `L^k` with remainder
`(1/2 + k R) c^k` and lift norm `c^k`. -/
theorem localOpenLift_pow {hq : Fintype.card K % 4 = 1} {M : ChartMat K} {L : OpenCombo}
    {R a n c : ℝ} (hM : LocalOpenLift hq M L R a) (hn : Quartet.matOpNormLe M n) (hc : 1 ≤ c)
    (hnc : n ≤ c) (hac : a ≤ c) (k : ℕ) :
    LocalOpenLift hq (M ^ k) (comboPow L k) ((1 / 2 + k * R) * c ^ k) (c ^ k) := by
  induction k with
  | zero => simpa [comboPow] using localOpenLift_one hq
  | succ k ih =>
    have hR : 0 ≤ R := hM.1.nonneg
    have ha : 0 ≤ a := hM.2.1
    have hn0 : 0 ≤ n := hn.1
    have hc0 : 0 ≤ c := by linarith
    have hck : 0 ≤ c ^ k := pow_nonneg hc0 k
    have h := ih.mul hM hn
    rw [pow_succ M]
    refine h.mono ?_ ?_
    · have hRk : 0 ≤ (1 / 2 + k * R) := by positivity
      have h1 : (1 / 2 + k * R) * c ^ k * n ≤ (1 / 2 + k * R) * c ^ k * c :=
        mul_le_mul_of_nonneg_left hnc (by positivity)
      have h2 : c ^ k * R ≤ c ^ k * c * R :=
        mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hck hc) hR
      rw [pow_succ]
      push_cast
      nlinarith
    · rw [pow_succ]
      exact mul_le_mul_of_nonneg_left hac hck

theorem comboBound_comboPow {L : OpenCombo} {W : ℝ} {Lc : ℕ}
    (hL : ComboBound (fun _ => True) L W Lc) (k : ℕ) :
    ComboBound (fun _ => True) (comboPow L k) (W ^ k) (1 + k * Lc) := by
  induction k with
  | zero => simpa [comboPow] using comboBound_weaken (fun _ _ => trivial) comboBound_dPlusCombo
  | succ k ih =>
    have h := ih.mul (R := fun _ => True) (fun _ _ _ _ => trivial) hL
    refine h.mono (le_of_eq (pow_succ W k).symm) (le_of_eq ?_)
    ring

/-- Remainder per factor of the compressed shift `M + P w P`. -/
def compressRem (β₀ β₁ M : ℝ) (w : PolyWord) : ℝ :=
  |M| * (1 / 2) + (w.opNorm β₀ β₁ + w.rem β₀ β₁ + w.liftNorm β₀ β₁)

/-- The constant `c = 1 + |M| + ‖w‖ + a(w)` of the compressed shift. -/
def compressConst (β₀ β₁ M : ℝ) (w : PolyWord) : ℝ :=
  1 + |M| + w.opNorm β₀ β₁ + w.liftNorm β₀ β₁

/-- Weight per factor of the compressed shift. -/
def compressWeight (β₀ β₁ M : ℝ) (w : PolyWord) : ℝ := |M| + w.weight β₀ β₁

/-- **Field-uniform lift of compressed shifted powers.** For every formal word `w` and every
finite field with `q ≡ 1 (mod 4)`, `(M + P w P)^k` lifts to open paths with remainder
`(1/2 + k R) c^k`, lift norm `c^k`, weight `W^k` and complexity `1 + k (w.cplx + 6)`, where
`R = compressRem`, `c = compressConst`, `W = compressWeight` depend only on `(β₀, β₁, M, w)`. -/
theorem exists_compress_shift_pow_lift (β₀ β₁ M : ℝ) (w : PolyWord)
    (hq : Fintype.card K % 4 = 1) (k : ℕ) :
    ∃ L : OpenCombo,
      LocalOpenLift hq ((M • (1 : ChartMat K) + Quartet.signProj K *
          chartWordMat K β₀ β₁ w.toChartWord * Quartet.signProj K) ^ k) L
          ((1 / 2 + k * compressRem β₀ β₁ M w) * compressConst β₀ β₁ M w ^ k)
          (compressConst β₀ β₁ M w ^ k) ∧
        ComboBound (fun _ => True) L (compressWeight β₀ β₁ M w ^ k) (1 + k * (w.cplx + 6)) ∧
        Quartet.matOpNormLe ((M • (1 : ChartMat K) + Quartet.signProj K *
          chartWordMat K β₀ β₁ w.toChartWord * Quartet.signProj K) ^ k)
          (compressConst β₀ β₁ M w ^ k) := by
  obtain ⟨L, hL, hB, hn⟩ := PolyWord.exists_localOpenLift β₀ β₁ hq w
  have hS := ((localOpenLift_one hq).smul M).add (localOpenLift_signCompress hq hL hn)
  have hSn := Quartet.matOpNormLe_add (Quartet.matOpNormLe_smul
    (Quartet.matOpNormLe_one (α := Spectral.localSet K)) M) (matOpNormLe_signCompress hq hn)
  have hn0 := opNorm_nonneg β₀ β₁ w
  have ha0 := liftNorm_nonneg β₀ β₁ w
  have hc1 : 1 ≤ compressConst β₀ β₁ M w := by
    unfold compressConst; linarith [abs_nonneg M]
  have hnc : |M| * 1 + w.opNorm β₀ β₁ ≤ compressConst β₀ β₁ M w := by
    unfold compressConst; linarith
  have hac : |M| * 1 + w.liftNorm β₀ β₁ ≤ compressConst β₀ β₁ M w := by
    unfold compressConst; linarith
  have hP := localOpenLift_pow hS hSn hc1 hnc hac k
  refine ⟨_, hP.mono (le_of_eq ?_) le_rfl, ?_, matOpNormLe_mono (matOpNormLe_pow hSn k)
    (pow_le_pow_left₀ (by positivity) hnc k)⟩
  · unfold compressRem; ring
  · have hD := comboBound_weaken (fun _ _ => trivial) (comboBound_dPlusCombo.scale M)
    have hPc := comboBound_weaken (fun _ _ => trivial) comboBound_signProjCombo
    have hC := (hPc.mul (R := fun _ => True) (fun _ _ _ _ => trivial) hB).mul
      (R := fun _ => True) (fun _ _ _ _ => trivial) hPc
    have h1 := (hD.append hC).mono (W' := compressWeight β₀ β₁ M w) (Lc' := w.cplx + 6)
      (le_of_eq (by unfold compressWeight; ring)) (by omega)
    exact comboBound_comboPow h1 k

end PowLift

/-! ## Section 4: the sign operators of Rows 6, 7, 8 and 10 as open-path powers -/

section SignOpLift

open Rows6And8And10ChartBridge

/-- `signOp b λ γ η p = P (A + V D + D V) P` with the exact forcing word. -/
theorem signOp_eq_compress (b lam gam eta : ℝ) (p : ℕ) [Fact p.Prime] :
    Quartet.signOp b lam gam eta p = Quartet.signProj (ZMod p) *
      chartWordMat (ZMod p) b b (forcingWord lam gam eta).toChartWord *
        Quartet.signProj (ZMod p) := by
  rw [chartWordMat_forcingWord]
  rfl

/-- The per-factor constant `c` of `(M + signOp)^k`, in closed form. -/
theorem compressConst_forcingWord (b lam gam eta M : ℝ) :
    compressConst b b M (forcingWord lam gam eta) =
      1 + |M| + (markedNorm b + |lam| + 4 * dNorm gam eta) +
        (markedWeight b + |lam| + 4 * dNorm gam eta) := by
  rw [compressConst, opNorm_forcingWord, liftNorm_forcingWord]

/-- Remainder budget of `(M + signOp b λ γ η)^k`: `(1/2 + k R) c^k`. -/
def signPowRem (b lam gam eta M : ℝ) (k : ℕ) : ℝ :=
  (1 / 2 + k * compressRem b b M (forcingWord lam gam eta)) *
    compressConst b b M (forcingWord lam gam eta) ^ k

/-- Lift-norm budget of `(M + signOp b λ γ η)^k`: `c^k`. -/
def signPowNorm (b lam gam eta M : ℝ) (k : ℕ) : ℝ :=
  compressConst b b M (forcingWord lam gam eta) ^ k

/-- `l¹`-weight budget of `(M + signOp b λ γ η)^k`: `W^k`. -/
def signPowWeight (b lam gam eta M : ℝ) (k : ℕ) : ℝ :=
  compressWeight b b M (forcingWord lam gam eta) ^ k

/-- **`(M + signOp)^k` lifts to open paths with field-uniform exponential budgets**, for all
parameters: remainder `signPowRem`, lift norm `signPowNorm`, weight `signPowWeight` and
complexity `1 + 14 k`. -/
theorem exists_signOp_shift_pow_lift (b lam gam eta M : ℝ) (p : ℕ) [Fact p.Prime]
    (hp : p % 4 = 1) (k : ℕ) :
    ∃ L : OpenCombo, LocalOpenLift (Row5SineDiagonalization.card_zmod_mod_four p hp)
        ((M • (1 : ChartMat (ZMod p)) + Quartet.signOp b lam gam eta p) ^ k) L
        (signPowRem b lam gam eta M k) (signPowNorm b lam gam eta M k) ∧
      ComboBound (fun _ => True) L (signPowWeight b lam gam eta M k) (1 + 14 * k) ∧
      Quartet.matOpNormLe ((M • (1 : ChartMat (ZMod p)) + Quartet.signOp b lam gam eta p) ^ k)
        (signPowNorm b lam gam eta M k) := by
  obtain ⟨L, hL, hB, hn⟩ := exists_compress_shift_pow_lift (K := ZMod p) b b M
    (forcingWord lam gam eta) (Row5SineDiagonalization.card_zmod_mod_four p hp) k
  rw [← signOp_eq_compress] at hL hn
  rw [cplx_forcingWord] at hB
  exact ⟨L, hL, hB.mono le_rfl (by omega), hn⟩

/-- The Row 10 lift: `(M + row10SignOp)^k`. -/
theorem exists_row10_shift_pow_lift (M : ℝ) (p : ℕ) [Fact p.Prime] (hp : p % 4 = 1) (k : ℕ) :
    ∃ L : OpenCombo, LocalOpenLift (Row5SineDiagonalization.card_zmod_mod_four p hp)
        ((M • (1 : ChartMat (ZMod p)) + row10SignOp p) ^ k) L
        (signPowRem row10B row10Lam row10Gam row10Eta M k)
        (signPowNorm row10B row10Lam row10Gam row10Eta M k) ∧
      ComboBound (fun _ => True) L (signPowWeight row10B row10Lam row10Gam row10Eta M k)
        (1 + 14 * k) := by
  obtain ⟨L, hL, hB, -⟩ := exists_signOp_shift_pow_lift row10B row10Lam row10Gam row10Eta M p hp k
  exact ⟨L, hL, hB⟩

/-- The Row 8 lift: `(M + row8SignOp)^k`. -/
theorem exists_row8_shift_pow_lift (M : ℝ) (p : ℕ) [Fact p.Prime] (hp : p % 4 = 1) (k : ℕ) :
    ∃ L : OpenCombo, LocalOpenLift (Row5SineDiagonalization.card_zmod_mod_four p hp)
        ((M • (1 : ChartMat (ZMod p)) + row8SignOp p) ^ k) L
        (signPowRem row8B row8Lam row8Gam row8Eta M k)
        (signPowNorm row8B row8Lam row8Gam row8Eta M k) ∧
      ComboBound (fun _ => True) L (signPowWeight row8B row8Lam row8Gam row8Eta M k)
        (1 + 14 * k) := by
  obtain ⟨L, hL, hB, -⟩ := exists_signOp_shift_pow_lift row8B row8Lam row8Gam row8Eta M p hp k
  exact ⟨L, hL, hB⟩

/-- The Row 7 parameters `(b, λ, γ / 1.497, η / 1.497)`. -/
abbrev row7Params : ℝ × ℝ × ℝ × ℝ :=
  (608788268242 / 1000000000000, 18185 / 1000000000000,
    (13878429826 / 1000000000000) / (1497 / 1000), (92075206593 / 1000000000000) / (1497 / 1000))

/-- The Row 7 lift: `(M + row7SignOp)^k`. -/
theorem exists_row7_shift_pow_lift (M : ℝ) (p : ℕ) [Fact p.Prime] (hp : p % 4 = 1) (k : ℕ) :
    ∃ L : OpenCombo, LocalOpenLift (Row5SineDiagonalization.card_zmod_mod_four p hp)
        ((M • (1 : ChartMat (ZMod p)) + CliqueBocaFrameBridge.row7SignOp p) ^ k) L
        (signPowRem row7Params.1 row7Params.2.1 row7Params.2.2.1 row7Params.2.2.2 M k)
        (signPowNorm row7Params.1 row7Params.2.1 row7Params.2.2.1 row7Params.2.2.2 M k) ∧
      ComboBound (fun _ => True) L
        (signPowWeight row7Params.1 row7Params.2.1 row7Params.2.2.1 row7Params.2.2.2 M k)
        (1 + 14 * k) := by
  obtain ⟨L, hL, hB, -⟩ := exists_signOp_shift_pow_lift row7Params.1 row7Params.2.1
    row7Params.2.2.1 row7Params.2.2.2 M p hp k
  exact ⟨L, hL, hB⟩

/-- **The finite-alphabet vertex replacement also lifts.** With `V' = ∑ s_i U_{d_i - 1}(V/2)`
(the barycentric coordinate of `lem:lift` for Rows 7 and 8), `(M + P (A + V' D + D V') P)^k`
lifts with the field-uniform budgets of the formal word `A + V' D + D V'`. -/
theorem exists_vprime_shift_pow_lift (b lam gam eta M : ℝ) (l : List (ℝ × ℕ)) {K : Type}
    [Field K] [Fintype K] [DecidableEq K] (hq : Fintype.card K % 4 = 1) (k : ℕ) :
    ∃ L : OpenCombo,
      LocalOpenLift hq ((M • (1 : ChartMat K) + Quartet.signProj K *
          (Quartet.opBb K b + lam • Spectral.localX K +
            ((l.map fun t => t.1 • chartCheb K t.2).sum *
                ((gam / 2) • 1 + eta • Spectral.localX K) +
              ((gam / 2) • 1 + eta • Spectral.localX K) *
                (l.map fun t => t.1 • chartCheb K t.2).sum)) * Quartet.signProj K) ^ k) L
          ((1 / 2 + k * compressRem b b M (bilinWord (chebComboWord l) lam gam eta)) *
            compressConst b b M (bilinWord (chebComboWord l) lam gam eta) ^ k)
          (compressConst b b M (bilinWord (chebComboWord l) lam gam eta) ^ k) ∧
        ComboBound (fun _ => True) L
          (compressWeight b b M (bilinWord (chebComboWord l) lam gam eta) ^ k)
          (1 + k * ((bilinWord (chebComboWord l) lam gam eta).cplx + 6)) := by
  obtain ⟨L, hL, hB, -⟩ := exists_compress_shift_pow_lift b b M
    (bilinWord (chebComboWord l) lam gam eta) hq k
  rw [chartWordMat_bilinWord, chartWordMat_chebComboWord] at hL
  exact ⟨L, hL, hB⟩

end SignOpLift

/-! ## Section 5: from open-path traces of the lifted powers to `c_* < c` -/

section OpenComboMoments

open Rows6And8And10ChartBridge

/-- The open-path moment hypothesis: at `k = ⌈K log log p⌉`, some open-path lift of
`(M + signOp)^k` with remainder `signPowRem` and lift norm `signPowNorm` satisfies
`torusFactor p · ∑ c_w τ_T(w) ≤ (M + e)^k + C^k / √p` (`ComboBound` is not required here, and
is supplied separately by `exists_signOp_shift_pow_lift`). This is the form in which
`lem:chart` and `thm:open` enter: the chart trace is the open-path trace up to
`6 R_k / (p - 1)`. -/
def OpenComboShiftMoments (b lam gam eta M e : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ K : ℝ, 0 < K → ∃ N : ℕ,
    ∀ (p : ℕ) [Fact p.Prime], N ≤ p → ∀ hp : p % 4 = 1,
      let k := ⌈K * Real.log (Real.log p)⌉₊
      ∃ L : OpenCombo,
        LocalOpenLift (Row5SineDiagonalization.card_zmod_mod_four p hp)
            ((M • (1 : ChartMat (ZMod p)) + Quartet.signOp b lam gam eta p) ^ k) L
            (signPowRem b lam gam eta M k) (signPowNorm b lam gam eta M k) ∧
          torusFactor p * evalLin (openPathNormTrace (ZMod p)
              (Row5SineDiagonalization.card_zmod_mod_four p hp)) L ≤
            (M + e) ^ k + C ^ k / Real.sqrt p

/-- The base `D = 2 (1 + R) c` absorbing the lifting remainder into `D^k / √p`. -/
def signRemBase (b lam gam eta M : ℝ) : ℝ :=
  2 * (1 + compressRem b b M (forcingWord lam gam eta)) *
    compressConst b b M (forcingWord lam gam eta)

theorem compressRem_nonneg (β₀ β₁ M : ℝ) (w : PolyWord) : 0 ≤ compressRem β₀ β₁ M w := by
  have := opNorm_nonneg β₀ β₁ w
  have := rem_nonneg β₀ β₁ w
  have := liftNorm_nonneg β₀ β₁ w
  unfold compressRem; positivity

theorem one_le_compressConst (β₀ β₁ M : ℝ) (w : PolyWord) : 1 ≤ compressConst β₀ β₁ M w := by
  have := opNorm_nonneg β₀ β₁ w
  have := liftNorm_nonneg β₀ β₁ w
  unfold compressConst; linarith [abs_nonneg M]

theorem signRemBase_nonneg (b lam gam eta M : ℝ) : 0 ≤ signRemBase b lam gam eta M := by
  have := compressRem_nonneg b b M (forcingWord lam gam eta)
  have := one_le_compressConst b b M (forcingWord lam gam eta)
  unfold signRemBase; positivity

theorem six_mul_sqrt_le_sub_one {p : ℕ} (hp : 40 ≤ p) : 6 * Real.sqrt p ≤ (p : ℝ) - 1 := by
  have hp' : (40 : ℝ) ≤ p := by exact_mod_cast hp
  set s := Real.sqrt p with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hss : s * s = p := Real.mul_self_sqrt (by linarith)
  have h62 : 31 / 5 ≤ s := by nlinarith
  nlinarith [mul_nonneg hs0 (sub_nonneg.mpr h62)]

/-- The remainder `6 R_k / (p - 1)` is at most `D^k / √p` for `p ≥ 40` and `k ≥ 1`. -/
theorem six_mul_signPowRem_div_le (b lam gam eta M : ℝ) {p : ℕ} (hp : 40 ≤ p) {k : ℕ}
    (hk : k ≠ 0) :
    6 * (signPowRem b lam gam eta M k / ((p : ℝ) - 1)) ≤
      signRemBase b lam gam eta M ^ k / Real.sqrt p := by
  set R := compressRem b b M (forcingWord lam gam eta)
  set c := compressConst b b M (forcingWord lam gam eta)
  have hR : 0 ≤ R := compressRem_nonneg b b M _
  have hc : 1 ≤ c := one_le_compressConst b b M _
  have hp' : (40 : ℝ) ≤ p := by exact_mod_cast hp
  have hsp : 0 < Real.sqrt p := Real.sqrt_pos.mpr (by linarith)
  have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have hk2 : (k : ℝ) ≤ 2 ^ k := by exact_mod_cast Nat.lt_two_pow_self.le
  have h2k : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
  have hRk : 1 / 2 + k * R ≤ (1 + R) ^ k * 2 ^ k := by
    have h1 : 1 / 2 + k * R ≤ (1 + R) * 2 ^ k := by nlinarith
    exact h1.trans (mul_le_mul_of_nonneg_right (le_self_pow₀ (by linarith) hk) (by positivity))
  have hrem : signPowRem b lam gam eta M k ≤ signRemBase b lam gam eta M ^ k := by
    have hck : 0 ≤ c ^ k := by positivity
    calc signPowRem b lam gam eta M k = (1 / 2 + k * R) * c ^ k := rfl
      _ ≤ (1 + R) ^ k * 2 ^ k * c ^ k := mul_le_mul_of_nonneg_right hRk hck
      _ = signRemBase b lam gam eta M ^ k := by unfold signRemBase; rw [mul_pow, mul_pow]; ring
  have h6 : 6 / ((p : ℝ) - 1) ≤ 1 / Real.sqrt p := by
    rw [div_le_div_iff₀ hp1 hsp]
    linarith [six_mul_sqrt_le_sub_one hp]
  have hrem0 : 0 ≤ signPowRem b lam gam eta M k := by
    unfold signPowRem; positivity
  calc 6 * (signPowRem b lam gam eta M k / ((p : ℝ) - 1)) =
        signPowRem b lam gam eta M k * (6 / ((p : ℝ) - 1)) := by ring
    _ ≤ signRemBase b lam gam eta M ^ k * (1 / Real.sqrt p) :=
        mul_le_mul hrem h6 (by positivity) (by positivity [signRemBase_nonneg b lam gam eta M])
    _ = signRemBase b lam gam eta M ^ k / Real.sqrt p := by ring

theorem one_lt_log_of_forty_le {p : ℕ} (hp : 40 ≤ p) : 1 < Real.log p := by
  have hp' : (40 : ℝ) ≤ p := by exact_mod_cast hp
  rw [Real.lt_log_iff_exp_lt (by linarith)]
  linarith [Real.exp_one_lt_d9]

/-- **Open-path traces of the lifted powers give the shifted sign-chart moments.** The lifting
remainder `6 R_k / (p - 1)` is absorbed into `D^k / √p` with `D = signRemBase`. -/
theorem signChartMoments_of_openCombo {b lam gam eta M e : ℝ}
    (h : OpenComboShiftMoments b lam gam eta M e) : SignChartMoments b lam gam eta M e := by
  obtain ⟨C, hC, h⟩ := h
  have hD := signRemBase_nonneg b lam gam eta M
  refine ⟨C + signRemBase b lam gam eta M, by positivity, fun K hK => ?_⟩
  obtain ⟨N, hN⟩ := h K hK
  refine ⟨max N 40, fun p _ hNp hp4 => ?_⟩
  have hp40 : 40 ≤ p := le_of_max_le_right hNp
  intro k
  obtain ⟨L, hL, htr⟩ := hN p (le_of_max_le_left hNp) hp4
  have hk0 : k ≠ 0 := (Nat.ceil_pos.mpr (mul_pos hK (Real.log_pos
    (one_lt_log_of_forty_le hp40)))).ne'
  have hdiff := abs_le.mp (abs_normTrace_sub_evalLin_le hp4 hL)
  have hfac := torusFactor_le_six hp4 (by omega : 13 ≤ p)
  have hrem := six_mul_signPowRem_div_le b lam gam eta M hp40 hk0
  have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by
    have : (40 : ℝ) ≤ p := by exact_mod_cast hp40
    linarith
  have hR0 : 0 ≤ signPowRem b lam gam eta M k / ((p : ℝ) - 1) :=
    div_nonneg hL.1.nonneg hp1.le
  have hfR := mul_le_mul_of_nonneg_right hfac hR0
  have hpow := pow_add_pow_le hC.le hD hk0
  have hsq : 0 ≤ Real.sqrt p := Real.sqrt_nonneg _
  have hsum : C ^ k / Real.sqrt p + signRemBase b lam gam eta M ^ k / Real.sqrt p ≤
      (C + signRemBase b lam gam eta M) ^ k / Real.sqrt p := by
    rw [← add_div]; exact div_le_div_of_nonneg_right hpow hsq
  have hnt : ((M • (1 : ChartMat (ZMod p)) + Quartet.signOp b lam gam eta p) ^ k).trace /
      (Spectral.localSet (ZMod p)).card =
      normTrace ((M • (1 : ChartMat (ZMod p)) + Quartet.signOp b lam gam eta p) ^ k) := by
    rw [normTrace, Fintype.card_coe]
  rw [hnt]
  linarith [hdiff.2]

/-- `c_* < c` from the open-path moments at every enlargement of an edge below the forcing
value, for arbitrary parameters (Rows 6, 7, 8 and 10 are instances). -/
theorem paleyCliqueConst_lt_of_openCombo_moments {b lam gam eta z c : ℝ}
    (hlam : 0 ≤ lam) (hgam : 0 ≤ gam) (heta : 0 ≤ eta) (hc : 0 < c) (hz : 0 ≤ z)
    (hzc : z < (3 / 4 + 2 * eta) * c ^ 2 + (lam + gam) * c)
    (h : ∀ δ : ℝ, 0 < δ →
      OpenComboShiftMoments b lam gam eta (signRadius b lam gam eta) (z + δ)) :
    paleyCliqueConst < ((c : ℝ) : EReal) :=
  paleyCliqueConst_lt_of_signChartMoments_enlarged hlam hgam heta hc hz hzc
    fun δ hδ => signChartMoments_of_openCombo (h δ hδ)

/-- Row 10 open-path input: the open-path moments of the lifted `(M + row10SignOp)^k` at every
enlargement of the certified edge `u`, with the unconditional shift `row10Radius`. -/
def Row10OpenComboHypothesis : Prop :=
  ∀ δ : ℝ, 0 < δ →
    OpenComboShiftMoments row10B row10Lam row10Gam row10Eta row10Radius (row10Edge + δ)

/-- **Row 10 (`0.64180`) from the open-path traces of the lifted `(M + row10SignOp)^k`.** -/
theorem paleyCliqueConst_lt_64180_of_openCombo_moments (h : Row10OpenComboHypothesis) :
    paleyCliqueConst < ((64180 / 100000 : ℝ) : EReal) :=
  paleyCliqueConst_lt_64180_of_chart_moments fun δ hδ => signChartMoments_of_openCombo (h δ hδ)

/-- Row 10 (`0.64180`) from open-path moments at any single edge below the forcing value, for
instance the semicircle model edge of `Tree.Degree8.edge_le`. -/
theorem paleyCliqueConst_lt_64180_of_openCombo_at {e : ℝ} (he : e < row10ForcingValue)
    (hMe : 0 < row10Radius + e)
    (h : OpenComboShiftMoments row10B row10Lam row10Gam row10Eta row10Radius e) :
    paleyCliqueConst < ((64180 / 100000 : ℝ) : EReal) :=
  paleyCliqueConst_lt_64180_of_chart_moments_at he hMe (signChartMoments_of_openCombo h)

/-- Row 8 open-path input at every enlargement of the certified edge. -/
def Row8OpenComboHypothesis : Prop :=
  ∀ δ : ℝ, 0 < δ →
    OpenComboShiftMoments row8B row8Lam row8Gam row8Eta row8Radius (row8Edge + δ)

/-- Row 8 (`0.66195`) from the open-path traces of the lifted `(M + row8SignOp)^k`. -/
theorem paleyCliqueConst_lt_66195_of_openCombo_moments (h : Row8OpenComboHypothesis) :
    paleyCliqueConst < ((66195 / 100000 : ℝ) : EReal) :=
  paleyCliqueConst_lt_66195_of_chart_moments fun δ hδ => signChartMoments_of_openCombo (h δ hδ)

/-- Row 6 open-path input at every enlargement of the certified edge. -/
def Row6OpenComboHypothesis : Prop :=
  ∀ δ : ℝ, 0 < δ → OpenComboShiftMoments row6B row6Lam 0 0 row6Radius (row6Edge + δ)

/-- Row 6 (`0.68030`) from the open-path traces of the lifted `(M + row6SignOp)^k`. -/
theorem paleyCliqueConst_lt_68030_of_openCombo_moments (h : Row6OpenComboHypothesis) :
    paleyCliqueConst < ((68030 / 100000 : ℝ) : EReal) :=
  paleyCliqueConst_lt_68030_of_chart_moments fun δ hδ => signChartMoments_of_openCombo (h δ hδ)

end OpenComboMoments

/-! ## Section 6: unconditional low chart moments -/

section LowMoments

open Polynomial.Chebyshev

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

theorem evalU_two_half (t : ℝ) : (U ℝ 2).eval (t / 2) = t ^ 2 - 1 := by
  simp [U_two]; ring

theorem evalU_three_half (t : ℝ) : (U ℝ 3).eval (t / 2) = t ^ 3 - 2 * t := by
  have h := U_add_two ℝ 1
  norm_num at h
  simp [h, U_two]; ring

theorem evalU_four_half (t : ℝ) : (U ℝ 4).eval (t / 2) = t ^ 4 - 3 * t ^ 2 + 1 := by
  have h3 := U_add_two ℝ 1
  have h4 := U_add_two ℝ 2
  norm_num at h3 h4
  simp [h4, h3, U_two]; ring

theorem normTrace_add' (A B : ChartMat K) : normTrace (A + B) = normTrace A + normTrace B := by
  rw [normTrace, normTrace, normTrace, Matrix.trace_add, add_div]

theorem normTrace_smul' (r : ℝ) (A : ChartMat K) : normTrace (r • A) = r * normTrace A := by
  rw [normTrace, normTrace, Matrix.trace_smul, smul_eq_mul, mul_div_assoc]

theorem normTrace_one' (hq : Fintype.card K % 4 = 1) (hq13 : 13 ≤ Fintype.card K) :
    normTrace (1 : ChartMat K) = 1 := by
  have h4 := Spectral.four_mul_card_localSet hq
  have hpos : 0 < (Spectral.localSet K).card := by omega
  rw [normTrace, Matrix.trace_one, div_self]
  rw [Fintype.card_coe]
  exact_mod_cast hpos.ne'

/-- `V² = 1 + U_2(V/2)` on the chart. -/
theorem opV_sq_eq : Quartet.opV K ^ 2 = 1 + chartCheb K 3 := by
  rw [Quartet.opV, chartCheb, diagF, Matrix.diagonal_pow, ← Matrix.diagonal_one,
    Matrix.diagonal_add]
  congr 1
  funext x
  rw [Pi.pow_apply, show ((3 - 1 : ℕ) : ℤ) = 2 by norm_num, evalU_two_half]
  ring

/-- `V³ = U_3(V/2) + 2 U_1(V/2)` on the chart. -/
theorem opV_cube_eq : Quartet.opV K ^ 3 = chartCheb K 4 + (2 : ℝ) • chartCheb K 2 := by
  rw [chartCheb_two, Quartet.opV, chartCheb, diagF, Matrix.diagonal_pow, ← Matrix.diagonal_smul,
    Matrix.diagonal_add]
  congr 1
  funext x
  rw [Pi.pow_apply, Pi.smul_apply, show ((4 - 1 : ℕ) : ℤ) = 3 by norm_num, evalU_three_half,
    smul_eq_mul]
  ring

/-- `V⁴ = U_4(V/2) + 3 U_2(V/2) + 2` on the chart. -/
theorem opV_four_eq :
    Quartet.opV K ^ 4 = chartCheb K 5 + (3 : ℝ) • chartCheb K 3 + (2 : ℝ) • 1 := by
  rw [Quartet.opV, chartCheb, chartCheb, diagF, diagF, Matrix.diagonal_pow,
    ← Matrix.diagonal_one, ← Matrix.diagonal_smul, ← Matrix.diagonal_smul, Matrix.diagonal_add,
    Matrix.diagonal_add]
  congr 1
  funext x
  rw [Pi.pow_apply, Pi.smul_apply, Pi.smul_apply, show ((5 - 1 : ℕ) : ℤ) = 4 by norm_num,
    show ((3 - 1 : ℕ) : ℤ) = 2 by norm_num, evalU_four_half, evalU_two_half, smul_eq_mul,
    smul_eq_mul]
  ring

variable (hq : Fintype.card K % 4 = 1) (hq13 : 13 ≤ Fintype.card K)
include hq hq13

theorem abs_normTrace_chartCheb_le' {d : ℕ} (hd : 2 ≤ d) :
    |normTrace (chartCheb K d)| ≤ 7 * d / Real.sqrt (Fintype.card K) :=
  abs_normTrace_chartCheb_le hq hq13 hd

/-- **`|τ_D(V)| ≤ 14 / √q`**, unconditionally. -/
theorem abs_normTrace_opV_le :
    |normTrace (Quartet.opV K)| ≤ 14 / Real.sqrt (Fintype.card K) := by
  have h := abs_normTrace_chartCheb_le hq hq13 (d := 2) le_rfl
  rw [chartCheb_two] at h
  convert h using 2
  norm_num

/-- **`|τ_D(V²) - 1| ≤ 21 / √q`**, unconditionally. -/
theorem abs_normTrace_opV_sq_sub_le :
    |normTrace (Quartet.opV K ^ 2) - 1| ≤ 21 / Real.sqrt (Fintype.card K) := by
  have h := abs_normTrace_chartCheb_le hq hq13 (d := 3) (by norm_num)
  rw [opV_sq_eq, normTrace_add', normTrace_one' hq hq13, add_sub_cancel_left]
  convert h using 2
  norm_num

/-- **`|τ_D(V³)| ≤ 56 / √q`**, unconditionally. -/
theorem abs_normTrace_opV_cube_le :
    |normTrace (Quartet.opV K ^ 3)| ≤ 56 / Real.sqrt (Fintype.card K) := by
  have h4 := abs_normTrace_chartCheb_le hq hq13 (d := 4) (by norm_num)
  have h2 := abs_normTrace_chartCheb_le hq hq13 (d := 2) le_rfl
  rw [opV_cube_eq, normTrace_add', normTrace_smul']
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_two]
  have : (56 : ℝ) / Real.sqrt (Fintype.card K) =
      7 * (4 : ℕ) / Real.sqrt (Fintype.card K) +
        2 * (7 * (2 : ℕ) / Real.sqrt (Fintype.card K)) := by
    push_cast; ring
  rw [this]
  linarith

/-- **`|τ_D(V⁴) - 2| ≤ 98 / √q`**, unconditionally. -/
theorem abs_normTrace_opV_four_sub_le :
    |normTrace (Quartet.opV K ^ 4) - 2| ≤ 98 / Real.sqrt (Fintype.card K) := by
  have h5 := abs_normTrace_chartCheb_le hq hq13 (d := 5) (by norm_num)
  have h3 := abs_normTrace_chartCheb_le hq hq13 (d := 3) (by norm_num)
  rw [opV_four_eq, normTrace_add', normTrace_add', normTrace_smul', normTrace_smul',
    normTrace_one' hq hq13, mul_one, add_sub_cancel_right]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
  have : (98 : ℝ) / Real.sqrt (Fintype.card K) =
      7 * (5 : ℕ) / Real.sqrt (Fintype.card K) +
        3 * (7 * (3 : ℕ) / Real.sqrt (Fintype.card K)) := by
    push_cast; ring
  rw [this]
  linarith

omit hq13 in
/-- `X` has zero diagonal, so `τ_D(X) = 0`. -/
theorem trace_localX : (Spectral.localX K).trace = 0 := by
  simp [Matrix.trace, Spectral.localX, Spectral.projU, Spectral.projConfR_diag hq]

omit hq hq13 in
/-- `B₀` has zero diagonal. -/
theorem trace_opB0 : (Quartet.opB0 K).trace = 0 := by
  simp [Matrix.trace, Quartet.opB0]

omit hq hq13 in
/-- `B₁` has zero diagonal. -/
theorem trace_opB1 : (Quartet.opB1 K).trace = 0 := by
  simp [Matrix.trace, Quartet.opB1, Quartet.opB0]

omit hq hq13 in
/-- `B_β` has zero diagonal for every `β`. -/
theorem trace_opBb (β : ℝ) : (Quartet.opBb K β).trace = 0 := by
  rw [Quartet.opBb, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, trace_opB0,
    trace_opB1, smul_zero, smul_zero, add_zero]

omit hq13 in
/-- `X V` and `V X` have zero diagonal. -/
theorem trace_localX_mul_opV :
    (Spectral.localX K * Quartet.opV K).trace = 0 ∧
      (Quartet.opV K * Spectral.localX K).trace = 0 := by
  have hX : ∀ x, Spectral.localX K x x = 0 := fun x => by
    simp [Spectral.localX, Spectral.projU, Spectral.projConfR_diag hq]
  constructor
  · simp [Matrix.trace, Quartet.opV, Matrix.mul_diagonal, hX]
  · simp [Matrix.trace, Quartet.opV, Matrix.diagonal_mul, hX]

omit hq13 in
/-- **`τ_D(Y) = γ τ_D(V)` for the forcing operator**, exactly: `B_b`, `X`, `X V` and `V X` have
zero diagonal. -/
theorem normTrace_forcingY (b lam gam eta : ℝ) :
    normTrace (Quartet.forcingY K b lam gam eta) = gam * normTrace (Quartet.opV K) := by
  have h := trace_localX_mul_opV hq
  rw [normTrace, normTrace, Quartet.forcingY, Matrix.trace_add, Matrix.trace_add,
    Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_add,
    trace_opBb, trace_localX hq, h.1, h.2]
  simp only [smul_eq_mul]
  ring

/-- **Unconditional first moment of the forcing operator**: `|τ_D(Y)| ≤ 14 |γ| / √q`. -/
theorem abs_normTrace_forcingY_le (b lam gam eta : ℝ) :
    |normTrace (Quartet.forcingY K b lam gam eta)| ≤
      |gam| * (14 / Real.sqrt (Fintype.card K)) := by
  rw [normTrace_forcingY hq, abs_mul]
  exact mul_le_mul_of_nonneg_left (abs_normTrace_opV_le hq hq13) (abs_nonneg gam)

/-- **Unconditional `k = 1` chart trace**: `|τ_D(M + Y) - M| ≤ 14 |γ| / √q`. -/
theorem abs_normTrace_shift_forcingY_sub_le (b lam gam eta M : ℝ) :
    |normTrace (M • (1 : ChartMat K) + Quartet.forcingY K b lam gam eta) - M| ≤
      |gam| * (14 / Real.sqrt (Fintype.card K)) := by
  rw [normTrace_add', normTrace_smul', normTrace_one' hq hq13, mul_one, add_sub_cancel_left]
  exact abs_normTrace_forcingY_le hq hq13 b lam gam eta

/-- **Unconditional second moment of `X`**: `τ_D(X²) = 1/4 - 9/(4q)` exactly, from
`B₀ = X² + (-1/4 + 3/(4q)) + (3/(2q)) J` and the zero diagonal of `B₀`. -/
theorem normTrace_localX_sq :
    normTrace (Spectral.localX K * Spectral.localX K) =
      1 / 4 - 9 / (4 * Fintype.card K : ℝ) := by
  have h := congrArg Matrix.trace (opB0_eq_localX_sq hq)
  rw [trace_opB0, Matrix.trace_add, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul,
    Matrix.trace_one] at h
  have hJ : (chartOnes K).trace = Fintype.card (Spectral.localSet K) := by
    simp [chartOnes, Matrix.trace]
  rw [hJ] at h
  have h4 := Spectral.four_mul_card_localSet hq
  have hpos : (0 : ℝ) < Fintype.card (Spectral.localSet K) := by
    rw [Fintype.card_coe]; exact_mod_cast (show 0 < (Spectral.localSet K).card by omega)
  have hq0 : (0 : ℝ) < Fintype.card K := by
    have : (13 : ℝ) ≤ Fintype.card K := by exact_mod_cast hq13
    linarith
  rw [normTrace, div_eq_iff hpos.ne']
  simp only [smul_eq_mul] at h
  field_simp
  field_simp at h
  linarith

end LowMoments

/-! ## Section 7: Row 10 low moments over `ZMod p` -/

section Row10LowMoments

open Rows6And8And10ChartBridge

/-- **Row 10, `k = 1`, unconditionally**: for every prime `p ≡ 1 (mod 4)`, `p ≥ 13`, the
uncompressed Row 10 forcing operator `Y = A + V D + D V` has
`|τ_D(M + Y) - M| ≤ 14 γ / √p` with `γ = row10Gam`. -/
theorem abs_normTrace_row10_forcing_shift_sub_le (M : ℝ) (p : ℕ) [Fact p.Prime]
    (hp : p % 4 = 1) (hp13 : 13 ≤ p) :
    |normTrace (M • (1 : ChartMat (ZMod p)) +
        Quartet.forcingY (ZMod p) row10B row10Lam row10Gam row10Eta) - M| ≤
      row10Gam * (14 / Real.sqrt p) := by
  have h := abs_normTrace_shift_forcingY_sub_le (K := ZMod p)
    (Row5SineDiagonalization.card_zmod_mod_four p hp) (by rw [ZMod.card]; exact hp13)
    row10B row10Lam row10Gam row10Eta M
  rwa [ZMod.card, abs_of_pos (by norm_num : (0 : ℝ) < row10Gam)] at h

end Row10LowMoments

/-! ## Section 8: the compressed first moment `τ_D(signOp) = O(1/√p)` -/

section CompressedTrace

variable {p : ℕ} [Fact p.Prime]

theorem permPGL_ne_one' {K : Type*} [Field K] {π : Equiv.Perm (Fin 3)} (hπ : π ≠ 1) :
    Quartet.permPGL (K := K) π ≠ 1 := by
  intro h
  apply hπ
  refine Equiv.ext fun i => Quartet.refMark_injective (K := K) ?_
  rw [← Quartet.pgl2Act_permPGL, h, Spectral.pgl2Act_one]
  rfl

/-- A nonidentity mark permutation fixes at most two points of `D`. -/
theorem trace_permMat_le_two {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    {π : Equiv.Perm (Fin 3)} (hπ : π ≠ 1) : (Quartet.permMat K π).trace ≤ 2 := by
  have htr : (Quartet.permMat K π).trace =
      ((Finset.univ.filter fun x : Spectral.localSet K =>
        Spectral.pgl2Act (Quartet.permPGL π) (some x.val) = some x.val).card : ℝ) := by
    simp only [Matrix.trace, Matrix.diag, Quartet.permMat, Matrix.of_apply, Finset.sum_boole]
  rw [htr]
  have hcard : (Finset.univ.filter fun x : Spectral.localSet K =>
        Spectral.pgl2Act (Quartet.permPGL π) (some x.val) = some x.val).card ≤
      (Finset.univ.filter fun u : Option K =>
        Spectral.pgl2Act (Quartet.permPGL π) u = u).card := by
    refine Finset.card_le_card_of_injOn (fun x : Spectral.localSet K => some x.val) ?_ ?_
    · intro x hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩
    · intro x _ y _ h
      exact Subtype.ext (Option.some_injective _ h)
  exact_mod_cast hcard.trans (Quartet.card_pgl2Act_fixedPoints_le_two (permPGL_ne_one' hπ))

/-- `|tr(R_π V)| ≤ 4` for `π ≠ 1`: only the at most two fixed points contribute, and
`|V| ≤ 2` (Hasse). -/
theorem abs_trace_permMat_mul_opV_le (hp : p % 4 = 1) {π : Equiv.Perm (Fin 3)} (hπ : π ≠ 1) :
    |(Quartet.permMat (ZMod p) π * Quartet.opV (ZMod p)).trace| ≤ 4 := by
  have hnn : ∀ x, 0 ≤ Quartet.permMat (ZMod p) π x x := fun x => by
    simp only [Quartet.permMat, Matrix.of_apply]; split_ifs <;> norm_num
  have h1 : |(Quartet.permMat (ZMod p) π * Quartet.opV (ZMod p)).trace| ≤
      ∑ x, Quartet.permMat (ZMod p) π x x * 2 := by
    rw [Quartet.opV, Matrix.trace]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
    rw [Matrix.diag, Matrix.mul_diagonal, abs_mul, abs_of_nonneg (hnn x)]
    exact mul_le_mul_of_nonneg_left (Arithmetic.legendre_hasse_bound hp x) (hnn x)
  have h2 : ∑ x, Quartet.permMat (ZMod p) π x x * 2 = 2 * (Quartet.permMat (ZMod p) π).trace := by
    rw [Matrix.trace, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by rw [Matrix.diag]; ring
  linarith [trace_permMat_le_two (K := ZMod p) hπ]

theorem abs_localX_apply_le (hp : p % 4 = 1) (x y : Spectral.localSet (ZMod p)) :
    |Spectral.localX (ZMod p) x y| ≤ 1 / Real.sqrt p := by
  have hq := Row5SineDiagonalization.card_zmod_mod_four p hp
  have h := Row5FiniteFieldChart.abs_sqChartU_le hq (Row5SineSpaceModel.inclLocalToSquare x)
    (Row5SineSpaceModel.inclLocalToSquare y)
  rw [ZMod.card] at h
  exact h

/-- The entry bound of the non-diagonal part `B_b + λ X + η (X V + V X)` of the forcing
operator. -/
def forcingEntryConst (b lam eta : ℝ) : ℝ := 3 / 2 * (|1 - b| + |b|) + |lam| + 4 * |eta|

theorem abs_forcingRest_apply_le (hp : p % 4 = 1) (b lam eta : ℝ)
    (x y : Spectral.localSet (ZMod p)) :
    |(Quartet.opBb (ZMod p) b + lam • Spectral.localX (ZMod p) + eta •
        (Spectral.localX (ZMod p) * Quartet.opV (ZMod p) +
          Quartet.opV (ZMod p) * Spectral.localX (ZMod p))) x y| ≤
      forcingEntryConst b lam eta / Real.sqrt p := by
  have hsp : 0 < Real.sqrt p := Real.sqrt_pos.mpr (by exact_mod_cast (Fact.out : p.Prime).pos)
  have hX := abs_localX_apply_le hp x y
  have h0 := QuartetUnconditionalMellin.abs_opB0_entry_le hp x y
  have h1 := QuartetUnconditionalMellin.abs_opB1_entry_le hp x y
  have hVx := Arithmetic.legendre_hasse_bound hp x
  have hVy := Arithmetic.legendre_hasse_bound hp y
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Quartet.opBb, Quartet.opV,
    Matrix.mul_diagonal, Matrix.diagonal_mul]
  have hXV : |Spectral.localX (ZMod p) x y * Quartet.vertexV (ZMod p) y| ≤ 2 / Real.sqrt p := by
    rw [abs_mul]
    calc _ ≤ 1 / Real.sqrt p * 2 := mul_le_mul hX hVy (abs_nonneg _) (by positivity)
      _ = 2 / Real.sqrt p := by ring
  have hVX : |Quartet.vertexV (ZMod p) x * Spectral.localX (ZMod p) x y| ≤ 2 / Real.sqrt p := by
    rw [abs_mul]
    calc _ ≤ 2 * (1 / Real.sqrt p) := mul_le_mul hVx hX (abs_nonneg _) (by norm_num)
      _ = 2 / Real.sqrt p := by ring
  have hB : |(1 - b) * Quartet.opB0 (ZMod p) x y + b * Quartet.opB1 (ZMod p) x y| ≤
      3 / 2 * (|1 - b| + |b|) / Real.sqrt p := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have e1 := mul_le_mul_of_nonneg_left h0 (abs_nonneg (1 - b))
    have e2 := mul_le_mul_of_nonneg_left h1 (abs_nonneg b)
    calc _ ≤ |1 - b| * (3 / (2 * Real.sqrt p)) + |b| * (3 / (2 * Real.sqrt p)) := add_le_add e1 e2
      _ = _ := by field_simp
  have hL : |lam * Spectral.localX (ZMod p) x y| ≤ |lam| / Real.sqrt p := by
    rw [abs_mul]
    calc _ ≤ |lam| * (1 / Real.sqrt p) := mul_le_mul_of_nonneg_left hX (abs_nonneg _)
      _ = _ := by ring
  have hE : |eta * (Spectral.localX (ZMod p) x y * Quartet.vertexV (ZMod p) y +
      Quartet.vertexV (ZMod p) x * Spectral.localX (ZMod p) x y)| ≤ 4 * |eta| / Real.sqrt p := by
    rw [abs_mul]
    calc _ ≤ |eta| * (2 / Real.sqrt p + 2 / Real.sqrt p) :=
          mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add hXV hVX)) (abs_nonneg _)
      _ = _ := by ring
  refine (abs_add_le _ _).trans ?_
  refine (add_le_add ((abs_add_le _ _).trans (add_le_add hB hL)) hE).trans (le_of_eq ?_)
  unfold forcingEntryConst
  ring

theorem two_mul_sqrt_le_sub_five {p : ℕ} (hp : 13 ≤ p) : 2 * Real.sqrt p ≤ (p : ℝ) - 5 := by
  have hp' : (13 : ℝ) ≤ p := by exact_mod_cast hp
  set s := Real.sqrt p
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hss : s * s = p := Real.mul_self_sqrt (by linarith)
  have h35 : 7 / 2 ≤ s := by nlinarith
  nlinarith [mul_nonneg hs0 (sub_nonneg.mpr h35)]

/-- **Unconditional compressed first moment.** For every prime `p ≡ 1 (mod 4)`, `p ≥ 13`, and all
parameters, `|τ_D(P Y P)| ≤ (forcingEntryConst + 11 |γ|) / √p`. The diagonal part `γ V` is
controlled through the two fixed points of each nonidentity mark permutation, the rest through
the Hasse entry bounds, and `τ_D(Y) = γ τ_D(V)`. -/
theorem abs_normTrace_signOp_le (b lam gam eta : ℝ) (hp : p % 4 = 1) (hp13 : 13 ≤ p) :
    |normTrace (Quartet.signOp b lam gam eta p)| ≤
      (forcingEntryConst b lam eta + 11 * |gam|) / Real.sqrt p := by
  have hq := Row5SineDiagonalization.card_zmod_mod_four p hp
  set P := Quartet.signProj (ZMod p)
  set Y := Quartet.forcingY (ZMod p) b lam gam eta
  set Dc : ℝ := ((Spectral.localSet (ZMod p)).card : ℝ)
  have h4 := Spectral.four_mul_card_localSet hq
  rw [ZMod.card] at h4
  have hD4 : 4 * Dc = (p : ℝ) - 5 := by
    have : 4 * (Spectral.localSet (ZMod p)).card + 5 = p := by omega
    have h' : ((4 * (Spectral.localSet (ZMod p)).card + 5 : ℕ) : ℝ) = p := by exact_mod_cast this
    push_cast at h'
    simp only [Dc]
    linarith
  have hp' : (13 : ℝ) ≤ p := by exact_mod_cast hp13
  have hDpos : 0 < Dc := by linarith
  have hsp : 0 < Real.sqrt p := Real.sqrt_pos.mpr (by linarith)
  have htr : (Quartet.signOp b lam gam eta p).trace = (P * Y).trace := by
    change (P * Y * P).trace = _
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, Quartet.signProj_mul_self hq]
  have hY : Y = (Quartet.opBb (ZMod p) b + lam • Spectral.localX (ZMod p) + eta •
      (Spectral.localX (ZMod p) * Quartet.opV (ZMod p) +
        Quartet.opV (ZMod p) * Spectral.localX (ZMod p))) + gam • Quartet.opV (ZMod p) := by
    simp only [Y, Quartet.forcingY]; abel
  set ε : ℝ := (forcingEntryConst b lam eta + 8 * |gam|) / Real.sqrt p
  have hfix : 4 / Dc ≤ 8 / Real.sqrt p := by
    rw [div_le_div_iff₀ hDpos hsp]
    linarith [two_mul_sqrt_le_sub_five hp13]
  have herr := signProj_trace_error Y (ε := ε) fun π hπ => by
    rw [hY, Matrix.mul_add, Matrix.trace_add, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
      add_div, mul_div_assoc]
    have hW := QuartetUnconditionalMellin.abs_trace_permMat_mul_le_of_entry_le hq π
      (abs_forcingRest_apply_le hp b lam eta)
    have hV := abs_trace_permMat_mul_opV_le hp hπ
    refine (abs_add_le _ _).trans ?_
    rw [abs_div, abs_of_pos hDpos, abs_mul, abs_div, abs_of_pos hDpos]
    have e1 : |(Quartet.permMat (ZMod p) π * (Quartet.opBb (ZMod p) b +
        lam • Spectral.localX (ZMod p) + eta • (Spectral.localX (ZMod p) * Quartet.opV (ZMod p) +
          Quartet.opV (ZMod p) * Spectral.localX (ZMod p)))).trace| / Dc ≤
        forcingEntryConst b lam eta / Real.sqrt p := by
      rw [div_le_iff₀ hDpos]; linarith
    have e2 : |gam| * (|(Quartet.permMat (ZMod p) π * Quartet.opV (ZMod p)).trace| / Dc) ≤
        |gam| * (8 / Real.sqrt p) := by
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      exact (div_le_div_of_nonneg_right hV hDpos.le).trans hfix
    calc _ ≤ forcingEntryConst b lam eta / Real.sqrt p + |gam| * (8 / Real.sqrt p) :=
          add_le_add e1 e2
      _ = ε := by simp only [ε]; ring
  have hYtr : Y.trace / Dc = gam * normTrace (Quartet.opV (ZMod p)) := by
    rw [← normTrace_forcingY hq b lam gam eta, normTrace, Fintype.card_coe]
  have hV := abs_normTrace_opV_le (K := ZMod p) hq (by rw [ZMod.card]; exact hp13)
  rw [ZMod.card] at hV
  have hnt : normTrace (Quartet.signOp b lam gam eta p) = (P * Y).trace / Dc := by
    rw [normTrace, Fintype.card_coe, htr]
  rw [hnt]
  rw [hYtr] at herr
  have hmain := abs_sub_abs_le_abs_sub ((P * Y).trace / Dc) (1 / 6 * (gam * normTrace
    (Quartet.opV (ZMod p))))
  have hsmall : |1 / 6 * (gam * normTrace (Quartet.opV (ZMod p)))| ≤
      3 * |gam| / Real.sqrt p := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 6)]
    have := mul_le_mul_of_nonneg_left hV (abs_nonneg gam)
    calc _ ≤ 1 / 6 * (|gam| * (14 / Real.sqrt p)) :=
          mul_le_mul_of_nonneg_left this (by norm_num)
      _ = 7 / 3 * |gam| / Real.sqrt p := by ring
      _ ≤ 3 * |gam| / Real.sqrt p :=
          div_le_div_of_nonneg_right (by nlinarith [abs_nonneg gam]) hsp.le
  have hε0 : 0 ≤ ε := by
    have : 0 ≤ forcingEntryConst b lam eta := by unfold forcingEntryConst; positivity
    positivity
  have hfinal : (forcingEntryConst b lam eta + 11 * |gam|) / Real.sqrt p =
      ε + 3 * |gam| / Real.sqrt p := by simp only [ε]; ring
  rw [hfinal]
  linarith

open Rows6And8And10ChartBridge in
/-- **Row 10, compressed `k = 1`, unconditionally**: `|τ_D(row10SignOp)| ≤ 2.021 / √p` for every
prime `p ≡ 1 (mod 4)`, `p ≥ 13` (the constant `forcingEntryConst + 11 γ` is `2.02096…`). -/
theorem abs_normTrace_row10SignOp_le (hp : p % 4 = 1) (hp13 : 13 ≤ p) :
    |normTrace (row10SignOp p)| ≤ 2021 / 1000 / Real.sqrt p := by
  refine (abs_normTrace_signOp_le _ _ _ _ hp hp13).trans
    (div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _))
  norm_num [forcingEntryConst, abs_of_pos, abs_of_neg]

end CompressedTrace

end Paley.FreeProb.Row10AndRow7OpenWordBridge
