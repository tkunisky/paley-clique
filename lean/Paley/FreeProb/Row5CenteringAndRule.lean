/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.FreeProb.Row5ModelRealization
public import Paley.FreeProb.Row5TrueSymbolicBridge
public import Paley.FreeProb.Row5DetAndAltOpenPaths
import Mathlib.Tactic

/-!
# Row 5 from `lem:marginal`, `lem:rule` and `lem:center`

for the Row 5 amalgamated model (the manuscript lines 1215–1335).
It joins `Row5ModelRealization` (every model hypothesis discharged in the concrete amalgamated
free product), `Row5TrueSymbolicBridge` (the exact finite-field realization
`primeRow5TrueRealization` and the marginals from `lem:marginal`) and `Row5DetAndAltOpenPaths`
(full-torus open-path lifts and the `thm:open` trace bridge).

* Section 1 (`Absorb`): the error `row5Err p j C₀ = p^{-1/2} exp(C₀ (1 + j))` of `hmarg_alt`, its
 monotonicity, and the absorption `C B^n / √p ≤ row5Err` for `n ≤ (2 j + 1) D₁` (`pow_absorb`).
* Section 2 (`BaseMellin`): from `Mellin.MellinMarginalStmt` alone, every base marginal and every
 Mellin generator marginal `|τ_p(T_j(s_p) Φ_{a,b}) - τ(E_s(T_j Φ_{a,b}))| ≤ C 4^{j + a + b} / √p`,
 including `(a, b) = (0, 0)`, and their `hmarg_alt` forms.
* Section 3 (`DetRule`): `DetWordRuleStmt`, the trace form of `lem:rule` for words containing
 `P`; the `P`-free words follow from `lem:marginal`, giving all deterministic marginals
 (`abs_det_sub_le_of_marginal_rule`). Unconditional checks at `P` and `P T₂(s) P`
 (`abs_det_sub_le_P`, `abs_det_sub_le_PT2P`).
* Section 4 (`Center`): centered degenerate letters (`P`-free deterministic words and
 `T_j Φ_{0,0}`) vanish exactly, so `lem:center` is needed only for nondegenerate letters
 (`CenteredAltWordStmt`). Its open-path form `CenteredOpenPathLiftStmt` (lift into
 `AdmissibleOpenPath`s with weight `C₁^n`, complexity `C₂ n`, trace remainder `C₃ C₁^n / √p`)
 implies it under `thm:open` (`centeredAltWordStmt_of_openPathLift`).
* Section 5 (`Row5`): `paleyCliqueConst_lt_c68634297_of_marginal_rule_center` and
 `paleyCliqueConst_lt_c68634297_of_arithmetic`: Row 5 (`0.68634297`) from
 `MellinMarginalStmt`, `OpenWordCancellationStmt`, `DetWordRuleStmt` and
 `CenteredOpenPathLiftStmt`, with no free-probability or model hypothesis left.

What is not proved here. `DetWordRuleStmt` (`lem:rule`) and `CenteredOpenPathLiftStmt` (the
appendix reduction of `lem:center` to admissible open paths) remain hypotheses. Two points make
the exact lift delicate. First, `detInnerExp` is defined from the quartet tree model (twelve pair
choices per `P` and a spine coefficient), so identifying `evalLin T (detExpOfInner detInnerExp w)`
with the finite-field sum of retained terms `g ∈ {1, j}` without `d₁` masks is a combinatorial
identity that has not been formalized. Second, `confTorusOp` is the compression of `projU` to
`Kˣ`, so `U² = 1` holds only up to the punctures `0, ∞`, and the centered word is a sum of
non-retained paths only up to such terms; this is why the lift statement carries a trace
remainder. `Spectral.NecklaceEstimateHyp` is not used: it controls products of quadratic
characters on the local set, not the sheaf-rank induction behind `lem:rule`.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

noncomputable section

namespace Paley.FreeProb.Row5CenteringAndRule

open Paley.Tree Paley.Tree.Realization Paley.FreeProb Paley.FreeProb.Row5SineSpaceModel
open Paley.FreeProb.AmalgamatedCentering Paley.FreeProb.Row5SineDiagonalization
open Paley.FreeProb.Row5FiniteFieldChart Paley.FreeProb.Row5TrueSymbolicBridge
open Paley.FreeProb.Row5DetAndAltOpenPaths Paley.Arithmetic.AppendixAAdmissible

/-! ## Section 1: the error format and exponential absorption -/

section Absorb

/-- The error `p^{-1/2} exp(C₀ (1 + j)^1)` of `hmarg_alt` with exponent `A₀ = 1`. -/
def row5Err (p j : ℕ) (C₀ : ℝ) : ℝ :=
  (p : ℝ) ^ (-(1 / 2 : ℝ)) * Real.exp (C₀ * (1 + (j : ℝ)) ^ (1 : ℝ))

theorem row5Err_mono (p j : ℕ) {C₀ C₀' : ℝ} (h : C₀ ≤ C₀') : row5Err p j C₀ ≤ row5Err p j C₀' := by
  unfold row5Err
  have hx : (0 : ℝ) ≤ (1 + (j : ℝ)) ^ (1 : ℝ) := by positivity
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right h hx))
    (by positivity)

theorem row5Err_nonneg (p j : ℕ) (C₀ : ℝ) : 0 ≤ row5Err p j C₀ := by
  unfold row5Err
  positivity

/-- Absorption: `C B^n / √p ≤ p^{-1/2} exp(C₀ (1 + j))` for `n ≤ (2 j + 1) D₁`, with
`C₀ = C + 2 D₁ log B + 1`. -/
theorem pow_absorb (C B : ℝ) (hC : 0 ≤ C) (hB : 1 ≤ B) (D₁ p j n : ℕ)
    (hn : n ≤ (2 * j + 1) * D₁) :
    C * B ^ n / Real.sqrt p ≤ row5Err p j (C + 2 * D₁ * Real.log B + 1) := by
  rw [row5Err, rpow_neg_half_mul_exp]
  have hx : (1 : ℝ) ≤ 1 + j := by linarith [(j.cast_nonneg : (0 : ℝ) ≤ j)]
  have hlog := Real.log_nonneg hB
  refine div_le_div_of_nonneg_right ((mul_pow_le_exp hC hB hx (dmax_le j D₁ n hn)).trans ?_)
    (Real.sqrt_nonneg _)
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) (by linarith))

theorem absorb_const_pos (C B : ℝ) (hC : 0 ≤ C) (hB : 1 ≤ B) (D₁ : ℕ) :
    0 < C + 2 * D₁ * Real.log B + 1 := by
  have h := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) D₁.cast_nonneg)
    (Real.log_nonneg hB)
  linarith

theorem one_add_le_four_pow (n : ℕ) : (1 + (n : ℝ)) ≤ 4 ^ n := by
  have h : ((n + 1 : ℕ) : ℝ) ≤ ((2 ^ n : ℕ) : ℝ) := by exact_mod_cast nat_succ_le_two_pow n
  have h2 : (2 : ℝ) ^ n ≤ 4 ^ n := pow_le_pow_left₀ (by norm_num) (by norm_num) n
  push_cast at h
  linarith

theorem succ_sq_le_four_pow (n : ℕ) : ((n : ℝ) + 1) ^ 2 ≤ 4 ^ n := by
  exact_mod_cast nat_succ_sq_le_four_pow n

/-- The degree polynomial of `lem:marginal` is at most `3 · 4^{j + a + b}`. -/
theorem melPoly_le (j a b : ℕ) :
    1 + (j : ℝ) + (a : ℝ) * (a + 2) + (b : ℝ) * (b + 2) ≤ 3 * 4 ^ (j + a + b) := by
  have h1 := one_add_le_four_pow j
  have h2 := succ_sq_le_four_pow a
  have h3 := succ_sq_le_four_pow b
  have hj : (4 : ℝ) ^ j ≤ 4 ^ (j + a + b) := pow_le_pow_right₀ (by norm_num) (by omega)
  have ha : (4 : ℝ) ^ a ≤ 4 ^ (j + a + b) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hb : (4 : ℝ) ^ b ≤ 4 ^ (j + a + b) := pow_le_pow_right₀ (by norm_num) (by omega)
  have ea : (a : ℝ) * (a + 2) = ((a : ℝ) + 1) ^ 2 - 1 := by ring
  have eb : (b : ℝ) * (b + 2) = ((b : ℝ) + 1) ^ 2 - 1 := by ring
  rw [ea, eb]
  linarith

end Absorb

/-! ## Section 2: base and Mellin marginals from `lem:marginal` alone -/

section BaseMellin

/-- Base marginals: `|τ_p(T_k(s_p)) - τ(T_k)| ≤ C 4^k / √p`, from `lem:marginal`. -/
theorem abs_base_sub_le_of_marginal (hmarg : Paley.Mellin.MellinMarginalStmt) :
    ∃ C : ℝ, 0 < C ∧ ∀ (p : ℕ) [Fact p.Prime] (hp : p % 4 = 1), 13 ≤ p → ∀ k : ℕ,
      |sineCornerTrace p hp ((primeRow5TrueRealization p hp).evalB k) - quartetTau (chebT k)| ≤
        C * 4 ^ k / Real.sqrt p := by
  obtain ⟨C, hC, hall⟩ := abs_sineCornerTrace_evalB_sub_le_of_marginal hmarg
  refine ⟨C, hC, fun p _ hp hp13 k => (hall p hp hp13 k).trans ?_⟩
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (one_add_le_four_pow k) hC.le)
    (Real.sqrt_nonneg _)

/-- Mellin generator marginals against the exact rule `melWordExp`:
`|τ_p(T_j(s_p) Φ_{a,b}) - τ(E_s(T_j Φ_{a,b}))| ≤ C 4^{j + a + b} / √p`, from `lem:marginal`. -/
theorem abs_mel_sub_le_of_marginal (hmarg : Paley.Mellin.MellinMarginalStmt) :
    ∃ C : ℝ, 0 < C ∧ ∀ (p : ℕ) [Fact p.Prime] (hp : p % 4 = 1), 13 ≤ p → ∀ g : MelWord,
      |sineCornerTrace p hp ((primeRow5TrueRealization p hp).evalG .mel g) -
        quartetTau (evalLin chebT (melWordExp g))| ≤ C * 4 ^ g.deg / Real.sqrt p := by
  obtain ⟨Cb, hCb, hb⟩ := abs_base_sub_le_of_marginal hmarg
  obtain ⟨Cm, hCm, hm⟩ := abs_sineCornerTrace_mel_le_of_marginal hmarg
  refine ⟨Cb + 3 * Cm, by positivity, fun p _ hp hp13 g => ?_⟩
  obtain ⟨j, a, b⟩ := g
  have hsq : 0 ≤ Real.sqrt (p : ℝ) := Real.sqrt_nonneg _
  have h4 : (0 : ℝ) ≤ 4 ^ (j + a + b) := by positivity
  by_cases h0 : a = 0 ∧ b = 0
  · obtain ⟨rfl, rfl⟩ := h0
    have hexp : melWordExp (j, (0, 0)) = [(1, j)] := by simp [melWordExp]
    have hev : (primeRow5TrueRealization p hp).evalG .mel (j, (0, 0)) =
        (primeRow5TrueRealization p hp).evalB j := by
      rw [primeRow5TrueRealization_evalG_mel, primeRow5TrueRealization_evalB]
      simp only [sineCornerPhi_zero_zero, mul_one]
    rw [hexp, hev]
    simp only [evalLin_cons, evalLin_nil, one_smul, add_zero]
    refine (hb p hp hp13 j).trans (div_le_div_of_nonneg_right ?_ hsq)
    simp only [MelWord.deg, add_zero]
    nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 4) j]
  · have hexp : melWordExp (j, (a, b)) = [] := by
      simp only [melWordExp]
      exact ite_eq_right h0
    rw [hexp, evalLin_nil, map_zero, sub_zero]
    have hg : (j, (a, b)).1 ≠ 0 ∨ (j, (a, b)).2.1 ≠ 0 ∨ (j, (a, b)).2.2 ≠ 0 := by
      simp only
      tauto
    refine (hm p hp _ hg).trans (div_le_div_of_nonneg_right ?_ hsq)
    have hpoly := melPoly_le j a b
    simp only [MelWord.deg]
    nlinarith

/-- Base marginals in the `hmarg_alt` format. -/
theorem base_row5Err_of_marginal (hmarg : Paley.Mellin.MellinMarginalStmt) (D₁ : ℕ) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ (p : ℕ) [Fact p.Prime] (hp : p % 4 = 1), 13 ≤ p → ∀ j k : ℕ,
      k ≤ (2 * j + 1) * D₁ →
      |sineCornerTrace p hp ((primeRow5TrueRealization p hp).evalB k) - quartetTau (chebT k)| ≤
        row5Err p j C₀ := by
  obtain ⟨C, hC, hall⟩ := abs_base_sub_le_of_marginal hmarg
  exact ⟨_, absorb_const_pos C 4 hC.le (by norm_num) D₁, fun p _ hp hp13 j k hk =>
    (hall p hp hp13 k).trans (pow_absorb C 4 hC.le (by norm_num) D₁ p j k hk)⟩

/-- Mellin generator marginals in the `hmarg_alt` format. -/
theorem mel_row5Err_of_marginal (hmarg : Paley.Mellin.MellinMarginalStmt) (D₁ : ℕ) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ (p : ℕ) [Fact p.Prime] (hp : p % 4 = 1), 13 ≤ p → ∀ (j : ℕ)
      (g : MelWord), g.deg ≤ (2 * j + 1) * D₁ →
      |sineCornerTrace p hp ((primeRow5TrueRealization p hp).evalG .mel g) -
        quartetTau (evalLin chebT (melWordExp g))| ≤ row5Err p j C₀ := by
  obtain ⟨C, hC, hall⟩ := abs_mel_sub_le_of_marginal hmarg
  exact ⟨_, absorb_const_pos C 4 hC.le (by norm_num) D₁, fun p _ hp hp13 j g hg =>
    (hall p hp hp13 g).trans (pow_absorb C 4 hC.le (by norm_num) D₁ p j _ hg)⟩

end BaseMellin

/-! ## Section 3: the deterministic side and `lem:rule` -/

section DetRule

/-- **`lem:rule` in trace form** (`paper.tex:1229–1241`), the residual deterministic statement.
For every deterministic word `w = T_{j₀}(s) P T_{j₁}(s) ⋯ P T_{j_k}(s)` with at least one `P`,
the sine-corner trace of `w(P_p, s_p)` is within `C C_Q^{deg w} / √p` of the trace of the
polynomial `E_s w = detExpOfInner detInnerExp w` of the spine rule. The paper proves the
entrywise version (`O(C^{|w|} / √q)` for every entry in the sine basis) by the rank induction of
the weak-convergence section and `lem:curve`; it is not a consequence of `thm:neck` and
`lem:marginal` alone, because the discarded terms are pairings of sheaves whose input rank grows
with the word, and it is not derived here. `P`-free words are excluded: their bound is
`lem:marginal` (`abs_det_sub_le_of_marginal_rule`). -/
def DetWordRuleStmt : Prop :=
  ∃ C C_Q : ℝ, 0 < C ∧ 1 ≤ C_Q ∧ ∀ (p : ℕ) [Fact p.Prime] (hp : p % 4 = 1), 13 ≤ p →
    ∀ w : DetWord, w.2 ≠ [] →
      |sineCornerTrace p hp ((primeRow5TrueRealization p hp).evalG .det w) -
        quartetTau (evalLin chebT (detExpOfInner detInnerExp w))| ≤
        C * C_Q ^ w.deg / Real.sqrt p

theorem detExpOfInner_pFree (innerExp : List ℕ → List (ℝ × ℕ)) (j : ℕ) :
    detExpOfInner innerExp (j, []) = [(1, j)] := by
  simp [detExpOfInner, splitInitLast]

theorem primeRow5TrueRealization_evalG_det_pFree (p : ℕ) [Fact p.Prime] (hp : p % 4 = 1)
    (j : ℕ) :
    (primeRow5TrueRealization p hp).evalG .det (j, []) =
      (primeRow5TrueRealization p hp).evalB j := by
  rw [primeRow5TrueRealization_evalG_det, primeRow5TrueRealization_evalB]
  simp [evalDetWord, evalDetTail]

/-- All deterministic marginals from `lem:marginal` (for `P`-free words) and `lem:rule`. -/
theorem abs_det_sub_le_of_marginal_rule (hmarg : Paley.Mellin.MellinMarginalStmt)
    (hrule : DetWordRuleStmt) :
    ∃ C C_Q : ℝ, 0 < C ∧ 1 ≤ C_Q ∧ ∀ (p : ℕ) [Fact p.Prime] (hp : p % 4 = 1), 13 ≤ p →
      ∀ w : DetWord,
        |sineCornerTrace p hp ((primeRow5TrueRealization p hp).evalG .det w) -
          quartetTau (evalLin chebT (detExpOfInner detInnerExp w))| ≤
          C * C_Q ^ w.deg / Real.sqrt p := by
  obtain ⟨Cb, hCb, hb⟩ := abs_base_sub_le_of_marginal hmarg
  obtain ⟨Cr, C_Q, hCr, hCQ, hr⟩ := hrule
  refine ⟨Cb + Cr, max C_Q 4, by positivity, hCQ.trans (le_max_left _ _),
    fun p _ hp hp13 w => ?_⟩
  have hsq : 0 ≤ Real.sqrt (p : ℝ) := Real.sqrt_nonneg _
  have hM : (1 : ℝ) ≤ max C_Q 4 := hCQ.trans (le_max_left _ _)
  have hMpos : (0 : ℝ) ≤ max C_Q 4 ^ w.deg := pow_nonneg (by linarith) _
  obtain ⟨j, l⟩ := w
  by_cases hl : l = []
  · subst hl
    rw [detExpOfInner_pFree, primeRow5TrueRealization_evalG_det_pFree]
    simp only [evalLin_cons, evalLin_nil, one_smul, add_zero]
    refine (hb p hp hp13 j).trans (div_le_div_of_nonneg_right ?_ hsq)
    have h4 : (4 : ℝ) ^ j ≤ max C_Q 4 ^ j :=
      pow_le_pow_left₀ (by norm_num) (le_max_right _ _) j
    have hdeg : DetWord.deg (j, []) = j := by simp [DetWord.deg]
    rw [hdeg]
    have h4' : (0 : ℝ) ≤ 4 ^ j := by positivity
    nlinarith
  · refine (hr p hp hp13 (j, l) hl).trans (div_le_div_of_nonneg_right ?_ hsq)
    have h1 : C_Q ^ DetWord.deg (j, l) ≤ max C_Q 4 ^ DetWord.deg (j, l) :=
      pow_le_pow_left₀ (by linarith) (le_max_left _ _) _
    have h2 : (0 : ℝ) ≤ C_Q ^ DetWord.deg (j, l) := pow_nonneg (by linarith) _
    nlinarith

/-- Deterministic generator marginals in the `hmarg_alt` format. -/
theorem det_row5Err_of_marginal_rule (hmarg : Paley.Mellin.MellinMarginalStmt)
    (hrule : DetWordRuleStmt) (D₁ : ℕ) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ (p : ℕ) [Fact p.Prime] (hp : p % 4 = 1), 13 ≤ p → ∀ (j : ℕ)
      (w : DetWord), w.deg ≤ (2 * j + 1) * D₁ →
      |sineCornerTrace p hp ((primeRow5TrueRealization p hp).evalG .det w) -
        quartetTau (evalLin chebT (detExpOfInner detInnerExp w))| ≤ row5Err p j C₀ := by
  obtain ⟨C, C_Q, hC, hCQ, hall⟩ := abs_det_sub_le_of_marginal_rule hmarg hrule
  exact ⟨_, absorb_const_pos C C_Q hC.le hCQ D₁, fun p _ hp hp13 j w hw =>
    (hall p hp hp13 w).trans (pow_absorb C C_Q hC.le hCQ D₁ p j _ hw)⟩

/-- Unconditional check of `lem:rule` on `P T₂(s) P`: the spine rule gives `τ(E_s(P T₂ P)) = 0`
and the finite-field trace is within `14 / (3 √p)` of it. -/
theorem abs_det_sub_le_PT2P (p : ℕ) [Fact p.Prime] (hp : p % 4 = 1) (hp13 : 13 ≤ p) :
    |sineCornerTrace p hp ((primeRow5TrueRealization p hp).evalG .det detWordPT2P) -
      quartetTau (evalLin chebT (detExpOfInner detInnerExp detWordPT2P))| ≤
      14 / (3 * Real.sqrt (p : ℝ)) := by
  rw [primeRow5TrueRealization_PT2P_eq, ← quartetSymE_evalDetWord_eq_detExpOfInner,
    evalDetWord_quartetSym_PT2P, quartetSymPT2P, ← chebT_two]
  exact abs_sineCornerTrace_P_chebT_two_P_sub_le hp hp13

/-- Unconditional check of `lem:rule` on `P`: `τ(E_s P) = 1/6` and the finite-field trace is
within `5 / (3 |D_p|)` of it. -/
theorem abs_det_sub_le_P (p : ℕ) [Fact p.Prime] (hp : p % 4 = 1) (hp13 : 13 ≤ p) :
    |sineCornerTrace p hp ((primeRow5TrueRealization p hp).evalG .det detWordP) -
      quartetTau (evalLin chebT (detExpOfInner detInnerExp detWordP))| ≤
      5 / (3 * ((Spectral.localSet (ZMod p)).card : ℝ)) := by
  have hP : quartetSymModel.projection =
      quartetSymModel.projection * baseEmbed quartetSymModel (chebT 0) *
        quartetSymModel.projection := by
    rw [← evalChebT_baseEmbed_quartetSym 0, evalChebT_zero, mul_one]
    exact (Subtype.ext quartetSymModel.proj).symm
  rw [primeRow5TrueRealization_P, ← quartetSymE_evalDetWord_eq_detExpOfInner,
    evalDetWord_quartetSym_P, hP, quartetTau_quartetSymE_P_chebT_P, ite_eq_left (rfl : 0 = 0)]
  exact abs_sineCornerTrace_signProj_sub_le hp hp13

end DetRule

/-! ## Section 4: centered alternating words and `lem:center` -/

section Center

/-- A letter whose centering is not identically zero: a deterministic word containing `P`, or a
Mellin word `T_j Φ_{a,b}` with `a + b > 0`. -/
def NondegLetter (x : Sigma row5TrueSymbolicSystem.Gen) : Prop :=
  match x with
  | ⟨.det, w⟩ => (w : DetWord).2 ≠ []
  | ⟨.mel, g⟩ => (g : MelWord).2.1 ≠ 0 ∨ (g : MelWord).2.2 ≠ 0

/-- Exact vanishing of degenerate centered letters: a `P`-free deterministic word `T_j(s)` and a
Mellin word `T_j(s) Φ_{0,0}` both equal their conditional expectation `T_j(s)`. -/
theorem evalCentered_eq_zero_of_not_nondeg (p : ℕ) [Fact p.Prime] (hp : p % 4 = 1)
    (x : Sigma row5TrueSymbolicSystem.Gen) (hx : ¬ NondegLetter x) :
    evalCentered (primeRow5TrueRealization p hp) x.1 x.2 = 0 := by
  obtain ⟨s, g⟩ := x
  cases s with
  | det =>
    obtain ⟨j, l⟩ := g
    have hl : l = [] := by
      by_contra h
      exact hx h
    subst hl
    rw [evalCentered, evalExp, primeRow5TrueRealization_evalG_det_pFree]
    change _ - evalLin _ (detExpOfInner detInnerExp (j, [])) = 0
    rw [detExpOfInner_pFree]
    simp
  | mel =>
    obtain ⟨j, a, b⟩ := g
    have hab : a = 0 ∧ b = 0 := by
      by_contra h
      apply hx
      change a ≠ 0 ∨ b ≠ 0
      omega
    obtain ⟨rfl, rfl⟩ := hab
    rw [evalCentered, evalExp, primeRow5TrueRealization_evalG_mel]
    change _ - evalLin _ (melWordExp (j, (0, 0))) = 0
    simp [melWordExp, sineCornerPhi_zero_zero, primeRow5TrueRealization_evalB]

theorem evalCenteredWord_eq_zero_of_mem {S : SymbolicAmalgSystem} {A : Type*} [Ring A]
    [Algebra ℝ A] (R : Realization S A) {x : Sigma S.Gen} :
    ∀ {u : List (Sigma S.Gen)}, x ∈ u → evalCentered R x.1 x.2 = 0 →
      evalCenteredWord R u = 0
  | [], hx, _ => absurd hx List.not_mem_nil
  | ⟨s, g⟩ :: u, hx, h0 => by
    change evalCentered R s g * evalCenteredWord R u = 0
    rcases List.mem_cons.mp hx with rfl | hx'
    · rw [h0, zero_mul]
    · rw [evalCenteredWord_eq_zero_of_mem R hx' h0, mul_zero]

/-- **`lem:center`** (`paper.tex:1317–1321`), the residual alternating-word statement: every
cyclically alternating product of centered nondegenerate letters has sine-corner trace at most
`C C_Q^{L} / √p`, where `L` is the number of letters plus the total degree. -/
def CenteredAltWordStmt : Prop :=
  ∃ C C_Q : ℝ, 0 < C ∧ 1 ≤ C_Q ∧ ∀ (p : ℕ) [Fact p.Prime] (hp : p % 4 = 1), 13 ≤ p →
    ∀ u : List (Sigma row5TrueSymbolicSystem.Gen), IsCyclicallyAlternating u →
      (∀ x ∈ u, NondegLetter x) →
      |sineCornerTrace p hp (evalCenteredWord (primeRow5TrueRealization p hp) u)| ≤
        C * C_Q ^ (u.length + totalDeg row5TrueSymbolicSystem u) / Real.sqrt p

/-- `lem:center` for all cyclically alternating words: a word with a degenerate letter is
exactly `0`. -/
theorem abs_trace_centeredWord_le (hcenter : CenteredAltWordStmt) :
    ∃ C C_Q : ℝ, 0 < C ∧ 1 ≤ C_Q ∧ ∀ (p : ℕ) [Fact p.Prime] (hp : p % 4 = 1), 13 ≤ p →
      ∀ u : List (Sigma row5TrueSymbolicSystem.Gen), IsCyclicallyAlternating u →
        |sineCornerTrace p hp (evalCenteredWord (primeRow5TrueRealization p hp) u)| ≤
          C * C_Q ^ (u.length + totalDeg row5TrueSymbolicSystem u) / Real.sqrt p := by
  obtain ⟨C, C_Q, hC, hCQ, hall⟩ := hcenter
  refine ⟨C, C_Q, hC, hCQ, fun p _ hp hp13 u hu => ?_⟩
  by_cases hnd : ∀ x ∈ u, NondegLetter x
  · exact hall p hp hp13 u hu hnd
  · push Not at hnd
    obtain ⟨x, hx, hxd⟩ := hnd
    rw [evalCenteredWord_eq_zero_of_mem _ hx (evalCentered_eq_zero_of_not_nondeg p hp x hxd),
      map_zero, abs_zero]
    have : (0 : ℝ) ≤ C_Q ^ (u.length + totalDeg row5TrueSymbolicSystem u) :=
      pow_nonneg (by linarith) _
    positivity

/-- Centered alternating words in the `hmarg_alt` format. -/
theorem alt_row5Err_of_center (hcenter : CenteredAltWordStmt) (D₁ : ℕ) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ (p : ℕ) [Fact p.Prime] (hp : p % 4 = 1), 13 ≤ p → ∀ (j : ℕ)
      (u : List (Sigma row5TrueSymbolicSystem.Gen)), IsCyclicallyAlternating u →
      u.length ≤ 2 * j + 1 →
      totalDeg row5TrueSymbolicSystem u ≤ (2 * j + 1) * D₁ →
      |sineCornerTrace p hp (evalCenteredWord (primeRow5TrueRealization p hp) u)| ≤
        row5Err p j C₀ := by
  obtain ⟨C, C_Q, hC, hCQ, hall⟩ := abs_trace_centeredWord_le hcenter
  refine ⟨_, absorb_const_pos C C_Q hC.le hCQ (D₁ + 1), fun p _ hp hp13 j u hu hlen hdeg => ?_⟩
  refine (hall p hp hp13 u hu).trans (pow_absorb C C_Q hC.le hCQ (D₁ + 1) p j _ ?_)
  rw [mul_add, mul_one]
  omega

/-- **The open-path form of `lem:center`** (Appendix `app:arithmetic`): every cyclically
alternating product of centered nondegenerate letters, zero-extended to the full torus `Kˣ`, is
a combination `L` of admissible open paths (`AdmissibleOpenPath`, so every gap between two Mellin
insertions leaves the pair stabilizer, `isOutsidePairStabGap`) with `l¹` weight `≤ C₁^n` and
complexity `≤ C₂ n`, `n` = letters + total degree, up to a trace remainder
`≤ C₃ C₁^n / √p`. The remainder is allowed because the conference step `confTorusOp` is the
compression of `projU` to `Kˣ`, so the reduction `U² = 1` used by `lem:rule` holds only up to
the two punctures `0, ∞`; an exact lift (`BLift`) is the special case `C₃ = 0`
(`exists_lift_of_bLift`). -/
def CenteredOpenPathLiftStmt : Prop :=
  ∃ C₁ C₃ : ℝ, 1 ≤ C₁ ∧ 0 ≤ C₃ ∧ ∃ C₂ : ℕ, ∀ (p : ℕ) [Fact p.Prime] (hp : p % 4 = 1), 13 ≤ p →
    ∀ u : List (Sigma row5TrueSymbolicSystem.Gen), IsCyclicallyAlternating u →
      (∀ x ∈ u, NondegLetter x) →
      ∃ L : OpenCombo,
        ComboBound AdmissibleOpenPath L (C₁ ^ (u.length + totalDeg row5TrueSymbolicSystem u))
          (C₂ * (u.length + totalDeg row5TrueSymbolicSystem u)) ∧
        |sineCornerTrace p hp (evalCenteredWord (primeRow5TrueRealization p hp) u) -
          torusFactor p * evalLin (openPathNormTrace (ZMod p) (card_zmod_mod_four p hp)) L| ≤
          C₃ * C₁ ^ (u.length + totalDeg row5TrueSymbolicSystem u) / Real.sqrt p

/-- An exact admissible lift gives the data of `CenteredOpenPathLiftStmt` with zero remainder. -/
theorem exists_lift_of_bLift (p : ℕ) [Fact p.Prime] (hp : p % 4 = 1) (M : PrimeSineCorner p hp)
    (W : ℝ) (Lc : ℕ) (h : BLift (card_zmod_mod_four p hp) AdmissibleOpenPath M.val W Lc) :
    ∃ L : OpenCombo, ComboBound AdmissibleOpenPath L W Lc ∧
      sineCornerTrace p hp M =
        torusFactor p * evalLin (openPathNormTrace (ZMod p) (card_zmod_mod_four p hp)) L := by
  obtain ⟨L, hL, hB⟩ := h
  exact ⟨L, hB, sineCornerTrace_eq_evalLin hp M L hL⟩

theorem lift_numerator_le (C C₃ C₁ C_Q : ℝ) (hC₃ : 0 ≤ C₃) (hC₁ : 1 ≤ C₁)
    (hCQ : 1 ≤ C_Q) (C₂ n : ℕ) :
    C₃ * C₁ ^ n + 6 * (C₁ ^ n * (C * C_Q ^ (C₂ * n))) ≤ (C₃ + 6 * C) * (C₁ * C_Q ^ C₂) ^ n := by
  rw [mul_pow, ← pow_mul]
  have hX : 1 ≤ C_Q ^ (C₂ * n) := one_le_pow₀ hCQ
  have hY : 0 ≤ C₁ ^ n := pow_nonneg (by linarith) _
  nlinarith [mul_nonneg hC₃ hY]

/-- **`thm:open` closes `lem:center`**: the open-path form of `lem:center` and
`Rows6To23.OpenWordCancellationStmt` give `CenteredAltWordStmt`. -/
theorem centeredAltWordStmt_of_openPathLift (hopen : Rows6To23.OpenWordCancellationStmt)
    (hlift : CenteredOpenPathLiftStmt) : CenteredAltWordStmt := by
  obtain ⟨C, C_Q, hC, hCQ, hall⟩ := hopen
  obtain ⟨C₁, C₃, hC₁, hC₃, C₂, hlift⟩ := hlift
  have hB : (1 : ℝ) ≤ C₁ * C_Q ^ C₂ := by
    have := one_le_pow₀ (n := C₂) hCQ
    nlinarith
  refine ⟨C₃ + 6 * C + 1, C₁ * C_Q ^ C₂, by positivity, hB, fun p _ hp hp13 u hu hnd => ?_⟩
  obtain ⟨L, hL, hrem⟩ := hlift p hp hp13 u hu hnd
  set n := u.length + totalDeg row5TrueSymbolicSystem u
  have hchar : 3 < ringChar (ZMod p) := by rw [ZMod.ringChar_zmod_n]; omega
  have hsq : 0 ≤ Real.sqrt (p : ℝ) := Real.sqrt_nonneg _
  have hterm : ∀ t ∈ L, |openPathNormTrace (ZMod p) (card_zmod_mod_four p hp) t.2| ≤
      C * C_Q ^ (C₂ * n) / Real.sqrt p := by
    intro t ht
    have h := hall t.2 (hL.2 t ht).1 (ZMod p) (card_zmod_mod_four p hp) hchar
    rw [ZMod.card] at h
    exact h.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hCQ (hL.2 t ht).2) hC.le) hsq)
  have hsum := abs_evalLin_le _ L _ hterm
  set τ := sineCornerTrace p hp (evalCenteredWord (primeRow5TrueRealization p hp) u)
  set Sg := evalLin (openPathNormTrace (ZMod p) (card_zmod_mod_four p hp)) L
  have hTnn : 0 ≤ C * C_Q ^ (C₂ * n) / Real.sqrt p := by positivity
  have h1 : |τ| ≤ |τ - torusFactor p * Sg| + torusFactor p * |Sg| := by
    have e := abs_add_le (τ - torusFactor p * Sg) (torusFactor p * Sg)
    rw [sub_add_cancel, abs_mul, abs_of_nonneg torusFactor_nonneg] at e
    exact e
  have h2 : torusFactor p * |Sg| ≤ 6 * (C₁ ^ n * (C * C_Q ^ (C₂ * n) / Real.sqrt p)) :=
    mul_le_mul (torusFactor_le_six hp hp13)
      (hsum.trans (mul_le_mul_of_nonneg_right hL.1 hTnn)) (abs_nonneg _) (by norm_num)
  have hnum := lift_numerator_le C C₃ C₁ C_Q hC₃ hC₁ hCQ C₂ n
  have hpow : (0 : ℝ) ≤ (C₁ * C_Q ^ C₂) ^ n := pow_nonneg (by linarith) _
  calc |τ| ≤ C₃ * C₁ ^ n / Real.sqrt p + 6 * (C₁ ^ n * (C * C_Q ^ (C₂ * n) / Real.sqrt p)) := by
        linarith
    _ = (C₃ * C₁ ^ n + 6 * (C₁ ^ n * (C * C_Q ^ (C₂ * n)))) / Real.sqrt p := by ring
    _ ≤ (C₃ + 6 * C) * (C₁ * C_Q ^ C₂) ^ n / Real.sqrt p := div_le_div_of_nonneg_right hnum hsq
    _ ≤ (C₃ + 6 * C + 1) * (C₁ * C_Q ^ C₂) ^ n / Real.sqrt p := by
        refine div_le_div_of_nonneg_right ?_ hsq
        nlinarith

end Center

/-! ## Section 5: Row 5 from the arithmetic statements -/

section Row5

/-- The degree budget per letter in `hmarg_alt`: the largest degree of the three generators
`P T₂ P`, `P`, `Φ_{1,0}`. -/
abbrev row5D₁ : ℕ :=
  max (row5TrueSymbolicSystem.degG .det detWordPT2P)
    (max (row5TrueSymbolicSystem.degG .det detWordP)
      (row5TrueSymbolicSystem.degG .mel melWordPhi10))

/-- **Row 5 (`0.68634297`, beating Hanson–Petridis) from `lem:marginal`, `lem:rule` and
`lem:center`.** The finite-field realization is `primeRow5TrueRealization`, every model and
operator-algebraic hypothesis is discharged by `Row5ModelRealization`, base and Mellin marginals
come from `Mellin.MellinMarginalStmt`, deterministic marginals from `DetWordRuleStmt` (with the
`P`-free words from `lem:marginal`), and centered cyclically alternating words from
`CenteredAltWordStmt` (with the degenerate words exactly `0`). -/
theorem paleyCliqueConst_lt_c68634297_of_marginal_rule_center
    (hmarg : Paley.Mellin.MellinMarginalStmt) (hrule : DetWordRuleStmt)
    (hcenter : CenteredAltWordStmt) :
    paleyCliqueConst < ((68634297 / 100000000 : ℝ) : EReal) := by
  obtain ⟨Cb, hCb, hb⟩ := base_row5Err_of_marginal hmarg row5D₁
  obtain ⟨Cm, hCm, hm⟩ := mel_row5Err_of_marginal hmarg row5D₁
  obtain ⟨Cd, hCd, hd⟩ := det_row5Err_of_marginal_rule hmarg hrule row5D₁
  obtain ⟨Ca, hCa, ha⟩ := alt_row5Err_of_center hcenter row5D₁
  refine Row5ModelRealization.paleyCliqueConst_lt_c68634297_of_pure_finiteField_marginals
    (fun p _ hp _ => primeRow5TrueRealization p hp)
    (fun p _ hp _ => primeRow5TrueRealization_PT2P p hp)
    (fun p _ hp _ => primeRow5TrueRealization_P p hp)
    (fun p _ hp _ => primeRow5TrueRealization_Phi10 p hp) ?_
  intro K' _
  refine ⟨Cb + Cm + Cd + Ca, by positivity, 1, one_pos, 0, ?_⟩
  intro p _ _ hp hp13 j _ _
  dsimp only
  refine ⟨fun b hb' => ?_, fun s g hg => ?_, fun u hu hlen hdeg => ?_⟩
  · exact (hb p hp hp13 j b hb').trans (row5Err_mono p j (by linarith))
  · cases s with
    | det => exact (hd p hp hp13 j g hg).trans (row5Err_mono p j (by linarith))
    | mel => exact (hm p hp hp13 j g hg).trans (row5Err_mono p j (by linarith))
  · exact (ha p hp hp13 j u hu hlen hdeg).trans (row5Err_mono p j (by linarith))

/-- **Row 5 (`0.68634297`) from the arithmetic theorems**: `lem:marginal`
(`Mellin.MellinMarginalStmt`), `thm:open` (`Rows6To23.OpenWordCancellationStmt`), `lem:rule`
(`DetWordRuleStmt`) and the open-path form of `lem:center` (`CenteredOpenPathLiftStmt`). No
free-probability, operator-algebraic or model hypothesis remains. -/
theorem paleyCliqueConst_lt_c68634297_of_arithmetic
    (hmarg : Paley.Mellin.MellinMarginalStmt) (hopen : Rows6To23.OpenWordCancellationStmt)
    (hrule : DetWordRuleStmt) (hlift : CenteredOpenPathLiftStmt) :
    paleyCliqueConst < ((68634297 / 100000000 : ℝ) : EReal) :=
  paleyCliqueConst_lt_c68634297_of_marginal_rule_center hmarg hrule
    (centeredAltWordStmt_of_openPathLift hopen hlift)

end Row5

end Paley.FreeProb.Row5CenteringAndRule
