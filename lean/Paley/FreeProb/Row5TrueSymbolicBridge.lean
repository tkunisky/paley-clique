/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.FreeProb.Row5SineSpaceModel
public import Paley.FreeProb.Row5FiniteFieldChart
public import Paley.FreeProb.Row5SineDiagonalization
public import Paley.Arithmetic.MellinRankBound
public import Paley.Mellin.PureMellinLaw
import Mathlib.Tactic

/-!
# The exact finite-field realization of the true Row 5 symbolic system

for the Row 5 amalgamated model (the manuscript lines 1208–1335).
It joins `Row5FiniteFieldChart` (the base generator `s_p`, `P T₂(s_p) P = sineCornerPT2P`) and
`Row5SineDiagonalization` (the character diagonalization, `Φ_{a,b}`, `detInnerExp`).

* Section 1 (`BaseDiagonalization`): on the square chart `Q_q`, the conference operator is the
 Mellin convolution with multiplier `sMult η = Re (q^{-1/2} ∑_{t ∈ Q_q} χ(1 - t) η(t))`
 (`sqChartU_eq_charKernel`), so `s = sineCornerMellin (sMult)` (`sineCornerS_eq_sineCornerMellin`),
 `T_j(s)` is the Mellin element of `T_j ∘ sMult` (`evalChebT_sineCornerS`, via the functional
 calculus `aeval_sineCornerMellin`), and `T_j(s)` commutes with every `Φ_{a,b}`
 (`evalChebT_sineCornerS_comm_phi`).
* Section 2 (`GenericRealization`): `row5Realization`, a `Realization` of
 `row5SymbolicSystem innerExp` (any inner rule) in any `ℝ`-algebra from a base element `u`, a
 deterministic generator `P`, and a Mellin family obeying the Clebsch–Gordan rule and commuting
 with `T_j(u)`. All eight `Realization` laws (`evalB_one`, `eval_mulB`, `eval_mulSide`,
 `eval_actL`, `eval_actR`, `eval_exp_actL`, `eval_exp_actR`) are proved.
* Section 3 (`PrimeRealization`): `primeRow5TrueRealization p hp :
 Realization row5TrueSymbolicSystem (PrimeSineCorner p hp)` with the `s`-dependent rule
 `detInnerExp`, and the exact identities `evalG .det detWordP = P`,
 `evalG .det detWordPT2P = P T₂(s_p) P = primeSineCornerPT2P`,
 `evalG .mel melWordPhi10 = primeSineCornerPhi10`, and the exact trace formulas of Mellin words
 and base elements as averages over the admissible characters `η⁴ ≠ 1`.
* Section 4 (`JacobiPhase`): on admissible characters `sMult η = (ζ_J + ζ_J⁻¹) / 2` with
 `ζ_J = J(η, χ) / √q`, hence `T_k(sMult η) = (ζ_J^k + ζ_J^{-k}) / 2`. The trace of
 `T_j(s) Φ_{a,b}` is an explicit combination of four ordered marginals of `lem:marginal`
 (`ofReal_mean_chebT_phiMult`), giving the uniform bound
 `C (1 + j + a (a + 2) + b (b + 2)) / √q` for `(j, a, b) ≠ 0` from `Mellin.MellinMarginalStmt`
 (`abs_mean_chebT_phiMult_le_of_marginal`). So `s` is the arcsine variable `Re ζ_J`, as in the
 arcsine × semicircle × semicircle law of `thm:pure`.
* Section 5 (`PrimeMarginals`): from `Mellin.MellinMarginalStmt` alone, the base traces
 `|τ_p(T_k(s_p))| ≤ C (1 + k) / √p` for all `k ≥ 1`, the model comparison
 `|τ_p(T_k(s_p)) - τ(T_k)| ≤ C (1 + k) / √p` for all `k`, and the single-letter Mellin
 centering bound for every Mellin word `(j, (a, b))`; unconditionally, the degree `0, 1, 2` base
 traces and the Mellin marginals with `0 < a + b ≤ 2`, `j = 0`. Neither `thm:neck` nor `thm:open`
 is needed for these.
* Section 6 (`Row5`): `paleyCliqueConst_lt_c68634297_of_trueSymbolic`, Row 5 (`0.68634297`) for
 `row5TrueSymbolicSystem`, with the finite-field realization and its `P`, `P T₂(s) P`, `Φ_{1,0}`
 evaluations discharged.

What remains open for Row 5 is stated as hypotheses of the last theorem, not proved here: the
tracial amalgamated free-product model `Rmod` of `row5TrueSymbolicSystem` (single-letter
centering and freeness of centered cyclically alternating words), the deterministic-side
finite-field marginals of `P`-words of length at least `2` (in the format of `hmarg_alt`), and the
finite-field bound on centered cyclically alternating words. The base and Mellin marginals proved
in Section 5 are not yet converted into the `p^{-1/2} exp(C₀ (1 + j)^{A₀})` format of
`hmarg_alt`.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

noncomputable section

namespace Paley.FreeProb.Row5TrueSymbolicBridge

open Paley.FreeProb.Row5SineSpaceModel Paley.FreeProb.AmalgamatedCentering
open Paley.FreeProb.Row5FiniteFieldChart Paley.FreeProb.Row5SineDiagonalization
open scoped Matrix

attribute [local instance] mulCharFintype mulCharDecEq

local notation "B" => ContinuousMap Base ℝ
local notation "β₆" => (Quartet.qParamBeta : ℝ)

/-! ## Section 1: the base generator `s` is a Mellin convolution on the sine space -/

section BaseDiagonalization

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

/-- Real Mellin multiplier of the square-chart conference operator `s`:
`λ(η) = Re (q^{-1/2} ∑_{t ∈ Q_q} χ(1 - t) η(t))`. -/
def sMult (hq : Fintype.card K % 4 = 1) (η : MulChar K ℂ) : ℝ :=
  (Paley.mellinAdjEig K hq η).re

theorem ofReal_sMult (hq : Fintype.card K % 4 = 1) (η : MulChar K ℂ) :
    ((sMult hq η : ℝ) : ℂ) = Paley.mellinAdjEig K hq η := by
  rw [sMult, Paley.Arithmetic.mellinAdjEig_eq_re_jacobiPhase hq η, Complex.ofReal_re]

/-- The conference operator on the square chart is the Mellin convolution with multiplier
`sMult`. -/
theorem sqChartU_eq_charKernel (hq : Fintype.card K % 4 = 1) :
    sqChartU K = charKernel (sMult hq) := by
  ext x y
  have hx0 := Row5SineDiagonalization.squareSet_ne_zero x
  have hy0 := Row5SineDiagonalization.squareSet_ne_zero y
  have hC : charKernelC (fun η => ((sMult hq η : ℝ) : ℂ)) x y =
      ((sqChartU K x y : ℝ) : ℂ) := by
    simp only [ofReal_sMult]
    simp only [charKernelC, Matrix.of_apply, Paley.mellinAdjEig]
    set S := @Finset.filter K (fun t : K => t ≠ 0 ∧ IsSquare t) (Classical.decPred _)
      Finset.univ
    set c : ℂ := ((Real.sqrt (Fintype.card K : ℝ) : ℂ))⁻¹
    have hq1 : (Fintype.card K : ℂ) - 1 ≠ 0 := card_sub_one_ne_zero
    have hswap : ∑ η : MulChar K ℂ,
          c * (∑ t ∈ S, (quadraticChar K (1 - t) : ℂ) * η t) * η (x.val / y.val) =
        c * ∑ t ∈ S, (quadraticChar K (1 - t) : ℂ) *
          ∑ η : MulChar K ℂ, η (t * (x.val / y.val)) := by
      simp_rw [Finset.mul_sum, Finset.sum_mul, map_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun η _ => ?_
      ring
    have hmem : y.val / x.val ∈ S := by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨div_ne_zero hy0 hx0, ?_⟩
      have hy := Row5SineDiagonalization.quadraticChar_squareSet y
      have hx := Row5SineDiagonalization.quadraticChar_squareSet x
      have hdiv : quadraticChar K (y.val / x.val) = 1 := by
        rw [div_eq_mul_inv, map_mul, quadraticChar_inv_eq _ hx0, hy, hx]; norm_num
      exact (quadraticChar_one_iff_isSquare (div_ne_zero hy0 hx0)).mp hdiv
    have hindic : ∀ t ∈ S, (quadraticChar K (1 - t) : ℂ) *
          ∑ η : MulChar K ℂ, η (t * (x.val / y.val)) =
        if t = y.val / x.val then
          ((Fintype.card K : ℂ) - 1) * (quadraticChar K (1 - y.val / x.val) : ℂ) else 0 := by
      intro t _
      rw [sum_mulChar_apply]
      have hiff : t * (x.val / y.val) = 1 ↔ t = y.val / x.val := by
        constructor
        · intro h; field_simp at h ⊢; linear_combination h
        · intro h; rw [h]; field_simp
      by_cases ht : t = y.val / x.val
      · have h1 : t * (x.val / y.val) = 1 := hiff.mpr ht
        simp only [h1, ↓reduceIte]
        simp only [ht, ↓reduceIte]
        ring
      · have h1 : ¬ t * (x.val / y.val) = 1 := fun h => ht (hiff.mp h)
        simp only [h1, ht, ↓reduceIte, mul_zero]
    rw [hswap, Finset.sum_congr rfl hindic, Finset.sum_ite_eq' S]
    simp only [hmem, ↓reduceIte]
    rw [sqChartU_apply hq]
    have hchi : quadraticChar K (1 - y.val / x.val) = quadraticChar K (x.val - y.val) := by
      have hx := Row5SineDiagonalization.quadraticChar_squareSet x
      rw [show 1 - y.val / x.val = (x.val - y.val) * x.val⁻¹ by field_simp, map_mul,
        quadraticChar_inv_eq _ hx0, hx, mul_one]
    rw [hchi]
    have hs : ((Real.sqrt (Fintype.card K : ℝ) : ℝ) : ℂ) ≠ 0 := by
      have : (0 : ℝ) < Real.sqrt (Fintype.card K : ℝ) :=
        Real.sqrt_pos.mpr (by exact_mod_cast Fintype.card_pos)
      exact_mod_cast this.ne'
    push_cast
    simp only [c]
    field_simp
  rw [charKernel, Matrix.of_apply, hC, Complex.ofReal_re]

theorem mellinAdjEig_inv (hq : Fintype.card K % 4 = 1) (η : MulChar K ℂ) :
    Paley.mellinAdjEig K hq η⁻¹ = starRingEnd ℂ (Paley.mellinAdjEig K hq η) := by
  simp only [Paley.mellinAdjEig, map_mul, map_inv₀, Complex.conj_ofReal, map_sum,
    star_mulChar, map_intCast]

theorem sMult_inv (hq : Fintype.card K % 4 = 1) (η : MulChar K ℂ) :
    sMult hq η⁻¹ = sMult hq η := by
  rw [sMult, sMult, mellinAdjEig_inv, Complex.conj_re]

theorem mellinAdjEig_mul_chiC (hq : Fintype.card K % 4 = 1) (η : MulChar K ℂ) :
    Paley.mellinAdjEig K hq (η * chiC K) = Paley.mellinAdjEig K hq η := by
  simp only [Paley.mellinAdjEig]
  congr 1
  refine Finset.sum_congr rfl fun t ht => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
  have ht' := ht
  have hsq : quadraticChar K t = 1 := (quadraticChar_one_iff_isSquare ht'.1).mpr ht'.2
  rw [MulChar.mul_apply, chiC_apply, hsq, Int.cast_one, mul_one]

theorem sMult_mul_chiC (hq : Fintype.card K % 4 = 1) (η : MulChar K ℂ) :
    sMult hq (η * chiC K) = sMult hq η := by
  rw [sMult, sMult, mellinAdjEig_mul_chiC]

/-- The base generator `s = e_q U_Q` is the sine-corner Mellin element of `sMult`. -/
theorem sineCornerS_eq_sineCornerMellin (hq : Fintype.card K % 4 = 1) :
    sineCornerS K hq = sineCornerMellin K hq (sMult hq) := by
  apply SineCorner.ext
  rw [sineCornerS_val, sineCornerMellin_val_of_inv hq _ (sMult_inv hq), sqChartU_eq_charKernel hq]

/-- Functional calculus for inversion- and twist-invariant multipliers: a real polynomial of a
sine-corner Mellin element is the Mellin element of the polynomial of the multiplier. -/
theorem aeval_sineCornerMellin (hq : Fintype.card K % 4 = 1) (F : MulChar K ℂ → ℝ)
    (hF : ∀ η, F η⁻¹ = F η) (hFχ : ∀ η, F (η * chiC K) = F η) (P : Polynomial ℝ) :
    Polynomial.aeval (sineCornerMellin K hq F) P =
      sineCornerMellin K hq (fun η => P.eval (F η)) := by
  induction P using Polynomial.induction_on with
  | C a =>
    rw [Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one, ← sineCornerMellin_one hq,
      ← sineCornerMellin_smul]
    simp only [Polynomial.eval_C, mul_one]
  | add P Q hP hQ =>
    rw [map_add, hP, hQ, ← sineCornerMellin_add]
    simp only [Polynomial.eval_add]
  | monomial n a ih =>
    have hsplit : Polynomial.C a * Polynomial.X ^ (n + 1) =
        Polynomial.C a * Polynomial.X ^ n * Polynomial.X := by ring
    rw [hsplit, map_mul, ih, Polynomial.aeval_X,
      sineCornerMellin_mul hq _ _ (fun η => by simp only [hF]) hFχ]
    congr 1
    funext η
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]

/-- Chebyshev polynomials of `s` are the Mellin elements of `T_j ∘ sMult`. -/
theorem evalChebT_sineCornerS (hq : Fintype.card K % 4 = 1) (j : ℕ) :
    evalChebT (sineCornerS K hq) j =
      sineCornerMellin K hq (fun η => (Polynomial.Chebyshev.T ℝ (j : ℤ)).eval (sMult hq η)) := by
  rw [evalChebT, sineCornerS_eq_sineCornerMellin hq,
    aeval_sineCornerMellin hq _ (sMult_inv hq) (sMult_mul_chiC hq)]

/-- Mellin elements of inversion- and twist-invariant multipliers commute. -/
theorem sineCornerMellin_comm (hq : Fintype.card K % 4 = 1) (F G : MulChar K ℂ → ℝ)
    (hF : ∀ η, F η⁻¹ = F η) (hFχ : ∀ η, F (η * chiC K) = F η)
    (hG : ∀ η, G η⁻¹ = G η) (hGχ : ∀ η, G (η * chiC K) = G η) :
    sineCornerMellin K hq F * sineCornerMellin K hq G =
      sineCornerMellin K hq G * sineCornerMellin K hq F := by
  rw [sineCornerMellin_mul hq F G hF hGχ, sineCornerMellin_mul hq G F hG hFχ]
  congr 1
  funext η
  ring

/-- `T_j(s)` times `Φ_{a,b}` is the Mellin element of the product multiplier. -/
theorem evalChebT_sineCornerS_mul_phi (hq : Fintype.card K % 4 = 1) (j a b : ℕ) :
    evalChebT (sineCornerS K hq) j * sineCornerMellinPhi K hq a b =
      sineCornerMellin K hq (fun η =>
        (Polynomial.Chebyshev.T ℝ (j : ℤ)).eval (sMult hq η) * phiMult hq a b η) := by
  rw [evalChebT_sineCornerS, sineCornerMellinPhi,
    sineCornerMellin_mul hq _ _ (fun η => by simp only [sMult_inv]) (phiMult_mul_chiC hq a b)]

/-- The base generator commutes with every Mellin generator `Φ_{a,b}`, through all Chebyshev
polynomials. -/
theorem evalChebT_sineCornerS_comm_phi (hq : Fintype.card K % 4 = 1) (j a b : ℕ) :
    evalChebT (sineCornerS K hq) j * sineCornerMellinPhi K hq a b =
      sineCornerMellinPhi K hq a b * evalChebT (sineCornerS K hq) j := by
  rw [evalChebT_sineCornerS, sineCornerMellinPhi]
  exact sineCornerMellin_comm hq _ _ (fun η => by simp only [sMult_inv])
    (fun η => by simp only [sMult_mul_chiC]) (phiMult_inv hq a b) (phiMult_mul_chiC hq a b)

end BaseDiagonalization

/-! ## Section 2: a realization of `row5SymbolicSystem` from commuting generators -/

section GenericRealization

variable {A : Type*} [Ring A] [Algebra ℝ A]

theorem evalLin_map_pair {α β M : Type*} [AddCommMonoid M] [Module ℝ M]
    (g : β → M) (f : α → β) (L : List (ℝ × α)) :
    evalLin g (L.map fun t => (t.1, f t.2)) = evalLin (fun a => g (f a)) L := by
  induction L with
  | nil => rfl
  | cons t ts ih => simp [evalLin_cons, ih]

theorem splitInitLast_append_singleton {α : Type*} (l : List α) (x : α) :
    splitInitLast (l ++ [x]) = some (l, x) := by
  induction l with
  | nil => rfl
  | cons y ys ih =>
    cases ys with
    | nil => simp [splitInitLast]
    | cons z zs =>
      rw [List.cons_append, List.cons_append, splitInitLast, ← List.cons_append, ih]
      rfl

/-- Evaluation of the lifted deterministic expectation `detExpOfInner` at Chebyshev polynomials
of any element `u`. -/
theorem evalLin_evalChebT_detExpOfInner (innerExp : List ℕ → List (ℝ × ℕ)) (u : A)
    (w : DetWord) :
    evalLin (evalChebT u) (detExpOfInner innerExp w) =
      match splitInitLast w.2 with
      | none => evalChebT u w.1
      | some (mid, last) =>
        evalChebT u w.1 * evalChebT u last * evalLin (evalChebT u) (innerExp mid) := by
  unfold detExpOfInner
  cases splitInitLast w.2 with
  | none => simp [evalLin]
  | some q =>
    dsimp only
    rcases q with ⟨mid, last⟩
    rw [evalLin_bindCombo]
    have hstep : ∀ a ∈ chebBaseMul w.1 last,
        evalLin (evalChebT u) (bindCombo (innerExp mid) fun b => chebBaseMul a.2 b) =
          evalChebT u a.2 * evalLin (evalChebT u) (innerExp mid) := fun a _ => by
      rw [evalLin_bindCombo, evalLin_mul_left]
      exact evalLin_congr fun b _ => (evalChebT_mul u a.2 b.2).symm
    rw [evalLin_congr (g := fun a => evalChebT u a * evalLin (evalChebT u) (innerExp mid)) hstep,
      ← evalLin_mul_right, ← evalChebT_mul]

/-- Linear combinations of Chebyshev polynomials of `u` commute with each `T_b(u)`. -/
theorem evalChebT_comm_evalLin (u : A) (b : ℕ) (L : List (ℝ × ℕ)) :
    evalChebT u b * evalLin (evalChebT u) L = evalLin (evalChebT u) L * evalChebT u b := by
  rw [evalLin_mul_left, evalLin_mul_right]
  exact evalLin_congr fun t _ => evalChebT_comm u b t.2

/-- Realization of `row5SymbolicSystem innerExp` in any `ℝ`-algebra from a base element `u`,
a deterministic generator `P`, and a Mellin family `Φ` obeying the Clebsch–Gordan rule
`symChebMulTerms` and commuting with every `T_j(u)`. The base is `T_j(u)`, the deterministic
words are `T_{j₀}(u) P T_{j₁}(u) ⋯ P T_{j_k}(u)`, and the Mellin words are `T_j(u) Φ_{a,b}`. -/
def row5Realization (innerExp : List ℕ → List (ℝ × ℕ))
    (h_l1 : ∀ mid, l1Weight (innerExp mid) ≤ 1)
    (h_deg : ∀ mid t, t ∈ innerExp mid → t.2 ≤ mid.sum + mid.length + 1)
    (u P : A) (Φ : ℕ → ℕ → A)
    (hΦ : ∀ a b c d, Φ a b * Φ c d =
      evalLin (fun t : ℕ × ℕ => Φ t.1 t.2) (symChebMulTerms (a, b) (c, d)))
    (hcomm : ∀ j a b, evalChebT u j * Φ a b = Φ a b * evalChebT u j) :
    Realization (row5SymbolicSystem innerExp h_l1 h_deg) A where
  evalB := evalChebT u
  evalG σ := match σ with
    | .det => fun w => evalDetWord u P w
    | .mel => fun g => evalChebT u g.1 * Φ g.2.1 g.2.2
  evalB_one := evalChebT_zero u
  eval_mulB := evalChebT_mul u
  eval_mulSide σ g₁ g₂ := by
    cases σ with
    | det => exact evalDetWord_mul u P g₁ g₂
    | mel =>
      change (evalChebT u g₁.1 * Φ g₁.2.1 g₁.2.2) * (evalChebT u g₂.1 * Φ g₂.2.1 g₂.2.2) =
        evalLin (fun g : MelWord => evalChebT u g.1 * Φ g.2.1 g.2.2) (melWordMul g₁ g₂)
      rw [melWordMul, evalLin_bindCombo]
      have hstep : ∀ t ∈ chebBaseMul g₁.1 g₂.1,
          evalLin (fun g : MelWord => evalChebT u g.1 * Φ g.2.1 g.2.2)
            ((symChebMulTerms g₁.2 g₂.2).map fun v => (v.1, (t.2, v.2))) =
            evalChebT u t.2 * evalLin (fun r : ℕ × ℕ => Φ r.1 r.2) (symChebMulTerms g₁.2 g₂.2) :=
        fun t _ => by rw [evalLin_map_pair, evalLin_mul_left]
      rw [evalLin_congr (g := fun j => evalChebT u j *
        evalLin (fun r : ℕ × ℕ => Φ r.1 r.2) (symChebMulTerms g₁.2 g₂.2)) hstep,
        ← evalLin_mul_right, ← evalChebT_mul, ← hΦ]
      rw [mul_assoc, ← mul_assoc (Φ g₁.2.1 g₁.2.2), ← hcomm]
      simp only [mul_assoc]
  eval_actL σ b g := by
    cases σ with
    | det =>
      change evalChebT u b * evalDetWord u P g = evalLin (evalDetWord u P) (detActL b g)
      rw [detActL, evalLin_map_pair (f := fun j => (j, g.2))]
      simp only [evalDetWord, ← evalLin_mul_right, ← evalChebT_mul, mul_assoc]
    | mel =>
      change evalChebT u b * (evalChebT u g.1 * Φ g.2.1 g.2.2) =
        evalLin (fun g' : MelWord => evalChebT u g'.1 * Φ g'.2.1 g'.2.2) (melActL b g)
      rw [melActL, evalLin_map_pair (f := fun j => (j, g.2))]
      dsimp only
      rw [← evalLin_mul_right, ← evalChebT_mul, mul_assoc]
  eval_actR σ g b := by
    cases σ with
    | det =>
      change evalDetWord u P g * evalChebT u b = evalLin (evalDetWord u P) (detWordMul g (b, []))
      have h := evalDetWord_mul u P g (b, [])
      simpa [evalDetWord, evalDetTail] using h
    | mel =>
      change (evalChebT u g.1 * Φ g.2.1 g.2.2) * evalChebT u b =
        evalLin (fun g' : MelWord => evalChebT u g'.1 * Φ g'.2.1 g'.2.2) (melActR g b)
      rw [melActR, evalLin_map_pair (f := fun j => (j, g.2))]
      dsimp only
      rw [← evalLin_mul_right, ← evalChebT_mul, mul_assoc, ← hcomm, mul_assoc]
  eval_exp_actL σ b g := by
    cases σ with
    | det =>
      change evalLin (fun g' => evalLin (evalChebT u) (detExpOfInner innerExp g')) (detActL b g) =
        evalChebT u b * evalLin (evalChebT u) (detExpOfInner innerExp g)
      rw [detActL, evalLin_map_pair (f := fun j => (j, g.2)), evalLin_evalChebT_detExpOfInner]
      have hcongr : evalLin (fun j => evalLin (evalChebT u)
            (detExpOfInner innerExp (j, g.2))) (chebBaseMul b g.1) =
          evalLin (fun j => match splitInitLast g.2 with
            | none => evalChebT u j
            | some (mid, last) => evalChebT u j * evalChebT u last *
                evalLin (evalChebT u) (innerExp mid))
            (chebBaseMul b g.1) :=
        evalLin_congr fun t _ => evalLin_evalChebT_detExpOfInner innerExp u (t.2, g.2)
      rw [hcongr]
      cases splitInitLast g.2 with
      | none =>
        dsimp only
        rw [← evalChebT_mul]
      | some q =>
        dsimp only
        rw [← evalLin_mul_right, ← evalLin_mul_right, ← evalChebT_mul]
        simp only [mul_assoc]
    | mel =>
      change evalLin (fun g' => evalLin (evalChebT u) (melWordExp g')) (melActL b g) =
        evalChebT u b * evalLin (evalChebT u) (melWordExp g)
      rw [melActL, evalLin_map_pair (f := fun j => (j, g.2))]
      by_cases h0 : g.2.1 = 0 ∧ g.2.2 = 0
      · simp only [melWordExp, h0, and_self, ↓reduceIte, evalLin_cons, evalLin_nil, one_smul,
          add_zero]
        rw [← evalChebT_mul]
      · simp only [melWordExp, h0, ↓reduceIte, evalLin_nil, mul_zero]
        simp [chebBaseMul, evalLin]
  eval_exp_actR σ g b := by
    cases σ with
    | det =>
      change evalLin (fun g' => evalLin (evalChebT u) (detExpOfInner innerExp g'))
          (detWordMul g (b, [])) =
        evalLin (evalChebT u) (detExpOfInner innerExp g) * evalChebT u b
      rw [evalLin_evalChebT_detExpOfInner]
      unfold detWordMul
      cases hsp : splitInitLast g.2 with
      | none =>
        dsimp only
        rw [evalLin_map_pair (f := fun j => (j, ([] : List ℕ)))]
        have hcongr : evalLin (fun j => evalLin (evalChebT u)
              (detExpOfInner innerExp (j, []))) (chebBaseMul g.1 b) =
            evalLin (evalChebT u) (chebBaseMul g.1 b) :=
          evalLin_congr fun t _ => by simp [detExpOfInner, splitInitLast, evalLin]
        rw [hcongr, ← evalChebT_mul]
      | some q =>
        rcases q with ⟨mid, last⟩
        dsimp only
        rw [evalLin_map_pair (f := fun j => (g.1, mid ++ [j]))]
        have hcongr : evalLin (fun j => evalLin (evalChebT u)
              (detExpOfInner innerExp (g.1, mid ++ [j]))) (chebBaseMul last b) =
            evalLin (fun j => evalChebT u g.1 * evalChebT u j *
              evalLin (evalChebT u) (innerExp mid)) (chebBaseMul last b) :=
          evalLin_congr fun t _ => by
            simpa [splitInitLast_append_singleton] using
              evalLin_evalChebT_detExpOfInner innerExp u (g.1, mid ++ [t.2])
        rw [hcongr, ← evalLin_mul_right, ← evalLin_mul_left, ← evalChebT_mul,
          mul_assoc (evalChebT u g.1 * evalChebT u last), ← evalChebT_comm_evalLin u b]
        simp only [mul_assoc]
    | mel =>
      change evalLin (fun g' => evalLin (evalChebT u) (melWordExp g')) (melActR g b) =
        evalLin (evalChebT u) (melWordExp g) * evalChebT u b
      rw [melActR, evalLin_map_pair (f := fun j => (j, g.2))]
      by_cases h0 : g.2.1 = 0 ∧ g.2.2 = 0
      · simp only [melWordExp, h0, and_self, ↓reduceIte, evalLin_cons, evalLin_nil, one_smul,
          add_zero]
        rw [← evalChebT_mul]
      · simp only [melWordExp, h0, ↓reduceIte, evalLin_nil, zero_mul]
        simp [chebBaseMul, evalLin]

end GenericRealization

/-! ## Section 3: the exact finite-field realization of `row5TrueSymbolicSystem` -/

section PrimeRealization

variable (p : ℕ) [Fact p.Prime]

theorem primeSineCornerS_eq (hp : p % 4 = 1) :
    primeSineCornerS p hp = sineCornerS (ZMod p) (card_zmod_mod_four p hp) := rfl

/-- `T_j(s_p)` commutes with every `Φ_{a,b}` in `PrimeSineCorner p hp`. -/
theorem evalChebT_primeSineCornerS_comm_phi (hp : p % 4 = 1) (j a b : ℕ) :
    evalChebT (primeSineCornerS p hp) j * sineCornerPhi p hp a b =
      sineCornerPhi p hp a b * evalChebT (primeSineCornerS p hp) j :=
  evalChebT_sineCornerS_comm_phi (card_zmod_mod_four p hp) j a b

/-- The exact finite-field realization of the true Row 5 symbolic system
`row5TrueSymbolicSystem` in the sine corner `PrimeSineCorner p hp`: base `T_j(s_p)`,
deterministic words `T_{j₀}(s_p) P T_{j₁}(s_p) ⋯ P T_{j_k}(s_p)` with the sign projection `P`, and
Mellin words `T_j(s_p) Φ_{a,b}(h₀, h₁)`. -/
def primeRow5TrueRealization (hp : p % 4 = 1) :
    Realization row5TrueSymbolicSystem (PrimeSineCorner p hp) :=
  row5Realization detInnerExp detInnerExp_l1
    (fun mid t ht => (detInnerExp_deg mid t ht).trans (by omega))
    (primeSineCornerS p hp) (primeSineCornerSignProj p hp) (sineCornerPhi p hp)
    (sineCornerPhi_mul p hp) (evalChebT_primeSineCornerS_comm_phi p hp)

theorem primeRow5TrueRealization_evalB (hp : p % 4 = 1) (j : ℕ) :
    (primeRow5TrueRealization p hp).evalB j = evalChebT (primeSineCornerS p hp) j := rfl

theorem primeRow5TrueRealization_evalG_det (hp : p % 4 = 1) (w : DetWord) :
    (primeRow5TrueRealization p hp).evalG .det w =
      evalDetWord (primeSineCornerS p hp) (primeSineCornerSignProj p hp) w := rfl

theorem primeRow5TrueRealization_evalG_mel (hp : p % 4 = 1) (g : MelWord) :
    (primeRow5TrueRealization p hp).evalG .mel g =
      evalChebT (primeSineCornerS p hp) g.1 * sineCornerPhi p hp g.2.1 g.2.2 := rfl

/-- The deterministic generator `detWordP` evaluates to the sign projection `P`. -/
theorem primeRow5TrueRealization_P (hp : p % 4 = 1) :
    (primeRow5TrueRealization p hp).evalG .det detWordP = primeSineCornerSignProj p hp := by
  rw [primeRow5TrueRealization_evalG_det]
  simp [evalDetWord, evalDetTail, detWordP, evalChebT_zero]

/-- The deterministic generator `detWordPT2P` evaluates exactly to `P T₂(s_p) P`. -/
theorem primeRow5TrueRealization_PT2P_eq (hp : p % 4 = 1) :
    (primeRow5TrueRealization p hp).evalG .det detWordPT2P =
      primeSineCornerSignProj p hp * evalChebT (primeSineCornerS p hp) 2 *
        primeSineCornerSignProj p hp := by
  rw [primeRow5TrueRealization_evalG_det]
  simp [evalDetWord, evalDetTail, detWordPT2P, evalChebT_zero, mul_assoc]

/-- Exact identity `P T₂(s_p) P = sineCornerPT2P` for the realization, with no `O(1/p)` error. -/
theorem primeRow5TrueRealization_PT2P (hp : p % 4 = 1) :
    (primeRow5TrueRealization p hp).evalG .det detWordPT2P = primeSineCornerPT2P p hp := by
  rw [primeRow5TrueRealization_PT2P_eq]
  exact sineCornerSignProj_mul_T2_mul_signProj (card_zmod_mod_four p hp)

/-- The Mellin generator `melWordPhi10` evaluates exactly to `Φ_{1,0} = primeSineCornerPhi10`. -/
theorem primeRow5TrueRealization_Phi10 (hp : p % 4 = 1) :
    (primeRow5TrueRealization p hp).evalG .mel melWordPhi10 = primeSineCornerPhi10 p hp := by
  rw [primeRow5TrueRealization_evalG_mel]
  simp only [melWordPhi10, evalChebT_zero, one_mul]
  exact sineCornerPhi_one_zero p hp

/-- The `P`-projection, idempotent. -/
theorem primeRow5TrueRealization_P_mul_P (hp : p % 4 = 1) :
    (primeRow5TrueRealization p hp).evalG .det detWordP *
        (primeRow5TrueRealization p hp).evalG .det detWordP =
      (primeRow5TrueRealization p hp).evalG .det detWordP := by
  rw [primeRow5TrueRealization_P]
  exact sineCornerSignProj_mul_self (card_zmod_mod_four p hp)

/-- Every Mellin word is a sine-corner Mellin element: `T_j(s_p) Φ_{a,b}` acts on the character
`η|_{Q_p}` by `T_j(λ(η)) Φ_{a,b}(h₀(η), h₁(η))`. -/
theorem primeRow5TrueRealization_evalG_mel_eq_mellin (hp : p % 4 = 1) (g : MelWord) :
    (primeRow5TrueRealization p hp).evalG .mel g =
      sineCornerMellin (ZMod p) (card_zmod_mod_four p hp) (fun η =>
        (Polynomial.Chebyshev.T ℝ (g.1 : ℤ)).eval (sMult (card_zmod_mod_four p hp) η) *
          phiMult (card_zmod_mod_four p hp) g.2.1 g.2.2 η) :=
  evalChebT_sineCornerS_mul_phi (card_zmod_mod_four p hp) g.1 g.2.1 g.2.2

/-- Exact trace of a Mellin word as an average over the admissible characters. -/
theorem sineCornerTrace_primeRow5TrueRealization_mel (hp : p % 4 = 1) (g : MelWord) :
    sineCornerTrace p hp ((primeRow5TrueRealization p hp).evalG .mel g) =
      ((admChars (ZMod p)).card : ℝ)⁻¹ * ∑ η ∈ admChars (ZMod p),
        (Polynomial.Chebyshev.T ℝ (g.1 : ℤ)).eval (sMult (card_zmod_mod_four p hp) η) *
          phiMult (card_zmod_mod_four p hp) g.2.1 g.2.2 η := by
  rw [primeRow5TrueRealization_evalG_mel_eq_mellin, sineCornerTrace_sineCornerMellin]

/-- Exact trace of a base element `T_j(s_p)` as an average over the admissible characters. -/
theorem sineCornerTrace_evalChebT_primeSineCornerS (hp : p % 4 = 1) (j : ℕ) :
    sineCornerTrace p hp (evalChebT (primeSineCornerS p hp) j) =
      ((admChars (ZMod p)).card : ℝ)⁻¹ * ∑ η ∈ admChars (ZMod p),
        (Polynomial.Chebyshev.T ℝ (j : ℤ)).eval (sMult (card_zmod_mod_four p hp) η) := by
  rw [primeSineCornerS_eq, evalChebT_sineCornerS, sineCornerTrace_sineCornerMellin]

end PrimeRealization

/-! ## Section 4: `s` is the arcsine variable `Re ζ_J`, and the joint marginals -/

section JacobiPhase

/-- `T_k((z + z⁻¹) / 2) = (z^k + z^{-k}) / 2` for every nonzero complex `z`. -/
theorem chebT_eval_half_add_inv (z : ℂ) (hz : z ≠ 0) (k : ℕ) :
    (Polynomial.Chebyshev.T ℂ (k : ℤ)).eval ((z + z⁻¹) / 2) = (z ^ k + z⁻¹ ^ k) / 2 := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    match k with
    | 0 => simp only [Nat.cast_zero, Polynomial.Chebyshev.T_zero, Polynomial.eval_one]; ring
    | 1 => simp only [Nat.cast_one, Polynomial.Chebyshev.T_one, Polynomial.eval_X]; ring
    | n + 2 =>
      have h := Polynomial.Chebyshev.T_add_two ℂ (n : ℤ)
      rw [show ((n + 2 : ℕ) : ℤ) = (n : ℤ) + 2 by push_cast; ring, h]
      simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X,
        Polynomial.eval_ofNat]
      rw [show (n : ℤ) + 1 = ((n + 1 : ℕ) : ℤ) by push_cast; ring, ih n (by omega),
        ih (n + 1) (by omega)]
      have hw : z * z⁻¹ = 1 := mul_inv_cancel₀ hz
      linear_combination (1 / 2 : ℂ) * (z⁻¹ ^ n + z ^ n) * hw

theorem ofReal_chebT_eval (k : ℕ) (r : ℝ) :
    (((Polynomial.Chebyshev.T ℝ (k : ℤ)).eval r : ℝ) : ℂ) =
      (Polynomial.Chebyshev.T ℂ (k : ℤ)).eval (r : ℂ) := by
  rw [← Polynomial.Chebyshev.map_T Complex.ofRealHom, Polynomial.eval_map,
    show (r : ℂ) = Complex.ofRealHom r from rfl, Polynomial.eval₂_at_apply]
  rfl

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

theorem jacobiPhase_ne_zero (hq : Fintype.card K % 4 = 1) {η : MulChar K ℂ} (hadm : η ^ 4 ≠ 1) :
    Paley.jacobiPhase K hq η ≠ 0 := by
  intro h0
  have h1 := Paley.Mellin.jacobiPhase_mul_twist K hq hadm
  simp only [h0, zero_mul] at h1
  exact zero_ne_one h1

/-- On an admissible character, the Mellin multiplier of `s` is the real part of the normalized
Jacobi sum: `λ(η) = (ζ_J(η) + ζ_J(η)⁻¹) / 2`. -/
theorem ofReal_sMult_of_adm (hq : Fintype.card K % 4 = 1) {η : MulChar K ℂ} (hadm : η ^ 4 ≠ 1) :
    ((sMult hq η : ℝ) : ℂ) = (Paley.jacobiPhase K hq η + (Paley.jacobiPhase K hq η)⁻¹) / 2 := by
  rw [ofReal_sMult, Paley.Mellin.mellinAdjEig_eq_half_jacobiPhase_add_inv K hq hadm]

/-- `T_k(λ(η)) = (ζ_J(η)^k + ζ_J(η)^{-k}) / 2` on admissible characters. -/
theorem ofReal_chebT_sMult_of_adm (hq : Fintype.card K % 4 = 1) {η : MulChar K ℂ}
    (hadm : η ^ 4 ≠ 1) (k : ℕ) :
    (((Polynomial.Chebyshev.T ℝ (k : ℤ)).eval (sMult hq η) : ℝ) : ℂ) =
      (Paley.jacobiPhase K hq η ^ (k : ℤ) + Paley.jacobiPhase K hq η ^ (-(k : ℤ))) / 2 := by
  rw [ofReal_chebT_eval, ofReal_sMult_of_adm hq hadm,
    chebT_eval_half_add_inv _ (jacobiPhase_ne_zero hq hadm) k, zpow_neg, zpow_natCast, inv_pow]

/-- The ordered joint marginal of `lem:marginal` (`Mellin.MellinMarginalStmt`):
the average over admissible `η` of `U_m(h₀/2) U_n(h₁/2) ζ_J^σ`. -/
def margAvg (hq : Fintype.card K % 4 = 1) (m n : ℕ) (σ : ℤ) : ℂ :=
  ((admChars K).card : ℂ)⁻¹ * ∑ η ∈ admChars K,
    (Polynomial.Chebyshev.U ℂ (m : ℤ)).eval (Paley.mellinSignedSum K hq η / 2) *
      (Polynomial.Chebyshev.U ℂ (n : ℤ)).eval (Paley.mellinSignedSum K hq (η * chiC K) / 2) *
      Paley.jacobiPhase K hq η ^ σ

/-- Exact expansion of the trace average of `T_j(s) Φ_{a,b}` into four ordered joint marginals. -/
theorem ofReal_mean_chebT_phiMult (hq : Fintype.card K % 4 = 1) (j a b : ℕ) :
    (((((admChars K).card : ℝ)⁻¹ * ∑ η ∈ admChars K,
        (Polynomial.Chebyshev.T ℝ (j : ℤ)).eval (sMult hq η) * phiMult hq a b η : ℝ)) : ℂ) =
      (4 * (((a : ℂ) + 1) * ((b : ℂ) + 1)))⁻¹ *
        (margAvg hq a b j + margAvg hq a b (-j) + margAvg hq b a j + margAvg hq b a (-j)) := by
  set f : ℕ → ℕ → ℤ → MulChar K ℂ → ℂ := fun m n σ η =>
    (Polynomial.Chebyshev.U ℂ (m : ℤ)).eval (Paley.mellinSignedSum K hq η / 2) *
      (Polynomial.Chebyshev.U ℂ (n : ℤ)).eval (Paley.mellinSignedSum K hq (η * chiC K) / 2) *
      Paley.jacobiPhase K hq η ^ σ with hf
  have hterm : ∀ η ∈ admChars K,
      ((((Polynomial.Chebyshev.T ℝ (j : ℤ)).eval (sMult hq η) * phiMult hq a b η : ℝ)) : ℂ) =
        (4 * (((a : ℂ) + 1) * ((b : ℂ) + 1)))⁻¹ *
          (f a b j η + f a b (-j) η + f b a j η + f b a (-j) η) := by
    intro η hη
    have hadm : η ^ 4 ≠ 1 := (Finset.mem_filter.mp hη).2
    rw [Complex.ofReal_mul, ofReal_chebT_sMult_of_adm hq hadm, ofReal_phiMult hq a b η]
    simp only [hf]
    have h2 : (2 : ℂ) ≠ 0 := two_ne_zero
    have ha : (a : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero a
    have hb : (b : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero b
    field_simp
    ring
  rw [Complex.ofReal_mul, Complex.ofReal_sum, Finset.sum_congr rfl hterm, ← Finset.mul_sum,
    Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
  simp only [margAvg, hf]
  push_cast
  ring

/-- Joint trace-marginal bound from `lem:marginal`: for every `(j, a, b) ≠ (0, 0, 0)`,
`|avg_η T_j(λ(η)) Φ_{a,b}(η)| ≤ C (1 + j + a (a + 2) + b (b + 2)) / √q`, uniformly in `K`. -/
theorem abs_mean_chebT_phiMult_le_of_marginal (hmarg : Paley.Mellin.MellinMarginalStmt) :
    ∃ C : ℝ, 0 < C ∧ ∀ (K : Type) [Field K] [Fintype K] [DecidableEq K]
      (hq : Fintype.card K % 4 = 1) (j a b : ℕ), (j ≠ 0 ∨ a ≠ 0 ∨ b ≠ 0) →
      |((admChars K).card : ℝ)⁻¹ * ∑ η ∈ admChars K,
          (Polynomial.Chebyshev.T ℝ (j : ℤ)).eval (sMult hq η) * phiMult hq a b η| ≤
        C * (1 + (j : ℝ) + (a : ℝ) * (a + 2) + (b : ℝ) * (b + 2)) /
          Real.sqrt (Fintype.card K : ℝ) := by
  obtain ⟨C, hC, hall⟩ := hmarg
  refine ⟨C, hC, fun K _ _ _ hq j a b hjab => ?_⟩
  have hsq : 0 ≤ Real.sqrt (Fintype.card K : ℝ) := Real.sqrt_nonneg _
  by_cases hne : (admChars K).Nonempty
  · set Bd : ℝ := C * (((a : ℝ) + 1) * ((b : ℝ) + 1) *
        (1 + (j : ℝ) + (a : ℝ) * (a + 2) + (b : ℝ) * (b + 2))) /
        Real.sqrt (Fintype.card K : ℝ) with hBd
    have hM : ∀ (m n : ℕ) (σ : ℤ), (m ≠ 0 ∨ n ≠ 0 ∨ σ ≠ 0) →
        ‖margAvg hq m n σ‖ ≤ C * ((m + 1 : ℝ) * (n + 1 : ℝ) *
          (1 + (|σ| : ℝ) + (m : ℝ) * (m + 2) + (n : ℝ) * (n + 2))) /
          Real.sqrt (Fintype.card K : ℝ) := fun m n σ h => hall K hq hne m n σ h
    have hjz : ((j : ℤ) : ℝ) = (j : ℝ) := by push_cast; rfl
    have habs1 : (|((j : ℤ) : ℝ)|) = (j : ℝ) := by
      rw [hjz, abs_of_nonneg (Nat.cast_nonneg j)]
    have habs2 : (|((-(j : ℤ) : ℤ) : ℝ)|) = (j : ℝ) := by
      rw [Int.cast_neg, abs_neg, hjz, abs_of_nonneg (Nat.cast_nonneg j)]
    have hcond1 : a ≠ 0 ∨ b ≠ 0 ∨ (j : ℤ) ≠ 0 := by omega
    have hcond2 : a ≠ 0 ∨ b ≠ 0 ∨ (-(j : ℤ)) ≠ 0 := by omega
    have hcond3 : b ≠ 0 ∨ a ≠ 0 ∨ (j : ℤ) ≠ 0 := by omega
    have hcond4 : b ≠ 0 ∨ a ≠ 0 ∨ (-(j : ℤ)) ≠ 0 := by omega
    have h1 : ‖margAvg hq a b j‖ ≤ Bd := by
      refine (hM a b j hcond1).trans_eq ?_
      rw [habs1]
    have h2 : ‖margAvg hq a b (-j)‖ ≤ Bd := by
      refine (hM a b (-j) hcond2).trans_eq ?_
      rw [habs2]
    have h3 : ‖margAvg hq b a j‖ ≤ Bd := by
      refine (hM b a j hcond3).trans_eq ?_
      rw [habs1, hBd]
      ring
    have h4 : ‖margAvg hq b a (-j)‖ ≤ Bd := by
      refine (hM b a (-j) hcond4).trans_eq ?_
      rw [habs2, hBd]
      ring
    have hD : (0 : ℝ) < 4 * (((a : ℝ) + 1) * ((b : ℝ) + 1)) := by positivity
    rw [← Real.norm_eq_abs, ← Complex.norm_real, ofReal_mean_chebT_phiMult hq j a b, norm_mul,
      norm_inv]
    have hnorm : ‖(4 * (((a : ℂ) + 1) * ((b : ℂ) + 1)))‖ =
        4 * (((a : ℝ) + 1) * ((b : ℝ) + 1)) := by
      rw [show (4 * (((a : ℂ) + 1) * ((b : ℂ) + 1))) =
          ((4 * (((a : ℝ) + 1) * ((b : ℝ) + 1)) : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos hD]
    rw [hnorm]
    have hsum : ‖margAvg hq a b j + margAvg hq a b (-j) + margAvg hq b a j +
        margAvg hq b a (-j)‖ ≤ 4 * Bd := by
      have e1 := norm_add_le (margAvg hq a b j + margAvg hq a b (-j) + margAvg hq b a j)
        (margAvg hq b a (-j))
      have e2 := norm_add_le (margAvg hq a b j + margAvg hq a b (-j)) (margAvg hq b a j)
      have e3 := norm_add_le (margAvg hq a b j) (margAvg hq a b (-j))
      linarith
    calc (4 * (((a : ℝ) + 1) * ((b : ℝ) + 1)))⁻¹ * ‖_‖ ≤
          (4 * (((a : ℝ) + 1) * ((b : ℝ) + 1)))⁻¹ * (4 * Bd) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = C * (1 + (j : ℝ) + (a : ℝ) * (a + 2) + (b : ℝ) * (b + 2)) /
          Real.sqrt (Fintype.card K : ℝ) := by
        rw [hBd]
        field_simp
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty, mul_zero, abs_zero]
    exact div_nonneg (mul_nonneg hC.le (by positivity)) hsq

end JacobiPhase

/-! ## Section 5: finite-field marginals of the realization -/

section PrimeMarginals

theorem sqrt_card_zmod (p : ℕ) [Fact p.Prime] :
    Real.sqrt (Fintype.card (ZMod p) : ℝ) = Real.sqrt (p : ℝ) := by
  rw [ZMod.card]

/-- Every Mellin word `T_j(s_p) Φ_{a,b}` other than `1` has trace `O((1 + j + a² + b²) / √p)`,
uniformly in `p`, from `lem:marginal` alone. -/
theorem abs_sineCornerTrace_mel_le_of_marginal (hmarg : Paley.Mellin.MellinMarginalStmt) :
    ∃ C : ℝ, 0 < C ∧ ∀ (p : ℕ) [Fact p.Prime] (hp : p % 4 = 1) (g : MelWord),
      (g.1 ≠ 0 ∨ g.2.1 ≠ 0 ∨ g.2.2 ≠ 0) →
      |sineCornerTrace p hp ((primeRow5TrueRealization p hp).evalG .mel g)| ≤
        C * (1 + (g.1 : ℝ) + (g.2.1 : ℝ) * (g.2.1 + 2) + (g.2.2 : ℝ) * (g.2.2 + 2)) /
          Real.sqrt (p : ℝ) := by
  obtain ⟨C, hC, hall⟩ := abs_mean_chebT_phiMult_le_of_marginal hmarg
  refine ⟨C, hC, fun p _ hp g hg => ?_⟩
  rw [sineCornerTrace_primeRow5TrueRealization_mel, ← sqrt_card_zmod p]
  exact hall (ZMod p) (card_zmod_mod_four p hp) g.1 g.2.1 g.2.2 hg

/-- Base Chebyshev traces for all degrees: `|τ_p(T_k(s_p))| ≤ C (1 + k) / √p` for every `k ≥ 1`,
uniformly in `p`, from `lem:marginal` (the arcsine law of `s = Re ζ_J`). -/
theorem abs_sineCornerTrace_chebT_le_of_marginal (hmarg : Paley.Mellin.MellinMarginalStmt) :
    ∃ C : ℝ, 0 < C ∧ ∀ (p : ℕ) [Fact p.Prime] (hp : p % 4 = 1) (k : ℕ), 1 ≤ k →
      |sineCornerTrace p hp (evalChebT (primeSineCornerS p hp) k)| ≤
        C * (1 + (k : ℝ)) / Real.sqrt (p : ℝ) := by
  obtain ⟨C, hC, hall⟩ := abs_sineCornerTrace_mel_le_of_marginal hmarg
  refine ⟨C, hC, fun p _ hp k hk => ?_⟩
  have h := hall p hp (k, (0, 0)) (Or.inl (by omega))
  rw [primeRow5TrueRealization_evalG_mel] at h
  simp only [sineCornerPhi_zero_zero, mul_one, Nat.cast_zero, zero_mul, add_zero] at h
  exact h

/-- Base Chebyshev traces against the model: for every `k` and `13 ≤ p`,
`|τ_p(T_k(s_p)) - τ(T_k)| ≤ C (1 + k) / √p`, where `τ(T_k) = δ_{k,0}` is the arcsine moment of the
quartet base. -/
theorem abs_sineCornerTrace_evalB_sub_le_of_marginal (hmarg : Paley.Mellin.MellinMarginalStmt) :
    ∃ C : ℝ, 0 < C ∧ ∀ (p : ℕ) [Fact p.Prime] (hp : p % 4 = 1), 13 ≤ p → ∀ k : ℕ,
      |sineCornerTrace p hp ((primeRow5TrueRealization p hp).evalB k) - quartetTau (chebT k)| ≤
        C * (1 + (k : ℝ)) / Real.sqrt (p : ℝ) := by
  obtain ⟨C, hC, hall⟩ := abs_sineCornerTrace_chebT_le_of_marginal hmarg
  refine ⟨C, hC, fun p _ hp hp13 k => ?_⟩
  rw [primeRow5TrueRealization_evalB]
  cases k with
  | zero =>
    rw [sineCornerTrace_chebT_zero hp hp13, sub_self, abs_zero]
    exact div_nonneg (mul_nonneg hC.le (by positivity)) (Real.sqrt_nonneg _)
  | succ n =>
    rw [quartetTau_chebT_succ, sub_zero]
    exact hall p hp (n + 1) (by omega)

/-- Single-letter Mellin centering in the finite-field realization: for every Mellin word `g`,
`|τ_p(g - E(g))| ≤ C (1 + j + a (a + 2) + b (b + 2)) / √p`, from `lem:marginal`. -/
theorem abs_sineCornerTrace_evalCentered_mel_le_of_marginal
    (hmarg : Paley.Mellin.MellinMarginalStmt) :
    ∃ C : ℝ, 0 < C ∧ ∀ (p : ℕ) [Fact p.Prime] (hp : p % 4 = 1) (g : MelWord),
      |sineCornerTrace p hp (evalCentered (primeRow5TrueRealization p hp) .mel g)| ≤
        C * (1 + (g.1 : ℝ) + (g.2.1 : ℝ) * (g.2.1 + 2) + (g.2.2 : ℝ) * (g.2.2 + 2)) /
          Real.sqrt (p : ℝ) := by
  obtain ⟨C, hC, hall⟩ := abs_sineCornerTrace_mel_le_of_marginal hmarg
  refine ⟨C, hC, fun p _ hp g => ?_⟩
  have hnn : 0 ≤ C * (1 + (g.1 : ℝ) + (g.2.1 : ℝ) * (g.2.1 + 2) + (g.2.2 : ℝ) * (g.2.2 + 2)) /
      Real.sqrt (p : ℝ) := div_nonneg (mul_nonneg hC.le (by positivity)) (Real.sqrt_nonneg _)
  rw [evalCentered, evalExp]
  by_cases h0 : g.2.1 = 0 ∧ g.2.2 = 0
  · have hexp : (row5TrueSymbolicSystem).expSide .mel g = [(1, g.1)] := by
      change melWordExp g = _
      simp only [melWordExp, h0, and_self, ↓reduceIte]
    rw [hexp]
    simp only [evalLin_cons, evalLin_nil, one_smul, add_zero]
    have hΦ : sineCornerPhi p hp g.2.1 g.2.2 = 1 := by
      rw [h0.1, h0.2]
      exact sineCornerPhi_zero_zero p hp
    rw [primeRow5TrueRealization_evalG_mel, hΦ, mul_one,
      primeRow5TrueRealization_evalB, sub_self, map_zero, abs_zero]
    exact hnn
  · have hexp : (row5TrueSymbolicSystem).expSide .mel g = [] := by
      change melWordExp g = _
      simp only [melWordExp, h0, ↓reduceIte]
    rw [hexp, evalLin_nil, sub_zero]
    exact hall p hp g (by tauto)

/-- Unconditional base traces at degrees `1` and `2` (`Row5FiniteFieldChart`). -/
theorem abs_sineCornerTrace_evalB_one_two (p : ℕ) [Fact p.Prime] (hp : p % 4 = 1)
    (hp13 : 13 ≤ p) :
    sineCornerTrace p hp ((primeRow5TrueRealization p hp).evalB 0) = quartetTau (chebT 0) ∧
    |sineCornerTrace p hp ((primeRow5TrueRealization p hp).evalB 1) - quartetTau (chebT 1)| ≤
      3 / (2 * Real.sqrt (p : ℝ)) ∧
    |sineCornerTrace p hp ((primeRow5TrueRealization p hp).evalB 2) - quartetTau (chebT 2)| ≤
      3 / Real.sqrt (p : ℝ) + 1 / (p : ℝ) := by
  refine ⟨sineCornerTrace_chebT_zero hp hp13, abs_sineCornerTrace_chebT_one_sub_le hp hp13, ?_⟩
  exact abs_sineCornerTrace_chebT_two_sub_le hp hp13

/-- Unconditional Mellin marginals for `T₀(s) Φ_{a,b}` with `0 < a + b ≤ 2`. -/
theorem abs_sineCornerTrace_mel_low (p : ℕ) [Fact p.Prime] (hp : p % 4 = 1) (a b : ℕ)
    (hab2 : a + b ≤ 2) (hab : a ≠ 0 ∨ b ≠ 0) :
    |sineCornerTrace p hp ((primeRow5TrueRealization p hp).evalG .mel (0, (a, b)))| ≤
      24 * (1 + (a : ℝ) * (a + 2) + (b : ℝ) * (b + 2)) / Real.sqrt p := by
  rw [primeRow5TrueRealization_evalG_mel]
  simp only [evalChebT_zero, one_mul]
  exact abs_sineCornerTrace_sineCornerPhi_le_low p hp a b hab2 hab

end PrimeMarginals

/-! ## Section 6: Row 5 (`0.68634297`) on the true symbolic system -/

section Row5

/-- Table 1 Row 5 (`0.68634297 < 1/√2`, beating Hanson–Petridis) on the true symbolic system
`row5TrueSymbolicSystem`, with the finite-field side fully instantiated by the exact realization
`primeRow5TrueRealization` (its `P`, `P T₂(s) P` and `Φ_{1,0}` evaluations are discharged here).
The remaining hypotheses are the model side (a tracial amalgamated free-product realization `Rmod`
of the same symbolic system in `M` with the quartet base, generator and freeness laws) and the
finite-field marginal hypothesis `hmarg_alt`, whose content is (i) base marginals, now proved for
all degrees from `lem:marginal` (`abs_sineCornerTrace_evalB_sub_le_of_marginal`), (ii) generator
marginals, proved on the Mellin side from `lem:marginal`
(`abs_sineCornerTrace_evalCentered_mel_le_of_marginal`) and open on the deterministic side for
`P`-words of length `≥ 2`, and (iii) the centered cyclically alternating word bound, which is
open. -/
theorem paleyCliqueConst_lt_c68634297_of_trueSymbolic
    {M : Type*} [NormedRing M] [NormedAlgebra ℝ M] [CompleteSpace M]
    (L : quartetSymModel.dom →ₐ[ℝ] M) (hL : Continuous L)
    (C : M →L[ℝ] quartetSymModel.dom) (Sfree : Subalgebra ℝ M)
    (Y : M) (hY : Y ∈ Sfree) (hSfree : IsClosed (Sfree : Set M))
    (hbase_free : ∀ b, L (baseEmbed quartetSymModel b) ∈ Sfree)
    (hfix : ∀ a, C (L a) = a)
    (hbimod : ∀ a z b, C (L a * z * L b) = a * C z * b)
    (hfree_red : ∀ z, ReducedWord L C quartetSymModel.E Sfree z → C z = 0)
    (hcenter : ∀ g : B,
      ‖g‖ < Quartet.semicircleCauchy β₆ (2 * β₆ + 1) →
      quartetSymModel.E (C (centeredResolvent
        (Y - L (baseEmbed quartetSymModel (baseRTransform (avgCumulant β₆) g)))
        (L (baseEmbed quartetSymModel g)))) = 0)
    (htrM : ∀ x y : M,
      quartetTau (quartetSymModel.E (C (x * y))) =
        quartetTau (quartetSymModel.E (C (y * x))))
    (Rmod : Realization row5TrueSymbolicSystem M)
    (hRmod_PT2P : Rmod.evalG .det detWordPT2P = L quartetSymPT2P)
    (hRmod_P : Rmod.evalG .det detWordP = L quartetSymModel.projection)
    (hRmod_Phi10 : row5ScaleY (Quartet.qParamB : ℝ) • Rmod.evalG .mel melWordPhi10 = Y)
    (hmod_single : ∀ (s : Side) (g : row5TrueSymbolicSystem.Gen s),
      quartetTau (quartetSymModel.E (C (evalCentered Rmod s g))) = 0)
    (hmod_free : ∀ u : List (Sigma row5TrueSymbolicSystem.Gen), IsCyclicallyAlternating u →
      quartetTau (quartetSymModel.E (C (evalCenteredWord Rmod u))) = 0)
    (hmarg_alt : ∀ K' : ℝ, 0 < K' → ∃ C₀ : ℝ, 0 < C₀ ∧ ∃ A₀ : ℝ, 0 < A₀ ∧
      ∃ N : ℕ, ∀ (p : ℕ) [Fact p.Prime], N ≤ p → ∀ (hp : p % 4 = 1) (_hp13 : 13 ≤ p),
        ∀ j : ℕ, 1 ≤ j → (j : ℝ) ≤ K' * Real.log (Real.log p) →
          let Lmax := 2 * j + 1
          let Dmax := Lmax * max (row5TrueSymbolicSystem.degG .det detWordPT2P)
            (max (row5TrueSymbolicSystem.degG .det detWordP)
              (row5TrueSymbolicSystem.degG .mel melWordPhi10))
          let err := (p : ℝ) ^ (-(1 / 2 : ℝ)) * Real.exp (C₀ * (1 + (j : ℝ)) ^ A₀)
          (∀ b : row5TrueSymbolicSystem.Base, row5TrueSymbolicSystem.degB b ≤ Dmax →
            |sineCornerTrace p hp ((primeRow5TrueRealization p hp).evalB b) -
              quartetTau (quartetSymModel.E (C (Rmod.evalB b)))| ≤ err) ∧
          (∀ (s : Side) (g : row5TrueSymbolicSystem.Gen s),
            row5TrueSymbolicSystem.degG s g ≤ Dmax →
            |sineCornerTrace p hp ((primeRow5TrueRealization p hp).evalG s g) -
              quartetTau (quartetSymModel.E (C (Rmod.evalG s g)))| ≤ err) ∧
          (∀ u : List (Sigma row5TrueSymbolicSystem.Gen),
            IsCyclicallyAlternating u → u.length ≤ Lmax →
              totalDeg row5TrueSymbolicSystem u ≤ Dmax →
            |sineCornerTrace p hp (evalCenteredWord (primeRow5TrueRealization p hp) u)| ≤
              err)) :
    paleyCliqueConst < ((68634297 / 100000000 : ℝ) : EReal) :=
  paleyCliqueConst_lt_c68634297_of_symAmalgModel_scaled_basis L hL C Sfree Y hY hSfree
    hbase_free hfix hbimod hfree_red hcenter htrM row5TrueSymbolicSystem detWordPT2P detWordP
    melWordPhi10 Rmod hRmod_PT2P hRmod_P hRmod_Phi10 hmod_single hmod_free
    (fun p _ hp _ => primeRow5TrueRealization p hp)
    (fun p _ hp _ => primeRow5TrueRealization_PT2P p hp)
    (fun p _ hp _ => primeRow5TrueRealization_P p hp)
    (fun p _ hp _ => primeRow5TrueRealization_Phi10 p hp)
    hmarg_alt

end Row5

end Paley.FreeProb.Row5TrueSymbolicBridge
