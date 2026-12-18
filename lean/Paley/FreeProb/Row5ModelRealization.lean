/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.FreeProb.Row5AmalgFreeProduct
public import Paley.FreeProb.Row5SineDiagonalization
import Mathlib.Tactic

/-!
# The true Row 5 symbolic system realized in the concrete amalgamated free product

for the Row 5 amalgamated model (the manuscript lines 1208–1335).
It realizes `Row5SineDiagonalization.row5TrueSymbolicSystem` directly in the concrete tracial
reduced amalgamated free product `Row5AmalgFreeProduct.Row5AmalgAlg`.

* Section 1 (`GenericRealization`): `genRow5Realization`, a `Realization` of
 `row5SymbolicSystem innerExp` in any `ℝ`-algebra from a base element `u`, a deterministic
 generator `P`, and a Mellin family obeying the Clebsch–Gordan rule and commuting with every
 `T_j(u)`. This is the construction of `Row5TrueSymbolicBridge.row5Realization`, restated here
 so that this module does not depend on that one.
* Section 2 (`MellinBasis`): the symmetric Chebyshev-II basis `melPhi a b = Φ_{a,b}(h₀, h₁)` in
 `MelAlg`, its Clebsch–Gordan product rule, `melPhi 1 0 = melPhi10`, and the orthogonality
 `melExpect (melPhi a b) = 0` for `(a, b) ≠ (0, 0)` from `integral_semicircle_symChebBasis`.
* Section 3 (`ModelRealization`): `row5AmalgTrueRealization`, with base `T_k ↦ L(T_k)`,
 deterministic words `↦ L(T_{j₀} P T_{j₁} ⋯ P T_{j_k})`, and Mellin words
 `↦ T_j Φ_{a,b}(h₀, h₁)` inside `row5AmalgSfree`; the identities for `P`, `P T₂ P`, `Φ_{1,0}`.
* Section 4 (`ModelCentering`): every centered deterministic letter is `L y` with `E y = 0`,
 every centered Mellin letter lies in `row5AmalgSfree` with vanishing expectation, so every
 alternating word of length at least `2` is killed by `row5AmalgC`
 (`row5AmalgC_evalCenteredWord_of_alternating`). This gives `hmod_single` and `hmod_free`.
* Section 5 (`Row5`): `paleyCliqueConst_lt_c68634297_of_pure_finiteField_marginals`, Row 5
 (`0.68634297`) with every model and operator-algebraic hypothesis discharged. What remains is the
 finite-field realization `Rp` with its `P`, `P T₂ P`, `Φ_{1,0}` identities (built by
 `Row5TrueSymbolicBridge.primeRow5TrueRealization`) and the finite-field bounds `hmarg_alt`.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

noncomputable section

namespace Paley.FreeProb.Row5ModelRealization

open Paley.Tree Paley.Tree.Realization Paley.FreeProb Paley.FreeProb.Row5SineSpaceModel
open Paley.FreeProb.AmalgamatedCentering Paley.FreeProb.Row5SineDiagonalization
open Paley.FreeProb.Row5AmalgFreeProduct

local notation "B" => ContinuousMap Base ℝ
local notation "A" => quartetSymModel.dom

/-! ## Section 1: a realization of `row5SymbolicSystem` from commuting generators -/

section GenericRealization

variable {R : Type*} [Ring R] [Algebra ℝ R]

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
theorem evalLin_evalChebT_detExpOfInner (innerExp : List ℕ → List (ℝ × ℕ)) (u : R)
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
theorem evalChebT_comm_evalLin (u : R) (b : ℕ) (L : List (ℝ × ℕ)) :
    evalChebT u b * evalLin (evalChebT u) L = evalLin (evalChebT u) L * evalChebT u b := by
  rw [evalLin_mul_left, evalLin_mul_right]
  exact evalLin_congr fun t _ => evalChebT_comm u b t.2

/-- Realization of `row5SymbolicSystem innerExp` in any `ℝ`-algebra from a base element `u`,
a deterministic generator `P`, and a Mellin family `Φ` obeying the Clebsch–Gordan rule
`symChebMulTerms` and commuting with every `T_j(u)`. The base is `T_j(u)`, the deterministic
words are `T_{j₀}(u) P T_{j₁}(u) ⋯ P T_{j_k}(u)`, and the Mellin words are `T_j(u) Φ_{a,b}`. -/
def genRow5Realization (innerExp : List ℕ → List (ℝ × ℕ))
    (h_l1 : ∀ mid, l1Weight (innerExp mid) ≤ 1)
    (h_deg : ∀ mid t, t ∈ innerExp mid → t.2 ≤ mid.sum + mid.length + 1)
    (u P : R) (Φ : ℕ → ℕ → R)
    (hΦ : ∀ a b c d, Φ a b * Φ c d =
      evalLin (fun t : ℕ × ℕ => Φ t.1 t.2) (symChebMulTerms (a, b) (c, d)))
    (hcomm : ∀ j a b, evalChebT u j * Φ a b = Φ a b * evalChebT u j) :
    Realization (row5SymbolicSystem innerExp h_l1 h_deg) R where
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

/-! ## Section 2: the symmetric Chebyshev-II Mellin basis `Φ_{a,b}(h₀, h₁)` in `MelAlg` -/

section MellinBasis

/-- The symmetric Chebyshev-II basis element `Φ_{a,b}(h₀, h₁)` in `MelAlg`, evaluated at the two
semicircle coordinates of `Base × [-2, 2]²`. -/
def melPhi (a b : ℕ) : MelAlg where
  toFun p := symChebBasis a b p.2.1.val p.2.2.val
  continuous_toFun := by
    have h0 := melH0.continuous
    have h1 := melH1.continuous
    exact ((((continuous_chebUHalf a).comp h0).mul ((continuous_chebUHalf b).comp h1)).add
      (((continuous_chebUHalf b).comp h0).mul ((continuous_chebUHalf a).comp h1))).div_const _

theorem melPhi_apply (a b : ℕ) (p : MellinDom) :
    melPhi a b p = symChebBasis a b p.2.1.val p.2.2.val := rfl

theorem evalLin_continuousMap_apply {α X : Type*} [TopologicalSpace X] (f : α → C(X, ℝ))
    (L : List (ℝ × α)) (x : X) :
    evalLin f L x = evalLin (fun a => f a x) L := by
  induction L with
  | nil => simp
  | cons t ts ih => simp [ih]

/-- The Clebsch–Gordan product rule for `Φ_{a,b}` in `MelAlg`. -/
theorem melPhi_mul (a b c d : ℕ) :
    melPhi a b * melPhi c d =
      evalLin (fun t : ℕ × ℕ => melPhi t.1 t.2) (symChebMulTerms (a, b) (c, d)) := by
  ext p
  rw [evalLin_continuousMap_apply, evalLin_real_eq_sum, _root_.mul_apply, melPhi_apply,
    melPhi_apply]
  exact (symChebMulTerms_eval (a, b) (c, d) _ _).symm

theorem melPhi_zero_zero : melPhi 0 0 = 1 := by
  ext p
  exact symChebBasis_zero_zero _ _

theorem melPhi_one_zero : melPhi 1 0 = melPhi10 := by
  ext p
  change symChebBasis 1 0 p.2.1.val p.2.2.val = (1 / 4 : ℝ) * (p.2.1.val + p.2.2.val)
  have h := half_add_eq_two_mul_symChebBasis p.2.1.val p.2.2.val
  linarith

/-- Orthogonality: `E_S(Φ_{a,b}) = 0` unless `(a, b) = (0, 0)`. -/
theorem melExpect_melPhi_of_ne {a b : ℕ} (hab : ¬(a = 0 ∧ b = 0)) :
    melExpect (melPhi a b) = 0 := by
  ext s
  change melExpectFun (melPhi a b) s = 0
  unfold melExpectFun
  have hI : Set.uIcc (-2 : ℝ) 2 = Set.Icc (-2 : ℝ) 2 := Set.uIcc_of_le (by norm_num)
  have hcongr :
      (∫ u in (-2 : ℝ)..2,
        (∫ v in (-2 : ℝ)..2, melPhi a b (s, (clamp2 u, clamp2 v)) *
          Quartet.semicircleDensity v) * Quartet.semicircleDensity u) =
      ∫ u in (-2 : ℝ)..2,
        (∫ v in (-2 : ℝ)..2, symChebBasis a b u v * Quartet.semicircleDensity v) *
          Quartet.semicircleDensity u := by
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [hI] at hu
    have hin : (∫ v in (-2 : ℝ)..2, melPhi a b (s, (clamp2 u, clamp2 v)) *
          Quartet.semicircleDensity v) =
        ∫ v in (-2 : ℝ)..2, symChebBasis a b u v * Quartet.semicircleDensity v := by
      refine intervalIntegral.integral_congr fun v hv => ?_
      rw [hI] at hv
      simp only [melPhi_apply, clamp2_val_of_mem hu, clamp2_val_of_mem hv]
    simp only [hin]
  rw [hcongr, integral_semicircle_symChebBasis, ite_eq_right hab]

/-- Exact conditional expectation of a Mellin word: `E_S(T_j Φ_{a,b}) = melWordExp`. -/
theorem melExpect_melWord (g : MelWord) :
    melExpect (melBaseEmbed (chebT g.1) * melPhi g.2.1 g.2.2) =
      evalLin chebT (melWordExp g) := by
  rw [melExpect_mul_iota, melWordExp]
  by_cases h0 : g.2.1 = 0 ∧ g.2.2 = 0
  · rw [ite_eq_left h0, h0.1, h0.2, melPhi_zero_zero, melExpect_one]
    simp
  · rw [ite_eq_right h0, melExpect_melPhi_of_ne h0]
    simp

end MellinBasis

/-! ## Section 3: the realization in the concrete amalgamated free product -/

section ModelRealization

/-- The base generator `s = L(baseCoord)` inside `Row5AmalgAlg`. -/
abbrev row5AmalgU : Row5AmalgAlg := row5AmalgL (baseEmbed quartetSymModel baseCoord)

/-- The Mellin generator `Φ_{a,b}(h₀, h₁)` inside `row5AmalgSfree`. -/
def row5AmalgPhi (a b : ℕ) : Row5AmalgAlg := row5AmalgSMap (melPhi a b)

theorem row5AmalgPhi_mem_Sfree (a b : ℕ) : row5AmalgPhi a b ∈ row5AmalgSfree :=
  ⟨melPhi a b, rfl⟩

theorem row5AmalgPhi_one_zero : row5AmalgPhi 1 0 = row5AmalgPhi10 := by
  rw [row5AmalgPhi, melPhi_one_zero, row5AmalgPhi10]

theorem evalChebT_algHom {R₁ R₂ : Type*} [Ring R₁] [Algebra ℝ R₁] [Ring R₂] [Algebra ℝ R₂]
    (f : R₁ →ₐ[ℝ] R₂) (s : R₁) (j : ℕ) : evalChebT (f s) j = f (evalChebT s j) := by
  unfold evalChebT
  exact Polynomial.aeval_algHom_apply f s _

theorem evalDetTail_algHom {R₁ R₂ : Type*} [Ring R₁] [Algebra ℝ R₁] [Ring R₂] [Algebra ℝ R₂]
    (f : R₁ →ₐ[ℝ] R₂) (s P : R₁) (l : List ℕ) :
    evalDetTail (f s) (f P) l = f (evalDetTail s P l) := by
  induction l with
  | nil => simp [evalDetTail]
  | cons j rest ih => simp [evalDetTail, ih, evalChebT_algHom]

theorem evalDetWord_algHom {R₁ R₂ : Type*} [Ring R₁] [Algebra ℝ R₁] [Ring R₂] [Algebra ℝ R₂]
    (f : R₁ →ₐ[ℝ] R₂) (s P : R₁) (w : DetWord) :
    evalDetWord (f s) (f P) w = f (evalDetWord s P w) := by
  simp [evalDetWord, evalDetTail_algHom, evalChebT_algHom]

theorem evalChebT_row5AmalgU (j : ℕ) :
    evalChebT row5AmalgU j = row5AmalgL (baseEmbed quartetSymModel (chebT j)) := by
  rw [evalChebT_algHom, evalChebT_baseEmbed_quartetSym]

theorem evalChebT_row5AmalgU_eq_SMap (j : ℕ) :
    evalChebT row5AmalgU j = row5AmalgSMap (melBaseEmbed (chebT j)) := by
  rw [evalChebT_row5AmalgU, row5AmalgL_baseEmbed_eq_SMap]

theorem row5AmalgPhi_mul (a b c d : ℕ) :
    row5AmalgPhi a b * row5AmalgPhi c d =
      evalLin (fun t : ℕ × ℕ => row5AmalgPhi t.1 t.2) (symChebMulTerms (a, b) (c, d)) := by
  rw [row5AmalgPhi, row5AmalgPhi, ← map_mul, melPhi_mul]
  exact map_evalLin row5AmalgSMap.toLinearMap _ _

theorem evalChebT_row5AmalgU_comm_phi (j a b : ℕ) :
    evalChebT row5AmalgU j * row5AmalgPhi a b = row5AmalgPhi a b * evalChebT row5AmalgU j := by
  rw [evalChebT_row5AmalgU_eq_SMap, row5AmalgPhi, ← map_mul, ← map_mul, mul_comm]

/-- The true Row 5 symbolic system realized in the concrete tracial amalgamated free product
`Row5AmalgAlg`: base `T_k ↦ L(T_k)`, deterministic words
`T_{j₀} P T_{j₁} ⋯ P T_{j_k} ↦ L(T_{j₀}(s) P T_{j₁}(s) ⋯ P T_{j_k}(s))`, and Mellin words
`T_j Φ_{a,b} ↦ L(T_j) Φ_{a,b}(h₀, h₁)` with `Φ_{a,b}(h₀, h₁) ∈ row5AmalgSfree`. -/
def row5AmalgTrueRealization : Realization row5TrueSymbolicSystem Row5AmalgAlg :=
  genRow5Realization detInnerExp detInnerExp_l1
    (fun mid t ht => (detInnerExp_deg mid t ht).trans (by omega))
    row5AmalgU (row5AmalgL quartetSymModel.projection) row5AmalgPhi
    row5AmalgPhi_mul evalChebT_row5AmalgU_comm_phi

theorem row5AmalgTrueRealization_evalB (k : ℕ) :
    row5AmalgTrueRealization.evalB k = row5AmalgL (baseEmbed quartetSymModel (chebT k)) :=
  evalChebT_row5AmalgU k

theorem row5AmalgTrueRealization_evalG_det (w : DetWord) :
    row5AmalgTrueRealization.evalG .det w =
      row5AmalgL (evalDetWord (baseEmbed quartetSymModel baseCoord)
        quartetSymModel.projection w) :=
  evalDetWord_algHom row5AmalgL _ _ w

theorem row5AmalgTrueRealization_evalG_mel (g : MelWord) :
    row5AmalgTrueRealization.evalG .mel g =
      row5AmalgSMap (melBaseEmbed (chebT g.1) * melPhi g.2.1 g.2.2) := by
  change evalChebT row5AmalgU g.1 * row5AmalgPhi g.2.1 g.2.2 = _
  rw [evalChebT_row5AmalgU_eq_SMap, row5AmalgPhi, map_mul]

theorem row5AmalgTrueRealization_P :
    row5AmalgTrueRealization.evalG .det detWordP = row5AmalgL quartetSymModel.projection := by
  rw [row5AmalgTrueRealization_evalG_det, evalDetWord_quartetSym_P]

theorem row5AmalgTrueRealization_PT2P :
    row5AmalgTrueRealization.evalG .det detWordPT2P = row5AmalgL quartetSymPT2P := by
  rw [row5AmalgTrueRealization_evalG_det, evalDetWord_quartetSym_PT2P]

theorem row5AmalgTrueRealization_Phi10 :
    row5AmalgTrueRealization.evalG .mel melWordPhi10 = row5AmalgPhi10 := by
  change evalChebT row5AmalgU 0 * row5AmalgPhi 1 0 = _
  rw [evalChebT_zero, one_mul, row5AmalgPhi_one_zero]

end ModelRealization

/-! ## Section 4: centering in the model, `hmod_single` and `hmod_free` -/

section ModelCentering

local notation "R₅" => row5AmalgTrueRealization

/-- Reduced alternating words of `Row5AmalgAlg`, which `row5AmalgC` kills. -/
abbrev Row5Reduced (z : Row5AmalgAlg) : Prop :=
  ReducedWord row5AmalgL row5AmalgC quartetSymModel.E row5AmalgSfree z

theorem evalLin_row5AmalgTrueRealization_evalB (L : List (ℝ × ℕ)) :
    evalLin row5AmalgTrueRealization.evalB L =
      row5AmalgL (baseEmbed quartetSymModel (evalLin chebT L)) := by
  have h1 : baseEmbed quartetSymModel (evalLin chebT L) =
      evalLin (fun k => baseEmbed quartetSymModel (chebT k)) L :=
    map_evalLin (baseEmbed quartetSymModel).toLinearMap chebT L
  have h2 : row5AmalgL (evalLin (fun k => baseEmbed quartetSymModel (chebT k)) L) =
      evalLin (fun k => row5AmalgL (baseEmbed quartetSymModel (chebT k))) L :=
    map_evalLin row5AmalgL.toLinearMap _ L
  rw [h1, h2]
  exact evalLin_congr fun t _ => row5AmalgTrueRealization_evalB t.2

theorem row5AmalgC_evalExp (s : Side) (g : row5TrueSymbolicSystem.Gen s) :
    row5AmalgC (evalExp R₅ s g) =
      baseEmbed quartetSymModel (evalLin chebT (row5TrueSymbolicSystem.expSide s g)) := by
  rw [evalExp, evalLin_row5AmalgTrueRealization_evalB, row5AmalgC_L]

/-- The centered deterministic element `x - E(x)` of a deterministic word `x`. -/
def detCenteredElt (w : DetWord) : A :=
  evalDetWord (baseEmbed quartetSymModel baseCoord) quartetSymModel.projection w -
    baseEmbed quartetSymModel (quartetSymModel.E
      (evalDetWord (baseEmbed quartetSymModel baseCoord) quartetSymModel.projection w))

theorem quartetSymE_detCenteredElt (w : DetWord) : quartetSymModel.E (detCenteredElt w) = 0 := by
  rw [detCenteredElt, map_sub, baseEmbed_retract, sub_self]

theorem evalCentered_det_eq (w : DetWord) :
    evalCentered R₅ .det w = row5AmalgL (detCenteredElt w) := by
  rw [evalCentered, evalExp, row5AmalgTrueRealization_evalG_det]
  change _ - evalLin row5AmalgTrueRealization.evalB (detExpOfInner detInnerExp w) = _
  rw [evalLin_row5AmalgTrueRealization_evalB, ← quartetSymE_evalDetWord_eq_detExpOfInner,
    detCenteredElt, map_sub]

/-- The centered Mellin element `f - E_S(f)` of a Mellin word `f = T_j Φ_{a,b}`. -/
def melCenteredElt (g : MelWord) : MelAlg :=
  melBaseEmbed (chebT g.1) * melPhi g.2.1 g.2.2 -
    melBaseEmbed (melExpect (melBaseEmbed (chebT g.1) * melPhi g.2.1 g.2.2))

theorem melExpect_melCenteredElt (g : MelWord) : melExpect (melCenteredElt g) = 0 := by
  rw [melCenteredElt, map_sub, melExpect_iota, sub_self]

theorem evalCentered_mel_eq (g : MelWord) :
    evalCentered R₅ .mel g = row5AmalgSMap (melCenteredElt g) := by
  rw [evalCentered, evalExp, row5AmalgTrueRealization_evalG_mel]
  change _ - evalLin row5AmalgTrueRealization.evalB (melWordExp g) = _
  rw [evalLin_row5AmalgTrueRealization_evalB, row5AmalgL_baseEmbed_eq_SMap, ← melExpect_melWord,
    melCenteredElt, map_sub]

theorem evalCentered_mel_mem (g : MelWord) : evalCentered R₅ .mel g ∈ row5AmalgSfree := by
  rw [evalCentered_mel_eq]
  exact ⟨_, rfl⟩

theorem quartetSymE_row5AmalgC_evalCentered_mel (g : MelWord) :
    quartetSymModel.E (row5AmalgC (evalCentered R₅ .mel g)) = 0 := by
  rw [evalCentered_mel_eq, row5AmalgC_SMap, baseEmbed_retract, melExpect_melCenteredElt]

/-- **Single-letter centering** in the model: `τ(E(C(g - E_s(g)))) = 0` for every generator. -/
theorem row5Amalg_hmod_single (s : Side) (g : row5TrueSymbolicSystem.Gen s) :
    quartetTau (quartetSymModel.E (row5AmalgC (evalCentered R₅ s g))) = 0 := by
  cases s with
  | det => rw [evalCentered_det_eq, row5AmalgC_L, quartetSymE_detCenteredElt, map_zero]
  | mel => rw [quartetSymE_row5AmalgC_evalCentered_mel, map_zero]

/-- Shape of a product of centered letters that begins with a Mellin letter: a reduced word,
possibly followed by one centered deterministic letter. -/
def ModelShape (x : Row5AmalgAlg) : Prop :=
  Row5Reduced x ∨ ∃ z y, Row5Reduced z ∧ quartetSymModel.E y = 0 ∧ x = z * row5AmalgL y

theorem modelShape_melHead : ∀ (g : row5TrueSymbolicSystem.Gen .mel)
    (rest : List (Sigma row5TrueSymbolicSystem.Gen)),
    IsAlternating (⟨.mel, g⟩ :: rest) →
      ModelShape (evalCenteredWord R₅ (⟨.mel, g⟩ :: rest))
  | g, [], _ => by
    left
    change Row5Reduced (evalCentered R₅ .mel g * 1)
    rw [mul_one]
    exact .single (evalCentered_mel_mem g) (quartetSymE_row5AmalgC_evalCentered_mel g)
  | g, [⟨.det, w⟩], _ => by
    right
    refine ⟨_, _, .single (evalCentered_mel_mem g) (quartetSymE_row5AmalgC_evalCentered_mel g),
      quartetSymE_detCenteredElt w, ?_⟩
    change evalCentered R₅ .mel g * (evalCentered R₅ .det w * 1) = _
    rw [mul_one, evalCentered_det_eq]
  | g, ⟨.det, w⟩ :: ⟨.mel, g'⟩ :: rest, h => by
    have hS := evalCentered_mel_mem g
    have hc := quartetSymE_row5AmalgC_evalCentered_mel g
    have hd := quartetSymE_detCenteredElt w
    change ModelShape (evalCentered R₅ .mel g *
      (evalCentered R₅ .det w * evalCenteredWord R₅ (⟨.mel, g'⟩ :: rest)))
    rw [evalCentered_det_eq, ← mul_assoc]
    rcases modelShape_melHead g' rest h.2.2 with hz | ⟨z, y, hz, hy, heq⟩
    · exact Or.inl (.step hS hc hd hz)
    · refine Or.inr ⟨_, y, .step hS hc hd hz, hy, ?_⟩
      rw [heq]
      simp only [mul_assoc]
  | g, ⟨.det, w⟩ :: ⟨.det, w'⟩ :: rest, h => (h.2.1 rfl).elim
  | g, ⟨.mel, g'⟩ :: rest, h => (h.1 rfl).elim

theorem row5AmalgC_mul_L (z : Row5AmalgAlg) (y : A) :
    row5AmalgC (z * row5AmalgL y) = row5AmalgC z * y := by
  have h := row5AmalgC_bimod 1 z y
  rwa [map_one, one_mul, one_mul] at h

theorem row5AmalgC_L_mul (y : A) (z : Row5AmalgAlg) :
    row5AmalgC (row5AmalgL y * z) = y * row5AmalgC z := by
  have h := row5AmalgC_bimod y z 1
  rwa [map_one, mul_one, mul_one] at h

theorem row5AmalgC_of_modelShape {x : Row5AmalgAlg} (hx : ModelShape x) : row5AmalgC x = 0 := by
  rcases hx with hx | ⟨z, y, hz, _, rfl⟩
  · exact row5AmalgC_reducedWord x hx
  · rw [row5AmalgC_mul_L, row5AmalgC_reducedWord z hz, zero_mul]

/-- **Freeness in the model**: `row5AmalgC` kills every alternating product of at least two
centered letters. -/
theorem row5AmalgC_evalCenteredWord_of_alternating :
    ∀ (u : List (Sigma row5TrueSymbolicSystem.Gen)), IsAlternating u → 2 ≤ u.length →
      row5AmalgC (evalCenteredWord R₅ u) = 0
  | [], _, hl => absurd hl (by simp)
  | [_], _, hl => absurd hl (by simp)
  | ⟨.mel, g⟩ :: rest, h, _ => row5AmalgC_of_modelShape (modelShape_melHead g rest h)
  | ⟨.det, w⟩ :: ⟨.mel, g⟩ :: rest, h, _ => by
    change row5AmalgC (evalCentered R₅ .det w * evalCenteredWord R₅ (⟨.mel, g⟩ :: rest)) = 0
    rw [evalCentered_det_eq, row5AmalgC_L_mul,
      row5AmalgC_of_modelShape (modelShape_melHead g rest h.2), mul_zero]
  | ⟨.det, _⟩ :: ⟨.det, _⟩ :: _, h, _ => (h.1 rfl).elim

/-- **Cyclically alternating centering** in the model (`hmod_free`). -/
theorem row5Amalg_hmod_free (u : List (Sigma row5TrueSymbolicSystem.Gen))
    (hu : IsCyclicallyAlternating u) :
    quartetTau (quartetSymModel.E (row5AmalgC (evalCenteredWord R₅ u))) = 0 := by
  rw [row5AmalgC_evalCenteredWord_of_alternating u hu.1 hu.two_le_length, EA_zero,
    map_zero]

/-- Model traces of base elements are the explicit traces `τ(T_k)`. -/
theorem row5Amalg_trace_evalB (k : ℕ) :
    quartetTau (quartetSymModel.E (row5AmalgC (row5AmalgTrueRealization.evalB k))) =
      quartetTau (chebT k) := by
  rw [row5AmalgTrueRealization_evalB, row5AmalgC_L, baseEmbed_retract]

/-- Model traces of generators are the explicit traces `τ(E_s(g))` of the symbolic rule. -/
theorem row5Amalg_trace_evalG (s : Side) (g : row5TrueSymbolicSystem.Gen s) :
    quartetTau (quartetSymModel.E (row5AmalgC (row5AmalgTrueRealization.evalG s g))) =
      quartetTau (evalLin chebT (row5TrueSymbolicSystem.expSide s g)) := by
  have h := row5Amalg_hmod_single s g
  rw [evalCentered, map_sub, map_sub, map_sub, sub_eq_zero] at h
  rw [h, row5AmalgC_evalExp, baseEmbed_retract]

end ModelCentering

/-! ## Section 5: Row 5 with every model hypothesis discharged -/

section Row5

/-- Row 5 (`0.68634297`, beating Hanson–Petridis) on the concrete realization
`row5AmalgTrueRealization`: the model hypotheses `hmod_single`, `hmod_free` and the model
identities for `P T₂ P`, `P`, `Φ_{1,0}` are all discharged, leaving the finite-field realization
`Rp` and the finite-field bounds `hmarg_alt` in the format of
`paleyCliqueConst_lt_c68634297_of_finite_sineCorner_scaled_centering`. -/
theorem paleyCliqueConst_lt_c68634297_of_finiteField_realization
    (Rp : ∀ (p : ℕ) [Fact p.Prime] (hp : p % 4 = 1), 13 ≤ p →
      Realization row5TrueSymbolicSystem (PrimeSineCorner p hp))
    (hRp_PT2P : ∀ (p : ℕ) [Fact p.Prime] (hp : p % 4 = 1) (hp13 : 13 ≤ p),
      (Rp p hp hp13).evalG .det detWordPT2P = primeSineCornerPT2P p hp)
    (hRp_P : ∀ (p : ℕ) [Fact p.Prime] (hp : p % 4 = 1) (hp13 : 13 ≤ p),
      (Rp p hp hp13).evalG .det detWordP = primeSineCornerSignProj p hp)
    (hRp_Phi10 : ∀ (p : ℕ) [Fact p.Prime] (hp : p % 4 = 1) (hp13 : 13 ≤ p),
      (Rp p hp hp13).evalG .mel melWordPhi10 = primeSineCornerPhi10 p hp)
    (hmarg_alt : ∀ K' : ℝ, 0 < K' → ∃ C₀ : ℝ, 0 < C₀ ∧ ∃ A₀ : ℝ, 0 < A₀ ∧
      ∃ N : ℕ, ∀ (p : ℕ) [Fact p.Prime], N ≤ p → ∀ (hp : p % 4 = 1) (hp13 : 13 ≤ p),
        ∀ j : ℕ, 1 ≤ j → (j : ℝ) ≤ K' * Real.log (Real.log p) →
          let Lmax := 2 * j + 1
          let Dmax := Lmax * max (row5TrueSymbolicSystem.degG .det detWordPT2P)
            (max (row5TrueSymbolicSystem.degG .det detWordP)
              (row5TrueSymbolicSystem.degG .mel melWordPhi10))
          let err := (p : ℝ) ^ (-(1 / 2 : ℝ)) * Real.exp (C₀ * (1 + (j : ℝ)) ^ A₀)
          (∀ b : row5TrueSymbolicSystem.Base, row5TrueSymbolicSystem.degB b ≤ Dmax →
            |sineCornerTrace p hp ((Rp p hp hp13).evalB b) -
              quartetTau (quartetSymModel.E
                (row5AmalgC (row5AmalgTrueRealization.evalB b)))| ≤ err) ∧
          (∀ (s : Side) (g : row5TrueSymbolicSystem.Gen s),
            row5TrueSymbolicSystem.degG s g ≤ Dmax →
            |sineCornerTrace p hp ((Rp p hp hp13).evalG s g) -
              quartetTau (quartetSymModel.E
                (row5AmalgC (row5AmalgTrueRealization.evalG s g)))| ≤ err) ∧
          (∀ u : List (Sigma row5TrueSymbolicSystem.Gen),
            IsCyclicallyAlternating u → u.length ≤ Lmax →
              totalDeg row5TrueSymbolicSystem u ≤ Dmax →
            |sineCornerTrace p hp (evalCenteredWord (Rp p hp hp13) u)| ≤ err)) :
    paleyCliqueConst < ((68634297 / 100000000 : ℝ) : EReal) :=
  paleyCliqueConst_lt_c68634297_of_finite_sineCorner_scaled_centering
    row5TrueSymbolicSystem detWordPT2P detWordP melWordPhi10 row5AmalgTrueRealization
    row5AmalgTrueRealization_PT2P row5AmalgTrueRealization_P row5AmalgTrueRealization_Phi10
    row5Amalg_hmod_single row5Amalg_hmod_free Rp hRp_PT2P hRp_P hRp_Phi10 hmarg_alt

/-- **Row 5 (`0.68634297`) from pure finite-field marginals.** Every model and
operator-algebraic hypothesis is eliminated, and the model traces in `hmarg_alt` are replaced
by their explicit values: `τ(T_b)` for base elements and `τ(E_s(g))` of the symbolic rule
(`detExpOfInner detInnerExp` on the deterministic side, `melWordExp` on the Mellin side) for
generators. What remains is the finite-field realization `Rp` with its exact `P T₂ P`, `P`,
`Φ_{1,0}` identities, which `Row5TrueSymbolicBridge.primeRow5TrueRealization` provides, and the
finite-field bounds on marginals and on centered cyclically alternating words. -/
theorem paleyCliqueConst_lt_c68634297_of_pure_finiteField_marginals
    (Rp : ∀ (p : ℕ) [Fact p.Prime] (hp : p % 4 = 1), 13 ≤ p →
      Realization row5TrueSymbolicSystem (PrimeSineCorner p hp))
    (hRp_PT2P : ∀ (p : ℕ) [Fact p.Prime] (hp : p % 4 = 1) (hp13 : 13 ≤ p),
      (Rp p hp hp13).evalG .det detWordPT2P = primeSineCornerPT2P p hp)
    (hRp_P : ∀ (p : ℕ) [Fact p.Prime] (hp : p % 4 = 1) (hp13 : 13 ≤ p),
      (Rp p hp hp13).evalG .det detWordP = primeSineCornerSignProj p hp)
    (hRp_Phi10 : ∀ (p : ℕ) [Fact p.Prime] (hp : p % 4 = 1) (hp13 : 13 ≤ p),
      (Rp p hp hp13).evalG .mel melWordPhi10 = primeSineCornerPhi10 p hp)
    (hmarg_alt : ∀ K' : ℝ, 0 < K' → ∃ C₀ : ℝ, 0 < C₀ ∧ ∃ A₀ : ℝ, 0 < A₀ ∧
      ∃ N : ℕ, ∀ (p : ℕ) [Fact p.Prime], N ≤ p → ∀ (hp : p % 4 = 1) (hp13 : 13 ≤ p),
        ∀ j : ℕ, 1 ≤ j → (j : ℝ) ≤ K' * Real.log (Real.log p) →
          let Lmax := 2 * j + 1
          let Dmax := Lmax * max (row5TrueSymbolicSystem.degG .det detWordPT2P)
            (max (row5TrueSymbolicSystem.degG .det detWordP)
              (row5TrueSymbolicSystem.degG .mel melWordPhi10))
          let err := (p : ℝ) ^ (-(1 / 2 : ℝ)) * Real.exp (C₀ * (1 + (j : ℝ)) ^ A₀)
          (∀ b : ℕ, b ≤ Dmax →
            |sineCornerTrace p hp ((Rp p hp hp13).evalB b) - quartetTau (chebT b)| ≤ err) ∧
          (∀ (s : Side) (g : row5TrueSymbolicSystem.Gen s),
            row5TrueSymbolicSystem.degG s g ≤ Dmax →
            |sineCornerTrace p hp ((Rp p hp hp13).evalG s g) -
              quartetTau (evalLin chebT (row5TrueSymbolicSystem.expSide s g))| ≤ err) ∧
          (∀ u : List (Sigma row5TrueSymbolicSystem.Gen),
            IsCyclicallyAlternating u → u.length ≤ Lmax →
              totalDeg row5TrueSymbolicSystem u ≤ Dmax →
            |sineCornerTrace p hp (evalCenteredWord (Rp p hp hp13) u)| ≤ err)) :
    paleyCliqueConst < ((68634297 / 100000000 : ℝ) : EReal) := by
  refine paleyCliqueConst_lt_c68634297_of_finiteField_realization Rp hRp_PT2P hRp_P hRp_Phi10 ?_
  intro K' hK'
  obtain ⟨C₀, hC₀, A₀, hA₀, N, hN⟩ := hmarg_alt K' hK'
  refine ⟨C₀, hC₀, A₀, hA₀, N, ?_⟩
  intro p _ hNp hp hp13 j hj hjK
  obtain ⟨h1, h2, h3⟩ := hN p hNp hp hp13 j hj hjK
  refine ⟨fun b hb => ?_, fun s g hg => ?_, h3⟩
  · rw [row5Amalg_trace_evalB]
    exact h1 b hb
  · rw [row5Amalg_trace_evalG]
    exact h2 s g hg

end Row5

end Paley.FreeProb.Row5ModelRealization
