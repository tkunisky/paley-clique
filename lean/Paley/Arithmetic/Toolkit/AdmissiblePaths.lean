/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.Toolkit.CofactorTransport
public import Paley.Arithmetic.LegendreHasse
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.RingTheory.Polynomial.Chebyshev

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Paley.Arithmetic.LegendreSecondMoment
import Paley.Arithmetic.MellinRankBound

/-!
# Admissible Open-Path Words, Full-Torus Realization, and Gap-Constrained Appendix C Descent

This module resolves the structural bridge between the abstract local-monodromy layer in
`Paley.Arithmetic.AppendixACofactorTransport` and the full statement of Lemma 10.1
(`lem:restricted`) and Theorem 12.1 (`thm:open`):

1. **Exact admissible open-path words (`AdmissiblePaths`):** defines the full open-path alphabet
 (`DetLetter` = Klein masks, mark permutations, and conference step `U`; `OpenLetter` =
 deterministic letters, ordinary insertions `U_{d-1}(V/2)` with `d ≥ 2`, and Mellin insertions
 `E_{a,b} = U_a(h₀/2) U_b(h₁/2)` with `a + b > 0`), computes the exact semidirect-product
 normal form `detNormalForm` of deterministic gaps, defines `isOutsideMaskPermGap` and
 `isOutsidePairStabGap` (connecting directly to `StabilizerStripping.stripStabilizer`), defines
 `AdmissibleOpenPath`, refutes consecutive ordinary insertions `[.ordinary 2, .ordinary 2]`
 (and arbitrary mask/permutation-only ordinary gaps and pair-stabilizer Mellin gaps), verifies
 that unlike neighbors require no gap, proves the reversal-vs-adjoint transport
 theorems (`exists_admissible_not_admissible_reverse`, `admissibleOpenPath_adj_iff`, and
 `AdmissibleChronological`), and establishes prefix/subpath/complexity lemmas.
2. **Concrete full-torus matrix realization (`ConcreteMatrixRealization`):** realizes every
 `OpenPath` concretely as a matrix `evalOpenPath K hq w` on the **full torus `Kˣ`** (NOT
 compressed to `Spectral.localSet K`, matching), with nontrivial diagonal
 masks `maskMat`, mark-permutation matrices `permTorusMat`, conference step `confTorusOp`,
 Chebyshev `U_{d-1}(V/2)` diagonal matrices `ordinaryOp`, and exact multiplicative-convolution
 Mellin operators `mellinOp`. Proves exact composition-order and transpose compatibility
 (`evalOpenPath_transpose`, `applyOpenPathVec_eq_evalOpenPath_reverse_mulVec`), operator-norm
 bounds `matOpNormLe_evalOpenPath`, exact traces on `[]`, `[.ordinary 2]`, and `regWordP02`
 (`openPathNormTrace_regWordP02_eq`, `abs_openPathNormTrace_regWordP02_le`), and the regression suite showing `[.mellin 1 0, .det (.mask false true), .mellin 1 0]` is admissible,
 its `d₁` mask is genuinely non-identity (`0` at `1` and `-1` at nonsquare shifts), and its
 realization differs from `mellinOp(1,0)^2`.
3. **Full `lem:pull` pullback (affine AND period-four oscillatory rays), `(2, 2)` preparation,
 `(3, 2)` gap descent, and field-uniform `ArithmeticAppendixAData` (`GapConstrainedDescent`):**
 proves eventually-affine pullback nonvanishing (`mellinPullback_eq_zero_on_balanced_iff`,
 `pullbackOpenPath_nonvanishing`), extends `lem:pull` to period-four oscillatory rays with
 positive 2-adic valuation gap (`OscillatoryOrAffineTail`,
 `mellinPullback_nonvanishing_oscOrAffine`, `pullbackOpenPath_nonvanishing_oscOrAffine`,
 matching), formalizes prepared `(2, 2)` separation and gap-transported
 `(3, 2)` descent across all `412 = 409 + 3` cones, and packages the field-uniform, provably
 non-vacuous `ArithmeticAppendixAData w r₀` interface (verified inhabited on the admissible path
 `[.ordinary 2]`) proving `openPathNormTrace_bound_of_arithmetic_data`.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Arithmetic.AppendixAAdmissible

open Paley.Arithmetic MonodromyRecord StabilizerStripping AppendixACofactor
open scoped Matrix

/-! ## Section 1: Exact Admissible Open-Path Words and Mandatory Gap Predicates -/

section AdmissiblePaths

/-- Deterministic letters in an open path (, ):
- `mask b₀ b₁`: Klein-group diagonal mask `d₀^{b₀} d₁^{b₁}`, where `d₀(x) = χ(x)` and
 `d₁(x) = χ(1 - x)` (`(false, false) = 1`, `(true, false) = d₀`, `(false, true) = d₁`,
 `(true, true) = d₀ d₁`),
- `perm π`: permutation of the three reference marks `Quartet.refMark = (∞, 0, 1)`,
- `confStep`: the conference step `U` / `Spectral.localX`. -/
inductive DetLetter
  | mask (b₀ b₁ : Bool)
  | perm (π : Equiv.Perm (Fin 3))
  | confStep

/-- Full alphabet of an Appendix C open path : deterministic letters,
ordinary Chebyshev insertions `U_{d-1}(V/2)` (`d ≥ 2`), and Mellin insertions
`E_{a,b} = U_a(h₀/2) U_b(h₁/2)` (`a + b > 0`). -/
inductive OpenLetter
  | det (l : DetLetter)
  | ordinary (d : ℕ)
  | mellin (a b : ℕ)

/-- An open-path word over the full Appendix C alphabet. -/
abbrev OpenPath := List OpenLetter

/-! ### Exact semidirect-product normal form of deterministic words -/

/-- Bijection from `LocalMonodromy` marks `(0, 1, ∞)` to `Quartet.refMark = (∞, 0, 1)`. -/
def lmToRef : Equiv.Perm (Fin 3) :=
  ⟨fun i => match i with | 0 => 1 | 1 => 2 | 2 => 0,
   fun i => match i with | 0 => 2 | 1 => 0 | 2 => 1,
   by intro i; fin_cases i <;> rfl,
   by intro i; fin_cases i <;> rfl⟩

/-- Conjugate a `Quartet.refMark` permutation `π` to a `LocalMonodromy` mark permutation on
`(0, 1, ∞)`. -/
def permToLM (π : Equiv.Perm (Fin 3)) : Equiv.Perm (Fin 3) :=
  lmToRef.trans (π.trans lmToRef.symm)

theorem permToLM_one : permToLM (1 : Equiv.Perm (Fin 3)) = 1 := by
  ext i
  simp [permToLM]

theorem permToLM_mul (π₁ π₂ : Equiv.Perm (Fin 3)) :
    permToLM (π₁ * π₂) = permToLM π₁ * permToLM π₂ := by
  ext i
  simp [permToLM, Equiv.Perm.mul_apply]

theorem permToLM_inv (π : Equiv.Perm (Fin 3)) :
    permToLM π⁻¹ = (permToLM π)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← permToLM_mul, inv_mul_cancel, permToLM_one]

/-- The pair-chart inversion `R_j` (`j(x) = 1/x`), swapping `∞ ↔ 0` and fixing `1`. -/
def permRj : Equiv.Perm (Fin 3) := Equiv.swap 0 1

/-- The reflection `R_r` (`r(x) = 1 - x`), fixing `∞` and swapping `0 ↔ 1`. -/
def permRr : Equiv.Perm (Fin 3) := Equiv.swap 1 2

/-- The composite 3-cycle mark permutation `R_{jr} = R_j ∘ R_r` (`permRj * permRr`). -/
def permRjr : Equiv.Perm (Fin 3) := permRj * permRr

private theorem permRj_apply_two : permRj 2 = 2 :=
  Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)

private theorem permRj_apply_one : permRj 1 = 0 := Equiv.swap_apply_right 0 1

private theorem permRr_apply_two : permRr 2 = 1 := Equiv.swap_apply_right 1 2

private theorem permRr_apply_one : permRr 1 = 2 := Equiv.swap_apply_left 1 2

private theorem permRr_apply_zero : permRr 0 = 0 :=
  Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)

/-- Bitwise XOR on `Fin 4`, realizing both Klein four-group mask multiplication and mask
conjugation on the four conference involutions `{T₀, T₁, T₂, T₃}`. -/
def xorFin4 (a b : Fin 4) : Fin 4 :=
  ⟨(a.val ^^^ b.val) % 4, Nat.mod_lt _ (by decide)⟩

/-- Encode a Klein-group mask `(b₀, b₁)` (`d₀^{b₀} d₁^{b₁}`) as an `evenSign` index in `Fin 4`:
`0 = 1`, `1 = d₁`, `2 = d₀`, `3 = d₀ d₁`. -/
def maskToFin4 (b₀ b₁ : Bool) : Fin 4 :=
  match b₀, b₁ with
  | false, false => 0
  | false, true => 1
  | true, false => 2
  | true, true => 3

/-- Left conjugation action of a mark permutation `π` on the Klein four-group of even masks
(indexed by `evenSign : Fin 4 → Fin 3 → Fin 3`). -/
def actMask (π : Equiv.Perm (Fin 3)) (m : Fin 4) : Fin 4 :=
  match m with
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => ⟨(permToLM π 0).val + 1, by omega⟩
  | ⟨2, _⟩ => ⟨(permToLM π 1).val + 1, by omega⟩
  | ⟨3, _⟩ => ⟨(permToLM π 2).val + 1, by omega⟩

/-- Left conjugation action of a mark permutation `π` on the four conference involutions
`{T₀, T₁, T₂, T₃}` (indexed by `oddSign : Fin 4 → Fin 3 → Fin 3`). -/
def actConf (π : Equiv.Perm (Fin 3)) (a : Fin 4) : Fin 4 :=
  match a with
  | ⟨0, _⟩ => ⟨2 - (permToLM π 2).val, by omega⟩
  | ⟨1, _⟩ => ⟨2 - (permToLM π 1).val, by omega⟩
  | ⟨2, _⟩ => ⟨2 - (permToLM π 0).val, by omega⟩
  | ⟨3, _⟩ => 3

theorem xorFin4_zero_left (a : Fin 4) : xorFin4 0 a = a := by
  revert a; decide

theorem xorFin4_zero_right (a : Fin 4) : xorFin4 a 0 = a := by
  revert a; decide

theorem xorFin4_assoc (a b c : Fin 4) :
    xorFin4 (xorFin4 a b) c = xorFin4 a (xorFin4 b c) := by
  revert a b c; decide

theorem xorFin4_self (a : Fin 4) : xorFin4 a a = 0 := by
  revert a; decide

theorem actMask_one (m : Fin 4) : actMask 1 m = m := by
  fin_cases m <;> simp [actMask, permToLM_one]

theorem actConf_one (a : Fin 4) : actConf 1 a = a := by
  fin_cases a <;> simp [actConf, permToLM_one]

private theorem actMask_step_aux (f : Fin 3 → Fin 3) (k : Fin 3) :
    (⟨(f k).val + 1, by omega⟩ : Fin 4) =
      match (⟨k.val + 1, by omega⟩ : Fin 4) with
      | ⟨0, _⟩ => 0
      | ⟨1, _⟩ => ⟨(f 0).val + 1, by omega⟩
      | ⟨2, _⟩ => ⟨(f 1).val + 1, by omega⟩
      | ⟨3, _⟩ => ⟨(f 2).val + 1, by omega⟩ := by
  fin_cases k <;> rfl

theorem actMask_mul (π₁ π₂ : Equiv.Perm (Fin 3)) (m : Fin 4) :
    actMask (π₁ * π₂) m = actMask π₁ (actMask π₂ m) := by
  fin_cases m
  · rfl
  · simp only [actMask, permToLM_mul, Equiv.Perm.mul_apply]
    exact actMask_step_aux (permToLM π₁) (permToLM π₂ 0)
  · simp only [actMask, permToLM_mul, Equiv.Perm.mul_apply]
    exact actMask_step_aux (permToLM π₁) (permToLM π₂ 1)
  · simp only [actMask, permToLM_mul, Equiv.Perm.mul_apply]
    exact actMask_step_aux (permToLM π₁) (permToLM π₂ 2)

private theorem actConf_step_aux (f : Fin 3 → Fin 3) (k : Fin 3) :
    (⟨2 - (f k).val, by omega⟩ : Fin 4) =
      match (⟨2 - k.val, by omega⟩ : Fin 4) with
      | ⟨0, _⟩ => ⟨2 - (f 2).val, by omega⟩
      | ⟨1, _⟩ => ⟨2 - (f 1).val, by omega⟩
      | ⟨2, _⟩ => ⟨2 - (f 0).val, by omega⟩
      | ⟨3, _⟩ => 3 := by
  fin_cases k <;> rfl

theorem actConf_mul (π₁ π₂ : Equiv.Perm (Fin 3)) (a : Fin 4) :
    actConf (π₁ * π₂) a = actConf π₁ (actConf π₂ a) := by
  fin_cases a
  · simp only [actConf, permToLM_mul, Equiv.Perm.mul_apply]
    exact actConf_step_aux (permToLM π₁) (permToLM π₂ 2)
  · simp only [actConf, permToLM_mul, Equiv.Perm.mul_apply]
    exact actConf_step_aux (permToLM π₁) (permToLM π₂ 1)
  · simp only [actConf, permToLM_mul, Equiv.Perm.mul_apply]
    exact actConf_step_aux (permToLM π₁) (permToLM π₂ 0)
  · rfl

private theorem actMask_xorFin4_fin (x₀ x₁ x₂ : Fin 3) (h01 : x₀ ≠ x₁) (h02 : x₀ ≠ x₂)
    (h12 : x₁ ≠ x₂) (m₁ m₂ : Fin 4) :
    let am : Fin 4 → Fin 4
      | ⟨0, _⟩ => 0
      | ⟨1, _⟩ => ⟨x₀.val + 1, by omega⟩
      | ⟨2, _⟩ => ⟨x₁.val + 1, by omega⟩
      | ⟨3, _⟩ => ⟨x₂.val + 1, by omega⟩
    am (xorFin4 m₁ m₂) = xorFin4 (am m₁) (am m₂) := by
  revert x₀ x₁ x₂ h01 h02 h12 m₁ m₂
  decide

theorem actMask_xorFin4 (π : Equiv.Perm (Fin 3)) (m₁ m₂ : Fin 4) :
    actMask π (xorFin4 m₁ m₂) = xorFin4 (actMask π m₁) (actMask π m₂) :=
  actMask_xorFin4_fin (permToLM π 0) (permToLM π 1) (permToLM π 2)
    ((permToLM π).injective.ne (by decide)) ((permToLM π).injective.ne (by decide))
    ((permToLM π).injective.ne (by decide)) m₁ m₂

private theorem actConf_xorFin4_fin (x₀ x₁ x₂ : Fin 3) (h01 : x₀ ≠ x₁) (h02 : x₀ ≠ x₂)
    (h12 : x₁ ≠ x₂) (m a : Fin 4) :
    let am : Fin 4 → Fin 4
      | ⟨0, _⟩ => 0
      | ⟨1, _⟩ => ⟨x₀.val + 1, by omega⟩
      | ⟨2, _⟩ => ⟨x₁.val + 1, by omega⟩
      | ⟨3, _⟩ => ⟨x₂.val + 1, by omega⟩
    let ac : Fin 4 → Fin 4
      | ⟨0, _⟩ => ⟨2 - x₂.val, by omega⟩
      | ⟨1, _⟩ => ⟨2 - x₁.val, by omega⟩
      | ⟨2, _⟩ => ⟨2 - x₀.val, by omega⟩
      | ⟨3, _⟩ => 3
    ac (xorFin4 m a) = xorFin4 (am m) (ac a) := by
  revert x₀ x₁ x₂ h01 h02 h12 m a
  decide

theorem actConf_xorFin4 (π : Equiv.Perm (Fin 3)) (m a : Fin 4) :
    actConf π (xorFin4 m a) = xorFin4 (actMask π m) (actConf π a) :=
  actConf_xorFin4_fin (permToLM π 0) (permToLM π 1) (permToLM π 2)
    ((permToLM π).injective.ne (by decide)) ((permToLM π).injective.ne (by decide))
    ((permToLM π).injective.ne (by decide)) m a

/-- Canonical semidirect-product normal form `T_{w₁} ⋯ T_{w_k} · mask(m) · R_π` of a
deterministic word (, ). -/
structure DetNormalForm where
  /-- Reduced chronological conference word in `{T₀, T₁, T₂, T₃}`. -/
  confWord : List (Fin 4)
  /-- Accumulated Klein-group mask (`0 = 1`, `1 = d₁`, `2 = d₀`, `3 = d₀ d₁`). -/
  mask : Fin 4
  /-- Accumulated mark permutation in `S₃`. -/
  perm : Equiv.Perm (Fin 3)

/-- Identity deterministic normal form. -/
def detNormalFormOne : DetNormalForm := ⟨[], 0, 1⟩

/-- Semidirect-product multiplication on `DetNormalForm`. -/
def detNormalFormMul (nf₁ nf₂ : DetNormalForm) : DetNormalForm where
  confWord :=
    reduceWord (nf₁.confWord ++ nf₂.confWord.map (fun a => xorFin4 nf₁.mask (actConf nf₁.perm a)))
  mask := xorFin4 nf₁.mask (actMask nf₁.perm nf₂.mask)
  perm := nf₁.perm * nf₂.perm

/-- Normal form of a single deterministic letter. -/
def detNormalFormOfLetter : DetLetter → DetNormalForm
  | .mask b₀ b₁ => ⟨[], maskToFin4 b₀ b₁, 1⟩
  | .perm π => ⟨[], 0, π⟩
  | .confStep => ⟨[0], 0, 1⟩

/-- Evaluate a deterministic word to its canonical normal form. -/
def detNormalForm : List DetLetter → DetNormalForm
  | [] => detNormalFormOne
  | l :: g => detNormalFormMul (detNormalFormOfLetter l) (detNormalForm g)

private theorem reduceStep_reduceWord_append (a : Fin 4) (u v : List (Fin 4)) :
    reduceStep a (reduceWord (u ++ v)) = reduceWord ((a :: u) ++ v) := rfl

private theorem reduceWord_append_reduceWord_right (u v : List (Fin 4)) :
    reduceWord (u ++ reduceWord v) = reduceWord (u ++ v) := by
  induction u with
  | nil => simp [reduceWord_eq_of_reduced (reduceWord_reduced v)]
  | cons a u ih =>
    simp only [List.cons_append, reduceWord, ih]

private theorem reduceWord_reduceWord_append_left (u v : List (Fin 4)) :
    reduceWord (reduceWord u ++ v) = reduceWord (u ++ v) := by
  induction u with
  | nil => simp [reduceWord]
  | cons a u ih =>
    rw [reduceWord, List.cons_append, reduceWord, ← ih]
    cases hu : reduceWord u with
    | nil => simp [reduceStep, reduceWord]
    | cons b rest =>
      simp only [reduceStep]
      split_ifs with hab
      · subst hab
        exact (reduceWord_cons_self a (rest ++ v)).symm
      · simp only [List.cons_append, reduceWord]
        rfl

private theorem reduceWord_map_bijective (f : Fin 4 → Fin 4) (hf : Function.Injective f)
    (w : List (Fin 4)) :
    (reduceWord w).map f = reduceWord (w.map f) := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    simp only [List.map_cons, reduceWord, ← ih]
    cases hw : reduceWord w with
    | nil => simp [reduceStep]
    | cons b rest =>
      simp only [List.map_cons, reduceStep]
      by_cases hab : a = b
      · subst hab; simp
      · have hne : f a ≠ f b := fun h => hab (hf h)
        simp [hab, hne]

private theorem actConf_injective (π : Equiv.Perm (Fin 3)) :
    Function.Injective (actConf π) := by
  intro a b h
  have h2 := congrArg (actConf π⁻¹) h
  rw [← actConf_mul, ← actConf_mul, inv_mul_cancel, actConf_one, actConf_one] at h2
  exact h2

private theorem xorFin4_injective (m : Fin 4) : Function.Injective (xorFin4 m) := by
  intro a b h
  have h2 := congrArg (xorFin4 m) h
  rw [← xorFin4_assoc, ← xorFin4_assoc, xorFin4_self, xorFin4_zero_left, xorFin4_zero_left] at h2
  exact h2

theorem detNormalFormMul_one_left (nf : DetNormalForm) (hred : ReducedWord nf.confWord) :
    detNormalFormMul detNormalFormOne nf = nf := by
  rcases nf with ⟨w, m, π⟩
  dsimp only [detNormalFormMul, detNormalFormOne]
  have hmap : w.map (fun a => xorFin4 0 (actConf 1 a)) = w := by
    simp [actConf_one, xorFin4_zero_left]
  rw [List.nil_append, hmap, reduceWord_eq_of_reduced hred, actMask_one, xorFin4_zero_left,
    one_mul]

theorem detNormalFormMul_one_right (nf : DetNormalForm) (hred : ReducedWord nf.confWord) :
    detNormalFormMul nf detNormalFormOne = nf := by
  rcases nf with ⟨w, m, π⟩
  dsimp only [detNormalFormMul, detNormalFormOne]
  have ham : actMask π 0 = 0 := rfl
  simp only [List.map_nil, List.append_nil, reduceWord_eq_of_reduced hred, ham,
    xorFin4_zero_right, mul_one]

theorem detNormalFormMul_assoc (nf₁ nf₂ nf₃ : DetNormalForm) :
    detNormalFormMul (detNormalFormMul nf₁ nf₂) nf₃ =
      detNormalFormMul nf₁ (detNormalFormMul nf₂ nf₃) := by
  rcases nf₁ with ⟨w₁, m₁, π₁⟩
  rcases nf₂ with ⟨w₂, m₂, π₂⟩
  rcases nf₃ with ⟨w₃, m₃, π₃⟩
  dsimp only [detNormalFormMul]
  congr 1
  · have hinj : Function.Injective (fun a => xorFin4 m₁ (actConf π₁ a)) :=
      (xorFin4_injective m₁).comp (actConf_injective π₁)
    rw [reduceWord_reduceWord_append_left, reduceWord_map_bijective _ hinj,
      reduceWord_append_reduceWord_right, List.map_append, List.map_map, List.append_assoc]
    congr 2
    congr 1
    apply List.map_congr_left
    intro a _
    simp only [Function.comp_apply, actConf_xorFin4, actConf_mul, xorFin4_assoc]
  · rw [actMask_xorFin4, actMask_mul, xorFin4_assoc]

theorem detNormalForm_reduced (g : List DetLetter) :
    ReducedWord (detNormalForm g).confWord := by
  cases g with
  | nil => trivial
  | cons l rest => exact reduceWord_reduced _

theorem detNormalForm_append (g₁ g₂ : List DetLetter) :
    detNormalForm (g₁ ++ g₂) = detNormalFormMul (detNormalForm g₁) (detNormalForm g₂) := by
  induction g₁ with
  | nil =>
    simpa [detNormalForm] using (detNormalFormMul_one_left _ (detNormalForm_reduced g₂)).symm
  | cons l g₁ ih =>
    simp only [List.cons_append, detNormalForm, ih, detNormalFormMul_assoc]

/-! ### Letterwise adjoint and group inverse on `DetNormalForm` -/

/-- Letterwise transpose (adjoint) on `DetLetter`: inverts mark permutations and fixes
self-adjoint masks and conference steps. -/
def DetLetter.adj : DetLetter → DetLetter
  | .mask b₀ b₁ => .mask b₀ b₁
  | .perm π => .perm π⁻¹
  | .confStep => .confStep

theorem DetLetter.adj_involutive (l : DetLetter) : l.adj.adj = l := by
  cases l <;> simp [DetLetter.adj]

/-- Adjoint (reversed, letterwise-transposed) deterministic word. -/
def detPathAdj (g : List DetLetter) : List DetLetter :=
  (g.map DetLetter.adj).reverse

theorem detPathAdj_nil : detPathAdj [] = [] := rfl

theorem detPathAdj_cons (l : DetLetter) (g : List DetLetter) :
    detPathAdj (l :: g) = detPathAdj g ++ [l.adj] := by
  simp [detPathAdj]

theorem detPathAdj_append (g₁ g₂ : List DetLetter) :
    detPathAdj (g₁ ++ g₂) = detPathAdj g₂ ++ detPathAdj g₁ := by
  simp [detPathAdj]

theorem detPathAdj_involutive (g : List DetLetter) : detPathAdj (detPathAdj g) = g := by
  simp [detPathAdj, List.map_reverse, List.map_map, Function.comp_def, DetLetter.adj_involutive]

/-- Exact group inverse in the semidirect-product normal form `DetNormalForm`. -/
def detNormalFormInv (nf : DetNormalForm) : DetNormalForm where
  confWord := nf.confWord.reverse.map (fun a => actConf nf.perm⁻¹ (xorFin4 nf.mask a))
  mask := actMask nf.perm⁻¹ nf.mask
  perm := nf.perm⁻¹

private theorem reduceWord_append_reverse (w : List (Fin 4)) :
    reduceWord (w ++ w.reverse) = [] := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [List.cons_append, List.reverse_cons, ← List.append_assoc, reduceWord,
      ← reduceWord_reduceWord_append_left (w ++ w.reverse) [a], ih, List.nil_append]
    simp [reduceWord, reduceStep]

theorem detNormalFormInv_involutive (nf : DetNormalForm) :
    detNormalFormInv (detNormalFormInv nf) = nf := by
  rcases nf with ⟨w, m, π⟩
  dsimp only [detNormalFormInv]
  have h1 :
      (w.reverse.map (fun a => actConf π⁻¹ (xorFin4 m a))).reverse.map
          (fun a => actConf π⁻¹⁻¹ (xorFin4 (actMask π⁻¹ m) a)) = w := by
    rw [← List.map_reverse, List.reverse_reverse, List.map_map]
    have hcomp :
        (fun a => actConf π⁻¹⁻¹ (xorFin4 (actMask π⁻¹ m) a)) ∘
          (fun a => actConf π⁻¹ (xorFin4 m a)) = id := by
      funext a
      simp only [Function.comp_apply, id_eq, inv_inv, actConf_xorFin4, ← actMask_mul,
        ← actConf_mul, mul_inv_cancel, actMask_one, actConf_one, ← xorFin4_assoc, xorFin4_self,
        xorFin4_zero_left]
    rw [hcomp, List.map_id]
  have h2 : actMask π⁻¹⁻¹ (actMask π⁻¹ m) = m := by
    rw [inv_inv, ← actMask_mul, mul_inv_cancel, actMask_one]
  have h3 : π⁻¹⁻¹ = π := inv_inv π
  rw [h1, h2, h3]

theorem detNormalFormMul_inv_right (nf : DetNormalForm) :
    detNormalFormMul nf (detNormalFormInv nf) = detNormalFormOne := by
  rcases nf with ⟨w, m, π⟩
  dsimp only [detNormalFormMul, detNormalFormInv, detNormalFormOne]
  have h1 :
      reduceWord (w ++ (w.reverse.map (fun a => actConf π⁻¹ (xorFin4 m a))).map
        (fun a => xorFin4 m (actConf π a))) = [] := by
    rw [List.map_map]
    have hcomp :
        (fun a => xorFin4 m (actConf π a)) ∘ (fun a => actConf π⁻¹ (xorFin4 m a)) = id := by
      funext a
      simp only [Function.comp_apply, id_eq, ← actConf_mul, mul_inv_cancel, actConf_one,
        ← xorFin4_assoc, xorFin4_self, xorFin4_zero_left]
    rw [hcomp, List.map_id, reduceWord_append_reverse]
  have h2 : xorFin4 m (actMask π (actMask π⁻¹ m)) = 0 := by
    rw [← actMask_mul, mul_inv_cancel, actMask_one, xorFin4_self]
  have h3 : π * π⁻¹ = 1 := mul_inv_cancel π
  rw [h1, h2, h3]

theorem detNormalFormMul_inv_left (nf : DetNormalForm) :
    detNormalFormMul (detNormalFormInv nf) nf = detNormalFormOne := by
  simpa only [detNormalFormInv_involutive] using
    detNormalFormMul_inv_right (detNormalFormInv nf)

private theorem reducedWord_map_injective {f : Fin 4 → Fin 4} (hf : Function.Injective f)
    {w : List (Fin 4)} (hw : ReducedWord w) : ReducedWord (w.map f) := by
  induction w with
  | nil => trivial
  | cons a w ih =>
    refine ⟨?_, ih hw.2⟩
    cases w with
    | nil => simp
    | cons b rest =>
      intro h
      simp only [List.map_cons, List.head?_cons, Option.some.injEq] at h
      exact hw.1 (by simp [hf h])

private theorem reducedWord_append_singleton {v : List (Fin 4)} {a : Fin 4}
    (hv : ReducedWord v) (h : v.reverse.head? ≠ some a) :
    ReducedWord (v ++ [a]) := by
  induction v with
  | nil => exact ⟨by simp, trivial⟩
  | cons b v ih =>
    cases v with
    | nil =>
      refine ⟨?_, ⟨by simp, trivial⟩⟩
      intro heq
      have hba : a = b := by simpa using heq
      exact h (by simp [hba])
    | cons c rest =>
      refine ⟨hv.1, ih hv.2 ?_⟩
      have hrev : (b :: c :: rest).reverse.head? = (c :: rest).reverse.head? := by
        rw [List.reverse_cons]
        cases hcr : (c :: rest).reverse with
        | nil =>
          exfalso
          have hlen := congrArg List.length hcr
          simp at hlen
        | cons d ds => simp
      rwa [← hrev]

private theorem reducedWord_reverse {w : List (Fin 4)} (hw : ReducedWord w) :
    ReducedWord w.reverse := by
  induction w with
  | nil => trivial
  | cons a w ih =>
    rw [List.reverse_cons]
    refine reducedWord_append_singleton (ih hw.2) ?_
    simpa [List.reverse_reverse] using hw.1

theorem detNormalFormInv_reduced {nf : DetNormalForm} (hred : ReducedWord nf.confWord) :
    ReducedWord (detNormalFormInv nf).confWord :=
  reducedWord_map_injective
    ((actConf_injective nf.perm⁻¹).comp (xorFin4_injective nf.mask))
    (reducedWord_reverse hred)

private theorem actMask_zero (π : Equiv.Perm (Fin 3)) : actMask π 0 = 0 := rfl

private theorem detNormalForm_letter_mul_adj (l : DetLetter) :
    detNormalFormMul (detNormalFormOfLetter l) (detNormalFormOfLetter l.adj) =
      detNormalFormOne := by
  cases l with
  | mask b₀ b₁ =>
    simp [DetLetter.adj, detNormalFormOfLetter, detNormalFormMul, detNormalFormOne,
      actMask_one, xorFin4_self, reduceWord]
  | perm π =>
    simp [DetLetter.adj, detNormalFormOfLetter, detNormalFormMul, detNormalFormOne,
      actMask_zero, xorFin4_zero_left, reduceWord]
  | confStep =>
    simp [DetLetter.adj, detNormalFormOfLetter, detNormalFormMul, detNormalFormOne,
      actConf_one, actMask_one, xorFin4_zero_left, reduceWord, reduceStep]

theorem detNormalForm_append_detPathAdj (g : List DetLetter) :
    detNormalForm (g ++ detPathAdj g) = detNormalFormOne := by
  induction g with
  | nil => rfl
  | cons l g ih =>
    have hsplit : (l :: g) ++ detPathAdj (l :: g) =
        [l] ++ (g ++ detPathAdj g) ++ [l.adj] := by
      simp [detPathAdj_cons, List.append_assoc]
    rw [hsplit, detNormalForm_append, detNormalForm_append, ih]
    have hsingle : ∀ x : DetLetter, detNormalForm [x] = detNormalFormOfLetter x := fun x => by
      have hred : ReducedWord (detNormalFormOfLetter x).confWord := by
        cases x <;> simp [detNormalFormOfLetter, ReducedWord]
      simpa [detNormalForm] using detNormalFormMul_one_right (detNormalFormOfLetter x) hred
    rw [hsingle l, hsingle l.adj,
      detNormalFormMul_one_right _ (by cases l <;> simp [detNormalFormOfLetter, ReducedWord]),
      detNormalForm_letter_mul_adj]

/-- Exact normal-form transport under deterministic adjoint: `detPathAdj g` realizes the exact
semidirect-product inverse of `detNormalForm g`. -/
theorem detNormalForm_detPathAdj (g : List DetLetter) :
    detNormalForm (detPathAdj g) = detNormalFormInv (detNormalForm g) := by
  calc detNormalForm (detPathAdj g)
      = detNormalFormMul detNormalFormOne (detNormalForm (detPathAdj g)) :=
          (detNormalFormMul_one_left _ (detNormalForm_reduced _)).symm
    _ = detNormalFormMul
          (detNormalFormMul (detNormalFormInv (detNormalForm g)) (detNormalForm g))
          (detNormalForm (detPathAdj g)) := by rw [detNormalFormMul_inv_left]
    _ = detNormalFormMul (detNormalFormInv (detNormalForm g))
          (detNormalFormMul (detNormalForm g) (detNormalForm (detPathAdj g))) :=
          detNormalFormMul_assoc _ _ _
    _ = detNormalFormMul (detNormalFormInv (detNormalForm g)) detNormalFormOne := by
          rw [← detNormalForm_append, detNormalForm_append_detPathAdj]
    _ = detNormalFormInv (detNormalForm g) :=
          detNormalFormMul_one_right _ (detNormalFormInv_reduced (detNormalForm_reduced g))

/-! ### Exact gap predicates -/

/-- A deterministic gap lies inside the finite mask-and-permutation group `F` iff its reduced
conference word is empty (, ). -/
def inMaskPermGap (g : List DetLetter) : Prop :=
  (detNormalForm g).confWord = []

/-- Mandatory ordinary-to-ordinary gap predicate : `g` lies outside the finite
mask-and-permutation group `F` (its reduced conference word is nonempty). -/
def isOutsideMaskPermGap (g : List DetLetter) : Prop :=
  (detNormalForm g).confWord ≠ []

/-- Pair-chart stabilizer membership (, ): a deterministic gap `g`
belongs to `⟨U, d₀, R_j⟩` iff its normal form `(w, m, π)` fixes mark `1` (`π 2 = 2`), carries no
`d₁` mask (`m = 0 ∨ m = 2`), and has all conference letters stripped by
`StabilizerStripping.stripStabilizer 1 0 w = []`. -/
def inPairStabGap (g : List DetLetter) : Prop :=
  (detNormalForm g).perm 2 = 2 ∧
    ((detNormalForm g).mask = 0 ∨ (detNormalForm g).mask = 2) ∧
    stripStabilizer 1 0 (detNormalForm g).confWord = []

/-- Mandatory Mellin-to-Mellin gap predicate : `g` leaves the pair-chart
stabilizer generated by `U, d₀, R_j`. -/
def isOutsidePairStabGap (g : List DetLetter) : Prop :=
  ¬ inPairStabGap g

private theorem reduceStep_subset (a : Fin 4) (w : List (Fin 4)) :
    ∀ x ∈ reduceStep a w, x = a ∨ x ∈ w := by
  cases w with
  | nil =>
    intro x hx
    simp only [reduceStep, List.mem_cons, List.not_mem_nil, or_false] at hx
    exact Or.inl hx
  | cons b rest =>
    intro x hx
    simp only [reduceStep] at hx
    split_ifs at hx
    · exact Or.inr (List.mem_cons_of_mem b hx)
    · simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact Or.inl rfl
      · exact Or.inr (List.mem_cons.mpr hx)

private theorem reduceWord_subset (w : List (Fin 4)) :
    ∀ x ∈ reduceWord w, x ∈ w := by
  induction w with
  | nil => intro x hx; simp [reduceWord] at hx
  | cons a w ih =>
    intro x hx
    rcases reduceStep_subset a (reduceWord w) x hx with rfl | hx'
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem a (ih x hx')

private theorem stripStabilizer_eq_nil_iff (i c : Fin 3) (w : List (Fin 4)) :
    stripStabilizer i c w = [] ↔ ∀ a ∈ w, letterSign a i = c := by
  induction w with
  | nil => simp [stripStabilizer]
  | cons a w ih =>
    simp only [stripStabilizer]
    split_ifs with ha
    · rw [ih]
      constructor
      · intro h x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact ha
        · exact h x hx'
      · intro h x hx
        exact h x (List.mem_cons_of_mem a hx)
    · constructor
      · intro h; simp at h
      · intro h; exact absurd (h a List.mem_cons_self) ha

theorem not_isOutsideMaskPermGap_of_no_confStep {g : List DetLetter}
    (h : DetLetter.confStep ∉ g) : ¬ isOutsideMaskPermGap g := by
  rw [isOutsideMaskPermGap, not_not]
  induction g with
  | nil => rfl
  | cons l g ih =>
    have h1 : l ≠ DetLetter.confStep := fun hl => h (hl ▸ List.mem_cons_self)
    have h2 : DetLetter.confStep ∉ g := fun hg => h (List.mem_cons_of_mem l hg)
    have hgw := ih h2
    cases l with
    | mask b₀ b₁ =>
      simp [detNormalForm, detNormalFormMul, detNormalFormOfLetter, hgw, reduceWord]
    | perm π =>
      simp [detNormalForm, detNormalFormMul, detNormalFormOfLetter, hgw, reduceWord]
    | confStep => exact absurd rfl h1

/-- Every deterministic gap outside the finite mask-and-permutation group contains at least one
conference step `DetLetter.confStep`. -/
theorem isOutsideMaskPermGap_implies_mem_confStep {g : List DetLetter}
    (h : isOutsideMaskPermGap g) : DetLetter.confStep ∈ g := by
  by_contra hnot
  exact not_isOutsideMaskPermGap_of_no_confStep hnot h

theorem not_isOutsideMaskPermGap_nil : ¬ isOutsideMaskPermGap [] := by
  simp [isOutsideMaskPermGap, detNormalForm, detNormalFormOne]

theorem isOutsideMaskPermGap_confStep : isOutsideMaskPermGap [.confStep] := by
  simp [isOutsideMaskPermGap, detNormalForm, detNormalFormMul, detNormalFormOfLetter,
    detNormalFormOne, reduceWord, reduceStep]

theorem not_isOutsideMaskPermGap_confStep_twice :
    ¬ isOutsideMaskPermGap [.confStep, .confStep] := by
  simp [isOutsideMaskPermGap, detNormalForm, detNormalFormMul, detNormalFormOfLetter,
    detNormalFormOne, actConf_one, xorFin4_zero_left, reduceWord, reduceStep]

theorem inMaskPermGap_append {g₁ g₂ : List DetLetter}
    (h₁ : inMaskPermGap g₁) (h₂ : inMaskPermGap g₂) : inMaskPermGap (g₁ ++ g₂) := by
  rw [inMaskPermGap] at h₁ h₂ ⊢
  rw [detNormalForm_append]
  simp [detNormalFormMul, h₁, h₂, reduceWord]

theorem inPairStabGap_nil : inPairStabGap [] := by
  refine ⟨rfl, Or.inl rfl, rfl⟩

theorem inPairStabGap_confStep : inPairStabGap [.confStep] := by
  refine ⟨rfl, Or.inl rfl, ?_⟩
  simp [detNormalForm, detNormalFormMul, detNormalFormOfLetter, detNormalFormOne,
    reduceWord, reduceStep, stripStabilizer, letterSign, oddSign]

theorem inPairStabGap_d0 : inPairStabGap [.mask true false] := by
  refine ⟨rfl, Or.inr rfl, ?_⟩
  simp [detNormalForm, detNormalFormMul, detNormalFormOfLetter, detNormalFormOne,
    reduceWord, stripStabilizer]

theorem inPairStabGap_Rj : inPairStabGap [.perm permRj] := by
  refine ⟨?_, Or.inl rfl, ?_⟩
  · simp only [detNormalForm, detNormalFormMul, detNormalFormOfLetter, detNormalFormOne, mul_one,
      permRj]
    exact Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)
  · simp [detNormalForm, detNormalFormMul, detNormalFormOfLetter, detNormalFormOne,
      reduceWord, stripStabilizer]

theorem isOutsidePairStabGap_d1 : isOutsidePairStabGap [.mask false true] := by
  intro ⟨_, hm, _⟩
  simp only [detNormalForm, detNormalFormMul, detNormalFormOfLetter, detNormalFormOne,
    maskToFin4, actMask_one, xorFin4_zero_right] at hm
  rcases hm with h | h <;> exact absurd h (by decide)

theorem isOutsidePairStabGap_Rr : isOutsidePairStabGap [.perm permRr] := by
  intro ⟨hπ, _, _⟩
  simp only [detNormalForm, detNormalFormMul, detNormalFormOfLetter, detNormalFormOne,
    mul_one, permRr] at hπ
  rw [Equiv.swap_apply_right] at hπ
  exact absurd hπ (by decide)

theorem isOutsidePairStabGap_d1_confStep_d1 :
    isOutsidePairStabGap [.mask false true, .confStep, .mask false true] := by
  intro ⟨_, _, hw⟩
  have hcw : (detNormalForm [.mask false true, .confStep, .mask false true]).confWord = [1] := by
    simp only [detNormalForm, detNormalFormMul, detNormalFormOfLetter, detNormalFormOne,
      maskToFin4, actConf_one, actMask_one, List.map_nil, List.append_nil, List.nil_append,
      List.map_cons, reduceWord, reduceStep]
    decide
  rw [hcw] at hw
  have hst : stripStabilizer 1 0 [1] = [1] := by
    simp only [stripStabilizer]
    rw [ite_eq_right (by decide : letterSign 1 1 ≠ 0)]
  rw [hst] at hw
  cases hw

private theorem permToLM_one_of_perm_two {π : Equiv.Perm (Fin 3)} (hπ : π 2 = 2) :
    permToLM π 1 = 1 := by
  simp [permToLM, lmToRef, hπ]

private theorem actMask_preserves_d0 {π : Equiv.Perm (Fin 3)} (hπ : π 2 = 2) {m : Fin 4}
    (hm : m = 0 ∨ m = 2) : actMask π m = 0 ∨ actMask π m = 2 := by
  have h1 := permToLM_one_of_perm_two hπ
  rcases hm with rfl | rfl
  · exact Or.inl rfl
  · right
    simp only [actMask, h1]
    rfl

private theorem actConf_preserves_stab {π : Equiv.Perm (Fin 3)} (hπ : π 2 = 2) {a : Fin 4}
    (ha : letterSign a 1 = 0) : letterSign (actConf π a) 1 = 0 := by
  have h1 := permToLM_one_of_perm_two hπ
  have ha02 : a = 0 ∨ a = 2 := by
    revert ha; fin_cases a <;> decide
  have h2 : permToLM π 2 = 0 ∨ permToLM π 2 = 2 := by
    have hne : permToLM π 2 ≠ 1 := fun h =>
      (by decide : (2 : Fin 3) ≠ 1) ((permToLM π).injective (h.trans h1.symm))
    match hx : permToLM π 2 with
    | ⟨0, _⟩ => exact Or.inl rfl
    | ⟨1, _⟩ => exact absurd hx hne
    | ⟨2, _⟩ => exact Or.inr rfl
  have h0 : permToLM π 0 = 0 ∨ permToLM π 0 = 2 := by
    have hne : permToLM π 0 ≠ 1 := fun h =>
      (by decide : (0 : Fin 3) ≠ 1) ((permToLM π).injective (h.trans h1.symm))
    match hx : permToLM π 0 with
    | ⟨0, _⟩ => exact Or.inl rfl
    | ⟨1, _⟩ => exact absurd hx hne
    | ⟨2, _⟩ => exact Or.inr rfl
  rcases ha02 with rfl | rfl
  · rcases h2 with h2 | h2
    · simp only [actConf, h2]; exact (by decide : letterSign 2 1 = 0)
    · simp only [actConf, h2]; exact (by decide : letterSign 0 1 = 0)
  · rcases h0 with h0 | h0
    · simp only [actConf, h0]; exact (by decide : letterSign 2 1 = 0)
    · simp only [actConf, h0]; exact (by decide : letterSign 0 1 = 0)

/-- The pair-chart stabilizer `inPairStabGap` is closed under concatenation. -/
theorem inPairStabGap_append {g₁ g₂ : List DetLetter}
    (h₁ : inPairStabGap g₁) (h₂ : inPairStabGap g₂) : inPairStabGap (g₁ ++ g₂) := by
  rw [inPairStabGap, detNormalForm_append]
  rcases h₁ with ⟨hπ₁, hm₁, hw₁⟩
  rcases h₂ with ⟨hπ₂, hm₂, hw₂⟩
  rw [stripStabilizer_eq_nil_iff] at hw₁ hw₂ ⊢
  refine ⟨?_, ?_, ?_⟩
  · simp [detNormalFormMul, Equiv.Perm.mul_apply, hπ₁, hπ₂]
  · simp only [detNormalFormMul]
    have h2 := actMask_preserves_d0 hπ₁ hm₂
    rcases hm₁ with h1 | h1 <;> rcases h2 with h2' | h2' <;> rw [h1, h2'] <;> decide
  · intro x hx
    have hmem := reduceWord_subset _ x hx
    simp only [List.mem_append, List.mem_map] at hmem
    rcases hmem with hx1 | ⟨a, ha, rfl⟩
    · exact hw₁ x hx1
    · have hst := actConf_preserves_stab hπ₁ (hw₂ a ha)
      have ha' : actConf (detNormalForm g₁).perm a = 0 ∨ actConf (detNormalForm g₁).perm a = 2 := by
        revert hst
        generalize actConf (detNormalForm g₁).perm a = b
        fin_cases b <;> decide
      rcases hm₁ with hm | hm <;> rcases ha' with hb | hb <;> rw [hm, hb] <;> decide

/-- Both `inMaskPermGap` and `isOutsideMaskPermGap` are invariant under deterministic adjoint
`detPathAdj`. -/
theorem inMaskPermGap_detPathAdj_iff (g : List DetLetter) :
    inMaskPermGap (detPathAdj g) ↔ inMaskPermGap g := by
  simp [inMaskPermGap, detNormalForm_detPathAdj, detNormalFormInv]

theorem isOutsideMaskPermGap_detPathAdj_iff (g : List DetLetter) :
    isOutsideMaskPermGap (detPathAdj g) ↔ isOutsideMaskPermGap g := by
  simpa only [isOutsideMaskPermGap, inMaskPermGap] using
    not_congr (inMaskPermGap_detPathAdj_iff g)

private theorem inPairStabGap_detPathAdj {g : List DetLetter} (h : inPairStabGap g) :
    inPairStabGap (detPathAdj g) := by
  rcases h with ⟨hπ, hm, hw⟩
  rw [inPairStabGap, detNormalForm_detPathAdj, detNormalFormInv]
  rw [stripStabilizer_eq_nil_iff] at hw ⊢
  have hπ_inv : (detNormalForm g).perm⁻¹ 2 = 2 := by
    calc (detNormalForm g).perm⁻¹ 2
        = (detNormalForm g).perm⁻¹ ((detNormalForm g).perm 2) := by rw [hπ]
      _ = ((detNormalForm g).perm⁻¹ * (detNormalForm g).perm) 2 :=
          (Equiv.Perm.mul_apply _ _ 2).symm
      _ = (1 : Equiv.Perm (Fin 3)) 2 := by rw [inv_mul_cancel]
      _ = 2 := rfl
  refine ⟨hπ_inv, actMask_preserves_d0 hπ_inv hm, ?_⟩
  intro x hx
  rcases List.mem_map.mp hx with ⟨a, ha, rfl⟩
  have ha' : a ∈ (detNormalForm g).confWord := List.mem_reverse.mp ha
  have hsign : letterSign a 1 = 0 := hw a ha'
  have ha02 : a = 0 ∨ a = 2 := by
    revert hsign; fin_cases a <;> decide
  have hxor : letterSign (xorFin4 (detNormalForm g).mask a) 1 = 0 := by
    rcases hm with hm' | hm' <;> rcases ha02 with rfl | rfl <;> rw [hm'] <;> decide
  exact actConf_preserves_stab hπ_inv hxor

/-- Both `inPairStabGap` and `isOutsidePairStabGap` are invariant under deterministic adjoint
`detPathAdj`. -/
theorem inPairStabGap_detPathAdj_iff (g : List DetLetter) :
    inPairStabGap (detPathAdj g) ↔ inPairStabGap g :=
  ⟨fun h => by simpa only [detPathAdj_involutive] using inPairStabGap_detPathAdj h,
   inPairStabGap_detPathAdj⟩

theorem isOutsidePairStabGap_detPathAdj_iff (g : List DetLetter) :
    isOutsidePairStabGap (detPathAdj g) ↔ isOutsidePairStabGap g :=
  not_congr (inPairStabGap_detPathAdj_iff g)

/-! ### Exact `AdmissibleOpenPath` predicate and complexity -/

/-- Whether an `OpenLetter` is an ordinary or Mellin insertion. -/
def OpenLetter.isInsertion : OpenLetter → Bool
  | .det _ => false
  | .ordinary _ => true
  | .mellin _ _ => true

/-- Whether an `OpenPath` contains at least one ordinary or Mellin insertion . -/
def HasOpenInsertion (w : OpenPath) : Prop :=
  ∃ x ∈ w, x.isInsertion = true

/-- Gap-tracking admissibility predicate along an `OpenPath` :
- `prev = none`: no insertion seen yet,
- `prev = some true`: last insertion was ordinary (next ordinary requires `isOutsideMaskPermGap`),
- `prev = some false`: last insertion was Mellin (next Mellin requires `isOutsidePairStabGap`),
- `gap`: chronological deterministic letters since the last insertion. -/
def AdmissibleFrom (prev : Option Bool) (gap : List DetLetter) : OpenPath → Prop
  | [] => True
  | .det l :: rest => AdmissibleFrom prev (gap ++ [l]) rest
  | .ordinary d :: rest =>
      2 ≤ d ∧ (prev = some true → isOutsideMaskPermGap gap) ∧ AdmissibleFrom (some true) [] rest
  | .mellin a b :: rest =>
      0 < a + b ∧ (prev = some false → isOutsidePairStabGap gap) ∧
        AdmissibleFrom (some false) [] rest

/-- Exact admissible open-path predicate of Lemma 10.1 (`lem:restricted`) and Theorem 12.1
(`thm:open`). -/
def AdmissibleOpenPath (w : OpenPath) : Prop :=
  HasOpenInsertion w ∧ AdmissibleFrom none [] w

/-- Complexity contribution of a single `OpenLetter` :
`1` per deterministic letter, `d` for `U_{d-1}(V/2)`, and the sum of active axis dimensions
`(a + 1)` (if `a > 0`) and `(b + 1)` (if `b > 0`) for `E_{a,b}`. -/
def OpenLetter.complexity : OpenLetter → ℕ
  | .det _ => 1
  | .ordinary d => d
  | .mellin a b => (if 0 < a then a + 1 else 0) + (if 0 < b then b + 1 else 0)

/-- Total complexity `L` of an open path . -/
def wordComplexity (w : OpenPath) : ℕ :=
  (w.map OpenLetter.complexity).sum

theorem wordComplexity_nil : wordComplexity [] = 0 := rfl

theorem wordComplexity_cons (s : OpenLetter) (w : OpenPath) :
    wordComplexity (s :: w) = s.complexity + wordComplexity w := rfl

theorem wordComplexity_append (w₁ w₂ : OpenPath) :
    wordComplexity (w₁ ++ w₂) = wordComplexity w₁ + wordComplexity w₂ := by
  simp [wordComplexity, List.map_append, List.sum_append]

private theorem admissibleFrom_append_det (prev : Option Bool) (gap g : List DetLetter)
    (rest : OpenPath) :
    AdmissibleFrom prev gap (g.map .det ++ rest) ↔ AdmissibleFrom prev (gap ++ g) rest := by
  induction g generalizing gap with
  | nil => simp
  | cons l g ih =>
    simp only [List.map_cons, List.cons_append, AdmissibleFrom, ih, List.append_assoc,
      List.nil_append]

/-- witness refutation: two adjacent ordinary factors `[.ordinary 2, .ordinary 2]`
with zero deterministic gap are forbidden by `AdmissibleOpenPath`. -/
theorem not_admissible_consecutive_ordinary :
    ¬ AdmissibleOpenPath [.ordinary 2, .ordinary 2] := by
  intro ⟨_, h⟩
  simp only [AdmissibleFrom] at h
  exact not_isOutsideMaskPermGap_nil (h.2.2.2.1 trivial)

/-- More generally, no deterministic gap inside the finite mask-and-permutation group can separate
two successive ordinary insertions in an `AdmissibleOpenPath`. -/
theorem not_admissible_ordinary_maskPerm_ordinary (d₁ d₂ : ℕ) {g : List DetLetter}
    (hg : inMaskPermGap g) :
    ¬ AdmissibleOpenPath (.ordinary d₁ :: (g.map .det ++ [.ordinary d₂])) := by
  intro ⟨_, h⟩
  simp only [AdmissibleFrom, admissibleFrom_append_det, List.nil_append] at h
  exact h.2.2.2.1 trivial hg

/-- No deterministic gap inside the pair-chart stabilizer `⟨U, d₀, R_j⟩` can separate two
successive Mellin insertions in an `AdmissibleOpenPath`. -/
theorem not_admissible_mellin_pairStab_mellin (a₁ b₁ a₂ b₂ : ℕ) {g : List DetLetter}
    (hg : inPairStabGap g) :
    ¬ AdmissibleOpenPath (.mellin a₁ b₁ :: (g.map .det ++ [.mellin a₂ b₂])) := by
  intro ⟨_, h⟩
  simp only [AdmissibleFrom, admissibleFrom_append_det, List.nil_append] at h
  exact h.2.2.2.1 trivial hg

/-- Unlike neighbors require no gap condition : ordinary followed directly by
Mellin is admissible. -/
theorem admissible_unlike_neighbors_ord_mel {d a b : ℕ} (hd : 2 ≤ d) (hab : 0 < a + b) :
    AdmissibleOpenPath [.ordinary d, .mellin a b] := by
  refine ⟨⟨.ordinary d, List.mem_cons_self, rfl⟩, ?_⟩
  simp [AdmissibleFrom, hd, hab]

/-- Unlike neighbors require no gap condition : Mellin followed directly by
ordinary is admissible. -/
theorem admissible_unlike_neighbors_mel_ord {a b d : ℕ} (hab : 0 < a + b) (hd : 2 ≤ d) :
    AdmissibleOpenPath [.mellin a b, .ordinary d] := by
  refine ⟨⟨.mellin a b, List.mem_cons_self, rfl⟩, ?_⟩
  simp [AdmissibleFrom, hab, hd]

/-- Two ordinary insertions separated by a single conference step form an admissible open path. -/
theorem admissible_ordinary_confStep_ordinary {d₁ d₂ : ℕ} (hd₁ : 2 ≤ d₁) (hd₂ : 2 ≤ d₂) :
    AdmissibleOpenPath [.ordinary d₁, .det .confStep, .ordinary d₂] := by
  refine ⟨⟨.ordinary d₁, List.mem_cons_self, rfl⟩, ?_⟩
  simp [AdmissibleFrom, hd₁, hd₂, isOutsideMaskPermGap_confStep]

/-- Two Mellin insertions separated by `d₁` form an admissible open path. -/
theorem admissible_mellin_d1_mellin {a₁ b₁ a₂ b₂ : ℕ} (h₁ : 0 < a₁ + b₁) (h₂ : 0 < a₂ + b₂) :
    AdmissibleOpenPath [.mellin a₁ b₁, .det (.mask false true), .mellin a₂ b₂] := by
  refine ⟨⟨.mellin a₁ b₁, List.mem_cons_self, rfl⟩, ?_⟩
  simp [AdmissibleFrom, h₁, h₂, isOutsidePairStabGap_d1]

/-- Two Mellin insertions separated by `R_r` form an admissible open path. -/
theorem admissible_mellin_Rr_mellin {a₁ b₁ a₂ b₂ : ℕ} (h₁ : 0 < a₁ + b₁) (h₂ : 0 < a₂ + b₂) :
    AdmissibleOpenPath [.mellin a₁ b₁, .det (.perm permRr), .mellin a₂ b₂] := by
  refine ⟨⟨.mellin a₁ b₁, List.mem_cons_self, rfl⟩, ?_⟩
  simp [AdmissibleFrom, h₁, h₂, isOutsidePairStabGap_Rr]

/-! ### Prefix, subpath, deterministic-extension, and complexity monotonicity lemmas -/

theorem admissibleFrom_append_left {prev : Option Bool} {gap : List DetLetter}
    {w₁ w₂ : OpenPath} (h : AdmissibleFrom prev gap (w₁ ++ w₂)) :
    AdmissibleFrom prev gap w₁ := by
  induction w₁ generalizing prev gap with
  | nil => trivial
  | cons s w₁ ih =>
    cases s with
    | det l => exact ih h
    | ordinary d => exact ⟨h.1, h.2.1, ih h.2.2⟩
    | mellin a b => exact ⟨h.1, h.2.1, ih h.2.2⟩

theorem admissibleFrom_weaken_none {prev : Option Bool} {gap gap' : List DetLetter}
    {w : OpenPath} (h : AdmissibleFrom prev gap w) :
    AdmissibleFrom none gap' w := by
  induction w generalizing prev gap gap' with
  | nil => trivial
  | cons s w ih =>
    cases s with
    | det l => exact ih h
    | ordinary d => exact ⟨h.1, by simp, h.2.2⟩
    | mellin a b => exact ⟨h.1, by simp, h.2.2⟩

theorem admissibleFrom_append_right {prev : Option Bool} {gap : List DetLetter}
    {w₁ w₂ : OpenPath} (h : AdmissibleFrom prev gap (w₁ ++ w₂)) :
    AdmissibleFrom none [] w₂ := by
  induction w₁ generalizing prev gap with
  | nil => exact admissibleFrom_weaken_none h
  | cons s w₁ ih =>
    cases s with
    | det l => exact ih h
    | ordinary d => exact ih h.2.2
    | mellin a b => exact ih h.2.2

/-- Any prefix of an `AdmissibleOpenPath` containing at least one insertion is admissible. -/
theorem admissibleOpenPath_prefix {w₁ w₂ : OpenPath}
    (h : AdmissibleOpenPath (w₁ ++ w₂)) (hins : HasOpenInsertion w₁) :
    AdmissibleOpenPath w₁ :=
  ⟨hins, admissibleFrom_append_left h.2⟩

/-- Any contiguous subpath of an `AdmissibleOpenPath` containing an insertion is admissible. -/
theorem admissibleOpenPath_subpath {w₁ w₂ w₃ : OpenPath}
    (h : AdmissibleOpenPath (w₁ ++ w₂ ++ w₃)) (hins : HasOpenInsertion w₂) :
    AdmissibleOpenPath w₂ := by
  have h12 : AdmissibleFrom none [] (w₁ ++ w₂) := admissibleFrom_append_left h.2
  exact ⟨hins, admissibleFrom_append_right h12⟩

private theorem admissibleFrom_append_det_right {prev : Option Bool} {gap : List DetLetter}
    {w : OpenPath} (h : AdmissibleFrom prev gap w) (g : List DetLetter) :
    AdmissibleFrom prev gap (w ++ g.map .det) := by
  induction w generalizing prev gap with
  | nil =>
    rw [List.nil_append, ← List.append_nil (g.map OpenLetter.det), admissibleFrom_append_det]
    trivial
  | cons s w ih =>
    cases s with
    | det l => exact ih h
    | ordinary d => exact ⟨h.1, h.2.1, ih h.2.2⟩
    | mellin a b => exact ⟨h.1, h.2.1, ih h.2.2⟩

/-- Appending deterministic letters on the right preserves `AdmissibleOpenPath`. -/
theorem admissibleOpenPath_append_det_right {w : OpenPath} (h : AdmissibleOpenPath w)
    (g : List DetLetter) : AdmissibleOpenPath (w ++ g.map .det) := by
  rcases h.1 with ⟨x, hx, hins⟩
  exact ⟨⟨x, List.mem_append_left _ hx, hins⟩, admissibleFrom_append_det_right h.2 g⟩

/-- Prepending deterministic letters on the left preserves `AdmissibleOpenPath`. -/
theorem admissibleOpenPath_append_det_left (g : List DetLetter) {w : OpenPath}
    (h : AdmissibleOpenPath w) : AdmissibleOpenPath (g.map .det ++ w) := by
  rcases h.1 with ⟨x, hx, hins⟩
  refine ⟨⟨x, List.mem_append_right _ hx, hins⟩, ?_⟩
  rw [admissibleFrom_append_det]
  exact admissibleFrom_weaken_none h.2

/-- Every letter in an `AdmissibleFrom` word has valid degree (`2 ≤ d` or `0 < a + b`). -/
theorem valid_degrees_of_admissibleFrom {prev : Option Bool} {gap : List DetLetter}
    {w : OpenPath} (h : AdmissibleFrom prev gap w) :
    (∀ d, OpenLetter.ordinary d ∈ w → 2 ≤ d) ∧
      (∀ a b, OpenLetter.mellin a b ∈ w → 0 < a + b) := by
  induction w generalizing prev gap with
  | nil => simp
  | cons s w ih =>
    cases s with
    | det l =>
      obtain ⟨ho, hm⟩ := ih h
      exact ⟨fun d hd => ho d (by simpa using hd), fun a b hab => hm a b (by simpa using hab)⟩
    | ordinary d₀ =>
      obtain ⟨ho, hm⟩ := ih h.2.2
      refine ⟨fun d hd => ?_, fun a b hab => hm a b (by simpa using hab)⟩
      rcases List.mem_cons.mp hd with heq | hmem
      · cases heq; exact h.1
      · exact ho d hmem
    | mellin a₀ b₀ =>
      obtain ⟨ho, hm⟩ := ih h.2.2
      refine ⟨fun d hd => ho d (by simpa using hd), fun a b hab => ?_⟩
      rcases List.mem_cons.mp hab with heq | hmem
      · cases heq; exact h.1
      · exact hm a b hmem

theorem complexity_pos_of_admissibleFrom {prev : Option Bool} {gap : List DetLetter}
    {w : OpenPath} (h : AdmissibleFrom prev gap w) :
    ∀ s ∈ w, 1 ≤ s.complexity := by
  obtain ⟨ho, hm⟩ := valid_degrees_of_admissibleFrom h
  intro s hs
  cases s with
  | det _ => simp [OpenLetter.complexity]
  | ordinary d =>
    have hd := ho d hs
    simp only [OpenLetter.complexity]; omega
  | mellin a b =>
    have hab := hm a b hs
    simp only [OpenLetter.complexity]
    split_ifs <;> omega

theorem length_le_wordComplexity_of_admissible {w : OpenPath} (h : AdmissibleOpenPath w) :
    w.length ≤ wordComplexity w := by
  have hpos := complexity_pos_of_admissibleFrom h.2
  clear h
  induction w with
  | nil => exact le_rfl
  | cons s w ih =>
    have hs := hpos s List.mem_cons_self
    have hw := ih (fun t ht => hpos t (List.mem_cons_of_mem s ht))
    simp only [List.length_cons, wordComplexity_cons]
    omega

theorem wordComplexity_drop_succ_le (w : OpenPath) (j : ℕ) :
    wordComplexity (w.drop (j + 1)) ≤ wordComplexity (w.drop j) := by
  induction w generalizing j with
  | nil => simp [wordComplexity]
  | cons s w ih =>
    cases j with
    | zero =>
      simp only [List.drop_succ_cons, List.drop_zero, wordComplexity_cons]
      omega
    | succ j =>
      simpa only [List.drop_succ_cons] using ih j

theorem wordComplexity_take_add_drop_le (w : OpenPath) (j : ℕ) :
    wordComplexity (w.take j) + wordComplexity (w.drop (j + 1)) ≤ wordComplexity w := by
  have h1 := wordComplexity_drop_succ_le w j
  have h2 : wordComplexity (w.take j) + wordComplexity (w.drop j) = wordComplexity w := by
    rw [← wordComplexity_append, List.take_append_drop]
  omega

/-! ### Letterwise adjoint, admissibility transport, and reversal regression -/

/-- Letterwise transpose (adjoint) on `OpenLetter`: inverts mark permutations and fixes all
self-adjoint letters (masks, conference steps, ordinary and Mellin insertions). -/
def OpenLetter.adj : OpenLetter → OpenLetter
  | .det (.perm π) => .det (.perm π⁻¹)
  | s => s

/-- Adjoint (reversed, letterwise-transposed) `OpenPath`. -/
def OpenPath.adj (w : OpenPath) : OpenPath :=
  (w.map OpenLetter.adj).reverse

theorem OpenLetter.adj_det (l : DetLetter) : (OpenLetter.det l).adj = .det l.adj := by
  cases l <;> rfl

theorem OpenLetter.adj_involutive (s : OpenLetter) : s.adj.adj = s := by
  cases s with
  | det l => cases l <;> simp [OpenLetter.adj]
  | ordinary _ => rfl
  | mellin _ _ => rfl

theorem OpenPath.adj_involutive (w : OpenPath) : OpenPath.adj (OpenPath.adj w) = w := by
  simp [OpenPath.adj, List.map_reverse, List.map_map, Function.comp_def, OpenLetter.adj_involutive]

theorem OpenPath.adj_nil : OpenPath.adj [] = [] := rfl

theorem OpenPath.adj_cons (s : OpenLetter) (w : OpenPath) :
    OpenPath.adj (s :: w) = OpenPath.adj w ++ [s.adj] := by
  simp [OpenPath.adj]

theorem OpenPath.adj_append (w₁ w₂ : OpenPath) :
    OpenPath.adj (w₁ ++ w₂) = OpenPath.adj w₂ ++ OpenPath.adj w₁ := by
  simp [OpenPath.adj]

theorem OpenPath.adj_map_det (g : List DetLetter) :
    OpenPath.adj (g.map .det) = (detPathAdj g).map .det := by
  simp only [OpenPath.adj, detPathAdj, List.map_reverse, List.map_map]
  congr 1
  apply List.map_congr_left
  intro l _
  exact OpenLetter.adj_det l

theorem OpenLetter.complexity_adj (s : OpenLetter) : s.adj.complexity = s.complexity := by
  cases s with
  | det l => cases l <;> rfl
  | ordinary _ => rfl
  | mellin _ _ => rfl

theorem wordComplexity_reverse (w : OpenPath) : wordComplexity w.reverse = wordComplexity w := by
  induction w with
  | nil => rfl
  | cons s w ih =>
    rw [List.reverse_cons, wordComplexity_append, ih, wordComplexity_cons, wordComplexity_cons,
      wordComplexity_nil, add_zero, Nat.add_comm]

theorem wordComplexity_map_adj (w : OpenPath) :
    wordComplexity (w.map OpenLetter.adj) = wordComplexity w := by
  simp only [wordComplexity, List.map_map]
  congr 1
  apply List.map_congr_left
  intro s _
  exact OpenLetter.complexity_adj s

theorem wordComplexity_adj (w : OpenPath) :
    wordComplexity (OpenPath.adj w) = wordComplexity w := by
  rw [OpenPath.adj, wordComplexity_reverse, wordComplexity_map_adj]

theorem OpenLetter.isInsertion_adj (s : OpenLetter) : s.adj.isInsertion = s.isInsertion := by
  cases s with
  | det l => cases l <;> rfl
  | ordinary _ => rfl
  | mellin _ _ => rfl

theorem hasOpenInsertion_adj_iff (w : OpenPath) :
    HasOpenInsertion (OpenPath.adj w) ↔ HasOpenInsertion w := by
  constructor
  · rintro ⟨x, hx, hins⟩
    rw [OpenPath.adj, List.mem_reverse, List.mem_map] at hx
    rcases hx with ⟨y, hy, rfl⟩
    exact ⟨y, hy, by simpa only [OpenLetter.isInsertion_adj] using hins⟩
  · rintro ⟨y, hy, hins⟩
    refine ⟨y.adj, ?_, by simpa only [OpenLetter.isInsertion_adj] using hins⟩
    rw [OpenPath.adj, List.mem_reverse, List.mem_map]
    exact ⟨y, hy, rfl⟩

private def trailingState (prev : Option Bool) (gap : List DetLetter) :
    OpenPath → Option Bool × List DetLetter
  | [] => (prev, gap)
  | .det l :: rest => trailingState prev (gap ++ [l]) rest
  | .ordinary _ :: rest => trailingState (some true) [] rest
  | .mellin _ _ :: rest => trailingState (some false) [] rest

private theorem trailingState_append (prev : Option Bool) (gap : List DetLetter)
    (w₁ w₂ : OpenPath) :
    trailingState prev gap (w₁ ++ w₂) =
      trailingState (trailingState prev gap w₁).1 (trailingState prev gap w₁).2 w₂ := by
  induction w₁ generalizing prev gap with
  | nil => rfl
  | cons s w₁ ih =>
    cases s with
    | det l => exact ih prev (gap ++ [l])
    | ordinary _ => exact ih (some true) []
    | mellin _ _ => exact ih (some false) []

private theorem admissibleFrom_append (prev : Option Bool) (gap : List DetLetter)
    (w₁ w₂ : OpenPath) :
    AdmissibleFrom prev gap (w₁ ++ w₂) ↔
      AdmissibleFrom prev gap w₁ ∧
        AdmissibleFrom (trailingState prev gap w₁).1 (trailingState prev gap w₁).2 w₂ := by
  induction w₁ generalizing prev gap with
  | nil => simp [AdmissibleFrom, trailingState]
  | cons s w₁ ih =>
    cases s with
    | det l =>
      simpa only [List.cons_append, AdmissibleFrom, trailingState] using ih prev (gap ++ [l])
    | ordinary d =>
      simp only [List.cons_append, AdmissibleFrom, trailingState, ih (some true) [], and_assoc]
    | mellin a b =>
      simp only [List.cons_append, AdmissibleFrom, trailingState, ih (some false) [], and_assoc]

private theorem admissibleFrom_append_det_right_iff (prev : Option Bool) (gap : List DetLetter)
    (w : OpenPath) (g : List DetLetter) :
    AdmissibleFrom prev gap (w ++ g.map .det) ↔ AdmissibleFrom prev gap w := by
  rw [admissibleFrom_append]
  have hdet : AdmissibleFrom (trailingState prev gap w).1 (trailingState prev gap w).2
      (g.map .det) := by
    rw [← List.append_nil (g.map OpenLetter.det), admissibleFrom_append_det]
    trivial
  exact ⟨fun h => h.1, fun h => ⟨h, hdet⟩⟩

private theorem exists_det_prefix_split (w : OpenPath) :
    (∃ g : List DetLetter, w = g.map .det) ∨
    (∃ (g : List DetLetter) (d : ℕ) (rest : OpenPath),
      w = g.map .det ++ .ordinary d :: rest) ∨
    (∃ (g : List DetLetter) (a b : ℕ) (rest : OpenPath),
      w = g.map .det ++ .mellin a b :: rest) := by
  induction w with
  | nil => exact Or.inl ⟨[], rfl⟩
  | cons s w ih =>
    cases s with
    | det l =>
      rcases ih with ⟨g, rfl⟩ | ⟨g, d, rest, rfl⟩ | ⟨g, a, b, rest, rfl⟩
      · exact Or.inl ⟨l :: g, rfl⟩
      · exact Or.inr (Or.inl ⟨l :: g, d, rest, rfl⟩)
      · exact Or.inr (Or.inr ⟨l :: g, a, b, rest, rfl⟩)
    | ordinary d => exact Or.inr (Or.inl ⟨[], d, w, rfl⟩)
    | mellin a b => exact Or.inr (Or.inr ⟨[], a, b, w, rfl⟩)

private theorem admissibleFrom_adj_ordinary_cons (d : ℕ) (rest : OpenPath)
    (hrest : ∀ u : OpenPath, u.length ≤ rest.length →
      (AdmissibleFrom none [] (OpenPath.adj u) ↔ AdmissibleFrom none [] u)) :
    AdmissibleFrom none [] (OpenPath.adj (.ordinary d :: rest)) ↔
      AdmissibleFrom none [] (.ordinary d :: rest) := by
  rcases exists_det_prefix_split rest with
    ⟨g₂, rfl⟩ | ⟨g₂, d₂, rest₂, rfl⟩ | ⟨g₂, a₂, b₂, rest₂, rfl⟩
  · have hL : OpenPath.adj (.ordinary d :: g₂.map .det) =
        (detPathAdj g₂).map .det ++ [.ordinary d] := by
      rw [OpenPath.adj_cons, OpenPath.adj_map_det]; rfl
    rw [hL, admissibleFrom_append_det]
    have hR : AdmissibleFrom (some true) [] (g₂.map .det) := by
      rw [← List.append_nil (g₂.map OpenLetter.det), admissibleFrom_append_det]; trivial
    simp only [AdmissibleFrom, hR, and_true]
    constructor
    · intro h; exact ⟨h.1, fun hc => by cases hc⟩
    · intro h; exact ⟨h.1, fun hc => by cases hc⟩
  · have hL : OpenPath.adj (.ordinary d :: (g₂.map .det ++ .ordinary d₂ :: rest₂)) =
        OpenPath.adj (.ordinary d₂ :: rest₂) ++ ((detPathAdj g₂).map .det ++ [.ordinary d]) := by
      rw [OpenPath.adj_cons, OpenPath.adj_append, OpenPath.adj_map_det, List.append_assoc]; rfl
    have htr : trailingState none [] (OpenPath.adj (.ordinary d₂ :: rest₂)) = (some true, []) := by
      rw [OpenPath.adj_cons, trailingState_append]; rfl
    have hsub := hrest (.ordinary d₂ :: rest₂)
      (by simp only [List.length_append, List.length_cons, List.length_map]; omega)
    rw [hL, admissibleFrom_append, htr, hsub]
    simp only [AdmissibleFrom, admissibleFrom_append_det, List.nil_append,
      isOutsideMaskPermGap_detPathAdj_iff]
    constructor
    · intro ⟨⟨hd2, _, hr2⟩, hd, hgap, _⟩
      exact ⟨hd, (fun hc => by cases hc), hd2, (fun _ => hgap trivial), hr2⟩
    · intro ⟨hd, _, hd2, hgap, hr2⟩
      exact ⟨⟨hd2, (fun hc => by cases hc), hr2⟩, hd, (fun _ => hgap trivial), trivial⟩
  · have hL : OpenPath.adj (.ordinary d :: (g₂.map .det ++ .mellin a₂ b₂ :: rest₂)) =
        OpenPath.adj (.mellin a₂ b₂ :: rest₂) ++ ((detPathAdj g₂).map .det ++ [.ordinary d]) := by
      rw [OpenPath.adj_cons, OpenPath.adj_append, OpenPath.adj_map_det, List.append_assoc]; rfl
    have htr : trailingState none [] (OpenPath.adj (.mellin a₂ b₂ :: rest₂)) =
        (some false, []) := by
      rw [OpenPath.adj_cons, trailingState_append]; rfl
    have hsub := hrest (.mellin a₂ b₂ :: rest₂)
      (by simp only [List.length_append, List.length_cons, List.length_map]; omega)
    rw [hL, admissibleFrom_append, htr, hsub]
    simp only [AdmissibleFrom, admissibleFrom_append_det, List.nil_append]
    constructor
    · intro ⟨⟨hab2, _, hr2⟩, hd, _, _⟩
      exact ⟨hd, (fun hc => by cases hc), hab2, (fun hc => by cases hc), hr2⟩
    · intro ⟨hd, _, hab2, _, hr2⟩
      exact ⟨⟨hab2, (fun hc => by cases hc), hr2⟩, hd, (fun hc => by cases hc), trivial⟩

private theorem admissibleFrom_adj_mellin_cons (a b : ℕ) (rest : OpenPath)
    (hrest : ∀ u : OpenPath, u.length ≤ rest.length →
      (AdmissibleFrom none [] (OpenPath.adj u) ↔ AdmissibleFrom none [] u)) :
    AdmissibleFrom none [] (OpenPath.adj (.mellin a b :: rest)) ↔
      AdmissibleFrom none [] (.mellin a b :: rest) := by
  rcases exists_det_prefix_split rest with
    ⟨g₂, rfl⟩ | ⟨g₂, d₂, rest₂, rfl⟩ | ⟨g₂, a₂, b₂, rest₂, rfl⟩
  · have hL : OpenPath.adj (.mellin a b :: g₂.map .det) =
        (detPathAdj g₂).map .det ++ [.mellin a b] := by
      rw [OpenPath.adj_cons, OpenPath.adj_map_det]; rfl
    rw [hL, admissibleFrom_append_det]
    have hR : AdmissibleFrom (some false) [] (g₂.map .det) := by
      rw [← List.append_nil (g₂.map OpenLetter.det), admissibleFrom_append_det]; trivial
    simp only [AdmissibleFrom, hR, and_true]
    constructor
    · intro h; exact ⟨h.1, fun hc => by cases hc⟩
    · intro h; exact ⟨h.1, fun hc => by cases hc⟩
  · have hL : OpenPath.adj (.mellin a b :: (g₂.map .det ++ .ordinary d₂ :: rest₂)) =
        OpenPath.adj (.ordinary d₂ :: rest₂) ++ ((detPathAdj g₂).map .det ++ [.mellin a b]) := by
      rw [OpenPath.adj_cons, OpenPath.adj_append, OpenPath.adj_map_det, List.append_assoc]; rfl
    have htr : trailingState none [] (OpenPath.adj (.ordinary d₂ :: rest₂)) = (some true, []) := by
      rw [OpenPath.adj_cons, trailingState_append]; rfl
    have hsub := hrest (.ordinary d₂ :: rest₂)
      (by simp only [List.length_append, List.length_cons, List.length_map]; omega)
    rw [hL, admissibleFrom_append, htr, hsub]
    simp only [AdmissibleFrom, admissibleFrom_append_det, List.nil_append]
    constructor
    · intro ⟨⟨hd2, _, hr2⟩, hab, _, _⟩
      exact ⟨hab, (fun hc => by cases hc), hd2, (fun hc => by cases hc), hr2⟩
    · intro ⟨hab, _, hd2, _, hr2⟩
      exact ⟨⟨hd2, (fun hc => by cases hc), hr2⟩, hab, (fun hc => by cases hc), trivial⟩
  · have hL : OpenPath.adj (.mellin a b :: (g₂.map .det ++ .mellin a₂ b₂ :: rest₂)) =
        OpenPath.adj (.mellin a₂ b₂ :: rest₂) ++ ((detPathAdj g₂).map .det ++ [.mellin a b]) := by
      rw [OpenPath.adj_cons, OpenPath.adj_append, OpenPath.adj_map_det, List.append_assoc]; rfl
    have htr : trailingState none [] (OpenPath.adj (.mellin a₂ b₂ :: rest₂)) =
        (some false, []) := by
      rw [OpenPath.adj_cons, trailingState_append]; rfl
    have hsub := hrest (.mellin a₂ b₂ :: rest₂)
      (by simp only [List.length_append, List.length_cons, List.length_map]; omega)
    rw [hL, admissibleFrom_append, htr, hsub]
    simp only [AdmissibleFrom, admissibleFrom_append_det, List.nil_append,
      isOutsidePairStabGap_detPathAdj_iff]
    constructor
    · intro ⟨⟨hab2, _, hr2⟩, hab, hgap, _⟩
      exact ⟨hab, (fun hc => by cases hc), hab2, (fun _ => hgap trivial), hr2⟩
    · intro ⟨hab, _, hab2, hgap, hr2⟩
      exact ⟨⟨hab2, (fun hc => by cases hc), hr2⟩, hab, (fun _ => hgap trivial), trivial⟩

private theorem admissibleFrom_adj_iff_aux : ∀ (n : ℕ) (w : OpenPath),
    w.length ≤ n → (AdmissibleFrom none [] (OpenPath.adj w) ↔ AdmissibleFrom none [] w)
  | 0, w, hlen => by
    have hw : w = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hlen)
    subst hw; rfl
  | n + 1, w, hlen => by
    rcases exists_det_prefix_split w with
      ⟨g, rfl⟩ | ⟨g, d, rest, rfl⟩ | ⟨g, a, b, rest, rfl⟩
    · rw [OpenPath.adj_map_det]
      have h1 : AdmissibleFrom none [] ((detPathAdj g).map .det) := by
        rw [← List.append_nil ((detPathAdj g).map OpenLetter.det), admissibleFrom_append_det]
        trivial
      have h2 : AdmissibleFrom none [] (g.map .det) := by
        rw [← List.append_nil (g.map OpenLetter.det), admissibleFrom_append_det]; trivial
      exact ⟨fun _ => h2, fun _ => h1⟩
    · rw [OpenPath.adj_append, OpenPath.adj_map_det, admissibleFrom_append_det_right_iff,
        admissibleFrom_append_det, List.nil_append]
      have hdrop : AdmissibleFrom none g (.ordinary d :: rest) ↔
          AdmissibleFrom none [] (.ordinary d :: rest) := by
        simp only [AdmissibleFrom]
        constructor
        · intro ⟨hd, _, hr⟩; exact ⟨hd, (fun hc => by cases hc), hr⟩
        · intro ⟨hd, _, hr⟩; exact ⟨hd, (fun hc => by cases hc), hr⟩
      rw [hdrop]
      refine admissibleFrom_adj_ordinary_cons d rest fun u hu =>
        admissibleFrom_adj_iff_aux n u ?_
      simp only [List.length_append, List.length_cons, List.length_map] at hlen
      omega
    · rw [OpenPath.adj_append, OpenPath.adj_map_det, admissibleFrom_append_det_right_iff,
        admissibleFrom_append_det, List.nil_append]
      have hdrop : AdmissibleFrom none g (.mellin a b :: rest) ↔
          AdmissibleFrom none [] (.mellin a b :: rest) := by
        simp only [AdmissibleFrom]
        constructor
        · intro ⟨hab, _, hr⟩; exact ⟨hab, (fun hc => by cases hc), hr⟩
        · intro ⟨hab, _, hr⟩; exact ⟨hab, (fun hc => by cases hc), hr⟩
      rw [hdrop]
      refine admissibleFrom_adj_mellin_cons a b rest fun u hu =>
        admissibleFrom_adj_iff_aux n u ?_
      simp only [List.length_append, List.length_cons, List.length_map] at hlen
      omega

/-- **Exact Admissibility Transport Theorem :**
the letterwise-adjoint reversed path `OpenPath.adj w` (corresponding to matrix transpose
`evalOpenPath K hq (OpenPath.adj w) = (evalOpenPath K hq w)ᵀ` and row-action transport)
preserves `AdmissibleOpenPath` identically for EVERY `w : OpenPath`, even though plain reversal
`w.reverse` can destroy admissibility (`exists_admissible_not_admissible_reverse`). -/
theorem admissibleOpenPath_adj_iff (w : OpenPath) :
    AdmissibleOpenPath (OpenPath.adj w) ↔ AdmissibleOpenPath w :=
  and_congr (hasOpenInsertion_adj_iff w) (admissibleFrom_adj_iff_aux w.length w le_rfl)

/-- **regression word `[M_{1,0}, R_r, R_{jr}, R_j, M_{1,0}]`:**
admissible in written matrix-product order (`R_r R_{jr} R_j` moves mark `1`), NOT admissible under
plain reversal (`R_j R_{jr} R_r = 1` fixes mark `1`), and admissible under `OpenPath.adj`. -/
def regWordP12 : OpenPath :=
  [.mellin 1 0, .det (.perm permRr), .det (.perm permRjr), .det (.perm permRj), .mellin 1 0]

theorem isOutsidePairStabGap_Rr_Rjr_Rj :
    isOutsidePairStabGap [.perm permRr, .perm permRjr, .perm permRj] := by
  intro ⟨hπ, _, _⟩
  have hval : (detNormalForm [.perm permRr, .perm permRjr, .perm permRj]).perm 2 = 0 := by
    simp only [detNormalForm, detNormalFormMul, detNormalFormOfLetter, detNormalFormOne,
      mul_one, Equiv.Perm.mul_apply, permRjr, permRj_apply_two, permRr_apply_two,
      permRj_apply_one, permRr_apply_zero]
  rw [hval] at hπ
  exact absurd hπ (by decide)

theorem inPairStabGap_Rj_Rjr_Rr :
    inPairStabGap [.perm permRj, .perm permRjr, .perm permRr] := by
  refine ⟨?_, Or.inl ?_, ?_⟩
  · simp only [detNormalForm, detNormalFormMul, detNormalFormOfLetter, detNormalFormOne,
      mul_one, Equiv.Perm.mul_apply, permRjr, permRr_apply_two, permRr_apply_one,
      permRj_apply_two]
  · simp [detNormalForm, detNormalFormMul, detNormalFormOfLetter, detNormalFormOne,
      actMask_zero, xorFin4_zero_left]
  · simp [detNormalForm, detNormalFormMul, detNormalFormOfLetter, detNormalFormOne,
      reduceWord, stripStabilizer]

theorem admissible_regWordP12 : AdmissibleOpenPath regWordP12 := by
  have hword : regWordP12 =
      .mellin 1 0 :: (([.perm permRr, .perm permRjr, .perm permRj].map OpenLetter.det) ++
        [.mellin 1 0]) := rfl
  rw [hword]
  refine ⟨⟨.mellin 1 0, List.mem_cons_self, rfl⟩, ?_⟩
  simp only [AdmissibleFrom, admissibleFrom_append_det, List.nil_append]
  exact ⟨by decide, (fun hc => by cases hc), by decide, (fun _ => isOutsidePairStabGap_Rr_Rjr_Rj),
    trivial⟩

theorem not_admissible_regWordP12_reverse : ¬ AdmissibleOpenPath regWordP12.reverse := by
  have hrev : regWordP12.reverse =
      .mellin 1 0 :: (([.perm permRj, .perm permRjr, .perm permRr].map OpenLetter.det) ++
        [.mellin 1 0]) := rfl
  rw [hrev]
  exact not_admissible_mellin_pairStab_mellin 1 0 1 0 inPairStabGap_Rj_Rjr_Rr

theorem admissible_regWordP12_adj : AdmissibleOpenPath (OpenPath.adj regWordP12) :=
  (admissibleOpenPath_adj_iff regWordP12).mpr admissible_regWordP12

/-- **formal regression witness:** plain reversal can destroy admissibility
(`regWordP12` is admissible, whereas `regWordP12.reverse` is not), confirming that chronological
transport must use either reversed gap checks (`AdmissibleChronological`) or letterwise-adjoint
row-action transport (`admissibleOpenPath_adj_iff`). -/
theorem exists_admissible_not_admissible_reverse :
    ∃ w : OpenPath, AdmissibleOpenPath w ∧ ¬ AdmissibleOpenPath w.reverse :=
  ⟨regWordP12, admissible_regWordP12, not_admissible_regWordP12_reverse⟩

/-- Chronological (head-first) admissibility predicate matching `applyOpenPath` and
`applyOpenPathVec`: a chronological word `u` is admissible iff its matrix-product realization
`u.reverse` (`applyOpenPathVec K hq v u = evalOpenPath K hq u.reverse *ᵥ v`) is an
`AdmissibleOpenPath` (equivalently, every deterministic gap `g` between like insertions satisfies
the reversed gap check `detNormalForm g.reverse`). -/
def AdmissibleChronological (u : OpenPath) : Prop :=
  AdmissibleOpenPath u.reverse

theorem admissibleChronological_reverse_iff (w : OpenPath) :
    AdmissibleChronological w.reverse ↔ AdmissibleOpenPath w := by
  simp [AdmissibleChronological]

theorem admissibleChronological_map_adj_iff (w : OpenPath) :
    AdmissibleChronological (w.map OpenLetter.adj) ↔ AdmissibleOpenPath w := by
  simpa only [AdmissibleChronological, OpenPath.adj] using admissibleOpenPath_adj_iff w

theorem admissibleChronological_mellin_gap_mellin (a₁ b₁ a₂ b₂ : ℕ) (g : List DetLetter) :
    AdmissibleChronological (.mellin a₁ b₁ :: (g.map .det ++ [.mellin a₂ b₂])) ↔
      0 < a₁ + b₁ ∧ 0 < a₂ + b₂ ∧ isOutsidePairStabGap g.reverse := by
  have hrev :
      (.mellin a₁ b₁ :: (g.map OpenLetter.det ++ [.mellin a₂ b₂])).reverse =
        .mellin a₂ b₂ :: (g.reverse.map OpenLetter.det ++ [.mellin a₁ b₁]) := by
    simp [List.map_reverse]
  rw [AdmissibleChronological, hrev, AdmissibleOpenPath]
  have hins : HasOpenInsertion
      (.mellin a₂ b₂ :: (g.reverse.map OpenLetter.det ++ [.mellin a₁ b₁])) :=
    ⟨.mellin a₂ b₂, List.mem_cons_self, rfl⟩
  simp only [hins, true_and, AdmissibleFrom, admissibleFrom_append_det, List.nil_append]
  constructor
  · intro h
    exact ⟨h.2.2.1, h.1, h.2.2.2.1 trivial⟩
  · intro ⟨h1, h2, hgap⟩
    exact ⟨h2, (fun hc => by cases hc), h1, (fun _ => hgap), trivial⟩

theorem admissibleChronological_ordinary_gap_ordinary (d₁ d₂ : ℕ) (g : List DetLetter) :
    AdmissibleChronological (.ordinary d₁ :: (g.map .det ++ [.ordinary d₂])) ↔
      2 ≤ d₁ ∧ 2 ≤ d₂ ∧ isOutsideMaskPermGap g.reverse := by
  have hrev :
      (.ordinary d₁ :: (g.map OpenLetter.det ++ [.ordinary d₂])).reverse =
        .ordinary d₂ :: (g.reverse.map OpenLetter.det ++ [.ordinary d₁]) := by
    simp [List.map_reverse]
  rw [AdmissibleChronological, hrev, AdmissibleOpenPath]
  have hins : HasOpenInsertion
      (.ordinary d₂ :: (g.reverse.map OpenLetter.det ++ [.ordinary d₁])) :=
    ⟨.ordinary d₂, List.mem_cons_self, rfl⟩
  simp only [hins, true_and, AdmissibleFrom, admissibleFrom_append_det, List.nil_append]
  constructor
  · intro h
    exact ⟨h.2.2.1, h.1, h.2.2.2.1 trivial⟩
  · intro ⟨h1, h2, hgap⟩
    exact ⟨h2, (fun hc => by cases hc), h1, (fun _ => hgap), trivial⟩

theorem length_le_wordComplexity_of_chronological {u : OpenPath}
    (h : AdmissibleChronological u) : u.length ≤ wordComplexity u := by
  simpa only [List.length_reverse, wordComplexity_reverse] using
    length_le_wordComplexity_of_admissible h

end AdmissiblePaths

/-! ## Section 2: Concrete Full-Torus Matrix Realization on `Kˣ` -/

section ConcreteMatrixRealization

noncomputable section

/-! ### Chebyshev second-kind bound `|U_n(t)| ≤ n + 1` on `[-1, 1]` -/

private theorem abs_sin_nat_mul_le (θ : ℝ) (m : ℕ) :
    |Real.sin ((m : ℝ) * θ)| ≤ (m : ℝ) * |Real.sin θ| := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.cast_succ, add_mul, one_mul, Real.sin_add]
    have htri := abs_add_le (Real.sin ((m : ℝ) * θ) * Real.cos θ)
      (Real.cos ((m : ℝ) * θ) * Real.sin θ)
    have h1 : |Real.sin ((m : ℝ) * θ) * Real.cos θ| ≤ (m : ℝ) * |Real.sin θ| := by
      rw [abs_mul]
      calc |Real.sin ((m : ℝ) * θ)| * |Real.cos θ|
          ≤ |Real.sin ((m : ℝ) * θ)| * 1 :=
            mul_le_mul_of_nonneg_left (Real.abs_cos_le_one θ) (abs_nonneg _)
        _ = |Real.sin ((m : ℝ) * θ)| := mul_one _
        _ ≤ (m : ℝ) * |Real.sin θ| := ih
    have h2 : |Real.cos ((m : ℝ) * θ) * Real.sin θ| ≤ |Real.sin θ| := by
      rw [abs_mul]
      calc |Real.cos ((m : ℝ) * θ)| * |Real.sin θ|
          ≤ 1 * |Real.sin θ| :=
            mul_le_mul_of_nonneg_right (Real.abs_cos_le_one _) (abs_nonneg _)
        _ = |Real.sin θ| := one_mul _
    linarith

private theorem chebU_cos_mul_sin (θ : ℝ) : ∀ k : ℕ,
    (Polynomial.Chebyshev.U ℝ (k : ℤ)).eval (Real.cos θ) * Real.sin θ =
      Real.sin (((k + 1 : ℕ) : ℝ) * θ) := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    match k with
    | 0 => simp [Polynomial.Chebyshev.U_zero]
    | 1 =>
      simp only [Nat.cast_one, Polynomial.Chebyshev.U_one, Polynomial.eval_mul,
        Polynomial.eval_ofNat, Polynomial.eval_X]
      rw [show ((1 + 1 : ℕ) : ℝ) * θ = 2 * θ by push_cast; ring, Real.sin_two_mul]
      ring
    | n + 2 =>
      rw [show ((n + 2 : ℕ) : ℤ) = (n : ℤ) + 2 by push_cast; ring,
        Polynomial.Chebyshev.U_add_two]
      simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat,
        Polynomial.eval_X, sub_mul]
      have h1 := ih (n + 1) (by omega)
      have h0 := ih n (by omega)
      rw [show ((n : ℤ) + 1) = ((n + 1 : ℕ) : ℤ) by push_cast; ring]
      have hmul : 2 * Real.cos θ *
            (Polynomial.Chebyshev.U ℝ ((n + 1 : ℕ) : ℤ)).eval (Real.cos θ) * Real.sin θ =
          2 * Real.cos θ * Real.sin (((n + 2 : ℕ) : ℝ) * θ) := by
        rw [mul_assoc, h1]
      rw [hmul, h0]
      have hadd := Real.sin_add (((n + 2 : ℕ) : ℝ) * θ) θ
      have hsub := Real.sin_sub (((n + 2 : ℕ) : ℝ) * θ) θ
      have heq1 : ((n + 2 : ℕ) : ℝ) * θ + θ = ((n + 3 : ℕ) : ℝ) * θ := by push_cast; ring
      have heq2 : ((n + 2 : ℕ) : ℝ) * θ - θ = ((n + 1 : ℕ) : ℝ) * θ := by push_cast; ring
      rw [heq1] at hadd
      rw [heq2] at hsub
      linarith

/-- Uniform Chebyshev bound `|U_n(t)| ≤ n + 1` for every `n : ℕ` and every `t ∈ [-1, 1]`. -/
theorem abs_chebyshev_U_eval_le (n : ℕ) {t : ℝ} (ht : |t| ≤ 1) :
    |(Polynomial.Chebyshev.U ℝ (n : ℤ)).eval t| ≤ ((n + 1 : ℕ) : ℝ) := by
  have hbounds := abs_le.mp ht
  set θ : ℝ := Real.arccos t
  have hcos : Real.cos θ = t := Real.cos_arccos hbounds.1 hbounds.2
  rw [← hcos]
  by_cases hsin : Real.sin θ = 0
  · have hcos2 : Real.cos θ ^ 2 = 1 := by nlinarith [Real.sin_sq_add_cos_sq θ]
    have hcases : Real.cos θ = 1 ∨ Real.cos θ = -1 := by
      have h0 : (Real.cos θ - 1) * (Real.cos θ + 1) = 0 := by linarith
      rcases mul_eq_zero.mp h0 with h | h
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)
    have hnegpow : ∀ m : ℕ, (((m : ℤ).negOnePow : ℤ) : ℝ) = (-1 : ℝ) ^ m := fun m => by
      induction m with
      | zero => simp
      | succ k ih =>
        rw [Nat.cast_succ, Int.negOnePow_succ]
        simp only [Units.val_neg, Int.cast_neg, ih, pow_succ]
        ring
    rcases hcases with hc | hc
    · rw [hc, Polynomial.Chebyshev.U_eval_one]
      simp only [Int.cast_natCast, Nat.cast_add, Nat.cast_one]
      rw [abs_of_nonneg (by positivity)]
    · rw [hc, Polynomial.Chebyshev.U_eval_neg_one, hnegpow, abs_mul, abs_pow, abs_neg, abs_one,
        one_pow, one_mul]
      simp only [Int.cast_natCast, Nat.cast_add, Nat.cast_one]
      rw [abs_of_nonneg (by positivity)]
  · have hsin_pos : 0 < |Real.sin θ| := abs_pos.mpr hsin
    have hmul : |(Polynomial.Chebyshev.U ℝ (n : ℤ)).eval (Real.cos θ)| * |Real.sin θ| ≤
        ((n + 1 : ℕ) : ℝ) * |Real.sin θ| := by
      rw [← abs_mul, chebU_cos_mul_sin]
      exact abs_sin_nat_mul_le θ (n + 1)
    exact le_of_mul_le_mul_right hmul hsin_pos

/-! ### Concrete finite-field operators on the full torus `Kˣ` -/

/-- Local `Fintype` instance on `MulChar K ℂ` for finite fields `K`. -/
abbrev mulCharFintype (K : Type*) [Field K] [Fintype K] [DecidableEq K] :
    Fintype (MulChar K ℂ) :=
  Fintype.ofFinite _

/-- Diagonal entries of the Klein-group mask `d₀^{b₀} d₁^{b₁}` on the full torus `Kˣ`, where
`d₀(x) = χ(x)` and `d₁(x) = χ(1 - x)` (`χ(0) = 0` at `x = 1` when `b₁ = true`). -/
def maskVal (K : Type*) [Field K] [Fintype K] [DecidableEq K]
    (b₀ b₁ : Bool) (x : Kˣ) : ℝ :=
  (if b₀ then (quadraticChar K (x : K) : ℝ) else 1) *
    (if b₁ then (quadraticChar K (1 - (x : K)) : ℝ) else 1)

/-- Diagonal mask matrix on the full torus `Kˣ`. -/
def maskMat (K : Type*) [Field K] [Fintype K] [DecidableEq K] (b₀ b₁ : Bool) :
    Matrix Kˣ Kˣ ℝ :=
  Matrix.diagonal (maskVal K b₀ b₁)

/-- Mark-permutation matrix `R_π` restricted to the full torus `Kˣ` via the projective action
`Spectral.pgl2Act (Quartet.permPGL π)` on `Option K`. -/
def permTorusMat (K : Type*) [Field K] [Fintype K] [DecidableEq K]
    (π : Equiv.Perm (Fin 3)) : Matrix Kˣ Kˣ ℝ :=
  Matrix.of fun x y =>
    if Spectral.pgl2Act (Quartet.permPGL π) (some (y : K)) = some (x : K) then 1 else 0

/-- Conference step operator `U` restricted to the full torus `Kˣ` (`U_{x,y} = q^{-1/2} χ(x - y)`),
matching `Spectral.projU` on `Kˣ ⊆ Option K`. -/
def confTorusOp (K : Type*) [Field K] [Fintype K] [DecidableEq K] : Matrix Kˣ Kˣ ℝ :=
  (Spectral.projU K).submatrix (fun x : Kˣ => some (x : K)) (fun x : Kˣ => some (x : K))

/-- Vertex potential `V(x) = V_{∞, 0, 1, x}` on the full torus `Kˣ` . -/
def torusVertexV (K : Type*) [Field K] [Fintype K] [DecidableEq K] (x : Kˣ) : ℝ :=
  Quartet.quartetV K none (some 0) (some 1) (some (x : K))

/-- Ordinary Chebyshev vertex operator `U_{d-1}(V / 2)` on the full torus `Kˣ`
. -/
def ordinaryOp (K : Type*) [Field K] [Fintype K] [DecidableEq K] (d : ℕ) :
    Matrix Kˣ Kˣ ℝ :=
  Matrix.diagonal fun x =>
    (Polynomial.Chebyshev.U ℝ ((d - 1 : ℕ) : ℤ)).eval (torusVertexV K x / 2)

/-- Mellin Fourier multiplier `U_a(h₀(η) / 2) U_b(h₁(η) / 2)` at character `η`
. -/
def mellinMult (K : Type*) [Field K] [Fintype K] [DecidableEq K]
    (hq : Fintype.card K % 4 = 1) (a b : ℕ) (η : MulChar K ℂ) : ℝ :=
  let χℂ : MulChar K ℂ := (quadraticChar K).ringHomComp (Int.castRingHom ℂ)
  (Polynomial.Chebyshev.U ℝ (a : ℤ)).eval ((Paley.mellinSignedSum K hq η).re / 2) *
    (Polynomial.Chebyshev.U ℝ (b : ℤ)).eval ((Paley.mellinSignedSum K hq (η * χℂ)).re / 2)

/-- Concrete Mellin multiplicative-convolution matrix `E_{a,b} = U_a(h₀/2) U_b(h₁/2)` on the full
torus `Kˣ` via Fourier inversion over `MulChar K ℂ` . -/
def mellinOp (K : Type*) [Field K] [Fintype K] [DecidableEq K]
    (hq : Fintype.card K % 4 = 1) (a b : ℕ) :
    Matrix Kˣ Kˣ ℝ :=
  let _ : Fintype (MulChar K ℂ) := mulCharFintype K
  Matrix.of fun x y =>
    (((Fintype.card Kˣ : ℂ)⁻¹) *
      ∑ η : MulChar K ℂ,
        (mellinMult K hq a b η : ℂ) * η ((x : K) / (y : K))).re

/-- Concrete full-torus matrix realization of a deterministic letter on `Kˣ`. -/
def evalDetLetter (K : Type*) [Field K] [Fintype K] [DecidableEq K] :
    DetLetter → Matrix Kˣ Kˣ ℝ
  | .mask b₀ b₁ => maskMat K b₀ b₁
  | .perm π => permTorusMat K π
  | .confStep => confTorusOp K

/-- Concrete full-torus matrix realization of an `OpenLetter` on `Kˣ`. -/
def evalOpenLetter (K : Type*) [Field K] [Fintype K] [DecidableEq K]
    (hq : Fintype.card K % 4 = 1) :
    OpenLetter → Matrix Kˣ Kˣ ℝ
  | .det l => evalDetLetter K l
  | .ordinary d => ordinaryOp K d
  | .mellin a b => mellinOp K hq a b

/-- Concrete full-torus matrix product realizing an `OpenPath` on `Kˣ` (multiplying head on the
left: `evalOpenPath [s₁, …, s_k] = M(s₁) * ⋯ * M(s_k)`). See `applyOpenPathVec` and
`applyOpenPathVec_eq_evalOpenPath_reverse_mulVec` for the exact chronological composition order. -/
def evalOpenPath (K : Type*) [Field K] [Fintype K] [DecidableEq K]
    (hq : Fintype.card K % 4 = 1) :
    OpenPath → Matrix Kˣ Kˣ ℝ
  | [] => 1
  | s :: w => evalOpenLetter K hq s * evalOpenPath K hq w

/-- The actual normalized arithmetic trace `|Kˣ|⁻¹ Tr(evalOpenPath K hq w)` on the full torus
`Kˣ` (, ). -/
def openPathNormTrace (K : Type*) [Field K] [Fintype K] [DecidableEq K]
    (hq : Fintype.card K % 4 = 1) (w : OpenPath) : ℝ :=
  (evalOpenPath K hq w).trace / (Fintype.card Kˣ : ℝ)

@[simp] theorem evalOpenPath_nil (K : Type*) [Field K] [Fintype K] [DecidableEq K]
    (hq : Fintype.card K % 4 = 1) :
    evalOpenPath K hq [] = 1 := rfl

theorem evalOpenPath_append (K : Type*) [Field K] [Fintype K] [DecidableEq K]
    (hq : Fintype.card K % 4 = 1) (w₁ w₂ : OpenPath) :
    evalOpenPath K hq (w₁ ++ w₂) = evalOpenPath K hq w₁ * evalOpenPath K hq w₂ := by
  induction w₁ with
  | nil => simp [evalOpenPath]
  | cons s w₁ ih => simp [evalOpenPath, ih, Matrix.mul_assoc]

/-! ### Composition-order, reversal, and transpose compatibility -/

/-- Chronological column-vector application of an `OpenPath` on `Kˣ` (head applied first, matching
`applyOpenPath` on `MonodromyRecord`). -/
def applyOpenPathVec (K : Type*) [Field K] [Fintype K] [DecidableEq K]
    (hq : Fintype.card K % 4 = 1) (v : Kˣ → ℝ) : OpenPath → (Kˣ → ℝ)
  | [] => v
  | s :: w => applyOpenPathVec K hq (evalOpenLetter K hq s *ᵥ v) w

theorem applyOpenPathVec_append (K : Type*) [Field K] [Fintype K] [DecidableEq K]
    (hq : Fintype.card K % 4 = 1) (v : Kˣ → ℝ) (w₁ w₂ : OpenPath) :
    applyOpenPathVec K hq v (w₁ ++ w₂) =
      applyOpenPathVec K hq (applyOpenPathVec K hq v w₁) w₂ := by
  induction w₁ generalizing v with
  | nil => rfl
  | cons s w₁ ih => exact ih (evalOpenLetter K hq s *ᵥ v)

/-- **Composition-order bridge :** applying an `OpenPath` chronologically (head first,
matching `applyOpenPath`) to a column vector `v` equals left-multiplying `v` by the reversed
matrix product `evalOpenPath K hq w.reverse`. -/
theorem applyOpenPathVec_eq_evalOpenPath_reverse_mulVec
    (K : Type*) [Field K] [Fintype K] [DecidableEq K]
    (hq : Fintype.card K % 4 = 1) (v : Kˣ → ℝ) (w : OpenPath) :
    applyOpenPathVec K hq v w = evalOpenPath K hq w.reverse *ᵥ v := by
  induction w generalizing v with
  | nil => simp [applyOpenPathVec]
  | cons s w ih =>
    rw [applyOpenPathVec, ih, List.reverse_cons, evalOpenPath_append, evalOpenPath, evalOpenPath,
      Matrix.mul_one, Matrix.mulVec_mulVec]

/-- Dual form of the composition-order bridge: left-multiplying a column vector by
`evalOpenPath K hq w` applies the letters of `w.reverse` chronologically. -/
theorem evalOpenPath_mulVec_eq_applyOpenPathVec_reverse
    (K : Type*) [Field K] [Fintype K] [DecidableEq K]
    (hq : Fintype.card K % 4 = 1) (v : Kˣ → ℝ) (w : OpenPath) :
    evalOpenPath K hq w *ᵥ v = applyOpenPathVec K hq v w.reverse := by
  rw [applyOpenPathVec_eq_evalOpenPath_reverse_mulVec, List.reverse_reverse]

private theorem mulChar_conj_eq_inv {K : Type*} [Field K] [Finite K]
    (η : MulChar K ℂ) {a : K} (ha : a ≠ 0) :
    starRingEnd ℂ (η a) = η a⁻¹ := by
  classical
  let _ : Fintype K := Fintype.ofFinite K
  have hpow : (η a) ^ Fintype.card Kˣ = 1 := by
    rw [← map_pow]
    have ha_pow : a ^ Fintype.card Kˣ = 1 := by
      have h := pow_card_eq_one (x := Units.mk0 a ha)
      simpa only [Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_one] using
        congrArg Units.val h
    rw [ha_pow, map_one]
  have hnorm : ‖η a‖ = 1 := by
    have hnp : ‖η a‖ ^ Fintype.card Kˣ = 1 := by rw [← norm_pow, hpow, norm_one]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) Fintype.card_pos.ne').mp hnp
  have hmul1 : η a * starRingEnd ℂ (η a) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm]; norm_num
  have hmul2 : η a * η a⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ ha, map_one]
  have hne : η a ≠ 0 := fun h => by rw [h, zero_mul] at hmul2; exact zero_ne_one hmul2
  exact mul_left_cancel₀ hne (hmul1.trans hmul2.symm)

theorem permTorusMat_transpose (K : Type*) [Field K] [Fintype K] [DecidableEq K]
    (π : Equiv.Perm (Fin 3)) :
    (permTorusMat K π)ᵀ = permTorusMat K π⁻¹ := by
  ext x y
  simp only [Matrix.transpose_apply, permTorusMat, Matrix.of_apply, Quartet.permPGL_inv]
  have hiff : Spectral.pgl2Act (Quartet.permPGL π) (some (x : K)) = some (y : K) ↔
      Spectral.pgl2Act (Quartet.permPGL π)⁻¹ (some (y : K)) = some (x : K) := by
    constructor
    · intro h; rw [← h, ← Spectral.pgl2Act_mul, inv_mul_cancel, Spectral.pgl2Act_one]
    · intro h; rw [← h, ← Spectral.pgl2Act_mul, mul_inv_cancel, Spectral.pgl2Act_one]
  simp [hiff]

theorem confTorusOp_transpose {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (hq : Fintype.card K % 4 = 1) :
    (confTorusOp K)ᵀ = confTorusOp K := by
  ext x y
  simp only [Matrix.transpose_apply, confTorusOp, Matrix.submatrix_apply]
  exact congrFun (congrFun (Spectral.projU_isSymm hq).eq (some (x : K))) (some (y : K))

theorem mellinOp_transpose {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (hq : Fintype.card K % 4 = 1) (a b : ℕ) :
    (mellinOp K hq a b)ᵀ = mellinOp K hq a b := by
  let _ : Fintype (MulChar K ℂ) := mulCharFintype K
  ext x y
  simp only [Matrix.transpose_apply, mellinOp, Matrix.of_apply]
  have hconj :
      starRingEnd ℂ (((Fintype.card Kˣ : ℂ)⁻¹) *
        ∑ η : MulChar K ℂ, (mellinMult K hq a b η : ℂ) * η ((x : K) / (y : K))) =
      ((Fintype.card Kˣ : ℂ)⁻¹) *
        ∑ η : MulChar K ℂ, (mellinMult K hq a b η : ℂ) * η ((y : K) / (x : K)) := by
    rw [map_mul, map_inv₀, map_natCast, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun η _ => ?_
    rw [map_mul, Complex.conj_ofReal,
      mulChar_conj_eq_inv η (div_ne_zero (Units.ne_zero x) (Units.ne_zero y)), inv_div]
  rw [← hconj, Complex.conj_re]

theorem evalOpenLetter_transpose {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (hq : Fintype.card K % 4 = 1) (s : OpenLetter) :
    (evalOpenLetter K hq s)ᵀ = evalOpenLetter K hq s.adj := by
  cases s with
  | det l =>
    cases l with
    | mask b₀ b₁ => simp [evalOpenLetter, evalDetLetter, maskMat, OpenLetter.adj]
    | perm π => exact permTorusMat_transpose K π
    | confStep => exact confTorusOp_transpose hq
  | ordinary d => simp [evalOpenLetter, ordinaryOp, OpenLetter.adj]
  | mellin a b => exact mellinOp_transpose hq a b

/-- Exact transpose/reversal identity for `evalOpenPath` : transposing `evalOpenPath K hq w`
reverses the word and takes the letterwise adjoint (`OpenPath.adj w`). -/
theorem evalOpenPath_transpose {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (hq : Fintype.card K % 4 = 1) (w : OpenPath) :
    (evalOpenPath K hq w)ᵀ = evalOpenPath K hq (OpenPath.adj w) := by
  induction w with
  | nil => simp [evalOpenPath, OpenPath.adj]
  | cons s w ih =>
    rw [evalOpenPath, Matrix.transpose_mul, ih, evalOpenLetter_transpose]
    simp only [OpenPath.adj, List.map_cons, List.reverse_cons, evalOpenPath_append, evalOpenPath,
      Matrix.mul_one]

/-- Reversal identity for `evalOpenPath` : evaluating the reversed word equals transposing
the letterwise-adjoint evaluation. -/
theorem evalOpenPath_reverse_eq_transpose_adj {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (hq : Fintype.card K % 4 = 1) (w : OpenPath) :
    evalOpenPath K hq w.reverse = (evalOpenPath K hq (w.map OpenLetter.adj))ᵀ := by
  rw [evalOpenPath_transpose, OpenPath.adj, List.map_map]
  have hmap : w.map (OpenLetter.adj ∘ OpenLetter.adj) = w := by
    simp [Function.comp_def, OpenLetter.adj_involutive]
  rw [hmap]

/-- Exact row-action compatibility: right-multiplying a row vector `v` by `evalOpenPath K hq w`
applies the letterwise adjoints chronologically (head first). -/
theorem vecMul_evalOpenPath_eq_applyOpenPathVec_adj
    {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (hq : Fintype.card K % 4 = 1) (v : Kˣ → ℝ) (w : OpenPath) :
    v ᵥ* evalOpenPath K hq w = applyOpenPathVec K hq v (w.map OpenLetter.adj) := by
  rw [← Matrix.mulVec_transpose, evalOpenPath_transpose,
    applyOpenPathVec_eq_evalOpenPath_reverse_mulVec, OpenPath.adj]

theorem openPathNormTrace_adj {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (hq : Fintype.card K % 4 = 1) (w : OpenPath) :
    openPathNormTrace K hq (OpenPath.adj w) = openPathNormTrace K hq w := by
  rw [openPathNormTrace, openPathNormTrace, ← evalOpenPath_transpose hq w, Matrix.trace_transpose]

/-! ### Exact traces on `[]` and `[.ordinary 2]` and regression suite -/

/-- Exact trace of the empty word on the full torus `Kˣ`: `openPathNormTrace K hq [] = 1` for
every finite field `K`. -/
theorem openPathNormTrace_nil {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (hq : Fintype.card K % 4 = 1) :
    openPathNormTrace K hq [] = 1 := by
  have htr : (1 : Matrix Kˣ Kˣ ℝ).trace = (Fintype.card Kˣ : ℝ) := by
    simp [Matrix.trace, Matrix.diag]
  have hne : (Fintype.card Kˣ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  rw [openPathNormTrace, evalOpenPath_nil, htr, div_self hne]

/-- Non-vacuity of `openPathNormTrace`: for every finite field `K` with `|K| ≡ 1 (mod 4)`,
`openPathNormTrace K hq [] = 1`. -/
theorem openPathNormTrace_nonvacuous {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (hq : Fintype.card K % 4 = 1) :
    openPathNormTrace K hq [] = 1 :=
  openPathNormTrace_nil hq

private theorem sum_units_add_zero {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    {M : Type*} [AddCommMonoid M] (f : K → M) :
    (∑ x : Kˣ, f (x : K)) + f 0 = ∑ x : K, f x := by
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (0 : K))]
  congr 1
  refine Finset.sum_bij (fun (x : Kˣ) _ => (x : K))
    (fun x _ => Finset.mem_erase.mpr ⟨Units.ne_zero x, Finset.mem_univ _⟩)
    (fun x₁ _ x₂ _ h => Units.ext h)
    (fun a ha => ⟨Units.mk0 a (Finset.mem_erase.mp ha).1, Finset.mem_univ _, rfl⟩)
    (fun _ _ => rfl)

private theorem sum_units_quadraticChar_sub {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (hq : Fintype.card K % 4 = 1) (a : K) :
    ∑ x : Kˣ, (quadraticChar K (a - (x : K)) : ℝ) = -(quadraticChar K a : ℝ) := by
  have h1 := sum_units_add_zero (K := K) (fun b : K => (quadraticChar K (a - b) : ℝ))
  have htot : ∑ b : K, (quadraticChar K (a - b) : ℝ) = 0 := by
    have hZ : ∑ b : K, quadraticChar K (a - b) = 0 := by
      have heq : ∑ b : K, quadraticChar K (a - b) = ∑ y : K, quadraticChar K y :=
        Fintype.sum_equiv (Equiv.subLeft a) _ _ fun _ => rfl
      rw [heq]
      exact quadraticChar_sum_zero (Basic.ringChar_ne_two_of_card_mod_four hq)
    exact_mod_cast hZ
  rw [htot, sub_zero] at h1
  linarith

private theorem sum_units_quadraticChar_one_sub {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (hq : Fintype.card K % 4 = 1) :
    ∑ x : Kˣ, (quadraticChar K (1 - (x : K)) : ℝ) = -1 := by
  simpa only [map_one, Int.cast_one] using sum_units_quadraticChar_sub hq (1 : K)

private theorem torusVertexV_eq_sum {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (hq : Fintype.card K % 4 = 1) (x : Kˣ) :
    torusVertexV K x =
      (1 / Real.sqrt (Fintype.card K : ℝ)) *
        ∑ z : K, (quadraticChar K z : ℝ) * (quadraticChar K (z - 1) : ℝ) *
          (quadraticChar K (z - (x : K)) : ℝ) := by
  rw [torusVertexV, Quartet.quartetV, Fintype.sum_option]
  simp only [Spectral.projConfR_diag hq, zero_mul, zero_add]
  congr 1
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Spectral.projConfR_none_some hq, Spectral.projConfR_some_some hq,
    Spectral.projConfR_some_some hq, Spectral.projConfR_some_some hq,
    Basic.quadraticChar_sub_comm hq 0 z, Basic.quadraticChar_sub_comm hq 1 z,
    Basic.quadraticChar_sub_comm hq (x : K) z, sub_zero, one_mul]

/-- Exact full-torus normalized trace of the admissible single-insertion path `[.ordinary 2]`:
`openPathNormTrace K hq [.ordinary 2] = 1 / ((|Kˣ|) * √|K|)` for every finite field `K` with
`|K| ≡ 1 (mod 4)`. -/
theorem openPathNormTrace_ordinary_two {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (hq : Fintype.card K % 4 = 1) :
    openPathNormTrace K hq [.ordinary 2] =
      1 / ((Fintype.card Kˣ : ℝ) * Real.sqrt (Fintype.card K : ℝ)) := by
  have hdiag : evalOpenPath K hq [.ordinary 2] = Matrix.diagonal (torusVertexV K) := by
    simp only [evalOpenPath, evalOpenLetter, ordinaryOp, Matrix.mul_one]
    congr 1
    funext x
    have hU : (Polynomial.Chebyshev.U ℝ ((2 - 1 : ℕ) : ℤ)).eval (torusVertexV K x / 2) =
        torusVertexV K x := by
      change (Polynomial.Chebyshev.U ℝ (1 : ℤ)).eval (torusVertexV K x / 2) = torusVertexV K x
      rw [Polynomial.Chebyshev.U_one]
      simp only [Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X]
      ring
    exact hU
  have hsum : ∑ x : Kˣ, torusVertexV K x = 1 / Real.sqrt (Fintype.card K : ℝ) := by
    simp_rw [torusVertexV_eq_sum hq, ← Finset.mul_sum]
    rw [Finset.sum_comm]
    have hinner : ∀ z : K,
        ∑ x : Kˣ, (quadraticChar K z : ℝ) * (quadraticChar K (z - 1) : ℝ) *
            (quadraticChar K (z - (x : K)) : ℝ) =
          -(quadraticChar K z : ℝ) ^ 2 * (quadraticChar K (z - 1) : ℝ) := by
      intro z
      rw [← Finset.mul_sum, sum_units_quadraticChar_sub hq z]
      ring
    simp_rw [hinner]
    have houter : ∑ z : K, -(quadraticChar K z : ℝ) ^ 2 * (quadraticChar K (z - 1) : ℝ) = 1 := by
      have hterm : ∀ z : K,
          -(quadraticChar K z : ℝ) ^ 2 * (quadraticChar K (z - 1) : ℝ) =
            if z = 0 then 0 else -(quadraticChar K (z - 1) : ℝ) := by
        intro z
        by_cases hz : z = 0
        · subst hz; simp
        · have hsq : (quadraticChar K z : ℝ) ^ 2 = 1 := by exact_mod_cast quadraticChar_sq_one hz
          simp only [hz, ↓reduceIte, hsq]
          ring
      simp_rw [hterm]
      have htot : ∑ z : K, (quadraticChar K (z - 1) : ℝ) = 0 := by
        have hZ : ∑ z : K, quadraticChar K (z - 1) = 0 := by
          have heq : ∑ z : K, quadraticChar K (z - 1) = ∑ y : K, quadraticChar K y :=
            Fintype.sum_equiv (Equiv.subRight (1 : K)) _ _ fun _ => rfl
          rw [heq]
          exact quadraticChar_sum_zero (Basic.ringChar_ne_two_of_card_mod_four hq)
        exact_mod_cast hZ
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : K))] at htot ⊢
      simp only [↓reduceIte, zero_add]
      have hcongr : ∑ z ∈ Finset.univ.erase (0 : K),
            (if z = 0 then (0 : ℝ) else -(quadraticChar K (z - 1) : ℝ)) =
          -(∑ z ∈ Finset.univ.erase (0 : K), (quadraticChar K (z - 1) : ℝ)) := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun z hz => by simp [(Finset.mem_erase.mp hz).1]
      rw [hcongr]
      have h0 : (quadraticChar K ((0 : K) - 1) : ℝ) = 1 := by
        rw [zero_sub, Basic.quadraticChar_neg_one_of_card_mod_four hq]; norm_num
      linarith
    rw [houter, mul_one]
  rw [openPathNormTrace, hdiag, Matrix.trace_diagonal, hsum, div_div, mul_comm]

/-- regression word `[M_{1,0}, d₁, M_{1,0}]`. -/
def regWordP02 : OpenPath :=
  [.mellin 1 0, .det (.mask false true), .mellin 1 0]

/-- The regression word is an `AdmissibleOpenPath`. -/
theorem admissible_regWordP02 : AdmissibleOpenPath regWordP02 :=
  admissible_mellin_d1_mellin (by decide) (by decide)

/-- On the full torus `Kˣ`, the `d₁` mask evaluates to `0` at `x = 1` (`χ(1 - 1) = 0 ≠ 1`). -/
theorem evalOpenLetter_mask_d1_at_one {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (hq : Fintype.card K % 4 = 1) :
    evalOpenLetter K hq (.det (.mask false true)) 1 1 = 0 := by
  simp [evalOpenLetter, evalDetLetter, maskMat, maskVal]

/-- On the full torus `Kˣ`, the `d₁` mask attains `-1` at `x = 1 - r ∈ Kˣ` for every nonsquare
`r ∈ K`. -/
theorem exists_evalOpenLetter_mask_d1_eq_neg_one
    {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (hq : Fintype.card K % 4 = 1) :
    ∃ x : Kˣ, evalOpenLetter K hq (.det (.mask false true)) x x = -1 := by
  obtain ⟨r, hr_nsq⟩ := FiniteField.exists_nonsquare (Basic.ringChar_ne_two_of_card_mod_four hq)
  have hr0 : r ≠ 0 := fun h => hr_nsq ⟨0, by simp [h]⟩
  have hr1 : r ≠ 1 := fun h => hr_nsq ⟨1, by simp [h]⟩
  have hqr : quadraticChar K r = -1 :=
    (quadraticChar_dichotomy hr0).resolve_left fun h =>
      hr_nsq ((quadraticChar_one_iff_isSquare hr0).mp h)
  let x : Kˣ := Units.mk0 (1 - r) (sub_ne_zero.mpr hr1.symm)
  refine ⟨x, ?_⟩
  have hx : 1 - (x : K) = r := by simp [x]
  simp [evalOpenLetter, evalDetLetter, maskMat, maskVal, hx, hqr]

/-- regression check: the `d₁` mask is strictly non-identity on the full torus
`Kˣ`. -/
theorem evalOpenLetter_mask_d1_ne_one {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (hq : Fintype.card K % 4 = 1) :
    evalOpenLetter K hq (.det (.mask false true)) ≠ 1 := by
  intro h
  have h1 := congrFun (congrFun h 1) 1
  rw [evalOpenLetter_mask_d1_at_one hq, Matrix.one_apply_eq] at h1
  norm_num at h1

/-- regression check: the `d₀` mask is strictly non-identity on the full torus
`Kˣ`. -/
theorem evalOpenLetter_mask_d0_ne_one {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (hq : Fintype.card K % 4 = 1) :
    evalOpenLetter K hq (.det (.mask true false)) ≠ 1 := by
  obtain ⟨r, hr_nsq⟩ := FiniteField.exists_nonsquare (Basic.ringChar_ne_two_of_card_mod_four hq)
  have hr0 : r ≠ 0 := fun h => hr_nsq ⟨0, by simp [h]⟩
  have hqr : quadraticChar K r = -1 :=
    (quadraticChar_dichotomy hr0).resolve_left fun h =>
      hr_nsq ((quadraticChar_one_iff_isSquare hr0).mp h)
  let x : Kˣ := Units.mk0 r hr0
  intro h
  have hx := congrFun (congrFun h x) x
  simp only [evalOpenLetter, evalDetLetter, maskMat, maskVal, Matrix.diagonal_apply_eq,
    Matrix.one_apply_eq, ↓reduceIte, Bool.false_eq_true, mul_one, x, Units.val_mk0, hqr,
    Int.cast_neg, Int.cast_one] at hx
  norm_num at hx

private theorem sum_units_mulChar_eq_zero {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    {η : MulChar K ℂ} (hη : η ≠ 1) :
    ∑ y : Kˣ, η (y : K) = 0 := by
  have hex : ∃ a : Kˣ, η (a : K) ≠ 1 := by
    by_contra hall
    push Not at hall
    apply hη
    ext x
    rw [hall x, MulChar.one_apply x.isUnit]
  obtain ⟨a, ha⟩ := hex
  apply (mul_eq_zero.mp (show (η (a : K) - 1) * ∑ y : Kˣ, η (y : K) = 0 from by
    rw [sub_mul, one_mul, sub_eq_zero, Finset.mul_sum]
    refine Fintype.sum_equiv (Equiv.mulLeft a) _ _ fun y => ?_
    simp [map_mul])).resolve_left (sub_ne_zero.mpr ha)

/-- The constant vector `1` on `Kˣ` is an eigenvector of `mellinOp K hq a b` with eigenvalue
`mellinMult K hq a b 1`. -/
theorem mellinOp_mulVec_ones {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (hq : Fintype.card K % 4 = 1) (a b : ℕ) :
    mellinOp K hq a b *ᵥ (fun _ : Kˣ => (1 : ℝ)) = fun _ => mellinMult K hq a b 1 := by
  classical
  let _ : Fintype (MulChar K ℂ) := mulCharFintype K
  funext x
  simp only [Matrix.mulVec, dotProduct, mellinOp, Matrix.of_apply, mul_one, ← Complex.re_sum]
  have hsum :
      ∑ y : Kˣ, ((Fintype.card Kˣ : ℂ)⁻¹) *
          ∑ η : MulChar K ℂ, (mellinMult K hq a b η : ℂ) * η ((x : K) / (y : K)) =
        (mellinMult K hq a b 1 : ℂ) := by
    rw [← Finset.mul_sum, Finset.sum_comm]
    have hinner : ∀ η : MulChar K ℂ,
        ∑ y : Kˣ, (mellinMult K hq a b η : ℂ) * η ((x : K) / (y : K)) =
          if η = 1 then (mellinMult K hq a b 1 : ℂ) * (Fintype.card Kˣ : ℂ) else 0 := by
      intro η
      rw [← Finset.mul_sum]
      by_cases hη : η = 1
      · subst hη
        simp only [↓reduceIte]
        congr 1
        have h1 : ∀ y : Kˣ, (1 : MulChar K ℂ) ((x : K) / (y : K)) = 1 := fun y =>
          MulChar.one_apply (isUnit_iff_ne_zero.mpr (div_ne_zero (Units.ne_zero x)
            (Units.ne_zero y)))
        simp [h1]
      · simp only [hη, ↓reduceIte]
        have h0 : ∑ y : Kˣ, η ((x : K) / (y : K)) = 0 := by
          have hrew : ∀ y : Kˣ, η ((x : K) / (y : K)) = η (x : K) * η ((y⁻¹ : Kˣ) : K) := by
            intro y
            rw [div_eq_mul_inv, map_mul, Units.val_inv_eq_inv_val]
          simp_rw [hrew, ← Finset.mul_sum]
          have hinv : ∑ y : Kˣ, η ((y⁻¹ : Kˣ) : K) = ∑ y : Kˣ, η (y : K) :=
            Fintype.sum_equiv (Equiv.inv Kˣ) _ _ fun _ => rfl
          rw [hinv, sum_units_mulChar_eq_zero hη, mul_zero]
        rw [h0, mul_zero]
    simp_rw [hinner]
    rw [Finset.sum_eq_single (1 : MulChar K ℂ)]
    · simp only [↓reduceIte]
      have hne : (Fintype.card Kˣ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
      field_simp [hne]
    · intro η _ hη; simp [hη]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hsum, Complex.ofReal_re]

/-- **mandatory regression test:** on the full torus `Kˣ`, for every finite field
`K` with `|K| ≡ 1 (mod 4)`, the admissible word `regWordP02 = [M_{1,0}, d₁, M_{1,0}]` does NOT
collapse to `M_{1,0}^2`. In fact their quadratic forms on the all-ones vector have opposite signs:
`-(2/q)^2 < 0 < (2/q)^2 (q - 1)`. -/
theorem evalOpenPath_regWordP02_ne_mellin_sq
    {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (hq : Fintype.card K % 4 = 1) :
    evalOpenPath K hq regWordP02 ≠ (evalOpenLetter K hq (.mellin 1 0)) ^ 2 := by
  let v : Kˣ → ℝ := fun _ => 1
  set lam : ℝ := mellinMult K hq 1 0 1
  have hlam_eq : lam = 2 / (Fintype.card K : ℝ) := by
    dsimp only [lam, mellinMult]
    have hU1 : (Polynomial.Chebyshev.U ℝ (1 : ℤ)).eval
        ((Paley.mellinSignedSum K hq 1).re / 2) = (Paley.mellinSignedSum K hq 1).re := by
      rw [Polynomial.Chebyshev.U_one]
      simp only [Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X]
      ring
    have hU0 : (Polynomial.Chebyshev.U ℝ (0 : ℤ)).eval
        ((Paley.mellinSignedSum K hq (1 * (quadraticChar K).ringHomComp (Int.castRingHom ℂ))).re /
          2) = 1 := by
      rw [Polynomial.Chebyshev.U_zero]; simp
    have hre : (2 / (Fintype.card K : ℂ)).re = 2 / (Fintype.card K : ℝ) := by
      have hcast : ((2 / (Fintype.card K : ℝ) : ℝ) : ℂ) = 2 / (Fintype.card K : ℂ) := by
        push_cast; rfl
      rw [← hcast, Complex.ofReal_re]
    rw [Nat.cast_one, Nat.cast_zero, hU1, hU0, mul_one, mellinSignedSum_one_eq hq, hre]
  have hlam_pos : 0 < lam := by
    rw [hlam_eq]
    have hqpos : (0 : ℝ) < (Fintype.card K : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    positivity
  have hM := mellinOp_mulVec_ones hq 1 0
  have hsym := mellinOp_transpose hq 1 0
  have hlhs : dotProduct v (evalOpenPath K hq regWordP02 *ᵥ v) = -(lam ^ 2) := by
    simp only [regWordP02, evalOpenPath, evalOpenLetter, evalDetLetter, Matrix.mul_one,
      ← Matrix.mulVec_mulVec]
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hsym, hM]
    simp only [maskMat, Matrix.mulVec_diagonal, dotProduct, maskVal, Bool.false_eq_true,
      ↓reduceIte, one_mul]
    have hsum : ∑ x : Kˣ, lam * ((quadraticChar K (1 - (x : K)) : ℝ) * lam) =
        lam ^ 2 * ∑ x : Kˣ, (quadraticChar K (1 - (x : K)) : ℝ) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [hsum, sum_units_quadraticChar_one_sub hq]
    ring
  have hrhs : dotProduct v (((evalOpenLetter K hq (.mellin 1 0)) ^ 2) *ᵥ v) =
      lam ^ 2 * (Fintype.card Kˣ : ℝ) := by
    simp only [evalOpenLetter, sq, ← Matrix.mulVec_mulVec]
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hsym, hM]
    simp only [dotProduct, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring
  intro heq
  have hdot : dotProduct v (evalOpenPath K hq regWordP02 *ᵥ v) =
      dotProduct v (((evalOpenLetter K hq (.mellin 1 0)) ^ 2) *ᵥ v) := by
    rw [heq]
  rw [hlhs, hrhs] at hdot
  have hcard_pos : (0 : ℝ) < (Fintype.card Kˣ : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  nlinarith [sq_pos_of_pos hlam_pos]

/-- Prime-field specialization of the regression test for every prime
`p ≡ 1 (mod 4)`. -/
theorem evalOpenPath_regWordP02_ne_mellin_sq_zmod (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 1) :
    let hq : Fintype.card (ZMod p) % 4 = 1 := by simpa [ZMod.card] using hp4
    AdmissibleOpenPath regWordP02 ∧
      evalOpenLetter (ZMod p) hq (.det (.mask false true)) ≠ 1 ∧
      evalOpenPath (ZMod p) hq regWordP02 ≠ (evalOpenLetter (ZMod p) hq (.mellin 1 0)) ^ 2 := by
  intro hq
  exact ⟨admissible_regWordP02, evalOpenLetter_mask_d1_ne_one hq,
    evalOpenPath_regWordP02_ne_mellin_sq hq⟩

private theorem sum_mulChar_units_eq {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (u : Kˣ) :
    let _ : Fintype (MulChar K ℂ) := mulCharFintype K
    ∑ η : MulChar K ℂ, η (u : K) = if u = 1 then (Fintype.card Kˣ : ℂ) else 0 := by
  let _ : Fintype (MulChar K ℂ) := mulCharFintype K
  split_ifs with hu
  · subst hu
    have hcard : Fintype.card (MulChar K ℂ) = Fintype.card Kˣ :=
      Fintype.card_congr (MulChar.mulEquiv_units K ℂ).some.toEquiv
    simp [hcard]
  · have hne1 : (u : K) ≠ 1 := fun h => hu (Units.ext h)
    obtain ⟨χ, hχ⟩ := MulChar.exists_apply_ne_one_of_hasEnoughRootsOfUnity K ℂ hne1
    apply (mul_eq_zero.mp (show (χ (u : K) - 1) * ∑ η : MulChar K ℂ, η (u : K) = 0 from by
      rw [sub_mul, one_mul, sub_eq_zero, Finset.mul_sum]
      exact Fintype.sum_equiv (Equiv.mulLeft χ) _ _ fun _ => rfl)).resolve_left
    exact sub_ne_zero.mpr hχ

private theorem mellinMult_one_zero_cast {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (hq : Fintype.card K % 4 = 1) (η : MulChar K ℂ) :
    (mellinMult K hq 1 0 η : ℂ) = Paley.mellinSignedSum K hq η := by
  have hmult : mellinMult K hq 1 0 η = (Paley.mellinSignedSum K hq η).re := by
    dsimp only [mellinMult]
    have hU1 : (Polynomial.Chebyshev.U ℝ (1 : ℤ)).eval
        ((Paley.mellinSignedSum K hq η).re / 2) = (Paley.mellinSignedSum K hq η).re := by
      rw [Polynomial.Chebyshev.U_one]
      simp only [Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X]
      ring
    have hU0 : (Polynomial.Chebyshev.U ℝ (0 : ℤ)).eval
        ((Paley.mellinSignedSum K hq (η * (quadraticChar K).ringHomComp (Int.castRingHom ℂ))).re /
          2) = 1 := by
      rw [Polynomial.Chebyshev.U_zero]; simp
    rw [Nat.cast_one, Nat.cast_zero, hU1, hU0, mul_one]
  rw [hmult]
  exact Complex.conj_eq_iff_re.mp (mellinSignedSum_real_of_quad hq η)

private theorem mellinSignedSum_eq_sum_units {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (hq : Fintype.card K % 4 = 1) (η : MulChar K ℂ) :
    Paley.mellinSignedSum K hq η =
      ∑ t : Kˣ,
        η (t : K) *
          (((Fintype.card K : ℝ)⁻¹ * (quadraticChar K (1 - (t : K)) : ℝ) *
            (LegendreSecondMoment.legendreTraceSum K (t : K) : ℝ) : ℝ) : ℂ) := by
  unfold Paley.mellinSignedSum
  have h1 :
      ∑ t ∈ (Finset.univ.erase (0 : K)).erase (1 : K),
          η t * (quadraticChar K (1 - t) : ℂ) *
            ∑ z : K, (quadraticChar K (z * (z - 1) * (z - t)) : ℂ) =
        ∑ t ∈ Finset.univ.erase (0 : K),
          η t * (quadraticChar K (1 - t) : ℂ) *
            ∑ z : K, (quadraticChar K (z * (z - 1) * (z - t)) : ℂ) := by
    rw [← Finset.add_sum_erase _ _
      (Finset.mem_erase.mpr ⟨one_ne_zero, Finset.mem_univ (1 : K)⟩)]
    simp
  rw [h1, Finset.mul_sum]
  symm
  refine Finset.sum_bij (fun (t : Kˣ) _ => (t : K))
    (fun t _ => Finset.mem_erase.mpr ⟨Units.ne_zero t, Finset.mem_univ _⟩)
    (fun t₁ _ t₂ _ h => Units.ext h)
    (fun a ha => ⟨Units.mk0 a (Finset.mem_erase.mp ha).1, Finset.mem_univ _, rfl⟩)
    (fun t _ => ?_)
  have hS :
      ((LegendreSecondMoment.legendreTraceSum K (t : K) : ℝ) : ℂ) =
        ∑ z : K, (quadraticChar K (z * (z - 1) * (z - (t : K))) : ℂ) := by
    simp only [LegendreSecondMoment.legendreTraceSum, Int.cast_sum, Complex.ofReal_sum,
      Complex.ofReal_intCast]
  simp only [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast,
    Complex.ofReal_intCast, hS]
  ring

private theorem mellinOp_one_zero_apply {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (hq : Fintype.card K % 4 = 1) (x y : Kˣ) :
    mellinOp K hq 1 0 x y =
      (Fintype.card K : ℝ)⁻¹ * (quadraticChar K (1 - ((y * x⁻¹ : Kˣ) : K)) : ℝ) *
        (LegendreSecondMoment.legendreTraceSum K ((y * x⁻¹ : Kˣ) : K) : ℝ) := by
  let _ : Fintype (MulChar K ℂ) := mulCharFintype K
  let f : Kˣ → ℝ := fun t =>
    (Fintype.card K : ℝ)⁻¹ * (quadraticChar K (1 - (t : K)) : ℝ) *
      (LegendreSecondMoment.legendreTraceSum K (t : K) : ℝ)
  change (((Fintype.card Kˣ : ℂ)⁻¹) *
    ∑ η : MulChar K ℂ, (mellinMult K hq 1 0 η : ℂ) * η ((x : K) / (y : K))).re = f (y * x⁻¹)
  have hsum :
      ((Fintype.card Kˣ : ℂ)⁻¹) *
          ∑ η : MulChar K ℂ, (mellinMult K hq 1 0 η : ℂ) * η ((x : K) / (y : K)) =
        (f (y * x⁻¹) : ℂ) := by
    have hstep1 :
        ∑ η : MulChar K ℂ, (mellinMult K hq 1 0 η : ℂ) * η ((x : K) / (y : K)) =
          ∑ t : Kˣ, (f t : ℂ) * ∑ η : MulChar K ℂ, η (((t * (x * y⁻¹) : Kˣ) : K)) := by
      have hterm : ∀ η : MulChar K ℂ,
          (mellinMult K hq 1 0 η : ℂ) * η ((x : K) / (y : K)) =
            ∑ t : Kˣ, (f t : ℂ) * η (((t * (x * y⁻¹) : Kˣ) : K)) := by
        intro η
        rw [mellinMult_one_zero_cast hq η, mellinSignedSum_eq_sum_units hq η, Finset.sum_mul]
        refine Finset.sum_congr rfl fun t _ => ?_
        have hval : ((t * (x * y⁻¹) : Kˣ) : K) = (t : K) * ((x : K) / (y : K)) := by
          simp [Units.val_mul, Units.val_inv_eq_inv_val, div_eq_mul_inv]
        rw [hval, map_mul]
        ring
      simp_rw [hterm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [← Finset.mul_sum]
    rw [hstep1]
    have hinner : ∀ t : Kˣ,
        (f t : ℂ) * ∑ η : MulChar K ℂ, η (((t * (x * y⁻¹) : Kˣ) : K)) =
          if t = y * x⁻¹ then (f (y * x⁻¹) : ℂ) * (Fintype.card Kˣ : ℂ) else 0 := by
      intro t
      rw [sum_mulChar_units_eq (t * (x * y⁻¹))]
      have hiff : t * (x * y⁻¹) = 1 ↔ t = y * x⁻¹ := by
        constructor
        · intro h
          have h1 := congrArg (· * (y * x⁻¹)) h
          simp only [one_mul, mul_assoc] at h1
          rw [← mul_assoc y⁻¹ y, inv_mul_cancel, one_mul, mul_inv_cancel, mul_one] at h1
          exact h1
        · intro h
          rw [h, mul_assoc, ← mul_assoc x⁻¹ x, inv_mul_cancel, one_mul, mul_inv_cancel]
      by_cases ht : t = y * x⁻¹
      · subst ht
        simp [hiff.mpr rfl]
      · have hne : t * (x * y⁻¹) ≠ 1 := fun h => ht (hiff.mp h)
        simp [ht, hne]
    simp_rw [hinner]
    rw [Finset.sum_eq_single (y * x⁻¹)]
    · simp only [↓reduceIte]
      have hne : (Fintype.card Kˣ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
      field_simp [hne]
    · intro t _ ht; simp [ht]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hsum, Complex.ofReal_re]

private theorem mellinOp_one_zero_sq_diag {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (hq : Fintype.card K % 4 = 1) (x : Kˣ) :
    (mellinOp K hq 1 0 * mellinOp K hq 1 0) x x =
      ((Fintype.card K : ℝ) ^ 2 - 2 * (Fintype.card K : ℝ) - 3) / (Fintype.card K : ℝ) ^ 2 := by
  have hsym := mellinOp_transpose hq 1 0
  have hdiag : (mellinOp K hq 1 0 * mellinOp K hq 1 0) x x =
      ∑ y : Kˣ, (mellinOp K hq 1 0 x y) ^ 2 := by
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun y _ => ?_
    have hxy : mellinOp K hq 1 0 y x = mellinOp K hq 1 0 x y :=
      congrFun (congrFun hsym x) y
    rw [hxy, sq]
  rw [hdiag]
  simp_rw [mellinOp_one_zero_apply hq x]
  have hreindex :
      ∑ y : Kˣ, ((Fintype.card K : ℝ)⁻¹ * (quadraticChar K (1 - ((y * x⁻¹ : Kˣ) : K)) : ℝ) *
          (LegendreSecondMoment.legendreTraceSum K ((y * x⁻¹ : Kˣ) : K) : ℝ)) ^ 2 =
        ∑ t : Kˣ, ((Fintype.card K : ℝ)⁻¹ * (quadraticChar K (1 - (t : K)) : ℝ) *
          (LegendreSecondMoment.legendreTraceSum K (t : K) : ℝ)) ^ 2 :=
    Fintype.sum_equiv (Equiv.mulRight x⁻¹) _ _ fun _ => rfl
  rw [hreindex]
  have hterm_units :
      ∑ t : Kˣ, ((Fintype.card K : ℝ)⁻¹ * (quadraticChar K (1 - (t : K)) : ℝ) *
          (LegendreSecondMoment.legendreTraceSum K (t : K) : ℝ)) ^ 2 =
        ((Fintype.card K : ℝ) ^ 2)⁻¹ *
          ∑ t ∈ Finset.univ.filter (fun u : K => u ≠ 0 ∧ u ≠ 1),
            (LegendreSecondMoment.legendreTraceSum K t : ℝ) ^ 2 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : Kˣ))]
    simp only [Units.val_one, sub_self, quadraticChar_zero, Int.cast_zero, mul_zero, zero_mul,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add]
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun (t : Kˣ) _ => (t : K))
      (fun t ht => Finset.mem_filter.mpr ⟨Finset.mem_univ _, Units.ne_zero t,
        fun h1 => (Finset.mem_erase.mp ht).1 (Units.ext h1)⟩)
      (fun t₁ _ t₂ _ h => Units.ext h)
      (fun a ha =>
        let ha' := Finset.mem_filter.mp ha
        ⟨Units.mk0 a ha'.2.1,
          Finset.mem_erase.mpr ⟨fun h => ha'.2.2 (congrArg Units.val h), Finset.mem_univ _⟩, rfl⟩)
      (fun t ht => ?_)
    have ht1 : (1 : K) - (t : K) ≠ 0 :=
      sub_ne_zero.mpr fun h => (Finset.mem_erase.mp ht).1 (Units.ext h.symm)
    have hchi2 : (quadraticChar K (1 - (t : K)) : ℝ) ^ 2 = 1 := by
      exact_mod_cast quadraticChar_sq_one ht1
    rw [mul_pow, mul_pow, inv_pow, hchi2, mul_one]
  rw [hterm_units]
  have hmomZ := LegendreSecondMoment.sum_sq_legendreTraceSum_punctured
    (Basic.ringChar_ne_two_of_card_mod_four hq)
  have hmomR :
      ∑ t ∈ Finset.univ.filter (fun u : K => u ≠ 0 ∧ u ≠ 1),
          (LegendreSecondMoment.legendreTraceSum K t : ℝ) ^ 2 =
        (Fintype.card K : ℝ) ^ 2 - 2 * (Fintype.card K : ℝ) - 3 := by
    have hR := congrArg (Int.cast : ℤ → ℝ) hmomZ
    simpa only [Int.cast_sum, Int.cast_pow, Int.cast_sub, Int.cast_mul, Int.cast_natCast,
      Int.cast_ofNat] using hR
  rw [hmomR, inv_mul_eq_div]

/-- **exact closed-form trace identity for `regWordP02`:**
for every finite field `K` with `|K| ≡ 1 (mod 4)`, the full-torus normalized trace of
`regWordP02 = [M_{1,0}, d₁, M_{1,0}]` equals
`-((|K|² - 2|K| - 3) / ((|K| - 1) |K|²))`. -/
theorem openPathNormTrace_regWordP02_eq {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (hq : Fintype.card K % 4 = 1) :
    openPathNormTrace K hq regWordP02 =
      -(((Fintype.card K : ℝ) ^ 2 - 2 * (Fintype.card K : ℝ) - 3) /
        (((Fintype.card K : ℝ) - 1) * (Fintype.card K : ℝ) ^ 2)) := by
  set M : Matrix Kˣ Kˣ ℝ := mellinOp K hq 1 0
  set D : Matrix Kˣ Kˣ ℝ := maskMat K false true
  have heval : evalOpenPath K hq regWordP02 = M * (D * M) := by
    simp [regWordP02, evalOpenPath, evalOpenLetter, evalDetLetter, M, D]
  have htr : (evalOpenPath K hq regWordP02).trace = (D * (M * M)).trace := by
    rw [heval, Matrix.trace_mul_comm, Matrix.mul_assoc]
  have htr_val :
      (D * (M * M)).trace =
        -(((Fintype.card K : ℝ) ^ 2 - 2 * (Fintype.card K : ℝ) - 3) /
          (Fintype.card K : ℝ) ^ 2) := by
    simp only [Matrix.trace, Matrix.diag, D, maskMat, Matrix.diagonal_mul, maskVal,
      Bool.false_eq_true, ↓reduceIte, one_mul]
    dsimp only [M]
    simp_rw [mellinOp_one_zero_sq_diag hq]
    rw [← Finset.sum_mul, sum_units_quadraticChar_one_sub hq]
    ring
  have hcard : (Fintype.card Kˣ : ℝ) = (Fintype.card K : ℝ) - 1 := by
    rw [Fintype.card_units, Nat.cast_sub Fintype.one_lt_card.le, Nat.cast_one]
  rw [openPathNormTrace, htr, htr_val, hcard, neg_div, div_div, mul_comm ((Fintype.card K : ℝ) ^ 2)]

/-- Exact `O(1/|K|)` trace-cancellation corollary for `regWordP02` across every finite field `K`
with `|K| ≡ 1 (mod 4)`. -/
theorem abs_openPathNormTrace_regWordP02_le {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (hq : Fintype.card K % 4 = 1) :
    |openPathNormTrace K hq regWordP02| ≤ 1 / (Fintype.card K : ℝ) := by
  rw [openPathNormTrace_regWordP02_eq hq, abs_neg]
  have h5_nat : 5 ≤ Fintype.card K := by
    have hgt : 1 < Fintype.card K := Fintype.one_lt_card
    omega
  have h5 : (5 : ℝ) ≤ (Fintype.card K : ℝ) := by exact_mod_cast h5_nat
  set q : ℝ := (Fintype.card K : ℝ)
  have hnum_nn : 0 ≤ q ^ 2 - 2 * q - 3 := by nlinarith
  have hq1_pos : 0 < q - 1 := by linarith
  have hq_pos : 0 < q := by linarith
  have hden_pos : 0 < (q - 1) * q ^ 2 := mul_pos hq1_pos (sq_pos_of_pos hq_pos)
  rw [abs_of_nonneg (div_nonneg hnum_nn hden_pos.le)]
  rw [div_le_div_iff₀ hden_pos hq_pos]
  nlinarith

/-- Square-root-cancellation corollary for `regWordP02`:
`|openPathNormTrace K hq regWordP02| ≤ 1 / √|K|` uniformly for all `|K| ≡ 1 (mod 4)`. -/
theorem abs_openPathNormTrace_regWordP02_le_inv_sqrt
    {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (hq : Fintype.card K % 4 = 1) :
    |openPathNormTrace K hq regWordP02| ≤ 1 / Real.sqrt (Fintype.card K : ℝ) := by
  have h1 := abs_openPathNormTrace_regWordP02_le hq
  have hq1 : (1 : ℝ) ≤ (Fintype.card K : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := K)
  have hsqrt_pos : 0 < Real.sqrt (Fintype.card K : ℝ) :=
    Real.sqrt_pos.mpr (by linarith)
  have hsqrt1 : (1 : ℝ) ≤ Real.sqrt (Fintype.card K : ℝ) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt hq1
  have hsqrt_le : Real.sqrt (Fintype.card K : ℝ) ≤ (Fintype.card K : ℝ) := by
    nlinarith [Real.sq_sqrt (by linarith : (0 : ℝ) ≤ (Fintype.card K : ℝ)), hsqrt1]
  exact h1.trans (one_div_le_one_div_of_le hsqrt_pos hsqrt_le)

/-! ### Concrete Euclidean operator-norm bounds for full-torus `evalOpenPath` -/

private theorem abs_quadraticChar_le_one {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (a : K) : |(quadraticChar K a : ℝ)| ≤ 1 := by
  by_cases ha : a = 0
  · simp [ha]
  · have hsq : (quadraticChar K a : ℝ) ^ 2 = 1 := by
      exact_mod_cast quadraticChar_sq_one ha
    rw [← sq_abs] at hsq
    nlinarith [abs_nonneg (quadraticChar K a : ℝ)]

/-- Every Klein-group mask matrix on `Kˣ` has Euclidean operator norm `≤ 1`. -/
theorem matOpNormLe_maskMat (K : Type*) [Field K] [Fintype K] [DecidableEq K] (b₀ b₁ : Bool) :
    Quartet.matOpNormLe (maskMat K b₀ b₁) 1 := by
  refine Quartet.matOpNormLe_diagonal (by norm_num) fun x => ?_
  unfold maskVal
  rw [abs_mul]
  have h0 : |if b₀ then (quadraticChar K (x : K) : ℝ) else 1| ≤ 1 := by
    cases b₀
    · norm_num
    · exact abs_quadraticChar_le_one (x : K)
  have h1 : |if b₁ then (quadraticChar K (1 - (x : K)) : ℝ) else 1| ≤ 1 := by
    cases b₁
    · norm_num
    · exact abs_quadraticChar_le_one (1 - (x : K))
  exact (mul_le_mul h0 h1 (abs_nonneg _) (by norm_num)).trans (by norm_num)

private def permProjMat (K : Type*) [Field K] [Fintype K] [DecidableEq K]
    (π : Equiv.Perm (Fin 3)) : Matrix (Option K) (Option K) ℝ :=
  Matrix.of fun u v => if Spectral.pgl2Act (Quartet.permPGL π) v = u then 1 else 0

private theorem matOpNormLe_permProjMat (K : Type*) [Field K] [Fintype K] [DecidableEq K]
    (π : Equiv.Perm (Fin 3)) :
    Quartet.matOpNormLe (permProjMat K π) 1 := by
  refine ⟨by norm_num, fun v => ?_⟩
  have hmv : ∀ u : Option K,
      (permProjMat K π *ᵥ v) u = v (Spectral.pgl2Act (Quartet.permPGL π)⁻¹ u) := by
    intro u
    simp only [Matrix.mulVec, dotProduct, permProjMat, Matrix.of_apply]
    rw [Finset.sum_eq_single (Spectral.pgl2Act (Quartet.permPGL π)⁻¹ u)]
    · rw [← Spectral.pgl2Act_mul, mul_inv_cancel, Spectral.pgl2Act_one]
      simp
    · intro w _ hne
      have hne' : Spectral.pgl2Act (Quartet.permPGL π) w ≠ u := by
        intro h
        apply hne
        rw [← h, ← Spectral.pgl2Act_mul, inv_mul_cancel, Spectral.pgl2Act_one]
      simp [hne']
    · intro h; exact absurd (Finset.mem_univ _) h
  have hdot : dotProduct (permProjMat K π *ᵥ v) (permProjMat K π *ᵥ v) = dotProduct v v := by
    simp only [dotProduct, hmv]
    exact Fintype.sum_bijective _ (Spectral.pgl2Act_bijective (Quartet.permPGL π)⁻¹) _ _
      (fun _ => rfl)
  rw [hdot]; simp

/-- Every full-torus mark-permutation matrix `permTorusMat K π` is a submatrix of a projective
permutation matrix, hence has operator norm `≤ 1`. -/
theorem matOpNormLe_permTorusMat (K : Type*) [Field K] [Fintype K] [DecidableEq K]
    (π : Equiv.Perm (Fin 3)) :
    Quartet.matOpNormLe (permTorusMat K π) 1 := by
  have hsub : permTorusMat K π =
      (permProjMat K π).submatrix (fun x : Kˣ => some (x : K)) (fun x : Kˣ => some (x : K)) := rfl
  rw [hsub]
  exact Quartet.matOpNormLe_submatrix (matOpNormLe_permProjMat K π)
    (fun x : Kˣ => some (x : K)) (fun _ _ h => Units.ext (Option.some.inj h))

private theorem matOpNormLe_projU {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (hq : Fintype.card K % 4 = 1) :
    Quartet.matOpNormLe (Spectral.projU K) 1 := by
  refine ⟨by norm_num, fun v => ?_⟩
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
    (Spectral.projU_isSymm hq).eq, Matrix.mulVec_mulVec, Spectral.projU_mul_self hq,
    Matrix.one_mulVec]
  simp

/-- The full-torus conference operator `confTorusOp K` has Euclidean operator norm `≤ 1`. -/
theorem matOpNormLe_confTorusOp {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (hq : Fintype.card K % 4 = 1) :
    Quartet.matOpNormLe (confTorusOp K) 1 :=
  Quartet.matOpNormLe_submatrix (matOpNormLe_projU hq)
    (fun x : Kˣ => some (x : K)) (fun _ _ h => Units.ext (Option.some.inj h))

/-- Unconditional prime-field Hasse bound `|torusVertexV (ZMod p) x| ≤ 2` for EVERY `x ∈ (ZMod p)ˣ`
(using Manin's `legendre_hasse` away from `x = 1` and exact character-sum cancellation `-1 / √p`
at `x = 1`). -/
theorem torusVertexV_hasse_bound {p : ℕ} [Fact p.Prime] (hp4 : p % 4 = 1) (x : (ZMod p)ˣ) :
    |torusVertexV (ZMod p) x| ≤ 2 := by
  have hq : Fintype.card (ZMod p) % 4 = 1 := by simpa [ZMod.card] using hp4
  have hp5 : 5 ≤ p := by simpa only [ZMod.card] using Basic.card_ge_five_of_card_mod_four hq
  have hs : 0 < Real.sqrt p := by positivity
  rw [torusVertexV_eq_sum hq x, ZMod.card]
  by_cases hx1 : (x : ZMod p) = 1
  · rw [hx1]
    have hsum1 : ∑ z : ZMod p,
        (quadraticChar (ZMod p) z : ℝ) * (quadraticChar (ZMod p) (z - 1) : ℝ) *
          (quadraticChar (ZMod p) (z - 1) : ℝ) = -1 := by
      have hterm : ∀ z : ZMod p,
          (quadraticChar (ZMod p) z : ℝ) * (quadraticChar (ZMod p) (z - 1) : ℝ) *
              (quadraticChar (ZMod p) (z - 1) : ℝ) =
            if z = 1 then 0 else (quadraticChar (ZMod p) z : ℝ) := by
        intro z
        by_cases hz : z = 1
        · subst hz; simp
        · have hsq : (quadraticChar (ZMod p) (z - 1) : ℝ) ^ 2 = 1 := by
            exact_mod_cast quadraticChar_sq_one (sub_ne_zero.mpr hz)
          simp only [hz, ↓reduceIte]
          calc (quadraticChar (ZMod p) z : ℝ) * (quadraticChar (ZMod p) (z - 1) : ℝ) *
                  (quadraticChar (ZMod p) (z - 1) : ℝ)
              = (quadraticChar (ZMod p) z : ℝ) * (quadraticChar (ZMod p) (z - 1) : ℝ) ^ 2 := by
                  ring
            _ = (quadraticChar (ZMod p) z : ℝ) := by rw [hsq, mul_one]
      simp_rw [hterm]
      have htot : ∑ z : ZMod p, (quadraticChar (ZMod p) z : ℝ) = 0 := by
        exact_mod_cast quadraticChar_sum_zero (Basic.ringChar_ne_two_of_card_mod_four hq)
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : ZMod p))] at htot ⊢
      simp only [↓reduceIte, zero_add]
      have hcongr : ∑ z ∈ Finset.univ.erase (1 : ZMod p),
            (if z = 1 then (0 : ℝ) else (quadraticChar (ZMod p) z : ℝ)) =
          ∑ z ∈ Finset.univ.erase (1 : ZMod p), (quadraticChar (ZMod p) z : ℝ) :=
        Finset.sum_congr rfl fun z hz => by simp [(Finset.mem_erase.mp hz).1]
      rw [hcongr]
      have hq1 : (quadraticChar (ZMod p) (1 : ZMod p) : ℝ) = 1 := by simp
      linarith
    rw [hsum1, abs_mul, abs_of_pos (one_div_pos.mpr hs), abs_neg, abs_one, mul_one, one_div]
    have hge1 : (1 : ℝ) ≤ Real.sqrt p := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by exact_mod_cast (by omega : 1 ≤ p))
    exact (inv_le_one_of_one_le₀ hge1).trans (by norm_num)
  · have hrew : ∑ z : ZMod p,
        (quadraticChar (ZMod p) z : ℝ) * (quadraticChar (ZMod p) (z - 1) : ℝ) *
          (quadraticChar (ZMod p) (z - (x : ZMod p)) : ℝ) =
      ∑ z : ZMod p,
        (quadraticChar (ZMod p) (z * (z - 1) * (z - (x : ZMod p))) : ℝ) := by
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [map_mul, map_mul, Int.cast_mul, Int.cast_mul]
    rw [hrew, abs_mul, abs_of_pos (one_div_pos.mpr hs), one_div, inv_mul_le_iff₀ hs, mul_comm]
    exact legendre_hasse hp5 (x : ZMod p) (Units.ne_zero x) hx1

/-- Operator-norm bound on `ordinaryOp K d` from the pointwise Hasse bound `|V(x)| ≤ 2` on `Kˣ`. -/
theorem matOpNormLe_ordinaryOp {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (hv : ∀ x : Kˣ, |torusVertexV K x| ≤ 2) (d : ℕ) :
    Quartet.matOpNormLe (ordinaryOp K d) ((max d 1 : ℕ) : ℝ) := by
  refine Quartet.matOpNormLe_diagonal (Nat.cast_nonneg _) fun x => ?_
  have hhalf : |torusVertexV K x / 2| ≤ 1 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith [hv x]
  have hU := abs_chebyshev_U_eval_le (d - 1) hhalf
  have hmax : d - 1 + 1 = max d 1 := by omega
  rwa [hmax] at hU

/-- Unconditional prime-field operator-norm bound on `ordinaryOp (ZMod p) d` via Manin's
elementary proof of Hasse's bound (`torusVertexV_hasse_bound`). -/
theorem matOpNormLe_ordinaryOp_zmod (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 1) (d : ℕ) :
    Quartet.matOpNormLe (ordinaryOp (ZMod p) d) ((max d 1 : ℕ) : ℝ) :=
  matOpNormLe_ordinaryOp (torusVertexV_hasse_bound hp4) d

/-- Parseval identity on the full torus `Kˣ` for the multiplicative characters of `Kˣ`. -/
theorem torus_parseval {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (f : Kˣ → ℝ) :
    let _ : Fintype (MulChar K ℂ) := mulCharFintype K
    ∑ η : MulChar K ℂ, ‖∑ x : Kˣ, η (x : K) * (f x : ℂ)‖ ^ 2 =
      (Fintype.card Kˣ : ℝ) * dotProduct f f := by
  let _ : Fintype (MulChar K ℂ) := mulCharFintype K
  have hexp : ∀ η : MulChar K ℂ,
      ((‖∑ x : Kˣ, η (x : K) * (f x : ℂ)‖ ^ 2 : ℝ) : ℂ) =
        ∑ x : Kˣ, ∑ y : Kˣ,
          (f x : ℂ) * (f y : ℂ) * η ((x : K) / (y : K)) := by
    intro η
    rw [Complex.sq_norm, ← Complex.mul_conj, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [map_mul, Complex.conj_ofReal, mulChar_conj_eq_inv η (Units.ne_zero y),
      div_eq_mul_inv, map_mul]
    ring
  have hC : ((∑ η : MulChar K ℂ,
        ‖∑ x : Kˣ, η (x : K) * (f x : ℂ)‖ ^ 2 : ℝ) : ℂ) =
      (((Fintype.card Kˣ : ℝ) * dotProduct f f : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    rw [Finset.sum_congr rfl fun η _ => hexp η, Finset.sum_comm]
    simp only [dotProduct, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
    rw [Finset.sum_eq_single x]
    · simp only [← Finset.mul_sum]
      rw [div_self (Units.ne_zero x)]
      simp only [map_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
      have hcard : Fintype.card (MulChar K ℂ) = Fintype.card Kˣ :=
        Fintype.card_congr (MulChar.mulEquiv_units K ℂ).some.toEquiv
      rw [hcard]; ring
    · intro y _ hyx
      simp only [← Finset.mul_sum]
      have hy0 := Units.ne_zero y
      have hne1 : (x : K) / (y : K) ≠ 1 := fun h =>
        hyx (Units.ext ((div_eq_one_iff_eq hy0).mp h).symm)
      have hzero : ∑ η : MulChar K ℂ, η ((x : K) / (y : K)) = 0 := by
        obtain ⟨χ, hχ⟩ := MulChar.exists_apply_ne_one_of_hasEnoughRootsOfUnity K ℂ hne1
        apply (mul_eq_zero.mp (show (χ ((x : K) / (y : K)) - 1) *
            ∑ η : MulChar K ℂ, η ((x : K) / (y : K)) = 0 from by
          rw [sub_mul, one_mul, sub_eq_zero, Finset.mul_sum]
          exact Fintype.sum_equiv (Equiv.mulLeft χ) _ _ fun _ => rfl)).resolve_left
        exact sub_ne_zero.mpr hχ
      rw [hzero, mul_zero]
    · intro h; exact absurd (Finset.mem_univ x) h
  exact Complex.ofReal_injective hC

/-- Concrete Euclidean operator-norm bound `‖mellinOp K hq a b‖_{2→2} ≤ (a + 1)(b + 1)` on `Kˣ`
from the uniform Mellin bound `‖h₀(η)‖ ≤ 2`. -/
theorem matOpNormLe_mellinOp {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (hq : Fintype.card K % 4 = 1)
    (hm : ∀ η : MulChar K ℂ, ‖Paley.mellinSignedSum K hq η‖ ≤ 2) (a b : ℕ) :
    Quartet.matOpNormLe (mellinOp K hq a b) (((a + 1 : ℕ) : ℝ) * ((b + 1 : ℕ) : ℝ)) := by
  let _ : Fintype (MulChar K ℂ) := mulCharFintype K
  let B : ℝ := ((a + 1 : ℕ) : ℝ) * ((b + 1 : ℕ) : ℝ)
  have hB_nn : 0 ≤ B := by positivity
  have hmult : ∀ η : MulChar K ℂ, |mellinMult K hq a b η| ≤ B := fun η => by
    unfold mellinMult
    rw [abs_mul]
    have hre : ∀ ψ : MulChar K ℂ, |(Paley.mellinSignedSum K hq ψ).re / 2| ≤ 1 := fun ψ => by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have h1 := (Complex.abs_re_le_norm (Paley.mellinSignedSum K hq ψ)).trans (hm ψ)
      linarith
    exact mul_le_mul (abs_chebyshev_U_eval_le a (hre η))
      (abs_chebyshev_U_eval_le b (hre _)) (abs_nonneg _) (Nat.cast_nonneg _)
  refine ⟨hB_nn, fun v => ?_⟩
  set u : Kˣ → ℝ := mellinOp K hq a b *ᵥ v
  have hu_nn : 0 ≤ dotProduct u u := Quartet.dotProduct_self_nonneg u
  have hv_nn : 0 ≤ dotProduct v v := Quartet.dotProduct_self_nonneg v
  let uhat : MulChar K ℂ → ℂ := fun η => ∑ x : Kˣ, η (x : K) * (u x : ℂ)
  let vhat : MulChar K ℂ → ℂ := fun η => ∑ y : Kˣ, η (y : K) * (v y : ℂ)
  have hquad : dotProduct u u =
      (((Fintype.card Kˣ : ℂ)⁻¹) *
        ∑ η : MulChar K ℂ, (mellinMult K hq a b η : ℂ) * uhat η * starRingEnd ℂ (vhat η)).re := by
    have hlhs : dotProduct u u =
        ∑ x : Kˣ, ∑ y : Kˣ, u x * (mellinOp K hq a b x y * v y) := by
      change dotProduct u (mellinOp K hq a b *ᵥ v) = _
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    rw [hlhs]
    have hre_term : ∀ x y : Kˣ,
        u x * (mellinOp K hq a b x y * v y) =
          ((u x : ℂ) * (((Fintype.card Kˣ : ℂ)⁻¹) *
            ∑ η : MulChar K ℂ, (mellinMult K hq a b η : ℂ) * η ((x : K) / (y : K))) *
            (v y : ℂ)).re := fun x y => by
      change u x * ((((Fintype.card Kˣ : ℂ)⁻¹) *
          ∑ η : MulChar K ℂ, (mellinMult K hq a b η : ℂ) * η ((x : K) / (y : K))).re * v y) = _
      generalize (((Fintype.card Kˣ : ℂ)⁻¹) *
        ∑ η : MulChar K ℂ, (mellinMult K hq a b η : ℂ) * η ((x : K) / (y : K))) = z
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        mul_zero]
      ring
    simp_rw [hre_term, ← Complex.re_sum]
    congr 1
    have hinner : ∀ η : MulChar K ℂ,
        (mellinMult K hq a b η : ℂ) * uhat η * starRingEnd ℂ (vhat η) =
          ∑ x : Kˣ, ∑ y : Kˣ,
            (u x : ℂ) * ((mellinMult K hq a b η : ℂ) * η ((x : K) / (y : K))) * (v y : ℂ) := by
      intro η
      dsimp only [uhat, vhat]
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [map_mul, Complex.conj_ofReal, mulChar_conj_eq_inv η (Units.ne_zero y),
        div_eq_mul_inv, map_mul]
      ring
    have hL :
        ∑ x : Kˣ, ∑ y : Kˣ,
            (u x : ℂ) * (((Fintype.card Kˣ : ℂ)⁻¹) *
              ∑ η : MulChar K ℂ, (mellinMult K hq a b η : ℂ) * η ((x : K) / (y : K))) *
              (v y : ℂ) =
          ∑ x : Kˣ, ∑ y : Kˣ, ∑ η : MulChar K ℂ,
            ((Fintype.card Kˣ : ℂ)⁻¹) *
              ((u x : ℂ) * ((mellinMult K hq a b η : ℂ) * η ((x : K) / (y : K))) * (v y : ℂ)) := by
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun η _ => by ring
    have hR :
        ((Fintype.card Kˣ : ℂ)⁻¹) *
            ∑ η : MulChar K ℂ, (mellinMult K hq a b η : ℂ) * uhat η * starRingEnd ℂ (vhat η) =
          ∑ x : Kˣ, ∑ y : Kˣ, ∑ η : MulChar K ℂ,
            ((Fintype.card Kˣ : ℂ)⁻¹) *
              ((u x : ℂ) * ((mellinMult K hq a b η : ℂ) * η ((x : K) / (y : K))) * (v y : ℂ)) := by
      simp_rw [hinner]
      rw [Finset.mul_sum]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun x _ => Finset.sum_comm
    exact hL.trans hR.symm
  have hcard_pos : (0 : ℝ) < (Fintype.card Kˣ : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hle_sum : dotProduct u u ≤
      B * (Fintype.card Kˣ : ℝ)⁻¹ * ∑ η : MulChar K ℂ, ‖uhat η‖ * ‖vhat η‖ := by
    rw [hquad]
    have h1 := Complex.re_le_norm (((Fintype.card Kˣ : ℂ)⁻¹) *
      ∑ η : MulChar K ℂ, (mellinMult K hq a b η : ℂ) * uhat η * starRingEnd ℂ (vhat η))
    rw [norm_mul, norm_inv, Complex.norm_natCast] at h1
    have h2 : ‖∑ η : MulChar K ℂ,
          (mellinMult K hq a b η : ℂ) * uhat η * starRingEnd ℂ (vhat η)‖ ≤
        ∑ η : MulChar K ℂ, B * (‖uhat η‖ * ‖vhat η‖) := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun η _ => ?_)
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_conj, mul_assoc]
      exact mul_le_mul_of_nonneg_right (hmult η) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    rw [← Finset.mul_sum] at h2
    calc _ ≤ (Fintype.card Kˣ : ℝ)⁻¹ * (B * ∑ η : MulChar K ℂ, ‖uhat η‖ * ‖vhat η‖) :=
          h1.trans (mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hcard_pos.le))
      _ = B * (Fintype.card Kˣ : ℝ)⁻¹ * ∑ η : MulChar K ℂ, ‖uhat η‖ * ‖vhat η‖ := by ring
  have hcs : (∑ η : MulChar K ℂ, ‖uhat η‖ * ‖vhat η‖) ^ 2 ≤
      ((Fintype.card Kˣ : ℝ) * dotProduct u u) * ((Fintype.card Kˣ : ℝ) * dotProduct v v) := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (MulChar K ℂ))
      (fun η => ‖uhat η‖) (fun η => ‖vhat η‖)
    rwa [torus_parseval u, torus_parseval v] at h
  have hsq : (dotProduct u u) ^ 2 ≤ B ^ 2 * dotProduct u u * dotProduct v v := by
    have hsq1 : (dotProduct u u) ^ 2 ≤
        (B * (Fintype.card Kˣ : ℝ)⁻¹ * ∑ η : MulChar K ℂ, ‖uhat η‖ * ‖vhat η‖) ^ 2 :=
      pow_le_pow_left₀ hu_nn hle_sum 2
    have hcoef_nn : 0 ≤ B ^ 2 * ((Fintype.card Kˣ : ℝ)⁻¹) ^ 2 := by positivity
    calc (dotProduct u u) ^ 2
        ≤ (B * (Fintype.card Kˣ : ℝ)⁻¹ * ∑ η : MulChar K ℂ, ‖uhat η‖ * ‖vhat η‖) ^ 2 := hsq1
      _ = B ^ 2 * ((Fintype.card Kˣ : ℝ)⁻¹) ^ 2 *
            (∑ η : MulChar K ℂ, ‖uhat η‖ * ‖vhat η‖) ^ 2 := by ring
      _ ≤ B ^ 2 * ((Fintype.card Kˣ : ℝ)⁻¹) ^ 2 *
            (((Fintype.card Kˣ : ℝ) * dotProduct u u) *
              ((Fintype.card Kˣ : ℝ) * dotProduct v v)) :=
          mul_le_mul_of_nonneg_left hcs hcoef_nn
      _ = B ^ 2 * dotProduct u u * dotProduct v v := by
          field_simp [hcard_pos.ne']
  rcases hu_nn.eq_or_lt with hu0 | hupos
  · rw [← hu0]; positivity
  · nlinarith

/-- Per-letter operator-norm bound for `evalOpenLetter`. -/
def openLetterNormBound : OpenLetter → ℝ
  | .det _ => 1
  | .ordinary d => ((max d 1 : ℕ) : ℝ)
  | .mellin a b => ((a + 1 : ℕ) : ℝ) * ((b + 1 : ℕ) : ℝ)

/-- Multiplicative operator-norm bound for `evalOpenPath`. -/
def openPathNormBound (w : OpenPath) : ℝ :=
  (w.map openLetterNormBound).prod

theorem openLetterNormBound_nonneg (s : OpenLetter) : 0 ≤ openLetterNormBound s := by
  cases s with
  | det _ => norm_num [openLetterNormBound]
  | ordinary d => exact Nat.cast_nonneg _
  | mellin a b => unfold openLetterNormBound; positivity

theorem openPathNormBound_nonneg (w : OpenPath) : 0 ≤ openPathNormBound w := by
  induction w with
  | nil => simp [openPathNormBound]
  | cons s w ih =>
    simp only [openPathNormBound, List.map_cons, List.prod_cons]
    exact mul_nonneg (openLetterNormBound_nonneg s) ih

/-- Concrete Euclidean operator-norm bound for every full-torus open-path matrix
`evalOpenPath K hq w`. -/
theorem matOpNormLe_evalOpenPath {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (hq : Fintype.card K % 4 = 1)
    (hv : ∀ x : Kˣ, |torusVertexV K x| ≤ 2)
    (hm : ∀ η : MulChar K ℂ, ‖Paley.mellinSignedSum K hq η‖ ≤ 2)
    (w : OpenPath) :
    Quartet.matOpNormLe (evalOpenPath K hq w) (openPathNormBound w) := by
  induction w with
  | nil =>
    simpa [evalOpenPath, openPathNormBound] using
      Quartet.matOpNormLe_one (α := Kˣ)
  | cons s w ih =>
    simp only [evalOpenPath, openPathNormBound, List.map_cons, List.prod_cons]
    refine Quartet.matOpNormLe_mul ?_ ih
    cases s with
    | det l =>
      cases l with
      | mask b₀ b₁ => exact matOpNormLe_maskMat K b₀ b₁
      | perm π => exact matOpNormLe_permTorusMat K π
      | confStep => exact matOpNormLe_confTorusOp hq
    | ordinary d => exact matOpNormLe_ordinaryOp hv d
    | mellin a b => exact matOpNormLe_mellinOp hq hm a b

private theorem nat_le_two_pow (n : ℕ) : n ≤ 2 ^ n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [pow_succ']
    have hpos : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by decide)
    omega

/-- The multiplicative operator-norm bound is bounded exponentially by `2 ^ (wordComplexity w)`. -/
theorem openPathNormBound_le_two_pow_complexity (w : OpenPath) :
    openPathNormBound w ≤ (2 : ℝ) ^ (wordComplexity w) := by
  induction w with
  | nil => simp [openPathNormBound, wordComplexity]
  | cons s w ih =>
    have hs : openLetterNormBound s ≤ (2 : ℝ) ^ s.complexity := by
      cases s with
      | det _ =>
        simp [openLetterNormBound, OpenLetter.complexity]
      | ordinary d =>
        simp only [openLetterNormBound, OpenLetter.complexity]
        cases d with
        | zero => norm_num
        | succ m =>
          have hmax : max (m + 1) 1 = m + 1 := by omega
          rw [hmax]
          exact_mod_cast nat_le_two_pow (m + 1)
      | mellin a b =>
        simp only [openLetterNormBound, OpenLetter.complexity, pow_add]
        have ha : ((a + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (if 0 < a then a + 1 else 0) := by
          cases a with
          | zero => norm_num
          | succ m =>
            simp only [Nat.succ_pos, ↓reduceIte]
            exact_mod_cast nat_le_two_pow (m + 2)
        have hb : ((b + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (if 0 < b then b + 1 else 0) := by
          cases b with
          | zero => norm_num
          | succ m =>
            simp only [Nat.succ_pos, ↓reduceIte]
            exact_mod_cast nat_le_two_pow (m + 2)
        exact mul_le_mul ha hb (Nat.cast_nonneg _) (by positivity)
    simp only [openPathNormBound, List.map_cons, List.prod_cons, wordComplexity_cons, pow_add]
    exact mul_le_mul hs ih (openPathNormBound_nonneg w) (by positivity)

private theorem abs_trace_le_card_mul_of_matOpNormLe {ι : Type*} [Fintype ι]
    {M : Matrix ι ι ℝ} {B : ℝ} (hM : Quartet.matOpNormLe M B) :
    |M.trace| ≤ (Fintype.card ι : ℝ) * B := by
  classical
  have hdiag : ∀ i : ι, |M i i| ≤ B := fun i => by
    let e : ι → ℝ := fun k => if k = i then 1 else 0
    have he_dot : dotProduct e e = 1 := by
      simp only [dotProduct, e]
      rw [Finset.sum_eq_single i]
      · simp
      · intro k _ hki; simp [hki]
      · intro h; exact absurd (Finset.mem_univ i) h
    have he_quad : dotProduct e (M *ᵥ e) = M i i := by
      simp only [dotProduct, Matrix.mulVec, e]
      rw [Finset.sum_eq_single i]
      · simp only [↓reduceIte, one_mul]
        rw [Finset.sum_eq_single i]
        · simp
        · intro k _ hki; simp [hki]
        · intro h; exact absurd (Finset.mem_univ i) h
      · intro k _ hki; simp [hki]
      · intro h; exact absurd (Finset.mem_univ i) h
    have h := hM.abs_dotProduct_mulVec_le e e
    rwa [he_quad, he_dot, Real.sqrt_one, mul_one, mul_one] at h
  rw [Matrix.trace]
  calc |∑ i : ι, M.diag i|
      ≤ ∑ i : ι, |M.diag i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : ι, B := Finset.sum_le_sum fun i _ => hdiag i
    _ = (Fintype.card ι : ℝ) * B := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- Trivial concrete operator-norm bound on `openPathNormTrace K hq w` (holding for all fields `K`
without square-root cancellation). -/
theorem abs_openPathNormTrace_le {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (hq : Fintype.card K % 4 = 1)
    (hv : ∀ x : Kˣ, |torusVertexV K x| ≤ 2)
    (hm : ∀ η : MulChar K ℂ, ‖Paley.mellinSignedSum K hq η‖ ≤ 2)
    (w : OpenPath) :
    |openPathNormTrace K hq w| ≤ openPathNormBound w := by
  unfold openPathNormTrace
  have hposR : (0 : ℝ) < (Fintype.card Kˣ : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [abs_div, abs_of_pos hposR, div_le_iff₀ hposR, mul_comm]
  exact abs_trace_le_card_mul_of_matOpNormLe (matOpNormLe_evalOpenPath hq hv hm w)

end

end ConcreteMatrixRealization

/-! ## Section 3: Full `lem:pull` Mellin Pullback, `(2, 2)`/`(3, 2)` Descent, and
`ArithmeticAppendixAData` -/

section GapConstrainedDescent

/-! ### Part 3A: Exact `OpenPath` monodromy action, cutoff shifts, and `4 ^ L` rank growth -/

/-- Exact `S₃` mark-permutation action on `MonodromyRecord` (permuting marks `(0, 1, ∞)` via
`permToLM π`). -/
def opPerm (r : MonodromyRecord) (π : Equiv.Perm (Fin 3)) : MonodromyRecord :=
  r.bind fun x => match x with
    | .defect => unit .defect
    | .block m s n => unit (.block (permToLM π m) s n)

/-- Exact Klein-group mask action `d₀^{b₀} d₁^{b₁}` on `MonodromyRecord`. -/
def opMask (r : MonodromyRecord) (b₀ b₁ : Bool) : MonodromyRecord :=
  orient r 1 b₁ b₀

/-- Forward action of a deterministic letter on `MonodromyRecord`. -/
def applyDetLetter (r : MonodromyRecord) : DetLetter → MonodromyRecord
  | .mask b₀ b₁ => opMask r b₀ b₁
  | .perm π => opPerm r π
  | .confStep => step r 0

/-- Forward action of an `OpenLetter` on `MonodromyRecord`:
- ordinary `d`: `opOrdinary r d`,
- Mellin `(a, b)`: apply axis 0 (`opMellin · (a + 1)` if `a > 0`), then axis 1 conjugated by `d₀`
 (`opMask (opMellin (opMask · true false) (b + 1)) true false` if `b > 0`). -/
def applyOpenLetter (r : MonodromyRecord) : OpenLetter → MonodromyRecord
  | .det l => applyDetLetter r l
  | .ordinary d => opOrdinary r d
  | .mellin a b =>
      let r₁ := if 0 < a then opMellin r (a + 1) else r
      if 0 < b then opMask (opMellin (opMask r₁ true false) (b + 1)) true false else r₁

/-- Forward action of an `OpenPath` on `MonodromyRecord`. -/
def applyOpenPath (r : MonodromyRecord) : OpenPath → MonodromyRecord
  | [] => r
  | s :: w => applyOpenPath (applyOpenLetter r s) w

/-- Adjoint pullback of a `Test` across `opPerm · π`. -/
def permPullback (π : Equiv.Perm (Fin 3)) (y : Test) : Test :=
  fun x => (opPerm (unit x) π).eval y

/-- Adjoint pullback of a `Test` across `opMask · b₀ b₁`. -/
def maskPullback (b₀ b₁ : Bool) (y : Test) : Test :=
  orientPullback 1 b₁ b₀ y

/-- Adjoint pullback of a `Test` across a deterministic letter. -/
def pullbackDetLetter (y : Test) : DetLetter → Test
  | .mask b₀ b₁ => maskPullback b₀ b₁ y
  | .perm π => permPullback π y
  | .confStep => conferenceStepPullback 0 y

/-- Adjoint pullback of a `Test` across an `OpenLetter`. -/
def pullbackOpenLetter (y : Test) : OpenLetter → Test
  | .det l => pullbackDetLetter y l
  | .ordinary d => ordinaryPullback d y
  | .mellin a b =>
      let y₁ := if 0 < b then
        maskPullback true false (mellinPullback (b + 1) (maskPullback true false y))
      else y
      if 0 < a then mellinPullback (a + 1) y₁ else y₁

/-- Adjoint pullback of a `Test` across an `OpenPath`. -/
def pullbackOpenPath : OpenPath → Test → Test
  | [], y => y
  | s :: w, y => pullbackOpenLetter (pullbackOpenPath w y) s

theorem eval_permPullback (r : MonodromyRecord) (π : Equiv.Perm (Fin 3)) (y : Test) :
    r.eval (permPullback π y) = (opPerm r π).eval y := rfl

theorem eval_pullbackOpenLetter (r : MonodromyRecord) (s : OpenLetter) (y : Test) :
    r.eval (pullbackOpenLetter y s) = (applyOpenLetter r s).eval y := by
  cases s with
  | det l => cases l <;> rfl
  | ordinary d => rfl
  | mellin a b =>
    simp only [pullbackOpenLetter, applyOpenLetter]
    split_ifs <;> rfl

theorem eval_pullbackOpenPath (r : MonodromyRecord) (w : OpenPath) (y : Test) :
    r.eval (pullbackOpenPath w y) = (applyOpenPath r w).eval y := by
  induction w generalizing r with
  | nil => rfl
  | cons s w ih =>
    rw [pullbackOpenPath, eval_pullbackOpenLetter, ih, applyOpenPath]

theorem applyOpenPath_append (r : MonodromyRecord) (w₁ w₂ : OpenPath) :
    applyOpenPath r (w₁ ++ w₂) = applyOpenPath (applyOpenPath r w₁) w₂ := by
  induction w₁ generalizing r with
  | nil => rfl
  | cons s w₁ ih => exact ih (applyOpenLetter r s)

/-- Composition-order convention for `pullbackOpenPath` : `pullbackOpenPath` acts
contravariantly (head outermost, matching `evalOpenPath_append`), while `applyOpenPath` and
`applyOpenPathVec` act chronologically (head innermost). -/
theorem pullbackOpenPath_append (w₁ w₂ : OpenPath) (y : Test) :
    pullbackOpenPath (w₁ ++ w₂) y = pullbackOpenPath w₁ (pullbackOpenPath w₂ y) := by
  induction w₁ with
  | nil => rfl
  | cons s w₁ ih => simp [pullbackOpenPath, ih]

theorem rk_opPerm (r : MonodromyRecord) (π : Equiv.Perm (Fin 3)) (j : Fin 3) :
    rk (opPerm r π) j = rk r ((permToLM π)⁻¹ j) := by
  simp only [rk, opPerm, MonodromyRecord.bind]
  congr 1
  funext x
  cases x with
  | defect => rfl
  | block m s n =>
    have hiff : permToLM π m = j ↔ m = (permToLM π)⁻¹ j := by
      constructor
      · intro h; rw [← h]; exact (Equiv.symm_apply_apply (permToLM π) m).symm
      · intro h; rw [h]; exact Equiv.apply_symm_apply (permToLM π) j
    simp [rankTest, hiff]

theorem balanced_opPerm {r : MonodromyRecord} (br : Balanced r) (π : Equiv.Perm (Fin 3)) :
    Balanced (opPerm r π) := by
  intro j
  rw [rk_opPerm, rk_opPerm, br, br ((permToLM π)⁻¹ 0)]

theorem extra_opPerm (r : MonodromyRecord) (π : Equiv.Perm (Fin 3)) :
    (opPerm r π).eval extra = r.eval extra := by
  simp only [opPerm, MonodromyRecord.bind]
  congr 1
  funext x
  cases x <;> rfl

theorem tt_opPerm {r : MonodromyRecord} (br : Balanced r) (π : Equiv.Perm (Fin 3)) :
    tt (opPerm r π) = tt r := by
  rw [tt, tt, rk_opPerm, br, extra_opPerm]

theorem opPerm_inv_cancel (r : MonodromyRecord) (π : Equiv.Perm (Fin 3)) :
    opPerm (opPerm r π⁻¹) π = r := by
  apply MonodromyRecord.ext
  funext y
  simp only [opPerm, MonodromyRecord.bind]
  congr 1
  funext x
  cases x with
  | defect => rfl
  | block m s n =>
    simp [permToLM_inv]

/-- Inverse of `orient r i c f`. -/
def orientInv (r : MonodromyRecord) (i : Fin 3) (c f : Bool) : MonodromyRecord :=
  orient r i (if i = 0 then f else if i = 1 then c else f ^^ c) (if i = 0 then c else f)

private theorem orient_orientInv_atom (i : Fin 3) (c f : Bool) (m s : Fin 3) :
    let c' := if i = 0 then f else if i = 1 then c else f ^^ c
    let f' := if i = 0 then c else f
    let m₁ := exchange i m
    let mask₁ := if m = 0 then f' else if m = 1 then c' else f' ^^ c'
    let s₁ := if mask₁ then flipSector s else s
    let mask₂ := if m₁ = 0 then f else if m₁ = 1 then c else f ^^ c
    exchange i m₁ = m ∧ (if mask₂ then flipSector s₁ else s₁) = s := by
  revert i c f m s
  decide

theorem orient_orientInv (r : MonodromyRecord) (i : Fin 3) (c f : Bool) :
    orient (orientInv r i c f) i c f = r := by
  apply MonodromyRecord.ext
  funext y
  simp only [orient, orientInv, opTransport, MonodromyRecord.bind]
  congr 1
  funext x
  cases x with
  | defect => rfl
  | block m s n =>
    have h := orient_orientInv_atom i c f m s
    simp only [eval_unit]
    rw [h.1, h.2]

theorem balanced_orientInv {r : MonodromyRecord} (br : Balanced r) (i : Fin 3) (c f : Bool) :
    Balanced (orientInv r i c f) :=
  balanced_orient br _ _ _

private theorem unit_add_zero_eq (x : Atom) : unit x + 0 = unit x := by
  apply MonodromyRecord.ext
  funext y
  simp

private theorem nonneg_unit (x : Atom) : (unit x).Nonnegative := by
  rw [← unit_add_zero_eq x]
  exact .cons x .zero

private theorem nonneg_bind {r : MonodromyRecord} (hr : r.Nonnegative)
    {g : Atom → MonodromyRecord} (hg : ∀ x, (g x).Nonnegative) :
    (r.bind g).Nonnegative := by
  induction hr with
  | zero => exact .zero
  | cons x _ ih =>
    have hadd : ∀ {a b : MonodromyRecord}, a.Nonnegative → b.Nonnegative → (a + b).Nonnegative := by
      intro a b ha hb
      induction ha with
      | zero =>
        have h0 : (0 : MonodromyRecord) + b = b := by
          apply MonodromyRecord.ext; funext y; simp
        rwa [h0]
      | @cons y r _ iha =>
        have hassoc : (unit y + r) + b = unit y + (r + b) := by
          apply MonodromyRecord.ext; funext z; simp [add_assoc]
        rw [hassoc]
        exact .cons y iha
    exact hadd (hg x) ih

private theorem physTest_eq_zero_of_ge_ten {j : ℕ} (hj : 10 ≤ j) (x : Atom) :
    physTest j x = 0 := by
  rw [physTest, dite_eq_right (by omega : ¬ j < 4)]
  cases x with
  | defect => rfl
  | block m s n =>
    cases n with
    | succ => rfl
    | zero =>
      simp only [ite_eq_right_iff]
      intro ⟨hs, heq⟩
      have hs2 : s.val < 2 := by fin_cases s <;> simp_all
      omega

private theorem eval_physTest_eq_zero_of_ge_ten (r : MonodromyRecord) {j : ℕ} (hj : 10 ≤ j) :
    r.eval (physTest j) = 0 := by
  rw [show physTest j = fun _ => 0 from funext (physTest_eq_zero_of_ge_ten hj)]
  simpa using r.linear extra extra 0 0

private theorem orient_singleton_test_exists (i : Fin 3) (c f : Bool) (j : Fin 6) :
    ∃ k : Fin 6,
      ∀ (m s : Fin 3),
        let mask := if m = 0 then f else if m = 1 then c else f ^^ c
        let s' := if mask then flipSector s else s
        (s' ≠ 2 ∧ 4 + 2 * (exchange i m).val + s'.val = j.val + 4) ↔
          (s ≠ 2 ∧ 4 + 2 * m.val + s.val = k.val + 4) := by
  revert i c f j
  decide

private theorem orient_phys_singleton_exists (i : Fin 3) (c f : Bool) {j : ℕ}
    (hj4 : 4 ≤ j) (hj10 : j < 10) :
    ∃ k : ℕ, ∀ x : Atom, (orient (unit x) i c f).eval (physTest j) = physTest k x := by
  obtain ⟨k, hk⟩ := orient_singleton_test_exists i c f ⟨j - 4, by omega⟩
  refine ⟨k.val + 4, fun x => ?_⟩
  have hjeq : (⟨j - 4, by omega⟩ : Fin 6).val + 4 = j := by simp; omega
  cases x with
  | defect =>
    simp [orient, opTransport, MonodromyRecord.bind, eval_unit, physTest,
      show ¬ j < 4 by omega, show ¬ (k.val + 4) < 4 by omega]
  | block m s n =>
    cases n with
    | succ =>
      simp [orient, opTransport, MonodromyRecord.bind, eval_unit, physTest,
        show ¬ j < 4 by omega, show ¬ (k.val + 4) < 4 by omega]
    | zero =>
      simp only [orient, opTransport, MonodromyRecord.bind, eval_unit, physTest,
        show ¬ j < 4 by omega, show ¬ (k.val + 4) < 4 by omega, ↓reduceDIte]
      have hiff := hk m s
      rw [hjeq] at hiff
      dsimp only at hiff
      simp only [hiff]

private theorem exchange_ne {i k m : Fin 3} (h : k ≠ m) : exchange i k ≠ exchange i m := by
  revert i k m h
  decide

private theorem orient_evenSign_parabolic {r : MonodromyRecord} (br : Balanced r)
    (i : Fin 3) (c f : Bool) (a : Fin 4) :
    ∃ b : Fin 4,
      (orient r i c f).eval (parabolic (evenSign a)) = r.eval (parabolic (evenSign b)) := by
  obtain ⟨b, hb⟩ : ∃ b : Fin 4, ∀ (m s : Fin 3),
      let mask := if m = 0 then f else if m = 1 then c else f ^^ c
      ((if mask then flipSector s else s) = evenSign a (exchange i m) ↔ s = evenSign b m) := by
    revert i c f a
    decide
  refine ⟨b, ?_⟩
  rw [eval_parabolic, eval_parabolic, tt_orient br]
  have hhead : ∀ m : Fin 3, head (orient r i c f) (exchange i m) (evenSign a (exchange i m)) =
      head r m (evenSign b m) := fun m => by
    simp only [head, orient, opTransport, MonodromyRecord.bind]
    congr 1
    funext x
    cases x with
    | defect => rfl
    | block k s n =>
      by_cases hkm : k = m
      · subst hkm
        simp only [eval_unit, heads, true_and, hb k s]
      · have hne : exchange i k ≠ exchange i m := exchange_ne hkm
        simp [heads, hkm, hne]
  have hsum :
      head (orient r i c f) 0 (evenSign a 0) + head (orient r i c f) 1 (evenSign a 1) +
        head (orient r i c f) 2 (evenSign a 2) =
      head r 0 (evenSign b 0) + head r 1 (evenSign b 1) + head r 2 (evenSign b 2) := by
    have h0 := hhead 0
    have h1 := hhead 1
    have h2 := hhead 2
    fin_cases i <;> simp [exchange] at h0 h1 h2 ⊢ <;> linarith
  linarith

/-- Orientation transport preserves the full `Cofactor` predicate. -/
theorem cofactor_orient {r : MonodromyRecord} (hr : Cofactor r) (i : Fin 3) (c f : Bool) :
    Cofactor (orient r i c f) := by
  refine ⟨nonneg_bind hr.1 (fun x => by cases x <;> exact nonneg_unit _),
    balanced_orient hr.2.1 i c f, by rw [extra_orient]; exact hr.2.2.1, ?_⟩
  intro j
  by_cases hj4 : j < 4
  · rw [physTest, dite_eq_left hj4]
    obtain ⟨b, hb⟩ := orient_evenSign_parabolic hr.2.1 i c f ⟨j, hj4⟩
    rw [hb]
    simpa [physTest, b.isLt] using hr.2.2.2 b.val
  · by_cases hj10 : j < 10
    · obtain ⟨k, hk⟩ := orient_phys_singleton_exists i c f (by omega) hj10
      have hev : (orient r i c f).eval (physTest j) = r.eval (physTest k) := by
        change r.eval (fun x => (orient (unit x) i c f).eval (physTest j)) = _
        congr 1; funext x; exact hk x
      rw [hev]
      exact hr.2.2.2 k
    · rw [eval_physTest_eq_zero_of_ge_ten _ (by omega)]

/-- Defect multiplier of a single `OpenLetter`. -/
def OpenLetter.defectFactor : OpenLetter → ℕ
  | .det _ => 1
  | .ordinary d => d
  | .mellin a b => (a + 1) * (b + 1)

/-- Total extra-defect multiplier along an `OpenPath`. -/
def openPathDefectFactor (w : OpenPath) : ℕ :=
  (w.map OpenLetter.defectFactor).prod

theorem extra_applyOpenLetter (r : MonodromyRecord) (s : OpenLetter) :
    (applyOpenLetter r s).eval extra = (s.defectFactor : ℤ) * r.eval extra := by
  cases s with
  | det l =>
    cases l with
    | mask b₀ b₁ => simp [applyOpenLetter, applyDetLetter, opMask, OpenLetter.defectFactor,
        extra_orient]
    | perm π => simp [applyOpenLetter, applyDetLetter, OpenLetter.defectFactor, extra_opPerm]
    | confStep => simp [applyOpenLetter, applyDetLetter, OpenLetter.defectFactor, extra_step]
  | ordinary d => exact extra_ordinary r d
  | mellin a b =>
    simp only [applyOpenLetter, opMask, OpenLetter.defectFactor]
    by_cases ha : 0 < a <;> by_cases hb : 0 < b
    · simp only [ha, hb, ↓reduceIte, extra_orient, extra_mellin]
      push_cast; ring
    · have hb0 : b = 0 := by omega
      subst hb0
      simp only [ha, lt_irrefl, ↓reduceIte, extra_mellin]
      push_cast; ring
    · have ha0 : a = 0 := by omega
      subst ha0
      simp only [hb, lt_irrefl, ↓reduceIte, extra_orient, extra_mellin]
      push_cast; ring
    · have ha0 : a = 0 := by omega
      have hb0 : b = 0 := by omega
      subst ha0; subst hb0
      simp

theorem extra_applyOpenPath (r : MonodromyRecord) (w : OpenPath) :
    (applyOpenPath r w).eval extra = (openPathDefectFactor w : ℤ) * r.eval extra := by
  induction w generalizing r with
  | nil => simp [applyOpenPath, openPathDefectFactor]
  | cons s w ih =>
    rw [applyOpenPath, ih, extra_applyOpenLetter]
    simp only [openPathDefectFactor, List.map_cons, List.prod_cons]
    push_cast; ring

theorem balanced_applyOpenLetter {r : MonodromyRecord} (br : Balanced r) (s : OpenLetter) :
    Balanced (applyOpenLetter r s) := by
  cases s with
  | det l =>
    cases l with
    | mask b₀ b₁ => exact balanced_orient br 1 b₁ b₀
    | perm π => exact balanced_opPerm br π
    | confStep => exact balanced_conference br 0
  | ordinary d => exact balanced_ordinary br d
  | mellin a b =>
    simp only [applyOpenLetter, opMask]
    split_ifs
    · exact balanced_orient (balanced_mellin _ (balanced_orient (balanced_mellin r br _) _ _ _) _)
        _ _ _
    · exact balanced_orient (balanced_mellin _ (balanced_orient br _ _ _) _) _ _ _
    · exact balanced_mellin r br _
    · exact br

theorem balanced_applyOpenPath {r : MonodromyRecord} (br : Balanced r) (w : OpenPath) :
    Balanced (applyOpenPath r w) := by
  induction w generalizing r with
  | nil => exact br
  | cons s w ih => exact ih (balanced_applyOpenLetter br s)

private theorem nat_sq_le_four_pow_aux (d : ℕ) : d ^ 2 ≤ 4 ^ d := by
  induction d with
  | zero => decide
  | succ d ih =>
    cases d with
    | zero => decide
    | succ m =>
      have hsq : (m + 2) ^ 2 ≤ 4 * (m + 1) ^ 2 := by
        zify; nlinarith [Int.natCast_nonneg m]
      calc (m + 2) ^ 2 ≤ 4 * (m + 1) ^ 2 := hsq
        _ ≤ 4 * 4 ^ (m + 1) := Nat.mul_le_mul_left 4 ih
        _ = 4 ^ (m + 2) := (pow_succ' 4 (m + 1)).symm

private theorem nat_le_four_pow_aux (d : ℕ) : d ≤ 4 ^ d := by
  cases d with
  | zero => decide
  | succ m =>
    have hsq : m + 1 ≤ (m + 1) ^ 2 := by nlinarith
    exact hsq.trans (nat_sq_le_four_pow_aux (m + 1))

theorem openPathDefectFactor_le_four_pow_complexity (w : OpenPath) :
    openPathDefectFactor w ≤ 4 ^ (wordComplexity w) := by
  induction w with
  | nil => simp [openPathDefectFactor, wordComplexity]
  | cons s w ih =>
    have hs : s.defectFactor ≤ 4 ^ s.complexity := by
      cases s with
      | det _ => simp [OpenLetter.defectFactor, OpenLetter.complexity]
      | ordinary d => exact nat_le_four_pow_aux d
      | mellin a b =>
        simp only [OpenLetter.defectFactor, OpenLetter.complexity, pow_add]
        have ha : a + 1 ≤ 4 ^ (if 0 < a then a + 1 else 0) := by
          cases a with
          | zero => decide
          | succ m =>
            simp only [Nat.succ_pos, ↓reduceIte]
            exact nat_le_four_pow_aux (m + 2)
        have hb : b + 1 ≤ 4 ^ (if 0 < b then b + 1 else 0) := by
          cases b with
          | zero => decide
          | succ m =>
            simp only [Nat.succ_pos, ↓reduceIte]
            exact nat_le_four_pow_aux (m + 2)
        exact Nat.mul_le_mul ha hb
    simp only [openPathDefectFactor, List.map_cons, List.prod_cons, wordComplexity_cons, pow_add]
    exact Nat.mul_le_mul hs ih

private theorem defectFactor_pos_of_admissibleFrom {prev : Option Bool} {gap : List DetLetter}
    {w : OpenPath} (h : AdmissibleFrom prev gap w) :
    ∀ s ∈ w, 1 ≤ s.defectFactor := by
  obtain ⟨ho, hm⟩ := valid_degrees_of_admissibleFrom h
  intro s hs
  cases s with
  | det _ => simp [OpenLetter.defectFactor]
  | ordinary d => have hd := ho d hs; simp only [OpenLetter.defectFactor]; omega
  | mellin a b =>
    have hab := hm a b hs
    simp only [OpenLetter.defectFactor]
    nlinarith

theorem openPathDefectFactor_ge_two_of_admissible {w : OpenPath} (h : AdmissibleOpenPath w) :
    2 ≤ openPathDefectFactor w := by
  have hdeg := valid_degrees_of_admissibleFrom h.2
  have hpos := defectFactor_pos_of_admissibleFrom h.2
  have hins := h.1
  clear h
  induction w with
  | nil =>
    rcases hins with ⟨_, hs, _⟩
    cases hs
  | cons s w ih =>
    have hpos_w : ∀ t ∈ w, 1 ≤ t.defectFactor := fun t ht => hpos t (List.mem_cons_of_mem s ht)
    have hprod_pos : ∀ l : OpenPath, (∀ t ∈ l, 1 ≤ t.defectFactor) →
        1 ≤ openPathDefectFactor l := by
      intro l hl
      induction l with
      | nil => simp [openPathDefectFactor]
      | cons u l ihl =>
        simp only [openPathDefectFactor, List.map_cons, List.prod_cons]
        exact Nat.mul_pos (hl u List.mem_cons_self)
          (ihl fun t ht => hl t (List.mem_cons_of_mem u ht))
    rcases hins with ⟨t, ht, hti⟩
    simp only [openPathDefectFactor, List.map_cons, List.prod_cons]
    rcases List.mem_cons.mp ht with rfl | htw
    · have ht2 : 2 ≤ t.defectFactor := by
        cases t with
        | det _ => simp [OpenLetter.isInsertion] at hti
        | ordinary d => exact hdeg.1 d List.mem_cons_self
        | mellin a b =>
          have hab := hdeg.2 a b List.mem_cons_self
          simp only [OpenLetter.defectFactor]
          nlinarith
      exact (Nat.mul_le_mul_left 2 (hprod_pos w hpos_w)).trans (Nat.mul_le_mul_right _ ht2)
    · have hw2 := ih ⟨fun d hd => hdeg.1 d (List.mem_cons_of_mem s hd),
        fun a b hab => hdeg.2 a b (List.mem_cons_of_mem s hab)⟩ hpos_w ⟨t, htw, hti⟩
      exact (Nat.mul_le_mul_right 2 (hpos s List.mem_cons_self)).trans (Nat.mul_le_mul_left _ hw2)

/-- Strict extra-defect growth along every `AdmissibleOpenPath` . -/
theorem extra_applyOpenPath_gt {r : MonodromyRecord} {w : OpenPath}
    (hr : 0 < r.eval extra) (hw : AdmissibleOpenPath w) :
    r.eval extra < (applyOpenPath r w).eval extra := by
  rw [extra_applyOpenPath]
  have h2 : (2 : ℤ) ≤ (openPathDefectFactor w : ℤ) := by
    exact_mod_cast openPathDefectFactor_ge_two_of_admissible hw
  nlinarith

/-- Non-isomorphism of the terminal record for every `AdmissibleOpenPath` . -/
theorem applyOpenPath_ne_of_admissible {r : MonodromyRecord} {w : OpenPath}
    (hr : 0 < r.eval extra) (hw : AdmissibleOpenPath w) :
    applyOpenPath r w ≠ r := by
  intro heq
  have hgt := extra_applyOpenPath_gt hr hw
  rw [heq] at hgt
  exact lt_irrefl _ hgt

theorem openPathDefectFactor_reverse (w : OpenPath) :
    openPathDefectFactor w.reverse = openPathDefectFactor w := by
  induction w with
  | nil => rfl
  | cons s w ih =>
    simp only [openPathDefectFactor, List.reverse_cons, List.map_append, List.prod_append,
      List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at ih ⊢
    rw [ih, Nat.mul_comm]

theorem openPathDefectFactor_ge_two_of_chronological {u : OpenPath}
    (h : AdmissibleChronological u) : 2 ≤ openPathDefectFactor u := by
  simpa only [openPathDefectFactor_reverse] using
    openPathDefectFactor_ge_two_of_admissible h

/-- Strict extra-defect growth along every chronologically admissible word
(`AdmissibleChronological u`, matching `applyOpenPath` and `applyOpenPathVec`). -/
theorem extra_applyOpenPath_gt_of_chronological {r : MonodromyRecord} {u : OpenPath}
    (hr : 0 < r.eval extra) (hu : AdmissibleChronological u) :
    r.eval extra < (applyOpenPath r u).eval extra := by
  rw [extra_applyOpenPath]
  have h2 : (2 : ℤ) ≤ (openPathDefectFactor u : ℤ) := by
    exact_mod_cast openPathDefectFactor_ge_two_of_chronological hu
  nlinarith

/-- Non-isomorphism of the terminal record for every chronologically admissible word
(`AdmissibleChronological u`). -/
theorem applyOpenPath_ne_of_chronological {r : MonodromyRecord} {u : OpenPath}
    (hr : 0 < r.eval extra) (hu : AdmissibleChronological u) :
    applyOpenPath r u ≠ r := by
  intro heq
  have hgt := extra_applyOpenPath_gt_of_chronological hr hu
  rw [heq] at hgt
  exact lt_irrefl _ hgt

/-- Cofactor chain along an `OpenPath`, including the intermediate first-axis Mellin cofactor
when both axes `a, b > 0` are active. -/
def OpenCofactorChain (r : MonodromyRecord) : OpenPath → Prop
  | [] => Cofactor r
  | s :: w =>
      Cofactor r ∧
      (∀ a b, s = .mellin a b → 0 < a → 0 < b → Cofactor (opMellin r (a + 1))) ∧
      OpenCofactorChain (applyOpenLetter r s) w

/-- Combined admissible open-path cofactor chain for a written (matrix-product) word `w`
(alignment): `w` is an `AdmissibleOpenPath` (matching `evalOpenPath K hq w`),
and the chronological column-action word `w.reverse`
(`evalOpenPath K hq w *ᵥ v = applyOpenPathVec K hq v w.reverse`, with
`AdmissibleChronological w.reverse ↔ AdmissibleOpenPath w`) carries a valid `OpenCofactorChain`
starting from `r₀`. -/
def AdmissibleCofactorChain (r₀ : MonodromyRecord) (w : OpenPath) : Prop :=
  AdmissibleOpenPath w ∧ OpenCofactorChain r₀ w.reverse

/-- Transport an admissible written word `w` with a chronological row-action cofactor chain
`OpenCofactorChain r₀ (w.map OpenLetter.adj)` (matching
`v ᵥ* evalOpenPath K hq w = applyOpenPathVec K hq v (w.map OpenLetter.adj)`) into an
`AdmissibleCofactorChain` for the adjoint path `OpenPath.adj w` (which has the same trace by
`openPathNormTrace_adj` and the same admissibility by `admissibleOpenPath_adj_iff`). -/
theorem admissibleCofactorChain_adj_of_row_chain {r₀ : MonodromyRecord} {w : OpenPath}
    (hadm : AdmissibleOpenPath w) (hrow : OpenCofactorChain r₀ (w.map OpenLetter.adj)) :
    AdmissibleCofactorChain r₀ (OpenPath.adj w) := by
  refine ⟨(admissibleOpenPath_adj_iff w).mpr hadm, ?_⟩
  simpa only [OpenPath.adj, List.reverse_reverse] using hrow

theorem cofactor_start_of_openCofactorChain {r : MonodromyRecord} {w : OpenPath}
    (h : OpenCofactorChain r w) : Cofactor r := by
  cases w with
  | nil => exact h
  | cons _ _ => exact h.1

theorem cofactor_applyOpenPath_of_openCofactorChain {r : MonodromyRecord} {w : OpenPath}
    (h : OpenCofactorChain r w) : Cofactor (applyOpenPath r w) := by
  induction w generalizing r with
  | nil => exact h
  | cons _ w ih => exact ih h.2.2

theorem openCofactorChain_take {r : MonodromyRecord} {w : OpenPath}
    (h : OpenCofactorChain r w) (j : ℕ) :
    OpenCofactorChain r (w.take j) := by
  induction w generalizing r j with
  | nil => simpa using h
  | cons s w ih =>
    cases j with
    | zero => exact h.1
    | succ j => exact ⟨h.1, h.2.1, ih h.2.2 j⟩

theorem tt_applyOpenLetter_le_four_pow {r : MonodromyRecord} (hr : Cofactor r)
    {s : OpenLetter}
    (hmid : ∀ a b, s = .mellin a b → 0 < a → 0 < b → Cofactor (opMellin r (a + 1))) :
    tt (applyOpenLetter r s) ≤ (4 : ℤ) ^ s.complexity * tt r := by
  have htt_nn : 0 ≤ tt r := (tt_pos_of_cofactor hr).le
  cases s with
  | det l =>
    cases l with
    | mask b₀ b₁ =>
      simp only [applyOpenLetter, applyDetLetter, opMask, OpenLetter.complexity, pow_one]
      rw [tt_orient hr.2.1]; omega
    | perm π =>
      simp only [applyOpenLetter, applyDetLetter, OpenLetter.complexity, pow_one]
      rw [tt_opPerm hr.2.1]; omega
    | confStep =>
      simp only [applyOpenLetter, applyDetLetter, OpenLetter.complexity, pow_one]
      have h := tt_step_le_two_mul hr.1 0
      omega
  | ordinary d =>
    have hord : tt (opOrdinary r d) = (d : ℤ) * tt r := by
      rw [tt, rk_ordinary, extra_ordinary, tt]; ring
    rw [applyOpenLetter, hord, OpenLetter.complexity]
    have hd : (d : ℤ) ≤ (4 : ℤ) ^ d := by exact_mod_cast nat_le_four_pow_aux d
    exact mul_le_mul_of_nonneg_right hd htt_nn
  | mellin a b =>
    simp only [applyOpenLetter, opMask, OpenLetter.complexity, pow_add]
    by_cases ha : 0 < a <;> by_cases hb : 0 < b
    · simp only [ha, hb, ↓reduceIte]
      have hr₁ : Cofactor (opMellin r (a + 1)) := hmid a b rfl ha hb
      have hr₁_mask : Cofactor (orient (opMellin r (a + 1)) 1 false true) :=
        cofactor_orient hr₁ 1 false true
      have h1 : tt (opMellin r (a + 1)) ≤ ((a + 1 : ℕ) : ℤ) ^ 2 * tt r :=
        tt_mellin_le_sq hr (d := a + 1) (by omega)
      have h2 : tt (orient (opMellin (orient (opMellin r (a + 1)) 1 false true) (b + 1))
          1 false true) ≤ ((b + 1 : ℕ) : ℤ) ^ 2 * tt (opMellin r (a + 1)) := by
        rw [tt_orient (balanced_mellin _ hr₁_mask.2.1 _)]
        have hb' := tt_mellin_le_sq hr₁_mask (d := b + 1) (by omega)
        rwa [tt_orient hr₁.2.1] at hb'
      have ha4 : ((a + 1 : ℕ) : ℤ) ^ 2 ≤ (4 : ℤ) ^ (a + 1) := by
        exact_mod_cast nat_sq_le_four_pow_aux (a + 1)
      have hb4 : ((b + 1 : ℕ) : ℤ) ^ 2 ≤ (4 : ℤ) ^ (b + 1) := by
        exact_mod_cast nat_sq_le_four_pow_aux (b + 1)
      have htt1_nn : 0 ≤ tt (opMellin r (a + 1)) := (tt_pos_of_cofactor hr₁).le
      calc tt (orient (opMellin (orient (opMellin r (a + 1)) 1 false true) (b + 1)) 1 false true)
          ≤ ((b + 1 : ℕ) : ℤ) ^ 2 * tt (opMellin r (a + 1)) := h2
        _ ≤ (4 : ℤ) ^ (b + 1) * tt (opMellin r (a + 1)) :=
            mul_le_mul_of_nonneg_right hb4 htt1_nn
        _ ≤ (4 : ℤ) ^ (b + 1) * (((a + 1 : ℕ) : ℤ) ^ 2 * tt r) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ ≤ (4 : ℤ) ^ (b + 1) * ((4 : ℤ) ^ (a + 1) * tt r) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ha4 htt_nn) (by positivity)
        _ = (4 : ℤ) ^ (a + 1) * (4 : ℤ) ^ (b + 1) * tt r := by ring
    · simp only [ha, hb, ↓reduceIte, pow_zero, mul_one]
      have h1 := tt_mellin_le_sq hr (d := a + 1) (by omega)
      have ha4 : ((a + 1 : ℕ) : ℤ) ^ 2 ≤ (4 : ℤ) ^ (a + 1) := by
        exact_mod_cast nat_sq_le_four_pow_aux (a + 1)
      exact h1.trans (mul_le_mul_of_nonneg_right ha4 htt_nn)
    · simp only [ha, hb, ↓reduceIte, pow_zero, one_mul]
      have hr_mask : Cofactor (orient r 1 false true) := cofactor_orient hr 1 false true
      rw [tt_orient (balanced_mellin _ hr_mask.2.1 _)]
      have h1 := tt_mellin_le_sq hr_mask (d := b + 1) (by omega)
      rw [tt_orient hr.2.1] at h1
      have hb4 : ((b + 1 : ℕ) : ℤ) ^ 2 ≤ (4 : ℤ) ^ (b + 1) := by
        exact_mod_cast nat_sq_le_four_pow_aux (b + 1)
      exact h1.trans (mul_le_mul_of_nonneg_right hb4 htt_nn)
    · simp only [ha, hb, ↓reduceIte, pow_zero, mul_one, one_mul, le_refl]

/-- Explicit `4 ^ L` total-dimension bound along any `OpenCofactorChain`. -/
theorem tt_applyOpenPath_le_four_pow {r : MonodromyRecord} {w : OpenPath}
    (hchain : OpenCofactorChain r w) :
    tt (applyOpenPath r w) ≤ (4 : ℤ) ^ (wordComplexity w) * tt r := by
  induction w generalizing r with
  | nil => simp [applyOpenPath, wordComplexity]
  | cons s w ih =>
    have h1 := ih hchain.2.2
    have h2 := tt_applyOpenLetter_le_four_pow hchain.1 hchain.2.1
    simp only [applyOpenPath, wordComplexity_cons, pow_add]
    calc tt (applyOpenPath (applyOpenLetter r s) w)
        ≤ (4 : ℤ) ^ (wordComplexity w) * tt (applyOpenLetter r s) := h1
      _ ≤ (4 : ℤ) ^ (wordComplexity w) * ((4 : ℤ) ^ s.complexity * tt r) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = (4 : ℤ) ^ s.complexity * (4 : ℤ) ^ (wordComplexity w) * tt r := by ring

theorem tail_permPullback {b : ℕ} {y : Test} (hy : Tail b y) (π : Equiv.Perm (Fin 3)) :
    Tail b (permPullback π y) := by
  intro i c n hn
  exact hy (permToLM π i) c n hn

theorem tail_pullbackOpenLetter {b : ℕ} {y : Test} (hy : Tail b y) (s : OpenLetter) :
    Tail (b + 2 * s.complexity) (pullbackOpenLetter y s) := by
  cases s with
  | det l =>
    cases l with
    | mask b₀ b₁ =>
      exact (tail_orientPullback hy 1 b₁ b₀).mono (by simp [OpenLetter.complexity])
    | perm π =>
      exact (tail_permPullback hy π).mono (by simp [OpenLetter.complexity])
    | confStep =>
      exact (hy.conference 0).mono (by simp [OpenLetter.complexity])
  | ordinary d =>
    exact (tail_ordinaryPullback hy d).mono (by simp only [OpenLetter.complexity]; omega)
  | mellin a b' =>
    simp only [pullbackOpenLetter, maskPullback, OpenLetter.complexity]
    by_cases ha : 0 < a <;> by_cases hb : 0 < b'
    · simp only [ha, hb, ↓reduceIte]
      have h1 := tail_orientPullback (tail_mellinPullback (tail_orientPullback hy 1 false true)
        (b' + 1)) 1 false true
      have h2 := tail_mellinPullback h1 (a + 1)
      exact h2.mono (by unfold shift; omega)
    · simp only [ha, hb, ↓reduceIte]
      exact (tail_mellinPullback hy (a + 1)).mono (by unfold shift; omega)
    · simp only [ha, hb, ↓reduceIte]
      have h1 := tail_orientPullback (tail_mellinPullback (tail_orientPullback hy 1 false true)
        (b' + 1)) 1 false true
      exact h1.mono (by unfold shift; omega)
    · simp only [ha, hb, ↓reduceIte, add_zero, mul_zero]
      exact hy

/-- Explicit `O(L)` affine-tail cutoff bound for `pullbackOpenPath` . -/
theorem tail_pullbackOpenPath {b : ℕ} {y : Test} (hy : Tail b y) (w : OpenPath) :
    Tail (b + 2 * wordComplexity w) (pullbackOpenPath w y) := by
  induction w with
  | nil => simpa [pullbackOpenPath, wordComplexity] using hy
  | cons s w ih =>
    have h1 := tail_pullbackOpenLetter ih s
    have heq : b + 2 * wordComplexity w + 2 * s.complexity =
        b + 2 * wordComplexity (s :: w) := by
      simp only [wordComplexity_cons]; omega
    rwa [heq] at h1

/-! ### Part 3B: Full `lem:pull` Mellin pullback nonvanishing and mixed-path pullback -/

private theorem eval_series_aux (f : ℕ → MonodromyRecord) (n : ℕ) (y : Test) :
    (series f n).eval y = ∑ j ∈ Finset.range n, (f j).eval y := by
  induction n with
  | zero => simp [series]
  | succ n ih => rw [series, eval_add, ih, Finset.sum_range_succ]

private theorem sum_range_four_mul_sub_rat (e : ℕ) :
    ∑ j ∈ Finset.range e, (4 * (j : ℚ) - 2 * ((e : ℚ) - 1)) = 0 := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [Finset.sum_range_succ]
    have hsplit : ∑ j ∈ Finset.range e, (4 * (j : ℚ) - 2 * (((e + 1 : ℕ) : ℚ) - 1)) =
        (∑ j ∈ Finset.range e, (4 * (j : ℚ) - 2 * ((e : ℚ) - 1))) - 2 * (e : ℚ) := by
      have hterm : ∀ j ∈ Finset.range e,
          4 * (j : ℚ) - 2 * (((e + 1 : ℕ) : ℚ) - 1) =
            (4 * (j : ℚ) - 2 * ((e : ℚ) - 1)) - 2 := fun j _ => by push_cast; ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_range, nsmul_eq_mul]
      ring
    rw [hsplit, ih]
    push_cast
    ring

/-- Shifted odd extension of a `Test` along `(i, c)` for offset-`1` vanishing tensors:
`0` at `0`, `z (.block i c k)` for `k ≥ 1`, and `-z (.block i c (-k))` for `k ≤ -1`. -/
def rayOddExtShift (z : Test) (i c : Fin 3) (k : ℤ) : ℤ :=
  if k = 0 then 0
  else if 0 < k then z (.block i c k.toNat)
  else -z (.block i c (-k).toNat)

private theorem rayOddExtShift_odd (z : Test) (i c : Fin 3) (k : ℤ) :
    rayOddExtShift z i c (-k) = -rayOddExtShift z i c k := by
  rcases lt_trichotomy k 0 with hk | rfl | hk
  · have h1 : -k ≠ 0 := by omega
    have h2 : 0 < -k := by omega
    have h3 : k ≠ 0 := by omega
    have h4 : ¬ (0 < k) := by omega
    simp only [rayOddExtShift, h1, h2, h3, h4, ite_false, ite_true, neg_neg]
  · simp [rayOddExtShift]
  · have h1 : -k ≠ 0 := by omega
    have h2 : ¬ (0 < -k) := by omega
    have h3 : k ≠ 0 := by omega
    simp only [rayOddExtShift, h1, h2, h3, hk, ite_false, ite_true, neg_neg]

private theorem rayOddExtShift_pos (z : Test) (i c : Fin 3) (n : ℕ) :
    rayOddExtShift z i c ((n : ℤ) + 1) = z (.block i c (n + 1)) := by
  have h1 : (n : ℤ) + 1 ≠ 0 := by omega
  have h2 : 0 < (n : ℤ) + 1 := by omega
  have h3 : ((n : ℤ) + 1).toNat = n + 1 := by omega
  simp only [rayOddExtShift, h1, h2, h3, ite_false, ite_true]

private theorem rayOddExtShift_eventuallyAffine {b : ℕ} {z : Test} (hz : Tail b z)
    (i c : Fin 3) :
    ∃ N : ℕ, ∃ a₀ b₀ : ℤ, ∀ k : ℤ, (N : ℤ) ≤ k → rayOddExtShift z i c k = a₀ * k + b₀ := by
  let a₀ : ℤ := z (.block i c (b + 1)) - z (.block i c b)
  let b₀ : ℤ := z (.block i c b) - a₀ * (b : ℤ)
  refine ⟨b + 1, a₀, b₀, fun k hk => ?_⟩
  have hkn : b + 1 ≤ k.toNat := by omega
  set n : ℕ := k.toNat - b
  have hk_eq : k = ((b + (n - 1) : ℕ) : ℤ) + 1 := by omega
  rw [hk_eq, rayOddExtShift_pos]
  have hidx : b + (n - 1) + 1 = b + n := by omega
  rw [hidx, hz.expand i c n]
  dsimp only [a₀, b₀]
  rw [show ((b + (n - 1) : ℕ) : ℤ) + 1 = (b : ℤ) + (n : ℤ) by omega]
  ring

private theorem sum_range_odd_cancel_aux (u : ℤ → ℤ) (hodd : ∀ x, u (-x) = -u x) (m : ℕ) :
    ∑ j ∈ Finset.range m, u (1 - (m : ℤ) + 2 * (j : ℤ)) = 0 := by
  induction m using Nat.twoStepInduction with
  | zero => simp
  | one =>
    have hu0 : u 0 = 0 := by
      have h0 := hodd 0; simp only [neg_zero] at h0; omega
    simpa [Finset.sum_range_one] using hu0
  | more m ih _ =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ']
    have hmid :
        ∑ j ∈ Finset.range m, u (1 - ((m + 2 : ℕ) : ℤ) + 2 * ((j + 1 : ℕ) : ℤ)) = 0 := by
      have hcongr : ∀ j ∈ Finset.range m,
          u (1 - ((m + 2 : ℕ) : ℤ) + 2 * ((j + 1 : ℕ) : ℤ)) =
            u (1 - (m : ℤ) + 2 * (j : ℤ)) := fun j _ => by congr 1; push_cast; ring
      rw [Finset.sum_congr rfl hcongr]; exact ih
    have hlo : 1 - ((m + 2 : ℕ) : ℤ) + 2 * ((0 : ℕ) : ℤ) = -((m : ℤ) + 1) := by push_cast; ring
    have hhi : 1 - ((m + 2 : ℕ) : ℤ) + 2 * ((m + 1 : ℕ) : ℤ) = (m : ℤ) + 1 := by push_cast; ring
    rw [hmid, zero_add, hlo, hhi, hodd]; ring

private theorem sum_rayOddExtShift_eq_tensor_eval (z : Test) (i c : Fin 3) (k e : ℕ) :
    ∑ j ∈ Finset.range e, rayOddExtShift z i c ((k : ℤ) + 1 - (e : ℤ) + 2 * (j : ℤ)) =
      (tensor i c k e 1).eval z := by
  by_cases hek : e ≤ k
  · rw [tensor, eval_series_aux, min_eq_right hek]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hidx : (k : ℤ) + 1 - (e : ℤ) + 2 * (j : ℤ) =
        ((k - e + (e - k) + 2 * j : ℕ) : ℤ) + 1 := by omega
    rw [hidx, rayOddExtShift_pos, eval_unit]
  · have hke : k ≤ e := by omega
    set m : ℕ := e - k
    have hem : e = m + k := by omega
    rw [hem, Finset.sum_range_add]
    have hfirst :
        ∑ j ∈ Finset.range m,
          rayOddExtShift z i c ((k : ℤ) + 1 - ((m + k : ℕ) : ℤ) + 2 * (j : ℤ)) = 0 := by
      have hcongr : ∀ j ∈ Finset.range m,
          rayOddExtShift z i c ((k : ℤ) + 1 - ((m + k : ℕ) : ℤ) + 2 * (j : ℤ)) =
            rayOddExtShift z i c (1 - (m : ℤ) + 2 * (j : ℤ)) := fun j _ => by
        congr 1; push_cast; ring
      rw [Finset.sum_congr rfl hcongr]
      exact sum_range_odd_cancel_aux (rayOddExtShift z i c) (rayOddExtShift_odd z i c) m
    rw [hfirst, zero_add, tensor, eval_series_aux, ← hem, min_eq_left hke]
    refine Finset.sum_congr rfl fun t _ => ?_
    have hidx : (k : ℤ) + 1 - (e : ℤ) + 2 * ((m + t : ℕ) : ℤ) =
        ((k - e + (e - k) + 2 * t : ℕ) : ℤ) + 1 := by omega
    rw [hidx, rayOddExtShift_pos, eval_unit]

private theorem mellin_progression_linear_descent {b e : ℕ} {z : Test} {c₁ c₂ : ℤ}
    (he : 1 ≤ e) (hz_tail : Tail b z) (hz20 : z (.block 2 0 0) = 0)
    (hprog_all : ∀ w : ℤ, (progression e w).eval z = w * c₂ - c₁) :
    c₁ = 0 ∧ c₂ = 0 ∧ (∀ n : ℕ, z (.block 0 0 n) = 0) ∧ (∀ n : ℕ, z (.block 2 0 n) = 0) := by
  have heQ : (e : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let h : ℤ → ℚ := fun w =>
    ((weightBlock w).eval z : ℚ) - ((c₂ : ℚ) / (e : ℚ)) * (w : ℚ) + (c₁ : ℚ) / (e : ℚ)
  have hsum : ∀ w : ℤ,
      ∑ j ∈ Finset.range e, h (w + 4 * (j : ℤ) - 2 * ((e : ℤ) - 1)) = 0 := by
    intro w
    have hrew : ∀ j ∈ Finset.range e,
        h (w + 4 * (j : ℤ) - 2 * ((e : ℤ) - 1)) =
          ((weightBlock (w + 4 * (j : ℤ) - 2 * ((e : ℤ) - 1))).eval z : ℚ) -
            ((c₂ : ℚ) / (e : ℚ)) * (w : ℚ) + (c₁ : ℚ) / (e : ℚ) -
            ((c₂ : ℚ) / (e : ℚ)) * (4 * (j : ℚ) - 2 * ((e : ℚ) - 1)) := fun j _ => by
      dsimp only [h]; push_cast; ring
    have hlast : ∑ j ∈ Finset.range e,
        ((c₂ : ℚ) / (e : ℚ)) * (4 * (j : ℚ) - 2 * ((e : ℚ) - 1)) = 0 := by
      rw [← Finset.mul_sum, sum_range_four_mul_sub_rat, mul_zero]
    rw [Finset.sum_congr rfl hrew, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, hlast, sub_zero, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hpg : (∑ j ∈ Finset.range e,
          ((weightBlock (w + 4 * (j : ℤ) - 2 * ((e : ℤ) - 1))).eval z : ℚ)) =
        (w : ℚ) * (c₂ : ℚ) - (c₁ : ℚ) := by
      have h1 := hprog_all w
      rw [progression, eval_series_aux] at h1
      exact_mod_cast h1
    rw [hpg]
    field_simp [heQ]
    ring
  let sl : ℚ := ((z (.block 2 0 (b + 1)) - z (.block 2 0 b) : ℤ) : ℚ)
  let a₀ : ℚ := sl - (c₂ : ℚ) / (e : ℚ)
  let b₀ : ℚ := (z (.block 2 0 b) : ℚ) - sl * ((b : ℚ) + 1) + (c₁ : ℚ) / (e : ℚ)
  have haff : ∀ w : ℤ, ((b + 1 : ℕ) : ℤ) ≤ w → h w = a₀ * (w : ℚ) + b₀ := by
    intro w hw
    have hwb : weightBlock w = unit (.block 2 0 (w.toNat - 1)) := by
      unfold weightBlock
      rw [ite_eq_right (by omega : ¬ w < 0)]
      have habs : w.natAbs = (w.toNat - 1) + 1 := by omega
      rw [habs]; rfl
    set n : ℕ := w.toNat - (b + 1)
    have hidx : w.toNat - 1 = b + n := by omega
    have hw_cast : (w : ℚ) = (b : ℚ) + (n : ℚ) + 1 := by
      have : w = (b : ℤ) + (n : ℤ) + 1 := by omega
      exact_mod_cast this
    dsimp only [h]
    rw [hwb, eval_unit, hidx, hz_tail.expand 2 0 n]
    dsimp only [a₀, b₀, sl]
    push_cast
    rw [hw_cast]
    ring
  have hval_zero : ∀ w : ℤ, ((b + 1 : ℕ) : ℤ) + 2 * ((e : ℤ) - 1) ≤ w →
      a₀ * (w : ℚ) + b₀ = 0 := by
    intro w hw
    have h0 := hsum w
    have hrew : ∀ j ∈ Finset.range e,
        h (w + 4 * (j : ℤ) - 2 * ((e : ℤ) - 1)) =
          (a₀ * (w : ℚ) + b₀) + a₀ * (4 * (j : ℚ) - 2 * ((e : ℚ) - 1)) := fun j _ => by
      rw [haff _ (by omega)]; push_cast; ring
    rw [Finset.sum_congr rfl hrew, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum, sum_range_four_mul_sub_rat,
      mul_zero, add_zero] at h0
    exact (mul_eq_zero.mp h0).resolve_left heQ
  have hk1 := hval_zero (((b + 1 : ℕ) : ℤ) + 2 * ((e : ℤ) - 1)) le_rfl
  have hk2 := hval_zero (((b + 1 : ℕ) : ℤ) + 2 * ((e : ℤ) - 1) + 1) (by omega)
  push_cast at hk1 hk2
  have ha₀ : a₀ = 0 := by linarith
  have hb₀ : b₀ = 0 := by rw [ha₀] at hk1; linarith
  have htail0 : ∀ w : ℤ, ((b + 1 : ℕ) : ℤ) ≤ w → h w = 0 := by
    intro w hw; rw [haff w hw, ha₀, hb₀]; ring
  obtain ⟨e', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : e ≠ 0)
  have hdown : ∀ n : ℕ, ∀ w : ℤ, ((b + 1 : ℕ) : ℤ) - 4 * (n : ℤ) ≤ w → h w = 0 := by
    intro n
    induction n with
    | zero => intro w hw; exact htail0 w (by omega)
    | succ n ih =>
      intro w hw
      have h0 := hsum (w + 2 * (((e' + 1 : ℕ) : ℤ) - 1))
      rw [Finset.sum_range_succ'] at h0
      have hrest : ∑ j ∈ Finset.range e',
          h (w + 2 * (((e' + 1 : ℕ) : ℤ) - 1) + 4 * ((j + 1 : ℕ) : ℤ) -
            2 * (((e' + 1 : ℕ) : ℤ) - 1)) = 0 := by
        apply Finset.sum_eq_zero
        intro j _
        exact ih _ (by push_cast; omega)
      have hbase : w + 2 * (((e' + 1 : ℕ) : ℤ) - 1) + 4 * ((0 : ℕ) : ℤ) -
          2 * (((e' + 1 : ℕ) : ℤ) - 1) = w := by ring
      rw [hrest, zero_add, hbase] at h0
      exact h0
  have hall_h : ∀ w : ℤ, h w = 0 := fun w =>
    hdown (((b + 1 : ℕ) : ℤ) - w).toNat w (by omega)
  have hc₁ : c₁ = 0 := by
    have h0 := hall_h 0
    dsimp only [h] at h0
    have hwb0 : weightBlock 0 = 0 := by unfold weightBlock; simp [shorten]
    rw [hwb0, eval_zero] at h0
    simp only [Int.cast_zero, mul_zero, sub_zero, zero_add, div_eq_zero_iff] at h0
    exact_mod_cast h0.resolve_right heQ
  have hc₂ : c₂ = 0 := by
    have h1 := hall_h 1
    dsimp only [h] at h1
    have hwb1 : weightBlock 1 = unit (.block 2 0 0) := by unfold weightBlock; simp [shorten]
    rw [hwb1, eval_unit, hz20, hc₁] at h1
    simp only [Int.cast_zero, Int.cast_one, mul_one, zero_sub, zero_div, add_zero, neg_eq_zero,
      div_eq_zero_iff] at h1
    exact_mod_cast h1.resolve_right heQ
  refine ⟨hc₁, hc₂, ?_, ?_⟩
  · intro n
    have h0 := hall_h (-((n : ℤ) + 1))
    dsimp only [h] at h0
    rw [hc₁, hc₂] at h0
    have hwb : weightBlock (-((n : ℤ) + 1)) = unit (.block 0 0 n) := by
      unfold weightBlock
      rw [ite_eq_left (by omega : -((n : ℤ) + 1) < 0)]
      have habs : (-((n : ℤ) + 1)).natAbs = n + 1 := by omega
      rw [habs]; rfl
    rw [hwb, eval_unit] at h0
    simp only [Int.cast_zero, zero_div, zero_mul, sub_zero, add_zero] at h0
    exact_mod_cast h0
  · intro n
    have h0 := hall_h ((n : ℤ) + 1)
    dsimp only [h] at h0
    rw [hc₁, hc₂] at h0
    have hwb : weightBlock ((n : ℤ) + 1) = unit (.block 2 0 n) := by
      unfold weightBlock
      rw [ite_eq_right (by omega : ¬ (n : ℤ) + 1 < 0)]
      have habs : ((n : ℤ) + 1).natAbs = n + 1 := by omega
      rw [habs]; rfl
    rw [hwb, eval_unit] at h0
    simp only [Int.cast_zero, zero_div, zero_mul, sub_zero, add_zero] at h0
    exact_mod_cast h0

private theorem mellin_center_vanish_of_mellinLocal_zero {b e : ℕ} {z : Test}
    (he : 1 ≤ e) (hz_tail : Tail b z) (hz10 : z (.block 1 0 0) = 0)
    (hcenter_zero : ∀ (c : Fin 3) (n : ℕ), (mellinLocal e (.block 1 c n)).eval z = 0) :
    ∀ (c : Fin 3) (n : ℕ), z (.block 1 c n) = 0 := by
  have hfl0 : flipSector 0 = 1 := rfl
  have hfl1 : flipSector 1 = 0 := rfl
  have hfl2 : flipSector 2 = 2 := rfl
  have hten0 : ∀ k : ℕ, 1 ≤ k → (tensor 1 0 k e 1).eval z = 0 := by
    intro k hk
    by_cases hpar : e % 2 = 0
    · have h0 := hcenter_zero 1 (k - 1)
      have hk1 : k - 1 + 1 = k := by omega
      simp only [mellinLocal, ↓reduceIte, hpar, hfl1, hk1,
        show (1 : Fin 3) ≠ 0 by decide] at h0
      exact h0
    · have h0 := hcenter_zero 0 k
      simp only [mellinLocal, ↓reduceIte, hpar] at h0
      exact h0
  have hten1 : ∀ k : ℕ, 1 ≤ k → (tensor 1 1 k e 0).eval z = 0 := by
    intro k hk
    by_cases hpar : e % 2 = 0
    · have h0 := hcenter_zero 0 k
      simp only [mellinLocal, ↓reduceIte, hpar, hfl0,
        show (1 : Fin 3) ≠ 0 by decide] at h0
      exact h0
    · have h0 := hcenter_zero 1 (k - 1)
      have hk1 : k - 1 + 1 = k := by omega
      simp only [mellinLocal, ↓reduceIte, hpar, hk1,
        show (1 : Fin 3) ≠ 0 by decide] at h0
      exact h0
  have hten2 : ∀ k : ℕ, 1 ≤ k → (tensor 1 2 k e 0).eval z = 0 := by
    intro k hk
    have h0 := hcenter_zero 2 (k - 1)
    have hfs : (if e % 2 = 0 then flipSector 2 else 2) = 2 := by rw [hfl2, ite_self]
    have hk1 : k - 1 + 1 = k := by omega
    simp only [mellinLocal, ↓reduceIte, hfs, hk1,
      show (2 : Fin 3) ≠ 0 by decide] at h0
    exact h0
  intro c n
  fin_cases c
  · dsimp only
    cases n with
    | zero => exact hz10
    | succ m =>
      have hall := odd_eventuallyAffine_int_sum_eq_zero (u := rayOddExtShift z 1 0) (d := e)
        he (rayOddExtShift_odd z 1 0) (rayOddExtShift_eventuallyAffine hz_tail 1 0) (by
          intro k hk
          have hk_eq : k = ((k.toNat : ℕ) : ℤ) := (Int.toNat_of_nonneg (by omega)).symm
          rw [hk_eq, sum_rayOddExtShift_eq_tensor_eval]
          exact hten0 k.toNat (by omega))
      have hm := hall ((m : ℤ) + 1)
      rwa [rayOddExtShift_pos] at hm
  · dsimp only
    have hall := odd_eventuallyAffine_int_sum_eq_zero (u := rayOddExt z 1 1) (d := e)
      he (rayOddExt_odd z 1 1) (rayOddExt_eventuallyAffine hz_tail 1 1) (by
        intro k hk
        have hk_eq : k = ((k.toNat : ℕ) : ℤ) := (Int.toNat_of_nonneg (by omega)).symm
        rw [hk_eq, sum_rayOddExt_eq_tensor_eval]
        exact hten1 k.toNat (by omega))
    have hn := hall ((n : ℤ) + 1)
    rwa [rayOddExt_pos] at hn
  · dsimp only
    have hall := odd_eventuallyAffine_int_sum_eq_zero (u := rayOddExt z 1 2) (d := e)
      he (rayOddExt_odd z 1 2) (rayOddExt_eventuallyAffine hz_tail 1 2) (by
        intro k hk
        have hk_eq : k = ((k.toNat : ℕ) : ℤ) := (Int.toNat_of_nonneg (by omega)).symm
        rw [hk_eq, sum_rayOddExt_eq_tensor_eval]
        exact hten2 k.toNat (by omega))
    have hn := hall ((n : ℤ) + 1)
    rwa [rayOddExt_pos] at hn

/-- **Full `lem:pull` Mellin pullback nonvanishing :**
for every `e ≥ 1`, an eventually affine `Test` vanishes on the balanced lattice if and only if
its pullback across `opMellin · e` vanishes on the balanced lattice. -/
theorem mellinPullback_eq_zero_on_balanced_iff {b e : ℕ} {y : Test} (he : 1 ≤ e) (hy : Tail b y) :
    (∀ r : MonodromyRecord, Balanced r → (opMellin r e).eval y = 0) ↔
      (∀ r : MonodromyRecord, Balanced r → r.eval y = 0) := by
  constructor
  · intro hvan
    let z : Test := balancedTest y
    have hz10 : z (.block 1 0 0) = 0 := by unfold z balancedTest; simp [rankTest]
    have hz20 : z (.block 2 0 0) = 0 := by unfold z balancedTest; simp [rankTest]
    have hz_tail : Tail b z := by
      have h1 : Tail b (fun x => (rankTest 0 x - rankTest 1 x) * y (.block 1 0 0)) :=
        ((tail_rank 0).sub (tail_rank 1)).mul _
      have h2 : Tail b (fun x => (rankTest 0 x - rankTest 2 x) * y (.block 2 0 0)) :=
        ((tail_rank 0).sub (tail_rank 2)).mul _
      exact (hy.add h1).add h2
    have hraw_van : ∀ r : MonodromyRecord, Balanced r → r.eval (rawMellinPullback e z) = 0 := by
      intro r br
      rw [← mellinPullback_eq_rawMellinPullback_of_singleton_zero e hz10, eval_mellinPullback,
        eval_balancedTest_of_balanced (balanced_mellin r br e)]
      exact hvan r br
    let py : Test := rawMellinPullback e z
    let c₁ : ℤ := py (.block 1 0 0)
    let c₂ : ℤ := py (.block 2 0 0)
    have hpy : ∀ x : Atom,
        (rawMellin e x).eval z =
          (rankTest 1 x - rankTest 0 x) * c₁ + (rankTest 2 x - rankTest 0 x) * c₂ :=
      eq_rankCorrection_of_balanced_eval_eq_zero hraw_van
    set P₀ : ℤ := (progression e 0).eval z
    have hpar100 : parabolic (evenSign 0) (.block 1 0 0) = -1 := rfl
    have hparDef : parabolic (evenSign 0) .defect = 1 := rfl
    have hpar00 : ∀ n : ℕ, parabolic (evenSign 0) (.block 0 0 n) = (n : ℤ) := fun n => by
      simp [parabolic, evenSign, rankTest, extra, heads]
    have hpar20 : ∀ n : ℕ, parabolic (evenSign 0) (.block 2 0 n) = -1 := fun n => by
      simp [parabolic, evenSign, rankTest, extra, heads]
    have hP₀ : P₀ = -c₁ := by
      have h0 := hpy (.block 1 0 0)
      have hloc : mellinLocal e (.block 1 0 0) = 0 := by
        simp [mellinLocal, tensor, series]
      rw [rawMellin, eval_add, eval_scale, hloc, eval_zero, zero_add, hpar100] at h0
      have hrhs : (rankTest 1 (.block 1 0 0) - rankTest 0 (.block 1 0 0)) * c₁ +
          (rankTest 2 (.block 1 0 0) - rankTest 0 (.block 1 0 0)) * c₂ = c₁ := by
        simp [rankTest]
      rw [hrhs] at h0
      change (-1 : ℤ) * P₀ = c₁ at h0
      linarith
    have hdef : (e : ℤ) * z .defect = c₁ := by
      have h0 := hpy .defect
      rw [rawMellin, eval_add, eval_scale, hparDef] at h0
      have hloc : (mellinLocal e .defect).eval z = (e : ℤ) * z .defect := rfl
      have hrhs : (rankTest 1 .defect - rankTest 0 .defect) * c₁ +
          (rankTest 2 .defect - rankTest 0 .defect) * c₂ = 0 := by
        simp [rankTest]
      rw [hloc, hrhs] at h0
      change (e : ℤ) * z .defect + 1 * P₀ = 0 at h0
      linarith
    have hprog_all : ∀ w : ℤ, (progression e w).eval z = w * c₂ - c₁ := by
      intro w
      rcases lt_trichotomy w 0 with hw | rfl | hw
      · set n : ℕ := (-w).toNat - 1
        have hw_eq : w = -((n : ℤ) + 1) := by omega
        have h0 := hpy (.block 0 0 n)
        rw [rawMellin, eval_add, eval_scale, hpar00 n] at h0
        have hloc : mellinLocal e (.block 0 0 n) = progression e (-((n : ℤ) + 1)) := by
          simp [mellinLocal]
        have hrhs : (rankTest 1 (.block 0 0 n) - rankTest 0 (.block 0 0 n)) * c₁ +
            (rankTest 2 (.block 0 0 n) - rankTest 0 (.block 0 0 n)) * c₂ =
              -((n : ℤ) + 1) * c₁ - ((n : ℤ) + 1) * c₂ := by
          simp [rankTest]; ring
        rw [hloc, hrhs] at h0
        change (progression e (-((n : ℤ) + 1))).eval z + (n : ℤ) * P₀ =
          -((n : ℤ) + 1) * c₁ - ((n : ℤ) + 1) * c₂ at h0
        rw [hw_eq]
        calc (progression e (-((n : ℤ) + 1))).eval z
            = (-((n : ℤ) + 1) * c₁ - ((n : ℤ) + 1) * c₂) - (n : ℤ) * P₀ := by linarith [h0]
          _ = -((n : ℤ) + 1) * c₂ - c₁ := by rw [hP₀]; ring
      · rw [zero_mul, zero_sub]
        exact hP₀
      · set n : ℕ := w.toNat - 1
        have hw_eq : w = (n : ℤ) + 1 := by omega
        have h0 := hpy (.block 2 0 n)
        rw [rawMellin, eval_add, eval_scale, hpar20 n] at h0
        have hloc : mellinLocal e (.block 2 0 n) = progression e ((n : ℤ) + 1) := by
          simp [mellinLocal]
        have hrhs : (rankTest 1 (.block 2 0 n) - rankTest 0 (.block 2 0 n)) * c₁ +
            (rankTest 2 (.block 2 0 n) - rankTest 0 (.block 2 0 n)) * c₂ =
              ((n : ℤ) + 1) * c₂ := by
          simp [rankTest]
        rw [hloc, hrhs] at h0
        change (progression e ((n : ℤ) + 1)).eval z + (-1 : ℤ) * P₀ = ((n : ℤ) + 1) * c₂ at h0
        rw [hw_eq]
        linarith
    obtain ⟨hc₁, hc₂, hz_end0, hz_end2⟩ :=
      mellin_progression_linear_descent he hz_tail hz20 hprog_all
    have hP₀0 : P₀ = 0 := by rw [hP₀, hc₁]; rfl
    have heZ : (e : ℤ) ≠ 0 := by omega
    have hz_def : z .defect = 0 := by
      rw [hc₁] at hdef
      exact (mul_eq_zero.mp hdef).resolve_left heZ
    have hz_end_nz : ∀ (i c : Fin 3) (n : ℕ), i ≠ 1 → c ≠ 0 → z (.block i c n) = 0 := by
      intro i c n hi hc
      have h0 := hpy (.block i c n)
      simp only [rawMellin, eval_add, eval_scale, mellinLocal, hi, hc, ↓reduceIte, eval_unit,
        hc₁, hc₂, mul_zero, add_zero] at h0
      change (e : ℤ) * z (.block i c n) + parabolic (evenSign 0) (.block i c n) * P₀ = 0 at h0
      rw [hP₀0, mul_zero, add_zero] at h0
      exact (mul_eq_zero.mp h0).resolve_left heZ
    have hcenter_zero : ∀ (c : Fin 3) (n : ℕ), (mellinLocal e (.block 1 c n)).eval z = 0 := by
      intro c n
      have h0 := hpy (.block 1 c n)
      simp only [rawMellin, eval_add, eval_scale, hc₁, hc₂, mul_zero, add_zero] at h0
      change (mellinLocal e (.block 1 c n)).eval z +
        parabolic (evenSign 0) (.block 1 c n) * P₀ = 0 at h0
      rw [hP₀0, mul_zero, add_zero] at h0
      exact h0
    have hz_center := mellin_center_vanish_of_mellinLocal_zero he hz_tail hz10 hcenter_zero
    have hz_all : ∀ x : Atom, z x = 0 := by
      rintro (_ | ⟨i, c, n⟩)
      · exact hz_def
      · fin_cases i
        · fin_cases c
          · exact hz_end0 n
          · exact hz_end_nz 0 1 n (by decide) (by decide)
          · exact hz_end_nz 0 2 n (by decide) (by decide)
        · exact hz_center c n
        · fin_cases c
          · exact hz_end2 n
          · exact hz_end_nz 2 1 n (by decide) (by decide)
          · exact hz_end_nz 2 2 n (by decide) (by decide)
    intro r br
    rw [← eval_balancedTest_of_balanced br y]
    change r.eval z = 0
    rw [show z = fun _ => 0 from funext hz_all]
    simpa using r.linear extra extra 0 0
  · intro hvan r br
    exact hvan (opMellin r e) (balanced_mellin r br e)

/-- Contrapositive form of `mellinPullback_eq_zero_on_balanced_iff`: pulling any nonzero
eventually affine `Test` back across `opMellin · e` (`e ≥ 1`) preserves nonvanishing on the
balanced lattice. -/
theorem mellinPullback_nonvanishing {b e : ℕ} {y : Test} (he : 1 ≤ e) (hy : Tail b y)
    {r : MonodromyRecord} (br : Balanced r) (hne : r.eval y ≠ 0) :
    ∃ r' : MonodromyRecord, Balanced r' ∧ r'.eval (mellinPullback e y) ≠ 0 := by
  by_contra hall
  push Not at hall
  exact hne ((mellinPullback_eq_zero_on_balanced_iff he hy).mp hall r br)

theorem orientPullback_nonvanishing (i : Fin 3) (c f : Bool) (y : Test)
    {r : MonodromyRecord} (br : Balanced r) (hne : r.eval y ≠ 0) :
    ∃ r' : MonodromyRecord, Balanced r' ∧ r'.eval (orientPullback i c f y) ≠ 0 := by
  refine ⟨orientInv r i c f, balanced_orientInv br i c f, ?_⟩
  rw [eval_orientPullback, orient_orientInv]
  exact hne

theorem permPullback_nonvanishing (π : Equiv.Perm (Fin 3)) (y : Test)
    {r : MonodromyRecord} (br : Balanced r) (hne : r.eval y ≠ 0) :
    ∃ r' : MonodromyRecord, Balanced r' ∧ r'.eval (permPullback π y) ≠ 0 := by
  refine ⟨opPerm r π⁻¹, balanced_opPerm br π⁻¹, ?_⟩
  rw [eval_permPullback, opPerm_inv_cancel]
  exact hne

/-- **Full mixed-path `lem:pull` affine pullback nonvanishing :**
every eventually affine `Test` that is nonzero on the balanced lattice remains nonzero on the
balanced lattice after pulling back across ANY admissible (or valid-degree) mixed `OpenPath`
(deterministic masks, permutations, conference steps, ordinary insertions, and two-axis Mellin
insertions). -/
theorem pullbackOpenPath_nonvanishing {b : ℕ} {y : Test} (hy : Tail b y)
    {prev : Option Bool} {gap : List DetLetter} {w : OpenPath} (hw : AdmissibleFrom prev gap w)
    {r : MonodromyRecord} (br : Balanced r) (hne : r.eval y ≠ 0) :
    ∃ r₀ : MonodromyRecord, Balanced r₀ ∧ r₀.eval (pullbackOpenPath w y) ≠ 0 := by
  have hdeg := valid_degrees_of_admissibleFrom hw
  clear hw
  revert hdeg
  induction w generalizing b y r with
  | nil => intro _; exact ⟨r, br, hne⟩
  | cons s w ih =>
    intro hdeg
    have hdeg_w :
        (∀ d, OpenLetter.ordinary d ∈ w → 2 ≤ d) ∧
        (∀ a b, OpenLetter.mellin a b ∈ w → 0 < a + b) :=
      ⟨fun d hd => hdeg.1 d (List.mem_cons_of_mem s hd),
       fun a b hab => hdeg.2 a b (List.mem_cons_of_mem s hab)⟩
    obtain ⟨r₁, br₁, hne₁⟩ := ih hy br hne hdeg_w
    have htail₁ : Tail (b + 2 * wordComplexity w) (pullbackOpenPath w y) :=
      tail_pullbackOpenPath hy w
    rw [pullbackOpenPath]
    cases s with
    | det l =>
      cases l with
      | mask b₀ b₁ => exact orientPullback_nonvanishing 1 b₁ b₀ _ br₁ hne₁
      | perm π => exact permPullback_nonvanishing π _ br₁ hne₁
      | confStep =>
        refine ⟨step r₁ 0, balanced_conference br₁ 0, ?_⟩
        rw [pullbackOpenLetter, pullbackDetLetter, eval_conferenceStepPullback,
          conferenceStep_involutive]
        exact hne₁
    | ordinary d =>
      have hd : 1 ≤ d := by have := hdeg.1 d List.mem_cons_self; omega
      exact ordinaryPullback_nonvanishing hd htail₁ br₁ hne₁
    | mellin a b' =>
      simp only [pullbackOpenLetter, maskPullback]
      have hstep_b : ∃ r₂ : MonodromyRecord, Balanced r₂ ∧
          r₂.eval (if 0 < b' then
            orientPullback 1 false true (mellinPullback (b' + 1)
              (orientPullback 1 false true (pullbackOpenPath w y)))
          else pullbackOpenPath w y) ≠ 0 := by
        by_cases hb : 0 < b'
        · simp only [hb, ↓reduceIte]
          obtain ⟨r₂', br₂', hne₂'⟩ := orientPullback_nonvanishing 1 false true _ br₁ hne₁
          obtain ⟨r₂'', br₂'', hne₂''⟩ := mellinPullback_nonvanishing (by omega : 1 ≤ b' + 1)
            (tail_orientPullback htail₁ 1 false true) br₂' hne₂'
          exact orientPullback_nonvanishing 1 false true _ br₂'' hne₂''
        · simp only [hb, ↓reduceIte]; exact ⟨r₁, br₁, hne₁⟩
      obtain ⟨r₂, br₂, hne₂⟩ := hstep_b
      by_cases ha : 0 < a
      · simp only [ha, ↓reduceIte]
        have htail₂ : Tail (b + 2 * wordComplexity w + (if 0 < b' then shift (b' + 1) else 0))
            (if 0 < b' then
              orientPullback 1 false true (mellinPullback (b' + 1)
                (orientPullback 1 false true (pullbackOpenPath w y)))
            else pullbackOpenPath w y) := by
          by_cases hb : 0 < b'
          · simp only [hb, ↓reduceIte]
            exact tail_orientPullback (tail_mellinPullback
              (tail_orientPullback htail₁ 1 false true) (b' + 1)) 1 false true
          · simp only [hb, ↓reduceIte, add_zero]; exact htail₁
        exact mellinPullback_nonvanishing (by omega : 1 ≤ a + 1) htail₂ br₂ hne₂
      · simp only [ha, ↓reduceIte]; exact ⟨r₂, br₂, hne₂⟩

/-! ### Part 3B-ii: Period-four oscillatory rays in `lem:pull` (, ) -/

/-- Period-four sine test supported on ray `(i₀, c₀)`: `osc (n + 1)` on `.block i₀ c₀ n`. -/
def oscSinTest (i₀ c₀ : Fin 3) : Test
  | .block i c n => if i = i₀ ∧ c = c₀ then osc ((n : ℤ) + 1) else 0
  | .defect => 0

/-- Period-four cosine test supported on ray `(i₀, c₀)`: `osc (n + 2)` on `.block i₀ c₀ n`. -/
def oscCosTest (i₀ c₀ : Fin 3) : Test
  | .block i c n => if i = i₀ ∧ c = c₀ then osc ((n : ℤ) + 2) else 0
  | .defect => 0

/-- Extended `lem:pull` test predicate : a `Test` `y` is either
eventually affine (`Tail b y`) and nonzero on the balanced lattice, OR decomposes on a single ray
`(i₀, c₀)` as `y = y_aff + α₁ * oscSinTest i₀ c₀ + α₂ * oscCosTest i₀ c₀` with `Tail b y_aff`
and a strict 2-adic valuation gap witnessed by an exponent `k` with `2^k ∣ α₁`, `2^k ∣ α₂`, and
`¬ (2^k ∣ r.eval y)` for some balanced record `r`. -/
def OscillatoryOrAffineTail (b : ℕ) (y : Test) : Prop :=
  (Tail b y ∧ ∃ r : MonodromyRecord, Balanced r ∧ r.eval y ≠ 0) ∨
    (∃ (y_aff : Test) (i₀ c₀ : Fin 3) (α₁ α₂ : ℤ) (k : ℕ) (r : MonodromyRecord),
      Tail b y_aff ∧
      (∀ x : Atom, y x = y_aff x + α₁ * oscSinTest i₀ c₀ x + α₂ * oscCosTest i₀ c₀ x) ∧
      (2 : ℤ) ^ k ∣ α₁ ∧ (2 : ℤ) ^ k ∣ α₂ ∧
      Balanced r ∧ ¬ ((2 : ℤ) ^ k ∣ r.eval y))

theorem OscillatoryOrAffineTail.mono {b t : ℕ} {y : Test} (h : OscillatoryOrAffineTail b y)
    (hbt : b ≤ t) : OscillatoryOrAffineTail t y := by
  rcases h with ⟨ht, hr⟩ | ⟨y_aff, i₀, c₀, α₁, α₂, k, r, haff, hdec, h1, h2, br, hnot⟩
  · exact Or.inl ⟨ht.mono hbt, hr⟩
  · exact Or.inr ⟨y_aff, i₀, c₀, α₁, α₂, k, r, haff.mono hbt, hdec, h1, h2, br, hnot⟩

theorem OscillatoryOrAffineTail.exists_balanced_ne_zero {b : ℕ} {y : Test}
    (h : OscillatoryOrAffineTail b y) :
    ∃ r : MonodromyRecord, Balanced r ∧ r.eval y ≠ 0 := by
  rcases h with ⟨_, hr⟩ | ⟨_, _, _, _, _, _, r, _, _, _, _, br, hnot⟩
  · exact hr
  · refine ⟨r, br, fun h0 => hnot ?_⟩
    rw [h0]
    exact dvd_zero _

theorem oscillatoryOrAffineTail_of_tail {b : ℕ} {y : Test} (hy : Tail b y)
    {r : MonodromyRecord} (br : Balanced r) (hne : r.eval y ≠ 0) :
    OscillatoryOrAffineTail b y :=
  Or.inl ⟨hy, r, br, hne⟩

/-- Construct `OscillatoryOrAffineTail` directly from a `padicValInt 2` valuation gap witness
(matching `StabilizerStripping.OscFunctional.HasTwoAdicGapAt`). -/
theorem oscillatoryOrAffineTail_of_twoAdicGap {b : ℕ} {y y_aff : Test} {i₀ c₀ : Fin 3}
    {α₁ α₂ : ℤ} {r : MonodromyRecord}
    (haff : Tail b y_aff)
    (hdecomp : ∀ x : Atom, y x = y_aff x + α₁ * oscSinTest i₀ c₀ x + α₂ * oscCosTest i₀ c₀ x)
    (br : Balanced r) (hne : r.eval y ≠ 0)
    (hgap₁ : α₁ = 0 ∨ padicValInt 2 (r.eval y) < padicValInt 2 α₁)
    (hgap₂ : α₂ = 0 ∨ padicValInt 2 (r.eval y) < padicValInt 2 α₂) :
    OscillatoryOrAffineTail b y := by
  refine Or.inr ⟨y_aff, i₀, c₀, α₁, α₂, padicValInt 2 (r.eval y) + 1, r, haff, hdecomp, ?_, ?_,
    br, ?_⟩
  · rcases hgap₁ with rfl | hlt
    · exact dvd_zero _
    · exact (padicValInt_dvd_iff_of_ne_one (p := 2) (by decide) _ α₁).mpr (Or.inr (by omega))
  · rcases hgap₂ with rfl | hlt
    · exact dvd_zero _
    · exact (padicValInt_dvd_iff_of_ne_one (p := 2) (by decide) _ α₂).mpr (Or.inr (by omega))
  · intro hd
    rcases (padicValInt_dvd_iff_of_ne_one (p := 2) (by decide) _ (r.eval y)).mp hd with h0 | hle
    · exact hne h0
    · omega

private theorem eval_decomp (r : MonodromyRecord) {y y_aff f₁ f₂ : Test} {α₁ α₂ : ℤ}
    (h : ∀ x : Atom, y x = y_aff x + α₁ * f₁ x + α₂ * f₂ x) :
    r.eval y = r.eval y_aff + α₁ * r.eval f₁ + α₂ * r.eval f₂ := by
  have h1 : r.eval (fun x => α₁ * f₁ x + α₂ * f₂ x) = α₁ * r.eval f₁ + α₂ * r.eval f₂ :=
    r.linear f₁ f₂ α₁ α₂
  have h2 := r.linear y_aff (fun x => α₁ * f₁ x + α₂ * f₂ x) 1 1
  simp only [one_mul, h1] at h2
  have hfun : y = fun x => y_aff x + (α₁ * f₁ x + α₂ * f₂ x) := by
    funext x; rw [h x, add_assoc]
  rw [hfun, h2, add_assoc]

private theorem eval_sub_scale (r : MonodromyRecord) (f g : Test) (c : ℤ) :
    r.eval (fun x => f x - c * g x) = r.eval f - c * r.eval g := by
  have h := r.linear f g 1 (-c)
  simpa only [one_mul, neg_mul, ← sub_eq_add_neg] using h

private theorem eval_dvd_of_atom_dvd {M : ℤ} {z : Test} (h : ∀ x : Atom, M ∣ z x)
    (r : MonodromyRecord) : M ∣ r.eval z := by
  induction r using MonodromyRecord.induction with
  | hz => exact dvd_zero M
  | hu x => exact h x
  | ha _ _ hs ht => rw [eval_add]; exact dvd_add hs ht
  | hs k _ hs => rw [eval_scale]; exact dvd_mul_of_dvd_right hs k

private theorem dvd_balancedTest_of_balanced_dvd {M : ℤ} {y : Test}
    (hdvd : ∀ r : MonodromyRecord, Balanced r → M ∣ r.eval y) (x : Atom) :
    M ∣ balancedTest y x := by
  have he := eval_balancedTest (unit x) y
  rw [eval_unit] at he
  rw [he]
  exact hdvd (balanceRecord (unit x)) (balanced_balanceRecord (unit x))

private theorem exists_pow_two_mul_odd :
    ∀ d : ℕ, 1 ≤ d → ∃ s d_odd : ℕ, d = 2 ^ s * d_odd ∧ d_odd % 2 = 1 := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro hd
    by_cases hpar : d % 2 = 1
    · exact ⟨0, d, by simp, hpar⟩
    · obtain ⟨s, d_odd, hdecomp, hodd⟩ := ih (d / 2) (by omega) (by omega)
      refine ⟨s + 1, d_odd, ?_, hodd⟩
      rw [pow_succ', mul_assoc, ← hdecomp]
      omega

private theorem pow_two_dvd_of_mul_odd {t d_odd : ℕ} {x : ℤ}
    (hodd : d_odd % 2 = 1) (hdvd : (2 : ℤ) ^ t ∣ (d_odd : ℤ) * x) :
    (2 : ℤ) ^ t ∣ x := by
  induction t generalizing x with
  | zero => simp
  | succ t ih =>
    have h2 : (2 : ℤ) ∣ (d_odd : ℤ) * x :=
      (dvd_pow_self (2 : ℤ) (Nat.succ_ne_zero t)).trans hdvd
    have h2x : (2 : ℤ) ∣ x := by
      have hmod : (d_odd : ℤ) * x % 2 = 0 := Int.emod_eq_zero_of_dvd h2
      have hmul := Int.mul_emod (d_odd : ℤ) x 2
      have hdm : (d_odd : ℤ) % 2 = 1 := by omega
      rw [hmod, hdm, one_mul] at hmul
      exact Int.dvd_of_emod_eq_zero (by omega)
    obtain ⟨q, rfl⟩ := h2x
    have hpow : (2 : ℤ) ^ t ∣ (d_odd : ℤ) * q := by
      rcases hdvd with ⟨r, hr⟩
      refine ⟨r, ?_⟩
      rw [pow_succ'] at hr
      have : (2 : ℤ) * ((d_odd : ℤ) * q) = (2 : ℤ) * ((2 : ℤ) ^ t * r) := by linarith
      exact mul_left_cancel₀ (by decide : (2 : ℤ) ≠ 0) this
    obtain ⟨u, hu⟩ := ih hpow
    exact ⟨u, by rw [pow_succ', hu]; ring⟩

private theorem pow_two_dvd_cancel_left {t s : ℕ} {x : ℤ}
    (h : (2 : ℤ) ^ (t + s) ∣ (2 : ℤ) ^ s * x) : (2 : ℤ) ^ t ∣ x := by
  rcases h with ⟨q, hq⟩
  refine ⟨q, ?_⟩
  rw [pow_add, mul_comm ((2 : ℤ) ^ t) ((2 : ℤ) ^ s), mul_assoc] at hq
  exact mul_left_cancel₀ (pow_ne_zero s (by decide : (2 : ℤ) ≠ 0)) hq

private theorem dvd_sum_range_int {M : ℤ} {f : ℕ → ℤ} {n : ℕ}
    (h : ∀ j < n, M ∣ f j) : M ∣ ∑ j ∈ Finset.range n, f j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    exact dvd_add (ih fun j hj => h j (Nat.lt_succ_of_lt hj)) (h n (Nat.lt_succ_self n))

private theorem sum_range_two_mul_sub_int_aux (d : ℕ) :
    ∑ j ∈ Finset.range d, (2 * (j : ℤ) + 1 - (d : ℤ)) = 0 := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Finset.sum_range_succ]
    have hsplit : ∑ j ∈ Finset.range d, (2 * (j : ℤ) + 1 - ((d + 1 : ℕ) : ℤ)) =
        (∑ j ∈ Finset.range d, (2 * (j : ℤ) + 1 - (d : ℤ))) - (d : ℤ) := by
      have hterm : ∀ j ∈ Finset.range d,
          2 * (j : ℤ) + 1 - ((d + 1 : ℕ) : ℤ) = (2 * (j : ℤ) + 1 - (d : ℤ)) - 1 := fun j _ => by
        push_cast; ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_range, nsmul_eq_mul, mul_one]
    rw [hsplit, ih]
    push_cast; ring

private theorem sum_range_four_mul_sub_int_aux (e : ℕ) :
    ∑ j ∈ Finset.range e, (4 * (j : ℤ) - 2 * ((e : ℤ) - 1)) = 0 := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [Finset.sum_range_succ]
    have hsplit : ∑ j ∈ Finset.range e, (4 * (j : ℤ) - 2 * (((e + 1 : ℕ) : ℤ) - 1)) =
        (∑ j ∈ Finset.range e, (4 * (j : ℤ) - 2 * ((e : ℤ) - 1))) - 2 * (e : ℤ) := by
      have hterm : ∀ j ∈ Finset.range e,
          4 * (j : ℤ) - 2 * (((e + 1 : ℕ) : ℤ) - 1) =
            (4 * (j : ℤ) - 2 * ((e : ℤ) - 1)) - 2 := fun j _ => by
        push_cast; ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_range, nsmul_eq_mul]
      ring
    rw [hsplit, ih]
    push_cast; ring

private theorem osc_add_four_mul (k : ℤ) (j : ℕ) : osc (k + 4 * (j : ℤ)) = osc k := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.cast_succ, mul_add, mul_one, ← add_assoc, osc_add_four, ih]

private theorem osc_sub_two_mul (k : ℤ) (m : ℕ) :
    osc (k - 2 * (m : ℤ)) = (-1 : ℤ) ^ m * osc k := by
  have h := osc_add_two_mul (k - 2 * (m : ℤ)) m
  rw [sub_add_cancel] at h
  have hsq : (-1 : ℤ) ^ m * (-1 : ℤ) ^ m = 1 := by
    rw [← mul_pow]; norm_num
  calc osc (k - 2 * (m : ℤ))
      = ((-1 : ℤ) ^ m * (-1 : ℤ) ^ m) * osc (k - 2 * (m : ℤ)) := by rw [hsq, one_mul]
    _ = (-1 : ℤ) ^ m * ((-1 : ℤ) ^ m * osc (k - 2 * (m : ℤ))) := by ring
    _ = (-1 : ℤ) ^ m * osc k := by rw [← h]

private theorem tail_of_eq_zero_ge (b : ℕ) {f : Test}
    (h : ∀ (i c : Fin 3) (n : ℕ), b ≤ n → f (.block i c n) = 0) : Tail b f := by
  intro i c n hn
  simp [Flat, h i c (n + 2) (by omega), h i c (n + 1) (by omega), h i c n hn]

/-- Modulo-`2^t` odd-extension symmetric sum annihilation for arbitrary `d = 2^s * d_odd ≥ 1`:
if all symmetric length-`d` sums are divisible by `2^(t + s)`, then every value `u k` is divisible
by `2^t`. -/
private theorem odd_eventuallyAffine_mod_pow_two_sum_eq_zero {u : ℤ → ℤ} {d s d_odd t : ℕ}
    (hd : 1 ≤ d) (hdecomp : d = 2 ^ s * d_odd) (hodd_d : d_odd % 2 = 1)
    (hodd : ∀ k : ℤ, u (-k) = -u k)
    (haff : ∃ N : ℕ, ∃ a b : ℤ, ∀ k : ℤ, (N : ℤ) ≤ k → u k = a * k + b)
    (hsum : ∀ k : ℤ, 1 ≤ k →
      (2 : ℤ) ^ (t + s) ∣ ∑ j ∈ Finset.range d, u (k + 1 - (d : ℤ) + 2 * (j : ℤ))) :
    ∀ k : ℤ, (2 : ℤ) ^ t ∣ u k := by
  obtain ⟨N, a, b, haff⟩ := haff
  have hval (k : ℤ) (hk : (N : ℤ) + (d : ℤ) ≤ k) : (2 : ℤ) ^ t ∣ a * k + b := by
    have h0 := hsum k (by omega)
    have hrew : ∀ j ∈ Finset.range d,
        u (k + 1 - (d : ℤ) + 2 * (j : ℤ)) = (a * k + b) + a * (2 * (j : ℤ) + 1 - (d : ℤ)) :=
      fun j _ => by rw [haff _ (by omega)]; ring
    rw [Finset.sum_congr rfl hrew, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum, sum_range_two_mul_sub_int_aux,
      mul_zero, add_zero] at h0
    have hd_cast : (d : ℤ) = (2 : ℤ) ^ s * (d_odd : ℤ) := by exact_mod_cast hdecomp
    rw [hd_cast, mul_assoc] at h0
    exact pow_two_dvd_of_mul_odd hodd_d (pow_two_dvd_cancel_left h0)
  have hk1 := hval ((N : ℤ) + (d : ℤ)) le_rfl
  have hk2 := hval ((N : ℤ) + (d : ℤ) + 1) (by omega)
  have ha : (2 : ℤ) ^ t ∣ a := by
    simpa only [show a * ((N : ℤ) + (d : ℤ) + 1) + b - (a * ((N : ℤ) + (d : ℤ)) + b) = a by
      ring] using dvd_sub hk2 hk1
  have hb : (2 : ℤ) ^ t ∣ b := by
    simpa only [add_sub_cancel_left] using
      dvd_sub hk1 (dvd_mul_of_dvd_left ha ((N : ℤ) + (d : ℤ)))
  have htail : ∀ k : ℤ, (N : ℤ) ≤ k → (2 : ℤ) ^ t ∣ u k := fun k hk => by
    rw [haff k hk]; exact dvd_add (dvd_mul_of_dvd_left ha k) hb
  have hu0 : (2 : ℤ) ^ t ∣ u 0 := by
    have h0 := hodd 0; simp only [neg_zero] at h0
    rw [show u 0 = 0 by omega]; exact dvd_zero _
  obtain ⟨d', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  have hsum_t : ∀ k : ℤ, 1 ≤ k →
      (2 : ℤ) ^ t ∣ ∑ j ∈ Finset.range (d' + 1),
        u (k + 1 - ((d' + 1 : ℕ) : ℤ) + 2 * (j : ℤ)) := fun k hk =>
    (pow_dvd_pow (2 : ℤ) (Nat.le_add_right t s)).trans (hsum k hk)
  have hdown : ∀ n : ℕ, ∀ m : ℕ, 1 ≤ m → N ≤ m + n → (2 : ℤ) ^ t ∣ u (m : ℤ) := by
    intro n
    induction n with
    | zero => intro m _ hNm; exact htail (m : ℤ) (by omega)
    | succ n ih =>
      intro m hm hNm
      have h0 := hsum_t ((m : ℤ) + ((d' + 1 : ℕ) : ℤ) - 1) (by omega)
      rw [Finset.sum_range_succ'] at h0
      have hrest : (2 : ℤ) ^ t ∣ ∑ j ∈ Finset.range d',
          u ((m : ℤ) + ((d' + 1 : ℕ) : ℤ) - 1 + 1 - ((d' + 1 : ℕ) : ℤ) +
            2 * ((j + 1 : ℕ) : ℤ)) := by
        apply dvd_sum_range_int
        intro j _
        have hidx : (m : ℤ) + ((d' + 1 : ℕ) : ℤ) - 1 + 1 - ((d' + 1 : ℕ) : ℤ) +
            2 * ((j + 1 : ℕ) : ℤ) = ((m + 2 * j + 2 : ℕ) : ℤ) := by push_cast; ring
        rw [hidx]
        exact ih (m + 2 * j + 2) (by omega) (by omega)
      have hbase : (m : ℤ) + ((d' + 1 : ℕ) : ℤ) - 1 + 1 - ((d' + 1 : ℕ) : ℤ) +
          2 * ((0 : ℕ) : ℤ) = (m : ℤ) := by push_cast; ring
      rw [hbase] at h0
      simpa only [add_sub_cancel_left] using dvd_sub h0 hrest
  intro k
  rcases lt_trichotomy k 0 with hk | rfl | hk
  · have hpos : (2 : ℤ) ^ t ∣ u (-k) := by
      have h2 : ((-k).toNat : ℤ) = -k := Int.toNat_of_nonneg (by omega)
      rw [← h2]; exact hdown N (-k).toNat (by omega) (by omega)
    rw [hodd k] at hpos; exact dvd_neg.mp hpos
  · exact hu0
  · have h2 : (k.toNat : ℤ) = k := Int.toNat_of_nonneg (by omega)
    rw [← h2]; exact hdown N k.toNat (by omega) (by omega)

/-- Pure-sine kernel theorem for even-degree symmetric sums (, ):
if an odd sequence `u : ℤ → ℤ` has tail `a * k + b + α₂ * osc (k + 1)` and is annihilated by
every length-`2m` (`m ≥ 1`) symmetric sum for `k ≥ 1`, then `α₂ = 0` and `u ≡ 0`. -/
private theorem odd_osc_even_d_kernel {u : ℤ → ℤ} {m : ℕ} {α₂ : ℤ} (hm : 1 ≤ m)
    (hodd : ∀ k : ℤ, u (-k) = -u k)
    (haff : ∃ N : ℕ, ∃ a b : ℤ, ∀ k : ℤ, (N : ℤ) ≤ k → u k = a * k + b + α₂ * osc (k + 1))
    (hsum : ∀ k : ℤ, 1 ≤ k →
      ∑ j ∈ Finset.range (2 * m), u (k + 1 - ((2 * m : ℕ) : ℤ) + 2 * (j : ℤ)) = 0) :
    α₂ = 0 ∧ ∀ k : ℤ, u k = 0 := by
  obtain ⟨N, a, b, haff⟩ := haff
  have hu0 : u 0 = 0 := by have h0 := hodd 0; simp only [neg_zero] at h0; omega
  have hval (k : ℤ) (hk : (N : ℤ) + ((2 * m : ℕ) : ℤ) ≤ k) : a * k + b = 0 := by
    have h0 := hsum k (by omega)
    have hrew : ∀ j ∈ Finset.range (2 * m),
        u (k + 1 - ((2 * m : ℕ) : ℤ) + 2 * (j : ℤ)) =
          ((a * k + b) + a * (2 * (j : ℤ) + 1 - ((2 * m : ℕ) : ℤ))) +
            α₂ * osc ((k + 2 - ((2 * m : ℕ) : ℤ)) + 2 * (j : ℤ)) := fun j _ => by
      rw [haff _ (by omega)]
      congr 1; · ring
      congr 2; ring
    rw [Finset.sum_congr rfl hrew, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum,
      sum_range_two_mul_sub_int_aux, mul_zero, add_zero, ← Finset.mul_sum,
      osc_symmetric_sum_even m, mul_zero, add_zero] at h0
    have h2m : ((2 * m : ℕ) : ℤ) ≠ 0 := by omega
    exact (mul_eq_zero.mp h0).resolve_left h2m
  have hk1 := hval ((N : ℤ) + ((2 * m : ℕ) : ℤ)) le_rfl
  have hk2 := hval ((N : ℤ) + ((2 * m : ℕ) : ℤ) + 1) (by omega)
  have ha : a = 0 := by linarith
  have hb : b = 0 := by rw [ha] at hk1; linarith
  let w : ℤ → ℤ := fun k => u k - α₂ * osc (k + 1)
  have hwtail : ∀ k : ℤ, (N : ℤ) ≤ k → w k = 0 := fun k hk => by
    dsimp only [w]; rw [haff k hk, ha, hb]; ring
  have hwsum : ∀ k : ℤ, 1 ≤ k →
      ∑ j ∈ Finset.range (2 * m), w (k + 1 - ((2 * m : ℕ) : ℤ) + 2 * (j : ℤ)) = 0 := by
    intro k hk
    dsimp only [w]
    rw [Finset.sum_sub_distrib, hsum k hk, zero_sub, neg_eq_zero, ← Finset.mul_sum]
    have hrew : ∀ j ∈ Finset.range (2 * m),
        osc (k + 1 - ((2 * m : ℕ) : ℤ) + 2 * (j : ℤ) + 1) =
          osc ((k + 2 - ((2 * m : ℕ) : ℤ)) + 2 * (j : ℤ)) := fun j _ => by congr 1; ring
    rw [Finset.sum_congr rfl hrew, osc_symmetric_sum_even m, mul_zero]
  obtain ⟨d', hd'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : 2 * m ≠ 0)
  have hdown : ∀ n : ℕ, ∀ r : ℕ, N ≤ r + n → w (r : ℤ) = 0 := by
    intro n
    induction n with
    | zero => intro r hNr; exact hwtail (r : ℤ) (by omega)
    | succ n ih =>
      intro r hNr
      have h0 := hwsum ((r : ℤ) + ((2 * m : ℕ) : ℤ) - 1) (by omega)
      rw [hd', Finset.sum_range_succ', ← hd'] at h0
      have hrest : ∑ j ∈ Finset.range d',
          w ((r : ℤ) + ((2 * m : ℕ) : ℤ) - 1 + 1 - ((2 * m : ℕ) : ℤ) +
            2 * ((j + 1 : ℕ) : ℤ)) = 0 := by
        apply Finset.sum_eq_zero
        intro j _
        have hidx : (r : ℤ) + ((2 * m : ℕ) : ℤ) - 1 + 1 - ((2 * m : ℕ) : ℤ) +
            2 * ((j + 1 : ℕ) : ℤ) = ((r + 2 * j + 2 : ℕ) : ℤ) := by push_cast; ring
        rw [hidx]
        exact ih (r + 2 * j + 2) (by omega)
      have hbase : (r : ℤ) + ((2 * m : ℕ) : ℤ) - 1 + 1 - ((2 * m : ℕ) : ℤ) +
          2 * ((0 : ℕ) : ℤ) = (r : ℤ) := by push_cast; ring
      rw [hrest, zero_add, hbase] at h0
      exact h0
  have hw0 : w 0 = 0 := hdown N 0 (by omega)
  have hα₂ : α₂ = 0 := by
    dsimp only [w] at hw0
    rw [hu0, zero_add, osc_one, mul_one, zero_sub, neg_eq_zero] at hw0
    exact hw0
  refine ⟨hα₂, fun k => ?_⟩
  rcases lt_trichotomy k 0 with hk | rfl | hk
  · have hpos : u (-k) = 0 := by
      have h1 := hdown N (-k).toNat (by omega)
      dsimp only [w] at h1
      rw [hα₂, zero_mul, sub_zero, Int.toNat_of_nonneg (by omega)] at h1
      exact h1
    have ho := hodd k; omega
  · exact hu0
  · have h1 := hdown N k.toNat (by omega)
    dsimp only [w] at h1
    rw [hα₂, zero_mul, sub_zero, Int.toNat_of_nonneg (by omega)] at h1
    exact h1

/-! #### Oscillatory pullback transport across deterministic, ordinary, and Mellin steps -/

private theorem exchange_one_eq (m : Fin 3) : exchange 1 m = m := by
  fin_cases m <;> decide

private theorem flipSector_involutive_aux (c : Fin 3) : flipSector (flipSector c) = c := by
  fin_cases c <;> decide

/-- Pullback of `OscillatoryOrAffineTail` across a Klein-group mask `maskPullback b₀ b₁`. -/
theorem oscillatoryOrAffineTail_maskPullback {b : ℕ} {y : Test} (hy : OscillatoryOrAffineTail b y)
    (b₀ b₁ : Bool) : OscillatoryOrAffineTail b (maskPullback b₀ b₁ y) := by
  rcases hy with ⟨ht, r, br, hne⟩ | ⟨y_aff, i₀, c₀, α₁, α₂, k, r, haff, hdec, h1, h2, br, hnot⟩
  · exact Or.inl ⟨tail_orientPullback ht 1 b₁ b₀,
      orientPullback_nonvanishing 1 b₁ b₀ y br hne⟩
  · let maskOf : Fin 3 → Bool := fun m => if m = 0 then b₀ else if m = 1 then b₁ else b₀ ^^ b₁
    let c₁ : Fin 3 := if maskOf i₀ then flipSector c₀ else c₀
    have hc_iff : ∀ c : Fin 3, (if maskOf i₀ then flipSector c else c) = c₀ ↔ c = c₁ := by
      intro c
      dsimp only [c₁]
      cases maskOf i₀
      · simp
      · simp only [↓reduceIte]
        constructor
        · intro hc; rw [← hc, flipSector_involutive_aux]
        · intro hc; rw [hc, flipSector_involutive_aux]
    refine Or.inr ⟨maskPullback b₀ b₁ y_aff, i₀, c₁, α₁, α₂, k, orientInv r 1 b₁ b₀,
      tail_orientPullback haff 1 b₁ b₀, ?_, h1, h2, balanced_orientInv br 1 b₁ b₀, ?_⟩
    · intro x
      rw [maskPullback, orientPullback, eval_decomp _ hdec]
      congr 2
      · congr 1
        cases x with
        | defect => rfl
        | block m s n =>
          simp only [orient, opTransport, MonodromyRecord.bind, eval_unit, exchange_one_eq,
            oscSinTest]
          by_cases hm : m = i₀
          · subst hm
            simp only [true_and]
            change (if (if maskOf m then flipSector s else s) = c₀ then osc ((n : ℤ) + 1) else 0) =
              if s = c₁ then osc ((n : ℤ) + 1) else 0
            simp only [hc_iff s]
          · simp [hm]
      · cases x with
        | defect => rfl
        | block m s n =>
          simp only [orient, opTransport, MonodromyRecord.bind, eval_unit, exchange_one_eq,
            oscCosTest]
          by_cases hm : m = i₀
          · subst hm
            simp only [true_and]
            change (if (if maskOf m then flipSector s else s) = c₀ then osc ((n : ℤ) + 2) else 0) =
              if s = c₁ then osc ((n : ℤ) + 2) else 0
            simp only [hc_iff s]
          · simp [hm]
    · rw [maskPullback, eval_orientPullback, orient_orientInv]
      exact hnot

/-- Pullback of `OscillatoryOrAffineTail` across a mark permutation `permPullback π`. -/
theorem oscillatoryOrAffineTail_permPullback {b : ℕ} {y : Test} (hy : OscillatoryOrAffineTail b y)
    (π : Equiv.Perm (Fin 3)) : OscillatoryOrAffineTail b (permPullback π y) := by
  rcases hy with ⟨ht, r, br, hne⟩ | ⟨y_aff, i₀, c₀, α₁, α₂, k, r, haff, hdec, h1, h2, br, hnot⟩
  · exact Or.inl ⟨tail_permPullback ht π, permPullback_nonvanishing π y br hne⟩
  · let i₁ : Fin 3 := (permToLM π)⁻¹ i₀
    have hi_iff : ∀ m : Fin 3, permToLM π m = i₀ ↔ m = i₁ := fun m => by
      dsimp only [i₁]
      constructor
      · intro h; rw [← h]; exact (Equiv.symm_apply_apply (permToLM π) m).symm
      · intro h; rw [h]; exact Equiv.apply_symm_apply (permToLM π) i₀
    refine Or.inr ⟨permPullback π y_aff, i₁, c₀, α₁, α₂, k, opPerm r π⁻¹,
      tail_permPullback haff π, ?_, h1, h2, balanced_opPerm br π⁻¹, ?_⟩
    · intro x
      rw [permPullback, eval_decomp _ hdec]
      congr 2
      · congr 1
        cases x with
        | defect => rfl
        | block m s n => simp [opPerm, MonodromyRecord.bind, oscSinTest, hi_iff m]
      · cases x with
        | defect => rfl
        | block m s n => simp [opPerm, MonodromyRecord.bind, oscCosTest, hi_iff m]
    · rw [eval_permPullback, opPerm_inv_cancel]
      exact hnot

private theorem conferenceStepPullback_osc_decomp (a : Fin 4) (i₀ c₀ : Fin 3) (α₁ α₂ : ℤ) :
    ∃ (c₁ : Fin 3) (β₁ β₂ : ℤ) (err : Test),
      Tail 1 err ∧
      ((β₁ = α₁ ∧ β₂ = α₂) ∨ (β₁ = α₂ ∧ β₂ = -α₁) ∨ (β₁ = -α₂ ∧ β₂ = α₁)) ∧
      (∀ x : Atom,
        conferenceStepPullback a (fun t => α₁ * oscSinTest i₀ c₀ t + α₂ * oscCosTest i₀ c₀ t) x =
          err x + β₁ * oscSinTest i₀ c₁ x + β₂ * oscCosTest i₀ c₁ x) := by
  let f : Test := fun t => α₁ * oscSinTest i₀ c₀ t + α₂ * oscCosTest i₀ c₀ t
  have hodd_ne2 : ∀ m : Fin 3, oddSign a m ≠ 2 := fun m => by fin_cases a <;> fin_cases m <;> decide
  have hfill : ∀ m : Fin 3, Tail 1 (fun x =>
      (heads m (oddSign a m) x + parabolic (oddSign a) x -
        heads m (flipSector (oddSign a m)) x) * f (.block m (oddSign a m) 0)) := fun m =>
    (((tail_heads (b := 1) _ _).add (tail_parabolic _)).sub (tail_heads _ _)).mul _
  let fillSum : Test := fun x =>
    ((heads 0 (oddSign a 0) x + parabolic (oddSign a) x -
        heads 0 (flipSector (oddSign a 0)) x) * f (.block 0 (oddSign a 0) 0) +
      (heads 1 (oddSign a 1) x + parabolic (oddSign a) x -
        heads 1 (flipSector (oddSign a 1)) x) * f (.block 1 (oddSign a 1) 0)) +
      (heads 2 (oddSign a 2) x + parabolic (oddSign a) x -
        heads 2 (flipSector (oddSign a 2)) x) * f (.block 2 (oddSign a 2) 0)
  have hfillSum : Tail 1 fillSum := ((hfill 0).add (hfill 1)).add (hfill 2)
  have hconf_eq : ∀ x : Atom,
      conferenceStepPullback a f x = (move (oddSign a) x).eval f + fillSum x := fun x => by
    simp only [conferenceStepPullback, conferenceRay, eval_add, eval_scale, eval_unit, fillSum]
    ring
  by_cases hc2 : c₀ = 2
  · subst hc2
    refine ⟨2, α₁, α₂, fillSum, hfillSum, Or.inl ⟨rfl, rfl⟩, fun x => ?_⟩
    rw [hconf_eq x]
    have hmv : (move (oddSign a) x).eval f = α₁ * oscSinTest i₀ 2 x + α₂ * oscCosTest i₀ 2 x := by
      cases x with
      | defect => simp [move, f, oscSinTest, oscCosTest]
      | block i c n =>
        by_cases hci : c = 2
        · subst hci; simp [move, f, oscSinTest, oscCosTest]
        · have hfl : flipSector c ≠ 2 := by fin_cases c <;> simp_all [flipSector]
          by_cases he : c = oddSign a i
          · subst he
            cases n with
            | zero => simp [move, hodd_ne2 i, shorten, oscSinTest, oscCosTest]
            | succ m => simp [move, hodd_ne2 i, shorten, f, oscSinTest, oscCosTest, hfl]
          · simp [move, hci, he, f, oscSinTest, oscCosTest, hfl]
    rw [hmv]; ring
  · have hc2' : (2 : Fin 3) ≠ c₀ := Ne.symm hc2
    let c₁ : Fin 3 := flipSector c₀
    have hc1_ne2 : c₁ ≠ 2 := by dsimp only [c₁]; fin_cases c₀ <;> simp_all [flipSector]
    have hfl_c1 : flipSector c₁ = c₀ := flipSector_involutive_aux c₀
    by_cases hdist : c₁ = oddSign a i₀
    · let err₀ : Test := fun x =>
        (move (oddSign a) x).eval f - (α₂ * oscSinTest i₀ c₁ x + (-α₁) * oscCosTest i₀ c₁ x)
      have herr₀ : Tail 1 err₀ := by
        apply tail_of_eq_zero_ge 1
        intro i c n hn
        dsimp only [err₀]
        by_cases hi : i = i₀
        · subst hi
          by_cases hc : c = c₁
          · subst hc
            cases n with
            | zero => omega
            | succ m =>
              simp only [move, hc1_ne2, ↓reduceIte]
              rw [ite_eq_left hdist]
              simp only [shorten, eval_unit, f, oscSinTest, oscCosTest, hfl_c1, and_self,
                ↓reduceIte]
              have h1 : osc ((m : ℤ) + 1) = -osc (((m + 1 : ℕ) : ℤ) + 2) := by
                have h := osc_add_two ((m : ℤ) + 1)
                have heq : (((m + 1 : ℕ) : ℤ) + 2) = ((m : ℤ) + 1) + 2 := by push_cast; ring
                rw [heq, h]; ring
              have h2 : osc ((m : ℤ) + 2) = osc (((m + 1 : ℕ) : ℤ) + 1) := rfl
              rw [h1, h2]; ring
          · have hfl_ne : flipSector c ≠ c₀ := fun h => hc (by
              rw [← flipSector_involutive_aux c, h])
            have hmv0 : (move (oddSign a) (.block i c n)).eval f = 0 := by
              by_cases h2' : c = 2
              · simp [move, h2', f, oscSinTest, oscCosTest, hc2']
              · by_cases he : c = oddSign a i
                · subst he
                  cases n with
                  | zero => simp [move, hodd_ne2 i, shorten]
                  | succ m => simp [move, hodd_ne2 i, shorten, f, oscSinTest, oscCosTest, hfl_ne]
                · simp [move, h2', he, f, oscSinTest, oscCosTest, hfl_ne]
            simp [hmv0, oscSinTest, oscCosTest, hc]
        · have hmv0 : (move (oddSign a) (.block i c n)).eval f = 0 := by
            by_cases h2' : c = 2
            · simp [move, h2', f, oscSinTest, oscCosTest, hi]
            · by_cases he : c = oddSign a i
              · subst he
                cases n with
                | zero => simp [move, hodd_ne2 i, shorten]
                | succ m => simp [move, hodd_ne2 i, shorten, f, oscSinTest, oscCosTest, hi]
              · simp [move, h2', he, f, oscSinTest, oscCosTest, hi]
          simp [hmv0, oscSinTest, oscCosTest, hi]
      refine ⟨c₁, α₂, -α₁, fun x => err₀ x + fillSum x, herr₀.add hfillSum,
        Or.inr (Or.inl ⟨rfl, rfl⟩), fun x => ?_⟩
      rw [hconf_eq x]; dsimp only [err₀]; ring
    · refine ⟨c₁, -α₂, α₁, fillSum, hfillSum, Or.inr (Or.inr ⟨rfl, rfl⟩), fun x => ?_⟩
      rw [hconf_eq x]
      have hmv : (move (oddSign a) x).eval f =
          (-α₂) * oscSinTest i₀ c₁ x + α₁ * oscCosTest i₀ c₁ x := by
        cases x with
        | defect => simp [move, f, oscSinTest, oscCosTest]
        | block i c n =>
          by_cases hi : i = i₀
          · subst hi
            by_cases hc : c = c₁
            · subst hc
              simp only [move, hc1_ne2, ↓reduceIte, hdist, eval_unit, f, oscSinTest, oscCosTest,
                hfl_c1, and_self]
              have h1 : osc (((n + 1 : ℕ) : ℤ) + 1) = osc ((n : ℤ) + 2) := rfl
              have h2 : osc (((n + 1 : ℕ) : ℤ) + 2) = -osc ((n : ℤ) + 1) := by
                have h := osc_add_two ((n : ℤ) + 1)
                have heq : (((n + 1 : ℕ) : ℤ) + 2) = ((n : ℤ) + 1) + 2 := by push_cast; ring
                rw [heq, h]
              rw [h1, h2]; ring
            · have hfl_ne : flipSector c ≠ c₀ := fun h => hc (by
                rw [← flipSector_involutive_aux c, h])
              have hmv0 : (move (oddSign a) (.block i c n)).eval f = 0 := by
                by_cases h2' : c = 2
                · simp [move, h2', f, oscSinTest, oscCosTest, hc2']
                · by_cases he : c = oddSign a i
                  · subst he
                    cases n with
                    | zero => simp [move, hodd_ne2 i, shorten]
                    | succ m => simp [move, hodd_ne2 i, shorten, f, oscSinTest, oscCosTest, hfl_ne]
                  · simp [move, h2', he, f, oscSinTest, oscCosTest, hfl_ne]
              simp [hmv0, oscSinTest, oscCosTest, hc]
          · have hmv0 : (move (oddSign a) (.block i c n)).eval f = 0 := by
              by_cases h2' : c = 2
              · simp [move, h2', f, oscSinTest, oscCosTest, hi]
              · by_cases he : c = oddSign a i
                · subst he
                  cases n with
                  | zero => simp [move, hodd_ne2 i, shorten]
                  | succ m => simp [move, hodd_ne2 i, shorten, f, oscSinTest, oscCosTest, hi]
                · simp [move, h2', he, f, oscSinTest, oscCosTest, hi]
            simp [hmv0, oscSinTest, oscCosTest, hi]
      rw [hmv]; ring

/-- Pullback of `OscillatoryOrAffineTail` across a deterministic conference step (`b ↦ b + 1`). -/
theorem oscillatoryOrAffineTail_conferenceStepPullback {b : ℕ} {y : Test}
    (hy : OscillatoryOrAffineTail b y) (a : Fin 4) :
    OscillatoryOrAffineTail (b + 1) (conferenceStepPullback a y) := by
  rcases hy with ⟨ht, r, br, hne⟩ | ⟨y_aff, i₀, c₀, α₁, α₂, k, r, haff, hdec, h1, h2, br, hnot⟩
  · refine Or.inl ⟨ht.conference a, step r a, balanced_conference br a, ?_⟩
    rw [eval_conferenceStepPullback, conferenceStep_involutive]; exact hne
  · obtain ⟨c₁, β₁, β₂, err, herr, hβ, heq⟩ :=
      conferenceStepPullback_osc_decomp a i₀ c₀ α₁ α₂
    have hβ1 : (2 : ℤ) ^ k ∣ β₁ := by
      rcases hβ with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact h1
      · exact h2
      · exact dvd_neg.mpr h2
    have hβ2 : (2 : ℤ) ^ k ∣ β₂ := by
      rcases hβ with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
      · exact h2
      · exact dvd_neg.mpr h1
      · exact h1
    refine Or.inr ⟨fun x => conferenceStepPullback a y_aff x + err x, i₀, c₁, β₁, β₂, k,
      step r a, (haff.conference a).add (herr.mono (by omega)), ?_, hβ1, hβ2,
      balanced_conference br a, ?_⟩
    · intro x
      have hlin := eval_decomp (conferenceRay a x) hdec
      have hf := heq x
      have hflin : conferenceStepPullback a
          (fun t => α₁ * oscSinTest i₀ c₀ t + α₂ * oscCosTest i₀ c₀ t) x =
          α₁ * (conferenceRay a x).eval (oscSinTest i₀ c₀) +
            α₂ * (conferenceRay a x).eval (oscCosTest i₀ c₀) :=
        (conferenceRay a x).linear (oscSinTest i₀ c₀) (oscCosTest i₀ c₀) α₁ α₂
      change (conferenceRay a x).eval y = _
      rw [hlin, add_assoc, ← hflin, hf]
      dsimp only [conferenceStepPullback]
      ring
    · rw [eval_conferenceStepPullback, conferenceStep_involutive]
      exact hnot

private theorem rayOddExt_oscSinTest (i₀ c₀ : Fin 3) (k : ℤ) :
    rayOddExt (oscSinTest i₀ c₀) i₀ c₀ k = osc k := by
  rcases lt_trichotomy k 0 with hk | rfl | hk
  · have h1 : k ≠ 0 := by omega
    have h2 : ¬ (0 < k) := by omega
    simp only [rayOddExt, h1, h2, ↓reduceIte, oscSinTest, and_self]
    have hcast : (((-k).toNat - 1 : ℕ) : ℤ) + 1 = -k := by omega
    rw [hcast, osc_neg, neg_neg]
  · simp [rayOddExt]
  · have h1 : k ≠ 0 := by omega
    simp only [rayOddExt, h1, hk, ↓reduceIte, oscSinTest, and_self]
    have hcast : ((k.toNat - 1 : ℕ) : ℤ) + 1 = k := by omega
    rw [hcast]

private theorem tensor_eval_oscSinTest_even (i₀ c₀ : Fin 3) (k m : ℕ) :
    (tensor i₀ c₀ k (2 * m) 0).eval (oscSinTest i₀ c₀) = 0 := by
  rw [← sum_rayOddExt_eq_tensor_eval]
  simp_rw [rayOddExt_oscSinTest]
  exact osc_symmetric_sum_even m ((k : ℤ) + 1 - ((2 * m : ℕ) : ℤ))

private theorem tensor_eval_oscSinTest_odd (i₀ c₀ : Fin 3) (k m : ℕ) :
    (tensor i₀ c₀ k (2 * m + 1) 0).eval (oscSinTest i₀ c₀) = (-1 : ℤ) ^ m * osc (k : ℤ) := by
  rw [← sum_rayOddExt_eq_tensor_eval]
  simp_rw [rayOddExt_oscSinTest]
  exact osc_symmetric_sum_odd m (k : ℤ)

private theorem tensor_eval_oscCosTest_tail (i₀ c₀ : Fin 3) (n d : ℕ) (hn : d - 1 ≤ n) :
    (tensor i₀ c₀ (n + 1) d 0).eval (oscCosTest i₀ c₀) =
      ∑ j ∈ Finset.range d, osc (((n : ℤ) + 1) + 1 - (d : ℤ) + 2 * (j : ℤ) + 1) := by
  rw [tensor, eval_series_aux, min_eq_right (by omega : d ≤ n + 1)]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [eval_unit, oscCosTest, and_self, ↓reduceIte]
  congr 1
  omega

private theorem ordinaryPullback_osc_even (i₀ c₀ : Fin 3) (m : ℕ) :
    (∀ x : Atom, ordinaryPullback (2 * m) (oscSinTest i₀ c₀) x = 0) ∧
      Tail (2 * m - 1) (ordinaryPullback (2 * m) (oscCosTest i₀ c₀)) := by
  constructor
  · intro x
    cases x with
    | defect => simp [ordinaryPullback, ordinaryRay, oscSinTest]
    | block i c n =>
      have hev : (2 * m) % 2 = 0 := by omega
      simp only [ordinaryPullback, ordinaryRay, hev, and_true]
      by_cases h : i = i₀ ∧ (if i = 2 then flipSector c else c) = c₀
      · rcases h with ⟨rfl, hc⟩; rw [hc]; exact tensor_eval_oscSinTest_even i c₀ (n + 1) m
      · rw [tensor, eval_series_aux]
        apply Finset.sum_eq_zero
        intro j _
        simp [oscSinTest, h]
  · apply tail_of_eq_zero_ge (2 * m - 1)
    intro i c n hn
    have hev : (2 * m) % 2 = 0 := by omega
    simp only [ordinaryPullback, ordinaryRay, hev, and_true]
    by_cases h : i = i₀ ∧ (if i = 2 then flipSector c else c) = c₀
    · rcases h with ⟨rfl, hc⟩
      rw [hc, tensor_eval_oscCosTest_tail i c₀ n (2 * m) hn]
      have hrew : ∀ j ∈ Finset.range (2 * m),
          osc (((n : ℤ) + 1) + 1 - ((2 * m : ℕ) : ℤ) + 2 * (j : ℤ) + 1) =
            osc (((n : ℤ) + 3 - ((2 * m : ℕ) : ℤ)) + 2 * (j : ℤ)) := fun j _ => by
        congr 1; ring
      rw [Finset.sum_congr rfl hrew]
      exact osc_symmetric_sum_even m _
    · rw [tensor, eval_series_aux]
      apply Finset.sum_eq_zero
      intro j _
      simp [oscCosTest, h]

private theorem ordinaryPullback_osc_odd (i₀ c₀ : Fin 3) (m : ℕ) :
    (∀ x : Atom, ordinaryPullback (2 * m + 1) (oscSinTest i₀ c₀) x =
        (-1 : ℤ) ^ m * oscSinTest i₀ c₀ x) ∧
      Tail (2 * m) (fun x => ordinaryPullback (2 * m + 1) (oscCosTest i₀ c₀) x -
        (-1 : ℤ) ^ m * oscCosTest i₀ c₀ x) := by
  have hodd : ¬ ((2 * m + 1) % 2 = 0) := by omega
  constructor
  · intro x
    cases x with
    | defect => simp [ordinaryPullback, ordinaryRay, oscSinTest]
    | block i c n =>
      simp only [ordinaryPullback, ordinaryRay, hodd, and_false, ↓reduceIte]
      by_cases h : i = i₀ ∧ c = c₀
      · rcases h with ⟨rfl, rfl⟩
        simp only [oscSinTest, and_self, ↓reduceIte]
        exact tensor_eval_oscSinTest_odd i c (n + 1) m
      · rw [tensor, eval_series_aux]
        have h0 : ∑ j ∈ Finset.range (min (n + 1) (2 * m + 1)),
            (unit (.block i c (n + 1 - (2 * m + 1) + (2 * m + 1 - (n + 1)) + 2 * j + 0))).eval
              (oscSinTest i₀ c₀) = 0 :=
          Finset.sum_eq_zero fun j _ => by simp [oscSinTest, h]
        rw [h0]; simp [oscSinTest, h]
  · apply tail_of_eq_zero_ge (2 * m)
    intro i c n hn
    simp only [ordinaryPullback, ordinaryRay, hodd, and_false, ↓reduceIte]
    by_cases h : i = i₀ ∧ c = c₀
    · rcases h with ⟨rfl, rfl⟩
      rw [tensor_eval_oscCosTest_tail i c n (2 * m + 1) (by omega),
        cos4_symmetric_sum_odd m ((n : ℤ) + 1)]
      simp only [oscCosTest, and_self, ↓reduceIte]
      rw [show ((n : ℤ) + 1) + 1 = (n : ℤ) + 2 by ring, sub_self]
    · rw [tensor, eval_series_aux]
      have h0 : ∑ j ∈ Finset.range (min (n + 1) (2 * m + 1)),
          (unit (.block i c (n + 1 - (2 * m + 1) + (2 * m + 1 - (n + 1)) + 2 * j + 0))).eval
            (oscCosTest i₀ c₀) = 0 :=
        Finset.sum_eq_zero fun j _ => by simp [oscCosTest, h]
      rw [h0]; simp [oscCosTest, h]

private theorem ordinaryPullback_odd_mod_pow_two_preserved {b d t : ℕ} {y : Test}
    (hd : d % 2 = 1) (hy : Tail b y) {r : MonodromyRecord} (br : Balanced r)
    (hnot : ¬ ((2 : ℤ) ^ t ∣ r.eval y)) :
    ∃ r' : MonodromyRecord, Balanced r' ∧ ¬ ((2 : ℤ) ^ t ∣ r'.eval (ordinaryPullback d y)) := by
  by_contra hall
  push Not at hall
  apply hnot
  let py : Test := ordinaryPullback d y
  let c₁ : ℤ := py (.block 1 0 0)
  let c₂ : ℤ := py (.block 2 0 0)
  have hpy_dvd : ∀ x : Atom,
      (2 : ℤ) ^ t ∣ py x - (rankTest 1 x - rankTest 0 x) * c₁ -
        (rankTest 2 x - rankTest 0 x) * c₂ := fun x => by
    have h2 := dvd_balancedTest_of_balanced_dvd hall x
    have hrew : balancedTest py x =
        py x - (rankTest 1 x - rankTest 0 x) * c₁ - (rankTest 2 x - rankTest 0 x) * c₂ := by
      unfold balancedTest; dsimp only [c₁, c₂]; ring
    rwa [hrew] at h2
  let z : Test := fun x =>
    y x * (d : ℤ) - (rankTest 1 x - rankTest 0 x) * c₁ - (rankTest 2 x - rankTest 0 x) * c₂
  have hz_tail : Tail b z :=
    ((hy.mul (d : ℤ)).sub (((tail_rank 1).sub (tail_rank 0)).mul c₁)).sub
      (((tail_rank 2).sub (tail_rank 0)).mul c₂)
  have hord_dvd : ∀ x : Atom, (2 : ℤ) ^ t ∣ (ordinaryRay d x).eval z := fun x => by
    have heq : (ordinaryRay d x).eval z =
        (d : ℤ) * (py x - (rankTest 1 x - rankTest 0 x) * c₁ -
          (rankTest 2 x - rankTest 0 x) * c₂) := by
      have h1 := eval_sub_scale (ordinaryRay d x)
        (fun u => y u * (d : ℤ) - (rankTest 1 u - rankTest 0 u) * c₁)
        (fun u => rankTest 2 u - rankTest 0 u) c₂
      have h2 := eval_sub_scale (ordinaryRay d x) (fun u => y u * (d : ℤ))
        (fun u => rankTest 1 u - rankTest 0 u) c₁
      have h3 := (ordinaryRay d x).linear y extra (d : ℤ) 0
      have h4 := (ordinaryRay d x).linear (rankTest 1) (rankTest 0) 1 (-1)
      have h5 := (ordinaryRay d x).linear (rankTest 2) (rankTest 0) 1 (-1)
      have hrk : ∀ i : Fin 3, (ordinaryRay d x).eval (rankTest i) = (d : ℤ) * rankTest i x :=
        fun i => by simpa [opOrdinary, MonodromyRecord.bind, rk] using rk_ordinary (unit x) d i
      have hz_eq : z = fun u => (y u * (d : ℤ) - (rankTest 1 u - rankTest 0 u) * c₁) -
          c₂ * (rankTest 2 u - rankTest 0 u) := funext fun u => by dsimp only [z]; ring
      have h2_eq : (fun u => y u * (d : ℤ) - (rankTest 1 u - rankTest 0 u) * c₁) =
          fun u => y u * (d : ℤ) - c₁ * (rankTest 1 u - rankTest 0 u) :=
        funext fun u => by ring
      have h3_eq : (fun u => y u * (d : ℤ)) = fun u => (d : ℤ) * y u + 0 * extra u :=
        funext fun u => by ring
      have h4_eq : (fun u => rankTest 1 u - rankTest 0 u) =
          fun u => 1 * rankTest 1 u + (-1) * rankTest 0 u := funext fun u => by ring
      have h5_eq : (fun u => rankTest 2 u - rankTest 0 u) =
          fun u => 1 * rankTest 2 u + (-1) * rankTest 0 u := funext fun u => by ring
      rw [hz_eq, h1, h2_eq, h2, h3_eq, h3, h4_eq, h4, h5_eq, h5, hrk 0, hrk 1, hrk 2]
      dsimp only [py, ordinaryPullback]
      ring
    rw [heq]
    exact dvd_mul_of_dvd_right (hpy_dvd x) (d : ℤ)
  have hz_def : (2 : ℤ) ^ t ∣ z .defect := by
    have h0 := hord_dvd .defect
    simp only [ordinaryRay, eval_scale, eval_unit] at h0
    exact pow_two_dvd_of_mul_odd hd h0
  have hz_block : ∀ (i c : Fin 3) (n : ℕ), (2 : ℤ) ^ t ∣ z (.block i c n) := by
    intro i c n
    have hodd_ne : ¬ (d % 2 = 0) := by omega
    have hall2 := odd_eventuallyAffine_mod_pow_two_sum_eq_zero (u := rayOddExt z i c)
      (d := d) (s := 0) (d_odd := d) (t := t) (by omega) (by simp) hd
      (rayOddExt_odd z i c) (rayOddExt_eventuallyAffine hz_tail i c) (by
        intro k hk
        have hk_eq : k = ((k.toNat : ℕ) : ℤ) := (Int.toNat_of_nonneg (by omega)).symm
        rw [hk_eq, sum_rayOddExt_eq_tensor_eval z i c k.toNat d]
        have h0 := hord_dvd (.block i c (k.toNat - 1))
        simp only [ordinaryRay, hodd_ne, and_false, ↓reduceIte,
          show k.toNat - 1 + 1 = k.toNat by omega] at h0
        simpa only [Nat.add_zero] using h0)
    have hkn := hall2 ((n : ℤ) + 1)
    rwa [rayOddExt_pos] at hkn
  have hz_all : ∀ x : Atom, (2 : ℤ) ^ t ∣ z x := by
    rintro (_ | ⟨i, c, n⟩)
    · exact hz_def
    · exact hz_block i c n
  have hrz := eval_dvd_of_atom_dvd hz_all r
  have hreval : r.eval z = (d : ℤ) * r.eval y := by
    have h1 := eval_sub_scale r
      (fun u => y u * (d : ℤ) - (rankTest 1 u - rankTest 0 u) * c₁)
      (fun u => rankTest 2 u - rankTest 0 u) c₂
    have h2 := eval_sub_scale r (fun u => y u * (d : ℤ))
      (fun u => rankTest 1 u - rankTest 0 u) c₁
    have h3 := r.linear y extra (d : ℤ) 0
    have h4 := r.linear (rankTest 1) (rankTest 0) 1 (-1)
    have h5 := r.linear (rankTest 2) (rankTest 0) 1 (-1)
    have hz_eq : z = fun u => (y u * (d : ℤ) - (rankTest 1 u - rankTest 0 u) * c₁) -
        c₂ * (rankTest 2 u - rankTest 0 u) := funext fun u => by dsimp only [z]; ring
    have h2_eq : (fun u => y u * (d : ℤ) - (rankTest 1 u - rankTest 0 u) * c₁) =
        fun u => y u * (d : ℤ) - c₁ * (rankTest 1 u - rankTest 0 u) := funext fun u => by ring
    have h3_eq : (fun u => y u * (d : ℤ)) = fun u => (d : ℤ) * y u + 0 * extra u :=
      funext fun u => by ring
    have h4_eq : (fun u => rankTest 1 u - rankTest 0 u) =
        fun u => 1 * rankTest 1 u + (-1) * rankTest 0 u := funext fun u => by ring
    have h5_eq : (fun u => rankTest 2 u - rankTest 0 u) =
        fun u => 1 * rankTest 2 u + (-1) * rankTest 0 u := funext fun u => by ring
    rw [hz_eq, h1, h2_eq, h2, h3_eq, h3, h4_eq, h4, h5_eq, h5]
    change ((d : ℤ) * r.eval y + 0 * _) - c₁ * (1 * rk r 1 + (-1) * rk r 0) -
      c₂ * (1 * rk r 2 + (-1) * rk r 0) = _
    rw [br 1, br 2]; ring
  rw [hreval] at hrz
  exact pow_two_dvd_of_mul_odd hd hrz

private theorem ordinaryPullback_even_osc_nonvanishing {b m : ℕ} {y y_aff : Test} {i₀ c₀ : Fin 3}
    {α₁ α₂ : ℤ} {k : ℕ} {r : MonodromyRecord} (hm : 1 ≤ m) (haff : Tail b y_aff)
    (hdec : ∀ x : Atom, y x = y_aff x + α₁ * oscSinTest i₀ c₀ x + α₂ * oscCosTest i₀ c₀ x)
    (h1 : (2 : ℤ) ^ k ∣ α₁) (br : Balanced r) (hnot : ¬ ((2 : ℤ) ^ k ∣ r.eval y)) :
    ∃ r' : MonodromyRecord, Balanced r' ∧ r'.eval (ordinaryPullback (2 * m) y) ≠ 0 := by
  by_contra hall
  push Not at hall
  let d : ℕ := 2 * m
  let py : Test := ordinaryPullback d y
  let c₁ : ℤ := py (.block 1 0 0)
  let c₂ : ℤ := py (.block 2 0 0)
  have hpy : ∀ x : Atom,
      py x = (rankTest 1 x - rankTest 0 x) * c₁ + (rankTest 2 x - rankTest 0 x) * c₂ :=
    eq_rankCorrection_of_balanced_eval_eq_zero hall
  let z : Test := fun x =>
    y x * (d : ℤ) - (rankTest 1 x - rankTest 0 x) * c₁ - (rankTest 2 x - rankTest 0 x) * c₂
  let z' : Test := fun x => z x - ((d : ℤ) * α₁) * oscSinTest i₀ c₀ x
  let z_aff : Test := fun x =>
    y_aff x * (d : ℤ) - (rankTest 1 x - rankTest 0 x) * c₁ - (rankTest 2 x - rankTest 0 x) * c₂
  have hz_aff_tail : Tail b z_aff :=
    ((haff.mul (d : ℤ)).sub (((tail_rank 1).sub (tail_rank 0)).mul c₁)).sub
      (((tail_rank 2).sub (tail_rank 0)).mul c₂)
  have hz'_eq : ∀ x : Atom, z' x = z_aff x + ((d : ℤ) * α₂) * oscCosTest i₀ c₀ x := fun x => by
    dsimp only [z', z, z_aff]; rw [hdec x]; ring
  have hord_z : ∀ x : Atom, (ordinaryRay d x).eval z = 0 := fun x => by
    have h1' := eval_sub_scale (ordinaryRay d x)
      (fun u => y u * (d : ℤ) - (rankTest 1 u - rankTest 0 u) * c₁)
      (fun u => rankTest 2 u - rankTest 0 u) c₂
    have h2' := eval_sub_scale (ordinaryRay d x) (fun u => y u * (d : ℤ))
      (fun u => rankTest 1 u - rankTest 0 u) c₁
    have h3' := (ordinaryRay d x).linear y extra (d : ℤ) 0
    have h4' := (ordinaryRay d x).linear (rankTest 1) (rankTest 0) 1 (-1)
    have h5' := (ordinaryRay d x).linear (rankTest 2) (rankTest 0) 1 (-1)
    have hrk : ∀ i : Fin 3, (ordinaryRay d x).eval (rankTest i) = (d : ℤ) * rankTest i x :=
      fun i => by simpa [opOrdinary, MonodromyRecord.bind, rk] using rk_ordinary (unit x) d i
    have hz_f : z = fun u => (y u * (d : ℤ) - (rankTest 1 u - rankTest 0 u) * c₁) -
        c₂ * (rankTest 2 u - rankTest 0 u) := funext fun u => by dsimp only [z]; ring
    have h2_f : (fun u => y u * (d : ℤ) - (rankTest 1 u - rankTest 0 u) * c₁) =
        fun u => y u * (d : ℤ) - c₁ * (rankTest 1 u - rankTest 0 u) := funext fun u => by ring
    have h3_f : (fun u => y u * (d : ℤ)) = fun u => (d : ℤ) * y u + 0 * extra u :=
      funext fun u => by ring
    have h4_f : (fun u => rankTest 1 u - rankTest 0 u) =
        fun u => 1 * rankTest 1 u + (-1) * rankTest 0 u := funext fun u => by ring
    have h5_f : (fun u => rankTest 2 u - rankTest 0 u) =
        fun u => 1 * rankTest 2 u + (-1) * rankTest 0 u := funext fun u => by ring
    rw [hz_f, h1', h2_f, h2', h3_f, h3', h4_f, h4', h5_f, h5', hrk 0, hrk 1, hrk 2]
    have hpy' : (ordinaryRay d x).eval y =
        (rankTest 1 x - rankTest 0 x) * c₁ + (rankTest 2 x - rankTest 0 x) * c₂ := hpy x
    rw [hpy']
    ring
  have hord_z' : ∀ x : Atom, (ordinaryRay d x).eval z' = 0 := fun x => by
    dsimp only [z']
    rw [eval_sub_scale, hord_z x]
    have hsin : (ordinaryRay d x).eval (oscSinTest i₀ c₀) = 0 :=
      (ordinaryPullback_osc_even i₀ c₀ m).1 x
    rw [hsin, mul_zero, sub_zero]
  have hz'_def : z' .defect = 0 := by
    have h0 := hord_z' .defect
    simp only [ordinaryRay, eval_scale, eval_unit] at h0
    exact (mul_eq_zero.mp h0).resolve_left (by omega : (d : ℤ) ≠ 0)
  have hz'_block : ∀ (i c : Fin 3) (n : ℕ), z' (.block i c n) = 0 := by
    intro i c n
    let c' : Fin 3 := if i = 2 ∧ d % 2 = 0 then flipSector c else c
    have hc' : (if i = 2 ∧ d % 2 = 0 then flipSector c' else c') = c := by
      dsimp only [c']; split_ifs; · exact flipSector_involutive_aux c
      · rfl
    have hsum_z' : ∀ k' : ℤ, 1 ≤ k' →
        ∑ j ∈ Finset.range (2 * m),
          rayOddExt z' i c (k' + 1 - ((2 * m : ℕ) : ℤ) + 2 * (j : ℤ)) = 0 := by
      intro k' hk'
      have hk_eq : k' = ((k'.toNat : ℕ) : ℤ) := (Int.toNat_of_nonneg (by omega)).symm
      rw [hk_eq, sum_rayOddExt_eq_tensor_eval z' i c k'.toNat (2 * m)]
      have h0 := hord_z' (.block i c' (k'.toNat - 1))
      simp only [ordinaryRay, hc', show k'.toNat - 1 + 1 = k'.toNat by omega] at h0
      exact h0
    by_cases hray : i = i₀ ∧ c = c₀
    · rcases hray with ⟨rfl, rfl⟩
      obtain ⟨N, a₀, b₀, haff_ray⟩ := rayOddExt_eventuallyAffine hz_aff_tail i c
      have haff_osc : ∀ k' : ℤ, ((max N 1 : ℕ) : ℤ) ≤ k' →
          rayOddExt z' i c k' = a₀ * k' + b₀ + ((d : ℤ) * α₂) * osc (k' + 1) := by
        intro k' hk'
        have hk_pos : 1 ≤ k' := by omega
        have hk_eq : k' = ((k'.toNat - 1 : ℕ) : ℤ) + 1 := by omega
        rw [hk_eq, rayOddExt_pos, hz'_eq, ← rayOddExt_pos z_aff i c, ← hk_eq,
          haff_ray k' (by omega)]
        simp only [oscCosTest, and_self, ↓reduceIte]
        rw [show ((k'.toNat - 1 : ℕ) : ℤ) + 2 = k' + 1 by omega]
      have hall0 := (odd_osc_even_d_kernel hm (rayOddExt_odd z' i c)
        ⟨max N 1, a₀, b₀, haff_osc⟩ hsum_z').2 ((n : ℤ) + 1)
      rwa [rayOddExt_pos] at hall0
    · have hray_eq : ∀ k' : ℤ, rayOddExt z' i c k' = rayOddExt z_aff i c k' := fun k' => by
        unfold rayOddExt
        split_ifs <;> simp [hz'_eq, oscCosTest, hray]
      simp_rw [hray_eq] at hsum_z'
      have hall0 := odd_eventuallyAffine_int_sum_eq_zero (u := rayOddExt z_aff i c) (d := 2 * m)
        (by omega) (rayOddExt_odd z_aff i c) (rayOddExt_eventuallyAffine hz_aff_tail i c) hsum_z'
      have hn := hall0 ((n : ℤ) + 1)
      rw [rayOddExt_pos] at hn
      rw [hz'_eq, hn]; simp [oscCosTest, hray]
  have hz'_all : ∀ x : Atom, z' x = 0 := by
    rintro (_ | ⟨i, c, n⟩)
    · exact hz'_def
    · exact hz'_block i c n
  have hrz' : r.eval z' = 0 := by
    rw [show z' = fun _ => 0 from funext hz'_all]
    simpa using r.linear extra extra 0 0
  have hrz_eq : r.eval z = (d : ℤ) * r.eval y := by
    have h1' := eval_sub_scale r
      (fun u => y u * (d : ℤ) - (rankTest 1 u - rankTest 0 u) * c₁)
      (fun u => rankTest 2 u - rankTest 0 u) c₂
    have h2' := eval_sub_scale r (fun u => y u * (d : ℤ))
      (fun u => rankTest 1 u - rankTest 0 u) c₁
    have h3' := r.linear y extra (d : ℤ) 0
    have h4' := r.linear (rankTest 1) (rankTest 0) 1 (-1)
    have h5' := r.linear (rankTest 2) (rankTest 0) 1 (-1)
    have hz_f : z = fun u => (y u * (d : ℤ) - (rankTest 1 u - rankTest 0 u) * c₁) -
        c₂ * (rankTest 2 u - rankTest 0 u) := funext fun u => by dsimp only [z]; ring
    have h2_f : (fun u => y u * (d : ℤ) - (rankTest 1 u - rankTest 0 u) * c₁) =
        fun u => y u * (d : ℤ) - c₁ * (rankTest 1 u - rankTest 0 u) := funext fun u => by ring
    have h3_f : (fun u => y u * (d : ℤ)) = fun u => (d : ℤ) * y u + 0 * extra u :=
      funext fun u => by ring
    have h4_f : (fun u => rankTest 1 u - rankTest 0 u) =
        fun u => 1 * rankTest 1 u + (-1) * rankTest 0 u := funext fun u => by ring
    have h5_f : (fun u => rankTest 2 u - rankTest 0 u) =
        fun u => 1 * rankTest 2 u + (-1) * rankTest 0 u := funext fun u => by ring
    rw [hz_f, h1', h2_f, h2', h3_f, h3', h4_f, h4', h5_f, h5']
    change ((d : ℤ) * r.eval y + 0 * _) - c₁ * (1 * rk r 1 + (-1) * rk r 0) -
      c₂ * (1 * rk r 2 + (-1) * rk r 0) = _
    rw [br 1, br 2]; ring
  dsimp only [z'] at hrz'
  rw [eval_sub_scale, hrz_eq] at hrz'
  have hry : r.eval y = α₁ * r.eval (oscSinTest i₀ c₀) :=
    mul_left_cancel₀ (by omega : (d : ℤ) ≠ 0) (by linarith)
  apply hnot
  rw [hry]
  exact dvd_mul_of_dvd_left h1 _

/-- **Lemma A.6 (`lem:pull`, ordinary pullback of oscillatory or affine tests):** for every `d ≥ 1`, `ordinaryPullback d` maps
`OscillatoryOrAffineTail b y` to `OscillatoryOrAffineTail (b + (d - 1)) (ordinaryPullback d y)`.
For even `d` the oscillation dies (falling back to the eventually-affine case without vanishing);
for odd `d` the amplitudes flip by `(-1)^((d-1)/2)` and the strict 2-adic valuation gap persists. -/
theorem oscillatoryOrAffineTail_ordinaryPullback {b d : ℕ} {y : Test} (hd : 1 ≤ d)
    (hy : OscillatoryOrAffineTail b y) :
    OscillatoryOrAffineTail (b + (d - 1)) (ordinaryPullback d y) := by
  rcases hy with ⟨ht, r, br, hne⟩ | ⟨y_aff, i₀, c₀, α₁, α₂, k, r, haff, hdec, h1, h2, br, hnot⟩
  · exact Or.inl ⟨tail_ordinaryPullback ht d, ordinaryPullback_nonvanishing hd ht br hne⟩
  · by_cases hpar : d % 2 = 0
    · obtain ⟨m, rfl⟩ : ∃ m, d = 2 * m := ⟨d / 2, by omega⟩
      have hm : 1 ≤ m := by omega
      have htail_py : Tail (b + (2 * m - 1)) (ordinaryPullback (2 * m) y) := by
        have hfun : ordinaryPullback (2 * m) y = fun x =>
            ordinaryPullback (2 * m) y_aff x +
              α₂ * ordinaryPullback (2 * m) (oscCosTest i₀ c₀) x := by
          funext x
          change (ordinaryRay (2 * m) x).eval y = _
          have hsin : (ordinaryRay (2 * m) x).eval (oscSinTest i₀ c₀) = 0 :=
            (ordinaryPullback_osc_even i₀ c₀ m).1 x
          rw [eval_decomp _ hdec, hsin, mul_zero, add_zero]
          rfl
        rw [hfun]
        have h1t := tail_ordinaryPullback haff (2 * m)
        have h2t := ((ordinaryPullback_osc_even i₀ c₀ m).2.mono (by omega : 2 * m - 1 ≤
          b + (2 * m - 1))).mul α₂
        simpa only [mul_comm _ α₂] using h1t.add h2t
      exact Or.inl ⟨htail_py,
        ordinaryPullback_even_osc_nonvanishing hm haff hdec h1 br hnot⟩
    · obtain ⟨m, rfl⟩ : ∃ m, d = 2 * m + 1 := ⟨d / 2, by omega⟩
      have hodd : (2 * m + 1) % 2 = 1 := by omega
      have hnot_aff : ¬ ((2 : ℤ) ^ k ∣ r.eval y_aff) := by
        intro hdvd
        apply hnot
        rw [eval_decomp r hdec]
        exact dvd_add (dvd_add hdvd (dvd_mul_of_dvd_left h1 _)) (dvd_mul_of_dvd_left h2 _)
      obtain ⟨r', br', hnot_aff'⟩ :=
        ordinaryPullback_odd_mod_pow_two_preserved hodd haff br hnot_aff
      have hnot' : ¬ ((2 : ℤ) ^ k ∣ r'.eval (ordinaryPullback (2 * m + 1) y)) := by
        intro hdvd
        apply hnot_aff'
        have hpy : r'.eval (ordinaryPullback (2 * m + 1) y) =
            r'.eval (ordinaryPullback (2 * m + 1) y_aff) +
              α₁ * (opOrdinary r' (2 * m + 1)).eval (oscSinTest i₀ c₀) +
              α₂ * (opOrdinary r' (2 * m + 1)).eval (oscCosTest i₀ c₀) := by
          rw [eval_ordinaryPullback, eval_decomp _ hdec, eval_ordinaryPullback]
        rw [hpy] at hdvd
        have hsub := dvd_sub hdvd
          (dvd_add (dvd_mul_of_dvd_left h1 ((opOrdinary r' (2 * m + 1)).eval (oscSinTest i₀ c₀)))
            (dvd_mul_of_dvd_left h2 ((opOrdinary r' (2 * m + 1)).eval (oscCosTest i₀ c₀))))
        simpa only [add_assoc, add_sub_cancel_right] using hsub
      let errCos : Test := fun x =>
        ordinaryPullback (2 * m + 1) (oscCosTest i₀ c₀) x - (-1 : ℤ) ^ m * oscCosTest i₀ c₀ x
      have herrCos : Tail (b + 2 * m) (fun x => α₂ * errCos x) := by
        have h := ((ordinaryPullback_osc_odd i₀ c₀ m).2.mono (by omega : 2 * m ≤ b + 2 * m)).mul α₂
        simpa only [mul_comm _ α₂] using h
      refine Or.inr ⟨fun x => ordinaryPullback (2 * m + 1) y_aff x + α₂ * errCos x,
        i₀, c₀, (-1 : ℤ) ^ m * α₁, (-1 : ℤ) ^ m * α₂, k, r',
        (tail_ordinaryPullback haff (2 * m + 1)).add herrCos, ?_,
        dvd_mul_of_dvd_right h1 _, dvd_mul_of_dvd_right h2 _, br', hnot'⟩
      intro x
      change (ordinaryRay (2 * m + 1) x).eval y = _
      have hsin : (ordinaryRay (2 * m + 1) x).eval (oscSinTest i₀ c₀) =
          (-1 : ℤ) ^ m * oscSinTest i₀ c₀ x :=
        (ordinaryPullback_osc_odd i₀ c₀ m).1 x
      rw [eval_decomp _ hdec, hsin]
      dsimp only [errCos, ordinaryPullback]
      ring

/-! #### Mellin pullback of period-four oscillatory rays -/

private theorem centralTrivialSingleton_block_eq_zero {i c : Fin 3} {n : ℕ}
    (h : i ≠ 1 ∨ c ≠ 0 ∨ n ≠ 0) : centralTrivialSingleton (.block i c n) = 0 := by
  have hi : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
  have hc : c = 0 ∨ c = 1 ∨ c = 2 := by fin_cases c <;> simp
  rcases hi with rfl | rfl | rfl <;> rcases hc with rfl | rfl | rfl <;> cases n <;>
    simp_all [centralTrivialSingleton]

theorem tail_centralTrivialSingleton : Tail 1 centralTrivialSingleton := by
  intro i c n hn
  cases n with
  | zero => omega
  | succ m =>
    unfold Flat
    simp [centralTrivialSingleton]

private theorem rawMellin_eval_centralTrivialSingleton (e : ℕ) (x : Atom) :
    (rawMellin e x).eval centralTrivialSingleton = 0 := by
  have hprog : (progression e 0).eval centralTrivialSingleton = 0 := by
    rw [progression, eval_series_aux]
    apply Finset.sum_eq_zero; intro j _
    unfold weightBlock; split_ifs <;> cases Int.natAbs _ <;>
      simp [shorten, centralTrivialSingleton]
  rw [rawMellin, eval_add, eval_scale, hprog, mul_zero, add_zero]
  cases x with
  | defect => simp [mellinLocal, centralTrivialSingleton]
  | block i c n =>
    by_cases hi : i = 1
    · subst hi
      simp only [mellinLocal, ↓reduceIte, tensor, eval_series_aux]
      apply Finset.sum_eq_zero; intro j _
      rw [eval_unit]
      apply centralTrivialSingleton_block_eq_zero
      by_cases hs : (if e % 2 = 0 then flipSector c else c) = 0
      · simp only [hs, ↓reduceIte]; exact Or.inr (Or.inr (by omega))
      · exact Or.inr (Or.inl hs)
    · by_cases hc : c = 0
      · subst hc
        simp only [mellinLocal, hi, ↓reduceIte, progression, eval_series_aux]
        apply Finset.sum_eq_zero; intro j _
        unfold weightBlock; split_ifs <;> cases Int.natAbs _ <;>
          simp [shorten, centralTrivialSingleton]
      · simp [mellinLocal, hi, hc, centralTrivialSingleton]

private theorem tail_rk_rawMellin_diff (e : ℕ) :
    Tail (1 + shift e) (fun x => rk (rawMellin e x) 0 - rk (rawMellin e x) 1) := by
  have heq : (fun x => rk (rawMellin e x) 0 - rk (rawMellin e x) 1) =
      mellinPullback e centralTrivialSingleton := by
    funext x
    rw [mellinPullback, mellinRay, eval_add, eval_scale, eval_unit,
      rawMellin_eval_centralTrivialSingleton]
    simp [centralTrivialSingleton]
  rw [heq]
  exact tail_mellinPullback tail_centralTrivialSingleton e

private def oscShiftTest (i₀ c₀ : Fin 3) (off : ℤ) : Test
  | .block i c n => if i = i₀ ∧ c = c₀ then osc ((n : ℤ) + off) else 0
  | .defect => 0

private theorem oscSinTest_eq_oscShiftTest (i₀ c₀ : Fin 3) :
    oscSinTest i₀ c₀ = oscShiftTest i₀ c₀ 1 := by
  funext x; cases x <;> rfl

private theorem oscCosTest_eq_oscShiftTest (i₀ c₀ : Fin 3) :
    oscCosTest i₀ c₀ = oscShiftTest i₀ c₀ 2 := by
  funext x; cases x <;> rfl

private theorem progression_eval_oscShift_pos {e : ℕ} {w off : ℤ}
    (he : 1 ≤ e) (hw : 2 * ((e : ℤ) - 1) + 1 ≤ w) :
    (progression e w).eval (oscShiftTest 2 0 off) =
        (e : ℤ) * (-1 : ℤ) ^ (e - 1) * osc (w - 1 + off) ∧
      (progression e w).eval (oscShiftTest 0 0 off) = 0 := by
  have hwb : ∀ j ∈ Finset.range e,
      weightBlock (w + 4 * (j : ℤ) - 2 * ((e : ℤ) - 1)) =
        unit (.block 2 0 ((w + 4 * (j : ℤ) - 2 * ((e : ℤ) - 1)).toNat - 1)) := by
    intro j _
    unfold weightBlock
    rw [ite_eq_right (by omega : ¬ w + 4 * (j : ℤ) - 2 * ((e : ℤ) - 1) < 0)]
    rw [show (w + 4 * (j : ℤ) - 2 * ((e : ℤ) - 1)).natAbs =
      ((w + 4 * (j : ℤ) - 2 * ((e : ℤ) - 1)).toNat - 1) + 1 by omega]
    rfl
  refine ⟨?_, ?_⟩
  · rw [progression, eval_series_aux]
    have hrew : ∀ j ∈ Finset.range e,
        (weightBlock (w + 4 * (j : ℤ) - 2 * ((e : ℤ) - 1))).eval (oscShiftTest 2 0 off) =
          (-1 : ℤ) ^ (e - 1) * osc (w - 1 + off) := fun j hj => by
      rw [hwb j hj, eval_unit]
      simp only [oscShiftTest, and_self, ↓reduceIte]
      have harg : (((w + 4 * (j : ℤ) - 2 * ((e : ℤ) - 1)).toNat - 1 : ℕ) : ℤ) + off =
          ((w - 1 + off) - 2 * ((e - 1 : ℕ) : ℤ)) + 4 * (j : ℤ) := by omega
      rw [harg, osc_add_four_mul, osc_sub_two_mul]
    rw [Finset.sum_congr rfl hrew, Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
  · rw [progression, eval_series_aux]
    exact Finset.sum_eq_zero fun j hj => by rw [hwb j hj, eval_unit]; rfl

private theorem progression_eval_oscShift_neg {e : ℕ} {w off : ℤ}
    (he : 1 ≤ e) (hw : w ≤ -(2 * ((e : ℤ) - 1) + 1)) :
    (progression e w).eval (oscShiftTest 0 0 off) =
        (e : ℤ) * (-1 : ℤ) ^ (e - 1) * osc (-w - 1 + off) ∧
      (progression e w).eval (oscShiftTest 2 0 off) = 0 := by
  have hwb : ∀ j ∈ Finset.range e,
      weightBlock (w + 4 * (j : ℤ) - 2 * ((e : ℤ) - 1)) =
        unit (.block 0 0 ((-(w + 4 * (j : ℤ) - 2 * ((e : ℤ) - 1))).toNat - 1)) := by
    intro j hj
    rw [Finset.mem_range] at hj
    unfold weightBlock
    rw [ite_eq_left (by omega : w + 4 * (j : ℤ) - 2 * ((e : ℤ) - 1) < 0)]
    rw [show (w + 4 * (j : ℤ) - 2 * ((e : ℤ) - 1)).natAbs =
      ((-(w + 4 * (j : ℤ) - 2 * ((e : ℤ) - 1))).toNat - 1) + 1 by omega]
    rfl
  refine ⟨?_, ?_⟩
  · rw [progression, eval_series_aux]
    have hrew : ∀ j ∈ Finset.range e,
        (weightBlock (w + 4 * (j : ℤ) - 2 * ((e : ℤ) - 1))).eval (oscShiftTest 0 0 off) =
          (-1 : ℤ) ^ (e - 1) * osc (-w - 1 + off) := fun j hj => by
      have hj' := Finset.mem_range.mp hj
      rw [hwb j hj, eval_unit]
      simp only [oscShiftTest, and_self, ↓reduceIte]
      have harg : (((-(w + 4 * (j : ℤ) - 2 * ((e : ℤ) - 1))).toNat - 1 : ℕ) : ℤ) + off =
          ((-w - 1 + off) + 2 * ((e - 1 : ℕ) : ℤ)) - 4 * (j : ℤ) := by omega
      have h4 : osc (((-w - 1 + off) + 2 * ((e - 1 : ℕ) : ℤ)) - 4 * (j : ℤ)) =
          osc ((-w - 1 + off) + 2 * ((e - 1 : ℕ) : ℤ)) := by
        have h := osc_add_four_mul (((-w - 1 + off) + 2 * ((e - 1 : ℕ) : ℤ)) - 4 * (j : ℤ)) j
        rw [sub_add_cancel] at h
        exact h.symm
      rw [harg, h4, osc_add_two_mul]
    rw [Finset.sum_congr rfl hrew, Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
  · rw [progression, eval_series_aux]
    exact Finset.sum_eq_zero fun j hj => by rw [hwb j hj, eval_unit]; rfl

private theorem mellinLocal_eval_oscShift_endpoint (e : ℕ) (he : 1 ≤ e) (i₀ c₀ : Fin 3)
    (hi₀ : i₀ ≠ 1) (off : ℤ) :
    let fac : ℤ := if c₀ = 0 then (e : ℤ) * (-1 : ℤ) ^ (e - 1) else (e : ℤ)
    Tail (shift e)
      (fun x => (mellinLocal e x).eval (oscShiftTest i₀ c₀ off) -
        fac * oscShiftTest i₀ c₀ off x) := by
  intro fac
  apply tail_of_eq_zero_ge (shift e)
  intro i c n hn
  unfold shift at hn
  by_cases hi : i = 1
  · subst hi
    have h0 : (mellinLocal e (.block 1 c n)).eval (oscShiftTest i₀ c₀ off) = 0 := by
      simp only [mellinLocal, ↓reduceIte, tensor, eval_series_aux]
      exact Finset.sum_eq_zero fun j _ => by simp [oscShiftTest, hi₀.symm]
    simp [h0, oscShiftTest, hi₀.symm]
  · by_cases hc : c = 0
    · subst hc
      simp only [mellinLocal, hi, ↓reduceIte]
      by_cases hc₀ : c₀ = 0
      · subst hc₀
        have hfac : fac = (e : ℤ) * (-1 : ℤ) ^ (e - 1) := by simp [fac]
        rw [hfac]
        have hi_cases : i = 0 ∨ i = 2 := by fin_cases i <;> simp_all
        have hi0_cases : i₀ = 0 ∨ i₀ = 2 := by fin_cases i₀ <;> simp_all
        rcases hi_cases with rfl | rfl
        · simp only [↓reduceIte]
          have hneg := progression_eval_oscShift_neg (e := e) (w := -((n : ℤ) + 1)) (off := off)
            he (by omega)
          rcases hi0_cases with rfl | rfl
          · simp only [oscShiftTest, and_self, ↓reduceIte, hneg.1, neg_neg, add_sub_cancel_right,
              sub_self]
          · rw [hneg.2]; simp [oscShiftTest]
        · simp only [show (2 : Fin 3) ≠ 0 by decide, ↓reduceIte]
          have hpos := progression_eval_oscShift_pos (e := e) (w := (n : ℤ) + 1) (off := off)
            he (by omega)
          rcases hi0_cases with rfl | rfl
          · simp [oscShiftTest, hpos.2]
          · simp only [oscShiftTest, and_self, ↓reduceIte, hpos.1, add_sub_cancel_right, sub_self]
      · have hc₀' : (0 : Fin 3) ≠ c₀ := Ne.symm hc₀
        have h0 : ∀ w : ℤ, (progression e w).eval (oscShiftTest i₀ c₀ off) = 0 := fun w => by
          rw [progression, eval_series_aux]
          apply Finset.sum_eq_zero; intro j _; unfold weightBlock
          split_ifs <;> cases Int.natAbs _ <;> simp [shorten, oscShiftTest, hc₀']
        simp [h0, oscShiftTest, hc₀']
    · simp only [mellinLocal, hi, hc, ↓reduceIte, eval_scale, eval_unit]
      by_cases hray : i = i₀ ∧ c = c₀
      · rcases hray with ⟨rfl, rfl⟩
        have hfac : fac = (e : ℤ) := by simp [fac, hc]
        rw [hfac, sub_self]
      · simp [oscShiftTest, hray]

private theorem mellinLocal_eval_oscShift_center (e : ℕ) (c₀ : Fin 3) (off : ℤ) :
    let fac : ℤ := if e % 2 = 0 then 0 else (-1 : ℤ) ^ (e / 2)
    Tail (shift e)
      (fun x => (mellinLocal e x).eval (oscShiftTest 1 c₀ off) -
        fac * oscShiftTest 1 c₀ off x) := by
  intro fac
  apply tail_of_eq_zero_ge (shift e)
  intro i c n hn
  unfold shift at hn
  by_cases hi : i = 1
  · subst hi
    simp only [mellinLocal, ↓reduceIte]
    by_cases hpar : e % 2 = 0
    · set m : ℕ := e / 2
      have hem : e = 2 * m := by omega
      have hfac : fac = 0 := by simp [fac, hpar]
      rw [hfac, zero_mul, sub_zero]
      simp only [hpar, ↓reduceIte]
      by_cases hsc : flipSector c = c₀
      · rw [hsc, tensor, eval_series_aux]
        have hmin : min (if c = 0 then n else n + 1) e = e := by split_ifs <;> omega
        rw [hmin, hem]
        have hrew : ∀ j ∈ Finset.range (2 * m),
            (unit (.block 1 c₀ ((if c = 0 then n else n + 1) - 2 * m +
              (2 * m - (if c = 0 then n else n + 1)) + 2 * j +
              (if c₀ = 0 then 1 else 0)))).eval (oscShiftTest 1 c₀ off) =
              osc (((if c = 0 then (n : ℤ) else (n : ℤ) + 1) - ((2 * m : ℕ) : ℤ) +
                (if c₀ = 0 then 1 else 0) + off) + 2 * (j : ℤ)) := fun j _ => by
          simp only [eval_unit, oscShiftTest, and_self, ↓reduceIte]
          congr 1; split_ifs <;> omega
        rw [Finset.sum_congr rfl hrew]
        exact osc_symmetric_sum_even m _
      · rw [tensor, eval_series_aux]
        exact Finset.sum_eq_zero fun j _ => by simp [oscShiftTest, hsc]
    · set m : ℕ := e / 2
      have hem : e = 2 * m + 1 := by omega
      have hfac : fac = (-1 : ℤ) ^ m := by simp [fac, hpar, m]
      rw [hfac]
      simp only [hpar, ↓reduceIte]
      by_cases hc : c = c₀
      · subst hc
        rw [tensor, eval_series_aux]
        have hmin : min (if c = 0 then n else n + 1) e = e := by split_ifs <;> omega
        rw [hmin, hem]
        have hrew : ∀ j ∈ Finset.range (2 * m + 1),
            (unit (.block 1 c ((if c = 0 then n else n + 1) - (2 * m + 1) +
              (2 * m + 1 - (if c = 0 then n else n + 1)) + 2 * j +
              (if c = 0 then 1 else 0)))).eval (oscShiftTest 1 c off) =
              osc (((n : ℤ) + off) + 1 - ((2 * m + 1 : ℕ) : ℤ) + 2 * (j : ℤ)) := fun j _ => by
          simp only [eval_unit, oscShiftTest, and_self, ↓reduceIte]
          congr 1; split_ifs <;> omega
        rw [Finset.sum_congr rfl hrew, osc_symmetric_sum_odd m ((n : ℤ) + off)]
        simp [oscShiftTest]
      · rw [tensor, eval_series_aux]
        have h0 : ∑ j ∈ Finset.range (min (if c = 0 then n else n + 1) e),
            (unit (.block 1 c ((if c = 0 then n else n + 1) - e +
              (e - (if c = 0 then n else n + 1)) + 2 * j +
              (if c = 0 then 1 else 0)))).eval (oscShiftTest 1 c₀ off) = 0 :=
          Finset.sum_eq_zero fun j _ => by simp [oscShiftTest, hc]
        rw [h0]; simp [oscShiftTest, hc]
  · have h0 : (mellinLocal e (.block i c n)).eval (oscShiftTest 1 c₀ off) = 0 := by
      by_cases hc : c = 0
      · simp only [mellinLocal, hi, hc, ↓reduceIte, progression, eval_series_aux]
        apply Finset.sum_eq_zero; intro j _; unfold weightBlock
        split_ifs <;> cases Int.natAbs _ <;> simp [shorten, oscShiftTest]
      · simp [mellinLocal, hi, hc, oscShiftTest]
    simp [h0, oscShiftTest, hi]

private theorem mellinPullback_osc_tail (e : ℕ) (he : 1 ≤ e) (i₀ c₀ : Fin 3) :
    let fac : ℤ :=
      if i₀ = 1 then (if e % 2 = 0 then 0 else (-1 : ℤ) ^ (e / 2))
      else if c₀ = 0 then (e : ℤ) * (-1 : ℤ) ^ (e - 1)
      else (e : ℤ)
    Tail (1 + shift e) (fun x => mellinPullback e (oscSinTest i₀ c₀) x - fac * oscSinTest i₀ c₀ x) ∧
      Tail (1 + shift e)
        (fun x => mellinPullback e (oscCosTest i₀ c₀) x - fac * oscCosTest i₀ c₀ x) := by
  intro fac
  have hpar := tail_parabolic (b := 1 + shift e) (evenSign 0)
  have hrk := tail_rk_rawMellin_diff e
  have hloc : ∀ off : ℤ, Tail (shift e)
      (fun x => (mellinLocal e x).eval (oscShiftTest i₀ c₀ off) -
        fac * oscShiftTest i₀ c₀ off x) := fun off => by
    by_cases hi : i₀ = 1
    · subst hi; simpa only [fac, ↓reduceIte] using mellinLocal_eval_oscShift_center e c₀ off
    · simpa only [fac, hi, ↓reduceIte] using mellinLocal_eval_oscShift_endpoint e he i₀ c₀ hi off
  have hsplit : ∀ f : Test, ∀ x : Atom,
      mellinPullback e f x - fac * f x =
        ((mellinLocal e x).eval f - fac * f x) +
          parabolic (evenSign 0) x * (progression e 0).eval f +
          (rk (rawMellin e x) 0 - rk (rawMellin e x) 1) * f (.block 1 0 0) := fun f x => by
    simp only [mellinPullback, mellinRay, rawMellin, eval_add, eval_scale, eval_unit]; ring
  constructor
  · have h := (((hloc 1).mono (by omega : shift e ≤ 1 + shift e)).add
      (hpar.mul ((progression e 0).eval (oscShiftTest i₀ c₀ 1)))).add
      (hrk.mul (oscShiftTest i₀ c₀ 1 (.block 1 0 0)))
    rw [oscSinTest_eq_oscShiftTest]
    simpa only [← hsplit (oscShiftTest i₀ c₀ 1)] using h
  · have h := (((hloc 2).mono (by omega : shift e ≤ 1 + shift e)).add
      (hpar.mul ((progression e 0).eval (oscShiftTest i₀ c₀ 2)))).add
      (hrk.mul (oscShiftTest i₀ c₀ 2 (.block 1 0 0)))
    rw [oscCosTest_eq_oscShiftTest]
    simpa only [← hsplit (oscShiftTest i₀ c₀ 2)] using h

private theorem mellin_progression_mod_pow_two_descent
    {b e s e_odd k : ℕ} {z z_aff : Test} {i₀ c₀ : Fin 3} {α₁ α₂ c₁ c₂ : ℤ}
    (he : 1 ≤ e) (hdecomp : e = 2 ^ s * e_odd)
    (hz_aff_tail : Tail b z_aff)
    (hz_dec : ∀ x : Atom, z x = z_aff x + α₁ * oscSinTest i₀ c₀ x + α₂ * oscCosTest i₀ c₀ x)
    (hz20 : z (.block 2 0 0) = 0)
    (h1 : (2 : ℤ) ^ k ∣ α₁) (h2 : (2 : ℤ) ^ k ∣ α₂)
    (hprog_dvd : ∀ w : ℤ, (2 : ℤ) ^ (k + s) ∣ (progression e w).eval z - (w * c₂ - c₁)) :
    (2 : ℤ) ^ (k + s) ∣ c₁ ∧ (2 : ℤ) ^ (k + s) ∣ c₂ ∧
      (∀ n : ℕ, (2 : ℤ) ^ k ∣ z (.block 0 0 n)) ∧
      (∀ n : ℕ, (2 : ℤ) ^ k ∣ z (.block 2 0 n)) := by
  set K : ℤ := (2 : ℤ) ^ k
  set M : ℤ := (2 : ℤ) ^ (k + s)
  have hKM : K ∣ M := pow_dvd_pow (2 : ℤ) (Nat.le_add_right k s)
  have h2s_dvd_e : (2 : ℤ) ^ s ∣ (e : ℤ) := ⟨(e_odd : ℤ), by exact_mod_cast hdecomp⟩
  have hM_mul_K : ∀ u : ℤ, K ∣ u → M ∣ (e : ℤ) * u := fun u hu => by
    rcases h2s_dvd_e with ⟨q₁, hq₁⟩; rcases hu with ⟨q₂, hq₂⟩
    refine ⟨q₁ * q₂, ?_⟩; dsimp only [M, K] at *; rw [hq₁, hq₂, pow_add]; ring
  let a₀ : ℤ := z_aff (.block 2 0 (b + 1)) - z_aff (.block 2 0 b)
  let b₀ : ℤ := z_aff (.block 2 0 b) - a₀ * ((b : ℤ) + 1)
  have htail_aff : ∀ w : ℤ, ((b + 1 : ℕ) : ℤ) ≤ w →
      (weightBlock w).eval z_aff = a₀ * w + b₀ := by
    intro w hw
    have hwb : weightBlock w = unit (.block 2 0 (w.toNat - 1)) := by
      unfold weightBlock; rw [ite_eq_right (by omega : ¬ w < 0)]
      rw [show w.natAbs = (w.toNat - 1) + 1 by omega]; rfl
    set n : ℕ := w.toNat - (b + 1)
    rw [hwb, eval_unit, show w.toNat - 1 = b + n by omega, hz_aff_tail.expand 2 0 n]
    dsimp only [a₀, b₀]; rw [show w = (b : ℤ) + (n : ℤ) + 1 by omega]; ring
  have htail_prog : ∀ w : ℤ, ((b + 1 : ℕ) : ℤ) + 2 * ((e : ℤ) - 1) ≤ w →
      M ∣ (e : ℤ) * (a₀ * w + b₀) - (w * c₂ - c₁) := by
    intro w hw
    have haff_sum : (progression e w).eval z_aff = (e : ℤ) * (a₀ * w + b₀) := by
      rw [progression, eval_series_aux]
      have hrew : ∀ j ∈ Finset.range e,
          (weightBlock (w + 4 * (j : ℤ) - 2 * ((e : ℤ) - 1))).eval z_aff =
            (a₀ * w + b₀) + a₀ * (4 * (j : ℤ) - 2 * ((e : ℤ) - 1)) := fun j _ => by
        rw [htail_aff _ (by omega)]; ring
      rw [Finset.sum_congr rfl hrew, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum, sum_range_four_mul_sub_int_aux,
        mul_zero, add_zero]
    have hosc_dvd : M ∣ α₁ * (progression e w).eval (oscSinTest i₀ c₀) +
        α₂ * (progression e w).eval (oscCosTest i₀ c₀) := by
      by_cases h20 : i₀ = 2 ∧ c₀ = 0
      · rcases h20 with ⟨rfl, rfl⟩
        have hpos1 := (progression_eval_oscShift_pos (e := e) (w := w) (off := 1) he (by omega)).1
        have hpos2 := (progression_eval_oscShift_pos (e := e) (w := w) (off := 2) he (by omega)).1
        rw [oscSinTest_eq_oscShiftTest, oscCosTest_eq_oscShiftTest, hpos1, hpos2]
        have heq1 : α₁ * ((e : ℤ) * (-1 : ℤ) ^ (e - 1) * osc (w - 1 + 1)) =
            ((e : ℤ) * α₁) * ((-1 : ℤ) ^ (e - 1) * osc (w - 1 + 1)) := by ring
        have heq2 : α₂ * ((e : ℤ) * (-1 : ℤ) ^ (e - 1) * osc (w - 1 + 2)) =
            ((e : ℤ) * α₂) * ((-1 : ℤ) ^ (e - 1) * osc (w - 1 + 2)) := by ring
        rw [heq1, heq2]
        exact dvd_add (dvd_mul_of_dvd_left (hM_mul_K α₁ h1) _)
          (dvd_mul_of_dvd_left (hM_mul_K α₂ h2) _)
      · have h20' : ¬ ((2 : Fin 3) = i₀ ∧ (0 : Fin 3) = c₀) :=
          fun ⟨h1, h2⟩ => h20 ⟨h1.symm, h2.symm⟩
        have hwb' : ∀ j ∈ Finset.range e,
            weightBlock (w + 4 * (j : ℤ) - 2 * ((e : ℤ) - 1)) =
              unit (.block 2 0 ((w + 4 * (j : ℤ) - 2 * ((e : ℤ) - 1)).toNat - 1)) := fun j _ => by
          unfold weightBlock
          rw [ite_eq_right (by omega : ¬ w + 4 * (j : ℤ) - 2 * ((e : ℤ) - 1) < 0)]
          rw [show (w + 4 * (j : ℤ) - 2 * ((e : ℤ) - 1)).natAbs =
            ((w + 4 * (j : ℤ) - 2 * ((e : ℤ) - 1)).toNat - 1) + 1 by omega]; rfl
        have h01 : (progression e w).eval (oscSinTest i₀ c₀) = 0 := by
          rw [progression, eval_series_aux]
          exact Finset.sum_eq_zero fun j hj => by
            rw [hwb' j hj, eval_unit]; simp [oscSinTest, h20']
        have h02 : (progression e w).eval (oscCosTest i₀ c₀) = 0 := by
          rw [progression, eval_series_aux]
          exact Finset.sum_eq_zero fun j hj => by
            rw [hwb' j hj, eval_unit]; simp [oscCosTest, h20']
        rw [h01, h02]; simp
    have hpg := hprog_dvd w
    rw [eval_decomp _ hz_dec, haff_sum] at hpg
    have hsub := dvd_sub hpg hosc_dvd
    have hident :
        ((e : ℤ) * (a₀ * w + b₀) + α₁ * (progression e w).eval (oscSinTest i₀ c₀) +
            α₂ * (progression e w).eval (oscCosTest i₀ c₀) - (w * c₂ - c₁)) -
          (α₁ * (progression e w).eval (oscSinTest i₀ c₀) +
            α₂ * (progression e w).eval (oscCosTest i₀ c₀)) =
          (e : ℤ) * (a₀ * w + b₀) - (w * c₂ - c₁) := by ring
    rwa [hident] at hsub
  set w₀ : ℤ := ((b + 1 : ℕ) : ℤ) + 2 * ((e : ℤ) - 1)
  have hc₂_rel : M ∣ (e : ℤ) * a₀ - c₂ := by
    have hsub := dvd_sub (htail_prog (w₀ + 1) (by omega)) (htail_prog w₀ le_rfl)
    have hident :
        ((e : ℤ) * (a₀ * (w₀ + 1) + b₀) - ((w₀ + 1) * c₂ - c₁)) -
          ((e : ℤ) * (a₀ * w₀ + b₀) - (w₀ * c₂ - c₁)) = (e : ℤ) * a₀ - c₂ := by ring
    rwa [hident] at hsub
  have hc₁_rel : M ∣ (e : ℤ) * b₀ + c₁ := by
    have hsub := dvd_sub (htail_prog w₀ le_rfl) (dvd_mul_of_dvd_right hc₂_rel w₀)
    have hident :
        ((e : ℤ) * (a₀ * w₀ + b₀) - (w₀ * c₂ - c₁)) - w₀ * ((e : ℤ) * a₀ - c₂) =
          (e : ℤ) * b₀ + c₁ := by ring
    rwa [hident] at hsub
  let h : ℤ → ℤ := fun w => (weightBlock w).eval z - a₀ * w - b₀
  have hsum_h : ∀ w : ℤ, K ∣ ∑ j ∈ Finset.range e, h (w + 4 * (j : ℤ) - 2 * ((e : ℤ) - 1)) := by
    intro w
    have hrew : ∀ j ∈ Finset.range e,
        h (w + 4 * (j : ℤ) - 2 * ((e : ℤ) - 1)) =
          ((weightBlock (w + 4 * (j : ℤ) - 2 * ((e : ℤ) - 1))).eval z - a₀ * w - b₀) -
            a₀ * (4 * (j : ℤ) - 2 * ((e : ℤ) - 1)) := fun j _ => by dsimp only [h]; ring
    have htail0 : ∑ j ∈ Finset.range e, a₀ * (4 * (j : ℤ) - 2 * ((e : ℤ) - 1)) = 0 := by
      rw [← Finset.mul_sum, sum_range_four_mul_sub_int_aux, mul_zero]
    rw [Finset.sum_congr rfl hrew, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      Finset.sum_sub_distrib, htail0, sub_zero, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← eval_series_aux, ← progression]
    have hcomb := dvd_sub (dvd_sub (hprog_dvd w) (dvd_mul_of_dvd_right hc₂_rel w)) hc₁_rel
    have hident :
        ((progression e w).eval z - (w * c₂ - c₁)) - w * ((e : ℤ) * a₀ - c₂) -
          ((e : ℤ) * b₀ + c₁) =
        (progression e w).eval z - (e : ℤ) * (a₀ * w) - (e : ℤ) * b₀ := by ring
    rw [hident] at hcomb
    exact hKM.trans hcomb
  have htail_h : ∀ w : ℤ, ((b + 1 : ℕ) : ℤ) ≤ w → K ∣ h w := fun w hw => by
    dsimp only [h]; rw [eval_decomp _ hz_dec, htail_aff w hw]
    have heq : a₀ * w + b₀ + α₁ * (weightBlock w).eval (oscSinTest i₀ c₀) +
        α₂ * (weightBlock w).eval (oscCosTest i₀ c₀) - a₀ * w - b₀ =
        α₁ * (weightBlock w).eval (oscSinTest i₀ c₀) +
          α₂ * (weightBlock w).eval (oscCosTest i₀ c₀) := by ring
    rw [heq]; exact dvd_add (dvd_mul_of_dvd_left h1 _) (dvd_mul_of_dvd_left h2 _)
  obtain ⟨e', he'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : e ≠ 0)
  have hdown_h : ∀ n : ℕ, ∀ w : ℤ, ((b + 1 : ℕ) : ℤ) - 4 * (n : ℤ) ≤ w → K ∣ h w := by
    intro n
    induction n with
    | zero => intro w hw; exact htail_h w (by omega)
    | succ n ih =>
      intro w hw
      have h0 := hsum_h (w + 2 * ((e : ℤ) - 1))
      rw [he', Finset.sum_range_succ', ← he'] at h0
      have hrest : K ∣ ∑ j ∈ Finset.range e',
          h (w + 2 * ((e : ℤ) - 1) + 4 * ((j + 1 : ℕ) : ℤ) - 2 * ((e : ℤ) - 1)) :=
        dvd_sum_range_int fun j _ => ih _ (by push_cast; omega)
      have hbase : w + 2 * ((e : ℤ) - 1) + 4 * ((0 : ℕ) : ℤ) - 2 * ((e : ℤ) - 1) = w := by ring
      rw [hbase] at h0
      simpa only [add_sub_cancel_left] using dvd_sub h0 hrest
  have hall_h : ∀ w : ℤ, K ∣ h w := fun w => hdown_h (((b + 1 : ℕ) : ℤ) - w).toNat w (by omega)
  have hb₀_dvd : K ∣ b₀ := by
    have h0 := hall_h 0; dsimp only [h] at h0
    have hwb0 : weightBlock 0 = 0 := by unfold weightBlock; simp [shorten]
    rw [hwb0, eval_zero, mul_zero, sub_zero, zero_sub] at h0; exact dvd_neg.mp h0
  have ha₀_dvd : K ∣ a₀ := by
    have h1' := hall_h 1; dsimp only [h] at h1'
    have hwb1 : weightBlock 1 = unit (.block 2 0 0) := by unfold weightBlock; simp [shorten]
    rw [hwb1, eval_unit, hz20, mul_one, zero_sub] at h1'
    have hneg : K ∣ -a₀ := by simpa only [sub_add_cancel] using dvd_add h1' hb₀_dvd
    exact dvd_neg.mp hneg
  refine ⟨by simpa only [add_sub_cancel_left] using dvd_sub hc₁_rel (hM_mul_K b₀ hb₀_dvd),
    by simpa only [sub_sub_cancel] using dvd_sub (hM_mul_K a₀ ha₀_dvd) hc₂_rel, ?_, ?_⟩
  · intro n
    have hw := hall_h (-((n : ℤ) + 1)); dsimp only [h] at hw
    have hwb : weightBlock (-((n : ℤ) + 1)) = unit (.block 0 0 n) := by
      unfold weightBlock; rw [ite_eq_left (by omega : -((n : ℤ) + 1) < 0)]
      rw [show (-((n : ℤ) + 1)).natAbs = n + 1 by omega]; rfl
    rw [hwb, eval_unit] at hw
    have hcomb := dvd_add (dvd_add hw hb₀_dvd) (dvd_mul_of_dvd_left ha₀_dvd (-((n : ℤ) + 1)))
    simpa only [sub_add_cancel] using hcomb
  · intro n
    have hw := hall_h ((n : ℤ) + 1); dsimp only [h] at hw
    have hwb : weightBlock ((n : ℤ) + 1) = unit (.block 2 0 n) := by
      unfold weightBlock; rw [ite_eq_right (by omega : ¬ (n : ℤ) + 1 < 0)]
      rw [show ((n : ℤ) + 1).natAbs = n + 1 by omega]; rfl
    rw [hwb, eval_unit] at hw
    have hcomb := dvd_add (dvd_add hw hb₀_dvd) (dvd_mul_of_dvd_left ha₀_dvd ((n : ℤ) + 1))
    simpa only [sub_add_cancel] using hcomb

private theorem mellin_center_mod_pow_two_of_mellinLocal_dvd
    {b e s e_odd k : ℕ} {z z_aff : Test}
    (he : 1 ≤ e) (hdecomp : e = 2 ^ s * e_odd) (hodd : e_odd % 2 = 1)
    (hz_aff_tail : Tail b z_aff)
    (hz_center_eq : ∀ (c : Fin 3) (n : ℕ), z (.block 1 c n) = z_aff (.block 1 c n))
    (hz10 : z (.block 1 0 0) = 0)
    (hloc_dvd : ∀ (c : Fin 3) (n : ℕ), (2 : ℤ) ^ (k + s) ∣ (mellinLocal e (.block 1 c n)).eval z) :
    ∀ (c : Fin 3) (n : ℕ), (2 : ℤ) ^ k ∣ z (.block 1 c n) := by
  have hfl0 : flipSector 0 = 1 := rfl
  have hfl1 : flipSector 1 = 0 := rfl
  have hfl2 : flipSector 2 = 2 := rfl
  have hten0 : ∀ j : ℕ, 1 ≤ j → (2 : ℤ) ^ (k + s) ∣ (tensor 1 0 j e 1).eval z := fun j hj => by
    by_cases hpar : e % 2 = 0
    · have h0 := hloc_dvd 1 (j - 1)
      simp only [mellinLocal, ↓reduceIte, hpar, hfl1, show j - 1 + 1 = j by omega,
        show (1 : Fin 3) ≠ 0 by decide] at h0; exact h0
    · have h0 := hloc_dvd 0 j
      simp only [mellinLocal, ↓reduceIte, hpar] at h0; exact h0
  have hten1 : ∀ j : ℕ, 1 ≤ j → (2 : ℤ) ^ (k + s) ∣ (tensor 1 1 j e 0).eval z := fun j hj => by
    by_cases hpar : e % 2 = 0
    · have h0 := hloc_dvd 0 j
      simp only [mellinLocal, ↓reduceIte, hpar, hfl0, show (1 : Fin 3) ≠ 0 by decide] at h0
      exact h0
    · have h0 := hloc_dvd 1 (j - 1)
      simp only [mellinLocal, ↓reduceIte, hpar, show j - 1 + 1 = j by omega,
        show (1 : Fin 3) ≠ 0 by decide] at h0; exact h0
  have hten2 : ∀ j : ℕ, 1 ≤ j → (2 : ℤ) ^ (k + s) ∣ (tensor 1 2 j e 0).eval z := fun j hj => by
    have h0 := hloc_dvd 2 (j - 1)
    have hfs : (if e % 2 = 0 then flipSector 2 else 2) = 2 := by rw [hfl2, ite_self]
    simp only [mellinLocal, ↓reduceIte, hfs, show j - 1 + 1 = j by omega,
      show (2 : Fin 3) ≠ 0 by decide] at h0; exact h0
  have haff1 : ∀ c : Fin 3,
      (∃ N : ℕ, ∃ a' b' : ℤ, ∀ k' : ℤ, (N : ℤ) ≤ k' → rayOddExt z 1 c k' = a' * k' + b') ∧
      (∃ N : ℕ, ∃ a' b' : ℤ, ∀ k' : ℤ, (N : ℤ) ≤ k' →
        rayOddExtShift z 1 c k' = a' * k' + b') := fun c => by
    have heq1 : rayOddExt z 1 c = rayOddExt z_aff 1 c := funext fun k' => by
      unfold rayOddExt; split_ifs <;> simp [hz_center_eq]
    have heq2 : rayOddExtShift z 1 c = rayOddExtShift z_aff 1 c := funext fun k' => by
      unfold rayOddExtShift; split_ifs <;> simp [hz_center_eq]
    rw [heq1, heq2]
    exact ⟨rayOddExt_eventuallyAffine hz_aff_tail 1 c,
      rayOddExtShift_eventuallyAffine hz_aff_tail 1 c⟩
  intro c n
  have hc_cases : c = 0 ∨ c = 1 ∨ c = 2 := by fin_cases c <;> simp
  rcases hc_cases with rfl | rfl | rfl
  · cases n with
    | zero => rw [hz10]; exact dvd_zero _
    | succ m =>
      have hall0 := odd_eventuallyAffine_mod_pow_two_sum_eq_zero (u := rayOddExtShift z 1 0)
        (d := e) (s := s) (d_odd := e_odd) (t := k) he hdecomp hodd (rayOddExtShift_odd z 1 0)
        (haff1 0).2 (by
          intro j hj
          have hj_eq : j = ((j.toNat : ℕ) : ℤ) := (Int.toNat_of_nonneg (by omega)).symm
          rw [hj_eq, sum_rayOddExtShift_eq_tensor_eval]; exact hten0 j.toNat (by omega))
      have hm := hall0 ((m : ℤ) + 1); rwa [rayOddExtShift_pos] at hm
  · have hall0 := odd_eventuallyAffine_mod_pow_two_sum_eq_zero (u := rayOddExt z 1 1)
      (d := e) (s := s) (d_odd := e_odd) (t := k) he hdecomp hodd (rayOddExt_odd z 1 1)
      (haff1 1).1 (by
        intro j hj
        have hj_eq : j = ((j.toNat : ℕ) : ℤ) := (Int.toNat_of_nonneg (by omega)).symm
        rw [hj_eq, sum_rayOddExt_eq_tensor_eval]; exact hten1 j.toNat (by omega))
    have hn := hall0 ((n : ℤ) + 1); rwa [rayOddExt_pos] at hn
  · have hall0 := odd_eventuallyAffine_mod_pow_two_sum_eq_zero (u := rayOddExt z 1 2)
      (d := e) (s := s) (d_odd := e_odd) (t := k) he hdecomp hodd (rayOddExt_odd z 1 2)
      (haff1 2).1 (by
        intro j hj
        have hj_eq : j = ((j.toNat : ℕ) : ℤ) := (Int.toNat_of_nonneg (by omega)).symm
        rw [hj_eq, sum_rayOddExt_eq_tensor_eval]; exact hten2 j.toNat (by omega))
    have hn := hall0 ((n : ℤ) + 1); rwa [rayOddExt_pos] at hn

/-- Unified modulo-`2^(k + s)` preservation for `mellinPullback e` (`e = 2^s * e_odd ≥ 1`)
whenever the oscillatory ray lies at an endpoint (`i₀ ≠ 1`) or the amplitudes vanish
(`α₁ = α₂ = 0`): captures BOTH arbitrary `e ≥ 1` on endpoint rays AND odd `e` on affine / central
rays . -/
private theorem mellinPullback_endpoint_osc_mod_pow_two_preserved
    {b e s e_odd k : ℕ} {y y_aff : Test} {i₀ c₀ : Fin 3} {α₁ α₂ : ℤ} {r : MonodromyRecord}
    (he : 1 ≤ e) (hdecomp : e = 2 ^ s * e_odd) (hodd : e_odd % 2 = 1)
    (hi₀ : i₀ ≠ 1) (haff : Tail b y_aff)
    (hdec : ∀ x : Atom, y x = y_aff x + α₁ * oscSinTest i₀ c₀ x + α₂ * oscCosTest i₀ c₀ x)
    (h1 : (2 : ℤ) ^ k ∣ α₁) (h2 : (2 : ℤ) ^ k ∣ α₂)
    (br : Balanced r) (hnot : ¬ ((2 : ℤ) ^ k ∣ r.eval y)) :
    ∃ r' : MonodromyRecord, Balanced r' ∧
      ¬ ((2 : ℤ) ^ (k + s) ∣ r'.eval (mellinPullback e y)) := by
  by_contra hall
  push Not at hall
  apply hnot
  set K : ℤ := (2 : ℤ) ^ k
  set M : ℤ := (2 : ℤ) ^ (k + s)
  have he_cast : (e : ℤ) = (2 : ℤ) ^ s * (e_odd : ℤ) := by exact_mod_cast hdecomp
  let z : Test := balancedTest y
  let z_aff : Test := fun x =>
    y_aff x + (rankTest 0 x - rankTest 1 x) * y (.block 1 0 0) +
      (rankTest 0 x - rankTest 2 x) * y (.block 2 0 0)
  have hz_dec : ∀ x : Atom,
      z x = z_aff x + α₁ * oscSinTest i₀ c₀ x + α₂ * oscCosTest i₀ c₀ x := fun x => by
    dsimp only [z, z_aff, balancedTest]; rw [hdec x]; ring
  have hz10 : z (.block 1 0 0) = 0 := by unfold z balancedTest; simp [rankTest]
  have hz20 : z (.block 2 0 0) = 0 := by unfold z balancedTest; simp [rankTest]
  have hz_aff_tail : Tail b z_aff :=
    (haff.add (((tail_rank 0).sub (tail_rank 1)).mul _)).add
      (((tail_rank 0).sub (tail_rank 2)).mul _)
  have hraw_dvd : ∀ r' : MonodromyRecord, Balanced r' → M ∣ r'.eval (rawMellinPullback e z) := by
    intro r' br'
    rw [← mellinPullback_eq_rawMellinPullback_of_singleton_zero e hz10, eval_mellinPullback,
      eval_balancedTest_of_balanced (balanced_mellin r' br' e)]
    exact hall r' br'
  let py : Test := rawMellinPullback e z
  let c₁ : ℤ := py (.block 1 0 0)
  let c₂ : ℤ := py (.block 2 0 0)
  have hpy_dvd : ∀ x : Atom,
      M ∣ (rawMellin e x).eval z - (rankTest 1 x - rankTest 0 x) * c₁ -
        (rankTest 2 x - rankTest 0 x) * c₂ := fun x => by
    have h0 := dvd_balancedTest_of_balanced_dvd hraw_dvd x
    have hrew : balancedTest py x =
        (rawMellin e x).eval z - (rankTest 1 x - rankTest 0 x) * c₁ -
          (rankTest 2 x - rankTest 0 x) * c₂ := by
      dsimp only [balancedTest, c₁, c₂, py, rawMellinPullback]; ring
    rwa [hrew] at h0
  set P₀ : ℤ := (progression e 0).eval z
  have hP₀_c₁ : M ∣ P₀ + c₁ := by
    have h0 := hpy_dvd (.block 1 0 0)
    have hloc : mellinLocal e (.block 1 0 0) = 0 := by simp [mellinLocal, tensor, series]
    have hpar : parabolic (evenSign 0) (.block 1 0 0) = -1 := rfl
    have hr1 : rankTest 1 (.block 1 0 0) - rankTest 0 (.block 1 0 0) = 1 := by decide
    have hr2 : rankTest 2 (.block 1 0 0) - rankTest 0 (.block 1 0 0) = 0 := by decide
    rw [rawMellin, eval_add, eval_scale, hloc, eval_zero, zero_add, hpar, hr1, hr2] at h0
    have heq : (-1 : ℤ) * P₀ - 1 * c₁ - 0 * c₂ = -(P₀ + c₁) := by ring
    change M ∣ (-1 : ℤ) * P₀ - 1 * c₁ - 0 * c₂ at h0
    rw [heq] at h0; exact dvd_neg.mp h0
  have hprog_dvd : ∀ w : ℤ, M ∣ (progression e w).eval z - (w * c₂ - c₁) := by
    intro w
    rcases lt_trichotomy w 0 with hw | rfl | hw
    · set n : ℕ := (-w).toNat - 1
      have hw_eq : w = -((n : ℤ) + 1) := by omega
      have h0 := hpy_dvd (.block 0 0 n)
      have hloc : mellinLocal e (.block 0 0 n) = progression e (-((n : ℤ) + 1)) := by
        simp [mellinLocal]
      have hpar : parabolic (evenSign 0) (.block 0 0 n) = (n : ℤ) := by
        simp [parabolic, evenSign, rankTest, extra, heads]
      rw [rawMellin, eval_add, eval_scale, hloc, hpar] at h0
      have hrk : (rankTest 1 (.block 0 0 n) - rankTest 0 (.block 0 0 n)) * c₁ +
          (rankTest 2 (.block 0 0 n) - rankTest 0 (.block 0 0 n)) * c₂ =
            -((n : ℤ) + 1) * c₁ - ((n : ℤ) + 1) * c₂ := by simp [rankTest]; ring
      have hcomb := dvd_add h0 (dvd_mul_of_dvd_right hP₀_c₁ (-(n : ℤ)))
      rw [hw_eq]
      have hident :
          ((progression e (-((n : ℤ) + 1))).eval z + (n : ℤ) * P₀ -
              (rankTest 1 (.block 0 0 n) - rankTest 0 (.block 0 0 n)) * c₁ -
              (rankTest 2 (.block 0 0 n) - rankTest 0 (.block 0 0 n)) * c₂) +
            -(n : ℤ) * (P₀ + c₁) =
          (progression e (-((n : ℤ) + 1))).eval z - (-((n : ℤ) + 1) * c₂ - c₁) := by
        linarith [hrk]
      rwa [hident] at hcomb
    · simpa only [zero_mul, zero_sub, sub_neg_eq_add] using hP₀_c₁
    · set n : ℕ := w.toNat - 1
      have hw_eq : w = (n : ℤ) + 1 := by omega
      have h0 := hpy_dvd (.block 2 0 n)
      have hloc : mellinLocal e (.block 2 0 n) = progression e ((n : ℤ) + 1) := by
        simp [mellinLocal]
      have hpar : parabolic (evenSign 0) (.block 2 0 n) = -1 := by
        simp [parabolic, evenSign, rankTest, extra, heads]
      rw [rawMellin, eval_add, eval_scale, hloc, hpar] at h0
      have hrk1 : rankTest 1 (.block 2 0 n) - rankTest 0 (.block 2 0 n) = 0 := by simp [rankTest]
      have hrk2 : rankTest 2 (.block 2 0 n) - rankTest 0 (.block 2 0 n) = (n : ℤ) + 1 := by
        simp [rankTest]
      rw [hrk1, hrk2] at h0
      have hcomb := dvd_add h0 hP₀_c₁
      rw [hw_eq]
      have hident :
          ((progression e ((n : ℤ) + 1)).eval z + (-1 : ℤ) * P₀ - 0 * c₁ -
              ((n : ℤ) + 1) * c₂) + (P₀ + c₁) =
            (progression e ((n : ℤ) + 1)).eval z - (((n : ℤ) + 1) * c₂ - c₁) := by ring
      rwa [hident] at hcomb
  obtain ⟨hM_c₁, hM_c₂, hz_end0, hz_end2⟩ :=
    mellin_progression_mod_pow_two_descent he hdecomp hz_aff_tail hz_dec hz20 h1 h2 hprog_dvd
  have hM_P₀ : M ∣ P₀ := by simpa only [add_sub_cancel_right] using dvd_sub hP₀_c₁ hM_c₁
  have hloc_dvd : ∀ x : Atom, M ∣ (mellinLocal e x).eval z := fun x => by
    have h0 := hpy_dvd x
    rw [rawMellin, eval_add, eval_scale] at h0
    have hrest : M ∣ parabolic (evenSign 0) x * P₀ -
        (rankTest 1 x - rankTest 0 x) * c₁ - (rankTest 2 x - rankTest 0 x) * c₂ :=
      dvd_sub (dvd_sub (dvd_mul_of_dvd_right hM_P₀ _) (dvd_mul_of_dvd_right hM_c₁ _))
        (dvd_mul_of_dvd_right hM_c₂ _)
    have hsub := dvd_sub h0 hrest
    have hident :
        ((mellinLocal e x).eval z + parabolic (evenSign 0) x * P₀ -
            (rankTest 1 x - rankTest 0 x) * c₁ - (rankTest 2 x - rankTest 0 x) * c₂) -
          (parabolic (evenSign 0) x * P₀ - (rankTest 1 x - rankTest 0 x) * c₁ -
            (rankTest 2 x - rankTest 0 x) * c₂) = (mellinLocal e x).eval z := by ring
    rwa [hident] at hsub
  have hz_def : K ∣ z .defect := by
    have h0 : M ∣ (e : ℤ) * z .defect := hloc_dvd .defect
    rw [he_cast, mul_assoc] at h0
    exact pow_two_dvd_of_mul_odd hodd (pow_two_dvd_cancel_left h0)
  have hz_end_nz : ∀ (i c : Fin 3) (n : ℕ), i ≠ 1 → c ≠ 0 → K ∣ z (.block i c n) := by
    intro i c n hi hc
    have h0 := hloc_dvd (.block i c n)
    simp only [mellinLocal, hi, hc, ↓reduceIte, eval_scale, eval_unit] at h0
    rw [he_cast, mul_assoc] at h0
    exact pow_two_dvd_of_mul_odd hodd (pow_two_dvd_cancel_left h0)
  have hz_center := mellin_center_mod_pow_two_of_mellinLocal_dvd he hdecomp hodd hz_aff_tail
    (fun c n => by rw [hz_dec]; simp [oscSinTest, oscCosTest, hi₀.symm]) hz10
    (fun c n => hloc_dvd (.block 1 c n))
  have hz_all : ∀ x : Atom, K ∣ z x := by
    rintro (_ | ⟨i, c, n⟩)
    · exact hz_def
    · fin_cases i
      · fin_cases c
        · exact hz_end0 n
        · exact hz_end_nz 0 1 n (by decide) (by decide)
        · exact hz_end_nz 0 2 n (by decide) (by decide)
      · exact hz_center c n
      · fin_cases c
        · exact hz_end2 n
        · exact hz_end_nz 2 1 n (by decide) (by decide)
        · exact hz_end_nz 2 2 n (by decide) (by decide)
  have hrz := eval_dvd_of_atom_dvd hz_all r
  rwa [eval_balancedTest_of_balanced br y] at hrz

private theorem rayOddExtShift_oscCosTest (k : ℤ) :
    rayOddExtShift (oscCosTest 1 0) 1 0 k = -osc k := by
  rcases lt_trichotomy k 0 with hk | rfl | hk
  · have h1 : k ≠ 0 := by omega
    have h2 : ¬ (0 < k) := by omega
    simp only [rayOddExtShift, h1, h2, ↓reduceIte, oscCosTest, and_self]
    have hcast : ((-k).toNat : ℤ) + 2 = -k + 2 := by omega
    rw [hcast, osc_add_two, osc_neg, neg_neg]
  · simp [rayOddExtShift]
  · have h1 : k ≠ 0 := by omega
    simp only [rayOddExtShift, h1, hk, ↓reduceIte, oscCosTest, and_self]
    have hcast : (k.toNat : ℤ) + 2 = k + 2 := by omega
    rw [hcast, osc_add_two]

private theorem mellin_center_even_pure_sine {b m : ℕ} {z z_aff : Test} {c₀ : Fin 3}
    {α₁ α₂ : ℤ} (hm : 1 ≤ m) (hz_aff_tail : Tail b z_aff)
    (hz_dec : ∀ x : Atom, z x = z_aff x + α₁ * oscSinTest 1 c₀ x + α₂ * oscCosTest 1 c₀ x)
    (hz10 : z (.block 1 0 0) = 0)
    (hz_def : z .defect = 0)
    (hz_end_all : ∀ (i c : Fin 3) (n : ℕ), i ≠ 1 → z (.block i c n) = 0)
    (hcenter_zero : ∀ (c : Fin 3) (n : ℕ), (mellinLocal (2 * m) (.block 1 c n)).eval z = 0) :
    (∀ x : Atom, z x = α₂ * oscCosTest 1 0 x) ∨
      (∀ x : Atom, z x = α₁ * oscSinTest 1 c₀ x) := by
  have he_even : (2 * m) % 2 = 0 := by omega
  have hten0 : ∀ j : ℕ, 1 ≤ j → (tensor 1 0 j (2 * m) 1).eval z = 0 := fun j hj => by
    have h0 := hcenter_zero 1 (j - 1); have hfl1 : flipSector 1 = 0 := rfl
    simp only [mellinLocal, ↓reduceIte, he_even, hfl1, show j - 1 + 1 = j by omega,
      show (1 : Fin 3) ≠ 0 by decide] at h0; exact h0
  have hten1 : ∀ j : ℕ, 1 ≤ j → (tensor 1 1 j (2 * m) 0).eval z = 0 := fun j _ => by
    have h0 := hcenter_zero 0 j; have hfl0 : flipSector 0 = 1 := rfl
    simp only [mellinLocal, ↓reduceIte, he_even, hfl0, show (1 : Fin 3) ≠ 0 by decide] at h0
    exact h0
  have hten2 : ∀ j : ℕ, 1 ≤ j → (tensor 1 2 j (2 * m) 0).eval z = 0 := fun j hj => by
    have h0 := hcenter_zero 2 (j - 1); have hfl2 : flipSector 2 = 2 := rfl
    simp only [mellinLocal, ↓reduceIte, he_even, hfl2, show j - 1 + 1 = j by omega,
      show (2 : Fin 3) ≠ 0 by decide] at h0; exact h0
  have hother : ∀ (c : Fin 3) (n : ℕ), c ≠ c₀ → z (.block 1 c n) = 0 := by
    intro c n hc
    have heq : ∀ j, z (.block 1 c j) = z_aff (.block 1 c j) := fun j => by
      rw [hz_dec]; simp [oscSinTest, oscCosTest, hc]
    have hc_cases : c = 0 ∨ c = 1 ∨ c = 2 := by fin_cases c <;> simp
    rcases hc_cases with rfl | rfl | rfl
    · cases n with
      | zero => exact hz10
      | succ m' =>
        have hray : rayOddExtShift z 1 0 = rayOddExtShift z_aff 1 0 := funext fun t => by
          unfold rayOddExtShift; split_ifs <;> simp [heq]
        have hall0 := odd_eventuallyAffine_int_sum_eq_zero (u := rayOddExtShift z_aff 1 0)
          (d := 2 * m) (by omega) (rayOddExtShift_odd z_aff 1 0)
          (rayOddExtShift_eventuallyAffine hz_aff_tail 1 0) (by
            intro j hj
            have hj_eq : j = ((j.toNat : ℕ) : ℤ) := (Int.toNat_of_nonneg (by omega)).symm
            rw [hj_eq, ← hray, sum_rayOddExtShift_eq_tensor_eval]; exact hten0 j.toNat (by omega))
        have h' := hall0 ((m' : ℤ) + 1); rw [rayOddExtShift_pos, ← heq] at h'; exact h'
    · have hray : rayOddExt z 1 1 = rayOddExt z_aff 1 1 := funext fun t => by
        unfold rayOddExt; split_ifs <;> simp [heq]
      have hall0 := odd_eventuallyAffine_int_sum_eq_zero (u := rayOddExt z_aff 1 1)
        (d := 2 * m) (by omega) (rayOddExt_odd z_aff 1 1)
        (rayOddExt_eventuallyAffine hz_aff_tail 1 1) (by
          intro j hj
          have hj_eq : j = ((j.toNat : ℕ) : ℤ) := (Int.toNat_of_nonneg (by omega)).symm
          rw [hj_eq, ← hray, sum_rayOddExt_eq_tensor_eval]; exact hten1 j.toNat (by omega))
      have h' := hall0 ((n : ℤ) + 1); rw [rayOddExt_pos, ← heq] at h'; exact h'
    · have hray : rayOddExt z 1 2 = rayOddExt z_aff 1 2 := funext fun t => by
        unfold rayOddExt; split_ifs <;> simp [heq]
      have hall0 := odd_eventuallyAffine_int_sum_eq_zero (u := rayOddExt z_aff 1 2)
        (d := 2 * m) (by omega) (rayOddExt_odd z_aff 1 2)
        (rayOddExt_eventuallyAffine hz_aff_tail 1 2) (by
          intro j hj
          have hj_eq : j = ((j.toNat : ℕ) : ℤ) := (Int.toNat_of_nonneg (by omega)).symm
          rw [hj_eq, ← hray, sum_rayOddExt_eq_tensor_eval]; exact hten2 j.toNat (by omega))
      have h' := hall0 ((n : ℤ) + 1); rw [rayOddExt_pos, ← heq] at h'; exact h'
  by_cases hc₀ : c₀ = 0
  · subst hc₀
    left
    let z' : Test := fun x => z x - α₂ * oscCosTest 1 0 x
    have hz'_eq : ∀ x : Atom, z' x = z_aff x + α₁ * oscSinTest 1 0 x := fun x => by
      dsimp only [z']; rw [hz_dec x]; ring
    have hcos_van : ∀ j : ℕ, (tensor 1 0 j (2 * m) 1).eval (oscCosTest 1 0) = 0 := fun j => by
      rw [← sum_rayOddExtShift_eq_tensor_eval]
      simp_rw [rayOddExtShift_oscCosTest, Finset.sum_neg_distrib, neg_eq_zero]
      exact osc_symmetric_sum_even m _
    obtain ⟨N, a₀, b₀, haff_ray⟩ := rayOddExtShift_eventuallyAffine hz_aff_tail 1 0
    have haff_osc : ∀ j : ℤ, ((max N 1 : ℕ) : ℤ) ≤ j →
        rayOddExtShift z' 1 0 j = a₀ * j + b₀ + α₁ * osc (j + 1) := by
      intro j hj
      have hj_eq : j = ((j.toNat - 1 : ℕ) : ℤ) + 1 := by omega
      rw [hj_eq, rayOddExtShift_pos, hz'_eq, ← rayOddExtShift_pos z_aff 1 0, ← hj_eq,
        haff_ray j (by omega)]
      simp only [oscSinTest, and_self, ↓reduceIte]
      rw [show ((j.toNat - 1 + 1 : ℕ) : ℤ) + 1 = j + 1 by omega]
    have hall0 := (odd_osc_even_d_kernel hm (rayOddExtShift_odd z' 1 0)
      ⟨max N 1, a₀, b₀, haff_osc⟩ (by
        intro j hj
        have hj_eq : j = ((j.toNat : ℕ) : ℤ) := (Int.toNat_of_nonneg (by omega)).symm
        rw [hj_eq, sum_rayOddExtShift_eq_tensor_eval]; dsimp only [z']
        rw [eval_sub_scale, hten0 j.toNat (by omega), hcos_van j.toNat, mul_zero, sub_zero])).2
    rintro (_ | ⟨i, c, n⟩)
    · rw [hz_def]; simp [oscCosTest]
    · by_cases hi : i = 1
      · subst hi
        by_cases hc : c = 0
        · subst hc
          cases n with
          | zero => rw [hz10]; simp [oscCosTest]
          | succ m' =>
            have h0 := hall0 ((m' : ℤ) + 1)
            rw [rayOddExtShift_pos] at h0; dsimp only [z'] at h0; omega
        · rw [hother c n hc]; simp [oscCosTest, hc]
      · rw [hz_end_all i c n hi]; simp [oscCosTest, hi]
  · right
    let z' : Test := fun x => z x - α₁ * oscSinTest 1 c₀ x
    have hz'_eq : ∀ x : Atom, z' x = z_aff x + α₂ * oscCosTest 1 c₀ x := fun x => by
      dsimp only [z']; rw [hz_dec x]; ring
    have hten_c₀ : ∀ j : ℕ, 1 ≤ j → (tensor 1 c₀ j (2 * m) 0).eval z = 0 := by
      fin_cases c₀
      · exact absurd rfl hc₀
      · exact hten1
      · exact hten2
    obtain ⟨N, a₀, b₀, haff_ray⟩ := rayOddExt_eventuallyAffine hz_aff_tail 1 c₀
    have haff_osc : ∀ j : ℤ, ((max N 1 : ℕ) : ℤ) ≤ j →
        rayOddExt z' 1 c₀ j = a₀ * j + b₀ + α₂ * osc (j + 1) := by
      intro j hj
      have hj_eq : j = ((j.toNat - 1 : ℕ) : ℤ) + 1 := by omega
      rw [hj_eq, rayOddExt_pos, hz'_eq, ← rayOddExt_pos z_aff 1 c₀, ← hj_eq,
        haff_ray j (by omega)]
      simp only [oscCosTest, and_self, ↓reduceIte]
      rw [show ((j.toNat - 1 : ℕ) : ℤ) + 2 = j + 1 by omega]
    have hall0 := (odd_osc_even_d_kernel hm (rayOddExt_odd z' 1 c₀)
      ⟨max N 1, a₀, b₀, haff_osc⟩ (by
        intro j hj
        have hj_eq : j = ((j.toNat : ℕ) : ℤ) := (Int.toNat_of_nonneg (by omega)).symm
        rw [hj_eq, sum_rayOddExt_eq_tensor_eval]; dsimp only [z']
        rw [eval_sub_scale, hten_c₀ j.toNat (by omega),
          tensor_eval_oscSinTest_even 1 c₀ j.toNat m, mul_zero, sub_zero])).2
    rintro (_ | ⟨i, c, n⟩)
    · rw [hz_def]; simp [oscSinTest]
    · by_cases hi : i = 1
      · subst hi
        by_cases hc : c = c₀
        · subst hc
          have h0 := hall0 ((n : ℤ) + 1); rw [rayOddExt_pos] at h0; dsimp only [z'] at h0; omega
        · rw [hother c n hc]; simp [oscSinTest, hc]
      · rw [hz_end_all i c n hi]; simp [oscSinTest, hi]

private theorem mellinPullback_center_even_osc_nonvanishing {b m : ℕ} {y y_aff : Test}
    {c₀ : Fin 3} {α₁ α₂ : ℤ} {k : ℕ} {r : MonodromyRecord} (hm : 1 ≤ m) (haff : Tail b y_aff)
    (hdec : ∀ x : Atom, y x = y_aff x + α₁ * oscSinTest 1 c₀ x + α₂ * oscCosTest 1 c₀ x)
    (h1 : (2 : ℤ) ^ k ∣ α₁) (h2 : (2 : ℤ) ^ k ∣ α₂)
    (br : Balanced r) (hnot : ¬ ((2 : ℤ) ^ k ∣ r.eval y)) :
    ∃ r' : MonodromyRecord, Balanced r' ∧ r'.eval (mellinPullback (2 * m) y) ≠ 0 := by
  by_contra hall
  push Not at hall
  let e : ℕ := 2 * m
  have he : 1 ≤ e := by omega
  let z : Test := balancedTest y
  let z_aff : Test := fun x =>
    y_aff x + (rankTest 0 x - rankTest 1 x) * y (.block 1 0 0) +
      (rankTest 0 x - rankTest 2 x) * y (.block 2 0 0)
  have hz_dec : ∀ x : Atom,
      z x = z_aff x + α₁ * oscSinTest 1 c₀ x + α₂ * oscCosTest 1 c₀ x := fun x => by
    dsimp only [z, z_aff, balancedTest]; rw [hdec x]; ring
  have hz10 : z (.block 1 0 0) = 0 := by unfold z balancedTest; simp [rankTest]
  have hz20 : z (.block 2 0 0) = 0 := by unfold z balancedTest; simp [rankTest]
  have hz_aff_tail : Tail b z_aff :=
    (haff.add (((tail_rank 0).sub (tail_rank 1)).mul _)).add
      (((tail_rank 0).sub (tail_rank 2)).mul _)
  have hraw_van : ∀ r' : MonodromyRecord, Balanced r' → r'.eval (rawMellinPullback e z) = 0 := by
    intro r' br'
    rw [← mellinPullback_eq_rawMellinPullback_of_singleton_zero e hz10, eval_mellinPullback,
      eval_balancedTest_of_balanced (balanced_mellin r' br' e)]
    exact hall r' br'
  let py : Test := rawMellinPullback e z
  let c₁ : ℤ := py (.block 1 0 0)
  let c₂ : ℤ := py (.block 2 0 0)
  have hpy : ∀ x : Atom,
      (rawMellin e x).eval z =
        (rankTest 1 x - rankTest 0 x) * c₁ + (rankTest 2 x - rankTest 0 x) * c₂ :=
    eq_rankCorrection_of_balanced_eval_eq_zero hraw_van
  set P₀ : ℤ := (progression e 0).eval z
  have hP₀ : P₀ = -c₁ := by
    have h0 := hpy (.block 1 0 0)
    have hloc : mellinLocal e (.block 1 0 0) = 0 := by simp [mellinLocal, tensor, series]
    have hpar : parabolic (evenSign 0) (.block 1 0 0) = -1 := rfl
    rw [rawMellin, eval_add, eval_scale, hloc, eval_zero, zero_add, hpar] at h0
    have hrhs : (rankTest 1 (.block 1 0 0) - rankTest 0 (.block 1 0 0)) * c₁ +
        (rankTest 2 (.block 1 0 0) - rankTest 0 (.block 1 0 0)) * c₂ = c₁ := by simp [rankTest]
    rw [hrhs] at h0; change (-1 : ℤ) * P₀ = c₁ at h0; linarith
  have hdef : (e : ℤ) * z .defect = c₁ := by
    have h0 := hpy .defect
    have hpar : parabolic (evenSign 0) .defect = 1 := rfl
    rw [rawMellin, eval_add, eval_scale, hpar] at h0
    have hrhs : (rankTest 1 .defect - rankTest 0 .defect) * c₁ +
        (rankTest 2 .defect - rankTest 0 .defect) * c₂ = 0 := by simp [rankTest]
    rw [hrhs] at h0; change (e : ℤ) * z .defect + 1 * P₀ = 0 at h0; linarith
  have hz_end_aff : ∀ (i c : Fin 3) (n : ℕ), i ≠ 1 → z (.block i c n) = z_aff (.block i c n) := by
    intro i c n hi; rw [hz_dec]; simp [oscSinTest, oscCosTest, hi]
  have hprog_aff : ∀ w : ℤ, (progression e w).eval z_aff = w * c₂ - c₁ := by
    intro w
    have heq_p : (progression e w).eval z = (progression e w).eval z_aff := by
      rw [progression, eval_series_aux, eval_series_aux]
      refine Finset.sum_congr rfl fun j _ => ?_
      unfold weightBlock; split_ifs <;> cases Int.natAbs _ <;> simp [shorten, hz_end_aff]
    rw [← heq_p]
    rcases lt_trichotomy w 0 with hw | rfl | hw
    · set n : ℕ := (-w).toNat - 1
      have hw_eq : w = -((n : ℤ) + 1) := by omega
      have h0 := hpy (.block 0 0 n)
      have hpar : parabolic (evenSign 0) (.block 0 0 n) = (n : ℤ) := by
        simp [parabolic, evenSign, rankTest, extra, heads]
      rw [rawMellin, eval_add, eval_scale, hpar] at h0
      have hloc : mellinLocal e (.block 0 0 n) = progression e (-((n : ℤ) + 1)) := by
        simp [mellinLocal]
      have hrhs : (rankTest 1 (.block 0 0 n) - rankTest 0 (.block 0 0 n)) * c₁ +
          (rankTest 2 (.block 0 0 n) - rankTest 0 (.block 0 0 n)) * c₂ =
            -((n : ℤ) + 1) * c₁ - ((n : ℤ) + 1) * c₂ := by simp [rankTest]; ring
      rw [hloc, hrhs] at h0
      change (progression e (-((n : ℤ) + 1))).eval z + (n : ℤ) * P₀ = _ at h0
      rw [hP₀] at h0
      rw [hw_eq]
      linear_combination h0
    · rw [zero_mul, zero_sub]; exact hP₀
    · set n : ℕ := w.toNat - 1
      have hw_eq : w = (n : ℤ) + 1 := by omega
      have h0 := hpy (.block 2 0 n)
      have hpar : parabolic (evenSign 0) (.block 2 0 n) = -1 := by
        simp [parabolic, evenSign, rankTest, extra, heads]
      rw [rawMellin, eval_add, eval_scale, hpar] at h0
      have hloc : mellinLocal e (.block 2 0 n) = progression e ((n : ℤ) + 1) := by
        simp [mellinLocal]
      have hrhs : (rankTest 1 (.block 2 0 n) - rankTest 0 (.block 2 0 n)) * c₁ +
          (rankTest 2 (.block 2 0 n) - rankTest 0 (.block 2 0 n)) * c₂ =
            ((n : ℤ) + 1) * c₂ := by simp [rankTest]
      rw [hloc, hrhs] at h0
      change (progression e ((n : ℤ) + 1)).eval z + (-1 : ℤ) * P₀ = _ at h0
      rw [hw_eq]; linarith
  have hz_aff20 : z_aff (.block 2 0 0) = 0 := by rw [← hz_end_aff 2 0 0 (by decide)]; exact hz20
  obtain ⟨hc₁, hc₂, hz_end0_aff, hz_end2_aff⟩ :=
    mellin_progression_linear_descent he hz_aff_tail hz_aff20 hprog_aff
  have hP₀0 : P₀ = 0 := by rw [hP₀, hc₁]; rfl
  have hz_def : z .defect = 0 := by
    rw [hc₁] at hdef; exact (mul_eq_zero.mp hdef).resolve_left (by omega : (e : ℤ) ≠ 0)
  have hz_end_all : ∀ (i c : Fin 3) (n : ℕ), i ≠ 1 → z (.block i c n) = 0 := by
    intro i c n hi
    by_cases hc : c = 0
    · subst hc; rw [hz_end_aff i 0 n hi]
      fin_cases i
      · exact hz_end0_aff n
      · exact absurd rfl hi
      · exact hz_end2_aff n
    · have h0 := hpy (.block i c n)
      simp only [rawMellin, eval_add, eval_scale, mellinLocal, hi, hc, ↓reduceIte, eval_unit,
        hc₁, hc₂, mul_zero, add_zero] at h0
      change (e : ℤ) * z (.block i c n) + parabolic (evenSign 0) (.block i c n) * P₀ = 0 at h0
      rw [hP₀0, mul_zero, add_zero] at h0
      exact (mul_eq_zero.mp h0).resolve_left (by omega : (e : ℤ) ≠ 0)
  have hcenter_zero : ∀ (c : Fin 3) (n : ℕ), (mellinLocal (2 * m) (.block 1 c n)).eval z = 0 := by
    intro c n
    have h0 := hpy (.block 1 c n)
    simp only [rawMellin, eval_add, eval_scale, hc₁, hc₂, mul_zero, add_zero] at h0
    change (mellinLocal e (.block 1 c n)).eval z +
      parabolic (evenSign 0) (.block 1 c n) * P₀ = 0 at h0
    rw [hP₀0, mul_zero, add_zero] at h0; exact h0
  rcases mellin_center_even_pure_sine hm hz_aff_tail hz_dec hz10 hz_def hz_end_all hcenter_zero with
    hz_all | hz_all
  · have hry : r.eval y = α₂ * r.eval (oscCosTest 1 0) := by
      rw [← eval_balancedTest_of_balanced br y]; change r.eval z = _
      rw [show z = fun x => α₂ * oscCosTest 1 0 x + 0 * extra x from
        funext fun x => by rw [hz_all x]; ring]
      simpa using r.linear (oscCosTest 1 0) extra α₂ 0
    apply hnot; rw [hry]; exact dvd_mul_of_dvd_left h2 _
  · have hry : r.eval y = α₁ * r.eval (oscSinTest 1 c₀) := by
      rw [← eval_balancedTest_of_balanced br y]; change r.eval z = _
      rw [show z = fun x => α₁ * oscSinTest 1 c₀ x + 0 * extra x from
        funext fun x => by rw [hz_all x]; ring]
      simpa using r.linear (oscSinTest 1 c₀) extra α₁ 0
    apply hnot; rw [hry]; exact dvd_mul_of_dvd_left h1 _

/-- **Lemma A.6 (`lem:pull`, Mellin pullback of oscillatory or affine tests):** for every `e ≥ 1`, `mellinPullback e` maps
`OscillatoryOrAffineTail b y` to `OscillatoryOrAffineTail (b + 1 + shift e) (mellinPullback e y)`.
On endpoint rays the oscillation acquires `±e` and keeps a strict 2-adic valuation gap (exponent
`k + v₂(e)`); on central rays odd `e` flips the amplitudes by `(-1)^((e-1)/2)` preserving the gap,
while even `e` kills the oscillation without vanishing. -/
theorem oscillatoryOrAffineTail_mellinPullback {b e : ℕ} {y : Test} (he : 1 ≤ e)
    (hy : OscillatoryOrAffineTail b y) :
    OscillatoryOrAffineTail (b + 1 + shift e) (mellinPullback e y) := by
  rcases hy with ⟨ht, r, br, hne⟩ | ⟨y_aff, i₀, c₀, α₁, α₂, k, r, haff, hdec, h1, h2, br, hnot⟩
  · exact Or.inl ⟨(tail_mellinPullback ht e).mono (by omega),
      mellinPullback_nonvanishing he ht br hne⟩
  · let fac : ℤ :=
      if i₀ = 1 then (if e % 2 = 0 then 0 else (-1 : ℤ) ^ (e / 2))
      else if c₀ = 0 then (e : ℤ) * (-1 : ℤ) ^ (e - 1)
      else (e : ℤ)
    have hosc := mellinPullback_osc_tail e he i₀ c₀
    let errS : Test := fun x => mellinPullback e (oscSinTest i₀ c₀) x - fac * oscSinTest i₀ c₀ x
    let errC : Test := fun x => mellinPullback e (oscCosTest i₀ c₀) x - fac * oscCosTest i₀ c₀ x
    have herr_tail : Tail (b + 1 + shift e)
        (fun x => mellinPullback e y_aff x + α₁ * errS x + α₂ * errC x) := by
      have h0 := (tail_mellinPullback haff e).mono (by omega : b + shift e ≤ b + 1 + shift e)
      have hS := (hosc.1.mono (by omega : 1 + shift e ≤ b + 1 + shift e)).mul α₁
      have hC := (hosc.2.mono (by omega : 1 + shift e ≤ b + 1 + shift e)).mul α₂
      have hS' : Tail (b + 1 + shift e) (fun x => α₁ * errS x) := by
        simpa only [mul_comm _ α₁] using hS
      have hC' : Tail (b + 1 + shift e) (fun x => α₂ * errC x) := by
        simpa only [mul_comm _ α₂] using hC
      exact (h0.add hS').add hC'
    have hpy_dec : ∀ x : Atom,
        mellinPullback e y x =
          (mellinPullback e y_aff x + α₁ * errS x + α₂ * errC x) +
            (fac * α₁) * oscSinTest i₀ c₀ x + (fac * α₂) * oscCosTest i₀ c₀ x := fun x => by
      change (mellinRay e x).eval y = _
      rw [eval_decomp _ hdec]
      dsimp only [errS, errC, mellinPullback]
      ring
    by_cases hi₀ : i₀ = 1
    · subst hi₀
      by_cases hpar : e % 2 = 0
      · set m : ℕ := e / 2
        have hem : e = 2 * m := by omega
        have hfac0 : fac = 0 := by simp [fac, hpar]
        have htail_py : Tail (b + 1 + shift e) (mellinPullback e y) := by
          have hfun : mellinPullback e y =
              fun x => mellinPullback e y_aff x + α₁ * errS x + α₂ * errC x := funext fun x => by
            rw [hpy_dec x, hfac0]; ring
          rw [hfun]; exact herr_tail
        refine Or.inl ⟨htail_py, ?_⟩
        rw [hem]
        exact mellinPullback_center_even_osc_nonvanishing (by omega : 1 ≤ m) haff hdec h1 h2 br hnot
      · have hodd_e : e % 2 = 1 := by omega
        have hnot_aff : ¬ ((2 : ℤ) ^ k ∣ r.eval y_aff) := by
          intro hdvd
          apply hnot
          rw [eval_decomp r hdec]
          exact dvd_add (dvd_add hdvd (dvd_mul_of_dvd_left h1 _)) (dvd_mul_of_dvd_left h2 _)
        obtain ⟨r', br', hnot_aff'⟩ :=
          mellinPullback_endpoint_osc_mod_pow_two_preserved (s := 0) (e_odd := e) (i₀ := 0)
            (c₀ := 0) (α₁ := 0) (α₂ := 0) he (by simp) hodd_e (by decide) haff
            (fun x => by simp) (dvd_zero _) (dvd_zero _) br hnot_aff
        have hnot' : ¬ ((2 : ℤ) ^ k ∣ r'.eval (mellinPullback e y)) := by
          intro hdvd
          apply hnot_aff'
          have hpy : r'.eval (mellinPullback e y) =
              r'.eval (mellinPullback e y_aff) +
                α₁ * (opMellin r' e).eval (oscSinTest 1 c₀) +
                α₂ * (opMellin r' e).eval (oscCosTest 1 c₀) := by
            rw [eval_mellinPullback, eval_decomp _ hdec, eval_mellinPullback]
          rw [hpy] at hdvd
          have hsub := dvd_sub hdvd
            (dvd_add (dvd_mul_of_dvd_left h1 ((opMellin r' e).eval (oscSinTest 1 c₀)))
              (dvd_mul_of_dvd_left h2 ((opMellin r' e).eval (oscCosTest 1 c₀))))
          simpa only [Nat.add_zero, add_assoc, add_sub_cancel_right] using hsub
        exact Or.inr ⟨_, 1, c₀, fac * α₁, fac * α₂, k, r', herr_tail, hpy_dec,
          dvd_mul_of_dvd_right h1 _, dvd_mul_of_dvd_right h2 _, br', hnot'⟩
    · obtain ⟨s, e_odd, hdecomp, hodd_e⟩ := exists_pow_two_mul_odd e he
      obtain ⟨r', br', hnot'⟩ :=
        mellinPullback_endpoint_osc_mod_pow_two_preserved he hdecomp hodd_e hi₀ haff hdec h1 h2 br
          hnot
      have he_dvd_fac : (e : ℤ) ∣ fac := by
        dsimp only [fac]; simp only [hi₀, ↓reduceIte]
        split_ifs
        · exact dvd_mul_right _ _
        · exact dvd_refl _
      have h2s_dvd_fac : (2 : ℤ) ^ s ∣ fac :=
        dvd_trans ⟨(e_odd : ℤ), by exact_mod_cast hdecomp⟩ he_dvd_fac
      have hfac_dvd : ∀ u : ℤ, (2 : ℤ) ^ k ∣ u → (2 : ℤ) ^ (k + s) ∣ fac * u := fun u hu => by
        rcases h2s_dvd_fac with ⟨q₁, hq₁⟩
        rcases hu with ⟨q₂, hq₂⟩
        refine ⟨q₁ * q₂, ?_⟩
        rw [hq₁, hq₂, pow_add]; ring
      exact Or.inr ⟨_, i₀, c₀, fac * α₁, fac * α₂, k + s, r', herr_tail, hpy_dec,
        hfac_dvd α₁ h1, hfac_dvd α₂ h2, br', hnot'⟩

/-- **Full `lem:pull` Mellin pullback nonvanishing for oscillatory or affine tests
:** pulling any `OscillatoryOrAffineTail b y` test back across
`opMellin · e` (`e ≥ 1`) preserves `OscillatoryOrAffineTail (b + 1 + shift e)` and hence
nonvanishing on the balanced lattice. -/
theorem mellinPullback_nonvanishing_oscOrAffine {b e : ℕ} {y : Test} (he : 1 ≤ e)
    (hy : OscillatoryOrAffineTail b y) :
    OscillatoryOrAffineTail (b + 1 + shift e) (mellinPullback e y) ∧
      ∃ r' : MonodromyRecord, Balanced r' ∧ r'.eval (mellinPullback e y) ≠ 0 := by
  have h := oscillatoryOrAffineTail_mellinPullback he hy
  exact ⟨h, h.exists_balanced_ne_zero⟩

/-- **Full mixed-path `lem:pull` pullback preservation :**
pulling any `OscillatoryOrAffineTail b y` test (eventually affine OR period-four oscillatory with
positive 2-adic valuation gap) back across ANY admissible mixed `OpenPath` preserves
`OscillatoryOrAffineTail` with explicit `O(L)` cutoff `b + 2 * wordComplexity w`. -/
theorem pullbackOpenPath_oscOrAffine {b : ℕ} {y : Test} (hy : OscillatoryOrAffineTail b y)
    {prev : Option Bool} {gap : List DetLetter} {w : OpenPath} (hw : AdmissibleFrom prev gap w) :
    OscillatoryOrAffineTail (b + 2 * wordComplexity w) (pullbackOpenPath w y) := by
  have hdeg := valid_degrees_of_admissibleFrom hw
  clear hw
  revert hdeg
  induction w generalizing b y with
  | nil => intro _; simpa [pullbackOpenPath, wordComplexity] using hy
  | cons s w ih =>
    intro hdeg
    have hdeg_w :
        (∀ d, OpenLetter.ordinary d ∈ w → 2 ≤ d) ∧
        (∀ a b, OpenLetter.mellin a b ∈ w → 0 < a + b) :=
      ⟨fun d hd => hdeg.1 d (List.mem_cons_of_mem s hd),
       fun a b hab => hdeg.2 a b (List.mem_cons_of_mem s hab)⟩
    have hw_osc := ih hy hdeg_w
    rw [pullbackOpenPath]
    have hcomp : b + 2 * wordComplexity (s :: w) = b + 2 * wordComplexity w + 2 * s.complexity := by
      simp only [wordComplexity_cons]; omega
    rw [hcomp]
    cases s with
    | det l =>
      cases l with
      | mask b₀ b₁ =>
        exact (oscillatoryOrAffineTail_maskPullback hw_osc b₀ b₁).mono
          (by simp [OpenLetter.complexity])
      | perm π =>
        exact (oscillatoryOrAffineTail_permPullback hw_osc π).mono
          (by simp [OpenLetter.complexity])
      | confStep =>
        exact (oscillatoryOrAffineTail_conferenceStepPullback hw_osc 0).mono
          (by simp [OpenLetter.complexity])
    | ordinary d =>
      have hd : 2 ≤ d := hdeg.1 d List.mem_cons_self
      exact (oscillatoryOrAffineTail_ordinaryPullback (by omega) hw_osc).mono
        (by simp only [OpenLetter.complexity]; omega)
    | mellin a b' =>
      simp only [pullbackOpenLetter, OpenLetter.complexity]
      by_cases ha : 0 < a <;> by_cases hb : 0 < b'
      · simp only [ha, hb, ↓reduceIte]
        have h1 := oscillatoryOrAffineTail_maskPullback hw_osc true false
        have h2 := oscillatoryOrAffineTail_mellinPullback (by omega : 1 ≤ b' + 1) h1
        have h3 := oscillatoryOrAffineTail_maskPullback h2 true false
        have h4 := oscillatoryOrAffineTail_mellinPullback (by omega : 1 ≤ a + 1) h3
        exact h4.mono (by unfold shift; omega)
      · simp only [ha, hb, ↓reduceIte]
        exact (oscillatoryOrAffineTail_mellinPullback (by omega : 1 ≤ a + 1) hw_osc).mono
          (by unfold shift; omega)
      · simp only [ha, hb, ↓reduceIte]
        have h1 := oscillatoryOrAffineTail_maskPullback hw_osc true false
        have h2 := oscillatoryOrAffineTail_mellinPullback (by omega : 1 ≤ b' + 1) h1
        have h3 := oscillatoryOrAffineTail_maskPullback h2 true false
        exact h3.mono (by unfold shift; omega)
      · simp only [ha, hb, ↓reduceIte, add_zero, mul_zero]; exact hw_osc

/-- **Full mixed-path `lem:pull` nonvanishing :**
every eventually affine OR period-four oscillatory test with positive 2-adic valuation gap remains
nonzero on the balanced lattice after pulling back across ANY admissible mixed `OpenPath`, with
explicit `O(L)` cutoff `b + 2 * wordComplexity w`. -/
theorem pullbackOpenPath_nonvanishing_oscOrAffine {b : ℕ} {y : Test}
    (hy : OscillatoryOrAffineTail b y)
    {prev : Option Bool} {gap : List DetLetter} {w : OpenPath} (hw : AdmissibleFrom prev gap w) :
    OscillatoryOrAffineTail (b + 2 * wordComplexity w) (pullbackOpenPath w y) ∧
      ∃ r₀ : MonodromyRecord, Balanced r₀ ∧ r₀.eval (pullbackOpenPath w y) ≠ 0 := by
  have h := pullbackOpenPath_oscOrAffine hy hw
  exact ⟨h, h.exists_balanced_ne_zero⟩

/-- Concrete witness demonstrating that `OscillatoryOrAffineTail` strictly extends `Tail`:
`y(x) = extra(x) + 2 * oscSinTest 1 0 x` is NOT eventually affine (`¬ Tail b y` for every `b`),
yet satisfies `OscillatoryOrAffineTail 0 y` and therefore survives pullback across EVERY
admissible mixed `OpenPath`. -/
theorem exists_nonaffine_oscillatory_pullback_nonvanishing
    {prev : Option Bool} {gap : List DetLetter} {w : OpenPath} (hw : AdmissibleFrom prev gap w) :
    let y : Test := fun x => extra x + 2 * oscSinTest 1 0 x
    (∀ b : ℕ, ¬ Tail b y) ∧
      OscillatoryOrAffineTail (2 * wordComplexity w) (pullbackOpenPath w y) ∧
      ∃ r₀ : MonodromyRecord, Balanced r₀ ∧ r₀.eval (pullbackOpenPath w y) ≠ 0 := by
  intro y
  have hnot_tail : ∀ b : ℕ, ¬ Tail b y := by
    intro b ht
    have hfl := ht 1 0 (4 * b + 1) (by omega)
    dsimp only [Flat, y, extra, oscSinTest] at hfl
    have h0 : osc (((4 * b + 1 : ℕ) : ℤ) + 1) = 0 := by
      rw [show ((4 * b + 1 : ℕ) : ℤ) + 1 = 2 + 4 * (b : ℤ) by push_cast; ring, osc_add_four_mul]
      rfl
    have h1 : osc (((4 * b + 1 + 1 : ℕ) : ℤ) + 1) = -1 := by
      rw [show ((4 * b + 1 + 1 : ℕ) : ℤ) + 1 = 3 + 4 * (b : ℤ) by push_cast; ring,
        osc_add_four_mul]
      rfl
    have h2 : osc (((4 * b + 1 + 2 : ℕ) : ℤ) + 1) = 0 := by
      rw [show ((4 * b + 1 + 2 : ℕ) : ℤ) + 1 = 0 + 4 * ((b + 1 : ℕ) : ℤ) by push_cast; ring,
        osc_add_four_mul]
      rfl
    simp only [and_self, ↓reduceIte, zero_add] at hfl
    rw [h0, h1, h2] at hfl
    omega
  have hosc : OscillatoryOrAffineTail 0 y := by
    refine Or.inr ⟨extra, 1, 0, 2, 0, 1, unit .defect, tail_extra,
      fun x => by simp [y], dvd_refl _, dvd_zero _,
      (fun i => by fin_cases i <;> rfl), ?_⟩
    change ¬ ((2 : ℤ) ^ 1 ∣ 1 + 2 * 0)
    norm_num
  have hres := pullbackOpenPath_nonvanishing_oscOrAffine hosc hw
  rw [zero_add] at hres
  exact ⟨hnot_tail, hres⟩

/-! ### Part 3C: `(2, 2)` preparation, witness, `ℓ = 2` parity invariant, and `(3, 2)`
gap-transported descent (Addressing !) -/

/-- ordinary cofactor witness (`E = 2`, marks `+(1, 3), +(2, 2), -(1, 3)`). -/
def review28CounterexampleV : MonodromyRecord :=
  unit .defect + (unit .defect + (unit (.block 0 0 0) + (unit (.block 0 0 2) +
    (unit (.block 1 0 1) + (unit (.block 1 0 1) + (unit (.block 2 1 0) +
      (unit (.block 2 1 2) + 0)))))))

/-- Mellin cofactor witness (`E = 2`, marks `+(2), -(1, 1), +(2)`). -/
def review28CounterexampleS : MonodromyRecord :=
  unit .defect + (unit .defect + (unit (.block 0 0 1) + (unit (.block 1 1 0) +
    (unit (.block 1 1 0) + (unit (.block 2 0 1) + 0)))))

theorem cofactor_review28CounterexampleV : Cofactor review28CounterexampleV := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact .cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons _ .zero)))))))
  · intro i; fin_cases i <;> decide
  · decide
  · intro j
    by_cases hj : j < 10
    · interval_cases j <;> decide
    · rw [eval_physTest_eq_zero_of_ge_ten _ (by omega)]

theorem cofactor_review28CounterexampleS : Cofactor review28CounterexampleS := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact .cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons _ .zero)))))
  · intro i; fin_cases i <;> decide
  · decide
  · intro j
    by_cases hj : j < 10
    · interval_cases j <;> decide
    · rw [eval_physTest_eq_zero_of_ge_ten _ (by omega)]

private theorem weightBlock_neg_four : weightBlock (-4) = unit (.block 0 0 3) := by
  unfold weightBlock; rw [ite_eq_left (by decide)]; rfl

private theorem weightBlock_neg_two : weightBlock (-2) = unit (.block 0 0 1) := by
  unfold weightBlock; rw [ite_eq_left (by decide)]; rfl

private theorem weightBlock_zero_eq : weightBlock 0 = 0 := by
  unfold weightBlock; rw [ite_eq_right (by decide)]; rfl

private theorem weightBlock_two : weightBlock 2 = unit (.block 2 0 1) := by
  unfold weightBlock; rw [ite_eq_right (by decide)]; rfl

private theorem weightBlock_four : weightBlock 4 = unit (.block 2 0 3) := by
  unfold weightBlock; rw [ite_eq_right (by decide)]; rfl

private theorem progression_two_zero_eval (y : Test) :
    (progression 2 0).eval y = y (.block 0 0 1) + y (.block 2 0 1) := by
  rw [progression, series, series, series, eval_add, eval_add, eval_zero, zero_add]
  rw [show (0 : ℤ) + 4 * ((0 : ℕ) : ℤ) - 2 * ((2 : ℕ) - 1) = -2 by decide,
    show (0 : ℤ) + 4 * ((1 : ℕ) : ℤ) - 2 * ((2 : ℕ) - 1) = 2 by decide,
    weightBlock_neg_two, weightBlock_two, eval_unit, eval_unit]

private theorem progression_two_neg_two_eval (y : Test) :
    (progression 2 (-2)).eval y = y (.block 0 0 3) := by
  rw [progression, series, series, series, eval_add, eval_add, eval_zero, zero_add]
  rw [show (-2 : ℤ) + 4 * ((0 : ℕ) : ℤ) - 2 * ((2 : ℕ) - 1) = -4 by decide,
    show (-2 : ℤ) + 4 * ((1 : ℕ) : ℤ) - 2 * ((2 : ℕ) - 1) = 0 by decide,
    weightBlock_neg_four, weightBlock_zero_eq, eval_unit, eval_zero, add_zero]

private theorem progression_two_two_eval (y : Test) :
    (progression 2 2).eval y = y (.block 2 0 3) := by
  rw [progression, series, series, series, eval_add, eval_add, eval_zero, zero_add]
  rw [show (2 : ℤ) + 4 * ((0 : ℕ) : ℤ) - 2 * ((2 : ℕ) - 1) = 0 by decide,
    show (2 : ℤ) + 4 * ((1 : ℕ) : ℤ) - 2 * ((2 : ℕ) - 1) = 4 by decide,
    weightBlock_zero_eq, weightBlock_four, eval_zero, eval_unit, zero_add]

/-- **Unprepared `(2, 2)` coincidence theorem :** without preparation, there
exist physical cofactors `v, s` with `opOrdinary v 2 = opMellin s 2` on which both
`centralTrivialSingleton` and `(opMellin s 2).eval r2DivAtomTest` vanish. Thus preparation
(`PreparedForPath`, avoiding the proper pullback hyperplane) is strictly necessary at `(2, 2)`. -/
theorem exists_unprepared_two_two_match :
    ∃ v s : MonodromyRecord,
      Cofactor v ∧ Cofactor s ∧
      opOrdinary v 2 = opMellin s 2 ∧
      v.eval centralTrivialSingleton = 0 ∧
      (opMellin s 2).eval r2DivAtomTest = 0 := by
  have heq : opOrdinary review28CounterexampleV 2 = opMellin review28CounterexampleS 2 := by
    apply MonodromyRecord.ext
    funext y
    change (ordinaryRay 2 .defect).eval y + ((ordinaryRay 2 .defect).eval y +
        ((ordinaryRay 2 (.block 0 0 0)).eval y + ((ordinaryRay 2 (.block 0 0 2)).eval y +
        ((ordinaryRay 2 (.block 1 0 1)).eval y + ((ordinaryRay 2 (.block 1 0 1)).eval y +
        ((ordinaryRay 2 (.block 2 1 0)).eval y + ((ordinaryRay 2 (.block 2 1 2)).eval y + 0))))))) =
      (mellinRay 2 .defect).eval y + ((mellinRay 2 .defect).eval y +
        ((mellinRay 2 (.block 0 0 1)).eval y + ((mellinRay 2 (.block 1 1 0)).eval y +
        ((mellinRay 2 (.block 1 1 0)).eval y + ((mellinRay 2 (.block 2 0 1)).eval y + 0)))))
    have hv0 : (ordinaryRay 2 .defect).eval y = 2 * y .defect := rfl
    have hv1 : (ordinaryRay 2 (.block 0 0 0)).eval y = y (.block 0 0 1) := by
      simp [ordinaryRay, tensor, series]
    have hv2 : (ordinaryRay 2 (.block 0 0 2)).eval y =
        y (.block 0 0 1) + y (.block 0 0 3) := by
      simp [ordinaryRay, tensor, series]
    have hv3 : (ordinaryRay 2 (.block 1 0 1)).eval y =
        y (.block 1 0 0) + y (.block 1 0 2) := by
      simp [ordinaryRay, tensor, series]
    have hv4 : (ordinaryRay 2 (.block 2 1 0)).eval y = y (.block 2 0 1) := by
      simp [ordinaryRay, tensor, series, flipSector]
    have hv5 : (ordinaryRay 2 (.block 2 1 2)).eval y =
        y (.block 2 0 1) + y (.block 2 0 3) := by
      simp [ordinaryRay, tensor, series, flipSector]
    have hs0 : (mellinRay 2 .defect).eval y =
        2 * y .defect + (y (.block 0 0 1) + y (.block 2 0 1)) + 2 * y (.block 1 0 0) := by
      have hraw : ∀ f : Test, (rawMellin 2 .defect).eval f =
          2 * f .defect + (f (.block 0 0 1) + f (.block 2 0 1)) := fun f => by
        rw [rawMellin, eval_add, eval_scale, mellinLocal, eval_scale, eval_unit,
          progression_two_zero_eval]
        have hp : parabolic (evenSign 0) .defect = 1 := by decide
        rw [hp, one_mul]
        rfl
      rw [mellinRay, eval_add, eval_scale, eval_unit, rk, rk, hraw, hraw, hraw]
      have hcoef : (2 * rankTest 0 .defect +
            (rankTest 0 (.block 0 0 1) + rankTest 0 (.block 2 0 1))) -
          (2 * rankTest 1 .defect +
            (rankTest 1 (.block 0 0 1) + rankTest 1 (.block 2 0 1))) = 2 := by decide
      rw [hcoef]
    have hs1 : (mellinRay 2 (.block 0 0 1)).eval y =
        y (.block 0 0 3) + (y (.block 0 0 1) + y (.block 2 0 1)) + 6 * y (.block 1 0 0) := by
      have hraw : ∀ f : Test, (rawMellin 2 (.block 0 0 1)).eval f =
          f (.block 0 0 3) + (f (.block 0 0 1) + f (.block 2 0 1)) := fun f => by
        rw [rawMellin, eval_add, eval_scale, progression_two_zero_eval]
        have hloc : mellinLocal 2 (.block 0 0 1) = progression 2 (-2) := by
          simp [mellinLocal]
        have hp : parabolic (evenSign 0) (.block 0 0 1) = 1 := by decide
        rw [hloc, progression_two_neg_two_eval, hp, one_mul]
      rw [mellinRay, eval_add, eval_scale, eval_unit, rk, rk, hraw, hraw, hraw]
      have hcoef : (rankTest 0 (.block 0 0 3) +
            (rankTest 0 (.block 0 0 1) + rankTest 0 (.block 2 0 1))) -
          (rankTest 1 (.block 0 0 3) +
            (rankTest 1 (.block 0 0 1) + rankTest 1 (.block 2 0 1))) = 6 := by decide
      rw [hcoef]
    have hs2 : (mellinRay 2 (.block 1 1 0)).eval y =
        y (.block 1 0 2) + (-3) * y (.block 1 0 0) := by
      have hraw : ∀ f : Test, (rawMellin 2 (.block 1 1 0)).eval f = f (.block 1 0 2) := fun f => by
        rw [rawMellin, eval_add, eval_scale]
        have hloc : (mellinLocal 2 (.block 1 1 0)).eval f = f (.block 1 0 2) := by
          simp [mellinLocal, flipSector, tensor, series]
        have hp : parabolic (evenSign 0) (.block 1 1 0) = 0 := by decide
        rw [hloc, hp, zero_mul, add_zero]
      rw [mellinRay, eval_add, eval_scale, eval_unit, rk, rk, hraw, hraw, hraw]
      have hcoef : rankTest 0 (.block 1 0 2) - rankTest 1 (.block 1 0 2) = -3 := by decide
      rw [hcoef]
    have hs3 : (mellinRay 2 (.block 2 0 1)).eval y =
        y (.block 2 0 3) - (y (.block 0 0 1) + y (.block 2 0 1)) + (-2) * y (.block 1 0 0) := by
      have hraw : ∀ f : Test, (rawMellin 2 (.block 2 0 1)).eval f =
          f (.block 2 0 3) - (f (.block 0 0 1) + f (.block 2 0 1)) := fun f => by
        rw [rawMellin, eval_add, eval_scale, progression_two_zero_eval]
        have hloc : mellinLocal 2 (.block 2 0 1) = progression 2 2 := by
          simp [mellinLocal]
        have hp : parabolic (evenSign 0) (.block 2 0 1) = -1 := by decide
        rw [hloc, progression_two_two_eval, hp]
        ring
      rw [mellinRay, eval_add, eval_scale, eval_unit, rk, rk, hraw, hraw, hraw]
      have hcoef : (rankTest 0 (.block 2 0 3) -
            (rankTest 0 (.block 0 0 1) + rankTest 0 (.block 2 0 1))) -
          (rankTest 1 (.block 2 0 3) -
            (rankTest 1 (.block 0 0 1) + rankTest 1 (.block 2 0 1))) = -2 := by decide
      rw [hcoef]
    rw [hv0, hv1, hv2, hv3, hv4, hv5, hs0, hs1, hs2, hs3]
    ring
  have hsing : review28CounterexampleV.eval centralTrivialSingleton = 0 := by decide
  have hr2 : (opMellin review28CounterexampleS 2).eval r2DivAtomTest = 0 := by
    rw [← heq]
    exact opOrdinary_two_eval_r2DivAtomTest review28CounterexampleV
  exact ⟨review28CounterexampleV, review28CounterexampleS,
    cofactor_review28CounterexampleV, cofactor_review28CounterexampleS, heq, hsing, hr2⟩

/-- Preparation predicate: the initial record `r₀` avoids the zero hyperplane of `y` pulled back
along the prefix `w`. -/
def PreparedForPath (r₀ : MonodromyRecord) (w : OpenPath) (y : Test) : Prop :=
  r₀.eval (pullbackOpenPath w y) ≠ 0

/-- **Ordinary-side `(2, 2)` preparation theorem (, ):**
for EVERY valid mixed prefix `w`, pulling `centralTrivialSingleton` back across `w` produces an
eventually affine test (`Tail (1 + 2 * wordComplexity w)`) that is nonzero on the balanced lattice;
hence there exists a balanced prepared initial record `r₀` avoiding its zero hyperplane. -/
theorem exists_prepared_two_two_ordinary {prev : Option Bool} {gap : List DetLetter}
    {w : OpenPath} (hw : AdmissibleFrom prev gap w) :
    Tail (1 + 2 * wordComplexity w) (pullbackOpenPath w centralTrivialSingleton) ∧
      ∃ r₀ : MonodromyRecord, Balanced r₀ ∧ PreparedForPath r₀ w centralTrivialSingleton := by
  refine ⟨tail_pullbackOpenPath tail_centralTrivialSingleton w, ?_⟩
  let rSing : MonodromyRecord :=
    unit (.block 0 0 0) + unit (.block 1 0 0) + unit (.block 2 0 0)
  have brSing : Balanced rSing := by intro i; fin_cases i <;> decide
  have hneSing : rSing.eval centralTrivialSingleton ≠ 0 := by decide
  exact pullbackOpenPath_nonvanishing tail_centralTrivialSingleton hw brSing hneSing

/-- **Mellin-side `(2, 2)` preparation theorem (, ):**
for EVERY valid mixed prefix `w`, pulling `mellinPullback 2 r2DivAtomTest` back across `w`
produces an eventually affine test (`Tail (2 + 2 * wordComplexity w)`) that is nonzero on the
balanced lattice; hence there exists a balanced prepared initial record `r₀` avoiding its zero
hyperplane. -/
theorem exists_prepared_two_two_mellin {prev : Option Bool} {gap : List DetLetter}
    {w : OpenPath} (hw : AdmissibleFrom prev gap w) :
    Tail (2 + 2 * wordComplexity w) (pullbackOpenPath w (mellinPullback 2 r2DivAtomTest)) ∧
      ∃ r₀ : MonodromyRecord, Balanced r₀ ∧
        PreparedForPath r₀ w (mellinPullback 2 r2DivAtomTest) := by
  refine ⟨tail_pullbackOpenPath tail_mellinRay_two_r2DivAtomTest w, ?_⟩
  have brDef : Balanced (unit .defect) := by intro i; fin_cases i <;> rfl
  have hneDef : (unit .defect).eval (mellinPullback 2 r2DivAtomTest) ≠ 0 := by
    rw [eval_mellinPullback, opMellin_two_defect_r2DivAtomTest]
    decide
  exact pullbackOpenPath_nonvanishing tail_mellinRay_two_r2DivAtomTest hw brDef hneDef

/-- **Prepared `(2, 2)` separation:** once the initial record `r₀` is prepared for the active side
of a `(2, 2)` switch (`v = applyOpenPath r₀ w` on the ordinary side, or `s = applyOpenPath r₀ w`
on the Mellin side), `opOrdinary v 2 = opMellin s 2` is impossible. -/
theorem two_two_impossible_of_prepared {r₀ v s : MonodromyRecord} {w : OpenPath}
    (heq : opOrdinary v 2 = opMellin s 2)
    (hprep : (v = applyOpenPath r₀ w ∧ PreparedForPath r₀ w centralTrivialSingleton) ∨
      (s = applyOpenPath r₀ w ∧ PreparedForPath r₀ w (mellinPullback 2 r2DivAtomTest))) :
    False := by
  rcases hprep with ⟨rfl, hp⟩ | ⟨rfl, hp⟩
  · rw [PreparedForPath, eval_pullbackOpenPath] at hp
    exact opOrdinary_two_ne_opMellin_two_of_singleton _ s hp heq
  · rw [PreparedForPath, eval_pullbackOpenPath, eval_mellinPullback] at hp
    exact opOrdinary_two_ne_opMellin_two_of_r2DivAtomTest v _ hp heq

/-- **Ordinary first-gain preparation :** for every valid mixed prefix `w`,
every ordinary dimension `d ≥ 2`, and every conference letter `a : Fin 4`, the first-gain test
pulled back across `w ++ [.ordinary d]` is eventually affine and nonzero on the balanced lattice. -/
theorem exists_prepared_ordinary_first_gain {prev : Option Bool} {gap : List DetLetter}
    {w : OpenPath} (hw : AdmissibleFrom prev gap w) {d : ℕ} (hd : 2 ≤ d) (a : Fin 4) :
    Tail (d - 1 + 2 * wordComplexity w)
        (pullbackOpenPath w (ordinaryPullback d (parabolic (oddSign a)))) ∧
      ∃ r₀ : MonodromyRecord, Balanced r₀ ∧
        PreparedForPath r₀ w (ordinaryPullback d (parabolic (oddSign a))) := by
  have htail : Tail (d - 1) (ordinaryPullback d (parabolic (oddSign a))) := by
    simpa only [zero_add] using tail_ordinaryPullback (tail_parabolic (b := 0) (oddSign a)) d
  refine ⟨tail_pullbackOpenPath htail w, ?_⟩
  have brDef : Balanced (unit .defect) := by intro i; fin_cases i <;> rfl
  have hneDef : (unit .defect).eval (ordinaryPullback d (parabolic (oddSign a))) ≠ 0 := by
    rw [eval_ordinaryPullback, eval_parabolic, tt, rk_ordinary, extra_ordinary]
    have hrk : rk (unit .defect) 0 = 0 := rfl
    have he : (unit .defect).eval extra = 1 := rfl
    have h0 : head (opOrdinary (unit .defect) d) 0 (oddSign a 0) = 0 := by
      simp [head, opOrdinary, MonodromyRecord.bind, ordinaryRay, heads]
    have h1 : head (opOrdinary (unit .defect) d) 1 (oddSign a 1) = 0 := by
      simp [head, opOrdinary, MonodromyRecord.bind, ordinaryRay, heads]
    have h2 : head (opOrdinary (unit .defect) d) 2 (oddSign a 2) = 0 := by
      simp [head, opOrdinary, MonodromyRecord.bind, ordinaryRay, heads]
    rw [hrk, he, h0, h1, h2]
    omega
  exact pullbackOpenPath_nonvanishing htail hw brDef hneDef

/-! ### Common-prime `ℓ = 2` opposite-parity dual-sector shift invariant -/

/-- Phase-offset update of the two quadratic sectors `(c = 0, c = 1)` at mark `i` under a single
conference step `T_a` (, ): the distinguished sector shortens by `1`, the
opposite sector lengthens by `1`, and the two sectors swap. -/
def stepSectorOffsets (i : Fin 3) (a : Fin 4) (p : ℤ × ℤ) : ℤ × ℤ :=
  if oddSign a i = 0 then (p.2 + 1, p.1 - 1) else (p.2 - 1, p.1 + 1)

/-- Cumulative phase-offset transport of the two quadratic sectors at mark `i` along a conference
word `w : List (Fin 4)`. -/
def wordSectorOffsets (i : Fin 3) : List (Fin 4) → ℤ × ℤ → ℤ × ℤ
  | [], p => p
  | a :: w, p => wordSectorOffsets i w (stepSectorOffsets i a p)

/-- **Common-prime `ℓ = 2` dual-sector shift invariant:** across ANY deterministic conference word
`w : List (Fin 4)`, the sum of the two sector phase offsets at mark `i` is invariant. In
particular, starting from the Mellin vanishing-cycle pair `(offset = -1, offset = 0)` on
`(c = 0, c = 1)` at mark `1`, the two transported offsets ALWAYS have opposite parity (`sum = -1`),
so one of the two sectors always carries an odd phase offset modulo `2`. -/
theorem wordSectorOffsets_sum_eq (i : Fin 3) (w : List (Fin 4)) (p : ℤ × ℤ) :
    (wordSectorOffsets i w p).1 + (wordSectorOffsets i w p).2 = p.1 + p.2 := by
  induction w generalizing p with
  | nil => rfl
  | cons a w ih =>
    rw [wordSectorOffsets, ih]
    unfold stepSectorOffsets
    split_ifs <;> ring

theorem two_sector_parity_invariant_of_conference_word (i : Fin 3) (w : List (Fin 4)) :
    (wordSectorOffsets i w (-1, 0)).1 % 2 ≠ (wordSectorOffsets i w (-1, 0)).2 % 2 := by
  have hsum := wordSectorOffsets_sum_eq i w (-1, 0)
  omega

/-! ### Gap-transported `(3, 2)` descent and unified `412`-cone exclusion -/

/-- Gap-transported predecessor certificate at a `(3, 2)` switch :
when an ordinary `R₃` insertion follows an earlier ordinary `R_d` across an admissible gap `g`
(`isOutsideMaskPermGap g`), its reduced conference word `(detNormalForm g).confWord` is nonempty
and reduced, automatically supplying `PrecededByOrdinary v true` (and similarly across any gap
from an earlier Mellin insertion after stabilizer stripping, supplying `PrecededByMellin`). -/
theorem precededByOrdinary_of_admissible_gap {u v : MonodromyRecord} {d : ℕ}
    {g : List DetLetter}
    (hu : Cofactor u) (hd : 2 ≤ d)
    (hgap : isOutsideMaskPermGap g)
    (hchain : PhysicalChain (opOrdinary u d) (detNormalForm g).confWord)
    (hrun : runWord (opOrdinary u d) (detNormalForm g).confWord = v) :
    PrecededByOrdinary v true :=
  ⟨u, d, (detNormalForm g).confWord, hu, hd, fun _ => hgap, detNormalForm_reduced g, hchain, hrun⟩

/-- Unlike-neighbor ordinary-to-Mellin predecessor certificate (`requireGap = false`): no gap
condition is required between unlike insertions . -/
theorem precededByOrdinary_false_of_gap {u s : MonodromyRecord} {d : ℕ}
    {g : List DetLetter}
    (hu : Cofactor u) (hd : 2 ≤ d)
    (hchain : PhysicalChain (opOrdinary u d) (detNormalForm g).confWord)
    (hrun : runWord (opOrdinary u d) (detNormalForm g).confWord = s) :
    PrecededByOrdinary s false :=
  ⟨u, d, (detNormalForm g).confWord, hu, hd, (fun h => by cases h), detNormalForm_reduced g,
    hchain, hrun⟩

/-- Gap-transported Mellin predecessor certificate using `StabilizerStripping` on
`(detNormalForm g).confWord`. -/
theorem precededByMellin_of_gap_stabilizer_transport {u u' y : MonodromyRecord} {e : ℕ}
    {i : Fin 3} {c f f' : Bool} {g : List DetLetter}
    (hu' : Cofactor u') (he : 2 ≤ e)
    (hchain : PhysicalChain (orient (opMellin u e) i c f) (detNormalForm g).confWord)
    (htrans : runWord (orient (opMellin u e) i c f)
        (stabilizerPrefix i (sector c) (detNormalForm g).confWord) =
      orient (opMellin u' e) i c f')
    (hrun : runWord (orient (opMellin u e) i c f) (detNormalForm g).confWord = y) :
    PrecededByMellin y := by
  rw [← hrun]
  exact precededByMellin_of_stabilizer_transport hu' he (detNormalForm_reduced g) hchain htrans

/-- Exact gap-transported `(3, 2)` switch exclusion via all `409` kernel-verified `appendixCases`
cones (, `lem:descent`). -/
theorem admissible_three_two_switch_impossible {v s : MonodromyRecord}
    (hv : Cofactor v) (hs : Cofactor s)
    (heq : opOrdinary v 3 = opMellin s 2)
    (hprior : (PrecededByOrdinary v true ∨ PrecededByMellin v) ∨
      (PrecededByOrdinary s false ∨ PrecededByMellin s)) :
    False :=
  monodromy_descent_no_match hv hs heq hprior

/-- **Unified gap-constrained mixed-switch exclusion (`412/412` cones + prepared `(2, 2)`):**
rules out `opOrdinary v d = opMellin s e` for all `d, e ≥ 2` by combining the analytic dimension
filter, the `3` `smallPairs` cones, prepared `(2, 2)` separation from `PreparedForPath`, and the
`409` gap-transported `(3, 2)` descent cones. -/
theorem admissible_mixed_switch_impossible {r₀ v s : MonodromyRecord} {w : OpenPath} {d e : ℕ}
    (hv : Cofactor v) (hs : Cofactor s) (hd : 2 ≤ d) (he : 2 ≤ e)
    (heq : opOrdinary v d = opMellin s e)
    (h22 : d = 2 → e = 2 →
      (v = applyOpenPath r₀ w ∧ PreparedForPath r₀ w centralTrivialSingleton) ∨
        (s = applyOpenPath r₀ w ∧ PreparedForPath r₀ w (mellinPullback 2 r2DivAtomTest)))
    (h32 : d = 3 → e = 2 →
      (PrecededByOrdinary v true ∨ PrecededByMellin v) ∨
        (PrecededByOrdinary s false ∨ PrecededByMellin s)) :
    False := by
  have hred := dimension_pair_reduction hv.1 hs.1 hv.2.1 hs.2.1 hv.2.2.2 hs.2.2.2
    (Or.inl hv.2.2.1) hd he heq
  simp only [Prod.mk.injEq] at hred
  rcases hred with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact two_two_impossible_of_prepared heq (h22 rfl rfl)
  · exact admissible_three_two_switch_impossible hv hs heq (h32 rfl rfl)

/-! ### Part 3D: Field-uniform, provably non-vacuous `ArithmeticAppendixAData` and
`openPathNormTrace` bound (Addressing !) -/

/-- **Field-uniform finite-field Appendix C trace interface (`thm:open`,
):**
fixes the error constants `C_step, C_bdry, C_weil : ℝ` ONCE for `(w, r₀)` outside the
quantification over all finite fields `K` (`|K| ≡ 1 (mod 4)`), so no boundary or tracking constant
can depend on `K` or `q = |K|` to absorb an arbitrary trace. For each field `K`, the discrepancies
`sheafPairing`, `stepError`, and `bdryError` are tied directly to the full-torus normalized trace
`openPathNormTrace K hq w`. -/
structure ArithmeticAppendixAData (w : OpenPath) (r₀ : MonodromyRecord) where
  /-- Field-independent constant for per-step tracking discrepancies. -/
  C_step : ℝ
  /-- Field-independent constant for boundary/puncture discrepancies. -/
  C_bdry : ℝ
  /-- Field-independent constant for the moving-point Weil pairing bound. -/
  C_weil : ℝ
  hC_step : 0 ≤ C_step
  hC_bdry : 0 ≤ C_bdry
  hC_weil : 0 ≤ C_weil
  /-- Idealized sheaf-pairing trace of the prepared column against its image under `w` over `K`. -/
  sheafPairing : ∀ (K : Type) [Field K] [Fintype K] [DecidableEq K],
    Fintype.card K % 4 = 1 → ℝ
  /-- Stepwise finite-field vs. sheaf-trace tracking error at step `j` over `K`. -/
  stepError : ∀ (K : Type) [Field K] [Fintype K] [DecidableEq K],
    Fintype.card K % 4 = 1 → Fin w.length → ℝ
  /-- Total boundary/puncture truncation error over `K`. -/
  bdryError : ∀ (K : Type) [Field K] [Fintype K] [DecidableEq K],
    Fintype.card K % 4 = 1 → ℝ
  /-- Concrete telescoping bound tied directly to the full-torus `openPathNormTrace K hq w`. -/
  telescope : ∀ (K : Type) [Field K] [Fintype K] [DecidableEq K]
      (hq : Fintype.card K % 4 = 1),
    |openPathNormTrace K hq w - sheafPairing K hq| ≤
      (∑ j : Fin w.length, |stepError K hq j|) + |bdryError K hq|
  /-- Stepwise tracking error propagated along the chronological column action `w.reverse`
 (`evalOpenPath K hq w *ᵥ v = applyOpenPathVec K hq v w.reverse`), with field-uniform constant
 `C_step`. -/
  stepError_bound : ∀ (K : Type) [Field K] [Fintype K] [DecidableEq K]
      (hq : Fintype.card K % 4 = 1) (j : Fin w.length),
    |stepError K hq j| ≤
      C_step * ((wordComplexity w + 1 : ℝ) ^ 2) *
        (openPathDefectFactor (w.reverse.drop (j.val + 1)) : ℝ) *
        (tt (applyOpenPath r₀ (w.reverse.take j.val)) : ℝ) /
        Real.sqrt (Fintype.card K : ℝ)
  /-- Boundary and exceptional-point error at the chronological terminal record
 `applyOpenPath r₀ w.reverse`, with field-uniform constant `C_bdry`. -/
  bdryError_bound : ∀ (K : Type) [Field K] [Fintype K] [DecidableEq K]
      (hq : Fintype.card K % 4 = 1),
    |bdryError K hq| ≤
      C_bdry * ((wordComplexity w + 1 : ℝ) ^ 2) *
        (tt (applyOpenPath r₀ w.reverse) : ℝ) / Real.sqrt (Fintype.card K : ℝ)
  /-- Moving-point Weil pairing bound once all local obstructions are discharged and
 `applyOpenPath r₀ w.reverse ≠ r₀`, with field-uniform constant `C_weil`. -/
  sheafPairing_bound : ∀ (K : Type) [Field K] [Fintype K] [DecidableEq K]
      (hq : Fintype.card K % 4 = 1),
    (LocalObstruction → False) →
    applyOpenPath r₀ w.reverse ≠ r₀ →
    |sheafPairing K hq| ≤
      C_weil * (wordComplexity w + 1 : ℝ) * (tt r₀ : ℝ) *
        (tt (applyOpenPath r₀ w.reverse) : ℝ) / Real.sqrt (Fintype.card K : ℝ)

/-- Non-triviality of `ArithmeticAppendixAData` on the empty path `w = []`: since
`openPathNormTrace K hq [] = 1`, zeroing `sheafPairing` and `bdryError` is impossible. -/
theorem not_zero_arithmetic_data_on_empty
    (r₀ : MonodromyRecord) (D : ArithmeticAppendixAData [] r₀)
    (K : Type) [Field K] [Fintype K] [DecidableEq K] (hq : Fintype.card K % 4 = 1)
    (hpair : D.sheafPairing K hq = 0) (hbdry : D.bdryError K hq = 0) : False := by
  have htel := D.telescope K hq
  have hsum0 : ∑ j : Fin ([] : OpenPath).length, |D.stepError K hq j| = 0 :=
    Finset.sum_eq_zero fun j _ => Fin.elim0 j
  rw [openPathNormTrace_nonvacuous hq, hpair, hbdry, hsum0] at htel
  norm_num at htel

/-- Non-triviality of `ArithmeticAppendixAData` on the admissible path `[.ordinary 2]`: since
`openPathNormTrace K hq [.ordinary 2] = 1 / (|Kˣ| √|K|) > 0`, zeroing `sheafPairing`,
`stepError`, and `bdryError` simultaneously is impossible. -/
theorem not_zero_arithmetic_data_on_ordinary_two
    (r₀ : MonodromyRecord) (D : ArithmeticAppendixAData [.ordinary 2] r₀)
    (K : Type) [Field K] [Fintype K] [DecidableEq K] (hq : Fintype.card K % 4 = 1)
    (hpair : D.sheafPairing K hq = 0) (hstep : ∀ j, D.stepError K hq j = 0)
    (hbdry : D.bdryError K hq = 0) : False := by
  have htel := D.telescope K hq
  have hsum0 : ∑ j : Fin ([OpenLetter.ordinary 2] : OpenPath).length, |D.stepError K hq j| = 0 :=
    Finset.sum_eq_zero fun j _ => by simp [hstep j]
  rw [openPathNormTrace_ordinary_two hq, hpair, hbdry, hsum0, sub_zero, abs_zero, add_zero] at htel
  have hpos : 0 < 1 / ((Fintype.card Kˣ : ℝ) * Real.sqrt (Fintype.card K : ℝ)) := by
    have h1 : (0 : ℝ) < (Fintype.card Kˣ : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have h2 : (0 : ℝ) < Real.sqrt (Fintype.card K : ℝ) :=
      Real.sqrt_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
    positivity
  rw [abs_of_pos hpos] at htel
  linarith

/-- The single ordinary insertion `[.ordinary 2]` starting from `unit .defect` is a concrete
`AdmissibleCofactorChain`. -/
theorem admissibleCofactorChain_ordinary_two :
    AdmissibleCofactorChain (unit .defect) [.ordinary 2] := by
  have hadm : AdmissibleOpenPath [.ordinary 2] :=
    ⟨⟨.ordinary 2, List.mem_cons_self, rfl⟩, by simp [AdmissibleFrom]⟩
  have hc0 : Cofactor (unit .defect) := by
    refine ⟨nonneg_unit .defect, fun i => by fin_cases i <;> rfl, by decide, fun j => ?_⟩
    by_cases hj : j < 10
    · interval_cases j <;> decide
    · rw [eval_physTest_eq_zero_of_ge_ten _ (by omega)]
  have hord_eq : opOrdinary (unit .defect) 2 = unit .defect + (unit .defect + 0) := by
    apply MonodromyRecord.ext; funext y
    change (2 : ℤ) * y .defect = y .defect + (y .defect + 0)
    ring
  have hc1 : Cofactor (opOrdinary (unit .defect) 2) := by
    rw [hord_eq]
    refine ⟨.cons .defect (.cons .defect .zero), fun i => by fin_cases i <;> decide, by decide,
      fun j => ?_⟩
    by_cases hj : j < 10
    · interval_cases j <;> decide
    · rw [eval_physTest_eq_zero_of_ge_ten _ (by omega)]
  exact ⟨hadm, hc0, (fun _ _ h => by cases h), hc1⟩

/-- **Admissible-path non-vacuity of `ArithmeticAppendixAData` :**
on the concrete admissible open path `[.ordinary 2]` starting from `unit .defect`, the
field-uniform structure `ArithmeticAppendixAData [.ordinary 2] (unit .defect)` is unconditionally
inhabited (with uniform constants `C_step = 0`, `C_bdry = 1`, `C_weil = 0`) using the exact
full-torus trace identity `openPathNormTrace K hq [.ordinary 2] = 1 / (|Kˣ| √|K|)`. -/
theorem inhabited_arithmeticAppendixAData_ordinary_two :
    Nonempty (ArithmeticAppendixAData [.ordinary 2] (unit .defect)) := by
  refine ⟨⟨0, 1, 0, le_rfl, by norm_num, le_rfl,
    fun _ _ _ _ _ => 0, fun _ _ _ _ _ _ => 0,
    fun K _ _ _ hq => openPathNormTrace K hq [.ordinary 2], ?_, ?_, ?_, ?_⟩⟩
  · intro _ _ _ _ _
    simp
  · intro _ _ _ _ _ _
    simp
  · intro K _ _ _ hq
    rw [openPathNormTrace_ordinary_two hq]
    have hcard1 : (1 : ℝ) ≤ (Fintype.card Kˣ : ℝ) := by
      exact_mod_cast (Fintype.card_pos (α := Kˣ))
    have hsqrt : (0 : ℝ) < Real.sqrt (Fintype.card K : ℝ) :=
      Real.sqrt_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
    have hcomp : wordComplexity [.ordinary 2] = 2 := rfl
    have htt : tt (applyOpenPath (unit .defect) [.ordinary 2]) = 2 := by
      change rk (opOrdinary (unit .defect) 2) 0 + (opOrdinary (unit .defect) 2).eval extra = 2
      rw [rk_ordinary, extra_ordinary]
      decide
    rw [List.reverse_singleton, hcomp, htt, abs_of_pos (by positivity)]
    have hle1 : 1 / ((Fintype.card Kˣ : ℝ) * Real.sqrt (Fintype.card K : ℝ)) ≤
        1 / Real.sqrt (Fintype.card K : ℝ) :=
      one_div_le_one_div_of_le hsqrt (by nlinarith)
    have hle2 : 1 / Real.sqrt (Fintype.card K : ℝ) ≤
        1 * ((2 + 1 : ℝ) ^ 2) * (2 : ℝ) / Real.sqrt (Fintype.card K : ℝ) :=
      div_le_div_of_nonneg_right (by norm_num) hsqrt.le
    simpa only [Nat.cast_ofNat, Int.cast_ofNat] using hle1.trans hle2
  · intro _ _ _ _ _ _ _
    simp

private theorem nat_succ_le_two_pow_succ_aux (n : ℕ) : n + 1 ≤ 2 ^ (n + 1) := by
  induction n with
  | zero => decide
  | succ n ih => rw [pow_succ']; omega

private theorem nat_cube_succ_le_eight_pow_aux (L : ℕ) : (L + 1) ^ 3 ≤ 8 * 8 ^ L := by
  have h : L + 1 ≤ 2 * 2 ^ L := by
    simpa only [pow_succ'] using nat_succ_le_two_pow_succ_aux L
  calc (L + 1) ^ 3 ≤ (2 * 2 ^ L) ^ 3 := Nat.pow_le_pow_left h 3
    _ = 8 * (2 ^ 3) ^ L := by rw [mul_pow, ← pow_mul, mul_comm L 3, pow_mul]; norm_num
    _ = 8 * 8 ^ L := by norm_num

private theorem nat_sq_succ_le_four_mul_eight_pow_aux (L : ℕ) : (L + 1) ^ 2 ≤ 4 * 8 ^ L := by
  have h : L + 1 ≤ 2 * 2 ^ L := by
    simpa only [pow_succ'] using nat_succ_le_two_pow_succ_aux L
  have h48 : 4 ^ L ≤ 8 ^ L := Nat.pow_le_pow_left (by decide) L
  calc (L + 1) ^ 2 ≤ (2 * 2 ^ L) ^ 2 := Nat.pow_le_pow_left h 2
    _ = 4 * (2 ^ 2) ^ L := by rw [mul_pow, ← pow_mul, mul_comm L 2, pow_mul]; norm_num
    _ = 4 * 4 ^ L := by norm_num
    _ ≤ 4 * 8 ^ L := Nat.mul_le_mul_left 4 h48

private theorem nat_succ_le_two_mul_eight_pow_aux (L : ℕ) : L + 1 ≤ 2 * 8 ^ L := by
  have h : L + 1 ≤ 2 * 2 ^ L := by
    simpa only [pow_succ'] using nat_succ_le_two_pow_succ_aux L
  have h28 : 2 ^ L ≤ 8 ^ L := Nat.pow_le_pow_left (by decide) L
  exact h.trans (Nat.mul_le_mul_left 2 h28)

/-- **End-to-end field-uniform `thm:open` trace cancellation :**
for any admissible open-path cofactor chain `AdmissibleCofactorChain r₀ w` and any field-uniform
`D : ArithmeticAppendixAData w r₀`, the full-torus trace `openPathNormTrace K hq w`
satisfies the explicit `O(32 ^ L / √|K|)` bound uniformly across EVERY finite field `K` with
`|K| ≡ 1 (mod 4)`. -/
theorem openPathNormTrace_bound_of_arithmetic_data
    {w : OpenPath} {r₀ : MonodromyRecord}
    (hchain : AdmissibleCofactorChain r₀ w)
    (D : ArithmeticAppendixAData w r₀)
    (K : Type) [Field K] [Fintype K] [DecidableEq K]
    (hq : Fintype.card K % 4 = 1) :
    |openPathNormTrace K hq w| ≤
      (8 * D.C_step * (tt r₀ : ℝ) + 4 * D.C_bdry * (tt r₀ : ℝ) +
          2 * D.C_weil * (tt r₀ : ℝ) ^ 2) *
        (32 : ℝ) ^ (wordComplexity w) / Real.sqrt (Fintype.card K : ℝ) := by
  set L : ℕ := wordComplexity w
  set q : ℕ := Fintype.card K
  have hr0 : Cofactor r₀ := cofactor_start_of_openCofactorChain hchain.2
  have htt0_pos : (0 : ℝ) < (tt r₀ : ℝ) := by exact_mod_cast tt_pos_of_cofactor hr0
  have htt0_nn : (0 : ℝ) ≤ (tt r₀ : ℝ) := htt0_pos.le
  have hsqrt_nn : (0 : ℝ) ≤ Real.sqrt (q : ℝ) := Real.sqrt_nonneg _
  have hne : applyOpenPath r₀ w.reverse ≠ r₀ :=
    applyOpenPath_ne_of_chronological hr0.2.2.1
      ((admissibleChronological_reverse_iff w).mpr hchain.1)
  have httW : (tt (applyOpenPath r₀ w.reverse) : ℝ) ≤ (4 : ℝ) ^ L * (tt r₀ : ℝ) := by
    have hZ := tt_applyOpenPath_le_four_pow hchain.2
    rw [wordComplexity_reverse] at hZ
    have hR : (tt (applyOpenPath r₀ w.reverse) : ℝ) ≤ ((4 : ℤ) ^ L * tt r₀ : ℤ) := by
      exact_mod_cast hZ
    simpa only [Int.cast_mul, Int.cast_pow, Int.cast_ofNat] using hR
  have h32 : (8 : ℝ) ^ L * (4 : ℝ) ^ L = (32 : ℝ) ^ L := by
    rw [← mul_pow]; norm_num
  have hstep_sum :
      ∑ j : Fin w.length, |D.stepError K hq j| ≤
        8 * D.C_step * (tt r₀ : ℝ) * (32 : ℝ) ^ L / Real.sqrt (q : ℝ) := by
    have hterm : ∀ j : Fin w.length,
        |D.stepError K hq j| ≤
          D.C_step * ((L + 1 : ℝ) ^ 2) * ((4 : ℝ) ^ L * (tt r₀ : ℝ)) / Real.sqrt (q : ℝ) := by
      intro j
      have hfac : (openPathDefectFactor (w.reverse.drop (j.val + 1)) : ℝ) ≤
          (4 : ℝ) ^ (wordComplexity (w.reverse.drop (j.val + 1))) := by
        exact_mod_cast openPathDefectFactor_le_four_pow_complexity (w.reverse.drop (j.val + 1))
      have httj : (tt (applyOpenPath r₀ (w.reverse.take j.val)) : ℝ) ≤
          (4 : ℝ) ^ (wordComplexity (w.reverse.take j.val)) * (tt r₀ : ℝ) := by
        have hZ := tt_applyOpenPath_le_four_pow (openCofactorChain_take hchain.2 j.val)
        have hR : (tt (applyOpenPath r₀ (w.reverse.take j.val)) : ℝ) ≤
            ((4 : ℤ) ^ (wordComplexity (w.reverse.take j.val)) * tt r₀ : ℤ) := by exact_mod_cast hZ
        simpa only [Int.cast_mul, Int.cast_pow, Int.cast_ofNat] using hR
      have hpow_le : (4 : ℝ) ^ (wordComplexity (w.reverse.take j.val) +
            wordComplexity (w.reverse.drop (j.val + 1))) ≤ (4 : ℝ) ^ L := by
        exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 4)
          ((wordComplexity_take_add_drop_le w.reverse j.val).trans_eq (wordComplexity_reverse w))
      have httj_nn : (0 : ℝ) ≤ (tt (applyOpenPath r₀ (w.reverse.take j.val)) : ℝ) := by
        have hlast := cofactor_applyOpenPath_of_openCofactorChain
          (openCofactorChain_take hchain.2 j.val)
        exact_mod_cast (tt_pos_of_cofactor hlast).le
      have hprod :
          (openPathDefectFactor (w.reverse.drop (j.val + 1)) : ℝ) *
              (tt (applyOpenPath r₀ (w.reverse.take j.val)) : ℝ) ≤
            (4 : ℝ) ^ L * (tt r₀ : ℝ) := by
        calc (openPathDefectFactor (w.reverse.drop (j.val + 1)) : ℝ) *
                (tt (applyOpenPath r₀ (w.reverse.take j.val)) : ℝ)
            ≤ (4 : ℝ) ^ (wordComplexity (w.reverse.drop (j.val + 1))) *
                ((4 : ℝ) ^ (wordComplexity (w.reverse.take j.val)) * (tt r₀ : ℝ)) :=
              mul_le_mul hfac httj httj_nn (by positivity)
          _ = (4 : ℝ) ^ (wordComplexity (w.reverse.take j.val) +
                wordComplexity (w.reverse.drop (j.val + 1))) * (tt r₀ : ℝ) := by rw [pow_add]; ring
          _ ≤ (4 : ℝ) ^ L * (tt r₀ : ℝ) := mul_le_mul_of_nonneg_right hpow_le htt0_nn
      have hnum :
          D.C_step * ((L + 1 : ℝ) ^ 2) *
              (openPathDefectFactor (w.reverse.drop (j.val + 1)) : ℝ) *
              (tt (applyOpenPath r₀ (w.reverse.take j.val)) : ℝ) ≤
            D.C_step * ((L + 1 : ℝ) ^ 2) * ((4 : ℝ) ^ L * (tt r₀ : ℝ)) := by
        rw [mul_assoc (D.C_step * ((L + 1 : ℝ) ^ 2))]
        exact mul_le_mul_of_nonneg_left hprod (mul_nonneg D.hC_step (sq_nonneg _))
      exact (D.stepError_bound K hq j).trans (div_le_div_of_nonneg_right hnum hsqrt_nn)
    have hlen : (w.length : ℝ) ≤ (L + 1 : ℝ) := by
      have h1 : w.length ≤ L + 1 :=
        (length_le_wordComplexity_of_admissible hchain.1).trans (Nat.le_succ L)
      exact_mod_cast h1
    have hcube : ((L + 1 : ℝ) ^ 3) ≤ 8 * (8 : ℝ) ^ L := by
      exact_mod_cast nat_cube_succ_le_eight_pow_aux L
    calc ∑ j : Fin w.length, |D.stepError K hq j|
        ≤ ∑ _j : Fin w.length,
            (D.C_step * ((L + 1 : ℝ) ^ 2) * ((4 : ℝ) ^ L * (tt r₀ : ℝ)) / Real.sqrt (q : ℝ)) :=
          Finset.sum_le_sum fun j _ => hterm j
      _ = (w.length : ℝ) *
            (D.C_step * ((L + 1 : ℝ) ^ 2) * ((4 : ℝ) ^ L * (tt r₀ : ℝ))) / Real.sqrt (q : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            ← mul_div_assoc]
      _ ≤ (L + 1 : ℝ) *
            (D.C_step * ((L + 1 : ℝ) ^ 2) * ((4 : ℝ) ^ L * (tt r₀ : ℝ))) / Real.sqrt (q : ℝ) := by
          refine div_le_div_of_nonneg_right ?_ hsqrt_nn
          exact mul_le_mul_of_nonneg_right hlen
            (mul_nonneg (mul_nonneg D.hC_step (sq_nonneg _))
              (mul_nonneg (by positivity) htt0_nn))
      _ = D.C_step * ((L + 1 : ℝ) ^ 3) * ((4 : ℝ) ^ L * (tt r₀ : ℝ)) / Real.sqrt (q : ℝ) := by
          ring
      _ ≤ D.C_step * (8 * (8 : ℝ) ^ L) * ((4 : ℝ) ^ L * (tt r₀ : ℝ)) / Real.sqrt (q : ℝ) := by
          refine div_le_div_of_nonneg_right ?_ hsqrt_nn
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcube D.hC_step)
            (mul_nonneg (by positivity) htt0_nn)
      _ = 8 * D.C_step * (tt r₀ : ℝ) * ((8 : ℝ) ^ L * (4 : ℝ) ^ L) / Real.sqrt (q : ℝ) := by ring
      _ = 8 * D.C_step * (tt r₀ : ℝ) * (32 : ℝ) ^ L / Real.sqrt (q : ℝ) := by rw [h32]
  have hbdry :
      |D.bdryError K hq| ≤ 4 * D.C_bdry * (tt r₀ : ℝ) * (32 : ℝ) ^ L / Real.sqrt (q : ℝ) := by
    have hsq : ((L + 1 : ℝ) ^ 2) ≤ 4 * (8 : ℝ) ^ L := by
      exact_mod_cast nat_sq_succ_le_four_mul_eight_pow_aux L
    have h1 :
        D.C_bdry * ((L + 1 : ℝ) ^ 2) * (tt (applyOpenPath r₀ w.reverse) : ℝ) ≤
          D.C_bdry * (4 * (8 : ℝ) ^ L) * ((4 : ℝ) ^ L * (tt r₀ : ℝ)) := by
      have h2 := mul_le_mul_of_nonneg_left httW (mul_nonneg D.hC_bdry (sq_nonneg (L + 1 : ℝ)))
      have h3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq D.hC_bdry)
        (mul_nonneg (by positivity : (0 : ℝ) ≤ (4 : ℝ) ^ L) htt0_nn)
      exact h2.trans h3
    calc |D.bdryError K hq|
        ≤ D.C_bdry * ((L + 1 : ℝ) ^ 2) * (tt (applyOpenPath r₀ w.reverse) : ℝ) /
            Real.sqrt (q : ℝ) :=
          D.bdryError_bound K hq
      _ ≤ D.C_bdry * (4 * (8 : ℝ) ^ L) * ((4 : ℝ) ^ L * (tt r₀ : ℝ)) / Real.sqrt (q : ℝ) :=
          div_le_div_of_nonneg_right h1 hsqrt_nn
      _ = 4 * D.C_bdry * (tt r₀ : ℝ) * ((8 : ℝ) ^ L * (4 : ℝ) ^ L) / Real.sqrt (q : ℝ) := by ring
      _ = 4 * D.C_bdry * (tt r₀ : ℝ) * (32 : ℝ) ^ L / Real.sqrt (q : ℝ) := by rw [h32]
  have hpair :
      |D.sheafPairing K hq| ≤
        2 * D.C_weil * (tt r₀ : ℝ) ^ 2 * (32 : ℝ) ^ L / Real.sqrt (q : ℝ) := by
    have hlin : (L + 1 : ℝ) ≤ 2 * (8 : ℝ) ^ L := by
      exact_mod_cast nat_succ_le_two_mul_eight_pow_aux L
    have h1 :
        D.C_weil * (L + 1 : ℝ) * (tt r₀ : ℝ) * (tt (applyOpenPath r₀ w.reverse) : ℝ) ≤
          D.C_weil * (2 * (8 : ℝ) ^ L) * (tt r₀ : ℝ) * ((4 : ℝ) ^ L * (tt r₀ : ℝ)) := by
      have h2 := mul_le_mul_of_nonneg_left httW
        (mul_nonneg (mul_nonneg D.hC_weil (by positivity : (0 : ℝ) ≤ (L + 1 : ℝ))) htt0_nn)
      have h3 := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlin D.hC_weil) htt0_nn)
        (mul_nonneg (by positivity : (0 : ℝ) ≤ (4 : ℝ) ^ L) htt0_nn)
      exact h2.trans h3
    calc |D.sheafPairing K hq|
        ≤ D.C_weil * (L + 1 : ℝ) * (tt r₀ : ℝ) * (tt (applyOpenPath r₀ w.reverse) : ℝ) /
            Real.sqrt (q : ℝ) :=
          D.sheafPairing_bound K hq no_localObstruction hne
      _ ≤ D.C_weil * (2 * (8 : ℝ) ^ L) * (tt r₀ : ℝ) * ((4 : ℝ) ^ L * (tt r₀ : ℝ)) /
            Real.sqrt (q : ℝ) :=
          div_le_div_of_nonneg_right h1 hsqrt_nn
      _ = 2 * D.C_weil * (tt r₀ : ℝ) ^ 2 * ((8 : ℝ) ^ L * (4 : ℝ) ^ L) / Real.sqrt (q : ℝ) := by
          ring
      _ = 2 * D.C_weil * (tt r₀ : ℝ) ^ 2 * (32 : ℝ) ^ L / Real.sqrt (q : ℝ) := by rw [h32]
  have htri : |openPathNormTrace K hq w| ≤
      |openPathNormTrace K hq w - D.sheafPairing K hq| + |D.sheafPairing K hq| := by
    simpa only [sub_add_cancel] using
      abs_add_le (openPathNormTrace K hq w - D.sheafPairing K hq) (D.sheafPairing K hq)
  calc |openPathNormTrace K hq w|
      ≤ |openPathNormTrace K hq w - D.sheafPairing K hq| + |D.sheafPairing K hq| := htri
    _ ≤ ((∑ j : Fin w.length, |D.stepError K hq j|) + |D.bdryError K hq|) +
          |D.sheafPairing K hq| :=
        add_le_add (D.telescope K hq) le_rfl
    _ ≤ (8 * D.C_step * (tt r₀ : ℝ) * (32 : ℝ) ^ L / Real.sqrt (q : ℝ) +
          4 * D.C_bdry * (tt r₀ : ℝ) * (32 : ℝ) ^ L / Real.sqrt (q : ℝ)) +
          2 * D.C_weil * (tt r₀ : ℝ) ^ 2 * (32 : ℝ) ^ L / Real.sqrt (q : ℝ) :=
        add_le_add (add_le_add hstep_sum hbdry) hpair
    _ = (8 * D.C_step * (tt r₀ : ℝ) + 4 * D.C_bdry * (tt r₀ : ℝ) +
            2 * D.C_weil * (tt r₀ : ℝ) ^ 2) *
          (32 : ℝ) ^ L / Real.sqrt (q : ℝ) := by ring

/-- **Row-action (adjoint) dual of `openPathNormTrace_bound_of_arithmetic_data`
:** because `openPathNormTrace K hq (OpenPath.adj w) = openPathNormTrace K hq w`,
`AdmissibleOpenPath (OpenPath.adj w) ↔ AdmissibleOpenPath w`, and
`wordComplexity (OpenPath.adj w) = wordComplexity w`, a chronological row-action cofactor chain
along `w.map OpenLetter.adj` (`v ᵥ* evalOpenPath K hq w = applyOpenPathVec K hq v (w.map adj)`)
together with `ArithmeticAppendixAData (OpenPath.adj w) r₀` yields the exact same
`O(32 ^ L / √|K|)` bound on `openPathNormTrace K hq w`. -/
theorem openPathNormTrace_bound_of_row_adjoint_arithmetic_data
    {w : OpenPath} {r₀ : MonodromyRecord}
    (hadm : AdmissibleOpenPath w)
    (hrow : OpenCofactorChain r₀ (w.map OpenLetter.adj))
    (D : ArithmeticAppendixAData (OpenPath.adj w) r₀)
    (K : Type) [Field K] [Fintype K] [DecidableEq K]
    (hq : Fintype.card K % 4 = 1) :
    |openPathNormTrace K hq w| ≤
      (8 * D.C_step * (tt r₀ : ℝ) + 4 * D.C_bdry * (tt r₀ : ℝ) +
          2 * D.C_weil * (tt r₀ : ℝ) ^ 2) *
        (32 : ℝ) ^ (wordComplexity w) / Real.sqrt (Fintype.card K : ℝ) := by
  rw [← openPathNormTrace_adj hq w, ← wordComplexity_adj w]
  exact openPathNormTrace_bound_of_arithmetic_data
    (admissibleCofactorChain_adj_of_row_chain hadm hrow) D K hq

/-- Unit-normalized specialization: when the combined field-uniform discrepancy constant is at
most `1`, `|openPathNormTrace K hq w| ≤ 32 ^ (wordComplexity w) / √|K|` uniformly in `K`. -/
theorem openPathNormTrace_le_thirtyTwo_pow_div_sqrt
    {w : OpenPath} {r₀ : MonodromyRecord}
    (hchain : AdmissibleCofactorChain r₀ w)
    (D : ArithmeticAppendixAData w r₀)
    (hconst : 8 * D.C_step * (tt r₀ : ℝ) + 4 * D.C_bdry * (tt r₀ : ℝ) +
        2 * D.C_weil * (tt r₀ : ℝ) ^ 2 ≤ 1)
    (K : Type) [Field K] [Fintype K] [DecidableEq K] (hq : Fintype.card K % 4 = 1) :
    |openPathNormTrace K hq w| ≤
      (32 : ℝ) ^ (wordComplexity w) / Real.sqrt (Fintype.card K : ℝ) := by
  have hbase := openPathNormTrace_bound_of_arithmetic_data hchain D K hq
  have hnum : (8 * D.C_step * (tt r₀ : ℝ) + 4 * D.C_bdry * (tt r₀ : ℝ) +
        2 * D.C_weil * (tt r₀ : ℝ) ^ 2) * (32 : ℝ) ^ (wordComplexity w) ≤
      (32 : ℝ) ^ (wordComplexity w) := by
    simpa only [one_mul] using
      mul_le_mul_of_nonneg_right hconst (by positivity : (0 : ℝ) ≤ (32 : ℝ) ^ (wordComplexity w))
  exact hbase.trans (div_le_div_of_nonneg_right hnum (Real.sqrt_nonneg _))

/-- Uniform-constant family form across all finite fields `K` (`|K| ≡ 1 (mod 4)`) and all
admissible open paths `w`. -/
theorem exists_openPathNormTrace_bound_of_arithmetic_data
    (r₀ : MonodromyRecord) (hr₀ : Cofactor r₀)
    (C_step C_bdry C_weil : ℝ) (hC_step : 0 ≤ C_step) (hC_bdry : 0 ≤ C_bdry)
    (hC_weil : 0 ≤ C_weil) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (w : OpenPath),
        AdmissibleCofactorChain r₀ w →
        ∀ D : ArithmeticAppendixAData w r₀,
          D.C_step ≤ C_step → D.C_bdry ≤ C_bdry → D.C_weil ≤ C_weil →
          ∀ (K : Type) [Field K] [Fintype K] [DecidableEq K]
            (hq : Fintype.card K % 4 = 1),
            |openPathNormTrace K hq w| ≤
              C * (32 : ℝ) ^ (wordComplexity w) / Real.sqrt (Fintype.card K : ℝ) := by
  have htt0_pos : (0 : ℝ) < (tt r₀ : ℝ) := by exact_mod_cast tt_pos_of_cofactor hr₀
  refine ⟨8 * C_step * (tt r₀ : ℝ) + 4 * C_bdry * (tt r₀ : ℝ) +
      2 * C_weil * (tt r₀ : ℝ) ^ 2 + 1, by positivity, ?_⟩
  intro w hchain D hD1 hD2 hD3 K _ _ _ hq
  have hbase := openPathNormTrace_bound_of_arithmetic_data hchain D K hq
  have h1 : 8 * D.C_step * (tt r₀ : ℝ) ≤ 8 * C_step * (tt r₀ : ℝ) := by nlinarith [htt0_pos, hD1]
  have h2 : 4 * D.C_bdry * (tt r₀ : ℝ) ≤ 4 * C_bdry * (tt r₀ : ℝ) := by nlinarith [htt0_pos, hD2]
  have h3 : 2 * D.C_weil * (tt r₀ : ℝ) ^ 2 ≤ 2 * C_weil * (tt r₀ : ℝ) ^ 2 := by
    nlinarith [sq_nonneg (tt r₀ : ℝ), hD3]
  have hcoef :
      8 * D.C_step * (tt r₀ : ℝ) + 4 * D.C_bdry * (tt r₀ : ℝ) +
          2 * D.C_weil * (tt r₀ : ℝ) ^ 2 ≤
        8 * C_step * (tt r₀ : ℝ) + 4 * C_bdry * (tt r₀ : ℝ) +
          2 * C_weil * (tt r₀ : ℝ) ^ 2 + 1 := by linarith
  have hnum := mul_le_mul_of_nonneg_right hcoef
    (by positivity : (0 : ℝ) ≤ (32 : ℝ) ^ (wordComplexity w))
  exact hbase.trans (div_le_div_of_nonneg_right hnum (Real.sqrt_nonneg _))

end GapConstrainedDescent

end Paley.Arithmetic.AppendixAAdmissible
