/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.Toolkit.AdmissiblePaths
public import Paley.FreeProb.Row5SineDiagonalization
import Mathlib.Tactic

/-!
# Puncture remainders for the full-torus deterministic letters

, toward `lem:center` (the manuscript lines 1229–1350).
The deterministic letters of an open path act on the full torus `Kˣ`, which is the projective
line `ℙ¹(K) = Option K` with the two punctures `0` and `∞` removed.
On `ℙ¹(K)` the relations used by the normal form `detNormalForm` hold exactly; on `Kˣ` each
one fails by a matrix of rank at most two, supported on the punctures.
This module makes that precise and proves that the failures cost `O(1 / q)` in normalized trace.

* Section 1 (`LowRank`): `RemBound R W`, a decomposition `R = ∑ uᵢ vᵢᵀ` with
 `∑ ‖uᵢ‖ ‖vᵢ‖ ≤ W`. It is closed under sums, negation and multiplication by operators of bounded
 norm on either side (`RemBound.mul_left`, `RemBound.mul_right`, using
 `matOpNormLe_transpose`), and `|tr R| ≤ W` (`RemBound.abs_trace_le`). Hence
 `|tr(A R B)| ≤ ‖A‖ W ‖B‖` (`RemBound.abs_trace_mul_mul_le`).
* Section 2 (`Puncture`): the sum over `ℙ¹(K)` is the sum over `Kˣ` plus the two punctures
 (`sum_option_eq_punct`). From this:
 `confTorusOp² = 1 - confRem` with `confRem` of rank two, entries at most `2 / q` and
 `RemBound confRem 2` (`confTorusOp_mul_self`, `abs_confRem_apply_le`, `remBound_confRem`);
 `maskMat (b₀, b₁) maskMat (c₀, c₁) = maskMat (b₀ ⊕ c₀, b₁ ⊕ c₁)` up to the rank-one matrix at
 `x = 1` when `b₁ = c₁ = true` (`maskMat_mul_maskMat`);
 `permTorusMat π₁ permTorusMat π₂ = permTorusMat (π₁ π₂) - permRem π₁ π₂` with
 `RemBound permRem 2` (`permTorusMat_mul_permTorusMat`, `remBound_permRem`).
* Section 3 (`Inversion`): the relations of the inversion `R_j` (`j = swap 0 1`, `x ↦ x⁻¹`) hold
 exactly on `Kˣ`, because inversion preserves `Kˣ`: `R_j² = 1` (`permJ_mul_permJ`),
 `R_1 = 1` (`permTorusMat_one`), `R_j d₀^{b₀} d₁^{b₁} R_j = d₀^{b₀ ⊕ b₁} d₁^{b₁}`
 (`permJ_maskMat_permJ`) and `R_j U R_j = d₀ U d₀` (`permJ_confTorusOp_permJ`), which is the
 statement before `lem:rule` that `j` sends `(d₀, d₁, U)` to `(d₀, d₀ d₁, d₀ U d₀)`.
* Section 4 (`Rewriting`): the local relations `U U → 1`, `mask mask → mask`,
 `perm perm → perm`, `R_1 → 1` and the two `R_j` conjugations (`DetRel`), and chains of `n` of
 them inside arbitrary context (`DetSteps`).
 **Master comparison** (`remBound_evalOpenPath_of_detSteps`): if a deterministic gap `g` rewrites
 to `g'` in `n` steps then the full-torus matrices differ by `RemBound (2 n)`, so for all
 bounded `A, B` the normalized trace error is at most `2 n ‖A‖ ‖B‖ / (q - 1)`
 (`abs_normTrace_sub_le_of_detSteps`), and inside any open paths `w₁, w₂` at most
 `2 n ‖w₁‖ ‖w₂‖ / (q - 1)` (`abs_openPathNormTrace_sub_le_of_detSteps`).

What this module does not do. It does not prove the open-path form of `lem:center`
(`Row5CenteringAndRule.CenteredOpenPathLiftStmt`). Two things are missing. First, the semidirect
normal form `detNormalForm` also uses the conjugation relations `R_π mask = mask' R_π` and
`R_π U = T_a R_π` (via `actMask`, `actConf`) for all six `π`; only `π = j` is formalized here
(exactly), and the realization of the conference letters `T_a` of `detNormalForm` as matrices
is not defined, so `DetSteps` does not yet reach `detNormalForm g` for every gap `g`.
Second, the claim that the pair-stabilizer terms of the expansion of a deterministic word sum
exactly to `detExpOfInner detInnerExp w`,
the combinatorial half of `lem:rule`, is not formalized; `detInnerExp` is defined from the
quartet tree model, and matching it with the finite-field retained terms needs the identity
`Q₊ U (d₀ U)^{m-1} Q₊ = T_m(s)` on the sine space together with a count of the retained terms.
The puncture calculus here is the part of that argument that controls the error terms.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

noncomputable section

namespace Paley.FreeProb.Row5PunctureAndRuleCombinatorics

open Paley Paley.Arithmetic.AppendixAAdmissible
open scoped Matrix

/-! ## Section 1: low-rank remainders -/

section LowRank

variable {ι : Type*} [Fintype ι]

/-- The Euclidean norm `√(u ⬝ u)` of a real vector. -/
def vecNorm (u : ι → ℝ) : ℝ := Real.sqrt (u ⬝ᵥ u)

theorem vecNorm_nonneg (u : ι → ℝ) : 0 ≤ vecNorm u := Real.sqrt_nonneg _

theorem vecNorm_neg (u : ι → ℝ) : vecNorm (-u) = vecNorm u := by
  simp [vecNorm]

/-- The size `‖u‖ ‖v‖` of the rank-one matrix `u vᵀ`. -/
def rankOneSize (t : (ι → ℝ) × (ι → ℝ)) : ℝ := vecNorm t.1 * vecNorm t.2

theorem rankOneSize_nonneg (t : (ι → ℝ) × (ι → ℝ)) : 0 ≤ rankOneSize t :=
  mul_nonneg (vecNorm_nonneg _) (vecNorm_nonneg _)

/-- The matrix `∑ uᵢ vᵢᵀ` of a list of rank-one terms. -/
def rankOneSum (L : List ((ι → ℝ) × (ι → ℝ))) : Matrix ι ι ℝ :=
  (L.map fun t => Matrix.vecMulVec t.1 t.2).sum

/-- The total size `∑ ‖uᵢ‖ ‖vᵢ‖` of a list of rank-one terms. -/
def rankOneWeight (L : List ((ι → ℝ) × (ι → ℝ))) : ℝ :=
  (L.map rankOneSize).sum

omit [Fintype ι] in
@[simp] theorem rankOneSum_nil : rankOneSum ([] : List ((ι → ℝ) × (ι → ℝ))) = 0 := rfl

omit [Fintype ι] in
@[simp] theorem rankOneSum_cons (t : (ι → ℝ) × (ι → ℝ)) (L : List ((ι → ℝ) × (ι → ℝ))) :
    rankOneSum (t :: L) = Matrix.vecMulVec t.1 t.2 + rankOneSum L := by
  simp [rankOneSum]

omit [Fintype ι] in
theorem rankOneSum_append (L M : List ((ι → ℝ) × (ι → ℝ))) :
    rankOneSum (L ++ M) = rankOneSum L + rankOneSum M := by
  simp [rankOneSum]

@[simp] theorem rankOneWeight_nil : rankOneWeight ([] : List ((ι → ℝ) × (ι → ℝ))) = 0 := rfl

@[simp] theorem rankOneWeight_cons (t : (ι → ℝ) × (ι → ℝ)) (L : List ((ι → ℝ) × (ι → ℝ))) :
    rankOneWeight (t :: L) = rankOneSize t + rankOneWeight L := by
  simp [rankOneWeight]

theorem rankOneWeight_append (L M : List ((ι → ℝ) × (ι → ℝ))) :
    rankOneWeight (L ++ M) = rankOneWeight L + rankOneWeight M := by
  simp [rankOneWeight]

theorem rankOneWeight_nonneg (L : List ((ι → ℝ) × (ι → ℝ))) : 0 ≤ rankOneWeight L := by
  induction L with
  | nil => simp
  | cons t L ih => rw [rankOneWeight_cons]; exact add_nonneg (rankOneSize_nonneg t) ih

/-- **Low-rank remainder.** `R = ∑ uᵢ vᵢᵀ` with `∑ ‖uᵢ‖ ‖vᵢ‖ ≤ W`. A matrix of rank `r` whose
rank-one pieces are unit vectors satisfies `RemBound R r`. -/
def RemBound (R : Matrix ι ι ℝ) (W : ℝ) : Prop :=
  ∃ L : List ((ι → ℝ) × (ι → ℝ)), R = rankOneSum L ∧ rankOneWeight L ≤ W

theorem RemBound.nonneg {R : Matrix ι ι ℝ} {W : ℝ} (h : RemBound R W) : 0 ≤ W := by
  obtain ⟨L, -, hL⟩ := h
  exact (rankOneWeight_nonneg L).trans hL

theorem RemBound.mono {R : Matrix ι ι ℝ} {W W' : ℝ} (h : RemBound R W) (hW : W ≤ W') :
    RemBound R W' := by
  obtain ⟨L, hR, hL⟩ := h
  exact ⟨L, hR, hL.trans hW⟩

theorem remBound_zero : RemBound (0 : Matrix ι ι ℝ) 0 := ⟨[], rfl, le_rfl⟩

theorem remBound_vecMulVec (u v : ι → ℝ) :
    RemBound (Matrix.vecMulVec u v) (vecNorm u * vecNorm v) :=
  ⟨[(u, v)], by simp, by simp [rankOneSize]⟩

theorem RemBound.add {R S : Matrix ι ι ℝ} {W V : ℝ} (hR : RemBound R W) (hS : RemBound S V) :
    RemBound (R + S) (W + V) := by
  obtain ⟨L, rfl, hL⟩ := hR
  obtain ⟨M, rfl, hM⟩ := hS
  exact ⟨L ++ M, (rankOneSum_append L M).symm, by rw [rankOneWeight_append]; linarith⟩

theorem RemBound.neg {R : Matrix ι ι ℝ} {W : ℝ} (hR : RemBound R W) : RemBound (-R) W := by
  obtain ⟨L, rfl, hL⟩ := hR
  refine ⟨L.map fun t => (-t.1, t.2), ?_, ?_⟩
  · induction L with
    | nil => simp
    | cons t L ih =>
      simp only [List.map_cons, rankOneSum_cons, neg_add]
      rw [← ih (by
        have := rankOneSize_nonneg t
        rw [rankOneWeight_cons] at hL
        linarith)]
      congr 1
      ext i j
      simp [Matrix.vecMulVec_apply]
  · have : rankOneWeight (L.map fun t => (-t.1, t.2)) = rankOneWeight L := by
      simp only [rankOneWeight, List.map_map]
      congr 1
      apply List.map_congr_left
      intro t _
      simp [rankOneSize, vecNorm_neg]
    rw [this]
    exact hL

theorem RemBound.sub {R S : Matrix ι ι ℝ} {W V : ℝ} (hR : RemBound R W) (hS : RemBound S V) :
    RemBound (R - S) (W + V) := by
  rw [sub_eq_add_neg]
  exact hR.add hS.neg

theorem vecNorm_mulVec_le {A : Matrix ι ι ℝ} {a : ℝ} (hA : Quartet.matOpNormLe A a)
    (u : ι → ℝ) : vecNorm (A *ᵥ u) ≤ a * vecNorm u := by
  unfold vecNorm
  calc Real.sqrt ((A *ᵥ u) ⬝ᵥ (A *ᵥ u)) ≤ Real.sqrt (a ^ 2 * (u ⬝ᵥ u)) :=
        Real.sqrt_le_sqrt (hA.2 u)
    _ = a * Real.sqrt (u ⬝ᵥ u) := by
        rw [Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq hA.1]

/-- The Euclidean operator norm is invariant under transposition. -/
theorem matOpNormLe_transpose {A : Matrix ι ι ℝ} {a : ℝ} (hA : Quartet.matOpNormLe A a) :
    Quartet.matOpNormLe Aᵀ a := by
  refine ⟨hA.1, fun v => ?_⟩
  set w := Aᵀ *ᵥ v with hw
  have hww : w ⬝ᵥ w = v ⬝ᵥ (A *ᵥ w) := by
    change (Aᵀ *ᵥ v) ⬝ᵥ w = v ⬝ᵥ (A *ᵥ w)
    rw [Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec]
  have hcs := hA.abs_dotProduct_mulVec_le v w
  set s := Real.sqrt (w ⬝ᵥ w)
  set t := Real.sqrt (v ⬝ᵥ v)
  have hs : s ^ 2 = w ⬝ᵥ w := Real.sq_sqrt (Quartet.dotProduct_self_nonneg w)
  have ht : t ^ 2 = v ⬝ᵥ v := Real.sq_sqrt (Quartet.dotProduct_self_nonneg v)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have ht0 : 0 ≤ t := Real.sqrt_nonneg _
  have h1 : s ^ 2 ≤ a * t * s := by
    rw [hs, hww]
    calc v ⬝ᵥ (A *ᵥ w) ≤ |v ⬝ᵥ (A *ᵥ w)| := le_abs_self _
      _ ≤ a * t * s := hcs
  rw [← hs, ← ht]
  nlinarith [sq_nonneg (a * t - s), mul_nonneg hA.1 ht0]

theorem mul_vecMulVec_eq (A : Matrix ι ι ℝ) (u v : ι → ℝ) :
    A * Matrix.vecMulVec u v = Matrix.vecMulVec (A *ᵥ u) v := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct,
    Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ => by ring

theorem vecMulVec_mul_eq (B : Matrix ι ι ℝ) (u v : ι → ℝ) :
    Matrix.vecMulVec u v * B = Matrix.vecMulVec u (Bᵀ *ᵥ v) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct,
    Matrix.transpose_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by ring

theorem RemBound.mul_left {R A : Matrix ι ι ℝ} {W a : ℝ} (hR : RemBound R W)
    (hA : Quartet.matOpNormLe A a) : RemBound (A * R) (a * W) := by
  obtain ⟨L, rfl, hL⟩ := hR
  refine ⟨L.map fun t => (A *ᵥ t.1, t.2), ?_, ?_⟩
  · induction L with
    | nil => simp
    | cons t L ih =>
      simp only [List.map_cons, rankOneSum_cons, Matrix.mul_add, mul_vecMulVec_eq]
      rw [ih (by
        have := rankOneSize_nonneg t
        rw [rankOneWeight_cons] at hL
        linarith)]
  · have key : ∀ M : List ((ι → ℝ) × (ι → ℝ)),
        rankOneWeight (M.map fun t => (A *ᵥ t.1, t.2)) ≤ a * rankOneWeight M := by
      intro M
      induction M with
      | nil => simp
      | cons t M ih =>
        simp only [List.map_cons, rankOneWeight_cons, rankOneSize, mul_add]
        have h1 := vecNorm_mulVec_le hA t.1
        have h2 := vecNorm_nonneg t.2
        nlinarith
    exact (key L).trans (mul_le_mul_of_nonneg_left hL hA.1)

theorem RemBound.mul_right {R B : Matrix ι ι ℝ} {W b : ℝ} (hR : RemBound R W)
    (hB : Quartet.matOpNormLe B b) : RemBound (R * B) (W * b) := by
  have hBt := matOpNormLe_transpose hB
  obtain ⟨L, rfl, hL⟩ := hR
  refine ⟨L.map fun t => (t.1, Bᵀ *ᵥ t.2), ?_, ?_⟩
  · induction L with
    | nil => simp
    | cons t L ih =>
      simp only [List.map_cons, rankOneSum_cons, Matrix.add_mul, vecMulVec_mul_eq]
      rw [ih (by
        have := rankOneSize_nonneg t
        rw [rankOneWeight_cons] at hL
        linarith)]
  · have key : ∀ M : List ((ι → ℝ) × (ι → ℝ)),
        rankOneWeight (M.map fun t => (t.1, Bᵀ *ᵥ t.2)) ≤ rankOneWeight M * b := by
      intro M
      induction M with
      | nil => simp
      | cons t M ih =>
        simp only [List.map_cons, rankOneWeight_cons, rankOneSize, add_mul]
        have h1 := vecNorm_mulVec_le hBt t.2
        have h2 := vecNorm_nonneg t.1
        nlinarith
    exact (key L).trans (mul_le_mul_of_nonneg_right hL hB.1)

theorem trace_vecMulVec (u v : ι → ℝ) : (Matrix.vecMulVec u v).trace = u ⬝ᵥ v := by
  simp [Matrix.trace, Matrix.vecMulVec_apply, dotProduct]

/-- The trace of a low-rank remainder is at most its weight. -/
theorem RemBound.abs_trace_le {R : Matrix ι ι ℝ} {W : ℝ} (hR : RemBound R W) :
    |R.trace| ≤ W := by
  obtain ⟨L, rfl, hL⟩ := hR
  refine le_trans ?_ hL
  clear hL
  induction L with
  | nil => simp
  | cons t L ih =>
    rw [rankOneSum_cons, Matrix.trace_add, rankOneWeight_cons, trace_vecMulVec]
    have h1 : |t.1 ⬝ᵥ t.2| ≤ rankOneSize t := Quartet.abs_dotProduct_le_sqrt t.1 t.2
    exact (abs_add_le _ _).trans (add_le_add h1 ih)

/-- **Trace of a sandwiched remainder**: `|tr(A R B)| ≤ ‖A‖ W ‖B‖`. -/
theorem RemBound.abs_trace_mul_mul_le {R A B : Matrix ι ι ℝ} {W a b : ℝ} (hR : RemBound R W)
    (hA : Quartet.matOpNormLe A a) (hB : Quartet.matOpNormLe B b) :
    |(A * R * B).trace| ≤ a * W * b :=
  ((hR.mul_left hA).mul_right hB).abs_trace_le

/-- Normalized form: `|tr(A R B)| / |ι| ≤ ‖A‖ W ‖B‖ / |ι|`. -/
theorem RemBound.abs_normTrace_mul_mul_le {R A B : Matrix ι ι ℝ} {W a b : ℝ}
    (hR : RemBound R W) (hA : Quartet.matOpNormLe A a) (hB : Quartet.matOpNormLe B b) :
    |(A * R * B).trace / (Fintype.card ι : ℝ)| ≤ a * W * b / (Fintype.card ι : ℝ) := by
  rw [abs_div, Nat.abs_cast]
  exact div_le_div_of_nonneg_right (hR.abs_trace_mul_mul_le hA hB) (Nat.cast_nonneg _)

/-- A `0/1` indicator vector with at most one nonzero entry has norm at most one. -/
theorem vecNorm_indicator_le_one (P : ι → Prop) [DecidablePred P]
    (hP : ∀ x y, P x → P y → x = y) :
    vecNorm (fun x => if P x then (1 : ℝ) else 0) ≤ 1 := by
  unfold vecNorm
  rw [Real.sqrt_le_one]
  by_cases h : ∃ x₀, P x₀
  · obtain ⟨x₀, hx₀⟩ := h
    simp only [dotProduct]
    rw [Finset.sum_eq_single x₀]
    · simp [hx₀]
    · intro x _ hx
      have : ¬ P x := fun hPx => hx (hP x x₀ hPx hx₀)
      simp [this]
    · intro h; exact absurd (Finset.mem_univ x₀) h
  · push Not at h
    simp [dotProduct, h]

end LowRank

/-! ## Section 2: the punctures `0, ∞` of `Kˣ ⊆ ℙ¹(K)` -/

section Puncture

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

theorem sum_units_eq_sum_erase (g : K → ℝ) :
    ∑ x : Kˣ, g x = ∑ x ∈ Finset.univ.erase (0 : K), g x := by
  refine Finset.sum_bij (fun u _ => (u : K)) (fun u _ => ?_) (fun a _ b _ h => Units.ext h)
    (fun x hx => ⟨Units.mk0 x (Finset.ne_of_mem_erase hx), Finset.mem_univ _, rfl⟩)
    (fun _ _ => rfl)
  exact Finset.mem_erase.mpr ⟨u.ne_zero, Finset.mem_univ _⟩

/-- **Puncture decomposition.** The sum over `ℙ¹(K) = Option K` is the sum over the two punctures
`∞ = none`, `0 = some 0` and over the torus `Kˣ`. -/
theorem sum_option_eq_punct (f : Option K → ℝ) :
    ∑ w : Option K, f w = f none + f (some 0) + ∑ x : Kˣ, f (some (x : K)) := by
  rw [Fintype.sum_option, add_assoc, sum_units_eq_sum_erase (fun x => f (some x))]
  congr 1
  exact (Finset.add_sum_erase _ (fun x => f (some x)) (Finset.mem_univ 0)).symm

theorem card_units_eq_sub_one : (Fintype.card Kˣ : ℝ) = (Fintype.card K : ℝ) - 1 := by
  rw [Fintype.card_units, Nat.cast_sub Fintype.card_pos, Nat.cast_one]

/-! ### The conference step: `U² = 1 - confRem` with `confRem` of rank two -/

/-- The column `x ↦ U(x, w)` of the projective conference operator at `w`, restricted to `Kˣ`. -/
def punctCol (K : Type*) [Field K] [Fintype K] [DecidableEq K] (w : Option K) : Kˣ → ℝ :=
  fun x => Spectral.projU K (some (x : K)) w

/-- The row `y ↦ U(w, y)` of the projective conference operator at `w`, restricted to `Kˣ`. -/
def punctRow (K : Type*) [Field K] [Fintype K] [DecidableEq K] (w : Option K) : Kˣ → ℝ :=
  fun y => Spectral.projU K w (some (y : K))

/-- The puncture remainder of the conference step:
`confRem(x, y) = U(x, 0) U(0, y) + U(x, ∞) U(∞, y)`, a matrix of rank at most two. -/
def confRem (K : Type*) [Field K] [Fintype K] [DecidableEq K] : Matrix Kˣ Kˣ ℝ :=
  Matrix.vecMulVec (punctCol K (some 0)) (punctRow K (some 0)) +
    Matrix.vecMulVec (punctCol K none) (punctRow K none)

/-- **`U² = 1` on `Kˣ` up to the punctures**: `confTorusOp² = 1 - confRem`. -/
theorem confTorusOp_mul_self (hq : Fintype.card K % 4 = 1) :
    confTorusOp K * confTorusOp K = 1 - confRem K := by
  ext x y
  have h := congrFun (congrFun (Spectral.projU_mul_self hq) (some (x : K))) (some (y : K))
  rw [Matrix.mul_apply, sum_option_eq_punct] at h
  have hone : (1 : Matrix (Option K) (Option K) ℝ) (some (x : K)) (some (y : K)) =
      (1 : Matrix Kˣ Kˣ ℝ) x y := by
    by_cases hxy : x = y
    · subst hxy
      simp
    · have hne : (some (x : K)) ≠ some (y : K) := fun h => hxy (Units.ext (Option.some.inj h))
      rw [Matrix.one_apply_ne hne, Matrix.one_apply_ne hxy]
  rw [hone] at h
  simp only [Matrix.mul_apply, confTorusOp, Matrix.submatrix_apply, Matrix.sub_apply, confRem,
    Matrix.add_apply, Matrix.vecMulVec_apply, punctCol, punctRow]
  linarith

theorem sum_units_projU_sq_le_one (hq : Fintype.card K % 4 = 1) (w : Option K) :
    ∑ x : Kˣ, Spectral.projU K (some (x : K)) w ^ 2 ≤ 1 := by
  have h := congrFun (congrFun (Spectral.projU_mul_self hq) w) w
  rw [Matrix.mul_apply, sum_option_eq_punct, Matrix.one_apply_eq] at h
  have hs : ∀ v, Spectral.projU K w v = Spectral.projU K v w := fun v =>
    (Spectral.projU_isSymm hq).apply v w
  rw [hs none, hs (some 0)] at h
  have hsum : ∑ x : Kˣ, Spectral.projU K w (some (x : K)) * Spectral.projU K (some (x : K)) w =
      ∑ x : Kˣ, Spectral.projU K (some (x : K)) w ^ 2 :=
    Finset.sum_congr rfl fun x _ => by rw [hs, sq]
  rw [hsum] at h
  nlinarith [sq_nonneg (Spectral.projU K none w), sq_nonneg (Spectral.projU K (some 0) w)]

theorem vecNorm_punctCol_le_one (hq : Fintype.card K % 4 = 1) (w : Option K) :
    vecNorm (punctCol K w) ≤ 1 := by
  unfold vecNorm
  rw [Real.sqrt_le_one]
  simpa [dotProduct, punctCol, sq] using sum_units_projU_sq_le_one hq w

theorem punctRow_eq_punctCol (hq : Fintype.card K % 4 = 1) (w : Option K) :
    punctRow K w = punctCol K w := by
  funext y
  exact (Spectral.projU_isSymm hq).apply (some (y : K)) w

/-- The conference puncture remainder is a sum of two rank-one matrices of unit size. -/
theorem remBound_confRem (hq : Fintype.card K % 4 = 1) : RemBound (confRem K) 2 := by
  have h₀ := vecNorm_punctCol_le_one hq (some 0)
  have hinf := vecNorm_punctCol_le_one hq none
  have n₀ := vecNorm_nonneg (punctCol K (some 0))
  have ninf := vecNorm_nonneg (punctCol K none)
  refine ((remBound_vecMulVec _ _).add (remBound_vecMulVec _ _)).mono ?_
  rw [punctRow_eq_punctCol hq, punctRow_eq_punctCol hq]
  nlinarith

/-- Every entry of the normalized conference operator is at most `q^{-1/2}`. -/
theorem abs_projU_le (hq : Fintype.card K % 4 = 1) (u v : Option K) :
    |Spectral.projU K u v| ≤ 1 / Real.sqrt (Fintype.card K : ℝ) := by
  have hC : |Spectral.projConfR K u v| ≤ 1 := by
    by_cases huv : u = v
    · subst huv
      rw [Spectral.projConfR_diag hq]
      norm_num
    · have h := Spectral.projConfR_sq_eq_one_of_ne hq huv
      exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  rw [Spectral.projU, Matrix.smul_apply, smul_eq_mul, abs_mul,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / Real.sqrt (Fintype.card K : ℝ))]
  exact mul_le_of_le_one_right (by positivity) hC

/-- **Entrywise bound** `|confRem(x, y)| ≤ 2 / q`. -/
theorem abs_confRem_apply_le (hq : Fintype.card K % 4 = 1) (x y : Kˣ) :
    |confRem K x y| ≤ 2 / (Fintype.card K : ℝ) := by
  set s := 1 / Real.sqrt (Fintype.card K : ℝ) with hs
  have hs2 : s * s = 1 / (Fintype.card K : ℝ) := by
    rw [hs, div_mul_div_comm, one_mul, Real.mul_self_sqrt (Nat.cast_nonneg _)]
  have hs0 : 0 ≤ s := by positivity
  simp only [confRem, Matrix.add_apply, Matrix.vecMulVec_apply, punctCol, punctRow]
  have h1 := abs_projU_le hq (some (x : K)) (some 0)
  have h2 := abs_projU_le hq (some 0) (some (y : K))
  have h3 := abs_projU_le hq (some (x : K)) none
  have h4 := abs_projU_le hq none (some (y : K))
  rw [← hs] at h1 h2 h3 h4
  calc |Spectral.projU K (some (x : K)) (some 0) * Spectral.projU K (some 0) (some (y : K)) +
        Spectral.projU K (some (x : K)) none * Spectral.projU K none (some (y : K))|
      ≤ |Spectral.projU K (some (x : K)) (some 0)| * |Spectral.projU K (some 0) (some (y : K))| +
        |Spectral.projU K (some (x : K)) none| * |Spectral.projU K none (some (y : K))| := by
        rw [← abs_mul, ← abs_mul]
        exact abs_add_le _ _
    _ ≤ s * s + s * s :=
        add_le_add (mul_le_mul h1 h2 (abs_nonneg _) hs0) (mul_le_mul h3 h4 (abs_nonneg _) hs0)
    _ = 2 / (Fintype.card K : ℝ) := by rw [hs2]; ring

/-- **Normalized trace cost of `U² = 1`**: for bounded `A, B` on `Kˣ`,
`|tr(A confRem B)| / |Kˣ| ≤ 2 ‖A‖ ‖B‖ / (q - 1)`. -/
theorem abs_normTrace_confRem_le (hq : Fintype.card K % 4 = 1) {A B : Matrix Kˣ Kˣ ℝ} {a b : ℝ}
    (hA : Quartet.matOpNormLe A a) (hB : Quartet.matOpNormLe B b) :
    |(A * confRem K * B).trace / (Fintype.card Kˣ : ℝ)| ≤
      2 * a * b / ((Fintype.card K : ℝ) - 1) := by
  have h := (remBound_confRem hq).abs_normTrace_mul_mul_le hA hB
  rw [card_units_eq_sub_one] at h ⊢
  exact h.trans_eq (by ring)

/-! ### The mask group: `d₁² = 1` fails only at `x = 1` -/

/-- The rank-one matrix `E₁₁` of the point `x = 1` of `Kˣ`, the zero of `d₁(x) = χ(1 - x)`. -/
def unitPunct (K : Type*) [Field K] [Fintype K] [DecidableEq K] : Matrix Kˣ Kˣ ℝ :=
  Matrix.vecMulVec (fun x : Kˣ => if x = 1 then (1 : ℝ) else 0)
    (fun x : Kˣ => if x = 1 then (1 : ℝ) else 0)

theorem remBound_unitPunct : RemBound (unitPunct K) 1 := by
  have h := vecNorm_indicator_le_one (fun x : Kˣ => x = 1) (fun x y hx hy => hx.trans hy.symm)
  refine (remBound_vecMulVec _ _).mono ?_
  have h0 := vecNorm_nonneg (fun x : Kˣ => if x = 1 then (1 : ℝ) else 0)
  nlinarith

theorem ite_mul_ite_bool (a : ℝ) (b c : Bool) :
    (if b then a else 1) * (if c then a else 1) =
      (if xor b c then a else 1) * (if b && c then a * a else 1) := by
  cases b <;> cases c <;> simp

theorem quadraticChar_mul_self_unit (z : K) (hz : z ≠ 0) :
    (quadraticChar K z : ℝ) * (quadraticChar K z : ℝ) = 1 := by
  have h := quadraticChar_sq_one hz
  have h' : ((quadraticChar K z : ℤ) : ℝ) ^ 2 = 1 := by exact_mod_cast h
  rw [← sq]
  exact h'

theorem maskVal_mul_maskVal (b₀ b₁ c₀ c₁ : Bool) (x : Kˣ) :
    maskVal K b₀ b₁ x * maskVal K c₀ c₁ x =
      maskVal K (xor b₀ c₀) (xor b₁ c₁) x - (if (b₁ && c₁) = true ∧ x = 1 then 1 else 0) := by
  unfold maskVal
  set a := (quadraticChar K (x : K) : ℝ)
  set e := (quadraticChar K (1 - (x : K)) : ℝ)
  have ha : a * a = 1 := quadraticChar_mul_self_unit _ x.ne_zero
  have e1 : (if b₀ then a else 1) * (if b₁ then e else 1) *
      ((if c₀ then a else 1) * (if c₁ then e else 1)) =
      ((if b₀ then a else 1) * (if c₀ then a else 1)) *
        ((if b₁ then e else 1) * (if c₁ then e else 1)) := by ring
  rw [e1, ite_mul_ite_bool, ite_mul_ite_bool, ha, ite_self, mul_one]
  by_cases hx : x = 1
  · have hx' : (x : K) = 1 := by rw [hx, Units.val_one]
    have he : e = 0 := by simp [e, hx']
    have ha1 : a = 1 := by simp [a, hx']
    rw [he, ha1]
    cases b₀ <;> cases c₀ <;> cases b₁ <;> cases c₁ <;> simp [hx]
  · have hx' : (1 - (x : K)) ≠ 0 := fun h =>
      hx (Units.ext (by rw [Units.val_one]; exact (sub_eq_zero.mp h).symm))
    have he : e * e = 1 := quadraticChar_mul_self_unit _ hx'
    rw [he, ite_self, mul_one]
    simp [hx]

/-- **Mask products on `Kˣ`**: `maskMat (b₀, b₁) maskMat (c₀, c₁) = maskMat (b₀ ⊕ c₀, b₁ ⊕ c₁)`
exactly, except that when both masks carry `d₁` the product loses the entry at `x = 1`. -/
theorem maskMat_mul_maskMat (b₀ b₁ c₀ c₁ : Bool) :
    maskMat K b₀ b₁ * maskMat K c₀ c₁ =
      maskMat K (xor b₀ c₀) (xor b₁ c₁) - (if b₁ && c₁ then unitPunct K else 0) := by
  ext x y
  rw [maskMat, maskMat, Matrix.diagonal_mul_diagonal, maskMat, Matrix.sub_apply]
  by_cases hxy : x = y
  · subst hxy
    rw [Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq, maskVal_mul_maskVal]
    cases hb : (b₁ && c₁) <;> by_cases hx : x = 1 <;>
      simp [unitPunct, Matrix.vecMulVec_apply, hx]
  · rw [Matrix.diagonal_apply_ne _ hxy, Matrix.diagonal_apply_ne _ hxy]
    have h0 : unitPunct K x y = 0 := by
      simp only [unitPunct, Matrix.vecMulVec_apply]
      by_cases hx : x = 1
      · have hy : y ≠ 1 := fun hy => hxy (hx.trans hy.symm)
        simp [hy]
      · simp [hx]
    cases b₁ && c₁ <;> simp [h0]

theorem remBound_maskRem (b₁ c₁ : Bool) :
    RemBound (if b₁ && c₁ then unitPunct K else 0) 1 := by
  split_ifs
  · exact remBound_unitPunct
  · exact remBound_zero.mono zero_le_one

/-! ### Mark permutations: `R_{π₁} R_{π₂} = R_{π₁ π₂}` up to the points sent to `0, ∞` -/

/-- The indicator of the torus point equal to the projective point `w` (zero at a puncture). -/
def hitVec (K : Type*) [Field K] [Fintype K] [DecidableEq K] (w : Option K) : Kˣ → ℝ :=
  fun x => if w = some (x : K) then 1 else 0

/-- The indicator of the torus points sent to the projective point `w` by `R_π`. -/
def preVec (K : Type*) [Field K] [Fintype K] [DecidableEq K] (π : Equiv.Perm (Fin 3))
    (w : Option K) : Kˣ → ℝ :=
  fun y => if Spectral.pgl2Act (Quartet.permPGL (K := K) π) (some (y : K)) = w then 1 else 0

/-- The puncture remainder of a product of two mark permutations: the paths through `0` or `∞`. -/
def permRem (K : Type*) [Field K] [Fintype K] [DecidableEq K] (π₁ π₂ : Equiv.Perm (Fin 3)) :
    Matrix Kˣ Kˣ ℝ :=
  Matrix.vecMulVec (hitVec K (Spectral.pgl2Act (Quartet.permPGL (K := K) π₁) (some 0)))
      (preVec K π₂ (some 0)) +
    Matrix.vecMulVec (hitVec K (Spectral.pgl2Act (Quartet.permPGL (K := K) π₁) none))
      (preVec K π₂ none)

/-- **Mark-permutation products on `Kˣ`**: `R_{π₁} R_{π₂} = R_{π₁ π₂} - permRem π₁ π₂`. -/
theorem permTorusMat_mul_permTorusMat (π₁ π₂ : Equiv.Perm (Fin 3)) :
    permTorusMat K π₁ * permTorusMat K π₂ = permTorusMat K (π₁ * π₂) - permRem K π₁ π₂ := by
  ext x y
  have hfull : ∑ w : Option K,
      (if Spectral.pgl2Act (Quartet.permPGL (K := K) π₁) w = some (x : K) then (1 : ℝ) else 0) *
        (if Spectral.pgl2Act (Quartet.permPGL (K := K) π₂) (some (y : K)) = w then 1 else 0) =
      if Spectral.pgl2Act (Quartet.permPGL (K := K) π₁)
        (Spectral.pgl2Act (Quartet.permPGL (K := K) π₂) (some (y : K))) = some (x : K)
      then 1 else 0 := by
    rw [Finset.sum_eq_single (Spectral.pgl2Act (Quartet.permPGL (K := K) π₂) (some (y : K)))]
    · simp
    · intro w _ hw
      simp [Ne.symm hw]
    · intro h
      exact absurd (Finset.mem_univ _) h
  rw [sum_option_eq_punct] at hfull
  have hcomp : Spectral.pgl2Act (Quartet.permPGL (K := K) π₁)
      (Spectral.pgl2Act (Quartet.permPGL (K := K) π₂) (some (y : K))) =
      Spectral.pgl2Act (Quartet.permPGL (K := K) (π₁ * π₂)) (some (y : K)) := by
    rw [Quartet.permPGL_mul, Spectral.pgl2Act_mul]
  rw [hcomp] at hfull
  simp only [permTorusMat, Matrix.mul_apply, Matrix.of_apply, Matrix.sub_apply, permRem,
    Matrix.add_apply, Matrix.vecMulVec_apply, hitVec, preVec]
  rw [← hfull]
  ring

theorem vecNorm_hitVec_le_one (w : Option K) : vecNorm (hitVec K w) ≤ 1 :=
  vecNorm_indicator_le_one (fun x : Kˣ => w = some (x : K))
    (fun _ _ hx hy => Units.ext (Option.some.inj (hx.symm.trans hy)))

theorem vecNorm_preVec_le_one (π : Equiv.Perm (Fin 3)) (w : Option K) :
    vecNorm (preVec K π w) ≤ 1 :=
  vecNorm_indicator_le_one
    (fun y : Kˣ => Spectral.pgl2Act (Quartet.permPGL (K := K) π) (some (y : K)) = w)
    (fun _ _ hx hy => Units.ext (Option.some.inj
      ((Spectral.pgl2Act_bijective (Quartet.permPGL (K := K) π)).1 (hx.trans hy.symm))))

/-- The permutation puncture remainder is a sum of two rank-one `0/1` matrices. -/
theorem remBound_permRem (π₁ π₂ : Equiv.Perm (Fin 3)) : RemBound (permRem K π₁ π₂) 2 := by
  have h1 := vecNorm_hitVec_le_one (Spectral.pgl2Act (Quartet.permPGL (K := K) π₁) (some 0))
  have h2 := vecNorm_preVec_le_one (K := K) π₂ (some 0)
  have h3 := vecNorm_hitVec_le_one (Spectral.pgl2Act (Quartet.permPGL (K := K) π₁) none)
  have h4 := vecNorm_preVec_le_one (K := K) π₂ none
  have n1 := vecNorm_nonneg (hitVec K (Spectral.pgl2Act (Quartet.permPGL (K := K) π₁) (some 0)))
  have n2 := vecNorm_nonneg (preVec K π₂ (some 0))
  have n3 := vecNorm_nonneg (hitVec K (Spectral.pgl2Act (Quartet.permPGL (K := K) π₁) none))
  have n4 := vecNorm_nonneg (preVec K π₂ none)
  refine ((remBound_vecMulVec _ _).add (remBound_vecMulVec _ _)).mono ?_
  nlinarith

end Puncture

/-! ## Section 3: exact relations of the inversion `R_j` on `Kˣ` -/

section Inversion

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

/-- The inversion permutation `R_j`, `j = swap 0 1`, which fixes the mark `1` and swaps `0, ∞`. -/
abbrev permJ : Equiv.Perm (Fin 3) := Equiv.swap 0 1

/-- `R_j` acts on the full torus as `x ↦ x⁻¹`, with no puncture. -/
theorem permTorusMat_permJ_apply (x y : Kˣ) :
    permTorusMat K permJ x y = if x = y⁻¹ then 1 else 0 := by
  simp only [permTorusMat, Matrix.of_apply,
    Row5SineDiagonalization.pgl2Act_swap01_some (y : K) y.ne_zero, Option.some_inj]
  by_cases h : x = y⁻¹
  · subst h
    simp [Units.val_inv_eq_inv_val]
  · have h' : ¬ (y : K)⁻¹ = (x : K) := fun h' =>
      h (Units.ext (by rw [Units.val_inv_eq_inv_val]; exact h'.symm))
    simp [h, h']

theorem permJ_mul_apply (M : Matrix Kˣ Kˣ ℝ) (x z : Kˣ) :
    (permTorusMat K permJ * M) x z = M x⁻¹ z := by
  rw [Matrix.mul_apply, Finset.sum_eq_single x⁻¹]
  · simp [permTorusMat_permJ_apply]
  · intro w _ hw
    have : x ≠ w⁻¹ := fun h => hw (by rw [h, inv_inv])
    simp [permTorusMat_permJ_apply, this]
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem mul_permJ_apply (M : Matrix Kˣ Kˣ ℝ) (z y : Kˣ) :
    (M * permTorusMat K permJ) z y = M z y⁻¹ := by
  rw [Matrix.mul_apply, Finset.sum_eq_single y⁻¹]
  · simp [permTorusMat_permJ_apply]
  · intro w _ hw
    simp [permTorusMat_permJ_apply, hw]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- Conjugation by `R_j` is the substitution `(x, y) ↦ (x⁻¹, y⁻¹)`. -/
theorem permJ_conj_apply (M : Matrix Kˣ Kˣ ℝ) (x y : Kˣ) :
    (permTorusMat K permJ * M * permTorusMat K permJ) x y = M x⁻¹ y⁻¹ := by
  rw [mul_permJ_apply, permJ_mul_apply]

/-- `R_j² = 1` exactly on `Kˣ`. -/
theorem permJ_mul_permJ : permTorusMat K permJ * permTorusMat K permJ = 1 := by
  ext x y
  rw [permJ_mul_apply, permTorusMat_permJ_apply, Matrix.one_apply]
  simp

omit [Fintype K] [DecidableEq K] in
theorem permPGL_one : Quartet.permPGL (K := K) 1 = 1 := by
  have h := Quartet.permPGL_mul (K := K) 1 1
  rw [mul_one] at h
  have h2 := congrArg (fun g => (Quartet.permPGL (K := K) 1)⁻¹ * g) h
  simpa using h2.symm

/-- The identity permutation acts as the identity on `Kˣ`. -/
theorem permTorusMat_one : permTorusMat K 1 = 1 := by
  ext x y
  simp only [permTorusMat, Matrix.of_apply, permPGL_one, Spectral.pgl2Act_one, Option.some_inj,
    Matrix.one_apply]
  by_cases h : x = y
  · subst h
    simp
  · have h' : ¬ (y : K) = (x : K) := fun h' => h (Units.ext h'.symm)
    simp [h, h']

theorem quadraticChar_inv_real (z : K) (hz : z ≠ 0) :
    (quadraticChar K z⁻¹ : ℝ) = (quadraticChar K z : ℝ) := by
  have h1 : (quadraticChar K z : ℝ) * (quadraticChar K z⁻¹ : ℝ) = 1 := by
    have : quadraticChar K z * quadraticChar K z⁻¹ = 1 := by
      rw [← map_mul, mul_inv_cancel₀ hz, map_one]
    exact_mod_cast this
  have h2 := quadraticChar_mul_self_unit z hz
  calc (quadraticChar K z⁻¹ : ℝ)
      = (quadraticChar K z : ℝ) * (quadraticChar K z : ℝ) * (quadraticChar K z⁻¹ : ℝ) := by
        rw [h2, one_mul]
    _ = (quadraticChar K z : ℝ) := by rw [mul_assoc, h1, mul_one]

/-- `d₀(x⁻¹) = d₀(x)` and `d₁(x⁻¹) = d₀(x) d₁(x)` (using `χ(-1) = 1`). -/
theorem maskVal_inv (hq : Fintype.card K % 4 = 1) (b₀ b₁ : Bool) (x : Kˣ) :
    maskVal K b₀ b₁ x⁻¹ = maskVal K (xor b₀ b₁) b₁ x := by
  unfold maskVal
  rw [Units.val_inv_eq_inv_val, quadraticChar_inv_real _ x.ne_zero]
  have hx := x.ne_zero
  have he : (quadraticChar K (1 - (x : K)⁻¹) : ℝ) =
      (quadraticChar K (1 - (x : K)) : ℝ) * (quadraticChar K (x : K) : ℝ) := by
    have h1 : 1 - (x : K)⁻¹ = ((x : K) - 1) * (x : K)⁻¹ := by field_simp
    rw [h1, map_mul, Basic.quadraticChar_sub_comm hq, Int.cast_mul,
      quadraticChar_inv_real _ hx]
  rw [he]
  have ha := quadraticChar_mul_self_unit (x : K) hx
  set a := (quadraticChar K (x : K) : ℝ)
  set e := (quadraticChar K (1 - (x : K)) : ℝ)
  cases b₀ <;> cases b₁ <;>
    simp only [Bool.false_eq_true, ↓reduceIte, one_mul, mul_one, Bool.bne_true, Bool.not_false,
      bne_self_eq_false, Bool.bne_false] <;>
    first | ring1 | linear_combination e * ha

/-- **Exact mask conjugation by `R_j`**: `R_j (d₀^{b₀} d₁^{b₁}) R_j = d₀^{b₀ ⊕ b₁} d₁^{b₁}`. -/
theorem permJ_maskMat_permJ (hq : Fintype.card K % 4 = 1) (b₀ b₁ : Bool) :
    permTorusMat K permJ * maskMat K b₀ b₁ * permTorusMat K permJ =
      maskMat K (xor b₀ b₁) b₁ := by
  ext x y
  rw [permJ_conj_apply, maskMat, maskMat]
  by_cases h : x = y
  · subst h
    rw [Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq, maskVal_inv hq]
  · have h' : x⁻¹ ≠ y⁻¹ := fun h' => h (inv_injective h')
    rw [Matrix.diagonal_apply_ne _ h, Matrix.diagonal_apply_ne _ h']

theorem confTorusOp_apply (hq : Fintype.card K % 4 = 1) (x y : Kˣ) :
    confTorusOp K x y =
      1 / Real.sqrt (Fintype.card K : ℝ) * (quadraticChar K ((x : K) - (y : K)) : ℝ) := by
  simp only [confTorusOp, Matrix.submatrix_apply, Spectral.projU, Matrix.smul_apply,
    smul_eq_mul, Spectral.projConfR_some_some hq]

/-- **Exact conference conjugation by `R_j`**: `R_j U R_j = d₀ U d₀` on `Kˣ`, with no puncture
error, since inversion preserves `Kˣ`. -/
theorem permJ_confTorusOp_permJ (hq : Fintype.card K % 4 = 1) :
    permTorusMat K permJ * confTorusOp K * permTorusMat K permJ =
      maskMat K true false * confTorusOp K * maskMat K true false := by
  ext x y
  rw [permJ_conj_apply, maskMat, Matrix.mul_diagonal, Matrix.diagonal_mul, confTorusOp_apply hq,
    confTorusOp_apply hq]
  simp only [maskVal, ite_true, Bool.false_eq_true, ite_false, mul_one]
  have hx := x.ne_zero
  have hy := y.ne_zero
  have h1 : ((x⁻¹ : Kˣ) : K) - ((y⁻¹ : Kˣ) : K) =
      ((y : K) - (x : K)) * (x : K)⁻¹ * (y : K)⁻¹ := by
    rw [Units.val_inv_eq_inv_val, Units.val_inv_eq_inv_val]
    field_simp
  rw [h1, map_mul, map_mul, Basic.quadraticChar_sub_comm hq, Int.cast_mul, Int.cast_mul,
    quadraticChar_inv_real _ hx, quadraticChar_inv_real _ hy]
  ring

end Inversion

/-! ## Section 4: local rewriting of deterministic gaps and the master comparison -/

section Rewriting

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

/-- The local relations of the deterministic letters that hold exactly on `ℙ¹(K)`:
`U U = 1`, the mask-group product, the permutation-group product, `R_1 = 1`, and conjugation
of masks and of `U` by the inversion `R_j` (`paper.tex`, before `lem:rule`: `j` sends
`(d₀, d₁, U)` to `(d₀, d₀ d₁, d₀ U d₀)`). The last three hold exactly on `Kˣ` as well. -/
inductive DetRel : List DetLetter → List DetLetter → Prop
  | conf : DetRel [.confStep, .confStep] []
  | mask (b₀ b₁ c₀ c₁ : Bool) :
      DetRel [.mask b₀ b₁, .mask c₀ c₁] [.mask (xor b₀ c₀) (xor b₁ c₁)]
  | perm (π₁ π₂ : Equiv.Perm (Fin 3)) : DetRel [.perm π₁, .perm π₂] [.perm (π₁ * π₂)]
  | permOne : DetRel [.perm 1] []
  | jMask (b₀ b₁ : Bool) :
      DetRel [.perm permJ, .mask b₀ b₁, .perm permJ] [.mask (xor b₀ b₁) b₁]
  | jConf :
      DetRel [.perm permJ, .confStep, .perm permJ] [.mask true false, .confStep, .mask true false]

/-- `DetSteps n g g'`: the gap `g` rewrites to `g'` by `n` applications of `DetRel` inside
arbitrary context. -/
inductive DetSteps : ℕ → List DetLetter → List DetLetter → Prop
  | refl (g : List DetLetter) : DetSteps 0 g g
  | step {n : ℕ} {pre l r suf g' : List DetLetter} :
      DetRel l r → DetSteps n (pre ++ r ++ suf) g' → DetSteps (n + 1) (pre ++ l ++ suf) g'

theorem DetSteps.trans {m n : ℕ} {g g' g'' : List DetLetter} (h₁ : DetSteps m g g')
    (h₂ : DetSteps n g' g'') : DetSteps (m + n) g g'' := by
  induction h₁ with
  | refl => simpa using h₂
  | step hr _ ih =>
    rw [Nat.add_right_comm]
    exact DetSteps.step hr (ih h₂)

theorem DetSteps.single {pre l r suf : List DetLetter} (h : DetRel l r) :
    DetSteps 1 (pre ++ l ++ suf) (pre ++ r ++ suf) :=
  DetSteps.step h (DetSteps.refl _)

/-- Every deterministic letter on `Kˣ` has operator norm at most one. -/
theorem matOpNormLe_evalDetLetter (hq : Fintype.card K % 4 = 1) (l : DetLetter) :
    Quartet.matOpNormLe (evalDetLetter K l) 1 := by
  cases l with
  | mask b₀ b₁ => exact matOpNormLe_maskMat K b₀ b₁
  | perm π => exact matOpNormLe_permTorusMat K π
  | confStep => exact matOpNormLe_confTorusOp hq

/-- Every deterministic path on `Kˣ` has operator norm at most one. -/
theorem matOpNormLe_evalDetPath (hq : Fintype.card K % 4 = 1) (g : List DetLetter) :
    Quartet.matOpNormLe (evalOpenPath K hq (g.map OpenLetter.det)) 1 := by
  induction g with
  | nil => exact Quartet.matOpNormLe_one
  | cons l g ih =>
    simpa [evalOpenPath, evalOpenLetter] using
      Quartet.matOpNormLe_mul (matOpNormLe_evalDetLetter hq l) ih

/-- Each local relation costs a remainder of weight at most two. -/
theorem remBound_detRel (hq : Fintype.card K % 4 = 1) {l r : List DetLetter} (h : DetRel l r) :
    RemBound (evalOpenPath K hq (l.map OpenLetter.det) - evalOpenPath K hq (r.map OpenLetter.det))
      2 := by
  cases h with
  | conf =>
    have e : evalOpenPath K hq ([DetLetter.confStep, .confStep].map OpenLetter.det) -
        evalOpenPath K hq (([] : List DetLetter).map OpenLetter.det) = -confRem K := by
      simp only [List.map_cons, List.map_nil, evalOpenPath, evalOpenLetter, evalDetLetter,
        Matrix.mul_one, confTorusOp_mul_self hq]
      abel
    rw [e]
    exact (remBound_confRem hq).neg
  | mask b₀ b₁ c₀ c₁ =>
    have e : evalOpenPath K hq ([DetLetter.mask b₀ b₁, .mask c₀ c₁].map OpenLetter.det) -
        evalOpenPath K hq ([DetLetter.mask (xor b₀ c₀) (xor b₁ c₁)].map OpenLetter.det) =
        -(if b₁ && c₁ then unitPunct K else 0) := by
      simp only [List.map_cons, List.map_nil, evalOpenPath, evalOpenLetter, evalDetLetter,
        Matrix.mul_one, maskMat_mul_maskMat]
      abel
    rw [e]
    exact (remBound_maskRem b₁ c₁).neg.mono (by norm_num)
  | perm π₁ π₂ =>
    have e : evalOpenPath K hq ([DetLetter.perm π₁, .perm π₂].map OpenLetter.det) -
        evalOpenPath K hq ([DetLetter.perm (π₁ * π₂)].map OpenLetter.det) = -permRem K π₁ π₂ := by
      simp only [List.map_cons, List.map_nil, evalOpenPath, evalOpenLetter, evalDetLetter,
        Matrix.mul_one, permTorusMat_mul_permTorusMat]
      abel
    rw [e]
    exact (remBound_permRem π₁ π₂).neg
  | permOne =>
    have e : evalOpenPath K hq ([DetLetter.perm 1].map OpenLetter.det) -
        evalOpenPath K hq (([] : List DetLetter).map OpenLetter.det) = 0 := by
      simp only [List.map_cons, List.map_nil, evalOpenPath, evalOpenLetter, evalDetLetter,
        Matrix.mul_one, permTorusMat_one, sub_self]
    rw [e]
    exact remBound_zero.mono (by norm_num)
  | jMask b₀ b₁ =>
    have e : evalOpenPath K hq ([DetLetter.perm permJ, .mask b₀ b₁, .perm permJ].map
        OpenLetter.det) -
        evalOpenPath K hq ([DetLetter.mask (xor b₀ b₁) b₁].map OpenLetter.det) = 0 := by
      simp only [List.map_cons, List.map_nil, evalOpenPath, evalOpenLetter, evalDetLetter,
        Matrix.mul_one, ← Matrix.mul_assoc, permJ_maskMat_permJ hq, sub_self]
    rw [e]
    exact remBound_zero.mono (by norm_num)
  | jConf =>
    have e : evalOpenPath K hq ([DetLetter.perm permJ, .confStep, .perm permJ].map
        OpenLetter.det) -
        evalOpenPath K hq ([DetLetter.mask true false, .confStep, .mask true false].map
          OpenLetter.det) = 0 := by
      simp only [List.map_cons, List.map_nil, evalOpenPath, evalOpenLetter, evalDetLetter,
        Matrix.mul_one, ← Matrix.mul_assoc, permJ_confTorusOp_permJ hq, sub_self]
    rw [e]
    exact remBound_zero.mono (by norm_num)

theorem evalOpenPath_map_det_append3 (hq : Fintype.card K % 4 = 1) (pre m suf : List DetLetter) :
    evalOpenPath K hq ((pre ++ m ++ suf).map OpenLetter.det) =
      evalOpenPath K hq (pre.map OpenLetter.det) * evalOpenPath K hq (m.map OpenLetter.det) *
        evalOpenPath K hq (suf.map OpenLetter.det) := by
  rw [List.map_append, List.map_append, evalOpenPath_append, evalOpenPath_append]

/-- A local relation inside arbitrary deterministic context costs weight at most two. -/
theorem remBound_detRel_context (hq : Fintype.card K % 4 = 1) {pre l r suf : List DetLetter}
    (h : DetRel l r) :
    RemBound (evalOpenPath K hq ((pre ++ l ++ suf).map OpenLetter.det) -
      evalOpenPath K hq ((pre ++ r ++ suf).map OpenLetter.det)) 2 := by
  rw [evalOpenPath_map_det_append3, evalOpenPath_map_det_append3, ← Matrix.sub_mul,
    ← Matrix.mul_sub]
  have h2 := ((remBound_detRel hq h).mul_left (matOpNormLe_evalDetPath hq pre)).mul_right
    (matOpNormLe_evalDetPath hq suf)
  simpa using h2

/-- **Master comparison on `Kˣ`.** If a deterministic gap `g` rewrites to `g'` in `n` steps of
`U U → 1`, `mask mask → mask` and `perm perm → perm`, then the full-torus matrices of `g` and
`g'` differ by a low-rank puncture remainder of weight at most `2 n`. -/
theorem remBound_evalOpenPath_of_detSteps (hq : Fintype.card K % 4 = 1) {n : ℕ}
    {g g' : List DetLetter} (h : DetSteps n g g') :
    RemBound (evalOpenPath K hq (g.map OpenLetter.det) - evalOpenPath K hq (g'.map OpenLetter.det))
      (2 * n) := by
  induction h with
  | refl g => simpa using (remBound_zero (ι := Kˣ))
  | @step n pre l r suf g' hr _ ih =>
    have e : evalOpenPath K hq ((pre ++ l ++ suf).map OpenLetter.det) -
        evalOpenPath K hq (g'.map OpenLetter.det) =
        (evalOpenPath K hq ((pre ++ l ++ suf).map OpenLetter.det) -
          evalOpenPath K hq ((pre ++ r ++ suf).map OpenLetter.det)) +
        (evalOpenPath K hq ((pre ++ r ++ suf).map OpenLetter.det) -
          evalOpenPath K hq (g'.map OpenLetter.det)) := by abel
    rw [e]
    refine ((remBound_detRel_context hq hr).add ih).mono ?_
    push_cast
    linarith

/-- **Master trace comparison on `Kˣ`.** If `g` rewrites to `g'` in `n` local steps, then for all
bounded `A, B` the normalized traces of `A g B` and `A g' B` differ by at most
`2 n ‖A‖ ‖B‖ / (q - 1)`. -/
theorem abs_normTrace_sub_le_of_detSteps (hq : Fintype.card K % 4 = 1) {n : ℕ}
    {g g' : List DetLetter} (h : DetSteps n g g') {A B : Matrix Kˣ Kˣ ℝ} {a b : ℝ}
    (hA : Quartet.matOpNormLe A a) (hB : Quartet.matOpNormLe B b) :
    |(A * evalOpenPath K hq (g.map OpenLetter.det) * B).trace / (Fintype.card Kˣ : ℝ) -
      (A * evalOpenPath K hq (g'.map OpenLetter.det) * B).trace / (Fintype.card Kˣ : ℝ)| ≤
      2 * n * a * b / ((Fintype.card K : ℝ) - 1) := by
  have hR := (remBound_evalOpenPath_of_detSteps hq h).abs_normTrace_mul_mul_le hA hB
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.trace_sub, sub_div, card_units_eq_sub_one] at hR
  rw [card_units_eq_sub_one]
  exact hR.trans_eq (by ring)

/-- **Open-path form of the master comparison.** Inside any open paths `w₁, w₂` (ordinary and
Mellin insertions allowed), rewriting a deterministic gap in `n` local steps changes
`openPathNormTrace` by at most `2 n ‖w₁‖ ‖w₂‖ / (q - 1)`, where `‖w‖ = openPathNormBound w`. -/
theorem abs_openPathNormTrace_sub_le_of_detSteps (hq : Fintype.card K % 4 = 1)
    (hv : ∀ x : Kˣ, |torusVertexV K x| ≤ 2)
    (hm : ∀ η : MulChar K ℂ, ‖Paley.mellinSignedSum K hq η‖ ≤ 2)
    {n : ℕ} {g g' : List DetLetter} (h : DetSteps n g g') (w₁ w₂ : OpenPath) :
    |openPathNormTrace K hq (w₁ ++ g.map OpenLetter.det ++ w₂) -
      openPathNormTrace K hq (w₁ ++ g'.map OpenLetter.det ++ w₂)| ≤
      2 * n * openPathNormBound w₁ * openPathNormBound w₂ / ((Fintype.card K : ℝ) - 1) := by
  have := abs_normTrace_sub_le_of_detSteps hq h (matOpNormLe_evalOpenPath hq hv hm w₁)
    (matOpNormLe_evalOpenPath hq hv hm w₂)
  simpa only [openPathNormTrace, evalOpenPath_append] using this

/-- Example: deleting `U U` from any open path costs at most `2 ‖w₁‖ ‖w₂‖ / (q - 1)` in
normalized trace. -/
theorem abs_openPathNormTrace_confStep_sq_le (hq : Fintype.card K % 4 = 1)
    (hv : ∀ x : Kˣ, |torusVertexV K x| ≤ 2)
    (hm : ∀ η : MulChar K ℂ, ‖Paley.mellinSignedSum K hq η‖ ≤ 2) (w₁ w₂ : OpenPath) :
    |openPathNormTrace K hq (w₁ ++ [.det .confStep, .det .confStep] ++ w₂) -
      openPathNormTrace K hq (w₁ ++ w₂)| ≤
      2 * openPathNormBound w₁ * openPathNormBound w₂ / ((Fintype.card K : ℝ) - 1) := by
  have h : DetSteps 1 [DetLetter.confStep, .confStep] [] := by
    simpa using DetSteps.single (pre := []) (suf := []) DetRel.conf
  simpa using abs_openPathNormTrace_sub_le_of_detSteps hq hv hm h w₁ w₂

end Rewriting

end Paley.FreeProb.Row5PunctureAndRuleCombinatorics
