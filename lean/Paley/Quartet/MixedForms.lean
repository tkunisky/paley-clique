/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.NumberTheory.MulChar.Duality
public import Paley.Frozen.Defs.MellinSignedSum
public import Paley.Quartet.Operators

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-!
# Pair kernels, permutations of the marks and mixed forms

We bound the two pair kernels before restriction to the local set. The signed estimate
uses Parseval on the units and the uniform Mellin bound. We then prove equivariance
under permutations of the marks and count the relative projectivities in the covariance
estimate of `lem:mixed` in the manuscript, lines 958–993.

`mixed_form_decay` combines the covariance and richness estimates with the error
from replacing one of the vectors. Its inputs are in the fixed pair chart.
-/

open Paley.Basic
open scoped Matrix MatrixGroups

public section

namespace Paley.Quartet

section OperatorNorms

/-- Elementary Euclidean operator-norm bound `‖M‖_{2→2} ≤ B` (`B ≥ 0`). -/
@[expose] def matOpNormLe {α : Type*} [Fintype α] (M : Matrix α α ℝ) (B : ℝ) : Prop :=
  0 ≤ B ∧ ∀ v : α → ℝ, dotProduct (M *ᵥ v) (M *ᵥ v) ≤ B ^ 2 * dotProduct v v

lemma dotProduct_self_nonneg {α : Type*} [Fintype α] (v : α → ℝ) :
    0 ≤ dotProduct v v :=
  Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)

lemma abs_dotProduct_le_sqrt {α : Type*} [Fintype α] (u v : α → ℝ) :
    |dotProduct u v| ≤ Real.sqrt (dotProduct u u) * Real.sqrt (dotProduct v v) := by
  have hcs : (dotProduct u v) ^ 2 ≤ dotProduct u u * dotProduct v v := by
    simpa [dotProduct, sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u v
  rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (dotProduct_self_nonneg u)]
  exact Real.sqrt_le_sqrt hcs

lemma matOpNormLe.abs_dotProduct_mulVec_le {α : Type*} [Fintype α] {M : Matrix α α ℝ} {B : ℝ}
    (hM : matOpNormLe M B) (u v : α → ℝ) :
    |dotProduct u (M *ᵥ v)| ≤ B * Real.sqrt (dotProduct u u) * Real.sqrt (dotProduct v v) := by
  have h1 := abs_dotProduct_le_sqrt u (M *ᵥ v)
  have h2 : Real.sqrt (dotProduct (M *ᵥ v) (M *ᵥ v)) ≤ B * Real.sqrt (dotProduct v v) := by
    calc Real.sqrt (dotProduct (M *ᵥ v) (M *ᵥ v))
        ≤ Real.sqrt (B ^ 2 * dotProduct v v) := Real.sqrt_le_sqrt (hM.2 v)
      _ = Real.sqrt (B ^ 2) * Real.sqrt (dotProduct v v) := Real.sqrt_mul (sq_nonneg B) _
      _ = B * Real.sqrt (dotProduct v v) := by rw [Real.sqrt_sq hM.1]
  calc |dotProduct u (M *ᵥ v)|
      ≤ Real.sqrt (dotProduct u u) * Real.sqrt (dotProduct (M *ᵥ v) (M *ᵥ v)) := h1
    _ ≤ Real.sqrt (dotProduct u u) * (B * Real.sqrt (dotProduct v v)) :=
        mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _)
    _ = B * Real.sqrt (dotProduct u u) * Real.sqrt (dotProduct v v) := by ring

lemma matOpNormLe_one {α : Type*} [Fintype α] [DecidableEq α] :
    matOpNormLe (1 : Matrix α α ℝ) 1 :=
  ⟨by norm_num, fun v => by simp⟩

lemma matOpNormLe_smul {α : Type*} [Fintype α] {M : Matrix α α ℝ} {B : ℝ}
    (hM : matOpNormLe M B) (c : ℝ) :
    matOpNormLe (c • M) (|c| * B) := by
  refine ⟨mul_nonneg (abs_nonneg c) hM.1, fun v => ?_⟩
  rw [Matrix.smul_mulVec, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul,
    mul_pow, sq_abs]
  have h := hM.2 v
  have hc2 : 0 ≤ c ^ 2 := sq_nonneg c
  nlinarith

lemma matOpNormLe_add {α : Type*} [Fintype α] {M N : Matrix α α ℝ} {B₁ B₂ : ℝ}
    (hM : matOpNormLe M B₁) (hN : matOpNormLe N B₂) :
    matOpNormLe (M + N) (B₁ + B₂) := by
  refine ⟨add_nonneg hM.1 hN.1, fun v => ?_⟩
  rw [Matrix.add_mulVec, dotProduct_add, add_dotProduct, add_dotProduct,
    dotProduct_comm (N *ᵥ v) (M *ᵥ v)]
  have h1 := hM.2 v
  have h2 := hN.2 v
  have hcross : dotProduct (M *ᵥ v) (N *ᵥ v) ≤ B₁ * B₂ * dotProduct v v := by
    calc dotProduct (M *ᵥ v) (N *ᵥ v)
        ≤ |dotProduct (M *ᵥ v) (N *ᵥ v)| := le_abs_self _
      _ ≤ Real.sqrt (dotProduct (M *ᵥ v) (M *ᵥ v)) * Real.sqrt (dotProduct (N *ᵥ v) (N *ᵥ v)) :=
          abs_dotProduct_le_sqrt _ _
      _ ≤ (B₁ * Real.sqrt (dotProduct v v)) * (B₂ * Real.sqrt (dotProduct v v)) := by
          refine mul_le_mul ?_ ?_ (Real.sqrt_nonneg _) (mul_nonneg hM.1 (Real.sqrt_nonneg _))
          · calc Real.sqrt (dotProduct (M *ᵥ v) (M *ᵥ v))
                ≤ Real.sqrt (B₁ ^ 2 * dotProduct v v) := Real.sqrt_le_sqrt h1
              _ = B₁ * Real.sqrt (dotProduct v v) := by
                  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hM.1]
          · calc Real.sqrt (dotProduct (N *ᵥ v) (N *ᵥ v))
                ≤ Real.sqrt (B₂ ^ 2 * dotProduct v v) := Real.sqrt_le_sqrt h2
              _ = B₂ * Real.sqrt (dotProduct v v) := by
                  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hN.1]
      _ = B₁ * B₂ * (Real.sqrt (dotProduct v v) * Real.sqrt (dotProduct v v)) := by ring
      _ = B₁ * B₂ * dotProduct v v := by
          rw [Real.mul_self_sqrt (dotProduct_self_nonneg v)]
  nlinarith

lemma matOpNormLe_sub {α : Type*} [Fintype α] {M N : Matrix α α ℝ} {B₁ B₂ : ℝ}
    (hM : matOpNormLe M B₁) (hN : matOpNormLe N B₂) :
    matOpNormLe (M - N) (B₁ + B₂) := by
  have hneg : matOpNormLe ((-1 : ℝ) • N) B₂ := by
    simpa [abs_neg, abs_one, one_mul] using matOpNormLe_smul hN (-1)
  have heq : M - N = M + (-1 : ℝ) • N := by ext i j; simp [sub_eq_add_neg]
  rw [heq]
  exact matOpNormLe_add hM hneg

lemma matOpNormLe_mul {α : Type*} [Fintype α] {M N : Matrix α α ℝ} {B₁ B₂ : ℝ}
    (hM : matOpNormLe M B₁) (hN : matOpNormLe N B₂) :
    matOpNormLe (M * N) (B₁ * B₂) := by
  refine ⟨mul_nonneg hM.1 hN.1, fun v => ?_⟩
  rw [← Matrix.mulVec_mulVec]
  calc dotProduct (M *ᵥ (N *ᵥ v)) (M *ᵥ (N *ᵥ v))
      ≤ B₁ ^ 2 * dotProduct (N *ᵥ v) (N *ᵥ v) := hM.2 (N *ᵥ v)
    _ ≤ B₁ ^ 2 * (B₂ ^ 2 * dotProduct v v) := mul_le_mul_of_nonneg_left (hN.2 v) (sq_nonneg B₁)
    _ = (B₁ * B₂) ^ 2 * dotProduct v v := by ring

lemma matOpNormLe_diagonal {α : Type*} [Fintype α] [DecidableEq α] {d : α → ℝ} {B : ℝ}
    (hB : 0 ≤ B) (hd : ∀ i, |d i| ≤ B) :
    matOpNormLe (Matrix.diagonal d) B := by
  refine ⟨hB, fun v => ?_⟩
  simp only [Matrix.mulVec_diagonal, dotProduct, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have hdi : d i ^ 2 ≤ B ^ 2 := by
    exact sq_le_sq.mpr (by rw [abs_of_nonneg hB]; exact hd i)
  have hvi : 0 ≤ v i ^ 2 := sq_nonneg (v i)
  calc (d i * v i) * (d i * v i) = d i ^ 2 * v i ^ 2 := by ring
    _ ≤ B ^ 2 * v i ^ 2 := mul_le_mul_of_nonneg_right hdi hvi
    _ = B ^ 2 * (v i * v i) := by ring

lemma matOpNormLe_submatrix {α β : Type*} [Fintype α] [Fintype β]
    {M : Matrix α α ℝ} {B : ℝ} (hM : matOpNormLe M B) (ι : β → α) (hι : Function.Injective ι) :
    matOpNormLe (M.submatrix ι ι) B := by
  classical
  refine ⟨hM.1, fun v => ?_⟩
  let w : α → ℝ := fun a =>
    if h : ∃ b : β, ι b = a then v (Classical.choose h) else 0
  have hw_img : ∀ b : β, w (ι b) = v b := fun b => by
    have hex : ∃ b' : β, ι b' = ι b := ⟨b, rfl⟩
    simp only [w, hex, ↓reduceDIte]
    exact congrArg v (hι (Classical.choose_spec hex))
  have hw_mul : ∀ b : β, (M *ᵥ w) (ι b) = ((M.submatrix ι ι) *ᵥ v) b := fun b => by
    simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply]
    have hzero : ∀ a ∈ Finset.univ, a ∉ Finset.univ.image ι → M (ι b) a * w a = 0 := by
      intro a _ hnot
      have hne : ¬ ∃ b' : β, ι b' = a := fun ⟨b', hb'⟩ =>
        hnot (Finset.mem_image.mpr ⟨b', Finset.mem_univ _, hb'⟩)
      simp [w, hne]
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image ι)) hzero,
      Finset.sum_image (fun b₁ _ b₂ _ h => hι h)]
    exact Finset.sum_congr rfl fun b' _ => by rw [hw_img]
  have hw_norm : dotProduct w w = dotProduct v v := by
    simp only [dotProduct]
    have hzero : ∀ a ∈ Finset.univ, a ∉ Finset.univ.image ι → w a * w a = 0 := by
      intro a _ hnot
      have hne : ¬ ∃ b' : β, ι b' = a := fun ⟨b', hb'⟩ =>
        hnot (Finset.mem_image.mpr ⟨b', Finset.mem_univ _, hb'⟩)
      simp [w, hne]
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image ι)) hzero,
      Finset.sum_image (fun b₁ _ b₂ _ h => hι h)]
    exact Finset.sum_congr rfl fun b' _ => by rw [hw_img]
  have hle : dotProduct ((M.submatrix ι ι) *ᵥ v) ((M.submatrix ι ι) *ᵥ v) ≤
      dotProduct (M *ᵥ w) (M *ᵥ w) := by
    simp only [dotProduct]
    calc ∑ b : β, ((M.submatrix ι ι) *ᵥ v) b * ((M.submatrix ι ι) *ᵥ v) b
        = ∑ b : β, (M *ᵥ w) (ι b) * (M *ᵥ w) (ι b) :=
          Finset.sum_congr rfl fun b _ => by rw [hw_mul]
      _ = ∑ a ∈ Finset.univ.image ι, (M *ᵥ w) a * (M *ᵥ w) a :=
          by rw [Finset.sum_image hι.injOn]
      _ ≤ ∑ a : α, (M *ᵥ w) a * (M *ᵥ w) a :=
          Finset.sum_le_univ_sum_of_nonneg fun a => mul_self_nonneg _
  exact hle.trans ((hM.2 w).trans (by rw [hw_norm]))

/-- `U = q^{-1/2} C` on `ℙ¹(K)` is orthogonal (`U² = I`), so `‖U‖_{2→2} ≤ 1`. -/
lemma matOpNormLe_projU {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (hq : Fintype.card K % 4 = 1) :
    matOpNormLe (Spectral.projU K) 1 := by
  refine ⟨by norm_num, fun v => ?_⟩
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, (Spectral.projU_isSymm hq).eq,
    Matrix.mulVec_mulVec, Spectral.projU_mul_self hq, Matrix.one_mulVec, dotProduct_comm]
  simp

/-- `X` is a principal submatrix of `U`, so `‖X‖_{2→2} ≤ 1`. -/
lemma matOpNormLe_localX {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (hq : Fintype.card K % 4 = 1) :
    matOpNormLe (Spectral.localX K) 1 := by
  have heq : Spectral.localX K =
      (Spectral.projU K).submatrix (fun x : Spectral.localSet K => some x.val)
        (fun x : Spectral.localSet K => some x.val) := by
    ext x y; rfl
  rw [heq]
  exact matOpNormLe_submatrix (matOpNormLe_projU hq)
    (fun x : Spectral.localSet K => some x.val)
    (fun _ _ h => Subtype.ext (Option.some_injective _ h))

/-- From `eq:bzero`, `‖B₀‖_{2→2} ≤ 3`. -/
lemma matOpNormLe_opB0 {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (hq : Fintype.card K % 4 = 1) :
    matOpNormLe (opB0 K) 3 := by
  have hq_pos : (0 : ℝ) < (Fintype.card K : ℝ) := by exact_mod_cast Fintype.card_pos (α := K)
  have h4 := Spectral.four_mul_card_localSet hq
  have hN_le : ((Spectral.localSet K).card : ℝ) ≤ (Fintype.card K : ℝ) / 4 := by
    have : 4 * ((Spectral.localSet K).card : ℝ) ≤ (Fintype.card K : ℝ) := by
      exact_mod_cast (by omega : 4 * (Spectral.localSet K).card ≤ Fintype.card K)
    linarith
  have hX2 : matOpNormLe (Spectral.localX K * Spectral.localX K) 1 := by
    simpa using matOpNormLe_mul (matOpNormLe_localX hq) (matOpNormLe_localX hq)
  let J : Matrix (Spectral.localSet K) (Spectral.localSet K) ℝ := Matrix.of fun _ _ => 1
  have hJ : matOpNormLe J ((Spectral.localSet K).card : ℝ) := by
    refine ⟨Nat.cast_nonneg _, fun v => ?_⟩
    have hcs : (∑ i : Spectral.localSet K, v i) ^ 2 ≤
        ((Spectral.localSet K).card : ℝ) * dotProduct v v := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Spectral.localSet K))
        (fun _ => (1 : ℝ)) v
      simpa [dotProduct, sq] using h
    have hJv : dotProduct (J *ᵥ v) (J *ᵥ v) =
        ((Spectral.localSet K).card : ℝ) * (∑ i : Spectral.localSet K, v i) ^ 2 := by
      simp only [J, dotProduct, Matrix.mulVec, Matrix.of_apply, one_mul, Finset.sum_const,
        Finset.card_univ, Fintype.card_coe, nsmul_eq_mul, sq]
    rw [hJv]
    nlinarith [Nat.cast_nonneg (α := ℝ) (Spectral.localSet K).card]
  have hB0_eq : opB0 K =
      Spectral.localX K * Spectral.localX K -
      ((((Spectral.localSet K).card : ℝ) - 1) / (Fintype.card K : ℝ)) • (1 : Matrix _ _ ℝ) +
      (3 / (2 * (Fintype.card K : ℝ))) • (J - 1) := by
    have h := localX_sq_eq_bzero hq
    ext x y
    have hxy := congrArg (fun M : Matrix _ _ ℝ => M x y) h
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at hxy ⊢
    linarith
  rw [hB0_eq]
  have h1 : matOpNormLe
      (((((Spectral.localSet K).card : ℝ) - 1) / (Fintype.card K : ℝ)) •
        (1 : Matrix (Spectral.localSet K) (Spectral.localSet K) ℝ))
      (|(((Spectral.localSet K).card : ℝ) - 1) / (Fintype.card K : ℝ)| * 1) :=
    matOpNormLe_smul matOpNormLe_one _
  have h2 : matOpNormLe
      ((3 / (2 * (Fintype.card K : ℝ))) • (J - 1))
      (|3 / (2 * (Fintype.card K : ℝ))| * (((Spectral.localSet K).card : ℝ) + 1)) :=
    matOpNormLe_smul (matOpNormLe_sub hJ matOpNormLe_one) _
  have htot := matOpNormLe_add (matOpNormLe_sub hX2 h1) h2
  refine ⟨by norm_num, fun v => (htot.2 v).trans ?_⟩
  have hbound : 1 + |(((Spectral.localSet K).card : ℝ) - 1) / (Fintype.card K : ℝ)| * 1 +
      |3 / (2 * (Fintype.card K : ℝ))| * (((Spectral.localSet K).card : ℝ) + 1) ≤ 3 := by
    have h5 : (5 : ℝ) ≤ (Fintype.card K : ℝ) := by
      exact_mod_cast card_ge_five_of_card_mod_four hq
    have ha1 : |(((Spectral.localSet K).card : ℝ) - 1) / (Fintype.card K : ℝ)| ≤ 1 := by
      rw [abs_div, abs_of_pos hq_pos, div_le_one hq_pos, abs_le]
      constructor
      · linarith [Nat.cast_nonneg (α := ℝ) (Spectral.localSet K).card]
      · linarith
    have ha2 : |3 / (2 * (Fintype.card K : ℝ))| * (((Spectral.localSet K).card : ℝ) + 1) ≤ 1 := by
      rw [abs_of_pos (by positivity)]
      have : (3 / (2 * (Fintype.card K : ℝ))) * (((Spectral.localSet K).card : ℝ) + 1) ≤
          (3 / (2 * (Fintype.card K : ℝ))) * ((Fintype.card K : ℝ) / 4 +
            (Fintype.card K : ℝ) / 5) := by
        refine mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have hcalc : (3 / (2 * (Fintype.card K : ℝ))) *
          ((Fintype.card K : ℝ) / 4 + (Fintype.card K : ℝ) / 5) = 27 / 40 := by
        field_simp [hq_pos.ne']; ring
      linarith
    linarith
  have hsq : (1 + |(((Spectral.localSet K).card : ℝ) - 1) / (Fintype.card K : ℝ)| * 1 +
      |3 / (2 * (Fintype.card K : ℝ))| * (((Spectral.localSet K).card : ℝ) + 1)) ^ 2 ≤ 3 ^ 2 := by
    have hnn : 0 ≤ 1 + |(((Spectral.localSet K).card : ℝ) - 1) / (Fintype.card K : ℝ)| * 1 +
        |3 / (2 * (Fintype.card K : ℝ))| * (((Spectral.localSet K).card : ℝ) + 1) := htot.1
    nlinarith
  exact mul_le_mul_of_nonneg_right hsq (dotProduct_self_nonneg v)

/-- The set of nonzero squares `Q_q = {x ∈ K | χ(x) = 1}`. -/
@[expose] def squareSet (K : Type*) [Field K] [Fintype K] [DecidableEq K] : Finset K :=
  Finset.univ.filter fun x => quadraticChar K x = 1

/-- Single-pair unsigned kernel on `Q_q`: `(1 / (4 √q)) V_{∞,0,x,y}` for `x ≠ y`, zero diagonal. -/
@[expose] noncomputable def unsignedPairKernel (K : Type*) [Field K] [Fintype K] [DecidableEq K] :
    Matrix (squareSet K) (squareSet K) ℝ :=
  Matrix.of fun x y =>
    if x = y then 0
    else (1 / (4 * Real.sqrt (Fintype.card K : ℝ))) *
      quartetV K none (some 0) (some x.val) (some y.val)

/-- Single-pair signed kernel on `Q_q`: `C_{xy} * unsignedPairKernel K x y`. -/
@[expose] noncomputable def signedPairKernel (K : Type*) [Field K] [Fintype K] [DecidableEq K] :
    Matrix (squareSet K) (squareSet K) ℝ :=
  Matrix.of fun x y =>
    Spectral.projConfR K (some x.val) (some y.val) * unsignedPairKernel K x y

/-- The unrestricted single-pair unsigned kernel on `Q_q` has operator norm `≤ 1/2`. -/
lemma matOpNormLe_unsignedPairKernel {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (hq : Fintype.card K % 4 = 1) :
    matOpNormLe (unsignedPairKernel K) (1 / 2) := by
  have hq_pos : (0 : ℝ) < (Fintype.card K : ℝ) := by exact_mod_cast Fintype.card_pos (α := K)
  have h5 : (5 : ℝ) ≤ (Fintype.card K : ℝ) := by
    exact_mod_cast card_ge_five_of_card_mod_four hq
  let d : Option K → ℝ := fun z => Spectral.projConfR K none z * Spectral.projConfR K (some 0) z
  let M : Matrix (Option K) (Option K) ℝ :=
    (1 / 4 : ℝ) • (Spectral.projU K * Matrix.diagonal d * Spectral.projU K +
      (1 / (Fintype.card K : ℝ)) • Matrix.diagonal d)
  have hsub : unsignedPairKernel K =
      M.submatrix (fun x : squareSet K => some x.val) (fun x : squareSet K => some x.val) := by
    ext x y
    simp only [unsignedPairKernel, M, Matrix.submatrix_apply, Matrix.of_apply, Matrix.smul_apply,
      Matrix.add_apply, Matrix.mul_apply, Matrix.diagonal_apply, smul_eq_mul, Spectral.projU, d]
    have hUDU : ∑ z : Option K,
        (∑ w : Option K,
          1 / Real.sqrt (Fintype.card K : ℝ) * Spectral.projConfR K (some x.val) w *
            if w = z then Spectral.projConfR K none w * Spectral.projConfR K (some 0) w else 0) *
        (1 / Real.sqrt (Fintype.card K : ℝ) * Spectral.projConfR K z (some y.val)) =
        (1 / (Fintype.card K : ℝ)) *
          ∑ z : Option K,
            Spectral.projConfR K none z * Spectral.projConfR K (some 0) z *
            Spectral.projConfR K (some x.val) z * Spectral.projConfR K (some y.val) z := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      have hinner : ∑ w : Option K,
          1 / Real.sqrt (Fintype.card K : ℝ) * Spectral.projConfR K (some x.val) w *
            (if w = z then Spectral.projConfR K none w * Spectral.projConfR K (some 0) w else 0) =
          1 / Real.sqrt (Fintype.card K : ℝ) * Spectral.projConfR K (some x.val) z *
            (Spectral.projConfR K none z * Spectral.projConfR K (some 0) z) := by
        rw [Finset.sum_eq_single z]
        · simp
        · intro w _ hwz; simp [hwz]
        · intro h; exact absurd (Finset.mem_univ z) h
      rw [hinner, Spectral.projConfR_symm hq z (some y.val)]
      have hsq : (1 / Real.sqrt (Fintype.card K : ℝ)) * (1 / Real.sqrt (Fintype.card K : ℝ)) =
          1 / (Fintype.card K : ℝ) := by
        rw [one_div_mul_one_div, Real.mul_self_sqrt hq_pos.le]
      calc _ = ((1 / Real.sqrt (Fintype.card K : ℝ)) * (1 / Real.sqrt (Fintype.card K : ℝ))) *
              (Spectral.projConfR K none z * Spectral.projConfR K (some 0) z *
               Spectral.projConfR K (some x.val) z * Spectral.projConfR K (some y.val) z) := by ring
        _ = _ := by rw [hsq]
    rw [hUDU]
    by_cases hxy : x = y
    · subst hxy
      simp only [↓reduceIte]
      have hsum_orth : ∑ z : Option K,
          Spectral.projConfR K none z * Spectral.projConfR K (some 0) z = 0 := by
        have hmul := congrArg (fun A : Matrix (Option K) (Option K) ℝ => A none (some 0))
          (Spectral.projConfR_mul_self hq)
        have hne : (none : Option K) ≠ some 0 := by simp
        simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, hne, ↓reduceIte,
          smul_zero] at hmul
        refine (Finset.sum_congr rfl fun z _ => ?_).trans hmul
        rw [Spectral.projConfR_symm hq z (some 0)]
      have hsum_sq : ∑ z : Option K,
          Spectral.projConfR K none z * Spectral.projConfR K (some 0) z *
          Spectral.projConfR K (some x.val) z * Spectral.projConfR K (some x.val) z =
          -(Spectral.projConfR K none (some x.val) *
            Spectral.projConfR K (some 0) (some x.val)) := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (some x.val)),
          Spectral.projConfR_diag hq (some x.val), mul_zero, zero_add]
        have h1 : ∀ z ∈ Finset.univ.erase (some x.val),
            Spectral.projConfR K none z * Spectral.projConfR K (some 0) z *
            Spectral.projConfR K (some x.val) z * Spectral.projConfR K (some x.val) z =
            Spectral.projConfR K none z * Spectral.projConfR K (some 0) z := by
          intro z hz
          have hsq1 : Spectral.projConfR K (some x.val) z ^ 2 = 1 :=
            Spectral.projConfR_sq_eq_one_of_ne hq (Ne.symm (Finset.ne_of_mem_erase hz))
          calc _ = Spectral.projConfR K none z * Spectral.projConfR K (some 0) z *
                  Spectral.projConfR K (some x.val) z ^ 2 := by ring
            _ = _ := by rw [hsq1, mul_one]
        rw [Finset.sum_congr rfl h1]
        have := Finset.add_sum_erase Finset.univ
          (fun z => Spectral.projConfR K none z * Spectral.projConfR K (some 0) z)
          (Finset.mem_univ (some x.val))
        linarith
      rw [hsum_sq]; ring
    · have hne : (some x.val : Option K) ≠ some y.val :=
        fun h => hxy (Subtype.ext (Option.some_injective _ h))
      simp only [hxy, hne, ↓reduceIte, mul_zero, add_zero, quartetV]
      have hsqrt_ne : Real.sqrt (Fintype.card K : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hq_pos)
      field_simp [hq_pos.ne', hsqrt_ne]
      rw [Real.sq_sqrt hq_pos.le]
      exact mul_comm _ _
  rw [hsub]
  have hd : matOpNormLe (Matrix.diagonal d) 1 := by
    refine matOpNormLe_diagonal (by norm_num) fun z => ?_
    have h1 : |Spectral.projConfR K none z| ≤ 1 := by
      by_cases hz : none = z
      · subst hz; simp [Spectral.projConfR_diag hq]
      · have := Spectral.projConfR_sq_eq_one_of_ne hq hz
        rw [← sq_abs, sq_eq_one_iff] at this
        rcases this with h | h <;> linarith [abs_nonneg (Spectral.projConfR K none z)]
    have h2 : |Spectral.projConfR K (some 0) z| ≤ 1 := by
      by_cases hz : some (0 : K) = z
      · rw [← hz, Spectral.projConfR_diag hq]; norm_num
      · have := Spectral.projConfR_sq_eq_one_of_ne hq hz
        rw [← sq_abs, sq_eq_one_iff] at this
        rcases this with h | h <;> linarith [abs_nonneg (Spectral.projConfR K (some 0) z)]
    rw [abs_mul]
    exact (mul_le_mul h1 h2 (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have hM : matOpNormLe M ((1 / 4 : ℝ) * (1 + (1 / (Fintype.card K : ℝ)))) := by
    have h1 : matOpNormLe (Spectral.projU K * Matrix.diagonal d * Spectral.projU K) 1 := by
      simpa using matOpNormLe_mul (matOpNormLe_mul (matOpNormLe_projU hq) hd) (matOpNormLe_projU hq)
    have h2 : matOpNormLe ((1 / (Fintype.card K : ℝ)) • Matrix.diagonal d)
        (1 / (Fintype.card K : ℝ)) := by
      simpa [abs_of_pos (one_div_pos.mpr hq_pos)] using
        matOpNormLe_smul hd (1 / (Fintype.card K : ℝ))
    simpa [M, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)] using
      matOpNormLe_smul (matOpNormLe_add h1 h2) (1 / 4 : ℝ)
  have hM_half : matOpNormLe M (1 / 2) := by
    refine ⟨by norm_num, fun v => (hM.2 v).trans ?_⟩
    have hle : (1 / 4 : ℝ) * (1 + 1 / (Fintype.card K : ℝ)) ≤ 1 / 2 := by
      have : 1 / (Fintype.card K : ℝ) ≤ 1 := by rw [div_le_one hq_pos]; linarith
      linarith
    have hsq : ((1 / 4 : ℝ) * (1 + 1 / (Fintype.card K : ℝ))) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
      have hnn : 0 ≤ (1 / 4 : ℝ) * (1 + 1 / (Fintype.card K : ℝ)) := by positivity
      nlinarith
    exact mul_le_mul_of_nonneg_right hsq (dotProduct_self_nonneg v)
  exact matOpNormLe_submatrix hM_half (fun x : squareSet K => some x.val)
    (fun _ _ h => Subtype.ext (Option.some_injective _ h))

-- Extend by zero outside the squares and use character orthogonality on all units.
private lemma square_parseval {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    [Fintype (MulChar K ℂ)] (f : squareSet K → ℝ) :
    ∑ η : MulChar K ℂ, ‖∑ x : squareSet K, η x.val * (f x : ℂ)‖ ^ 2 =
      (Fintype.card Kˣ : ℝ) * dotProduct f f := by
  have hexp : ∀ η : MulChar K ℂ,
      ((‖∑ x : squareSet K, η x.val * (f x : ℂ)‖ ^ 2 : ℝ) : ℂ) =
        ∑ x : squareSet K, ∑ y : squareSet K,
          (f x : ℂ) * (f y : ℂ) * η (x.val / y.val) := by
    intro η
    rw [Complex.sq_norm, ← Complex.mul_conj, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    have hy : quadraticChar K y.val = 1 := (Finset.mem_filter.mp y.property).2
    have hy0 : y.val ≠ 0 := fun h => by rw [h, quadraticChar_zero] at hy; norm_num at hy
    have hconj : starRingEnd ℂ (η y.val) = η (y.val⁻¹) := by
      have hnorm : ‖η y.val‖ = 1 := by
        have hpow : (η y.val) ^ Fintype.card Kˣ = 1 := by
          rw [← map_pow]
          have : y.val ^ Fintype.card Kˣ = 1 := by
            have h := pow_card_eq_one (x := Units.mk0 y.val hy0)
            simpa only [Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_one] using
              congrArg Units.val h
          rw [this, map_one]
        have hnp : ‖η y.val‖ ^ Fintype.card Kˣ = 1 := by rw [← norm_pow, hpow, norm_one]
        have hpos : 0 < Fintype.card Kˣ := Fintype.card_pos
        exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hpos.ne').mp hnp
      have hmul1 : η y.val * starRingEnd ℂ (η y.val) = 1 := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm]; norm_num
      have hmul2 : η y.val * η (y.val⁻¹) = 1 := by
        rw [← map_mul, mul_inv_cancel₀ hy0, map_one]
      have hne : η y.val ≠ 0 := fun h => by rw [h, zero_mul] at hmul2; exact zero_ne_one hmul2
      exact mul_left_cancel₀ hne (hmul1.trans hmul2.symm)
    rw [map_mul, Complex.conj_ofReal, hconj, div_eq_mul_inv, map_mul]
    ring
  have hC : ((∑ η : MulChar K ℂ, ‖∑ x : squareSet K, η x.val * (f x : ℂ)‖ ^ 2 : ℝ) : ℂ) =
      (((Fintype.card Kˣ : ℝ) * dotProduct f f : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    rw [Finset.sum_congr rfl fun η _ => hexp η, Finset.sum_comm]
    simp only [dotProduct, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
    rw [Finset.sum_eq_single x]
    · simp only [← Finset.mul_sum]
      have hx : quadraticChar K x.val = 1 := (Finset.mem_filter.mp x.property).2
      have hx0 : x.val ≠ 0 := fun h => by rw [h, quadraticChar_zero] at hx; norm_num at hx
      rw [div_self hx0]
      simp only [map_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
      have hcard : Fintype.card (MulChar K ℂ) = Fintype.card Kˣ :=
        Fintype.card_congr (MulChar.mulEquiv_units K ℂ).some.toEquiv
      rw [hcard]; ring
    · intro y _ hyx
      simp only [← Finset.mul_sum]
      have hy : quadraticChar K y.val = 1 := (Finset.mem_filter.mp y.property).2
      have hy0 : y.val ≠ 0 := fun h => by rw [h, quadraticChar_zero] at hy; norm_num at hy
      have hne1 : x.val / y.val ≠ 1 := fun h =>
        hyx (Subtype.ext ((div_eq_one_iff_eq hy0).mp h).symm)
      have hzero : ∑ η : MulChar K ℂ, η (x.val / y.val) = 0 := by
        obtain ⟨χ, hχ⟩ := MulChar.exists_apply_ne_one_of_hasEnoughRootsOfUnity K ℂ hne1
        apply (mul_eq_zero.mp (show (χ (x.val / y.val) - 1) *
            ∑ η : MulChar K ℂ, η (x.val / y.val) = 0 from by
          rw [sub_mul, one_mul, sub_eq_zero, Finset.mul_sum]
          exact Fintype.sum_equiv (Equiv.mulLeft χ) _ _ fun _ => rfl)).resolve_left
        exact sub_ne_zero.mpr hχ
      rw [hzero, mul_zero]
    · intro h; exact absurd (Finset.mem_univ x) h
  exact Complex.ofReal_injective hC

/-- The unrestricted single-pair signed kernel on `Q_q` has operator norm `≤ 1/2`
whenever `‖h₀(η)‖ ≤ 2` for every `η : MulChar K ℂ` (Parseval on `Kˣ`). -/
lemma matOpNormLe_signedPairKernel {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (hq : Fintype.card K % 4 = 1)
    (hMellin : ∀ η : MulChar K ℂ, ‖Paley.mellinSignedSum K hq η‖ ≤ 2) :
    matOpNormLe (signedPairKernel K) (1 / 2) := by
  classical
  let _ : Fintype (MulChar K ℂ) := Fintype.ofFinite _
  have hq_pos : (0 : ℝ) < (Fintype.card K : ℝ) := by exact_mod_cast Fintype.card_pos (α := K)
  have hq_ne : (Fintype.card K : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero (α := K)
  let k : K → ℝ := fun t =>
    if t = 0 ∨ t = 1 then 0
    else (1 / (4 * (Fintype.card K : ℝ))) * (quadraticChar K (1 - t) : ℝ) *
      ∑ u : K, (quadraticChar K (u * (u - 1) * (u - t)) : ℝ)
  have hconv : ∀ x y : squareSet K, signedPairKernel K x y = k (x.val / y.val) := by
    intro x y
    have hx : quadraticChar K x.val = 1 := (Finset.mem_filter.mp x.property).2
    have hy : quadraticChar K y.val = 1 := (Finset.mem_filter.mp y.property).2
    have hx0 : x.val ≠ 0 := fun h => by rw [h, quadraticChar_zero] at hx; norm_num at hx
    have hy0 : y.val ≠ 0 := fun h => by rw [h, quadraticChar_zero] at hy; norm_num at hy
    by_cases hxy : x = y
    · subst hxy
      simp only [signedPairKernel, unsignedPairKernel, k, Matrix.of_apply, ↓reduceIte, mul_zero,
        div_self hx0, or_true]
    · have hdiv0 : x.val / y.val ≠ 0 := div_ne_zero hx0 hy0
      have hdiv1 : x.val / y.val ≠ 1 := fun h => hxy (Subtype.ext (by
        have := (div_eq_one_iff_eq hy0).mp h; exact this))
      simp only [signedPairKernel, unsignedPairKernel, k, Matrix.of_apply, hxy, hdiv0, hdiv1,
        or_self, ↓reduceIte, quartetV]
      have hCxy : Spectral.projConfR K (some x.val) (some y.val) =
          (quadraticChar K (1 - x.val / y.val) : ℝ) := by
        rw [Spectral.projConfR_some_some hq]
        have h1 : x.val - y.val = (-1 : K) * y.val * (1 - x.val / y.val) := by
          field_simp [hy0]; ring
        rw [h1, map_mul, map_mul, quadraticChar_neg_one_of_card_mod_four hq, hy, one_mul, one_mul]
      have hsum : ∑ z : Option K,
            Spectral.projConfR K none z * Spectral.projConfR K (some 0) z *
            Spectral.projConfR K (some x.val) z * Spectral.projConfR K (some y.val) z =
          ∑ u : K, (quadraticChar K (u * (u - 1) * (u - x.val / y.val)) : ℝ) := by
        rw [Fintype.sum_option, Spectral.projConfR_diag hq, zero_mul, zero_mul, zero_mul, zero_add]
        refine (Fintype.sum_equiv (Equiv.mulLeft₀ y.val hy0) _ _ fun u => ?_).symm
        simp only [Equiv.mulLeft₀_apply, Spectral.projConfR_none_some hq, one_mul,
          Spectral.projConfR_some_some hq, zero_sub]
        have hneg : ∀ a : K, quadraticChar K (-a) = quadraticChar K a := fun a => by
          rw [show -a = (-1 : K) * a by ring, map_mul,
            quadraticChar_neg_one_of_card_mod_four hq, one_mul]
        have hxsub : x.val - y.val * u = (-1 : K) * y.val * (u - x.val / y.val) := by
          field_simp [hy0]; ring
        have hysub : y.val - y.val * u = (-1 : K) * y.val * (u - 1) := by ring
        rw [hneg (y.val * u), hxsub, hysub]
        simp only [map_mul, quadraticChar_neg_one_of_card_mod_four hq, hy, one_mul, Int.cast_mul]
        ring
      rw [hCxy, hsum]
      have hsqrt_ne : Real.sqrt (Fintype.card K : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hq_pos)
      field_simp [hq_pos.ne', hsqrt_ne]
      rw [Real.sq_sqrt hq_pos.le]
      ring
  -- The multiplier on squares is `(1/8)(h₀(η) + h₀(η χ))`, hence modulus `≤ 1/2`.
  let χℂ : MulChar K ℂ := (quadraticChar K).ringHomComp (Int.castRingHom ℂ)
  have hhat_le : ∀ η : MulChar K ℂ,
      ‖∑ t ∈ squareSet K, η t * (k t : ℂ)‖ ≤ 1 / 2 := by
    intro η
    have hsplit : ∑ t ∈ squareSet K, η t * (k t : ℂ) =
        ((1 / 8 : ℂ)) * (Paley.mellinSignedSum K hq η + Paley.mellinSignedSum K hq (η * χℂ)) := by
      have hind : ∀ t ∈ (Finset.univ.erase (0 : K)).erase (1 : K),
          (if t ∈ squareSet K then (1 : ℂ) else 0) = (1 + χℂ t) / 2 := by
        intro t ht
        have ht0 : t ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp ht).2).1
        rcases sq_eq_one_iff.mp (quadraticChar_sq_one ht0) with h1 | h1
        · have hm : t ∈ squareSet K := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩
          simp [hm, χℂ, h1]
        · have hm : t ∉ squareSet K := by intro h; have := (Finset.mem_filter.mp h).2; omega
          simp [hm, χℂ, h1]
      have hsub : squareSet K \ {1} ⊆ (Finset.univ.erase (0 : K)).erase (1 : K) := by
        intro t ht
        rcases Finset.mem_sdiff.mp ht with ⟨htQ, ht1⟩
        have hqt := (Finset.mem_filter.mp htQ).2
        have ht0 : t ≠ 0 := fun h => by rw [h, quadraticChar_zero] at hqt; norm_num at hqt
        exact Finset.mem_erase.mpr ⟨Finset.notMem_singleton.mp ht1,
          Finset.mem_erase.mpr ⟨ht0, Finset.mem_univ _⟩⟩
      have hQsum : ∑ t ∈ squareSet K, η t * (k t : ℂ) =
          ∑ t ∈ (Finset.univ.erase (0 : K)).erase (1 : K),
            ((1 + χℂ t) / 2) * (η t * (k t : ℂ)) := by
        have hdrop1 : ∑ t ∈ squareSet K, η t * (k t : ℂ) =
            ∑ t ∈ squareSet K \ {1}, η t * (k t : ℂ) := by
          refine (Finset.sum_subset Finset.sdiff_subset ?_).symm
          intro t ht hnot
          have ht1 : t = 1 := by
            by_contra h; exact hnot (Finset.mem_sdiff.mpr ⟨ht, Finset.notMem_singleton.mpr h⟩)
          simp [ht1, k]
        rw [hdrop1]
        have heq : ∑ t ∈ (Finset.univ.erase (0 : K)).erase (1 : K),
              ((1 + χℂ t) / 2) * (η t * (k t : ℂ)) =
            ∑ t ∈ (Finset.univ.erase (0 : K)).erase (1 : K),
              if t ∈ squareSet K then η t * (k t : ℂ) else 0 := by
          refine Finset.sum_congr rfl fun t ht => ?_
          rw [← hind t ht]; split_ifs <;> simp
        rw [heq, ← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext t
        simp only [Finset.mem_sdiff, Finset.mem_singleton, Finset.mem_filter, Finset.mem_erase,
          Finset.mem_univ, and_true]
        constructor
        · rintro ⟨htQ, ht1⟩
          have hqt := (Finset.mem_filter.mp htQ).2
          have ht0 : t ≠ 0 := fun h => by rw [h, quadraticChar_zero] at hqt; norm_num at hqt
          exact ⟨⟨ht1, ht0⟩, htQ⟩
        · rintro ⟨⟨ht1, _⟩, htQ⟩; exact ⟨htQ, ht1⟩
      rw [hQsum]
      simp only [Paley.mellinSignedSum]
      rw [← mul_add, ← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun t ht => ?_
      have ht1 : t ≠ 1 := (Finset.mem_erase.mp ht).1
      have ht0 : t ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp ht).2).1
      simp only [k, ht0, ht1, or_self, ↓reduceIte, MulChar.mul_apply, Complex.ofReal_mul,
        Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat, Complex.ofReal_natCast,
        Complex.ofReal_sum, Complex.ofReal_intCast]
      field_simp [hq_ne]
      ring
    rw [hsplit, norm_mul]
    have h18 : ‖(1 / 8 : ℂ)‖ = 1 / 8 := by norm_num
    rw [h18]
    have htri := norm_add_le (Paley.mellinSignedSum K hq η) (Paley.mellinSignedSum K hq (η * χℂ))
    linarith [hMellin η, hMellin (η * χℂ)]
  refine ⟨by norm_num, fun v => ?_⟩
  have hKpos : (0 : ℝ) < (Fintype.card Kˣ : ℝ) := by exact_mod_cast Fintype.card_pos (α := Kˣ)
  have hft : ∀ η : MulChar K ℂ,
      ∑ x : squareSet K, η x.val * ((signedPairKernel K *ᵥ v) x : ℂ) =
        (∑ t ∈ squareSet K, η t * (k t : ℂ)) * (∑ y : squareSet K, η y.val * (v y : ℂ)) := by
    intro η
    simp only [Matrix.mulVec, dotProduct, hconv, Complex.ofReal_sum, Complex.ofReal_mul,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    have hswap : ∀ y : squareSet K,
        ∑ x : squareSet K, η x.val * ((k (x.val / y.val) : ℂ) * (v y : ℂ)) =
          (∑ t ∈ squareSet K, η t * (k t : ℂ)) * (η y.val * (v y : ℂ)) := by
      intro y
      have hy : quadraticChar K y.val = 1 := (Finset.mem_filter.mp y.property).2
      have hy0 : y.val ≠ 0 := fun h => by rw [h, quadraticChar_zero] at hy; norm_num at hy
      rw [Finset.sum_mul]
      refine Finset.sum_bij (fun x _ => x.val / y.val) ?_ ?_ ?_ ?_
      · intro x _
        have hx : quadraticChar K x.val = 1 := (Finset.mem_filter.mp x.property).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        have ht := congrArg (quadraticChar K) (div_mul_cancel₀ x.val hy0)
        rwa [map_mul, hy, mul_one, hx] at ht
      · intro x₁ _ x₂ _ h
        exact Subtype.ext (mul_right_cancel₀ (inv_ne_zero hy0) (by simpa [div_eq_mul_inv] using h))
      · intro t ht
        have hqt := (Finset.mem_filter.mp ht).2
        have hty : t * y.val ∈ squareSet K :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [map_mul, hqt, hy, mul_one]⟩
        exact ⟨⟨t * y.val, hty⟩, Finset.mem_univ _, mul_div_cancel_right₀ t hy0⟩
      · intro x _
        have hx_eq : x.val = (x.val / y.val) * y.val := (div_mul_cancel₀ x.val hy0).symm
        rw [show η x.val = η (x.val / y.val) * η y.val by rw [← map_mul, ← hx_eq]]
        ring
    exact Finset.sum_congr rfl fun y _ => hswap y
  have hP1 := square_parseval (signedPairKernel K *ᵥ v)
  have hP2 := square_parseval v
  have hsum_le : ∑ η : MulChar K ℂ,
        ‖∑ x : squareSet K, η x.val * ((signedPairKernel K *ᵥ v) x : ℂ)‖ ^ 2 ≤
      (1 / 2 : ℝ) ^ 2 * ∑ η : MulChar K ℂ, ‖∑ y : squareSet K, η y.val * (v y : ℂ)‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun η _ => ?_
    rw [hft η, norm_mul, mul_pow]
    have hsq : ‖∑ t ∈ squareSet K, η t * (k t : ℂ)‖ ^ 2 ≤ (1 / 2 : ℝ) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hhat_le η) 2
    exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
  rw [hP1, hP2, mul_left_comm ((1 / 2 : ℝ) ^ 2)] at hsum_le
  exact le_of_mul_le_mul_left hsum_le hKpos

end OperatorNorms

section SignCommutation

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

/-- Action of `permPGL π` as a bijection on `localSet K`. -/
noncomputable def permLocal (hq : Fintype.card K % 4 = 1) (π : Equiv.Perm (Fin 3))
    (x : Spectral.localSet K) : Spectral.localSet K :=
  Classical.choose (permPGL_maps_localSet hq π x)

lemma permLocal_spec (hq : Fintype.card K % 4 = 1) (π : Equiv.Perm (Fin 3))
    (x : Spectral.localSet K) :
    Spectral.pgl2Act (permPGL π) (some x.val) = some (permLocal hq π x).val :=
  Classical.choose_spec (permPGL_maps_localSet hq π x)

/-- For `g = permPGL π`, the switching signs are constant across `{∞, 0, 1} ∪ localSet K`. -/
lemma permPGL_switch_const (hq : Fintype.card K % 4 = 1) (π : Equiv.Perm (Fin 3))
    (G : GL (Fin 2) K) (hG : Matrix.ProjGenLinGroup.mk G = permPGL π) :
    (quadraticChar K (G : Matrix (Fin 2) (Fin 2) K).det : ℝ) = 1 ∧
    ∀ u : Option K, (u = none ∨ u = some 0 ∨ u = some 1 ∨
      ∃ x : Spectral.localSet K, u = some x.val) →
      (quadraticChar K (Spectral.switchScale G u : K) : ℝ) =
        (quadraticChar K (Spectral.switchScale G (refMark (π⁻¹ 0)) : K) : ℝ) := by
  let t₀ : Option K := refMark (π⁻¹ 0)
  let t₁ : Option K := refMark (π⁻¹ 1)
  let t₂ : Option K := refMark (π⁻¹ 2)
  have h01 : t₀ ≠ t₁ := refMark_injective.ne (π⁻¹.injective.ne (by decide))
  have h02 : t₀ ≠ t₂ := refMark_injective.ne (π⁻¹.injective.ne (by decide))
  have h12 : t₁ ≠ t₂ := refMark_injective.ne (π⁻¹.injective.ne (by decide))
  have hspec0 : Spectral.pgl2Act (Matrix.ProjGenLinGroup.mk G) t₀ = none := by
    rw [hG]; simpa [t₀, refMark] using pgl2Act_permPGL (K := K) π (π⁻¹ 0)
  have hspec1 : Spectral.pgl2Act (Matrix.ProjGenLinGroup.mk G) t₁ = some 0 := by
    rw [hG]; simpa [t₁, refMark] using pgl2Act_permPGL (K := K) π (π⁻¹ 1)
  have hspec2 : Spectral.pgl2Act (Matrix.ProjGenLinGroup.mk G) t₂ = some 1 := by
    rw [hG]; simpa [t₂, refMark] using pgl2Act_permPGL (K := K) π (π⁻¹ 2)
  have hC01 : Spectral.projConfR K (some (0 : K)) (some 1) = 1 := by
    rw [Spectral.projConfR_symm hq, Spectral.projConfR_some_some hq, sub_zero, map_one]; norm_num
  have hC10 : Spectral.projConfR K (some (1 : K)) (some 0) = 1 := by
    rw [Spectral.projConfR_some_some hq, sub_zero, map_one]; norm_num
  have hC_ref : ∀ i j : Fin 3, i ≠ j →
      Spectral.projConfR K (refMark i) (refMark j) = 1 := fun i j hij => by
    fin_cases i <;> fin_cases j <;> simp only [refMark]
    · exact absurd rfl hij
    · exact Spectral.projConfR_none_some hq 0
    · exact Spectral.projConfR_none_some hq 1
    · exact Spectral.projConfR_some_none hq 0
    · exact absurd rfl hij
    · exact hC01
    · exact Spectral.projConfR_some_none hq 1
    · exact hC10
    · exact absurd rfl hij
  have hdet1 : (quadraticChar K (G : Matrix (Fin 2) (Fin 2) K).det : ℝ) = 1 := by
    have htri : Spectral.projConfR K (Spectral.pgl2Act (Matrix.ProjGenLinGroup.mk G) t₀)
          (Spectral.pgl2Act (Matrix.ProjGenLinGroup.mk G) t₁) *
        Spectral.projConfR K (Spectral.pgl2Act (Matrix.ProjGenLinGroup.mk G) t₁)
          (Spectral.pgl2Act (Matrix.ProjGenLinGroup.mk G) t₂) *
        Spectral.projConfR K (Spectral.pgl2Act (Matrix.ProjGenLinGroup.mk G) t₂)
          (Spectral.pgl2Act (Matrix.ProjGenLinGroup.mk G) t₀) =
        (quadraticChar K (G : Matrix (Fin 2) (Fin 2) K).det : ℝ) *
          (Spectral.projConfR K t₀ t₁ * Spectral.projConfR K t₁ t₂ *
            Spectral.projConfR K t₂ t₀) := by
      simp only [Spectral.projConfR_eq hq]
      exact_mod_cast Spectral.projConferenceMatrix_triangle_switching hq G t₀ t₁ t₂
    rw [hspec0, hspec1, hspec2, Spectral.projConfR_none_some hq 0, hC01,
      Spectral.projConfR_some_none hq 1,
      hC_ref _ _ (π⁻¹.injective.ne (by decide)),
      hC_ref _ _ (π⁻¹.injective.ne (by decide)),
      hC_ref _ _ (π⁻¹.injective.ne (by decide))] at htri
    norm_num at htri
    exact htri.symm
  refine ⟨hdet1, fun u hu => ?_⟩
  by_cases hut0 : u = t₀
  · rw [hut0]
  · have hsq : (quadraticChar K (Spectral.switchScale G t₀ : K) : ℝ) ^ 2 = 1 := by
      exact_mod_cast quadraticChar_sq_one (Spectral.switchScale G t₀).ne_zero
    have hgu_ne_none : Spectral.pgl2Act (Matrix.ProjGenLinGroup.mk G) u ≠ none := by
      intro h0
      exact hut0 ((Spectral.pgl2Act_bijective _).1 (h0.trans hspec0.symm))
    cases hgu : Spectral.pgl2Act (Matrix.ProjGenLinGroup.mk G) u with
    | none => exact absurd hgu hgu_ne_none
    | some w =>
      have hCt0u : Spectral.projConfR K t₀ u = 1 := by
        rcases hu with rfl | rfl | rfl | ⟨x, rfl⟩
        · exact hC_ref (π⁻¹ 0) 0 (fun h => hut0 (by simp [t₀, refMark, h]))
        · exact hC_ref (π⁻¹ 0) 1 (fun h => hut0 (by simp [t₀, refMark, h]))
        · exact hC_ref (π⁻¹ 0) 2 (fun h => hut0 (by simp [t₀, refMark, h]))
        · have hxD := (Finset.mem_filter.mp x.property).2
          unfold t₀
          generalize π⁻¹ 0 = i
          fin_cases i
          · simp only [refMark]; exact Spectral.projConfR_none_some hq x.val
          · simp only [refMark]
            rw [Spectral.projConfR_symm hq, Spectral.projConfR_some_some hq, sub_zero, hxD.1]
            norm_num
          · simp only [refMark]
            rw [Spectral.projConfR_symm hq, Spectral.projConfR_some_some hq, hxD.2]; norm_num
      have hsw := Spectral.projConfR_switching hq G t₀ u
      rw [hspec0, hgu, hdet1, one_mul, hCt0u, Spectral.projConfR_none_some hq w] at hsw
      change _ = (quadraticChar K (Spectral.switchScale G t₀ : K) : ℝ)
      rw [mul_one] at hsw
      linear_combination
        (quadraticChar K (Spectral.switchScale G t₀ : K) : ℝ) * -hsw +
        (quadraticChar K (Spectral.switchScale G u : K) : ℝ) * -hsq

lemma commute_permMat_of_invariant (hq : Fintype.card K % 4 = 1) (π : Equiv.Perm (Fin 3))
    (M : Matrix (Spectral.localSet K) (Spectral.localSet K) ℝ)
    (hinv : ∀ x y : Spectral.localSet K, M (permLocal hq π x) (permLocal hq π y) = M x y) :
    permMat K π * M = M * permMat K π := by
  ext x y
  simp only [Matrix.mul_apply, permMat, Matrix.of_apply]
  have hleft : ∑ z : Spectral.localSet K,
      (if Spectral.pgl2Act (permPGL π) (some z.val) = some x.val then (1 : ℝ) else 0) * M z y =
      M (permLocal hq π⁻¹ x) y := by
    rw [Finset.sum_eq_single (permLocal hq π⁻¹ x)]
    · have hact : Spectral.pgl2Act (permPGL π) (some (permLocal hq π⁻¹ x).val) = some x.val := by
        rw [← permLocal_spec hq π⁻¹ x, ← Spectral.pgl2Act_mul, ← permPGL_mul, mul_inv_cancel,
          permPGL_one, Spectral.pgl2Act_one]
      simp [hact]
    · intro z _ hzne
      have hne : Spectral.pgl2Act (permPGL π) (some z.val) ≠ some x.val := by
        intro h
        apply hzne
        have h1 : Spectral.pgl2Act (permPGL π⁻¹) (some x.val) = some z.val := by
          rw [← h, ← Spectral.pgl2Act_mul, ← permPGL_mul, inv_mul_cancel, permPGL_one,
            Spectral.pgl2Act_one]
        exact Subtype.ext (Option.some_injective _ (h1.symm.trans (permLocal_spec hq π⁻¹ x)))
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hright : ∑ z : Spectral.localSet K,
      M x z * (if Spectral.pgl2Act (permPGL π) (some y.val) = some z.val then (1 : ℝ) else 0) =
      M x (permLocal hq π y) := by
    rw [Finset.sum_eq_single (permLocal hq π y)]
    · simp [permLocal_spec hq π y]
    · intro z _ hzne
      have hne : Spectral.pgl2Act (permPGL π) (some y.val) ≠ some z.val := by
        rw [permLocal_spec hq π y]
        exact fun h => hzne (Subtype.ext (Option.some_injective _ h).symm)
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hleft, hright, ← hinv (permLocal hq π⁻¹ x) y]
  have hxx : permLocal hq π (permLocal hq π⁻¹ x) = x := by
    apply Subtype.ext; apply Option.some_injective
    rw [← permLocal_spec hq π, ← permLocal_spec hq π⁻¹, ← Spectral.pgl2Act_mul, ← permPGL_mul,
      mul_inv_cancel, permPGL_one, Spectral.pgl2Act_one]
  rw [hxx]

private lemma conf_perm (hq : Fintype.card K % 4 = 1) (π : Equiv.Perm (Fin 3))
    (x y : Spectral.localSet K) :
    Spectral.projConfR K (some (permLocal hq π x).val) (some (permLocal hq π y).val) =
      Spectral.projConfR K (some x.val) (some y.val) := by
  rcases Matrix.ProjGenLinGroup.mk_surjective (permPGL (K := K) π) with ⟨G, hG⟩
  rcases permPGL_switch_const hq π G hG with ⟨hdet1, hconst⟩
  rw [← permLocal_spec hq π x, ← permLocal_spec hq π y, ← hG,
    Spectral.projConfR_switching hq G (some x.val) (some y.val),
    hdet1, one_mul, hconst (some x.val) (Or.inr (Or.inr (Or.inr ⟨x, rfl⟩))),
    hconst (some y.val) (Or.inr (Or.inr (Or.inr ⟨y, rfl⟩)))]
  have hsq : (quadraticChar K (Spectral.switchScale G (refMark (π⁻¹ 0)) : K) : ℝ) ^ 2 = 1 := by
    exact_mod_cast quadraticChar_sq_one (Spectral.switchScale G (refMark (π⁻¹ 0))).ne_zero
  rw [← sq, hsq, one_mul]

lemma commute_permMat_localX (hq : Fintype.card K % 4 = 1) (π : Equiv.Perm (Fin 3)) :
    permMat K π * Spectral.localX K = Spectral.localX K * permMat K π := by
  refine commute_permMat_of_invariant hq π _ fun x y => ?_
  simp only [Spectral.localX, Matrix.of_apply, Spectral.projU, Matrix.smul_apply, conf_perm]

lemma quartetV_perm_invariance (hq : Fintype.card K % 4 = 1) (π : Equiv.Perm (Fin 3))
    {a b c d : Option K}
    (ha : a = none ∨ a = some 0 ∨ a = some 1 ∨ ∃ x : Spectral.localSet K, a = some x.val)
    (hb : b = none ∨ b = some 0 ∨ b = some 1 ∨ ∃ x : Spectral.localSet K, b = some x.val)
    (hc : c = none ∨ c = some 0 ∨ c = some 1 ∨ ∃ x : Spectral.localSet K, c = some x.val)
    (hd : d = none ∨ d = some 0 ∨ d = some 1 ∨ ∃ x : Spectral.localSet K, d = some x.val) :
    quartetV K (Spectral.pgl2Act (permPGL π) a) (Spectral.pgl2Act (permPGL π) b)
      (Spectral.pgl2Act (permPGL π) c) (Spectral.pgl2Act (permPGL π) d) =
      quartetV K a b c d := by
  rcases Matrix.ProjGenLinGroup.mk_surjective (permPGL (K := K) π) with ⟨G, hG⟩
  rcases permPGL_switch_const hq π G hG with ⟨_, hconst⟩
  rw [← hG, quartetV_switching hq G a b c d, hconst a ha, hconst b hb, hconst c hc, hconst d hd]
  have hsq : (quadraticChar K (Spectral.switchScale G (refMark (π⁻¹ 0)) : K) : ℝ) ^ 2 = 1 := by
    exact_mod_cast quadraticChar_sq_one (Spectral.switchScale G (refMark (π⁻¹ 0))).ne_zero
  have h4 : (quadraticChar K (Spectral.switchScale G (refMark (π⁻¹ 0)) : K) : ℝ) *
      (quadraticChar K (Spectral.switchScale G (refMark (π⁻¹ 0)) : K) : ℝ) *
      (quadraticChar K (Spectral.switchScale G (refMark (π⁻¹ 0)) : K) : ℝ) *
      (quadraticChar K (Spectral.switchScale G (refMark (π⁻¹ 0)) : K) : ℝ) = 1 := by nlinarith
  rw [h4, one_mul]

private lemma refMark_mem (i : Fin 3) :
    refMark (K := K) i = none ∨ refMark i = some (0 : K) ∨ refMark i = some (1 : K) ∨
      ∃ x : Spectral.localSet K, refMark i = some x.val := by
  fin_cases i <;> simp [refMark]

lemma commute_permMat_opV (hq : Fintype.card K % 4 = 1) (π : Equiv.Perm (Fin 3)) :
    permMat K π * opV K = opV K * permMat K π := by
  refine commute_permMat_of_invariant hq π _ fun x y => ?_
  have hiff : permLocal hq π x = permLocal hq π y ↔ x = y := by
    constructor
    · intro h
      have h1 : Spectral.pgl2Act (permPGL π) (some x.val) =
          Spectral.pgl2Act (permPGL π) (some y.val) := by
        rw [permLocal_spec hq, permLocal_spec hq, h]
      exact Subtype.ext (Option.some_injective _ ((Spectral.pgl2Act_bijective _).1 h1))
    · intro h; subst h; rfl
  simp only [opV, Matrix.diagonal_apply, hiff]
  by_cases hxy : x = y
  · subst hxy
    simp only [↓reduceIte, vertexV]
    have hinv := quartetV_perm_invariance hq π
      (a := refMark (π⁻¹ 0)) (b := refMark (π⁻¹ 1)) (c := refMark (π⁻¹ 2)) (d := some x.val)
      (refMark_mem _) (refMark_mem _) (refMark_mem _)
      (Or.inr (Or.inr (Or.inr ⟨x, rfl⟩)))
    have h0 : Spectral.pgl2Act (permPGL π) (refMark (π⁻¹ 0)) = (none : Option K) := by
      simpa [refMark] using pgl2Act_permPGL (K := K) π (π⁻¹ 0)
    have h1 : Spectral.pgl2Act (permPGL π) (refMark (π⁻¹ 1)) = some (0 : K) := by
      simpa [refMark] using pgl2Act_permPGL (K := K) π (π⁻¹ 1)
    have h2 : Spectral.pgl2Act (permPGL π) (refMark (π⁻¹ 2)) = some (1 : K) := by
      simpa [refMark] using pgl2Act_permPGL (K := K) π (π⁻¹ 2)
    rw [h0, h1, h2, permLocal_spec hq π x] at hinv
    rw [hinv]
    simp only [quartetV]; congr 1
    refine Finset.sum_congr rfl fun z _ => ?_
    have hprod : Spectral.projConfR K (refMark (π⁻¹ 0)) z *
        Spectral.projConfR K (refMark (π⁻¹ 1)) z *
        Spectral.projConfR K (refMark (π⁻¹ 2)) z =
        Spectral.projConfR K none z * Spectral.projConfR K (some 0) z *
        Spectral.projConfR K (some 1) z := by
      have hfe := Fintype.prod_equiv π⁻¹
        (fun i : Fin 3 => Spectral.projConfR K (refMark (π⁻¹ i)) z)
        (fun i : Fin 3 => Spectral.projConfR K (refMark i) z) (fun _ => rfl)
      simp only [Fin.prod_univ_three, refMark] at hfe
      exact hfe
    calc _ = (Spectral.projConfR K (refMark (π⁻¹ 0)) z *
            Spectral.projConfR K (refMark (π⁻¹ 1)) z *
            Spectral.projConfR K (refMark (π⁻¹ 2)) z) *
            Spectral.projConfR K (some x.val) z := by ring
      _ = _ := by rw [hprod]
  · simp [hxy]

private lemma opB0_perm (hq : Fintype.card K % 4 = 1) (π : Equiv.Perm (Fin 3))
    (x y : Spectral.localSet K) :
    opB0 K (permLocal hq π x) (permLocal hq π y) = opB0 K x y := by
  have hiff : permLocal hq π x = permLocal hq π y ↔ x = y := by
    constructor
    · intro h
      have h1 : Spectral.pgl2Act (permPGL π) (some x.val) =
          Spectral.pgl2Act (permPGL π) (some y.val) := by
        rw [permLocal_spec hq, permLocal_spec hq, h]
      exact Subtype.ext (Option.some_injective _ ((Spectral.pgl2Act_bijective _).1 h1))
    · intro h; subst h; rfl
  simp only [opB0, Matrix.of_apply, hiff]
  by_cases hxy : x = y
  · simp [hxy]
  · simp only [hxy, ↓reduceIte]
    congr 1
    have hpair : ∀ i j : Fin 3,
        quartetV K (refMark i) (refMark j) (some (permLocal hq π x).val)
            (some (permLocal hq π y).val) =
        quartetV K (refMark (π⁻¹ i)) (refMark (π⁻¹ j)) (some x.val) (some y.val) := by
      intro i j
      have hinv := quartetV_perm_invariance hq π
        (a := refMark (π⁻¹ i)) (b := refMark (π⁻¹ j)) (c := some x.val) (d := some y.val)
        (refMark_mem _) (refMark_mem _)
        (Or.inr (Or.inr (Or.inr ⟨x, rfl⟩)))
        (Or.inr (Or.inr (Or.inr ⟨y, rfl⟩)))
      simpa [pgl2Act_permPGL, permLocal_spec hq] using hinv
    have hsym : ∀ a b : Option K,
        quartetV K a b (some x.val) (some y.val) = quartetV K b a (some x.val) (some y.val) := by
      intro a b; simp only [quartetV]; congr 1
      exact Finset.sum_congr rfl fun z _ => by ring
    change quartetV K (refMark 0) (refMark 1) _ _ + quartetV K (refMark 0) (refMark 2) _ _ +
        quartetV K (refMark 1) (refMark 2) _ _ =
      quartetV K (refMark 0) (refMark 1) _ _ + quartetV K (refMark 0) (refMark 2) _ _ +
        quartetV K (refMark 1) (refMark 2) _ _
    rw [hpair 0 1, hpair 0 2, hpair 1 2]
    let f := fun i j : Fin 3 => quartetV K (refMark i) (refMark j) (some x.val) (some y.val)
    have hsum (σ : Equiv.Perm (Fin 3)) :
        ∑ i, ∑ j, f (σ i) (σ j) = ∑ i, ∑ j, f i j :=
      Fintype.sum_equiv σ _ _ fun _ => Fintype.sum_equiv σ _ _ fun _ => rfl
    have hdiag := Fintype.sum_equiv π⁻¹ (fun i => f (π⁻¹ i) (π⁻¹ i)) (fun i => f i i)
      (fun _ => rfl)
    have h := hsum π⁻¹
    simp only [Fin.sum_univ_three, f] at h hdiag
    linarith only [h, hdiag, hsym (refMark 1) (refMark 0), hsym (refMark 2) (refMark 0),
      hsym (refMark 2) (refMark 1), hsym (refMark (π⁻¹ 1)) (refMark (π⁻¹ 0)),
      hsym (refMark (π⁻¹ 2)) (refMark (π⁻¹ 0)), hsym (refMark (π⁻¹ 2)) (refMark (π⁻¹ 1))]

lemma commute_permMat_opB0 (hq : Fintype.card K % 4 = 1) (π : Equiv.Perm (Fin 3)) :
    permMat K π * opB0 K = opB0 K * permMat K π :=
  commute_permMat_of_invariant hq π _ (opB0_perm hq π)

lemma commute_permMat_opB1 (hq : Fintype.card K % 4 = 1) (π : Equiv.Perm (Fin 3)) :
    permMat K π * opB1 K = opB1 K * permMat K π := by
  refine commute_permMat_of_invariant hq π _ fun x y => ?_
  simp only [opB1, Matrix.of_apply, conf_perm, opB0_perm]

lemma commute_signProj_of_commute_permMat {M : Matrix (Spectral.localSet K) (Spectral.localSet K) ℝ}
    (h : ∀ π : Equiv.Perm (Fin 3), permMat K π * M = M * permMat K π) :
    signProj K * M = M * signProj K := by
  simp only [signProj, Matrix.smul_mul, Matrix.mul_smul, Matrix.sum_mul, Matrix.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun π _ => ?_
  rw [h π]

lemma commute_permMat_opBb (hq : Fintype.card K % 4 = 1) (π : Equiv.Perm (Fin 3)) (b : ℝ) :
    permMat K π * opBb K b = opBb K b * permMat K π := by
  simp only [opBb, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
    commute_permMat_opB0 hq π, commute_permMat_opB1 hq π]

/-- The operator in `prop:force`. -/
@[expose] noncomputable def forcingY (K : Type*) [Field K] [Fintype K] [DecidableEq K]
    (b lam gam eta : ℝ) : Matrix (Spectral.localSet K) (Spectral.localSet K) ℝ :=
  opBb K b + lam • Spectral.localX K + gam • opV K + eta •
    (Spectral.localX K * opV K + opV K * Spectral.localX K)

lemma commute_permMat_forcingY (hq : Fintype.card K % 4 = 1) (π : Equiv.Perm (Fin 3))
    (b lam gam eta : ℝ) :
    permMat K π * forcingY K b lam gam eta = forcingY K b lam gam eta * permMat K π := by
  have hX := commute_permMat_localX hq π
  have hV := commute_permMat_opV hq π
  have hBb := commute_permMat_opBb hq π b
  have hXV : permMat K π * (Spectral.localX K * opV K) =
      (Spectral.localX K * opV K) * permMat K π := by
    rw [← Matrix.mul_assoc, hX, Matrix.mul_assoc, hV, ← Matrix.mul_assoc]
  have hVX : permMat K π * (opV K * Spectral.localX K) =
      (opV K * Spectral.localX K) * permMat K π := by
    rw [← Matrix.mul_assoc, hV, Matrix.mul_assoc, hX, ← Matrix.mul_assoc]
  simp only [forcingY, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
    hBb, hX, hV, hXV, hVX]

lemma commute_signProj_localX (hq : Fintype.card K % 4 = 1) :
    signProj K * Spectral.localX K = Spectral.localX K * signProj K :=
  commute_signProj_of_commute_permMat fun π => commute_permMat_localX hq π

lemma commute_signProj_opV (hq : Fintype.card K % 4 = 1) :
    signProj K * opV K = opV K * signProj K :=
  commute_signProj_of_commute_permMat fun π => commute_permMat_opV hq π

lemma commute_signProj_opB0 (hq : Fintype.card K % 4 = 1) :
    signProj K * opB0 K = opB0 K * signProj K :=
  commute_signProj_of_commute_permMat fun π => commute_permMat_opB0 hq π

lemma commute_signProj_opB1 (hq : Fintype.card K % 4 = 1) :
    signProj K * opB1 K = opB1 K * signProj K :=
  commute_signProj_of_commute_permMat fun π => commute_permMat_opB1 hq π

lemma commute_signProj_opBb (hq : Fintype.card K % 4 = 1) (b : ℝ) :
    signProj K * opBb K b = opBb K b * signProj K :=
  commute_signProj_of_commute_permMat fun π => commute_permMat_opBb hq π b

lemma commute_signProj_forcingY (hq : Fintype.card K % 4 = 1) (b lam gam eta : ℝ) :
    signProj K * forcingY K b lam gam eta = forcingY K b lam gam eta * signProj K :=
  commute_signProj_of_commute_permMat fun π => commute_permMat_forcingY hq π b lam gam eta

end SignCommutation

section FixedPointsAndRichCounting

/-- A nonidentity element of `PGL₂(K)` fixes at most two points of `ℙ¹(K) = Option K`. -/
theorem card_pgl2Act_fixedPoints_le_two {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    {g : PGL(Fin 2, K)} (hg : g ≠ 1) :
    (Finset.univ.filter fun x : Option K => Spectral.pgl2Act g x = x).card ≤ 2 := by
  by_contra! h
  obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ := Finset.two_lt_card_iff.mp h
  apply hg
  apply Spectral.pgl2Act_eq_of_eq_three hab hac hbc
  · rw [Spectral.pgl2Act_one]; exact (Finset.mem_filter.mp ha).2
  · rw [Spectral.pgl2Act_one]; exact (Finset.mem_filter.mp hb).2
  · rw [Spectral.pgl2Act_one]; exact (Finset.mem_filter.mp hc).2

/-- The original-chart projectivity permuting a distinct triple `(t₀, t₁, u)` by `π ∈ S₃`. -/
@[expose] noncomputable def triplePermMap {K : Type*} [Field K] {t₀ t₁ u : Option K}
    (h01 : t₀ ≠ t₁) (h02 : t₀ ≠ u) (h12 : t₁ ≠ u) (π : Equiv.Perm (Fin 3)) : PGL(Fin 2, K) :=
  (Spectral.tripleChart h01 h02 h12)⁻¹ * permPGL π * Spectral.tripleChart h01 h02 h12

/-- Send a distinct ordered pair to infinity and zero. -/
lemma pairChart_exists {K : Type*} [Field K] {t₀ t₁ : Option K} (h01 : t₀ ≠ t₁) :
    ∃ c : PGL(Fin 2, K), Spectral.pgl2Act c t₀ = none ∧ Spectral.pgl2Act c t₁ = some 0 := by
  by_cases ht0 : t₀ = none
  · subst ht0
    cases t₁ with
    | none => exact absurd rfl h01
    | some a =>
      have h1 : (none : Option K) ≠ some a := by simp
      have h2 : (none : Option K) ≠ some (a + 1) := by simp
      have h3 : (some a : Option K) ≠ some (a + 1) := by simp
      exact ⟨Spectral.tripleChart h1 h2 h3, (Spectral.tripleChart_spec h1 h2 h3).1,
        (Spectral.tripleChart_spec h1 h2 h3).2.1⟩
  · cases t₀ with
    | none => exact absurd rfl ht0
    | some a =>
      cases t₁ with
      | none =>
        have h1 : (some a : Option K) ≠ none := by simp
        have h2 : (some a : Option K) ≠ some (a + 1) := by simp
        have h3 : (none : Option K) ≠ some (a + 1) := by simp
        exact ⟨Spectral.tripleChart h1 h2 h3, (Spectral.tripleChart_spec h1 h2 h3).1,
          (Spectral.tripleChart_spec h1 h2 h3).2.1⟩
      | some b =>
        have h1 : (some a : Option K) ≠ some b := h01
        have h2 : (some a : Option K) ≠ none := by simp
        have h3 : (some b : Option K) ≠ none := by simp
        exact ⟨Spectral.tripleChart h1 h2 h3, (Spectral.tripleChart_spec h1 h2 h3).1,
          (Spectral.tripleChart_spec h1 h2 h3).2.1⟩

open Spectral Incidence
open scoped LinearAlgebra.Projectivization

variable {K : Type*} [Field K]

private abbrev Pin (K : Type*) := Option K × Option K
private abbrev Quad (K : Type*) := Pin K × Pin K
private abbrev Perm₃ := Equiv.Perm (Fin 3)
private abbrev swapPins : Perm₃ := Equiv.swap 0 1
private abbrev swapLast : Perm₃ := Equiv.swap 1 2
private abbrev cycle : Perm₃ := swapPins * swapLast

open Classical in
/-- Permute the two pins and the third mark, extending by the identity on repeated marks. -/
@[expose] noncomputable def markPerm (π : Equiv.Perm (Fin 3)) (p : Option K × Option K)
    (u : Option K) : PGL(Fin 2, K) :=
  if h : p.1 ≠ p.2 ∧ p.1 ≠ u ∧ p.2 ≠ u then triplePermMap h.1 h.2.1 h.2.2 π else 1

/-- Change from the return map for the second mark to that for the first. -/
@[expose] noncomputable def relPermMap (π : Equiv.Perm (Fin 3))
    (q : (Option K × Option K) × (Option K × Option K)) : PGL(Fin 2, K) :=
  (markPerm π q.1 q.2.1)⁻¹ * markPerm π q.1 q.2.2

/-- Action of `markPerm π p u` on the three distinct marks `(p.1, p.2, u)`. -/
lemma mark_spec (π : Equiv.Perm (Fin 3)) {p : Option K × Option K} {u : Option K}
    (h : p.1 ≠ p.2 ∧ p.1 ≠ u ∧ p.2 ≠ u) (i : Fin 3) :
    pgl2Act (markPerm π p u) (![p.1, p.2, u] i) = ![p.1, p.2, u] (π i) := by
  let g := tripleChart h.1 h.2.1 h.2.2
  have hs (j : Fin 3) : pgl2Act g (![p.1, p.2, u] j) = refMark j := by
    obtain ⟨h0, h1, h2⟩ := tripleChart_spec h.1 h.2.1 h.2.2
    fin_cases j
    · exact h0
    · exact h1
    · exact h2
  apply (pgl2Act_bijective g).1
  rw [markPerm, dite_eq_left h, triplePermMap, ← pgl2Act_mul]
  change pgl2Act (g * (g⁻¹ * permPGL π * g)) _ = _
  rw [← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul, pgl2Act_mul, hs, pgl2Act_permPGL, hs]

private lemma mark_swap (π : Perm₃) {p : Pin K} {u : Option K}
    (h : p.1 ≠ p.2 ∧ p.1 ≠ u ∧ p.2 ≠ u) :
    markPerm (swapPins * π * swapPins) p.swap u = markPerm π p u := by
  have hs : p.swap.1 ≠ p.swap.2 ∧ p.swap.1 ≠ u ∧ p.swap.2 ≠ u :=
    ⟨h.1.symm, h.2.2, h.2.1⟩
  have he (i : Fin 3) : ![p.swap.1, p.swap.2, u] (swapPins i) = ![p.1, p.2, u] i := by
    fin_cases i <;> rfl
  have ha (i : Fin 3) :
      pgl2Act (markPerm (swapPins * π * swapPins) p.swap u) (![p.1, p.2, u] i) =
        pgl2Act (markPerm π p u) (![p.1, p.2, u] i) := by
    rw [mark_spec π h, ← he i, mark_spec _ hs]
    simp only [Equiv.Perm.mul_apply, swapPins, Equiv.swap_apply_self]
    exact he _
  exact pgl2Act_eq_of_eq_three h.1 h.2.1 h.2.2 (ha 0) (ha 1) (ha 2)

-- Work in an independent affine chart. Only equivariance of the option model is needed.
private structure PairChart (p : Pin K) where
  c : PGL(Fin 2, K)
  z : Option K → K
  inf : c • optionEquivProj p.1 = inftyPt K
  zero : c • optionEquivProj p.2 = affinePt 0
  coord : ∀ x, p.1 ≠ x → c • optionEquivProj x = affinePt (z x)

private lemma chart_exists {p : Pin K} {u : Option K}
    (h : p.1 ≠ p.2 ∧ p.1 ≠ u ∧ p.2 ≠ u) : Nonempty (PairChart p) := by
  obtain ⟨c, hc, hd, _⟩ := exists_pgl2_map_three (optionEquivProj.injective.ne h.1)
    (optionEquivProj.injective.ne h.2.1) (optionEquivProj.injective.ne h.2.2)
  have hex (x : Option K) : ∃ a : K, p.1 ≠ x → c • optionEquivProj x = affinePt a := by
    rcases eq_inftyPt_or_exists_affinePt (c • optionEquivProj x) with hx | ⟨a, ha⟩
    · exact ⟨0, fun hn => (hn (optionEquivProj.injective
        (MulAction.injective c (hc.trans hx.symm)))).elim⟩
    · exact ⟨a, fun _ => ha⟩
  choose z hz using hex
  exact ⟨⟨c, z, hc, hd, hz⟩⟩

private lemma PairChart.inj {p : Pin K} (C : PairChart p) {x y : Option K}
    (hx : p.1 ≠ x) (hy : p.1 ≠ y) (he : C.z x = C.z y) : x = y := by
  apply optionEquivProj.injective
  apply MulAction.injective C.c
  dsimp only
  rw [C.coord x hx, C.coord y hy, he]

private lemma PairChart.nz {p : Pin K} (C : PairChart p) {x : Option K}
    (hx : p.1 ≠ x) (hx' : p.2 ≠ x) : C.z x ≠ 0 := by
  intro he
  apply hx'
  apply optionEquivProj.injective
  apply MulAction.injective C.c
  dsimp only
  rw [C.zero, C.coord x hx, he]

-- A projectivity taking infinity to zero is determined by its pole and one finite value.
private lemma pole_formula {g : PGL(Fin 2, K)} {r s t : K}
    (h0 : g • inftyPt K = affinePt 0) (hr : g • affinePt r = inftyPt K)
    (hs : g • affinePt s = affinePt t) (x y : K) :
    g • affinePt x = affinePt y ↔ y * (x - r) = t * (s - r) := by
  obtain ⟨a, b, c, hb, rfl⟩ := exists_affineMobius_of_smul_infty_ne
    (h0 ▸ (affinePt_ne_inftyPt 0) : g • inftyPt K ≠ inftyPt K)
  have ha : a = 0 := by
    rcases eq_inftyPt_or_exists_affinePt
        ((affineMobius a b c hb)⁻¹ • affinePt a) with h | ⟨v, hv⟩
    · apply affinePt_injective
      rw [← h0, ← h, smul_inv_smul]
    · have he := congrArg (fun z => affineMobius a b c hb • z) hv
      rw [smul_inv_smul] at he
      have := ((affineMobius_smul_affinePt_iff _ _ _ hb v a).mp he.symm).2
      simp [hb.symm] at this
  subst a
  have hc : c = r := by
    rcases eq_inftyPt_or_exists_affinePt (affineMobius 0 b c hb • affinePt c) with h | ⟨v, hv⟩
    · exact affinePt_injective (MulAction.injective _ (h.trans hr.symm))
    · exact (((affineMobius_smul_affinePt_iff _ _ _ hb _ _).mp hv).1 rfl).elim
  subst c
  rw [affineMobius_smul_affinePt_iff, sub_zero] at hs ⊢
  rw [hs.2]
  exact ⟨And.right, fun he => ⟨fun h => hb (by rw [← he, h, sub_self, mul_zero]), he⟩⟩

private def pole (π : Perm₃) (a : K) := if π = cycle then a else 0
private def coeff (π : Perm₃) (a : K) := if π = cycle then -(a ^ 2) else a ^ 2

private lemma PairChart.formula {p : Pin K} (C : PairChart p) {π : Perm₃}
    (hπ : π = swapPins ∨ π = cycle) {u : Option K} (h : p.1 ≠ p.2 ∧ p.1 ≠ u ∧ p.2 ≠ u)
    (x y : K) :
    (C.c * markPerm π p u * C.c⁻¹) • affinePt x = affinePt y ↔
      y * (x - pole π (C.z u)) = coeff π (C.z u) := by
  let g := C.c * markPerm π p u * C.c⁻¹
  have he (i : Fin 3) :
      g • C.c • optionEquivProj (![p.1, p.2, u] i) =
        C.c • optionEquivProj (![p.1, p.2, u] (π i)) := by
    rw [show g = _ from rfl, mul_smul, inv_smul_smul, mul_smul,
      ← optionEquivProj_pgl2Act, mark_spec _ h]
  have h0 := he 0
  have h1 := he 1
  have h2 := he 2
  rcases hπ with rfl | rfl
  · change g • C.c • optionEquivProj p.1 = C.c • optionEquivProj p.2 at h0
    change g • C.c • optionEquivProj p.2 = C.c • optionEquivProj p.1 at h1
    change g • C.c • optionEquivProj u = C.c • optionEquivProj u at h2
    rw [C.inf, C.zero] at h0 h1
    rw [C.coord _ h.2.1] at h2
    simpa [pole, coeff, show swapPins ≠ cycle by decide, sq] using pole_formula h0 h1 h2 x y
  · change g • C.c • optionEquivProj p.1 = C.c • optionEquivProj p.2 at h0
    change g • C.c • optionEquivProj p.2 = C.c • optionEquivProj u at h1
    change g • C.c • optionEquivProj u = C.c • optionEquivProj p.1 at h2
    rw [C.inf, C.zero] at h0
    rw [C.zero, C.coord _ h.2.1] at h1
    rw [C.inf, C.coord _ h.2.1] at h2
    simpa [pole, coeff, sq] using pole_formula h0 h2 h1 x y

-- In these coordinates the relative map has slope (a / b)². For the cycle,
-- its intercept a(1 - a / b) identifies a once the ratio has been chosen.
private lemma PairChart.relative {p : Pin K} (C : PairChart p) {π : Perm₃}
    (hπ : π = swapPins ∨ π = cycle) {u w : Option K}
    (hu : p.1 ≠ p.2 ∧ p.1 ≠ u ∧ p.2 ≠ u) (hw : p.1 ≠ p.2 ∧ p.1 ≠ w ∧ p.2 ≠ w)
    (x : K) :
    (C.c * relPermMap π (p, u, w) * C.c⁻¹) • affinePt x =
      affinePt (pole π (C.z u) + (C.z u / C.z w) ^ 2 * (x - pole π (C.z w))) := by
  have hw0 := C.nz hw.2.1 hw.2.2
  have hu0 := C.nz hu.2.1 hu.2.2
  let r := (C.z u / C.z w) ^ 2
  have hr : r ≠ 0 := pow_ne_zero _ (div_ne_zero hu0 hw0)
  have he : coeff π (C.z u) = r * coeff π (C.z w) := by
    unfold coeff r
    split <;> field_simp
  let A := C.c * markPerm π p u * C.c⁻¹
  let B := C.c * markPerm π p w * C.c⁻¹
  have hAB : C.c * relPermMap π (p, u, w) * C.c⁻¹ = A⁻¹ * B := by
    simp only [relPermMap, A, B]
    group
  rw [hAB, mul_smul, inv_smul_eq_iff]
  have hiff (y : K) : B • affinePt x = affinePt y ↔
      A • affinePt (pole π (C.z u) + r * (x - pole π (C.z w))) = affinePt y := by
    rw [C.formula hπ hw, C.formula hπ hu, add_sub_cancel_left, he, mul_left_comm,
      mul_right_inj' hr]
  rcases eq_inftyPt_or_exists_affinePt (B • affinePt x) with hb | ⟨y, hy⟩
  · rcases eq_inftyPt_or_exists_affinePt
        (A • affinePt (pole π (C.z u) + r * (x - pole π (C.z w)))) with ha | ⟨y, hy⟩
    · exact hb.trans ha.symm
    · exact (affinePt_ne_inftyPt y (((hiff y).mpr hy).symm.trans hb)).elim
  · exact hy.trans ((hiff y).mp hy).symm

variable [DecidableEq K]

/-- Ordered distinct pins and two independently chosen remaining marks. -/
@[expose] def quadDom (S : Finset (Option K)) :
    Finset ((Option K × Option K) × (Option K × Option K)) :=
  S.offDiag.biUnion fun p =>
    (((S.erase p.1).erase p.2) ×ˢ ((S.erase p.1).erase p.2)).image fun uw => (p, uw)

private def remMarks (S : Finset (Option K)) (p : Pin K) := (S.erase p.1).erase p.2

omit [Field K] in
private lemma mem_quad {S : Finset (Option K)} {q : Quad K} :
    q ∈ quadDom S ↔ q.1 ∈ S.offDiag ∧ q.2.1 ∈ remMarks S q.1 ∧ q.2.2 ∈ remMarks S q.1 := by
  rcases q with ⟨p, u, w⟩
  simp [quadDom, remMarks]

omit [Field K] in
private lemma rem_card {S : Finset (Option K)} {p : Pin K} (hp : p ∈ S.offDiag) :
    (remMarks S p).card = S.card - 2 := by
  obtain ⟨ha, hb, hab⟩ := Finset.mem_offDiag.mp hp
  rw [remMarks, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab.symm, hb⟩),
    Finset.card_erase_of_mem ha, Nat.sub_sub]

omit [Field K] in
private lemma valid {S : Finset (Option K)} {p : Pin K} (hp : p ∈ S.offDiag)
    {u : Option K} (hu : u ∈ remMarks S p) : p.1 ≠ p.2 ∧ p.1 ≠ u ∧ p.2 ≠ u :=
  ⟨(Finset.mem_offDiag.mp hp).2.2, (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hu)).symm,
    (Finset.ne_of_mem_erase hu).symm⟩

omit [Field K] in
private lemma card_quad (S : Finset (Option K)) :
    (quadDom S).card = S.card * (S.card - 1) * (S.card - 2) ^ 2 := by
  unfold quadDom
  rw [Finset.card_biUnion]
  · have he (p : Pin K) (hp : p ∈ S.offDiag) :
        ((remMarks S p ×ˢ remMarks S p).image (fun uw => (p, uw))).card = (S.card - 2) ^ 2 := by
      rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2),
        Finset.card_product, rem_card hp, sq]
    unfold remMarks at he
    rw [Finset.sum_congr rfl he, Finset.sum_const, smul_eq_mul, Finset.offDiag_card,
      Nat.mul_sub, mul_one]
  · intro p _ p' _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro q hq hq'
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨_, _, he⟩ := Finset.mem_image.mp hq'
    exact hne (Prod.mk.inj he).1.symm

omit [DecidableEq K] in
private lemma card_by_square {α : Type*} {s : Finset α} (r : α → K)
    (hs : ∀ x ∈ s, ∀ y ∈ s, r x ^ 2 = r y ^ 2)
    (hinj : Set.InjOn r s) : s.card ≤ 2 := by
  classical
  obtain h | ⟨x, hx⟩ := s.eq_empty_or_nonempty
  · simp [h]
  rw [← Finset.card_image_of_injOn hinj]
  refine (Finset.card_le_card (t := {r x, -r x}) ?_).trans Finset.card_le_two
  intro a ha
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp ha
  simpa only [Finset.mem_insert, Finset.mem_singleton] using
    sq_eq_sq_iff_eq_or_eq_neg.mp (hs y hy x hx)

private lemma pinned_two {S : Finset (Option K)} {p : Pin K} (hp : p ∈ S.offDiag)
    {π : Perm₃} (hπ : π = swapPins ∨ π = cycle) {g : PGL(Fin 2, K)}
    (s : Finset (Quad K))
    (hs : ∀ q ∈ s, q.1 = p ∧ q.2.1 ∈ remMarks S p ∧ q.2.2 ∈ remMarks S p ∧
      relPermMap π (p, q.2) = g)
    (hkey : (π = cycle ∧ g ≠ 1) ∨ ∀ q ∈ s, ∀ q' ∈ s, q.2.1 = q'.2.1) : s.card ≤ 2 := by
  obtain h | ⟨q₀, h₀⟩ := s.eq_empty_or_nonempty
  · simp [h]
  obtain ⟨C⟩ := chart_exists (valid hp (hs q₀ h₀).2.1)
  let a (q : Quad K) := C.z q.2.1
  let b (q : Quad K) := C.z q.2.2
  let r (q : Quad K) := a q / b q
  have he (q) (hq : q ∈ s) (x : K) :
      (C.c * g * C.c⁻¹) • affinePt x =
        affinePt (pole π (a q) + r q ^ 2 * (x - pole π (b q))) := by
    obtain ⟨_, hu, hw, hg⟩ := hs q hq
    rw [← hg]
    exact C.relative hπ (valid hp hu) (valid hp hw) x
  have eqn (q) (hq : q ∈ s) (v) (hv : v ∈ s) (x : K) :=
    affinePt_injective ((he q hq x).symm.trans (he v hv x))
  apply card_by_square r
  · intro q hq v hv
    linear_combination eqn q hq v hv 1 - eqn q hq v hv 0
  intro q hq v hv hr
  obtain ⟨hpq, hu, hw, hg⟩ := hs q hq
  obtain ⟨hpv, hu', hw', _⟩ := hs v hv
  have h1 := (valid hp hu).2
  have h2 := (valid hp hw).2
  have h3 := (valid hp hu').2
  have h4 := (valid hp hw').2
  have ha : a q ≠ 0 := C.nz h1.1 h1.2
  have hb : b q ≠ 0 := C.nz h2.1 h2.2
  have hd : b v ≠ 0 := C.nz h4.1 h4.2
  have ea : a q = a v := by
    rcases hkey with ⟨rfl, hne⟩ | hsame
    · have hr1 : r q ≠ 1 := by
        intro h
        have huw := C.inj h1.1 h2.1 ((div_eq_one_iff_eq hb).mp h)
        apply hne
        rw [← hg, relPermMap]
        simp only [huw, inv_mul_cancel]
      have iden (x y : K) (hy : y ≠ 0) :
          x + (x / y) ^ 2 * (0 - y) = x * (1 - x / y) := by field_simp; ring
      have hh := eqn q hq v hv 0
      simp only [pole, ↓reduceIte, r, iden _ _ hb, iden _ _ hd] at hh
      change a q * (1 - r q) = a v * (1 - r v) at hh
      rw [← hr] at hh
      exact mul_right_cancel₀ (sub_ne_zero.mpr hr1.symm) hh
    · exact congrArg C.z (hsame q hq v hv)
  have eb : b q = b v := by
    have hh := (div_eq_div_iff hb hd).mp hr
    rw [← ea] at hh
    exact (mul_left_cancel₀ ha hh).symm
  exact Prod.ext (hpq.trans hpv.symm) (Prod.ext (C.inj h1.1 h3.1 ea) (C.inj h2.1 h4.1 eb))

-- A transposition fixing the first pin determines w once u is known.
-- Swapping the pins leaves two choices for w. For a cycle and a nonidentity
-- relative map, there are only two choices for the entire pair (u, w).
private lemma per_pin {S : Finset (Option K)} {p : Pin K} (hp : p ∈ S.offDiag)
    {π : Perm₃} (hπ : π = swapLast ∨ π = swapPins ∨ π = cycle) {g : PGL(Fin 2, K)}
    (s : Finset (Quad K)) (hs : ∀ q ∈ s, q ∈ quadDom S ∧ relPermMap π q = g ∧ q.1 = p) :
    (π = swapLast → s.card ≤ S.card - 2) ∧ s.card ≤ 2 * (S.card - 2) ∧
    (π = cycle → g ≠ 1 → s.card ≤ 2) := by
  have H (q) (hq : q ∈ s) : q.1 = p ∧ q.2.1 ∈ remMarks S p ∧ q.2.2 ∈ remMarks S p ∧
      relPermMap π (p, q.2) = g := by
    obtain ⟨hd, hg, he⟩ := hs q hq
    rw [← he]
    exact ⟨rfl, (mem_quad.mp hd).2.1, (mem_quad.mp hd).2.2, hg⟩
  have hm : ∀ q ∈ s, q.2.1 ∈ remMarks S p := fun q hq => (H q hq).2.1
  rw [← rem_card hp]
  rcases hπ with rfl | hπ
  · have hw (q) (hq : q ∈ s) : pgl2Act (markPerm swapLast p q.2.1 * g) p.2 = q.2.2 := by
      obtain ⟨_, _, hq', hg⟩ := H q hq
      rw [← hg, relPermMap, mul_inv_cancel_left]
      exact mark_spec swapLast (valid hp hq') 1
    have hinj : Set.InjOn (fun q : Quad K => q.2.1) s := by
      intro q hq v hv he
      change q.2.1 = v.2.1 at he
      refine Prod.ext ((H q hq).1.trans (H v hv).1.symm) (Prod.ext he ?_)
      rw [← hw q hq, ← hw v hv, he]
    have hle := Finset.card_le_card_of_injOn (fun q : Quad K => q.2.1) hm hinj
    exact ⟨fun _ => hle, by omega, fun h => absurd h (by decide)⟩
  · refine ⟨fun h => ?_, Finset.card_le_mul_card_image_of_maps_to
        (f := fun q : Quad K => q.2.1) hm 2 ?_, fun h hg => pinned_two hp hπ s H (.inl ⟨h, hg⟩)⟩
    · subst π; exact absurd hπ (by decide)
    · intro u _
      exact pinned_two hp hπ _ (fun q hq => H q (Finset.mem_filter.mp hq).1)
        (.inr fun _ hq _ hv => (Finset.mem_filter.mp hq).2.trans (Finset.mem_filter.mp hv).2.symm)

private lemma pin_fixed {S : Finset (Option K)} {q : Quad K} (hq : q ∈ quadDom S)
    {π : Perm₃} (hπ : π = swapLast ∨ π = swapPins) :
    pgl2Act (relPermMap π q) q.1.1 = q.1.1 ∧
      (π = swapPins → pgl2Act (relPermMap π q) q.1.2 = q.1.2) := by
  obtain ⟨hp, hu, hw⟩ := mem_quad.mp hq
  have H (x y : Option K) (ha : pgl2Act (markPerm π q.1 q.2.1) x = y)
      (hb : pgl2Act (markPerm π q.1 q.2.2) x = y) : pgl2Act (relPermMap π q) x = x := by
    apply (pgl2Act_bijective (markPerm π q.1 q.2.1)).1
    rw [← pgl2Act_mul, relPermMap, mul_inv_cancel_left, hb, ha]
  rcases hπ with rfl | rfl
  · exact ⟨H _ q.1.1 (mark_spec _ (valid hp hu) 0) (mark_spec _ (valid hp hw) 0),
      fun h => absurd h (by decide)⟩
  · exact ⟨H _ q.1.2 (mark_spec _ (valid hp hu) 0) (mark_spec _ (valid hp hw) 0),
      fun _ => H _ q.1.1 (mark_spec _ (valid hp hu) 1) (mark_spec _ (valid hp hw) 1)⟩

variable [Finite K]

open Classical in
private lemma canonical_count (S : Finset (Option K)) {π : Perm₃}
    (hπ : π = swapLast ∨ π = swapPins ∨ π = cycle) (g : PGL(Fin 2, K)) :
    ((quadDom S).filter fun q => relPermMap π q = g).card ≤
      if g = 1 then 2 * S.card * (S.card - 1) * (S.card - 2) else 2 * S.card ^ 2 := by
  let s := (quadDom S).filter fun q => relPermMap π q = g
  let pins := s.image Prod.fst
  have sub : pins ⊆ S.offDiag := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
    exact (mem_quad.mp (Finset.mem_filter.mp hq).1).1
  have H (p) (hp : p ∈ pins) := per_pin (sub hp) hπ (g := g) (s.filter fun q => q.1 = p)
    (fun q hq => by
      obtain ⟨hq, he⟩ := Finset.mem_filter.mp hq
      exact ⟨(Finset.mem_filter.mp hq).1, (Finset.mem_filter.mp hq).2, he⟩)
  have hpin := Finset.card_le_card sub
  rw [Finset.offDiag_card, ← Nat.mul_sub_one] at hpin
  split
  · refine (Finset.card_le_mul_card_image (f := Prod.fst) s (2 * (S.card - 2))
      (fun p hp => (H p hp).2.1)).trans ?_
    exact (Nat.mul_le_mul_left _ hpin).trans (by apply le_of_eq; ring)
  next hg =>
    let _ := Fintype.ofFinite K
    let fixed := Finset.univ.filter fun x => pgl2Act g x = x
    have hf : fixed.card ≤ 2 := card_pgl2Act_fixedPoints_le_two hg
    have fixes (h : π = swapLast ∨ π = swapPins) (p) (hp : p ∈ pins) :
        p.1 ∈ fixed ∧ (π = swapPins → p.2 ∈ fixed) := by
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨hd, he⟩ := Finset.mem_filter.mp hq
      have hh := pin_fixed hd h
      rw [he] at hh
      exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hh.1⟩,
        fun h' => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hh.2 h'⟩⟩
    rcases hπ with h | h | h
    · have hsub : pins ⊆ fixed ×ˢ S := fun p hp =>
        Finset.mem_product.mpr ⟨(fixes (.inl h) p hp).1, (Finset.mem_offDiag.mp (sub hp)).2.1⟩
      have hle := Finset.card_le_card hsub
      rw [Finset.card_product] at hle
      refine (Finset.card_le_mul_card_image (f := Prod.fst) s (S.card - 2)
        (fun p hp => (H p hp).1 h)).trans ?_
      calc _ ≤ S.card * (2 * S.card) :=
              Nat.mul_le_mul (Nat.sub_le _ _) (hle.trans (Nat.mul_le_mul_right _ hf))
        _ = _ := by ring
    · have hsub : pins ⊆ fixed.offDiag := by
        intro p hp
        obtain ⟨ha, hb⟩ := fixes (.inr h) p hp
        exact Finset.mem_offDiag.mpr ⟨ha, hb h, (Finset.mem_offDiag.mp (sub hp)).2.2⟩
      have hle := Finset.card_le_card hsub
      rw [Finset.offDiag_card, ← Nat.mul_sub_one] at hle
      have htwo : pins.card ≤ 2 := hle.trans (Nat.mul_le_mul hf (by omega : fixed.card - 1 ≤ 1))
      refine (Finset.card_le_mul_card_image (f := Prod.fst) s (2 * (S.card - 2))
        (fun p hp => (H p hp).2.1)).trans ?_
      refine (Nat.mul_le_mul_left _ htwo).trans ?_
      by_cases hs : 2 ≤ S.card
      · nlinarith [Nat.sub_add_cancel hs]
      · rw [Nat.sub_eq_zero_of_le (by omega : S.card ≤ 2)]; simp
    · refine (Finset.card_le_mul_card_image (f := Prod.fst) s 2
        (fun p hp => (H p hp).2.2 h hg)).trans ?_
      rw [sq]
      exact Nat.mul_le_mul_left _ (hpin.trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _)))

open Classical in
/-- The identity has at most two choices of the last mark per triple. Each other
projectivity has at most `2 |S|²` preimages. -/
theorem card_relPermMap_fiber_le (S : Finset (Option K)) {π : Equiv.Perm (Fin 3)}
    (hπ : π ≠ 1) :
    ((quadDom S).filter fun q => relPermMap π q = 1).card ≤
        2 * S.card * (S.card - 1) * (S.card - 2) ∧
    ∀ g : PGL(Fin 2, K), g ≠ 1 →
      ((quadDom S).filter fun q => relPermMap π q = g).card ≤ 2 * S.card ^ 2 := by
  suffices H : ∀ g : PGL(Fin 2, K), ((quadDom S).filter fun q => relPermMap π q = g).card ≤
      if g = 1 then 2 * S.card * (S.card - 1) * (S.card - 2) else 2 * S.card ^ 2 from
    ⟨by simpa using H 1, fun g hg => by simpa [hg] using H g⟩
  intro g
  have cases₃ : ∀ σ : Perm₃, σ ≠ 1 →
      (σ = swapLast ∨ σ = swapPins ∨ σ = cycle) ∨
      (swapPins * σ * swapPins = swapLast ∨ swapPins * σ * swapPins = cycle) := by decide
  rcases cases₃ π hπ with h | h
  · exact canonical_count S h g
  let σ := swapPins * π * swapPins
  have hc : σ = swapLast ∨ σ = swapPins ∨ σ = cycle := h.imp_right Or.inr
  refine le_trans ?_ (canonical_count S hc g)
  refine Finset.card_le_card_of_injOn (fun q => (q.1.swap, q.2)) ?_ ?_
  · intro q hq
    obtain ⟨hd, he⟩ := Finset.mem_filter.mp hq
    obtain ⟨hp, hu, hw⟩ := mem_quad.mp hd
    refine Finset.mem_filter.mpr ⟨mem_quad.mpr ⟨?_, ?_, ?_⟩, ?_⟩
    · obtain ⟨ha, hb, hn⟩ := Finset.mem_offDiag.mp hp
      exact Finset.mem_offDiag.mpr ⟨hb, ha, hn.symm⟩
    · simpa only [remMarks, Prod.fst_swap, Prod.snd_swap, Finset.erase_right_comm] using hu
    · simpa only [remMarks, Prod.fst_swap, Prod.snd_swap, Finset.erase_right_comm] using hw
    · change (markPerm σ q.1.swap q.2.1)⁻¹ * markPerm σ q.1.swap q.2.2 = g
      rw [mark_swap π (valid hp hu), mark_swap π (valid hp hw)]
      exact he
  · intro q _ v _ he
    exact Prod.ext (Prod.swap_injective (Prod.mk.inj he).1) (Prod.mk.inj he).2

/-- Mean squared overlap of the relative maps at a richness cutoff `k`. -/
theorem avg_overlap_sq_le [Fintype (PGL(Fin 2, K))]
    (S : Finset (Option K)) (hn : 6 ≤ S.card) {π : Equiv.Perm (Fin 3)} (hπ : π ≠ 1)
    {C : ℝ} (_hC : 0 ≤ C)
    (hrich : ∀ k : ℕ, 3 ≤ k → k ≤ S.card →
      ((Finset.univ.filter fun g : PGL(Fin 2, K) =>
        k ≤ (S ∩ S.image (pgl2Act g)).card).card : ℝ) ≤ C * (S.card : ℝ) ^ 6 / (k : ℝ) ^ 5)
    {k : ℕ} (hk3 : 3 ≤ k) (hkn : k ≤ S.card) :
    (∑ q ∈ quadDom S, (((S ∩ S.image (pgl2Act (relPermMap π q))).card : ℝ) / S.card) ^ 2) /
        (quadDom S).card ≤
      ((k : ℝ) / S.card) ^ 2 + 2 / ((S.card - 2 : ℕ) : ℝ) +
      2 * C * (S.card : ℝ) ^ 8 /
        (S.card * ((S.card - 1 : ℕ) : ℝ) * (((S.card - 2 : ℕ) : ℝ) ^ 2) * (k : ℝ) ^ 5) := by
  classical
  have hn0 : (0 : ℝ) < S.card := by exact_mod_cast (by omega : 0 < S.card)
  have hn1 : (0 : ℝ) < ((S.card - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < S.card - 1)
  have hn2 : (0 : ℝ) < ((S.card - 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < S.card - 2)
  have hk : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  let D := quadDom S
  let f := relPermMap (K := K) π
  let m (g : PGL(Fin 2, K)) := (S ∩ S.image (pgl2Act g)).card
  let R := Finset.univ.filter fun g => k ≤ m g
  let A := D.filter fun q => f q = 1
  let B := D.filter fun q => f q ≠ 1 ∧ k ≤ m (f q)
  obtain ⟨hA, hf⟩ := card_relPermMap_fiber_le S hπ
  have hB : B.card ≤ 2 * S.card ^ 2 * R.card := by
    refine Finset.card_le_mul_card_image_of_maps_to (f := f) (fun q hq =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hq).2.2⟩) _ ?_
    intro g _
    by_cases hg : g = 1
    · subst g
      have he : (B.filter fun q => f q = 1) = ∅ := by
        ext q
        simp only [B, Finset.mem_filter, Finset.notMem_empty, iff_false]
        exact fun h => h.1.2.1 h.2
      rw [he, Finset.card_empty]; exact Nat.zero_le _
    exact (Finset.card_le_card fun q hq => Finset.mem_filter.mpr
      ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1, (Finset.mem_filter.mp hq).2⟩).trans
      (hf g hg)
  have hAR : (A.card : ℝ) ≤
      2 * (S.card : ℝ) * ((S.card - 1 : ℕ) : ℝ) * ((S.card - 2 : ℕ) : ℝ) := by exact_mod_cast hA
  have hBR : (B.card : ℝ) ≤ (2 * (S.card : ℝ) ^ 2) * (C * S.card ^ 6 / k ^ 5) := by
    have hh : (B.card : ℝ) ≤ (2 * (S.card : ℝ) ^ 2) * R.card := by exact_mod_cast hB
    exact hh.trans (mul_le_mul_of_nonneg_left (hrich k hk3 hkn) (by positivity))
  have hD : (D.card : ℝ) =
      (S.card : ℝ) * ((S.card - 1 : ℕ) : ℝ) * (((S.card - 2 : ℕ) : ℝ) ^ 2) := by
    exact_mod_cast card_quad S
  have hd : (0 : ℝ) < D.card := by rw [hD]; positivity
  rw [div_le_iff₀ hd]
  calc
    _ ≤ ∑ q ∈ D, (((k : ℝ) / S.card) ^ 2 + (if f q = 1 then 1 else 0) +
        (if f q ≠ 1 ∧ k ≤ m (f q) then 1 else 0)) := by
      refine Finset.sum_le_sum fun q _ => ?_
      have hm : ((m (f q) : ℝ) / S.card) ^ 2 ≤ 1 := by
        apply pow_le_one₀ (by positivity)
        rw [div_le_one hn0]
        exact_mod_cast Finset.card_le_card (Finset.inter_subset_left (s₁ := S))
      by_cases h : k ≤ m (f q)
      · refine hm.trans ?_
        by_cases he : f q = 1 <;> simp only [h, he, ne_eq, not_true_eq_false,
          not_false_eq_true, false_and, and_true, ↓reduceIte] <;>
            linarith [sq_nonneg ((k : ℝ) / S.card)]
      · have hl : (m (f q) : ℝ) ≤ k := by exact_mod_cast le_of_not_ge h
        refine (pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right hl hn0.le) 2).trans ?_
        exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (by split <;> norm_num))
          (by split <;> norm_num)
    _ = (D.card : ℝ) * ((k : ℝ) / S.card) ^ 2 + A.card + B.card := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_filter,
        ← Finset.sum_filter, Finset.sum_const, Finset.sum_const, Finset.sum_const]
      simp only [A, B, nsmul_eq_mul, mul_one]
    _ ≤ _ := by
      refine (add_le_add (add_le_add le_rfl hAR) hBR).trans (le_of_eq ?_)
      rw [hD]
      field_simp

end FixedPointsAndRichCounting

section MixedForms

open Matrix Spectral

private lemma rank_trace {α : Type*} [Fintype α] (v w : α → ℝ) :
    (vecMulVec v v * vecMulVec w w).trace = dotProduct v w ^ 2 := by
  rw [vecMulVec_mul_vecMulVec, trace_vecMulVec, dotProduct_smul, smul_eq_mul, sq]

private lemma covariance_le {α β : Type*} [Fintype α] (s : Finset β)
    (z : α → ℝ) (w : β → α → ℝ) :
    (∑ u ∈ s, |dotProduct z (w u)|) ^ 4 ≤
      (s.card : ℝ) ^ 2 * (dotProduct z z ^ 2 *
        ∑ u ∈ s, ∑ v ∈ s, dotProduct (w u) (w v) ^ 2) := by
  have cs := sq_sum_le_card_mul_sum_sq (s := s) (f := fun u => |dotProduct z (w u)|)
  simp only [sq_abs] at cs
  have hZ : (vecMulVec z z).IsSymm := transpose_vecMulVec _ _
  have hW : (∑ u ∈ s, vecMulVec (w u) (w u)).IsSymm := by
    simp only [IsSymm, transpose_sum, transpose_vecMulVec]
  have ht := trace_mul_sq_le hZ hW
  simp only [Matrix.sum_mul, Matrix.mul_sum, trace_sum, rank_trace] at ht
  rw [show 4 = 2 * 2 by rfl, pow_mul]
  refine (pow_le_pow_left₀ (sq_nonneg _) cs 2).trans ?_
  rw [mul_pow]
  rw [Finset.sum_comm (s := s) (t := s)] at ht
  exact mul_le_mul_of_nonneg_left ht (sq_nonneg _)

variable {K : Type*} [Field K] [DecidableEq K]
variable {α : Type*} [Fintype α]

private lemma support_overlap (S : Finset (Option K))
    (e : α ↪ Option K) (g h : PGL(Fin 2, K)) (w v : α → ℝ) (L : ℝ)
    (hw : ∀ i, w i ≠ 0 → e i ∈ S.image (pgl2Act g) ∧ |w i| ≤ L / Real.sqrt S.card)
    (hv : ∀ i, v i ≠ 0 → e i ∈ S.image (pgl2Act h) ∧ |v i| ≤ L / Real.sqrt S.card) :
    |dotProduct w v| ≤ L ^ 2 *
      (((S ∩ S.image (pgl2Act (g⁻¹ * h))).card : ℝ) / S.card) := by
  let T := Finset.univ.filter fun i => w i ≠ 0 ∧ v i ≠ 0
  have ht : T.card ≤ (S ∩ S.image (pgl2Act (g⁻¹ * h))).card := by
    refine Finset.card_le_card_of_injOn (fun i => pgl2Act g⁻¹ (e i)) ?_
      (((pgl2Act_bijective g⁻¹).1.comp e.injective).injOn)
    intro i hi
    obtain ⟨hi, hj⟩ := (Finset.mem_filter.mp hi).2
    obtain ⟨x, hx, hxe⟩ := Finset.mem_image.mp (hw i hi).1
    obtain ⟨y, hy, hye⟩ := Finset.mem_image.mp (hv i hj).1
    refine Finset.mem_inter.mpr ⟨?_, Finset.mem_image.mpr ⟨y, hy, ?_⟩⟩
    · dsimp only
      rw [← hxe, ← pgl2Act_mul, inv_mul_cancel, pgl2Act_one]; exact hx
    · rw [pgl2Act_mul, hye]
  have he : dotProduct w v = ∑ i ∈ T, w i * v i := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun i hi h => ?_
    by_cases hw' : w i = 0
    · rw [hw', zero_mul]
    · rw [show v i = 0 from Classical.byContradiction fun hv' =>
        h (Finset.mem_filter.mpr ⟨hi, hw', hv'⟩),
        mul_zero]
  rw [he]
  calc
    _ ≤ ∑ i ∈ T, |w i * v i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ T, (L / Real.sqrt S.card) ^ 2 := by
      refine Finset.sum_le_sum fun i hi => ?_
      obtain ⟨hi, hj⟩ := (Finset.mem_filter.mp hi).2
      rw [abs_mul, sq]
      exact mul_le_mul (hw i hi).2 (hv i hj).2 (abs_nonneg _)
        ((abs_nonneg _).trans (hw i hi).2)
    _ ≤ _ := by
      rw [Finset.sum_const, nsmul_eq_mul, div_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
      rw [mul_comm, div_mul_eq_mul_div, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (by exact_mod_cast ht) (Nat.cast_nonneg _)) (sq_nonneg _)

private lemma fourth_sum_le {β : Type*} (s : Finset β) (a : β → ℝ) :
    (∑ i ∈ s, a i) ^ 4 ≤ (s.card : ℝ) ^ 3 * ∑ i ∈ s, (a i) ^ 4 := by
  have h := sq_sum_le_card_mul_sum_sq (s := s) (f := a)
  have h' := sq_sum_le_card_mul_sum_sq (s := s) (f := fun i => a i ^ 2)
  simp only [← pow_mul, show 2 * 2 = 4 by rfl] at h'
  rw [show 4 = 2 * 2 by rfl, pow_mul]
  refine (pow_le_pow_left₀ (sq_nonneg _) h 2).trans ?_
  rw [mul_pow, show (s.card : ℝ) ^ 3 = (s.card : ℝ) ^ 2 * s.card by ring, mul_assoc]
  exact mul_le_mul_of_nonneg_left h' (sq_nonneg _)

/-- The covariance step of `lem:mixed` after returning to the pair chart.
The first vector and kernel may depend on the pins. The second vector can carry
a bounded weight, and its support is read in the original chart via `e`.
The fourth power of the mean absolute form is controlled by the mean squared overlap. -/
theorem mixed_form_pair_kernel_le (S : Finset (Option K)) (hn : 3 ≤ S.card)
    (π : Equiv.Perm (Fin 3)) (M : Option K × Option K → Matrix α α ℝ)
    (v : Option K × Option K → α → ℝ) (w : Option K × Option K → Option K → α → ℝ)
    (e : Option K × Option K → α ↪ Option K) {B L : ℝ}
    (hM : ∀ p ∈ S.offDiag, matOpNormLe (M p) B)
    (hv : ∀ p ∈ S.offDiag, dotProduct (v p) (v p) ≤ 1)
    (hw : ∀ p ∈ S.offDiag, ∀ u ∈ (S.erase p.1).erase p.2, ∀ i, w p u i ≠ 0 →
      e p i ∈ S.image (pgl2Act (markPerm π p u)) ∧ |w p u i| ≤ L / Real.sqrt S.card) :
    ((∑ p ∈ S.offDiag, ∑ u ∈ (S.erase p.1).erase p.2, |dotProduct (M p *ᵥ v p) (w p u)|) /
        ((S.offDiag.card : ℝ) * ((S.card - 2 : ℕ) : ℝ))) ^ 4 ≤
      (B * L) ^ 4 * ((∑ q ∈ quadDom S,
        (((S ∩ S.image (pgl2Act (relPermMap π q))).card : ℝ) / S.card) ^ 2) /
          (quadDom S).card) := by
  let U (p : Option K × Option K) := (S.erase p.1).erase p.2
  let R (q : (Option K × Option K) × (Option K × Option K)) :=
    (((S ∩ S.image (pgl2Act (relPermMap π q))).card : ℝ) / S.card) ^ 2
  let T p := ∑ u ∈ U p, |dotProduct (M p *ᵥ v p) (w p u)|
  let m : ℝ := ((S.card - 2 : ℕ) : ℝ)
  have step (p) (hp : p ∈ S.offDiag) :
      T p ^ 4 ≤ m ^ 2 * (B * L) ^ 4 * ∑ u ∈ U p, ∑ t ∈ U p, R (p, u, t) := by
    have hz : dotProduct (M p *ᵥ v p) (M p *ᵥ v p) ≤ B ^ 2 :=
      ((hM p hp).2 _).trans (mul_le_of_le_one_right (sq_nonneg _) (hv p hp))
    have hs : (∑ u ∈ U p, ∑ t ∈ U p, dotProduct (w p u) (w p t) ^ 2) ≤
        L ^ 4 * ∑ u ∈ U p, ∑ t ∈ U p, R (p, u, t) := by
      simp only [Finset.mul_sum]
      refine Finset.sum_le_sum fun u hu => Finset.sum_le_sum fun t ht => ?_
      have h := support_overlap S (e p) _ _ _ _ L (hw p hp u hu) (hw p hp t ht)
      have h2 := pow_le_pow_left₀ (abs_nonneg _) h 2
      rw [sq_abs, mul_pow, ← pow_mul] at h2
      exact h2
    refine (covariance_le (U p) (M p *ᵥ v p) (w p)).trans ?_
    have hc : ((U p).card : ℝ) = m := by
      exact congrArg (Nat.cast : ℕ → ℝ) (rem_card hp)
    rw [hc]
    refine (mul_le_mul_of_nonneg_left
      (mul_le_mul (pow_le_pow_left₀ (dotProduct_self_nonneg _) hz 2) hs
        (by positivity) (sq_nonneg _)) (sq_nonneg m)).trans_eq ?_
    ring
  have hsum : ∑ q ∈ quadDom S, R q =
      ∑ p ∈ S.offDiag, ∑ u ∈ U p, ∑ t ∈ U p, R (p, u, t) := by
    rw [quadDom, Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.sum_image (fun _ _ _ _ h => (Prod.mk.inj h).2), Finset.sum_product]
    · intro p _ p' _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro q hq hq'
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hq
      obtain ⟨_, _, he⟩ := Finset.mem_image.mp hq'
      exact hne (Prod.mk.inj he).1.symm
  have hn' : 0 < S.offDiag.card := by
    rw [Finset.offDiag_card, ← Nat.mul_sub_one]; exact Nat.mul_pos (by omega) (by omega)
  have hp : (0 : ℝ) < S.offDiag.card := by exact_mod_cast hn'
  have hm : 0 < m := by unfold m; exact_mod_cast (by omega : 0 < S.card - 2)
  have hc : ((quadDom S).card : ℝ) = S.offDiag.card * m ^ 2 := by
    rw [Finset.offDiag_card, ← Nat.mul_sub_one]
    unfold m
    exact_mod_cast card_quad S
  rw [div_pow]
  refine (div_le_div_of_nonneg_right
    ((fourth_sum_le S.offDiag T).trans (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum step) (by positivity))) (by positivity)).trans_eq ?_
  rw [← Finset.mul_sum, ← hsum, hc]
  change _ / ((S.offDiag.card : ℝ) * m) ^ 4 = _
  unfold R
  field_simp

/-- Quantitative decay for a pair kernel after return to the pair chart.
The varying first vector `v' p u` can differ from the common vector `v p` by norm
at most `δ`. For example, deleting one entry of size `1 / √m` costs `δ = 1 / √m`.
With bounded norms, the right side vanishes for `δ → 0`, `k / n → 0` and `n⁴ / k⁵ → 0`. -/
theorem mixed_form_decay [Finite K] [Fintype (PGL(Fin 2, K))]
    (S : Finset (Option K)) (hn : 6 ≤ S.card) {π : Equiv.Perm (Fin 3)} (hπ : π ≠ 1)
    {C : ℝ} (hC : 0 ≤ C)
    (hrich : ∀ k : ℕ, 3 ≤ k → k ≤ S.card →
      ((Finset.univ.filter fun g : PGL(Fin 2, K) =>
        k ≤ (S ∩ S.image (pgl2Act g)).card).card : ℝ) ≤ C * (S.card : ℝ) ^ 6 / (k : ℝ) ^ 5)
    {k : ℕ} (hk3 : 3 ≤ k) (hkn : k ≤ S.card)
    (M : Option K × Option K → Matrix α α ℝ) (v : Option K × Option K → α → ℝ)
    (v' w : Option K × Option K → Option K → α → ℝ)
    (e : Option K × Option K → α ↪ Option K) {B L W δ : ℝ}
    (hM : ∀ p ∈ S.offDiag, matOpNormLe (M p) B)
    (hv : ∀ p ∈ S.offDiag, dotProduct (v p) (v p) ≤ 1)
    (hδ : ∀ p ∈ S.offDiag, ∀ u ∈ (S.erase p.1).erase p.2,
      Real.sqrt (dotProduct (v' p u - v p) (v' p u - v p)) ≤ δ)
    (hW : ∀ p ∈ S.offDiag, ∀ u ∈ (S.erase p.1).erase p.2,
      Real.sqrt (dotProduct (w p u) (w p u)) ≤ W)
    (hw : ∀ p ∈ S.offDiag, ∀ u ∈ (S.erase p.1).erase p.2, ∀ i, w p u i ≠ 0 →
      e p i ∈ S.image (pgl2Act (markPerm π p u)) ∧ |w p u i| ≤ L / Real.sqrt S.card) :
    (∑ p ∈ S.offDiag, ∑ u ∈ (S.erase p.1).erase p.2,
        |dotProduct (M p *ᵥ v' p u) (w p u)|) /
        ((S.offDiag.card : ℝ) * ((S.card - 2 : ℕ) : ℝ)) ≤
      B * W * δ + Real.sqrt (Real.sqrt ((B * L) ^ 4 *
        (((k : ℝ) / S.card) ^ 2 + 2 / ((S.card - 2 : ℕ) : ℝ) +
          2 * C * (S.card : ℝ) ^ 8 /
            (S.card * ((S.card - 1 : ℕ) : ℝ) * (((S.card - 2 : ℕ) : ℝ) ^ 2) * (k : ℝ) ^ 5)))) := by
  let m := S.card - 2
  let D := (S.offDiag.card : ℝ) * m
  have hp : 0 < S.offDiag.card := by
    rw [Finset.offDiag_card, ← Nat.mul_sub_one]; exact Nat.mul_pos (by omega) (by omega)
  have hm : 0 < m := by unfold m; omega
  have hd : 0 < D := by unfold D; positivity
  let T (p : Option K × Option K) u := |dotProduct (M p *ᵥ v p) (w p u)|
  have step (p) (hp : p ∈ S.offDiag) (u) (hu : u ∈ (S.erase p.1).erase p.2) :
      |dotProduct (M p *ᵥ v' p u) (w p u)| ≤ B * W * δ + T p u := by
    have h := (hM p hp).abs_dotProduct_mulVec_le (w p u) (v' p u - v p)
    have hB := (hM p hp).1
    have hW' := hW p hp u hu
    have herr := h.trans (mul_le_mul (mul_le_mul_of_nonneg_left hW' hB) (hδ p hp u hu)
      (Real.sqrt_nonneg _) (mul_nonneg hB ((Real.sqrt_nonneg _).trans hW')))
    rw [dotProduct_comm, mulVec_sub, sub_dotProduct] at herr
    unfold T
    exact sub_le_iff_le_add.mp ((abs_sub_abs_le_abs_sub _ _).trans herr)
  calc
    _ ≤ (∑ p ∈ S.offDiag, ∑ u ∈ (S.erase p.1).erase p.2, (B * W * δ + T p u)) / D :=
      div_le_div_of_nonneg_right (Finset.sum_le_sum fun p hp =>
        Finset.sum_le_sum (step p hp)) hd.le
    _ = B * W * δ + (∑ p ∈ S.offDiag, ∑ u ∈ (S.erase p.1).erase p.2, T p u) / D := by
      have hsum (p) (hp : p ∈ S.offDiag) :
          (∑ _u ∈ (S.erase p.1).erase p.2, B * W * δ) = (m : ℝ) * (B * W * δ) := by
        rw [Finset.sum_const, nsmul_eq_mul, show ((S.erase p.1).erase p.2).card = m from
          rem_card hp]
      simp only [Finset.sum_add_distrib]
      rw [Finset.sum_congr rfl hsum, Finset.sum_const, nsmul_eq_mul, add_div, ← mul_assoc,
        mul_div_cancel_left₀ _ hd.ne']
    _ ≤ _ := by
      refine add_le_add le_rfl (Real.le_sqrt_of_sq_le (Real.le_sqrt_of_sq_le ?_))
      rw [← pow_mul]
      exact (mixed_form_pair_kernel_le S (by omega) π M v w e hM hv hw).trans
        (mul_le_mul_of_nonneg_left (avg_overlap_sq_le S hn hπ hC hrich hk3 hkn)
          (by positivity))

end MixedForms

end Paley.Quartet

end
