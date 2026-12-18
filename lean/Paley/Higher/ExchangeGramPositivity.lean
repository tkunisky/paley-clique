/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.ExchangeInteriorGram

import Mathlib.Tactic

/-!
Positivity of all principal restrictions against positive multipliers
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Higher.ExchangeTree

open Matrix Finset
open scoped BigOperators
noncomputable section

variable {n m : ℕ} {ι α : Type}

def pairTrace (A M : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ∑ a, ∑ b, A a b * M a b

def Positive (M : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ ⦃k : ℕ⦄ (A : Matrix (Fin k) (Fin k) ℝ), A.PosSemidef →
    ∀ f : Fin k → Fin n, 0 ≤ pairTrace A (M.submatrix f f)

theorem Positive.pay {M : Matrix (Fin n) (Fin n) ℝ} (h : Positive M)
    {A : Matrix (Fin m) (Fin m) ℝ} (ha : A.PosDef) (f : Fin m → Fin n) :
    0 ≤ pairTrace A (M.submatrix f f) :=
  h A ha.posSemidef f

theorem Positive.full {M : Matrix (Fin n) (Fin n) ℝ} (h : Positive M)
    {A : Matrix (Fin n) (Fin n) ℝ} (ha : A.PosDef) : 0 ≤ pairTrace A M :=
  h.pay ha id

theorem Positive.add {M N : Matrix (Fin n) (Fin n) ℝ} (h : Positive M) (g : Positive N) :
    Positive (M + N) := by
  intro k A ha f
  simpa only [pairTrace, submatrix_apply, Matrix.add_apply, mul_add, sum_add_distrib] using
    add_nonneg (h A ha f) (g A ha f)

theorem Positive.smul {M : Matrix (Fin n) (Fin n) ℝ} (h : Positive M)
    {r : ℝ} (hr : 0 ≤ r) : Positive (r • M) := by
  intro k A ha f
  simpa only [pairTrace, submatrix_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum,
    mul_left_comm r] using mul_nonneg hr (h A ha f)

theorem pos_gram (B : Finset α) (v : Fin n → α → ℝ) :
    Positive (Matrix.of fun a b => along B (v a) (v b)) := by
  intro k A ha f
  simp only [pairTrace, submatrix_apply, of_apply, along, Finset.mul_sum]
  have h (a : Fin k) :
      (∑ b, ∑ z ∈ B, A a b * (v (f a) z * v (f b) z)) =
        ∑ z ∈ B, ∑ b, A a b * (v (f a) z * v (f b) z) := sum_comm
  simp_rw [h]
  rw [sum_comm]
  refine sum_nonneg fun z _ => ?_
  have he := ha.dotProduct_mulVec_nonneg (fun a => v (f a) z)
  simpa only [star_trivial, dotProduct, mulVec, Finset.mul_sum, mul_left_comm] using he

theorem pos_avg (s : Finset ι) (M : ι → Matrix (Fin n) (Fin n) ℝ)
    (h : ∀ i ∈ s, Positive (M i)) :
    Positive (Matrix.of fun a b => 𝔼 i ∈ s, M i a b) := by
  intro k A ha f
  simp only [pairTrace, submatrix_apply, of_apply, mul_expect, ← expect_sum_comm]
  exact expect_nonneg fun i hi => h i hi A ha f

def pairGram (s : Finset ι) (B : Finset α) (v : ι → ι → Fin n → α → ℝ) :=
  Matrix.of fun a b => 𝔼 i ∈ s, 𝔼 j ∈ s, along B (v i j a) (v i j b)

theorem pos_pairGram (s : Finset ι) (B : Finset α) (v : ι → ι → Fin n → α → ℝ) :
    Positive (pairGram s B v) :=
  pos_avg s (fun i => Matrix.of fun a b => 𝔼 j ∈ s, along B (v i j a) (v i j b))
    fun i _ => pos_avg s (fun j => Matrix.of fun a b => along B (v i j a) (v i j b))
      fun j _ => pos_gram B (v i j)

def projected (s x : ι → ℝ) (a b : ℝ) (i j : ι) :=
  (1 + a * s i * s j) / 2 * (x i + b * x j)

theorem row_projection {S : Finset ι} (hS : S.Nonempty) (s x y : ι → ℝ)
    (hs : ∀ i ∈ S, s i ^ 2 = 1) {a b : ℝ} (ha : a ^ 2 = 1) (hb : b ^ 2 = 1) :
    (𝔼 i ∈ S, 𝔼 j ∈ S, projected s x a b i j * projected s y a b i j) =
      (𝔼 i ∈ S, x i * y i) + b * ((𝔼 i ∈ S, x i) * 𝔼 j ∈ S, y j) +
      a * (𝔼 i ∈ S, s i * (𝔼 j ∈ S, s j) * x i * y i) +
      a * b * ((𝔼 i ∈ S, s i * x i) * 𝔼 j ∈ S, s j * y j) := by
  let F (i j : ι) := x i * y i + b * (x i * y j) + a * (s i * s j * x i * y i) +
    a * b * ((s i * x i) * (s j * y j))
  have hp (i : ι) (hi : i ∈ S) (j : ι) (hj : j ∈ S) :
      projected s x a b i j * projected s y a b i j = (F i j + F j i) / 2 := by
    have hsign : (a * s i * s j)^2 = 1 := by rw [mul_pow, mul_pow, ha, hs i hi, hs j hj]; norm_num
    have hQ : (1 + a * s i * s j) / 2 * ((1 + a * s i * s j) / 2) =
        (1 + a * s i * s j) / 2 := by linear_combination hsign / 4
    unfold projected
    rw [mul_mul_mul_comm, hQ]
    dsimp only [F]
    linear_combination (1 + a * s i * s j) * x j * y j / 2 * hb
  refine (expect_congr rfl fun i hi => expect_congr rfl fun j hj => hp i hi j hj).trans ?_
  simp only [← expect_div, expect_add_distrib]
  rw [expect_comm S S (fun i j => F j i), add_self_div_two]
  simp only [F, expect_add_distrib, expect_const hS, ← mul_expect, ← expect_mul]

end

end Paley.Higher.ExchangeTree
