/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Multiset.Basic
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Paley.Basic.ConferenceMatrix

/-!
# Combinatorial Rank Induction and Boundary Assembly for the Necklace Estimate

This module formalizes the combinatorial and elementary analytic backbone of the proof of
Theorem 2.1 (`thm:neck`):

1. **Finite-field `k = 1` vanishing and `ℓ²`-contraction :**
 cuts the `k`-cycle at `x_1 = y`, proves the exact `ℓ²`-norm identity
 `‖T v‖₂² = ‖v‖₂² - q⁻¹ (∑ v)² ≤ ‖v‖₂²` from the conference-matrix correlation identity
 `T T^* = I - J / q`, deduces `|I_y| ≤ q` for every `y`, and bounds the boundary cut points
 `y ∈ B` by `a q^{k/2}`.
2. **Katz middle-convolution Jordan-block calculus and rank induction :**
 models local tame quadratic inertia data at all points of `ℙ¹`, implements the middle
 convolution update `mcStep` and quadratic mask twist `twistStep`, proves the exact rank
 and block-count identities (`r_1 = h + 1 - 1_{2 ∣ h} ≥ 2`, `P_s(H) - N_s(H) ≥ Δ`,
 `R(H) = r`, `R(twist M H) = r + ∑_{s ∈ M} (P_s(H) - N_s(H)) ≥ r' + Δ`, `r' ≤ (b + 1) r`),
 and establishes `j + 1 ≤ r_j ≤ (b + 1)^j` by induction.
3. **Abstract sheaf-to-necklace assembly :**
 formulates the minimal étale-cohomology trace interface `NecklaceSheafData` capturing
 Katz's `MC_χ` trace comparison and `lem:curve`, and assembles Parts 1-2 with `ℓ²`-contraction
 telescoping to deduce the exact inequality of `Paley.necklace_estimate`.
-/

set_option autoImplicit false
set_option linter.mathlibStandardSet true

@[expose] public section

namespace Paley.Arithmetic

open Finset

/-!
## Part 1: Finite-Field `k = 1` Vanishing and `ℓ²`-Contraction
-/

section FiniteFieldContraction

/-- Quadratic mask `D_Z(x) = ∏_{z ∈ Z} χ(x - z)` viewed as a real-valued function on `K`. -/
def mask {K : Type*} [Field K] [Fintype K] [DecidableEq K] (Z : Finset K) (x : K) : ℝ :=
  ∏ z ∈ Z, (quadraticChar K (x - z) : ℝ)

/-- Necklace character sum over `k`-cycles in `K`, matching `Paley.necklace_estimate`. -/
def necklaceSum {K : Type*} [Field K] [Fintype K] [DecidableEq K] {k : ℕ} (hk : 1 ≤ k)
    (Z : Fin k → Finset K) : ℝ :=
  ∑ x : Fin k → K,
    ∏ i : Fin k,
      mask (Z i) (x i) *
        (quadraticChar K
          (x ⟨(i.val + 1) % k,
            Nat.mod_lt _ (Nat.lt_of_lt_of_le Nat.zero_lt_one hk)⟩ - x i) : ℝ)

/-- Normalized quadratic convolution operator `(T v)(x) = q^{-1/2} ∑_t χ(x - t) v(t)`. -/
noncomputable def convOp {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (v : K → ℝ) (x : K) : ℝ :=
  (1 / Real.sqrt (Fintype.card K : ℝ)) * ∑ t : K, (quadraticChar K (x - t) : ℝ) * v t

/-- Counting `ℓ²`-norm `‖v‖₂ = √(∑_x v(x)²)` on `K`. -/
noncomputable def l2Norm {K : Type*} [Fintype K] (v : K → ℝ) : ℝ :=
  Real.sqrt (∑ x : K, (v x) ^ 2)

/-- Iterative path vector `v_j` along the open path starting at `y`:
`v_0(x) = χ(x - y)` and `v_{j+1} = T (D_{j+1} v_j)`. -/
noncomputable def pathVec {K : Type*} [Field K] [Fintype K] [DecidableEq K] {k : ℕ}
    (Z : Fin k → Finset K) (y : K) : (j : ℕ) → j + 2 ≤ k → K → ℝ
  | 0, _ => fun x => (quadraticChar K (x - y) : ℝ)
  | j + 1, hj =>
    convOp (fun t => mask (Z ⟨j + 1, by omega⟩) t * pathVec Z y j (by omega) t)

/-- Closing sum `I_y = ∑_x D_{k-1}(x) χ(y - x) v_{k-2}(x)` for `k ≥ 2`. -/
noncomputable def pathClosingSum {K : Type*} [Field K] [Fintype K] [DecidableEq K] {k : ℕ}
    (hk : 2 ≤ k) (Z : Fin k → Finset K) (y : K) : ℝ :=
  ∑ x : K, mask (Z ⟨k - 1, by omega⟩) x * (quadraticChar K (y - x) : ℝ) *
    pathVec Z y (k - 2) (by omega) x

/-- For `k = 1`, every term in `necklaceSum` contains `χ(x_0 - x_0) = χ(0) = 0`. -/
theorem necklaceSum_one_eq_zero {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (Z : Fin 1 → Finset K) :
    necklaceSum (le_refl 1) Z = 0 := by
  unfold necklaceSum
  refine Finset.sum_eq_zero fun x _ => ?_
  rw [Fin.prod_univ_one]
  simp

lemma abs_quadraticChar_le_one {K : Type*} [Field K] [Fintype K] [DecidableEq K] (a : K) :
    |(quadraticChar K a : ℝ)| ≤ 1 := by
  by_cases ha : a = 0
  · subst ha
    simp
  · rcases quadraticChar_dichotomy (F := K) ha with h1 | hm1
    · rw [h1]; norm_num
    · rw [hm1]; norm_num

lemma quadraticChar_sq_le_one {K : Type*} [Field K] [Fintype K] [DecidableEq K] (a : K) :
    (quadraticChar K a : ℝ) ^ 2 ≤ 1 := by
  have h := abs_quadraticChar_le_one a
  rw [← sq_abs]
  nlinarith [abs_nonneg (quadraticChar K a : ℝ)]

lemma abs_mask_le_one {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (Z : Finset K) (x : K) :
    |mask Z x| ≤ 1 := by
  induction Z using Finset.induction_on with
  | empty => simp [mask]
  | insert z Z hz ih =>
    rw [mask, Finset.prod_insert hz, abs_mul]
    change |(quadraticChar K (x - z) : ℝ)| * |mask Z x| ≤ 1
    nlinarith [abs_quadraticChar_le_one (x - z),
      abs_nonneg (quadraticChar K (x - z) : ℝ), abs_nonneg (mask Z x)]

lemma mask_sq_le_one {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (Z : Finset K) (x : K) :
    (mask Z x) ^ 2 ≤ 1 := by
  have h := abs_mask_le_one Z x
  rw [← sq_abs]
  nlinarith [abs_nonneg (mask Z x)]

lemma mask_l2_contraction {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (Z : Finset K) (v : K → ℝ) :
    ∑ x : K, (mask Z x * v x) ^ 2 ≤ ∑ x : K, (v x) ^ 2 := by
  refine Finset.sum_le_sum fun x _ => ?_
  rw [mul_pow]
  have hsq : (mask Z x) ^ 2 ≤ 1 := mask_sq_le_one Z x
  nlinarith [sq_nonneg (v x)]

/-- Quadratic correlation identity over `ℝ`:
`∑_x χ(x - t) χ(x - s) = (if t = s then q else 0) - 1`. -/
lemma sum_quadraticChar_mul_sub_real {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (hq : Fintype.card K % 4 = 1) (t s : K) :
    ∑ x : K, (quadraticChar K (x - t) : ℝ) * (quadraticChar K (x - s) : ℝ) =
      (if t = s then (Fintype.card K : ℝ) else 0) - 1 := by
  by_cases hts : t = s
  · subst hts
    simp only [↓reduceIte]
    have hsplit : ∑ x : K, (quadraticChar K (x - t) : ℝ) * (quadraticChar K (x - t) : ℝ) =
        ∑ x ∈ univ.erase t, (1 : ℝ) := by
      rw [← Finset.add_sum_erase _ _ (mem_univ t)]
      simp only [sub_self, quadraticChar_zero, Int.cast_zero, mul_zero, zero_add]
      refine Finset.sum_congr rfl fun x hx => ?_
      have hxt : x - t ≠ 0 := sub_ne_zero.mpr (mem_erase.mp hx).1
      have hsq : quadraticChar K (x - t) ^ 2 = 1 := quadraticChar_sq_one hxt
      have hsqR : (quadraticChar K (x - t) : ℝ) ^ 2 = 1 := by exact_mod_cast hsq
      linarith [sq (quadraticChar K (x - t) : ℝ)]
    rw [hsplit, Finset.sum_const, Finset.card_erase_of_mem (mem_univ t), Finset.card_univ,
      nsmul_eq_mul, mul_one]
    have hpos : 1 ≤ Fintype.card K := Fintype.card_pos
    rw [Nat.cast_sub hpos, Nat.cast_one]
  · simp only [hts, ↓reduceIte, zero_sub]
    have hZ : ∑ x : K, quadraticChar K (t - x) * quadraticChar K (x - s) = -1 :=
      Paley.Basic.sum_quadraticChar_mul_sub hq hts
    have hcongr : ∑ x : K, (quadraticChar K (x - t) : ℝ) * (quadraticChar K (x - s) : ℝ) =
        ((∑ x : K, quadraticChar K (t - x) * quadraticChar K (x - s) : ℤ) : ℝ) := by
      push_cast
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Paley.Basic.quadraticChar_sub_comm hq x t]
    rw [hcongr, hZ]
    norm_num

/-- Exact `ℓ²` identity for `convOp` (`T T^* = I - J / q`). -/
theorem convOp_l2_eq {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (hq : Fintype.card K % 4 = 1) (v : K → ℝ) :
    ∑ x : K, (convOp v x) ^ 2 =
      (∑ t : K, (v t) ^ 2) - (1 / (Fintype.card K : ℝ)) * (∑ t : K, v t) ^ 2 := by
  have hqpos : (0 : ℝ) < (Fintype.card K : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hqne : (Fintype.card K : ℝ) ≠ 0 := ne_of_gt hqpos
  have hsqrt_sq : (1 / Real.sqrt (Fintype.card K : ℝ)) ^ 2 = 1 / (Fintype.card K : ℝ) := by
    rw [div_pow, one_pow, Real.sq_sqrt (le_of_lt hqpos)]
  calc ∑ x : K, (convOp v x) ^ 2
      = ∑ x : K, (1 / (Fintype.card K : ℝ)) *
          (∑ t : K, (quadraticChar K (x - t) : ℝ) * v t) ^ 2 := by
        refine Finset.sum_congr rfl fun x _ => ?_
        unfold convOp
        rw [mul_pow, hsqrt_sq]
    _ = (1 / (Fintype.card K : ℝ)) *
          ∑ x : K, ∑ t : K, ∑ s : K,
            (quadraticChar K (x - t) : ℝ) * v t * ((quadraticChar K (x - s) : ℝ) * v s) := by
        rw [← Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [sq, Finset.sum_mul_sum]
    _ = (1 / (Fintype.card K : ℝ)) *
          ∑ t : K, ∑ s : K, v t * v s *
            ∑ x : K, (quadraticChar K (x - t) : ℝ) * (quadraticChar K (x - s) : ℝ) := by
        congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        ring
    _ = (1 / (Fintype.card K : ℝ)) *
          ∑ t : K, ∑ s : K,
            (v t * v s * (if t = s then (Fintype.card K : ℝ) else 0) - v t * v s) := by
        congr 1
        refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun s _ => ?_
        rw [sum_quadraticChar_mul_sub_real hq t s]
        ring
    _ = (1 / (Fintype.card K : ℝ)) *
          ((Fintype.card K : ℝ) * (∑ t : K, (v t) ^ 2) - (∑ t : K, v t) ^ 2) := by
        congr 1
        simp_rw [Finset.sum_sub_distrib]
        congr 1
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun t _ => ?_
          simp only [mul_ite, mul_zero, Finset.sum_ite_eq, mem_univ, ↓reduceIte]
          ring
        · rw [sq, Finset.sum_mul_sum]
    _ = (∑ t : K, (v t) ^ 2) - (1 / (Fintype.card K : ℝ)) * (∑ t : K, v t) ^ 2 := by
        field_simp [hqne]

/-- `convOp` is a contraction in counting `ℓ²`. -/
theorem convOp_l2_contraction {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (hq : Fintype.card K % 4 = 1) (v : K → ℝ) :
    ∑ x : K, (convOp v x) ^ 2 ≤ ∑ t : K, (v t) ^ 2 := by
  rw [convOp_l2_eq hq v]
  have hnonneg : 0 ≤ (1 / (Fintype.card K : ℝ)) * (∑ t : K, v t) ^ 2 := by
    positivity
  linarith

lemma l2Norm_nonneg {K : Type*} [Fintype K] (v : K → ℝ) : 0 ≤ l2Norm v :=
  Real.sqrt_nonneg _

lemma l2Norm_sq {K : Type*} [Fintype K] (v : K → ℝ) :
    (l2Norm v) ^ 2 = ∑ x : K, (v x) ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

lemma abs_sum_mul_le_l2Norm_mul {K : Type*} [Fintype K] (u v : K → ℝ) :
    |∑ x : K, u x * v x| ≤ l2Norm u * l2Norm v := by
  have hcs : (∑ x : K, u x * v x) ^ 2 ≤ (∑ x : K, (u x) ^ 2) * (∑ x : K, (v x) ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq univ u v
  have hrhs : (l2Norm u * l2Norm v) ^ 2 = (∑ x : K, (u x) ^ 2) * (∑ x : K, (v x) ^ 2) := by
    rw [mul_pow, l2Norm_sq, l2Norm_sq]
  have hsq : (∑ x : K, u x * v x) ^ 2 ≤ (l2Norm u * l2Norm v) ^ 2 := by linarith
  have hnonneg : 0 ≤ l2Norm u * l2Norm v := mul_nonneg (l2Norm_nonneg u) (l2Norm_nonneg v)
  rw [← sq_abs] at hsq
  exact (sq_le_sq₀ (abs_nonneg _) hnonneg).mp hsq

lemma l2Norm_add_le {K : Type*} [Fintype K] (u v : K → ℝ) :
    l2Norm (fun x => u x + v x) ≤ l2Norm u + l2Norm v := by
  have hnonneg : 0 ≤ l2Norm u + l2Norm v := add_nonneg (l2Norm_nonneg u) (l2Norm_nonneg v)
  refine (sq_le_sq₀ (l2Norm_nonneg _) hnonneg).mp ?_
  rw [l2Norm_sq, add_sq, l2Norm_sq, l2Norm_sq]
  have hexpand : ∑ x : K, (u x + v x) ^ 2 =
      (∑ x : K, (u x) ^ 2) + 2 * (∑ x : K, u x * v x) + (∑ x : K, (v x) ^ 2) := by
    have hterm : ∀ x : K, (u x + v x) ^ 2 = (u x) ^ 2 + 2 * (u x * v x) + (v x) ^ 2 :=
      fun x => by ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hexpand]
  have hcs := le_trans (le_abs_self (∑ x : K, u x * v x)) (abs_sum_mul_le_l2Norm_mul u v)
  linarith

lemma l2Norm_convOp_le {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (hq : Fintype.card K % 4 = 1) (v : K → ℝ) :
    l2Norm (convOp v) ≤ l2Norm v :=
  Real.sqrt_le_sqrt (convOp_l2_contraction hq v)

lemma l2Norm_mask_mul_le {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (Z : Finset K) (v : K → ℝ) :
    l2Norm (fun x => mask Z x * v x) ≤ l2Norm v :=
  Real.sqrt_le_sqrt (mask_l2_contraction Z v)

lemma convOp_sub {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (u v : K → ℝ) (x : K) :
    convOp u x - convOp v x = convOp (fun t => u t - v t) x := by
  unfold convOp
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun t _ => ?_
  ring

/-- Extend endpoints `y, x` and intermediate vertices `f : Fin j → K` to a `(j + 2)`-tuple. -/
private def extPath {K : Type*} {j : ℕ} (y x : K) (f : Fin j → K) : Fin (j + 2) → K :=
  fun i =>
    if i.val = 0 then y
    else if hlt : i.val - 1 < j then f ⟨i.val - 1, hlt⟩
    else x

private lemma extPath_zero {K : Type*} {j : ℕ} (y x : K) (f : Fin j → K) :
    extPath y x f ⟨0, by omega⟩ = y := by
  simp [extPath]

private lemma extPath_mid {K : Type*} {j : ℕ} (y x : K) (f : Fin j → K) (i : Fin j) :
    extPath y x f ⟨i.val + 1, by omega⟩ = f i := by
  simp [extPath, i.isLt]

private lemma extPath_last {K : Type*} {j : ℕ} (y x : K) (f : Fin j → K) :
    extPath y x f ⟨j + 1, by omega⟩ = x := by
  simp [extPath]

private lemma extPath_snoc_castSucc {K : Type*} {j : ℕ} (y x t : K) (f : Fin j → K)
    (i : Fin (j + 2)) :
    extPath y x (Fin.snoc f t) i.castSucc = extPath y t f i := by
  unfold extPath
  by_cases h0 : i.val = 0
  · simp [h0]
  · simp only [Fin.val_castSucc, h0]
    by_cases hlt : i.val - 1 < j
    · have hlt' : i.val - 1 < j + 1 := by omega
      simp only [hlt, hlt', ↓reduceDIte]
      have hcast : (⟨i.val - 1, hlt'⟩ : Fin (j + 1)) = (⟨i.val - 1, hlt⟩ : Fin j).castSucc := rfl
      rw [hcast, Fin.snoc_castSucc]
    · have heq : i.val = j + 1 := by omega
      have hlt' : i.val - 1 < j + 1 := by omega
      simp only [hlt, hlt', ↓reduceDIte]
      have hlast : (⟨i.val - 1, hlt'⟩ : Fin (j + 1)) = Fin.last j := Fin.ext (by dsimp; omega)
      rw [hlast, Fin.snoc_last]

/-- Unnormalized open path sum of length `j + 1` from `y` to `x`. -/
private noncomputable def openPathSum {K : Type*} [Field K] [Fintype K] [DecidableEq K] {k : ℕ}
    (Z : Fin k → Finset K) (y : K) (j : ℕ) (hj : j + 2 ≤ k) (x : K) : ℝ :=
  ∑ f : Fin j → K,
    (∏ i : Fin j, mask (Z ⟨i.val + 1, by omega⟩) (f i)) *
      ∏ i : Fin (j + 1),
        (quadraticChar K (extPath y x f i.succ - extPath y x f i.castSucc) : ℝ)

private lemma sqrt_pow_mul_pathVec_eq_openPathSum
    {K : Type*} [Field K] [Fintype K] [DecidableEq K] {k : ℕ}
    (Z : Fin k → Finset K) (y : K) (j : ℕ) (hj : j + 2 ≤ k) (x : K) :
    (Real.sqrt (Fintype.card K : ℝ)) ^ j * pathVec Z y j hj x =
      openPathSum Z y j hj x := by
  induction j generalizing x with
  | zero =>
    simp only [pow_zero, one_mul, pathVec, openPathSum]
    rw [Fintype.sum_eq_single Fin.elim0 (fun g hg => absurd (Subsingleton.elim g Fin.elim0) hg)]
    simp only [Finset.univ_eq_empty, Finset.prod_empty, one_mul]
    rw [Fin.prod_univ_one]
    have h1 : extPath y x Fin.elim0 (0 : Fin 1).succ = x := extPath_last y x Fin.elim0
    have h0 : extPath y x Fin.elim0 (0 : Fin 1).castSucc = y := extPath_zero y x Fin.elim0
    rw [h1, h0]
  | succ j ih =>
    have hsqrt_ne : Real.sqrt (Fintype.card K : ℝ) ≠ 0 :=
      ne_of_gt (Real.sqrt_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos))
    have hstep : (Real.sqrt (Fintype.card K : ℝ)) ^ (j + 1) * pathVec Z y (j + 1) hj x =
        ∑ t : K, (quadraticChar K (x - t) : ℝ) * mask (Z ⟨j + 1, by omega⟩) t *
          openPathSum Z y j (by omega) t := by
      simp only [pathVec, convOp, pow_succ]
      have hcancel : (Real.sqrt (Fintype.card K : ℝ)) ^ j * Real.sqrt (Fintype.card K : ℝ) *
          (1 / Real.sqrt (Fintype.card K : ℝ)) = (Real.sqrt (Fintype.card K : ℝ)) ^ j := by
        field_simp [hsqrt_ne]
      rw [← mul_assoc, hcancel, Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [← ih (by omega) t]
      ring
    rw [hstep]
    unfold openPathSum
    let e : (Fin j → K) × K ≃ (Fin (j + 1) → K) :=
      { toFun := fun p => Fin.snoc p.1 p.2
        invFun := fun g => (Fin.init g, g (Fin.last j))
        left_inv := fun ⟨f, t⟩ => Prod.ext (by simp [Fin.init_snoc]) (by simp [Fin.snoc_last])
        right_inv := fun g => Fin.snoc_init_self g }
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun f _ => ?_
    dsimp only [e, Equiv.coe_fn_mk]
    conv_rhs =>
      rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]
    have hmask :
        ∏ i : Fin j, mask (Z ⟨i.castSucc.val + 1, by omega⟩)
            (Fin.snoc (α := fun _ => K) f t i.castSucc) =
          ∏ i : Fin j, mask (Z ⟨i.val + 1, by omega⟩) (f i) := by
      refine Finset.prod_congr rfl fun i _ => ?_
      simp [Fin.snoc_castSucc]
    have hedge :
        ∏ i : Fin (j + 1),
            (quadraticChar K
              (extPath y x (Fin.snoc f t) i.castSucc.succ -
                extPath y x (Fin.snoc f t) i.castSucc.castSucc) : ℝ) =
          ∏ i : Fin (j + 1),
            (quadraticChar K (extPath y t f i.succ - extPath y t f i.castSucc) : ℝ) := by
      refine Finset.prod_congr rfl fun i _ => ?_
      have h1 : i.castSucc.succ = i.succ.castSucc := rfl
      rw [h1, extPath_snoc_castSucc, extPath_snoc_castSucc]
    have hlast_mask :
        mask (Z ⟨(Fin.last j).val + 1, by omega⟩) (Fin.snoc (α := fun _ => K) f t (Fin.last j)) =
          mask (Z ⟨j + 1, by omega⟩) t := by
      simp [Fin.snoc_last]
    have hlast_edge :
        (quadraticChar K
          (extPath y x (Fin.snoc f t) (Fin.last (j + 1)).succ -
            extPath y x (Fin.snoc f t) (Fin.last (j + 1)).castSucc) : ℝ) =
          (quadraticChar K (x - t) : ℝ) := by
      have h1 : extPath y x (Fin.snoc f t) (Fin.last (j + 1)).succ = x := extPath_last y x _
      have h2 : extPath y x (Fin.snoc f t) (Fin.last (j + 1)).castSucc = t := by
        rw [extPath_snoc_castSucc]
        exact extPath_last y t f
      rw [h1, h2]
    rw [hmask, hedge, hlast_mask, hlast_edge]
    ring

/-- Path-cut algebraic identity :
`necklaceSum Z = (√q)^{k-2} ∑_y D_0(y) I_y` for every `k ≥ 2`. -/
theorem necklaceSum_eq_sum_pathClosingSum {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    {k : ℕ} (hk2 : 2 ≤ k) (Z : Fin k → Finset K) :
    necklaceSum (by omega) Z =
      (Real.sqrt (Fintype.card K : ℝ)) ^ (k - 2) *
        ∑ y : K, mask (Z ⟨0, by omega⟩) y * pathClosingSum hk2 Z y := by
  have hcast : k - 2 + 2 = k := by omega
  let e : K × K × (Fin (k - 2) → K) ≃ (Fin k → K) :=
    { toFun := fun ⟨y, x, f⟩ i => extPath y x f ⟨i.val, by omega⟩
      invFun := fun w =>
        (w ⟨0, by omega⟩, w ⟨k - 1, by omega⟩, fun i => w ⟨i.val + 1, by omega⟩)
      left_inv := fun ⟨y, x, f⟩ => by
        refine Prod.ext (extPath_zero y x f) (Prod.ext ?_ ?_)
        · change extPath y x f ⟨k - 1, by omega⟩ = x
          have : (⟨k - 1, by omega⟩ : Fin (k - 2 + 2)) = ⟨k - 2 + 1, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          rw [this, extPath_last]
        · funext i
          exact extPath_mid y x f i
      right_inv := fun w => by
        funext i
        unfold extPath
        by_cases h0 : i.val = 0
        · simp only [h0, ↓reduceIte]
          congr 1; exact Fin.ext h0.symm
        · simp only [h0, ↓reduceIte]
          by_cases hlt : i.val - 1 < k - 2
          · simp only [hlt, ↓reduceDIte]
            congr 1; exact Fin.ext (by dsimp; omega)
          · simp only [hlt, ↓reduceDIte]
            congr 1; exact Fin.ext (by dsimp; omega) }
  unfold necklaceSum
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Fintype.sum_prod_type]
  unfold pathClosingSum
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hpath := sqrt_pow_mul_pathVec_eq_openPathSum Z y (k - 2) (by omega) x
  have hmul : (Real.sqrt (Fintype.card K : ℝ)) ^ (k - 2) *
      (mask (Z ⟨0, by omega⟩) y *
        (mask (Z ⟨k - 1, by omega⟩) x * (quadraticChar K (y - x) : ℝ) *
          pathVec Z y (k - 2) (by omega) x)) =
      mask (Z ⟨0, by omega⟩) y * mask (Z ⟨k - 1, by omega⟩) x *
        (quadraticChar K (y - x) : ℝ) * openPathSum Z y (k - 2) (by omega) x := by
    rw [← hpath]; ring
  rw [hmul]
  unfold openPathSum
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  set w : Fin k → K := e (y, x, f)
  have hw_eq : ∀ (i : Fin k), w i = extPath y x f ⟨i.val, by omega⟩ := fun _ => rfl
  have hprod_split :
      (∏ i : Fin k, mask (Z i) (w i) *
        (quadraticChar K
          (w ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩ - w i) : ℝ)) =
      (∏ i : Fin k, mask (Z i) (w i)) *
        ∏ i : Fin k,
          (quadraticChar K
            (w ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩ - w i) : ℝ) :=
    Finset.prod_mul_distrib
  rw [hprod_split]
  have hmasks :
      ∏ i : Fin k, mask (Z i) (w i) =
        mask (Z ⟨0, by omega⟩) y * mask (Z ⟨k - 1, by omega⟩) x *
          ∏ i : Fin (k - 2), mask (Z ⟨i.val + 1, by omega⟩) (f i) := by
    let eFin : Fin (k - 2 + 2) ≃ Fin k := finCongr hcast
    rw [← Equiv.prod_comp eFin]
    rw [Fin.prod_univ_castSucc, Fin.prod_univ_succ]
    have h0 : mask (Z (eFin (0 : Fin (k - 2 + 1)).castSucc))
        (w (eFin (0 : Fin (k - 2 + 1)).castSucc)) = mask (Z ⟨0, by omega⟩) y := by
      have hi : eFin (0 : Fin (k - 2 + 1)).castSucc = ⟨0, by omega⟩ := Fin.ext rfl
      rw [hi, hw_eq, extPath_zero]
    have hlast : mask (Z (eFin (Fin.last (k - 2 + 1))))
        (w (eFin (Fin.last (k - 2 + 1)))) = mask (Z ⟨k - 1, by omega⟩) x := by
      have hi : eFin (Fin.last (k - 2 + 1)) = ⟨k - 1, by omega⟩ := Fin.ext (by simp [eFin]; omega)
      rw [hi, hw_eq]
      have hidx : (⟨k - 1, by omega⟩ : Fin (k - 2 + 2)) = ⟨k - 2 + 1, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hidx, extPath_last]
    have hmid :
        ∏ i : Fin (k - 2),
          mask (Z (eFin i.succ.castSucc)) (w (eFin i.succ.castSucc)) =
        ∏ i : Fin (k - 2), mask (Z ⟨i.val + 1, by omega⟩) (f i) := by
      refine Finset.prod_congr rfl fun i _ => ?_
      have hi : eFin i.succ.castSucc = ⟨i.val + 1, by omega⟩ := Fin.ext (by simp [eFin])
      rw [hi, hw_eq, extPath_mid]
    rw [h0, hlast, hmid]
    ring
  have hedges :
      ∏ i : Fin k,
          (quadraticChar K
            (w ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩ - w i) : ℝ) =
        (quadraticChar K (y - x) : ℝ) *
          ∏ i : Fin (k - 2 + 1),
            (quadraticChar K (extPath y x f i.succ - extPath y x f i.castSucc) : ℝ) := by
    let eFin : Fin (k - 2 + 2) ≃ Fin k := finCongr hcast
    rw [← Equiv.prod_comp eFin, Fin.prod_univ_castSucc]
    have hlast :
        (quadraticChar K
          (w ⟨((eFin (Fin.last (k - 2 + 1))).val + 1) % k, Nat.mod_lt _ (by omega)⟩ -
            w (eFin (Fin.last (k - 2 + 1)))) : ℝ) =
        (quadraticChar K (y - x) : ℝ) := by
      have hval : (eFin (Fin.last (k - 2 + 1))).val = k - 1 := by simp [eFin]; omega
      have hmod : ((eFin (Fin.last (k - 2 + 1))).val + 1) % k = 0 := by
        rw [hval]
        have : k - 1 + 1 = k := by omega
        rw [this, Nat.mod_self]
      have h1 : w ⟨((eFin (Fin.last (k - 2 + 1))).val + 1) % k, Nat.mod_lt _ (by omega)⟩ = y := by
        rw [hw_eq]
        have : (⟨((eFin (Fin.last (k - 2 + 1))).val + 1) % k, by omega⟩ : Fin (k - 2 + 2)) =
            ⟨0, by omega⟩ := Fin.ext hmod
        rw [this, extPath_zero]
      have h2 : w (eFin (Fin.last (k - 2 + 1))) = x := by
        rw [hw_eq]
        have : (⟨(eFin (Fin.last (k - 2 + 1))).val, by omega⟩ : Fin (k - 2 + 2)) =
            ⟨k - 2 + 1, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [this, extPath_last]
      rw [h1, h2]
    have hrest :
        ∏ i : Fin (k - 2 + 1),
          (quadraticChar K
            (w ⟨((eFin i.castSucc).val + 1) % k, Nat.mod_lt _ (by omega)⟩ -
              w (eFin i.castSucc)) : ℝ) =
        ∏ i : Fin (k - 2 + 1),
          (quadraticChar K (extPath y x f i.succ - extPath y x f i.castSucc) : ℝ) := by
      refine Finset.prod_congr rfl fun i _ => ?_
      have hval : (eFin i.castSucc).val = i.val := by simp [eFin]
      have hlt : i.val + 1 < k := by omega
      have hmod : ((eFin i.castSucc).val + 1) % k = i.val + 1 := by
        rw [hval, Nat.mod_eq_of_lt hlt]
      have h1 : w ⟨((eFin i.castSucc).val + 1) % k, Nat.mod_lt _ (by omega)⟩ =
          extPath y x f i.succ := by
        rw [hw_eq]
        congr 1; exact Fin.ext hmod
      have h2 : w (eFin i.castSucc) = extPath y x f i.castSucc := by
        rw [hw_eq]
        congr 1
      rw [h1, h2]
    rw [hlast, hrest, mul_comm]
  rw [hmasks, hedges]
  ring

/-- Every path vector `v_j` has counting `ℓ²`-norm squared at most `q`. -/
theorem pathVec_l2_le {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (hq : Fintype.card K % 4 = 1) {k : ℕ} (Z : Fin k → Finset K) (y : K)
    (j : ℕ) (hj : j + 2 ≤ k) :
    ∑ x : K, (pathVec Z y j hj x) ^ 2 ≤ (Fintype.card K : ℝ) := by
  induction j with
  | zero =>
    calc ∑ x : K, (pathVec Z y 0 hj x) ^ 2
        ≤ ∑ _x : K, (1 : ℝ) := Finset.sum_le_sum fun x _ => quadraticChar_sq_le_one (x - y)
      _ = (Fintype.card K : ℝ) := by simp
  | succ j ih =>
    set v : K → ℝ := pathVec Z y j (by omega)
    calc ∑ x : K, (pathVec Z y (j + 1) hj x) ^ 2
        ≤ ∑ t : K, (mask (Z ⟨j + 1, by omega⟩) t * v t) ^ 2 :=
          convOp_l2_contraction hq (fun t => mask (Z ⟨j + 1, by omega⟩) t * v t)
      _ ≤ ∑ t : K, (v t) ^ 2 :=
          mask_l2_contraction (Z ⟨j + 1, by omega⟩) v
      _ ≤ (Fintype.card K : ℝ) := ih (by omega)

/-- Uniform Cauchy-Schwarz bound `|I_y| ≤ q` for every cut point `y : K` . -/
theorem abs_pathClosingSum_le_card {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (hq : Fintype.card K % 4 = 1) {k : ℕ} (hk2 : 2 ≤ k)
    (Z : Fin k → Finset K) (y : K) :
    |pathClosingSum hk2 Z y| ≤ (Fintype.card K : ℝ) := by
  unfold pathClosingSum
  set u : K → ℝ := fun x => mask (Z ⟨k - 1, by omega⟩) x * (quadraticChar K (y - x) : ℝ)
  set w : K → ℝ := pathVec Z y (k - 2) (by omega)
  have h1 : ∑ x : K, (u x) ^ 2 ≤ (Fintype.card K : ℝ) := by
    calc ∑ x : K, (u x) ^ 2
        ≤ ∑ x : K, (quadraticChar K (y - x) : ℝ) ^ 2 :=
          mask_l2_contraction (Z ⟨k - 1, by omega⟩) (fun x => (quadraticChar K (y - x) : ℝ))
      _ ≤ ∑ _x : K, (1 : ℝ) := Finset.sum_le_sum fun x _ => quadraticChar_sq_le_one (y - x)
      _ = (Fintype.card K : ℝ) := by simp
  have h2 : ∑ x : K, (w x) ^ 2 ≤ (Fintype.card K : ℝ) :=
    pathVec_l2_le hq Z y (k - 2) (by omega)
  have hcs := abs_sum_mul_le_l2Norm_mul u w
  have hl1 : l2Norm u ≤ Real.sqrt (Fintype.card K : ℝ) := Real.sqrt_le_sqrt h1
  have hl2 : l2Norm w ≤ Real.sqrt (Fintype.card K : ℝ) := Real.sqrt_le_sqrt h2
  calc |∑ x : K, u x * w x|
      ≤ l2Norm u * l2Norm w := hcs
    _ ≤ Real.sqrt (Fintype.card K : ℝ) * Real.sqrt (Fintype.card K : ℝ) :=
        mul_le_mul hl1 hl2 (l2Norm_nonneg w) (Real.sqrt_nonneg _)
    _ = (Fintype.card K : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg _)

/-- Boundary cut-point contribution :
`|(√q)^{k-2} ∑_{y ∈ B} D_0(y) I_y| ≤ a (√q)^k`. -/
theorem abs_boundary_sum_le_sqrt_pow {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (hq : Fintype.card K % 4 = 1) {a k : ℕ} (hk2 : 2 ≤ k)
    (B : Finset K) (hB : B.card ≤ a) (Z : Fin k → Finset K) :
    |(Real.sqrt (Fintype.card K : ℝ)) ^ (k - 2) *
        ∑ y ∈ B, mask (Z ⟨0, by omega⟩) y * pathClosingSum hk2 Z y| ≤
      (a : ℝ) * (Real.sqrt (Fintype.card K : ℝ)) ^ k := by
  have hqnonneg : (0 : ℝ) ≤ (Fintype.card K : ℝ) := Nat.cast_nonneg _
  have hsqrt_nonneg : 0 ≤ Real.sqrt (Fintype.card K : ℝ) := Real.sqrt_nonneg _
  rw [abs_mul, abs_of_nonneg (pow_nonneg hsqrt_nonneg _)]
  have hsum : |∑ y ∈ B, mask (Z ⟨0, by omega⟩) y * pathClosingSum hk2 Z y| ≤
      (a : ℝ) * (Fintype.card K : ℝ) := by
    calc |∑ y ∈ B, mask (Z ⟨0, by omega⟩) y * pathClosingSum hk2 Z y|
        ≤ ∑ y ∈ B, |mask (Z ⟨0, by omega⟩) y * pathClosingSum hk2 Z y| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _y ∈ B, (Fintype.card K : ℝ) := by
          refine Finset.sum_le_sum fun y _ => ?_
          rw [abs_mul]
          calc |mask (Z ⟨0, by omega⟩) y| * |pathClosingSum hk2 Z y|
              ≤ 1 * (Fintype.card K : ℝ) :=
                mul_le_mul (abs_mask_le_one _ _) (abs_pathClosingSum_le_card hq hk2 Z y)
                  (abs_nonneg _) zero_le_one
            _ = (Fintype.card K : ℝ) := one_mul _
      _ = (B.card : ℝ) * (Fintype.card K : ℝ) := by simp
      _ ≤ (a : ℝ) * (Fintype.card K : ℝ) := by
          have ha : (B.card : ℝ) ≤ (a : ℝ) := by exact_mod_cast hB
          exact mul_le_mul_of_nonneg_right ha hqnonneg
  calc (Real.sqrt (Fintype.card K : ℝ)) ^ (k - 2) *
          |∑ y ∈ B, mask (Z ⟨0, by omega⟩) y * pathClosingSum hk2 Z y|
      ≤ (Real.sqrt (Fintype.card K : ℝ)) ^ (k - 2) * ((a : ℝ) * (Fintype.card K : ℝ)) :=
        mul_le_mul_of_nonneg_left hsum (pow_nonneg hsqrt_nonneg _)
    _ = (a : ℝ) * ((Real.sqrt (Fintype.card K : ℝ)) ^ (k - 2) *
          (Real.sqrt (Fintype.card K : ℝ)) ^ 2) := by
        rw [Real.sq_sqrt hqnonneg]; ring
    _ = (a : ℝ) * (Real.sqrt (Fintype.card K : ℝ)) ^ k := by
        rw [← pow_add, show k - 2 + 2 = k by omega]

/-- `Real.rpow` form of `abs_boundary_sum_le_sqrt_pow`: bounded by `a q^{k/2}`. -/
theorem abs_boundary_sum_le_rpow {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (hq : Fintype.card K % 4 = 1) {a k : ℕ} (hk2 : 2 ≤ k)
    (B : Finset K) (hB : B.card ≤ a) (Z : Fin k → Finset K) :
    |(Real.sqrt (Fintype.card K : ℝ)) ^ (k - 2) *
        ∑ y ∈ B, mask (Z ⟨0, by omega⟩) y * pathClosingSum hk2 Z y| ≤
      (a : ℝ) * (Fintype.card K : ℝ) ^ ((k : ℝ) / 2) := by
  have hpow : (Real.sqrt (Fintype.card K : ℝ)) ^ k =
      (Fintype.card K : ℝ) ^ ((k : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
    congr 1; ring
  rw [← hpow]
  exact abs_boundary_sum_le_sqrt_pow hq hk2 B hB Z

end FiniteFieldContraction

/-!
## Part 2: Katz Middle-Convolution Jordan-Block Calculus and Rank Induction
-/

section RankInduction

private lemma multiset_card_le_sum {s : Multiset ℕ} (hs : ∀ m ∈ s, 1 ≤ m) :
    s.card ≤ s.sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have ha : 1 ≤ a := hs a (Multiset.mem_cons_self a s)
    have hs' : ∀ m ∈ s, 1 ≤ m := fun m hm => hs m (Multiset.mem_cons_of_mem hm)
    simp only [Multiset.card_cons, Multiset.sum_cons]
    have := ih hs'
    omega

private lemma multiset_sum_filter_pred_add_card {s : Multiset ℕ} (hs : ∀ m ∈ s, 1 ≤ m) :
    ((s.filter (2 ≤ ·)).map (· - 1)).sum + s.card = s.sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have ha : 1 ≤ a := hs a (Multiset.mem_cons_self a s)
    have hs' : ∀ m ∈ s, 1 ≤ m := fun m hm => hs m (Multiset.mem_cons_of_mem hm)
    have hrec := ih hs'
    by_cases h2 : 2 ≤ a
    · rw [Multiset.filter_cons_of_pos s h2, Multiset.map_cons, Multiset.sum_cons,
        Multiset.card_cons, Multiset.sum_cons]
      have h1 : a - 1 + (Multiset.map (fun x => x - 1) (Multiset.filter (2 ≤ ·) s)).sum +
          (s.card + 1) =
          a + ((Multiset.map (fun x => x - 1) (Multiset.filter (2 ≤ ·) s)).sum + s.card) := by
        omega
      rw [h1, hrec]
    · rw [Multiset.filter_cons_of_neg s h2, Multiset.card_cons, Multiset.sum_cons]
      have ha1 : a = 1 := by omega
      rw [ha1, ← add_assoc, hrec]
      omega

private lemma multiset_sum_map_succ (s : Multiset ℕ) :
    (s.map (· + 1)).sum = s.sum + s.card := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons]
    omega

/-- Local tame quadratic inertia record on `ℙ¹` .

At each finite point `some s`, the distinguished eigenvalue is `+1` and the opposite eigenvalue
is `-1`; at infinity `none`, the distinguished eigenvalue is `-1` and the opposite eigenvalue
is `+1`. Every Jordan block has size at least `1`, and the total dimension equals `rank` at
every point of `Option α`. -/
structure LocalInertia (α : Type*) where
  /-- Common rank of the local inertia representations. -/
  rank : ℕ
  /-- Jordan block sizes for the distinguished eigenvalue. -/
  distBlocks : Option α → Multiset ℕ
  /-- Jordan block sizes for the opposite eigenvalue. -/
  oppBlocks : Option α → Multiset ℕ
  /-- Every distinguished Jordan block has size at least `1`. -/
  dist_pos : ∀ p m, m ∈ distBlocks p → 1 ≤ m
  /-- Every opposite Jordan block has size at least `1`. -/
  opp_pos : ∀ p m, m ∈ oppBlocks p → 1 ≤ m
  /-- Total dimension equals `rank` at every point. -/
  sum_eq_rank : ∀ p, (distBlocks p).sum + (oppBlocks p).sum = rank

/-- Number `P_p(G)` of distinguished Jordan blocks at `p`. -/
def LocalInertia.distCount {α : Type*} (G : LocalInertia α) (p : Option α) : ℕ :=
  (G.distBlocks p).card

/-- Number `N_p(G)` of opposite Jordan blocks at `p`. -/
def LocalInertia.oppCount {α : Type*} (G : LocalInertia α) (p : Option α) : ℕ :=
  (G.oppBlocks p).card

/-- Number `P'_p(G)` of distinguished Jordan blocks of size at least `2` at `p`. -/
def LocalInertia.distLargeCount {α : Type*} (G : LocalInertia α) (p : Option α) : ℕ :=
  ((G.distBlocks p).filter (2 ≤ ·)).card

lemma LocalInertia.distCount_le_sum {α : Type*} (G : LocalInertia α) (p : Option α) :
    G.distCount p ≤ (G.distBlocks p).sum :=
  multiset_card_le_sum (G.dist_pos p)

lemma LocalInertia.oppCount_le_sum {α : Type*} (G : LocalInertia α) (p : Option α) :
    G.oppCount p ≤ (G.oppBlocks p).sum :=
  multiset_card_le_sum (G.opp_pos p)

lemma LocalInertia.distCount_le_rank {α : Type*} (G : LocalInertia α) (p : Option α) :
    G.distCount p ≤ G.rank := by
  have h1 := G.distCount_le_sum p
  have h2 := G.sum_eq_rank p
  omega

lemma LocalInertia.oppCount_le_rank {α : Type*} (G : LocalInertia α) (p : Option α) :
    G.oppCount p ≤ G.rank := by
  have h1 := G.oppCount_le_sum p
  have h2 := G.sum_eq_rank p
  omega

lemma LocalInertia.distLargeCount_le_distCount {α : Type*} (G : LocalInertia α) (p : Option α) :
    G.distLargeCount p ≤ G.distCount p :=
  Multiset.card_le_card (Multiset.filter_le _ _)

/-- Integer-valued Katz rank functional `R(G) = ∑_{s ∈ P} (r - P_s(G)) - P_∞(G)`. -/
def rankFunInt {α : Type*} (P : Finset α) (G : LocalInertia α) : ℤ :=
  (∑ s ∈ P, ((G.rank : ℤ) - (G.distCount (some s) : ℤ))) - (G.distCount none : ℤ)

/-- Natural-number Katz rank functional `R(G) = (∑_{s ∈ P} (r - P_s(G))) - P_∞(G)`. -/
def rankFun {α : Type*} (P : Finset α) (G : LocalInertia α) : ℕ :=
  (∑ s ∈ P, (G.rank - G.distCount (some s))) - G.distCount none

lemma sum_rank_sub_distCount_cast {α : Type*} (P : Finset α) (G : LocalInertia α) :
    ((∑ s ∈ P, (G.rank - G.distCount (some s)) : ℕ) : ℤ) =
      ∑ s ∈ P, ((G.rank : ℤ) - (G.distCount (some s) : ℤ)) := by
  push_cast
  refine Finset.sum_congr rfl fun s _ => ?_
  exact Nat.cast_sub (G.distCount_le_rank (some s))

lemma rankFun_cast_eq_rankFunInt {α : Type*} (P : Finset α) (G : LocalInertia α)
    (hnonneg : G.distCount none ≤ ∑ s ∈ P, (G.rank - G.distCount (some s))) :
    (rankFun P G : ℤ) = rankFunInt P G := by
  unfold rankFun rankFunInt
  rw [Nat.cast_sub hnonneg, sum_rank_sub_distCount_cast]

/-- Admissibility condition for applying Katz middle convolution `mcStep` without truncation. -/
def MCAdmissible {α : Type*} (P : Finset α) (G : LocalInertia α) : Prop :=
  G.distCount none ≤ ∑ s ∈ P, (G.rank - G.distCount (some s)) ∧
    G.rank ≤ rankFun P G ∧
    ∀ p : Option α, G.rank + G.oppCount p ≤ rankFun P G + G.distCount p

/-- Katz middle-convolution local Jordan-block update `mcStep` . -/
def mcStep {α : Type*} (P : Finset α) (G : LocalInertia α) (hG : MCAdmissible P G) :
    LocalInertia α where
  rank := rankFun P G
  distBlocks p :=
    (G.oppBlocks p).map (· + 1) +
      Multiset.replicate (rankFun P G + G.distCount p - (G.rank + G.oppCount p)) 1
  oppBlocks p := ((G.distBlocks p).filter (2 ≤ ·)).map (· - 1)
  dist_pos p m hm := by
    rcases Multiset.mem_add.mp hm with hm1 | hm2
    · rcases Multiset.mem_map.mp hm1 with ⟨k, _, rfl⟩
      omega
    · rw [Multiset.mem_replicate] at hm2
      omega
  opp_pos p m hm := by
    rcases Multiset.mem_map.mp hm with ⟨k, hk, rfl⟩
    have hk2 : 2 ≤ k := (Multiset.mem_filter.mp hk).2
    omega
  sum_eq_rank p := by
    simp only [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one]
    have h1 := multiset_sum_map_succ (G.oppBlocks p)
    have h2 := multiset_sum_filter_pred_add_card (G.dist_pos p)
    have hsum := G.sum_eq_rank p
    have hpad := hG.2.2 p
    unfold LocalInertia.distCount LocalInertia.oppCount at *
    omega

lemma mcStep_rank {α : Type*} (P : Finset α) (G : LocalInertia α) (hG : MCAdmissible P G) :
    (mcStep P G hG).rank = rankFun P G := rfl

lemma mcStep_distCount {α : Type*} (P : Finset α) (G : LocalInertia α) (hG : MCAdmissible P G)
    (p : Option α) :
    (mcStep P G hG).distCount p = G.distCount p + (rankFun P G - G.rank) := by
  unfold LocalInertia.distCount mcStep
  simp only [Multiset.card_add, Multiset.card_map, Multiset.card_replicate]
  have h1 := hG.2.1
  have h2 := hG.2.2 p
  unfold LocalInertia.distCount LocalInertia.oppCount at *
  omega

lemma mcStep_oppCount {α : Type*} (P : Finset α) (G : LocalInertia α) (hG : MCAdmissible P G)
    (p : Option α) :
    (mcStep P G hG).oppCount p = G.distLargeCount p := by
  unfold LocalInertia.oppCount LocalInertia.distLargeCount mcStep
  simp

/-- Gap inequality : `P_p(H) - N_p(H) ≥ Δ` at every marked point `p`. -/
theorem mcStep_gap_ge {α : Type*} (P : Finset α) (G : LocalInertia α) (hG : MCAdmissible P G)
    (p : Option α) :
    (mcStep P G hG).oppCount p + (rankFun P G - G.rank) ≤ (mcStep P G hG).distCount p := by
  rw [mcStep_distCount, mcStep_oppCount]
  exact Nat.add_le_add_right (G.distLargeCount_le_distCount p) _

/-- Exact rank-functional involution identity : `R(H) = r`. -/
theorem mcStep_rankFun_eq {α : Type*} (P : Finset α) (G : LocalInertia α)
    (hG : MCAdmissible P G) :
    rankFun P (mcStep P G hG) = G.rank := by
  unfold rankFun
  have hsum : ∑ s ∈ P, ((mcStep P G hG).rank - (mcStep P G hG).distCount (some s)) =
      ∑ s ∈ P, (G.rank - G.distCount (some s)) := by
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [mcStep_rank, mcStep_distCount]
    have hle := G.distCount_le_rank (some s)
    have hΔ := hG.2.1
    omega
  rw [hsum, mcStep_distCount]
  have h1 := hG.1
  have h2 := hG.2.1
  unfold rankFun at h2 ⊢
  omega

theorem mcStep_rankFunInt_eq {α : Type*} (P : Finset α) (G : LocalInertia α)
    (hG : MCAdmissible P G) :
    rankFunInt P (mcStep P G hG) = (G.rank : ℤ) := by
  have hsum : ∑ s ∈ P, ((mcStep P G hG).rank - (mcStep P G hG).distCount (some s)) =
      ∑ s ∈ P, (G.rank - G.distCount (some s)) := by
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [mcStep_rank, mcStep_distCount]
    have hle := G.distCount_le_rank (some s)
    have hΔ := hG.2.1
    omega
  have hnonneg : (mcStep P G hG).distCount none ≤
      ∑ s ∈ P, ((mcStep P G hG).rank - (mcStep P G hG).distCount (some s)) := by
    rw [hsum, mcStep_distCount]
    have h1 := hG.1
    have h2 := hG.2.1
    unfold rankFun at h2 ⊢
    omega
  rw [← rankFun_cast_eq_rankFunInt P (mcStep P G hG) hnonneg, mcStep_rankFun_eq]

/-- Upper bound `R(G) ≤ |P| * r` . -/
theorem mcStep_rank_upper {α : Type*} (P : Finset α) (G : LocalInertia α) :
    rankFun P G ≤ P.card * G.rank := by
  unfold rankFun
  calc (∑ s ∈ P, (G.rank - G.distCount (some s))) - G.distCount none
      ≤ ∑ s ∈ P, (G.rank - G.distCount (some s)) := Nat.sub_le _ _
    _ ≤ ∑ _s ∈ P, G.rank := Finset.sum_le_sum fun _ _ => Nat.sub_le _ _
    _ = P.card * G.rank := by simp

/-- Switch set `M ⊆ Option α` induced by a finite mask `Z`: finite anchors `some s` (`s ∈ Z`),
together with `none` (`∞`) when `|Z|` is odd . -/
def switchSet {α : Type*} [DecidableEq α] (Z : Finset α) : Finset (Option α) :=
  if Odd Z.card then insert none (Z.image some) else Z.image some

lemma switchSet_card_even {α : Type*} [DecidableEq α] (Z : Finset α) :
    Even (switchSet Z).card := by
  unfold switchSet
  by_cases hodd : Odd Z.card
  · simp only [hodd, ↓reduceIte]
    rw [Finset.card_insert_of_notMem (by simp),
      Finset.card_image_of_injective _ (Option.some_injective α)]
    rcases hodd with ⟨m, hm⟩
    exact ⟨m + 1, by omega⟩
  · simp only [hodd, ↓reduceIte]
    rw [Finset.card_image_of_injective _ (Option.some_injective α)]
    exact Nat.not_odd_iff_even.mp hodd

lemma switchSet_card_ge_two {α : Type*} [DecidableEq α] {Z : Finset α} (hZ : Z.Nonempty) :
    2 ≤ (switchSet Z).card := by
  have hpos : 1 ≤ Z.card := Finset.card_pos.mpr hZ
  unfold switchSet
  by_cases hodd : Odd Z.card
  · simp only [hodd, ↓reduceIte]
    rw [Finset.card_insert_of_notMem (by simp),
      Finset.card_image_of_injective _ (Option.some_injective α)]
    omega
  · simp only [hodd, ↓reduceIte]
    rw [Finset.card_image_of_injective _ (Option.some_injective α)]
    rcases Nat.not_odd_iff_even.mp hodd with ⟨m, hm⟩
    omega

lemma switchSet_subset {α : Type*} [DecidableEq α] {Z P : Finset α} (hZ : Z ⊆ P) :
    switchSet Z ⊆ insert none (P.image some) := by
  intro p hp
  unfold switchSet at hp
  by_cases hodd : Odd Z.card
  · simp only [hodd, ↓reduceIte] at hp
    rcases Finset.mem_insert.mp hp with rfl | hp'
    · exact Finset.mem_insert_self _ _
    · rcases Finset.mem_image.mp hp' with ⟨s, hs, rfl⟩
      exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem some (hZ hs))
  · simp only [hodd, ↓reduceIte] at hp
    rcases Finset.mem_image.mp hp with ⟨s, hs, rfl⟩
    exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem some (hZ hs))

/-- Quadratic mask twist swapping distinguished and opposite Jordan blocks on `M`. -/
def twistStep {α : Type*} [DecidableEq α] (M : Finset (Option α)) (G : LocalInertia α) :
    LocalInertia α where
  rank := G.rank
  distBlocks p := if p ∈ M then G.oppBlocks p else G.distBlocks p
  oppBlocks p := if p ∈ M then G.distBlocks p else G.oppBlocks p
  dist_pos p m hm := by
    by_cases hp : p ∈ M
    · simp only [hp, ↓reduceIte] at hm; exact G.opp_pos p m hm
    · simp only [hp, ↓reduceIte] at hm; exact G.dist_pos p m hm
  opp_pos p m hm := by
    by_cases hp : p ∈ M
    · simp only [hp, ↓reduceIte] at hm; exact G.dist_pos p m hm
    · simp only [hp, ↓reduceIte] at hm; exact G.opp_pos p m hm
  sum_eq_rank p := by
    by_cases hp : p ∈ M
    · simp only [hp, ↓reduceIte]; rw [add_comm]; exact G.sum_eq_rank p
    · simp only [hp, ↓reduceIte]; exact G.sum_eq_rank p

lemma twistStep_rank {α : Type*} [DecidableEq α] (M : Finset (Option α)) (G : LocalInertia α) :
    (twistStep M G).rank = G.rank := rfl

lemma twistStep_distCount {α : Type*} [DecidableEq α] (M : Finset (Option α))
    (G : LocalInertia α) (p : Option α) :
    (twistStep M G).distCount p = if p ∈ M then G.oppCount p else G.distCount p := by
  by_cases hp : p ∈ M <;> simp [LocalInertia.distCount, LocalInertia.oppCount, twistStep, hp]

lemma twistStep_oppCount {α : Type*} [DecidableEq α] (M : Finset (Option α))
    (G : LocalInertia α) (p : Option α) :
    (twistStep M G).oppCount p = if p ∈ M then G.distCount p else G.oppCount p := by
  by_cases hp : p ∈ M <;> simp [LocalInertia.distCount, LocalInertia.oppCount, twistStep, hp]

/-- Exact effect of a quadratic twist on the integer rank functional `R`. -/
theorem twist_rankFunInt {α : Type*} [DecidableEq α] (P : Finset α)
    (M : Finset (Option α)) (hM : M ⊆ insert none (P.image some)) (H : LocalInertia α) :
    rankFunInt P (twistStep M H) =
      rankFunInt P H + ∑ p ∈ M, ((H.distCount p : ℤ) - (H.oppCount p : ℤ)) := by
  unfold rankFunInt
  have hfin : ∑ s ∈ P, (((twistStep M H).rank : ℤ) - ((twistStep M H).distCount (some s) : ℤ)) =
      (∑ s ∈ P, ((H.rank : ℤ) - (H.distCount (some s) : ℤ))) +
        ∑ s ∈ P.filter (fun s => some s ∈ M),
          ((H.distCount (some s) : ℤ) - (H.oppCount (some s) : ℤ)) := by
    rw [Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [twistStep_rank, twistStep_distCount]
    by_cases hs : some s ∈ M
    · simp only [hs, ↓reduceIte]; ring
    · simp only [hs, ↓reduceIte]; ring
  have hinf : -((twistStep M H).distCount none : ℤ) =
      -(H.distCount none : ℤ) +
        if none ∈ M then (H.distCount none : ℤ) - (H.oppCount none : ℤ) else 0 := by
    rw [twistStep_distCount]
    by_cases h0 : none ∈ M
    · simp only [h0, ↓reduceIte]; ring
    · simp only [h0, ↓reduceIte]; ring
  have hMsplit : ∑ p ∈ M, ((H.distCount p : ℤ) - (H.oppCount p : ℤ)) =
      (∑ s ∈ P.filter (fun s => some s ∈ M),
        ((H.distCount (some s) : ℤ) - (H.oppCount (some s) : ℤ))) +
      (if none ∈ M then (H.distCount none : ℤ) - (H.oppCount none : ℤ) else 0) := by
    have hMfin : M.erase none = (P.filter (fun s => some s ∈ M)).image some := by
      ext p
      simp only [Finset.mem_erase, Finset.mem_image, Finset.mem_filter]
      constructor
      · rintro ⟨hp0, hpM⟩
        have hsub := hM hpM
        rcases Finset.mem_insert.mp hsub with rfl | hsub'
        · exact absurd rfl hp0
        · rcases Finset.mem_image.mp hsub' with ⟨s, hs, rfl⟩
          exact ⟨s, ⟨hs, hpM⟩, rfl⟩
      · rintro ⟨s, ⟨_, hsM⟩, rfl⟩
        exact ⟨Option.some_ne_none s, hsM⟩
    by_cases h0 : none ∈ M
    · simp only [h0, ↓reduceIte]
      rw [← Finset.add_sum_erase _ _ h0, hMfin,
        Finset.sum_image (fun _ _ _ _ h => Option.some_injective α h)]
      ring
    · simp only [h0, ↓reduceIte, add_zero]
      have herase : M = M.erase none := (Finset.erase_eq_of_notMem h0).symm
      conv_lhs => rw [herase, hMfin]
      rw [Finset.sum_image (fun _ _ _ _ h => Option.some_injective α h)]
  linarith

/-- Rank-increase and admissibility theorem after twisting a middle-convolution output
. -/
theorem twist_rank_increase {α : Type*} [DecidableEq α] (P : Finset α)
    (M : Finset (Option α)) (hMsub : M ⊆ insert none (P.image some)) (hMcard : 2 ≤ M.card)
    (H : LocalInertia α) (rPrev : ℕ) (hHrank : rPrev < H.rank)
    (hR : rankFunInt P H = (rPrev : ℤ))
    (hgap : ∀ p : Option α, H.oppCount p + (H.rank - rPrev) ≤ H.distCount p) :
    rankFun P (twistStep M H) = rPrev + ∑ p ∈ M, (H.distCount p - H.oppCount p) ∧
      H.rank + (H.rank - rPrev) ≤ rankFun P (twistStep M H) ∧
      MCAdmissible P (twistStep M H) := by
  set Δ : ℕ := H.rank - rPrev
  have hsum_cast : ((∑ p ∈ M, (H.distCount p - H.oppCount p) : ℕ) : ℤ) =
      ∑ p ∈ M, ((H.distCount p : ℤ) - (H.oppCount p : ℤ)) := by
    push_cast
    refine Finset.sum_congr rfl fun p _ => ?_
    have hle : H.oppCount p ≤ H.distCount p := by have := hgap p; omega
    exact Nat.cast_sub hle
  have hRint : rankFunInt P (twistStep M H) =
      ((rPrev + ∑ p ∈ M, (H.distCount p - H.oppCount p) : ℕ) : ℤ) := by
    rw [twist_rankFunInt P M hMsub H, hR, Nat.cast_add, hsum_cast]
  have hnonneg : (twistStep M H).distCount none ≤
      ∑ s ∈ P, ((twistStep M H).rank - (twistStep M H).distCount (some s)) := by
    have hge0 : (0 : ℤ) ≤ rankFunInt P (twistStep M H) := by rw [hRint]; positivity
    unfold rankFunInt at hge0
    rw [← sum_rank_sub_distCount_cast] at hge0
    omega
  have hReq : rankFun P (twistStep M H) = rPrev + ∑ p ∈ M, (H.distCount p - H.oppCount p) := by
    have hcast := rankFun_cast_eq_rankFunInt P (twistStep M H) hnonneg
    rw [hRint] at hcast
    exact Int.ofNat.inj hcast
  have hsum_ge : M.card * Δ ≤ ∑ p ∈ M, (H.distCount p - H.oppCount p) := by
    calc M.card * Δ = ∑ _p ∈ M, Δ := by simp
      _ ≤ ∑ p ∈ M, (H.distCount p - H.oppCount p) :=
          Finset.sum_le_sum fun p _ => by have := hgap p; omega
  have hge2 : 2 * Δ ≤ ∑ p ∈ M, (H.distCount p - H.oppCount p) :=
    le_trans (Nat.mul_le_mul_right Δ hMcard) hsum_ge
  have hinc : H.rank + Δ ≤ rankFun P (twistStep M H) := by
    rw [hReq]; omega
  have hpad : ∀ p : Option α,
      (twistStep M H).rank + (twistStep M H).oppCount p ≤
        rankFun P (twistStep M H) + (twistStep M H).distCount p := by
    intro p
    rw [twistStep_rank, twistStep_distCount, twistStep_oppCount, hReq]
    by_cases hp : p ∈ M
    · simp only [hp, ↓reduceIte]
      have hsplit : ∑ q ∈ M, (H.distCount q - H.oppCount q) =
          (H.distCount p - H.oppCount p) + ∑ q ∈ M.erase p, (H.distCount q - H.oppCount q) :=
        (Finset.add_sum_erase _ _ hp).symm
      have herase_card : 1 ≤ (M.erase p).card := by
        rw [Finset.card_erase_of_mem hp]; omega
      have herase_ge : Δ ≤ ∑ q ∈ M.erase p, (H.distCount q - H.oppCount q) := by
        calc Δ = 1 * Δ := (one_mul Δ).symm
          _ ≤ (M.erase p).card * Δ := Nat.mul_le_mul_right Δ herase_card
          _ = ∑ _q ∈ M.erase p, Δ := by simp
          _ ≤ ∑ q ∈ M.erase p, (H.distCount q - H.oppCount q) :=
              Finset.sum_le_sum fun q _ => by have := hgap q; omega
      have hp_le : H.oppCount p ≤ H.distCount p := by have := hgap p; omega
      omega
    · simp only [hp, ↓reduceIte]
      have hp_le : H.oppCount p ≤ H.distCount p := by have := hgap p; omega
      omega
  exact ⟨hReq, hinc, ⟨hnonneg, by rw [twistStep_rank]; omega, hpad⟩⟩

/-- Base rank-`1` Kummer inertia data `F_0 = ℒ_χ(x - y)`:
opposite sign `-1` at `some y`, distinguished sign `+1` at all other finite points,
and distinguished sign `-1` at `none = ∞`. -/
def kummerInertia {α : Type*} [DecidableEq α] (y : α) : LocalInertia α where
  rank := 1
  distBlocks p := if p = some y then 0 else {1}
  oppBlocks p := if p = some y then {1} else 0
  dist_pos p m hm := by
    by_cases hp : p = some y
    · simp [hp] at hm
    · simp only [hp, ↓reduceIte, Multiset.mem_singleton] at hm; omega
  opp_pos p m hm := by
    by_cases hp : p = some y
    · simp only [hp, ↓reduceIte, Multiset.mem_singleton] at hm; omega
    · simp [hp] at hm
  sum_eq_rank p := by
    by_cases hp : p = some y <;> simp [hp]

/-- First middle-convolution rank and admissibility :
for `y ∉ B` and nonempty `Z₂ ⊆ B` of size `h`, the twisted Kummer sheaf `G₁` has rank
`R(G₁) = h + 1 - 1_{2 ∣ h} ≥ 2` and is `MCAdmissible`. -/
theorem mcStep_first_rank {α : Type*} [DecidableEq α]
    (B : Finset α) (y : α) (hy : y ∉ B)
    (Z₂ : Finset α) (hZ₂ne : Z₂.Nonempty) (hZ₂sub : Z₂ ⊆ B) :
    let P := insert y B
    let G₁ := twistStep (switchSet Z₂) (kummerInertia y)
    rankFun P G₁ = Z₂.card + 1 - (if Even Z₂.card then 1 else 0) ∧
      2 ≤ rankFun P G₁ ∧
      MCAdmissible P G₁ := by
  intro P G₁
  have hhyZ : y ∉ Z₂ := fun h => hy (hZ₂sub h)
  have hsome_mem : ∀ s : α, some s ∈ switchSet Z₂ ↔ s ∈ Z₂ := by
    intro s
    unfold switchSet
    by_cases hodd : Odd Z₂.card
    · simp [hodd]
    · simp [hodd]
  have hnone_mem : none ∈ switchSet Z₂ ↔ Odd Z₂.card := by
    unfold switchSet
    by_cases hodd : Odd Z₂.card <;> simp [hodd]
  have hfin_sum : ∑ s ∈ P, (G₁.rank - G₁.distCount (some s)) = Z₂.card + 1 := by
    have hterm : ∀ s ∈ P, G₁.rank - G₁.distCount (some s) =
        if s ∈ insert y Z₂ then 1 else 0 := by
      intro s _
      simp only [G₁, twistStep_rank, twistStep_distCount, hsome_mem]
      by_cases hsy : s = y
      · rw [hsy]
        simp [hhyZ, kummerInertia, LocalInertia.distCount]
      · by_cases hsZ : s ∈ Z₂
        · simp [hsy, hsZ, kummerInertia, LocalInertia.oppCount]
        · simp [hsy, hsZ, kummerInertia, LocalInertia.distCount]
    rw [Finset.sum_congr rfl hterm, ← Finset.card_filter]
    have hfilt : P.filter (fun s => s ∈ insert y Z₂) = insert y Z₂ := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_insert, and_iff_right_iff_imp]
      rintro (rfl | hsZ)
      · exact Finset.mem_insert_self s B
      · exact Finset.mem_insert_of_mem (hZ₂sub hsZ)
    rw [hfilt, Finset.card_insert_of_notMem hhyZ]
  have hinf : G₁.distCount none = if Even Z₂.card then 1 else 0 := by
    simp only [G₁, twistStep_distCount, hnone_mem]
    by_cases hodd : Odd Z₂.card
    · have hnot : ¬ Even Z₂.card := Nat.not_even_iff_odd.mpr hodd
      simp [hodd, hnot, kummerInertia, LocalInertia.oppCount]
    · have heven : Even Z₂.card := Nat.not_odd_iff_even.mp hodd
      simp [hodd, heven, kummerInertia, LocalInertia.distCount]
  have hReq : rankFun P G₁ = Z₂.card + 1 - (if Even Z₂.card then 1 else 0) := by
    unfold rankFun
    rw [hfin_sum, hinf]
  have hpos : 1 ≤ Z₂.card := Finset.card_pos.mpr hZ₂ne
  have hge2 : 2 ≤ rankFun P G₁ := by
    rw [hReq]
    by_cases heven : Even Z₂.card
    · rcases heven with ⟨m, hm⟩
      simp only [show Even Z₂.card from ⟨m, hm⟩, ↓reduceIte]
      omega
    · simp only [heven, ↓reduceIte]
      omega
  have hnonneg : G₁.distCount none ≤ ∑ s ∈ P, (G₁.rank - G₁.distCount (some s)) := by
    rw [hfin_sum, hinf]
    split_ifs <;> omega
  have hpad : ∀ p : Option α, G₁.rank + G₁.oppCount p ≤ rankFun P G₁ + G₁.distCount p := by
    intro p
    have hopp : G₁.oppCount p ≤ 1 := G₁.oppCount_le_rank p
    change 1 + G₁.oppCount p ≤ rankFun P G₁ + G₁.distCount p
    omega
  exact ⟨hReq, hge2, ⟨hnonneg, by change 1 ≤ rankFun P G₁; omega, hpad⟩⟩

/-- Inductive invariant propagated by the middle-convolution sequence for `j ≥ 1`. -/
structure NecklaceStepInvariant {α : Type*} (P : Finset α) (F : LocalInertia α) (j : ℕ) :
    Prop where
  /-- Strict rank increase `R(F_j) = r_{j-1} < r_j`. -/
  rankFun_lt : rankFun P F < F.rank
  /-- Exactness of the natural-number rank functional `R(F_j)`. -/
  rankFunInt_eq : rankFunInt P F = (rankFun P F : ℤ)
  /-- Uniform block gap `N_p(F_j) + Δ_j ≤ P_p(F_j)` at every point `p`. -/
  gap_ge : ∀ p : Option α, F.oppCount p + (F.rank - rankFun P F) ≤ F.distCount p
  /-- Linear lower bound `j + 1 ≤ r_j`. -/
  rank_ge : j + 1 ≤ F.rank
  /-- Exponential upper bound `r_j ≤ |P|^j`. -/
  rank_le : F.rank ≤ P.card ^ j

/-- Inductively constructed local inertia record `F_j` together with its invariant (for `j ≥ 1`). -/
def necklaceInertiaState {α : Type*} [DecidableEq α]
    (B : Finset α) (y : α) (hy : y ∉ B)
    {k : ℕ} (Z : Fin k → Finset α) (hZ : ∀ i, (Z i).Nonempty ∧ Z i ⊆ B) :
    (j : ℕ) → j + 2 ≤ k →
      { F : LocalInertia α //
        (j = 0 → F = kummerInertia y) ∧
        (1 ≤ j → NecklaceStepInvariant (insert y B) F j) }
  | 0, _ =>
    ⟨kummerInertia y, fun _ => rfl, fun h => absurd h (by omega)⟩
  | 1, hj => by
    have hfirst := mcStep_first_rank B y hy (Z ⟨1, by omega⟩) (hZ ⟨1, by omega⟩).1
      (hZ ⟨1, by omega⟩).2
    let G₁ := twistStep (switchSet (Z ⟨1, by omega⟩)) (kummerInertia y)
    let F₁ := mcStep (insert y B) G₁ hfirst.2.2
    have hRF₁ : rankFun (insert y B) F₁ = 1 :=
      mcStep_rankFun_eq (insert y B) G₁ hfirst.2.2
    refine ⟨F₁, fun h => absurd h (by omega), fun _ => ?_⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [hRF₁]; change 1 < rankFun (insert y B) G₁; exact hfirst.2.1
    · rw [hRF₁]; exact mcStep_rankFunInt_eq (insert y B) G₁ hfirst.2.2
    · intro p
      rw [hRF₁]
      simpa [F₁, G₁, mcStep_rank, twistStep_rank, kummerInertia] using
        mcStep_gap_ge (insert y B) G₁ hfirst.2.2 p
    · change 2 ≤ rankFun (insert y B) G₁; exact hfirst.2.1
    · calc F₁.rank = rankFun (insert y B) G₁ := rfl
        _ ≤ (insert y B).card * G₁.rank := mcStep_rank_upper (insert y B) G₁
        _ = (insert y B).card ^ 1 := by simp [G₁, twistStep_rank, kummerInertia]
  | j + 2, hj => by
    let prev := necklaceInertiaState B y hy Z hZ (j + 1) (by omega)
    have hinv := prev.property.2 (by omega)
    have hZcur := hZ ⟨j + 2, by omega⟩
    let M := switchSet (Z ⟨j + 2, by omega⟩)
    have hMsub : M ⊆ insert none ((insert y B).image some) :=
      switchSet_subset (Finset.Subset.trans hZcur.2 (Finset.subset_insert y B))
    have hMcard : 2 ≤ M.card := switchSet_card_ge_two hZcur.1
    have htw := twist_rank_increase (insert y B) M hMsub hMcard prev.val
      (rankFun (insert y B) prev.val) hinv.rankFun_lt hinv.rankFunInt_eq hinv.gap_ge
    let G := twistStep M prev.val
    let F := mcStep (insert y B) G htw.2.2
    have hRF : rankFun (insert y B) F = prev.val.rank :=
      mcStep_rankFun_eq (insert y B) G htw.2.2
    refine ⟨F, fun h => absurd h (by omega), fun _ => ?_⟩
    have hΔpos : 1 ≤ prev.val.rank - rankFun (insert y B) prev.val := by
      have := hinv.rankFun_lt; omega
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [hRF]; change prev.val.rank < rankFun (insert y B) G
      have h2 : prev.val.rank + (prev.val.rank - rankFun (insert y B) prev.val) ≤
          rankFun (insert y B) G := htw.2.1
      omega
    · rw [hRF]; exact mcStep_rankFunInt_eq (insert y B) G htw.2.2
    · intro p
      rw [hRF]
      simpa [F, G, mcStep_rank, twistStep_rank] using mcStep_gap_ge (insert y B) G htw.2.2 p
    · change j + 3 ≤ rankFun (insert y B) G
      have h1 := hinv.rank_ge
      have h2 : prev.val.rank + (prev.val.rank - rankFun (insert y B) prev.val) ≤
          rankFun (insert y B) G := htw.2.1
      omega
    · calc F.rank = rankFun (insert y B) G := rfl
        _ ≤ (insert y B).card * G.rank := mcStep_rank_upper (insert y B) G
        _ = (insert y B).card * prev.val.rank := rfl
        _ ≤ (insert y B).card * (insert y B).card ^ (j + 1) :=
            Nat.mul_le_mul_left _ hinv.rank_le
        _ = (insert y B).card ^ (j + 2) := (pow_succ' _ _).symm

/-- Local inertia data `F_j` along the necklace middle-convolution path. -/
def necklaceInertia {α : Type*} [DecidableEq α]
    (B : Finset α) (y : α) (hy : y ∉ B)
    {k : ℕ} (Z : Fin k → Finset α) (hZ : ∀ i, (Z i).Nonempty ∧ Z i ⊆ B)
    (j : ℕ) (hj : j + 2 ≤ k) : LocalInertia α :=
  (necklaceInertiaState B y hy Z hZ j hj).val

/-- Combinatorially determined rank `r_j = rank(F_j)` along the middle-convolution path. -/
def necklaceRank {α : Type*} [DecidableEq α]
    (B : Finset α) (y : α) (hy : y ∉ B)
    {k : ℕ} (Z : Fin k → Finset α) (hZ : ∀ i, (Z i).Nonempty ∧ Z i ⊆ B)
    (j : ℕ) (hj : j + 2 ≤ k) : ℕ :=
  (necklaceInertia B y hy Z hZ j hj).rank

lemma necklaceRank_zero {α : Type*} [DecidableEq α]
    (B : Finset α) (y : α) (hy : y ∉ B)
    {k : ℕ} (hk : 2 ≤ k) (Z : Fin k → Finset α) (hZ : ∀ i, (Z i).Nonempty ∧ Z i ⊆ B) :
    necklaceRank B y hy Z hZ 0 hk = 1 := by
  rfl

lemma necklaceRank_one {α : Type*} [DecidableEq α]
    (B : Finset α) (y : α) (hy : y ∉ B)
    {k : ℕ} (hk : 3 ≤ k) (Z : Fin k → Finset α) (hZ : ∀ i, (Z i).Nonempty ∧ Z i ⊆ B) :
    necklaceRank B y hy Z hZ 1 hk =
      (Z ⟨1, by omega⟩).card + 1 - (if Even (Z ⟨1, by omega⟩).card then 1 else 0) :=
  (mcStep_first_rank B y hy (Z ⟨1, by omega⟩) (hZ ⟨1, by omega⟩).1 (hZ ⟨1, by omega⟩).2).1

/-- Main combinatorial rank induction :
for every `0 ≤ j ≤ k - 2`, `j + 1 ≤ r_j ≤ (|B| + 1)^j`. -/
theorem necklace_rank_induction {α : Type*} [DecidableEq α]
    (B : Finset α) (y : α) (hy : y ∉ B)
    {k : ℕ} (Z : Fin k → Finset α) (hZ : ∀ i, (Z i).Nonempty ∧ Z i ⊆ B)
    (j : ℕ) (hj : j + 2 ≤ k) :
    j + 1 ≤ necklaceRank B y hy Z hZ j hj ∧
      necklaceRank B y hy Z hZ j hj ≤ (B.card + 1) ^ j := by
  cases j with
  | zero =>
    simp [necklaceRank_zero]
  | succ j =>
    have hinv := (necklaceInertiaState B y hy Z hZ (j + 1) hj).property.2 (by omega)
    have hcard : (insert y B).card = B.card + 1 := Finset.card_insert_of_notMem hy
    exact ⟨hinv.rank_ge, by simpa [necklaceRank, necklaceInertia, hcard] using hinv.rank_le⟩

/-- Every stage `j ≥ 1` has rank at least `2`, which together with geometric irreducibility
rules out a geometrically trivial quotient after a rank-one twist. -/
theorem necklaceRank_ge_two {α : Type*} [DecidableEq α]
    (B : Finset α) (y : α) (hy : y ∉ B)
    {k : ℕ} (Z : Fin k → Finset α) (hZ : ∀ i, (Z i).Nonempty ∧ Z i ⊆ B)
    {j : ℕ} (hj1 : 1 ≤ j) (hj : j + 2 ≤ k) :
    2 ≤ necklaceRank B y hy Z hZ j hj := by
  have h := (necklace_rank_induction B y hy Z hZ j hj).1
  omega

end RankInduction

/-!
## Part 3: Abstract Curve-Sum to `thm:neck` Assembly
-/

section SheafAssembly

/-- Arithmetic sheaf-trace realization for a fixed regular cut point `y ∉ B` and mask tuple `Z`
.

Captures only the étale-cohomology outputs of Katz's `MC_χ` trace comparison, Deligne's
Weil II purity/weight bounds, and `lem:curve`, parameterized by the combinatorially computed
ranks `necklaceRank` from Part 2. -/
structure NecklaceSheafTrace {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (B : Finset K) {k : ℕ} (hk : 2 ≤ k) (Z : Fin k → Finset K) (y : K)
    (hy : y ∉ B) (hZ : ∀ i, (Z i).Nonempty ∧ Z i ⊆ B) where
  /-- Normalized trace function `h_j` for `0 ≤ j ≤ k - 2`, extended by `0` on `Σ = insert y B`. -/
  traceFn : (j : ℕ) → j + 2 ≤ k → K → ℝ
  /-- `h_j` vanishes on `Σ = insert y B`. -/
  traceFn_zero_on_sigma :
    ∀ (j : ℕ) (hj : j + 2 ≤ k) (x : K), x ∈ insert y B → traceFn j hj x = 0
  /-- Base trace function `h_0(x) = χ(x - y)` on `K \ Σ`. -/
  traceFn_zero_off_sigma :
    ∀ (x : K), x ∉ insert y B → traceFn 0 hk x = (quadraticChar K (x - y) : ℝ)
  /-- Regular-point trace comparison : for `x ∉ Σ`,
 `|T D_{j+1} h_j(x) - h_{j+1}(x)| ≤ (|B| + 3) r_j / √q`. -/
  regular_step_bound :
    ∀ (j : ℕ) (hj : j + 3 ≤ k) (x : K), x ∉ insert y B →
      |convOp (fun t => mask (Z ⟨j + 1, by omega⟩) t * traceFn j (by omega) t) x -
          traceFn (j + 1) hj x| ≤
        ((B.card + 3 : ℝ) * (necklaceRank B y hy Z hZ j (by omega) : ℝ)) /
          Real.sqrt (Fintype.card K : ℝ)
  /-- Collision-point `lem:curve` bound : for `x ∈ Σ`,
 `|T D_{j+1} h_j(x)| ≤ |B| r_j`. -/
  collision_step_bound :
    ∀ (j : ℕ) (hj : j + 3 ≤ k) (x : K), x ∈ insert y B →
      |convOp (fun t => mask (Z ⟨j + 1, by omega⟩) t * traceFn j (by omega) t) x| ≤
        (B.card : ℝ) * (necklaceRank B y hy Z hZ j (by omega) : ℝ)
  /-- Closing-step `lem:curve` bound :
 `|∑_x D_{k-1}(x) χ(y - x) h_{k-2}(x)| ≤ |B| r_{k-2} √q`. -/
  closing_sum_bound :
    |∑ x : K, mask (Z ⟨k - 1, by omega⟩) x * (quadraticChar K (y - x) : ℝ) *
        traceFn (k - 2) (by omega) x| ≤
      (B.card : ℝ) * (necklaceRank B y hy Z hZ (k - 2) (by omega) : ℝ) *
        Real.sqrt (Fintype.card K : ℝ)

/-- Propositional sheaf-trace hypothesis at a regular cut point `y ∉ B`. -/
structure NecklaceSheafData (K : Type*) [Field K] [Fintype K] [DecidableEq K]
    (B : Finset K) (y : K) : Prop where
  /-- Existence of a sheaf-trace realization for every nonempty mask tuple `Z` in `B`. -/
  exists_trace :
    ∀ (hy : y ∉ B) {k : ℕ} (hk : 2 ≤ k) (Z : Fin k → Finset K)
      (hZ : ∀ i, (Z i).Nonempty ∧ Z i ⊆ B),
      Nonempty (NecklaceSheafTrace B hk Z y hy hZ)

private lemma geom_sum_le_pow {m : ℕ} (hm : 2 ≤ m) (n : ℕ) :
    ∑ i : Fin n, (m : ℝ) ^ i.val ≤ (m : ℝ) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    have hmR : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have hpow : (0 : ℝ) ≤ (m : ℝ) ^ n := by positivity
    calc (∑ i : Fin n, (m : ℝ) ^ i.val) + (m : ℝ) ^ n
        ≤ (m : ℝ) ^ n + (m : ℝ) ^ n := by linarith
      _ = 2 * (m : ℝ) ^ n := by ring
      _ ≤ (m : ℝ) * (m : ℝ) ^ n := mul_le_mul_of_nonneg_right hmR hpow
      _ = (m : ℝ) ^ (n + 1) := by rw [pow_succ']

/-- One-step `ℓ²` trace discrepancy bound (, ):
`‖T D_{j+1} h_j - h_{j+1}‖₂ ≤ (a² + a + 3) r_j`. -/
theorem l2Norm_step_discrepancy_le {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    {a k : ℕ} (hk : 2 ≤ k) (B : Finset K) (hB : B.card ≤ a)
    (Z : Fin k → Finset K) (y : K) (hy : y ∉ B)
    (hZ : ∀ i, (Z i).Nonempty ∧ Z i ⊆ B)
    (S : NecklaceSheafTrace B hk Z y hy hZ)
    (j : ℕ) (hj : j + 3 ≤ k) :
    l2Norm (fun x =>
      convOp (fun t => mask (Z ⟨j + 1, by omega⟩) t * S.traceFn j (by omega) t) x -
        S.traceFn (j + 1) hj x) ≤
      ((a : ℝ) ^ 2 + (a : ℝ) + 3) * (necklaceRank B y hy Z hZ j (by omega) : ℝ) := by
  set P : Finset K := insert y B
  set r : ℝ := (necklaceRank B y hy Z hZ j (by omega) : ℝ)
  set f : K → ℝ := fun x =>
    convOp (fun t => mask (Z ⟨j + 1, by omega⟩) t * S.traceFn j (by omega) t) x -
      S.traceFn (j + 1) hj x
  have hqpos : (0 : ℝ) < (Fintype.card K : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hrnonneg : 0 ≤ r := Nat.cast_nonneg _
  have hBa : (B.card : ℝ) ≤ (a : ℝ) := by exact_mod_cast hB
  have hPcard : (P.card : ℝ) ≤ (a : ℝ) + 1 := by
    have : P.card = B.card + 1 := Finset.card_insert_of_notMem hy
    rw [this, Nat.cast_add, Nat.cast_one]
    linarith
  have hsplit : ∑ x : K, (f x) ^ 2 =
      (∑ x ∈ P, (f x) ^ 2) + ∑ x ∈ univ \ P, (f x) ^ 2 := by
    rw [← Finset.sum_union disjoint_sdiff_self_right, Finset.union_sdiff_of_subset (subset_univ P)]
  have hcol : ∑ x ∈ P, (f x) ^ 2 ≤ ((a : ℝ) + 1) * ((a : ℝ) * r) ^ 2 := by
    calc ∑ x ∈ P, (f x) ^ 2
        ≤ ∑ _x ∈ P, ((a : ℝ) * r) ^ 2 := by
          refine Finset.sum_le_sum fun x hx => ?_
          have hfx : f x =
              convOp (fun t => mask (Z ⟨j + 1, by omega⟩) t * S.traceFn j (by omega) t) x := by
            simp [f, S.traceFn_zero_on_sigma (j + 1) hj x hx]
          rw [hfx, ← sq_abs]
          have hbd := le_trans (S.collision_step_bound j hj x hx)
            (mul_le_mul_of_nonneg_right hBa hrnonneg)
          exact pow_le_pow_left₀ (abs_nonneg _) hbd 2
      _ = (P.card : ℝ) * ((a : ℝ) * r) ^ 2 := by simp
      _ ≤ ((a : ℝ) + 1) * ((a : ℝ) * r) ^ 2 :=
          mul_le_mul_of_nonneg_right hPcard (sq_nonneg _)
  have hreg : ∑ x ∈ univ \ P, (f x) ^ 2 ≤ (((a : ℝ) + 3) * r) ^ 2 := by
    have hcard_le : ((univ \ P).card : ℝ) ≤ (Fintype.card K : ℝ) := by
      exact_mod_cast Finset.card_le_univ (univ \ P)
    calc ∑ x ∈ univ \ P, (f x) ^ 2
        ≤ ∑ _x ∈ univ \ P, ((((a : ℝ) + 3) * r) / Real.sqrt (Fintype.card K : ℝ)) ^ 2 := by
          refine Finset.sum_le_sum fun x hx => ?_
          have hxnot : x ∉ P := (Finset.mem_sdiff.mp hx).2
          rw [← sq_abs]
          have hbd1 := S.regular_step_bound j hj x hxnot
          have hbd2 : ((B.card + 3 : ℝ) * r) / Real.sqrt (Fintype.card K : ℝ) ≤
              (((a : ℝ) + 3) * r) / Real.sqrt (Fintype.card K : ℝ) := by
            refine div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _)
            exact mul_le_mul_of_nonneg_right (by linarith) hrnonneg
          exact pow_le_pow_left₀ (abs_nonneg _) (le_trans hbd1 hbd2) 2
      _ = ((univ \ P).card : ℝ) *
            ((((a : ℝ) + 3) * r) ^ 2 / (Fintype.card K : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul, div_pow, Real.sq_sqrt (le_of_lt hqpos)]
      _ ≤ (Fintype.card K : ℝ) *
            ((((a : ℝ) + 3) * r) ^ 2 / (Fintype.card K : ℝ)) :=
          mul_le_mul_of_nonneg_right hcard_le (div_nonneg (sq_nonneg _) (le_of_lt hqpos))
      _ = (((a : ℝ) + 3) * r) ^ 2 := mul_div_cancel₀ _ (ne_of_gt hqpos)
  have hsq : ∑ x : K, (f x) ^ 2 ≤ (((a : ℝ) ^ 2 + (a : ℝ) + 3) * r) ^ 2 := by
    rw [hsplit]
    have ha0 : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg a
    have hpoly : ((a : ℝ) + 1) * (a : ℝ) ^ 2 + ((a : ℝ) + 3) ^ 2 ≤
        ((a : ℝ) ^ 2 + (a : ℝ) + 3) ^ 2 := by
      nlinarith [sq_nonneg ((a : ℝ) ^ 2), sq_nonneg (a : ℝ)]
    have hcomb : ((a : ℝ) + 1) * ((a : ℝ) * r) ^ 2 + (((a : ℝ) + 3) * r) ^ 2 =
        (((a : ℝ) + 1) * (a : ℝ) ^ 2 + ((a : ℝ) + 3) ^ 2) * r ^ 2 := by ring
    have hrhs : (((a : ℝ) ^ 2 + (a : ℝ) + 3) * r) ^ 2 =
        ((a : ℝ) ^ 2 + (a : ℝ) + 3) ^ 2 * r ^ 2 := by ring
    linarith [mul_le_mul_of_nonneg_right hpoly (sq_nonneg r)]
  have hnonneg : 0 ≤ ((a : ℝ) ^ 2 + (a : ℝ) + 3) * r := by positivity
  unfold l2Norm
  calc Real.sqrt (∑ x : K, (f x) ^ 2)
      ≤ Real.sqrt ((((a : ℝ) ^ 2 + (a : ℝ) + 3) * r) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = ((a : ℝ) ^ 2 + (a : ℝ) + 3) * r := Real.sqrt_sq hnonneg

/-- Base `ℓ²` discrepancy : `‖v_0 - h_0‖₂ ≤ √|B| ≤ a`. -/
lemma l2Norm_pathVec_sub_traceFn_zero_le {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    {a k : ℕ} (hk : 2 ≤ k) (B : Finset K) (hB : B.card ≤ a)
    (Z : Fin k → Finset K) (y : K) (hy : y ∉ B)
    (hZ : ∀ i, (Z i).Nonempty ∧ Z i ⊆ B)
    (S : NecklaceSheafTrace B hk Z y hy hZ) :
    l2Norm (fun x => pathVec Z y 0 hk x - S.traceFn 0 hk x) ≤ (a : ℝ) := by
  have hsum_le : ∑ x : K, (pathVec Z y 0 hk x - S.traceFn 0 hk x) ^ 2 ≤ (a : ℝ) ^ 2 := by
    have hsplit : ∑ x : K, (pathVec Z y 0 hk x - S.traceFn 0 hk x) ^ 2 =
        ∑ x ∈ B, (pathVec Z y 0 hk x - S.traceFn 0 hk x) ^ 2 := by
      refine (Finset.sum_subset (subset_univ B) ?_).symm
      intro x _ hxB
      by_cases hxy : x = y
      · subst hxy
        simp [pathVec, S.traceFn_zero_on_sigma 0 hk x (Finset.mem_insert_self x B)]
      · have hxnot : x ∉ insert y B := by simp [hxy, hxB]
        simp [pathVec, S.traceFn_zero_off_sigma x hxnot]
    rw [hsplit]
    calc ∑ x ∈ B, (pathVec Z y 0 hk x - S.traceFn 0 hk x) ^ 2
        ≤ ∑ _x ∈ B, (1 : ℝ) := by
          refine Finset.sum_le_sum fun x hx => ?_
          rw [S.traceFn_zero_on_sigma 0 hk x (Finset.mem_insert_of_mem hx), sub_zero]
          exact quadraticChar_sq_le_one (x - y)
      _ = (B.card : ℝ) := by simp
      _ ≤ (a : ℝ) := by exact_mod_cast hB
      _ ≤ (a : ℝ) ^ 2 := by
          have ha : a ≤ a ^ 2 := by nlinarith
          exact_mod_cast ha
  unfold l2Norm
  calc Real.sqrt (∑ x : K, (pathVec Z y 0 hk x - S.traceFn 0 hk x) ^ 2)
      ≤ Real.sqrt ((a : ℝ) ^ 2) := Real.sqrt_le_sqrt hsum_le
    _ = (a : ℝ) := Real.sqrt_sq (Nat.cast_nonneg a)

/-- Telescoping `ℓ²` discrepancy bound :
`‖v_j - h_j‖₂ ≤ a + (a² + a + 3) ∑_{i < j} (a + 1)^i`. -/
lemma l2Norm_pathVec_sub_traceFn_le {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (hq : Fintype.card K % 4 = 1) {a k : ℕ} (hk : 2 ≤ k)
    (B : Finset K) (hB : B.card ≤ a)
    (Z : Fin k → Finset K) (y : K) (hy : y ∉ B)
    (hZ : ∀ i, (Z i).Nonempty ∧ Z i ⊆ B)
    (S : NecklaceSheafTrace B hk Z y hy hZ)
    (j : ℕ) (hj : j + 2 ≤ k) :
    l2Norm (fun x => pathVec Z y j hj x - S.traceFn j hj x) ≤
      (a : ℝ) + ((a : ℝ) ^ 2 + (a : ℝ) + 3) * ∑ i : Fin j, ((a + 1 : ℝ) ^ i.val) := by
  induction j with
  | zero =>
    simpa using l2Norm_pathVec_sub_traceFn_zero_le hk B hB Z y hy hZ S
  | succ j ih =>
    let u : K → ℝ := fun x =>
      convOp (fun t => mask (Z ⟨j + 1, by omega⟩) t *
        (pathVec Z y j (by omega) t - S.traceFn j (by omega) t)) x
    let w : K → ℝ := fun x =>
      convOp (fun t => mask (Z ⟨j + 1, by omega⟩) t * S.traceFn j (by omega) t) x -
        S.traceFn (j + 1) hj x
    have hdecomp : (fun x => pathVec Z y (j + 1) hj x - S.traceFn (j + 1) hj x) =
        fun x => u x + w x := by
      funext x
      have hsub := convOp_sub
        (fun t => mask (Z ⟨j + 1, by omega⟩) t * pathVec Z y j (by omega) t)
        (fun t => mask (Z ⟨j + 1, by omega⟩) t * S.traceFn j (by omega) t) x
      have hfun : (fun t => mask (Z ⟨j + 1, by omega⟩) t * pathVec Z y j (by omega) t -
            mask (Z ⟨j + 1, by omega⟩) t * S.traceFn j (by omega) t) =
          fun t => mask (Z ⟨j + 1, by omega⟩) t *
            (pathVec Z y j (by omega) t - S.traceFn j (by omega) t) := by
        funext t; ring
      rw [hfun] at hsub
      change convOp (fun t => mask (Z ⟨j + 1, by omega⟩) t * pathVec Z y j (by omega) t) x -
          S.traceFn (j + 1) hj x = u x + w x
      dsimp only [u, w]
      linarith
    have hu : l2Norm u ≤
        l2Norm (fun t => pathVec Z y j (by omega) t - S.traceFn j (by omega) t) := by
      refine le_trans (l2Norm_convOp_le hq _) ?_
      exact l2Norm_mask_mul_le (Z ⟨j + 1, by omega⟩)
        (fun t => pathVec Z y j (by omega) t - S.traceFn j (by omega) t)
    have hw : l2Norm w ≤
        ((a : ℝ) ^ 2 + (a : ℝ) + 3) * (necklaceRank B y hy Z hZ j (by omega) : ℝ) :=
      l2Norm_step_discrepancy_le hk B hB Z y hy hZ S j hj
    have hr : (necklaceRank B y hy Z hZ j (by omega) : ℝ) ≤ (a + 1 : ℝ) ^ j := by
      have h1 := (necklace_rank_induction B y hy Z hZ j (by omega)).2
      have h2 : (B.card + 1) ^ j ≤ (a + 1) ^ j := Nat.pow_le_pow_left (by omega) j
      exact_mod_cast le_trans h1 h2
    have hconst : (0 : ℝ) ≤ (a : ℝ) ^ 2 + (a : ℝ) + 3 := by positivity
    rw [hdecomp, Fin.sum_univ_castSucc]
    calc l2Norm (fun x => u x + w x)
        ≤ l2Norm u + l2Norm w := l2Norm_add_le u w
      _ ≤ ((a : ℝ) + ((a : ℝ) ^ 2 + (a : ℝ) + 3) * ∑ i : Fin j, (a + 1 : ℝ) ^ i.val) +
            ((a : ℝ) ^ 2 + (a : ℝ) + 3) * (a + 1 : ℝ) ^ j :=
          add_le_add (le_trans hu (ih (by omega)))
            (le_trans hw (mul_le_mul_of_nonneg_left hr hconst))
      _ = (a : ℝ) + ((a : ℝ) ^ 2 + (a : ℝ) + 3) *
            ((∑ i : Fin j, (a + 1 : ℝ) ^ i.val) + (a + 1 : ℝ) ^ j) := by ring

/-- Regular cut-point bound :
for `y ∉ B`, `|I_y| ≤ (a² + 3a + 3) (a + 1)^{k-2} √q`. -/
theorem abs_pathClosingSum_regular_le {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (hq : Fintype.card K % 4 = 1) {a k : ℕ} (hk : 2 ≤ k)
    (B : Finset K) (hB : B.card ≤ a)
    (Z : Fin k → Finset K) (y : K) (hy : y ∉ B)
    (hZ : ∀ i, (Z i).Nonempty ∧ Z i ⊆ B)
    (S : NecklaceSheafTrace B hk Z y hy hZ) :
    |pathClosingSum hk Z y| ≤
      ((a : ℝ) ^ 2 + 3 * (a : ℝ) + 3) * ((a + 1 : ℝ) ^ (k - 2)) *
        Real.sqrt (Fintype.card K : ℝ) := by
  have hBpos : 1 ≤ B.card := Finset.card_pos.mpr ((hZ ⟨0, by omega⟩).1.mono (hZ ⟨0, by omega⟩).2)
  have ha1 : 2 ≤ a + 1 := by omega
  have hgeom : ∑ i : Fin (k - 2), ((a + 1 : ℝ) ^ i.val) ≤ (a + 1 : ℝ) ^ (k - 2) := by
    simpa [Nat.cast_add, Nat.cast_one] using geom_sum_le_pow ha1 (k - 2)
  have hpow1 : (1 : ℝ) ≤ (a + 1 : ℝ) ^ (k - 2) :=
    one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) a] : (1 : ℝ) ≤ (a : ℝ) + 1)
  have hdiff_l2 :
      l2Norm (fun x => pathVec Z y (k - 2) (by omega) x - S.traceFn (k - 2) (by omega) x) ≤
      ((a : ℝ) ^ 2 + 2 * (a : ℝ) + 3) * (a + 1 : ℝ) ^ (k - 2) := by
    have h1 := l2Norm_pathVec_sub_traceFn_le hq hk B hB Z y hy hZ S (k - 2) (by omega)
    have hconst : (0 : ℝ) ≤ (a : ℝ) ^ 2 + (a : ℝ) + 3 := by positivity
    have h2 : (a : ℝ) ≤ (a : ℝ) * (a + 1 : ℝ) ^ (k - 2) := by
      nlinarith [Nat.cast_nonneg (α := ℝ) a]
    have hmul : ((a : ℝ) ^ 2 + (a : ℝ) + 3) * ∑ i : Fin (k - 2), (a + 1 : ℝ) ^ i.val ≤
        ((a : ℝ) ^ 2 + (a : ℝ) + 3) * (a + 1 : ℝ) ^ (k - 2) :=
      mul_le_mul_of_nonneg_left hgeom hconst
    calc l2Norm (fun x => pathVec Z y (k - 2) (by omega) x - S.traceFn (k - 2) (by omega) x)
        ≤ (a : ℝ) + ((a : ℝ) ^ 2 + (a : ℝ) + 3) * (a + 1 : ℝ) ^ (k - 2) := by linarith
      _ ≤ (a : ℝ) * (a + 1 : ℝ) ^ (k - 2) +
            ((a : ℝ) ^ 2 + (a : ℝ) + 3) * (a + 1 : ℝ) ^ (k - 2) := by linarith
      _ = ((a : ℝ) ^ 2 + 2 * (a : ℝ) + 3) * (a + 1 : ℝ) ^ (k - 2) := by ring
  let g : K → ℝ := fun x => mask (Z ⟨k - 1, by omega⟩) x * (quadraticChar K (y - x) : ℝ)
  have hg_l2 : l2Norm g ≤ Real.sqrt (Fintype.card K : ℝ) := by
    refine Real.sqrt_le_sqrt ?_
    calc ∑ x : K, (g x) ^ 2
        ≤ ∑ x : K, (quadraticChar K (y - x) : ℝ) ^ 2 :=
          mask_l2_contraction (Z ⟨k - 1, by omega⟩) (fun x => (quadraticChar K (y - x) : ℝ))
      _ ≤ ∑ _x : K, (1 : ℝ) := Finset.sum_le_sum fun x _ => quadraticChar_sq_le_one (y - x)
      _ = (Fintype.card K : ℝ) := by simp
  have hsplit : pathClosingSum hk Z y =
      (∑ x : K, g x * (pathVec Z y (k - 2) (by omega) x - S.traceFn (k - 2) (by omega) x)) +
        ∑ x : K, g x * S.traceFn (k - 2) (by omega) x := by
    unfold pathClosingSum
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    dsimp only [g]; ring
  have hterm1 :
      |∑ x : K, g x * (pathVec Z y (k - 2) (by omega) x - S.traceFn (k - 2) (by omega) x)| ≤
        ((a : ℝ) ^ 2 + 2 * (a : ℝ) + 3) * (a + 1 : ℝ) ^ (k - 2) *
          Real.sqrt (Fintype.card K : ℝ) := by
    calc |∑ x : K, g x * (pathVec Z y (k - 2) (by omega) x - S.traceFn (k - 2) (by omega) x)|
        ≤ l2Norm g *
            l2Norm (fun x => pathVec Z y (k - 2) (by omega) x - S.traceFn (k - 2) (by omega) x) :=
          abs_sum_mul_le_l2Norm_mul _ _
      _ ≤ Real.sqrt (Fintype.card K : ℝ) *
            (((a : ℝ) ^ 2 + 2 * (a : ℝ) + 3) * (a + 1 : ℝ) ^ (k - 2)) :=
          mul_le_mul hg_l2 hdiff_l2 (l2Norm_nonneg _) (Real.sqrt_nonneg _)
      _ = ((a : ℝ) ^ 2 + 2 * (a : ℝ) + 3) * (a + 1 : ℝ) ^ (k - 2) *
            Real.sqrt (Fintype.card K : ℝ) := by ring
  have hterm2 : |∑ x : K, g x * S.traceFn (k - 2) (by omega) x| ≤
      (a : ℝ) * (a + 1 : ℝ) ^ (k - 2) * Real.sqrt (Fintype.card K : ℝ) := by
    have hBa : (B.card : ℝ) ≤ (a : ℝ) := by exact_mod_cast hB
    have hr : (necklaceRank B y hy Z hZ (k - 2) (by omega) : ℝ) ≤ (a + 1 : ℝ) ^ (k - 2) := by
      have h1 := (necklace_rank_induction B y hy Z hZ (k - 2) (by omega)).2
      have h2 : (B.card + 1) ^ (k - 2) ≤ (a + 1) ^ (k - 2) := Nat.pow_le_pow_left (by omega) _
      exact_mod_cast le_trans h1 h2
    calc |∑ x : K, g x * S.traceFn (k - 2) (by omega) x|
        ≤ (B.card : ℝ) * (necklaceRank B y hy Z hZ (k - 2) (by omega) : ℝ) *
            Real.sqrt (Fintype.card K : ℝ) := S.closing_sum_bound
      _ ≤ (a : ℝ) * (a + 1 : ℝ) ^ (k - 2) * Real.sqrt (Fintype.card K : ℝ) := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
          exact mul_le_mul hBa hr (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  rw [hsplit]
  calc |(∑ x : K, g x * (pathVec Z y (k - 2) (by omega) x - S.traceFn (k - 2) (by omega) x)) +
          ∑ x : K, g x * S.traceFn (k - 2) (by omega) x|
      ≤ |∑ x : K, g x * (pathVec Z y (k - 2) (by omega) x - S.traceFn (k - 2) (by omega) x)| +
          |∑ x : K, g x * S.traceFn (k - 2) (by omega) x| := abs_add_le _ _
    _ ≤ ((a : ℝ) ^ 2 + 2 * (a : ℝ) + 3) * (a + 1 : ℝ) ^ (k - 2) *
            Real.sqrt (Fintype.card K : ℝ) +
          (a : ℝ) * (a + 1 : ℝ) ^ (k - 2) * Real.sqrt (Fintype.card K : ℝ) :=
        add_le_add hterm1 hterm2
    _ = ((a : ℝ) ^ 2 + 3 * (a : ℝ) + 3) * ((a + 1 : ℝ) ^ (k - 2)) *
          Real.sqrt (Fintype.card K : ℝ) := by ring

/-- Explicit-constant necklace inequality for a single finite field `K` and mask tuple `Z`,
combining boundary `ℓ²`-contraction, rank induction, and `NecklaceSheafData`. -/
theorem abs_necklaceSum_le_of_sheaf_data {K : Type*} [Field K] [Fintype K] [DecidableEq K]
    (hq : Fintype.card K % 4 = 1) {a : ℕ} (B : Finset K) (hB : B.card ≤ a)
    {k : ℕ} (hk : 1 ≤ k) (Z : Fin k → Finset K)
    (hZ : ∀ i, (Z i).Nonempty ∧ Z i ⊆ B)
    (hsheaf : ∀ y : K, y ∉ B → NecklaceSheafData K B y) :
    |necklaceSum hk Z| ≤
      ((a : ℝ) ^ 2 + 4 * (a : ℝ) + 3) * ((a + 1 : ℝ) ^ (k - 2)) *
        (Fintype.card K : ℝ) ^ (((k : ℝ) + 1) / 2) := by
  by_cases hk1 : k = 1
  · subst hk1
    rw [necklaceSum_one_eq_zero, abs_zero]
    positivity
  · have hk2 : 2 ≤ k := by omega
    rw [necklaceSum_eq_sum_pathClosingSum hk2 Z]
    have hsplit : ∑ y : K, mask (Z ⟨0, by omega⟩) y * pathClosingSum hk2 Z y =
        (∑ y ∈ B, mask (Z ⟨0, by omega⟩) y * pathClosingSum hk2 Z y) +
          ∑ y ∈ univ \ B, mask (Z ⟨0, by omega⟩) y * pathClosingSum hk2 Z y := by
      rw [← Finset.sum_union disjoint_sdiff_self_right,
        Finset.union_sdiff_of_subset (subset_univ B)]
    rw [hsplit, mul_add]
    have hqnonneg : (0 : ℝ) ≤ (Fintype.card K : ℝ) := Nat.cast_nonneg _
    have hsqrt_ge_one : 1 ≤ Real.sqrt (Fintype.card K : ℝ) := by
      have h1 : (1 : ℝ) ≤ (Fintype.card K : ℝ) := by exact_mod_cast Fintype.card_pos (α := K)
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ ≤ Real.sqrt (Fintype.card K : ℝ) := Real.sqrt_le_sqrt h1
    have hsqrt_pow_k1 : (Real.sqrt (Fintype.card K : ℝ)) ^ (k + 1) =
        (Fintype.card K : ℝ) ^ (((k : ℝ) + 1) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hqnonneg]
      congr 1; push_cast; ring
    have hpow1 : (1 : ℝ) ≤ (a + 1 : ℝ) ^ (k - 2) :=
      one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) a] : (1 : ℝ) ≤ (a : ℝ) + 1)
    have hbdry : |(Real.sqrt (Fintype.card K : ℝ)) ^ (k - 2) *
          ∑ y ∈ B, mask (Z ⟨0, by omega⟩) y * pathClosingSum hk2 Z y| ≤
        (a : ℝ) * ((a + 1 : ℝ) ^ (k - 2)) * (Real.sqrt (Fintype.card K : ℝ)) ^ (k + 1) := by
      have h1 := abs_boundary_sum_le_sqrt_pow hq hk2 B hB Z
      have h2 : (Real.sqrt (Fintype.card K : ℝ)) ^ k ≤
          (Real.sqrt (Fintype.card K : ℝ)) ^ (k + 1) := by
        rw [pow_succ]
        nlinarith [pow_nonneg (Real.sqrt_nonneg (Fintype.card K : ℝ)) k]
      have h3 : (a : ℝ) ≤ (a : ℝ) * (a + 1 : ℝ) ^ (k - 2) := by
        nlinarith [Nat.cast_nonneg (α := ℝ) a]
      calc |(Real.sqrt (Fintype.card K : ℝ)) ^ (k - 2) *
              ∑ y ∈ B, mask (Z ⟨0, by omega⟩) y * pathClosingSum hk2 Z y|
          ≤ (a : ℝ) * (Real.sqrt (Fintype.card K : ℝ)) ^ k := h1
        _ ≤ (a : ℝ) * (Real.sqrt (Fintype.card K : ℝ)) ^ (k + 1) :=
            mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg a)
        _ ≤ (a : ℝ) * ((a + 1 : ℝ) ^ (k - 2)) * (Real.sqrt (Fintype.card K : ℝ)) ^ (k + 1) :=
            mul_le_mul_of_nonneg_right h3 (pow_nonneg (Real.sqrt_nonneg _) _)
    have hreg : |(Real.sqrt (Fintype.card K : ℝ)) ^ (k - 2) *
          ∑ y ∈ univ \ B, mask (Z ⟨0, by omega⟩) y * pathClosingSum hk2 Z y| ≤
        ((a : ℝ) ^ 2 + 3 * (a : ℝ) + 3) * ((a + 1 : ℝ) ^ (k - 2)) *
          (Real.sqrt (Fintype.card K : ℝ)) ^ (k + 1) := by
      rw [abs_mul, abs_of_nonneg (pow_nonneg (Real.sqrt_nonneg _) _)]
      set M : ℝ := ((a : ℝ) ^ 2 + 3 * (a : ℝ) + 3) * ((a + 1 : ℝ) ^ (k - 2)) *
        Real.sqrt (Fintype.card K : ℝ)
      have hsum_reg : |∑ y ∈ univ \ B, mask (Z ⟨0, by omega⟩) y * pathClosingSum hk2 Z y| ≤
          (Fintype.card K : ℝ) * M := by
        have hcard : ((univ \ B).card : ℝ) ≤ (Fintype.card K : ℝ) := by
          exact_mod_cast Finset.card_le_univ (univ \ B)
        calc |∑ y ∈ univ \ B, mask (Z ⟨0, by omega⟩) y * pathClosingSum hk2 Z y|
            ≤ ∑ y ∈ univ \ B, |mask (Z ⟨0, by omega⟩) y * pathClosingSum hk2 Z y| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _y ∈ univ \ B, M := by
              refine Finset.sum_le_sum fun y hy' => ?_
              have hy : y ∉ B := (Finset.mem_sdiff.mp hy').2
              obtain ⟨S⟩ := (hsheaf y hy).exists_trace hy hk2 Z hZ
              rw [abs_mul]
              calc |mask (Z ⟨0, by omega⟩) y| * |pathClosingSum hk2 Z y|
                  ≤ 1 * M :=
                    mul_le_mul (abs_mask_le_one _ _)
                      (abs_pathClosingSum_regular_le hq hk2 B hB Z y hy hZ S)
                      (abs_nonneg _) zero_le_one
                _ = M := one_mul M
          _ = ((univ \ B).card : ℝ) * M := by simp
          _ ≤ (Fintype.card K : ℝ) * M :=
              mul_le_mul_of_nonneg_right hcard (by positivity)
      calc (Real.sqrt (Fintype.card K : ℝ)) ^ (k - 2) *
              |∑ y ∈ univ \ B, mask (Z ⟨0, by omega⟩) y * pathClosingSum hk2 Z y|
          ≤ (Real.sqrt (Fintype.card K : ℝ)) ^ (k - 2) * ((Fintype.card K : ℝ) * M) :=
            mul_le_mul_of_nonneg_left hsum_reg (pow_nonneg (Real.sqrt_nonneg _) _)
        _ = ((a : ℝ) ^ 2 + 3 * (a : ℝ) + 3) * ((a + 1 : ℝ) ^ (k - 2)) *
              ((Real.sqrt (Fintype.card K : ℝ)) ^ (k - 2) *
                (Real.sqrt (Fintype.card K : ℝ)) ^ 2 *
                Real.sqrt (Fintype.card K : ℝ)) := by
            dsimp only [M]; rw [Real.sq_sqrt hqnonneg]; ring
        _ = ((a : ℝ) ^ 2 + 3 * (a : ℝ) + 3) * ((a + 1 : ℝ) ^ (k - 2)) *
              (Real.sqrt (Fintype.card K : ℝ)) ^ (k + 1) := by
            rw [← pow_add, ← pow_succ, show k - 2 + 2 + 1 = k + 1 by omega]
    calc |(Real.sqrt (Fintype.card K : ℝ)) ^ (k - 2) *
            (∑ y ∈ B, mask (Z ⟨0, by omega⟩) y * pathClosingSum hk2 Z y) +
          (Real.sqrt (Fintype.card K : ℝ)) ^ (k - 2) *
            ∑ y ∈ univ \ B, mask (Z ⟨0, by omega⟩) y * pathClosingSum hk2 Z y|
        ≤ |(Real.sqrt (Fintype.card K : ℝ)) ^ (k - 2) *
            ∑ y ∈ B, mask (Z ⟨0, by omega⟩) y * pathClosingSum hk2 Z y| +
          |(Real.sqrt (Fintype.card K : ℝ)) ^ (k - 2) *
            ∑ y ∈ univ \ B, mask (Z ⟨0, by omega⟩) y * pathClosingSum hk2 Z y| :=
          abs_add_le _ _
      _ ≤ (a : ℝ) * ((a + 1 : ℝ) ^ (k - 2)) * (Real.sqrt (Fintype.card K : ℝ)) ^ (k + 1) +
          ((a : ℝ) ^ 2 + 3 * (a : ℝ) + 3) * ((a + 1 : ℝ) ^ (k - 2)) *
            (Real.sqrt (Fintype.card K : ℝ)) ^ (k + 1) := add_le_add hbdry hreg
      _ = ((a : ℝ) ^ 2 + 4 * (a : ℝ) + 3) * ((a + 1 : ℝ) ^ (k - 2)) *
            (Fintype.card K : ℝ) ^ (((k : ℝ) + 1) / 2) := by
          rw [hsqrt_pow_k1]; ring

/-- Abstract assembly of Theorem 2.1 (`thm:neck`, `Paley.necklace_estimate`) from
`NecklaceSheafData`, with explicit constant `C_a = a² + 4a + 3`. -/
theorem necklace_estimate_of_sheaf_bounds
    (hsheaf : ∀ (K : Type) [Field K] [Fintype K] [DecidableEq K],
      Fintype.card K % 4 = 1 →
      ∀ (B : Finset K) (y : K), y ∉ B → NecklaceSheafData K B y) :
    ∀ (a : ℕ), ∃ C : ℝ, 0 < C ∧
      ∀ (K : Type) [Field K] [Fintype K] [DecidableEq K],
        Fintype.card K % 4 = 1 →
      ∀ (B : Finset K), B.card ≤ a →
      ∀ (k : ℕ) (hk : 1 ≤ k) (Z : Fin k → Finset K),
        (∀ i, (Z i).Nonempty ∧ Z i ⊆ B) →
        |∑ x : Fin k → K,
            ∏ i : Fin k,
              (∏ z ∈ Z i, (quadraticChar K (x i - z) : ℝ)) *
                (quadraticChar K
                  (x ⟨(i.val + 1) % k,
                    Nat.mod_lt _ (Nat.lt_of_lt_of_le Nat.zero_lt_one hk)⟩ -
                    x i) : ℝ)| ≤
          C * ((a + 1 : ℝ) ^ (k - 2)) * (Fintype.card K : ℝ) ^ (((k : ℝ) + 1) / 2) := by
  intro a
  refine ⟨(a : ℝ) ^ 2 + 4 * (a : ℝ) + 3, by positivity, ?_⟩
  intro K _ _ _ hq B hB k hk Z hZ
  exact abs_necklaceSum_le_of_sheaf_data hq B hB hk Z hZ (hsheaf K hq B)

end SheafAssembly

end Paley.Arithmetic

end
