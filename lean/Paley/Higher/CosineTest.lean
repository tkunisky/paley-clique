/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.Row13SignedPointwise
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

/-!
# A finite cosine test for stationary forms

Test positivity on the cosine and sine sums of a finite string of vectors.
The frequency integral selects two diagonals of the matrix of the form.
Stationarity makes each diagonal constant.
Increasing the length removes the factor from the endpoints.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Higher.SignedLines

open Paley.FreeProb Rows7To12ModelComparisonsPush
open Paley.Tree
open scoped RealInnerProductSpace

noncomputable section

open Real Finset

def phase (k : ℕ) (θ : ℝ) := cos (k * θ)

theorem phase_cheb (k : ℕ) (θ : ℝ) :
    chebHalf k (2 * cos θ) = phase k θ := by
  rw [chebHalf_eq_eval, mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0),
    Polynomial.Chebyshev.T_real_cos]
  simp [phase]

theorem cos_integral (k : ℤ) :
    (∫ θ in (0 : ℝ)..π, cos (k * θ)) = if k = 0 then π else 0 := by
  by_cases hk : k = 0
  · simp [hk]
  have h : (k : ℝ) ≠ 0 := by exact_mod_cast hk
  rw [intervalIntegral.integral_comp_mul_left Real.cos h, integral_cos, sin_int_mul_pi]
  simp [hk]

theorem double_phase (i j k : ℕ) :
    (∫ θ in (0 : ℝ)..π, phase k θ * cos (i * θ - j * θ)) =
      ((if j = i + k then π else 0) + (if i = j + k then π else 0)) / 2 := by
  let a := (i : ℤ) - j + k
  let b := (i : ℤ) - j - k
  have e (θ : ℝ) : phase k θ * cos (i * θ - j * θ) =
      (cos (a * θ) + cos (b * θ)) / 2 := by
    have ea : (a : ℝ) * θ = i * θ - j * θ + k * θ := by unfold a; push_cast; ring
    have eb : (b : ℝ) * θ = i * θ - j * θ - k * θ := by unfold b; push_cast; ring
    rw [ea, eb, cos_add, cos_sub (i * θ - j * θ), phase]
    ring
  simp_rw [e]
  rw [intervalIntegral.integral_div, intervalIntegral.integral_add, cos_integral, cos_integral]
  · simp only [show a = 0 ↔ j = i + k from by unfold a; omega,
      show b = 0 ↔ i = j + k from by unfold b; omega]
  all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _

theorem diagonal_count (N k : ℕ) (f : ℕ → ℕ → ℝ)
    (h : ∀ i j, f (i + 1) (j + 1) = f i j) :
    (∑ i ∈ range N, ∑ j ∈ range N, if j = i + k then f i j else 0) =
      ((N-k : ℕ) : ℝ) * f 0 k := by
  have he (i : ℕ) : f i (i+k) = f 0 k := by
    induction i with
    | zero => simp
    | succ i ih => rw [Nat.succ_add, h]; exact ih
  simp only [sum_ite_eq', mem_range, he]
  have eq : (range N).filter (fun i => i + k < N) = range (N-k) := by
    ext i; simp only [mem_filter, mem_range]; omega
  rw [← sum_filter, eq, sum_const, card_range, nsmul_eq_mul]

def oscillation (N k : ℕ) (f : ℕ → ℕ → ℝ) (θ : ℝ) :=
  ∑ i ∈ range N, ∑ j ∈ range N, phase k θ * cos (i * θ - j * θ) * f i j

theorem oscillation_integral (N k : ℕ) (f : ℕ → ℕ → ℝ)
    (h : ∀ i j, f (i + 1) (j + 1) = f i j) :
    (∫ θ in (0 : ℝ)..π, oscillation N k f θ) =
      π / 2 * (((N-k : ℕ) : ℝ) * (f 0 k + f k 0)) := by
  have aux (i j : ℕ) :
      (∫ θ in (0 : ℝ)..π, phase k θ * cos (i * θ - j * θ) * f i j) =
        π / 2 * ((if j = i + k then f i j else 0) +
          (if i = j + k then f i j else 0)) := by
    rw [intervalIntegral.integral_mul_const, double_phase]
    split_ifs <;> ring
  unfold oscillation
  rw [intervalIntegral.integral_finsetSum]
  · have he (i : ℕ) :
        (∫ θ in (0 : ℝ)..π, ∑ j ∈ range N, phase k θ * cos (i * θ - j * θ) * f i j) =
          ∑ j ∈ range N, π / 2 * ((if j = i + k then f i j else 0) +
            (if i = j + k then f i j else 0)) := by
      rw [intervalIntegral.integral_finsetSum]
      · exact sum_congr rfl fun j _ => aux i j
      · intro j _
        unfold phase
        exact Continuous.intervalIntegrable (by fun_prop) _ _
    simp_rw [he, ← mul_sum, sum_add_distrib]
    rw [diagonal_count N k f h, sum_comm (f := fun i j => if i = j + k then f i j else 0),
      diagonal_count N k (fun i j => f j i) (fun i j => h j i), mul_add _ (f 0 k)]
  · intro i _
    unfold phase
    exact Continuous.intervalIntegrable (by fun_prop) _ _

/-- The finite strings can all be tested with the same coefficient functions. -/
theorem stationary_test {d : ℕ} (f : Fin d → ℕ → ℕ → ℝ)
    (h : ∀ k i j, f k (i + 1) (j + 1) = f k i j)
    (hp : ∀ N θ, 0 ≤ ∑ k : Fin d, oscillation N k (f k) θ) :
    0 ≤ ∑ k, (f k 0 k + f k k 0) := by
  have he (N : ℕ) (hn : d ≤ N) :
      0 ≤ (N : ℝ) * ∑ k, (f k 0 k + f k k 0) -
        ∑ k : Fin d, (k.val : ℝ) * (f k 0 k + f k k 0) := by
    have hi : 0 ≤ ∫ θ in (0 : ℝ)..π, ∑ k : Fin d, oscillation N k (f k) θ :=
      intervalIntegral.integral_nonneg_of_forall pi_pos.le (hp N)
    rw [intervalIntegral.integral_finsetSum] at hi
    · have hs (k : Fin d) := oscillation_integral N k (f k) (h k)
      simp_rw [hs] at hi
      rw [← mul_sum] at hi
      have hh := nonneg_of_mul_nonneg_right hi (by positivity)
      rw [mul_sum, ← sum_sub_distrib]
      refine hh.trans_eq (sum_congr rfl fun k _ => ?_)
      rw [Nat.cast_sub (by omega), sub_mul]
    · intro k _
      unfold oscillation phase
      exact Continuous.intervalIntegrable (by fun_prop) _ _
  by_contra! hn
  let c := ∑ k : Fin d, (k.val : ℝ) * (f k 0 k + f k k 0)
  obtain ⟨m, hm⟩ := exists_nat_gt (c / ∑ k, (f k 0 k + f k k 0))
  have ht := (div_lt_iff_of_neg hn).mp
    (hm.trans_le (show (m : ℝ) ≤ ↑(m+d) from by exact_mod_cast Nat.le_add_right _ _))
  exact (sub_nonneg.mp (he (m+d) (by omega))).not_gt ht

section Bilinear

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

def combo (z : ℕ → E) (N : ℕ) (a : ℕ → ℝ) := ∑ i ∈ range N, a i • z i

theorem combo_eval (B : LinearMap.BilinForm ℝ E) (z : ℕ → E) (N : ℕ) (a : ℕ → ℝ) :
    B (combo z N a) (combo z N a) =
      ∑ i ∈ range N, ∑ j ∈ range N, a i * a j * B (z i) (z j) := by
  simp only [combo, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
    mul_sum, mul_assoc]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem combo_phase (B : LinearMap.BilinForm ℝ E) (z : ℕ → E) (N k : ℕ) (θ : ℝ) :
    let v := combo z N (fun i => cos (i * θ))
    let w := combo z N (fun i => sin (i * θ))
    oscillation N k (fun i j => B (z i) (z j)) θ =
      phase k θ * B v v + phase k θ * B w w := by
  dsimp only
  rw [combo_eval, combo_eval]
  simp only [oscillation, cos_sub, mul_add, add_mul, sum_add_distrib, mul_sum, mul_assoc]

theorem vector_cosine_test {d : ℕ} (A : Fin d → LinearMap.BilinForm ℝ E)
    (h : ∀ θ x, 0 ≤ ∑ k : Fin d, phase k θ * A k x x)
    (z : ℕ → E) (hs : ∀ k i j, A k (z (i + 1)) (z (j + 1)) = A k (z i) (z j)) :
    0 ≤ ∑ k, (A k (z 0) (z k) + A k (z k) (z 0)) := by
  apply stationary_test (fun k i j => A k (z i) (z j)) hs
  intro N θ
  simp_rw [combo_phase, sum_add_distrib]
  exact add_nonneg (h _ _) (h _ _)

end Bilinear

end

end Paley.Higher.SignedLines
