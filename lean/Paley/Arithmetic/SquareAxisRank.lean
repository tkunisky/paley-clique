/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.SquareAxisProgressions
public import Paley.Arithmetic.RadialRank
import all Paley.Arithmetic.LocalMonodromyCones
import all Paley.Arithmetic.MonodromyDescent
import Mathlib.Tactic

/-!
An ordinary tensor can equal this record only in dimensions two and two.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Arithmetic.MellinBlocks.SquareAxis

open MonodromyRecord Finset
open Radial (grid grid_abs_bound)

noncomputable section

variable {r : MonodromyRecord} {d : ℕ}

theorem apply_grid {d : ℕ} {a : ℤ} {t : ℤ → ℤ}
    (h : ∀ w : ℤ, a * d ≤ ∑ j ∈ range d, t (w + 6 * j - 3 * (d - 1 : ℤ)))
    (hr : Cofactor r) (f g : ℕ → ℤ) (ht : t 0 = 0)
    (hf : ∀ k : ℕ, 0 < k → f k = t (-k)) (hg : ∀ k : ℕ, 0 < k → g k = t k) :
    a * D' (op r d) ≤ tally (op r d) 0 0 f + tally (op r d) 2 0 g := by
  have hw (w : ℤ) : a * d ≤ (grid d w).eval (sides f g) := by
    rw [grid, Arithmetic.eval_series]
    refine (h w).trans (le_of_eq ?_)
    apply sum_congr rfl
    intro j _
    rw [sides_weight f g t ht hf hg]
  have hc (c : Fin 3) (n : ℕ) : sides f g (.block 1 c n) = 0 := by simp [sides, countAt]
  rw [tally, tally, ← Arithmetic.plus_eval]
  change _ ≤ (op r d).eval (sides f g)
  rw [dim hr.2.1, ← mul_assoc, evaluate r d _ (hc 0 0),
    Arithmetic.dim_split, mul_comm (a * d), add_mul]
  refine add_le_add ?_ (mul_le_mul_of_nonneg_left (hw 0) (Arithmetic.physical_even hr.2.2.2 0))
  rw [← Arithmetic.mul_eval]
  apply Arithmetic.eval_le hr.1
  rintro (_ | ⟨m,c,n⟩)
  · simp [Arithmetic.endpoints, heads, body, sides, countAt]
  by_cases hm : m = 1
  · subst m
    simp [body, tensor_zero hc, Arithmetic.endpoints, heads]
  by_cases h0 : c = 0
  · subst c
    have he : Arithmetic.endpoints 0 (.block m 0 n) = 1 := by
      fin_cases m <;> first | rfl | contradiction
    rw [he, one_mul, body, ite_eq_right hm, ite_eq_left rfl]
    exact hw _
  simp [body, hm, h0, sides, countAt, Arithmetic.endpoints, heads]

theorem lower (hr : Cofactor r) (a : ℤ)
    (h : a * d * 2 ≤ 3 * ((d : ℤ) ^ 2 - (d % 2 : ℕ))) :
    a * D' (op r d) ≤ part (op r d) 0 0 + part (op r d) 2 0 :=
  apply_grid (t := (|·|)) (fun w ↦ by have := h.trans (grid_abs_bound d w); omega)
    hr _ _ (abs_zero) (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)

theorem abs_three (hr : Cofactor r) (hd : 2 ≤ d) :
    3 * D' (op r d) ≤ part (op r d) 0 0 + part (op r d) 2 0 := by
  apply lower hr
  rcases hd.eq_or_lt with rfl | h
  · decide
  nlinarith [show (3 : ℤ) ≤ d by omega, show ((d % 2 : ℕ) : ℤ) ≤ 1 by omega]

theorem rank_from (hr : Cofactor r) {a : ℤ}
    (h : a * d * 2 ≤ 3 * ((d : ℤ) ^ 2 - (d % 2 : ℕ)))
    (ho : (op r d).Nonnegative) : a * D' (op r d) ≤ 2 * rk (op r d) 0 := by
  have h2 := part_le ho 2 0
  rw [balanced _ hr.2.1 d 2] at h2
  linarith only [h2, part_le ho 0 0, lower hr a h]

theorem ordinary_match {v : MonodromyRecord} {k : ℕ}
    (hr : Cofactor r) (hv : Cofactor v) (hd : 2 ≤ d) (hk : 2 ≤ k)
    (ho : Cofactor (op r d)) (he : opOrdinary v k = op r d) :
    d = 2 ∧ k = 2 := by
  have a := ordinary_dim_lt hv.1 hv.2.1 (show 1 ≤ k by omega)
    (show 0 < (opOrdinary v k).eval extra from he.symm ▸ ho.2.2.1)
  rw [he] at a
  have hn : 0 ≤ D' (op r d) := Arithmetic.dim_nonneg ho.1 ho.2.2.2
  have ht : d = 2 := by
    by_contra! ht
    have h : 4 * D' (op r d) ≤ 2 * rk (op r d) 0 := by
      apply rank_from hr _ ho.1
      nlinarith [show (3 : ℤ) ≤ d by omega, show ((d % 2 : ℕ) : ℤ) ≤ 1 by omega]
    have h' := mul_le_mul_of_nonneg_left h (show 0 ≤ (k : ℤ) - 1 by omega)
    nlinarith [mul_nonneg (show (0 : ℤ) ≤ k - 2 by omega) hn]
  refine ⟨ht, ?_⟩
  subst d
  have h : 3 * D' (op r 2) ≤ 2 * rk (op r 2) 0 := rank_from hr (by decide) ho.1
  by_contra! hg
  have h' := mul_le_mul_of_nonneg_left h (show 0 ≤ (k : ℤ) - 1 by omega)
  nlinarith [mul_nonneg (show (0 : ℤ) ≤ k - 3 by omega) hn]

end

end Paley.Arithmetic.MellinBlocks.SquareAxis
