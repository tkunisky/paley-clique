/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.SquareAxisProfiles
import all Paley.Arithmetic.LocalMonodromyCones

import Mathlib.Tactic

/-!
Identify records on a ray and control the pullback of an affine tail.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Arithmetic.MellinBlocks.SquareAxis

open MonodromyRecord Finset
open Mellin
open Radial (grid)

noncomputable section

theorem eq_op {r s : MonodromyRecord} (hr : Balanced r) (hs : Balanced s) (t : ℕ)
    (he : s.eval extra = (t + 1 : ℤ) * r.eval extra)
    (hd : Mellin.euler s = (t + 1 : ℤ) * Mellin.euler r)
    (hw : ∀ z, cdf s z = wave t (-3) (cdf r) z)
    (hc : ∀ c n, s.eval (central c n) =
      wave t 1 (fun z ↦ r.eval (central c (foldZ z))) n)
    (ho : ∀ i : Fin 3, i ≠ 1 → ∀ c : Fin 3, c ≠ 0 → ∀ n,
      s.eval (high i c n) = (t + 1 : ℤ) * r.eval (high i c n)) :
    s = op r (t + 1) := by
  apply ext_balanced hs (balanced r hr _)
  · rw [extra_op, he, Nat.cast_add, Nat.cast_one]
  · intro i hi c n
    by_cases hz : c = 0
    · subst c
      have hi' : i = 0 ∨ i = 2 := by omega
      rcases hi' with rfl | rfl
      · rw [← cdf_first, ← cdf_first, cdf_op hr, hw]
      have h := (hw n).trans (cdf_op hr t n).symm
      rw [cdf_last, cdf_last, hd, euler_op hr, Nat.cast_add, Nat.cast_one] at h
      exact sub_right_injective h
    rw [side_op r hi hz, ho i hi c hz, Nat.cast_add, Nat.cast_one]
  intro c n
  rw [hc, central_op]

variable {f : Test} {b : ℕ}

theorem tail_body (h : Tail b f) (d : ℕ) :
    Tail (b + 3 * d) (fun x => (body d x).eval f) := by
  intro i c n hn
  by_cases hi : i = 1
  · simp only [body, hi, ite_true]
    by_cases hc : c = 0
    · simp only [hc, ite_true]
      exact flat_tensor h 1 0 n d 0 1 (by omega)
    simp only [hc, ite_false]
    exact flat_tensor h 1 c n d 1 0 (by omega)
  by_cases hc : c = 0
  · simp only [body, ite_eq_right hi, ite_eq_left hc, grid]
    apply flat_series
    intro j hj
    have hw := flat_weight h n (6 * j - 3 * ((d : ℤ) - 1)) (decide (i = 0))
      (by omega) (by omega)
    simpa only [decide_eq_true_eq, ← add_sub_assoc] using hw
  · simp only [body, ite_eq_right hi, ite_eq_right hc, eval_scale, eval_unit, Flat]
    rw [← mul_sub, ← mul_sub, show _ - _ = _ - _ from h i c n (by omega)]

theorem tail_raw (h : Tail b f) (d : ℕ) :
    Tail (b + 3 * d) (fun x => (raw d x).eval f) :=
  (tail_body h d).add ((tail_parabolic (evenSign 0)).mul ((grid d 0).eval f))

theorem tail (h : Tail b f) (d : ℕ) : Tail (b + 3 * d) (pull d f) :=
  (tail_raw h d).add (((tail_raw (tail_rank 0) d).sub
    (tail_raw (tail_rank 1) d)).mul (f (.block 1 0 0)))

end

end Paley.Arithmetic.MellinBlocks.SquareAxis
