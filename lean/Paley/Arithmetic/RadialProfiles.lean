/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.RadialWeights
import all Paley.Arithmetic.LocalMonodromyCones
import all Paley.Arithmetic.Toolkit.MellinConvolutionAlgebra
import Mathlib.Tactic

/-!
The profiles away from the active endpoints only change by scaling and a parity switch.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Arithmetic.MellinBlocks.Radial

open MonodromyRecord Finset

noncomputable section

theorem repeat_test (r : MonodromyRecord) (d : ℕ) (y : Test)
    (h : ∀ n, y (.block 0 0 n) = 0) (g : ∀ n, y (.block 2 0 n) = 0)
    (hs : ∀ c n, y (.block 1 c n) = 0) :
    (op r d).eval y = d * r.eval y := by
  have hp (w : ℤ) : (grid d w).eval y = 0 := by
    rw [grid, Mellin.eval_series]
    apply sum_eq_zero
    intro j _
    unfold weightBlock
    split <;> cases (w + 6 * j - 3 * (d - 1 : ℤ)).natAbs <;> simp [shorten, h, g]
  have hc (a : Fin 3) (k : ℕ) : (shorten 1 a k).eval y = 0 := by
    cases k <;> simp [shorten, hs]
  have e : pull d y = fun x ↦ d * y x := by
    funext x
    simp only [pull, ray, raw, eval_add, eval_scale, eval_unit, hs, hp, mul_zero, add_zero]
    cases x with
    | defect => rfl
    | block i c n =>
      fin_cases i <;> by_cases hz : c = 0 <;> simp [body, hz, h, g, hs, hp, hc]
  rw [eval_op, e]
  simpa only [zero_mul, add_zero] using r.linear y extra d 0

theorem extra_op (r : MonodromyRecord) (d : ℕ) :
    (op r d).eval extra = d * r.eval extra :=
  repeat_test _ _ _ (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)

theorem side_op (r : MonodromyRecord) {i c : Fin 3} (hi : i ≠ 1) (hc : c ≠ 0) (n d : ℕ) :
    (op r d).eval (high i c n) = d * r.eval (high i c n) :=
  repeat_test _ _ _ (fun _ ↦ by simp [high, Ne.symm hc]) (fun _ ↦ by simp [high, Ne.symm hc])
    (fun _ _ ↦ by simp [high, Ne.symm hi])

theorem shortened (c a : Fin 3) (n k : ℕ) :
    (shorten 1 a (k + if a = 0 then 1 else 0)).eval (central c n) =
      if a = c ∧ n < k then 1 else 0 := by
  by_cases h : a = c
  · subst a
    by_cases hc : c = 0
    · simp [shorten, central, high, hc]
    cases k <;> simp [shorten, central, high, hc]
  generalize k + _ = t
  cases t <;> simp [central, high, shorten, h]

theorem central_op (r : MonodromyRecord) (c : Fin 3) (n t : ℕ) :
    (op r (t + 1)).eval (central c n) = (t + 1 : ℤ) * r.eval (central (turn t c) n) := by
  have hp (w : ℤ) : (grid (t + 1) w).eval (central c n) = 0 := by
    rw [grid, Mellin.eval_series]
    apply sum_eq_zero
    intro j _
    unfold weightBlock
    split <;> cases (w + 6 * j - 3 * ((↑(t + 1 : ℕ) : ℤ) - 1)).natAbs <;>
      simp [shorten, central, high]
  have h : pull (t + 1) (central c n) =
      fun x ↦ (t + 1 : ℤ) * central (turn t c) n x := by
    have h0 : central c n (.block 1 0 0) = 0 := by
      by_cases hc : c = 0 <;> simp [central, high, hc, Ne.symm]
    funext x
    simp only [pull, ray, raw, eval_add, eval_scale, eval_unit, hp, h0, mul_zero, add_zero]
    cases x with
    | defect => rfl
    | block i a k =>
      by_cases hi : i = 1
      · subst i
        change ((↑(t + 1 : ℕ) : ℤ) • shorten 1 (turn t a)
          ((if a = 0 then k else k + 1) + if turn t a = 0 then 1 else 0)).eval _ = _
        have h' : turn t a = c ↔ a = turn t c :=
          ⟨fun e ↦ by rw [← e, turn_twice], fun e ↦ by rw [e, turn_twice]⟩
        simp only [eval_scale, shortened, h', Nat.cast_succ]
        by_cases e : a = turn t c
        · subst a
          by_cases e' : turn t c = 0 <;> simp [central, high, e']
        simp [central, high, e]
      by_cases ha : a = 0 <;> simp only [body, hi, ha, ite_true, ite_false, hp] <;>
        simp [central, high, hi]
  rw [eval_op, h]
  simpa only [zero_mul, add_zero] using r.linear (central (turn t c) n) extra (t + 1) 0

end

end Paley.Arithmetic.MellinBlocks.Radial
