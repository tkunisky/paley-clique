/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.SquareAxisWeights
public import Paley.Arithmetic.MellinBlocksCenter
import all Paley.Arithmetic.LocalMonodromyCones
import all Paley.Arithmetic.Toolkit.MellinConvolutionAlgebra
import Mathlib.Tactic

/-!
Central reduced lengths follow the ordinary tensor rule in the original sector.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Arithmetic.MellinBlocks.SquareAxis

open MonodromyRecord Finset
open Radial (grid)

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
  have hc (a : Fin 3) (k o : ℕ) : (tensor 1 a k d o).eval y = 0 := by
    simp [tensor, Mellin.eval_series, hs]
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

theorem central_grid (c : Fin 3) (n d : ℕ) (w : ℤ) :
    (grid d w).eval (central c n) = 0 := by
  rw [grid, Mellin.eval_series]
  apply sum_eq_zero
  intro j _
  unfold weightBlock
  split <;> cases (w + 6 * j - 3 * (d - 1 : ℤ)).natAbs <;>
    simp [shorten, central, high]

theorem central_tensor (c a : Fin 3) (n t k : ℕ) :
    (tensor 1 a k (t + 1) (if a = 0 then 1 else 0)).eval (central c n) =
    if a = c then wave t 1 (fun z ↦ if foldZ z < k then 1 else 0) n else 0 := by
  rw [tensor, Mellin.eval_series]
  by_cases h : a = c
  · subst a
    simp [central, high, wave_block]
  simp [central, high, h]

theorem central_ray (c : Fin 3) (n t : ℕ) (x : Atom) :
    (ray (t + 1) x).eval (central c n) =
      wave t 1 (fun z ↦ central c (foldZ z) x) n := by
  have e : central c n (.block 1 0 0) = 0 := by
    by_cases h : c = 0
    · subst c; simp [central, high]
    simp [central, high, Ne.symm h]
  simp only [ray, eval_add, eval_scale, eval_unit, e, mul_zero, add_zero,
    raw, central_grid]
  cases x with
  | defect => simp [body, central, high, wave]
  | block i a m =>
    by_cases hi : i = 1
    · subst i
      change (tensor 1 a (if a = 0 then m else m + 1) (t + 1)
        (if a = 0 then 1 else 0)).eval _ = _
      rw [central_tensor]
      by_cases h : a = c
      · rw [ite_eq_left h, h]
        unfold wave
        apply sum_congr rfl
        intro j _
        simp only [central, high, true_and]
        split_ifs <;> omega
      simp [central, high, wave, h]
    by_cases ha : a = 0
    · simp only [body, ite_eq_right hi, ite_eq_left ha, central_grid]
      simp [wave, central, high, hi]
    simp [body, hi, ha, central, high, wave]

theorem central_op (r : MonodromyRecord) (c : Fin 3) (n t : ℕ) :
    (op r (t + 1)).eval (central c n) =
      wave t 1 (fun z ↦ r.eval (central c (foldZ z))) n := by
  induction r using MonodromyRecord.induction with
  | hz => simp [op, MonodromyRecord.bind, wave]
  | hu x => exact central_ray c n t x
  | ha _ _ h k =>
    rw [op_add, eval_add, h, k]
    simp only [wave, eval_add, sum_add_distrib]
  | hs a r h =>
    change a * (op r _).eval _ = _
    rw [h]
    simp only [wave, eval_scale, mul_sum]

end

end Paley.Arithmetic.MellinBlocks.SquareAxis
