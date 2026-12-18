/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.MellinBlocksCenter
import all Paley.Arithmetic.Toolkit.MellinConvolutionAlgebra
import Mathlib.Tactic

/-!
Folded waves implement the ordinary Clebsch–Gordan rule at all three marks
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Arithmetic.MellinBlocks

open MonodromyRecord Finset

noncomputable section

def oturn (i : Fin 3) (t : ℕ) (c : Fin 3) := if i = 2 then turn t c else c

theorem oturn_zero (i c : Fin 3) : oturn i 0 c = c := by simp [oturn, turn_zero]

theorem oturn_twice (i : Fin 3) (t : ℕ) (c : Fin 3) :
    oturn i t (oturn i t c) = c := by
  unfold oturn
  split <;> simp [turn_twice]

theorem oturn_succ (i : Fin 3) (t : ℕ) (c : Fin 3) :
    oturn i (t + 1) c = oturn i 1 (oturn i t c) := by
  by_cases h : i = 2
  · rw [oturn, oturn, oturn, ite_eq_left h, ite_eq_left h, ite_eq_left h, turn_succ]
    rfl
  simp [oturn, h]

theorem ordinary_wave (i c : Fin 3) (n t : ℕ) (x : Atom) :
    (ordinaryRay (t + 1) x).eval (high i c n) =
      wave t 1 (fun z ↦ high i (oturn i t c) (foldZ z) x) n := by
  cases x with
  | defect => simp [ordinaryRay, high, wave]
  | block j a k =>
    have he : (if j = 2 ∧ (t + 1) % 2 = 0 then flipSector a else a) = oturn j t a := by
      by_cases h : j = 2 <;> simp [h, oturn, turn]
    rw [ordinaryRay, he, tensor, Mellin.eval_series]
    by_cases hj : j = i
    · subst j
      have ht : oturn i t a = c ↔ a = oturn i t c :=
        ⟨fun h ↦ by rw [← h, oturn_twice], fun h ↦ by rw [h, oturn_twice]⟩
      simp only [eval_unit, high, true_and, ht, Nat.add_zero]
      by_cases h : a = oturn i t c
      · simp only [h, true_and]
        simpa only [Nat.lt_succ_iff] using (wave_block t (k + 1) n).symm
      simp [h, wave]
    simp [high, hj, wave]

theorem ordinary_high (r : MonodromyRecord) (i c : Fin 3) (n t : ℕ) :
    (opOrdinary r (t + 1)).eval (high i c n) =
      wave t 1 (fun z ↦ r.eval (high i (oturn i t c) (foldZ z))) n := by
  induction r using MonodromyRecord.induction with
  | hz => simp [opOrdinary, MonodromyRecord.bind, wave]
  | hu x => exact ordinary_wave i c n t x
  | ha _ _ h k =>
    rw [opOrdinary_add, eval_add, h, k]
    simp only [wave, eval_add, sum_add_distrib]
  | hs a r h =>
    change a * (opOrdinary r _).eval _ = _
    rw [h]
    simp only [wave, eval_scale, mul_sum]

end

end Paley.Arithmetic.MellinBlocks
