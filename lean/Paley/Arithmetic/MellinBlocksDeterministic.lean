/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.MellinBlocksTotals
public import Paley.Arithmetic.Toolkit.AdmissiblePaths
import all Paley.Arithmetic.MonodromyDescent
import Mathlib.Tactic

/-!
Cutoff counts under permutations, the quadratic twist and conference.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Arithmetic.MellinBlocks

open MonodromyRecord Finset

noncomputable section

open AppendixAAdmissible

theorem high_perm (r : MonodromyRecord) (π : Equiv.Perm (Fin 3)) (i c : Fin 3) (n : ℕ) :
    (opPerm r π).eval (high (permToLM π i) c n) = r.eval (high i c n) := by
  simp only [opPerm, MonodromyRecord.bind]
  congr 1
  funext x
  cases x with
  | defect => rfl
  | block m s k => simp [high]

theorem high_mask (r : MonodromyRecord) (i c : Fin 3) (n : ℕ) :
    (opMask r true false).eval (high i c n) =
      r.eval (high i (if i = 1 then c else flipSector c) n) := by
  simp only [opMask, orient, opTransport, MonodromyRecord.bind]
  congr 1
  funext x
  cases x with
  | defect => rfl
  | block m s k =>
    have hm : exchange 1 m = m := by fin_cases m <;> rfl
    simp only [hm, eval_unit, high]
    have hf : flipSector s = c ↔ s = flipSector c := by
      fin_cases c <;> fin_cases s <;> decide
    by_cases h : m = i
    · subst m
      fin_cases i <;> simp [hf]
    simp only [h, false_and]

theorem extra_mask (r : MonodromyRecord) : (opMask r true false).eval extra = r.eval extra := by
  simp only [opMask, orient, opTransport, MonodromyRecord.bind]
  congr 1
  funext x
  cases x <;> rfl

theorem extra_conf (r : MonodromyRecord) (a : Fin 4) : (step r a).eval extra = r.eval extra := by
  change r.eval (fun x ↦ (conferenceRay a x).eval extra) = _
  congr 1
  funext x
  cases x with
  | defect => rfl
  | block i c n =>
    simp only [conferenceRay, eval_add, eval_scale, eval_unit, extra, mul_zero, add_zero]
    cases n <;> simp only [move] <;> split_ifs <;> rfl

theorem conf_base (r : MonodromyRecord) (a : Fin 4) (i : Fin 3) :
    (step r a).eval (high i (oddSign a i) 0) = head r i (oddSign a i) + transportGain r a := by
  rw [high_zero]
  exact (step_heads r a i).1

theorem conf_test (r : MonodromyRecord) (a : Fin 4) (y : Test)
    (hy : ∀ m, y (.block m (oddSign a m) 0) = 0) :
    (step r a).eval y = r.eval fun x ↦ (move (oddSign a) x).eval y := by
  change r.eval (fun x ↦ (conferenceRay a x).eval y) = _
  simp only [conferenceRay, eval_add, eval_scale, eval_unit, hy, mul_zero, add_zero]

theorem sign_ne (a : Fin 4) (i : Fin 3) : oddSign a i ≠ flipSector (oddSign a i) := by
  fin_cases i <;> fin_cases a <;> decide

theorem conf_grow (r : MonodromyRecord) (a : Fin 4) (i : Fin 3) (n : ℕ) :
    (step r a).eval (high i (oddSign a i) (n + 1)) =
      r.eval (high i (flipSector (oddSign a i)) n) := by
  rw [conf_test _ _ _ (by intro m; simp [high])]
  congr 1
  funext x
  cases x with
  | defect => rfl
  | block j c k =>
    by_cases he : j = i
    · subst j
      have hn : oddSign a i = 0 ∨ oddSign a i = 1 := odd_binary a i
      rcases hn with h | h <;> rcases
        (show c = 0 ∨ c = 1 ∨ c = 2 by fin_cases c <;> decide) with rfl | rfl | rfl <;>
        cases k <;> simp [move, h, shorten, high, flipSector]
    cases k <;> simp only [move] <;> split_ifs <;> simp [he, shorten, high]

theorem conf_shrink (r : MonodromyRecord) (a : Fin 4) (i : Fin 3) (n : ℕ) :
    (step r a).eval (high i (flipSector (oddSign a i)) n) =
      r.eval (high i (oddSign a i) (n + 1)) := by
  simpa only [conferenceStep_involutive] using (conf_grow (step r a) a i n).symm

theorem conf_other (r : MonodromyRecord) (a : Fin 4) (i : Fin 3) (n : ℕ) :
    (step r a).eval (high i 2 n) = r.eval (high i 2 n) := by
  rw [conf_test _ _ _ (by
    intro m
    rcases odd_binary a m with h | h <;> simp [high, h])]
  congr 1
  funext x
  cases x with
  | defect => rfl
  | block j c k =>
    rcases (show c = 0 ∨ c = 1 ∨ c = 2 by fin_cases c <;> decide) with rfl | rfl | rfl <;>
      cases k <;> simp only [move] <;> split_ifs <;> simp [shorten, high, flipSector]

end

end Paley.Arithmetic.MellinBlocks
