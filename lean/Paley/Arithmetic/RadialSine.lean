/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.RadialSupplement
import all Paley.Arithmetic.LocalMonodromyCones
import all Paley.Arithmetic.MonodromyDescent
import all Paley.Arithmetic.StabilizerStripping
import all Paley.Arithmetic.Toolkit.AdmissiblePaths
import Mathlib.Tactic

/-!
The obstruction in the opposite direction has a single period-four term with even amplitude.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Arithmetic.MellinBlocks.Radial

open MonodromyRecord Finset

noncomputable section

open AppendixAAdmissible AppendixACofactor AppendixAPermTransport StabilizerStripping
open AppendixAUnified AppendixAPreparation
open AppendixAWeil AppendixAWeil.QuadraticVariation

variable {r s : MonodromyRecord}

def lastTest := pull 2 r2DivAtomTest

theorem last_other : LengthOnly lastTest := by
  apply other
  intro i n
  fin_cases i <;> simp [r2DivAtomTest]

theorem last_value (x : Atom) :
    lastTest x = pull 2 (point 1 0 0) x + 2 * oscCosTest 1 1 x := by
  have hp (w : ℤ) : (grid 2 w).eval (point 1 0 0) = 0 :=
    grid_zero _ _ (by intro i n hi; simp [point, hi])
  have hr (w : ℤ) : (grid 2 w).eval r2DivAtomTest = 0 := by
    apply grid_zero
    intro i n hi
    fin_cases i <;> first | rfl | contradiction
  have he : (body 2 x).eval r2DivAtomTest =
      (body 2 x).eval (point 1 0 0) + 2 * oscCosTest 1 1 x := by
    cases x with
    | defect => rfl
    | block i c n =>
      fin_cases i <;> fin_cases c <;>
        simp [body, hp, hr, oscCosTest, point, r2DivAtomTest, flipSector]
      · cases n <;> simp [shorten, point, r2DivAtomTest]
      · simp [shorten, point, r2DivAtomTest, add_assoc]
      · simp [shorten, point, r2DivAtomTest]
  simp only [lastTest, pull, ray, raw, eval_add, eval_scale, eval_unit, he, hr, hp,
    show r2DivAtomTest (.block 1 0 0) = 1 from rfl, show point 1 0 0 (.block 1 0 0) = 1 from rfl]
  ring

theorem last_defect : lastTest .defect = 3 := by decide

theorem last_gap (d : ℕ) (hd : 0 < d) (a : Fin 3 → ℤ) :
    OscillatoryOrAffineTail 8 (fun x ↦ d * lastTest x - supplement a x) := by
  obtain ⟨s, e, hde, he⟩ := AppendixAAdmissible.exists_pow_two_mul_odd d hd
  let rest : Test := fun x ↦ d * pull 2 (point 1 0 0) x - supplement a x
  refine Or.inr ⟨rest, 1, 1, 0, 2 * (d : ℤ), s + 1, unit .defect, ?_, ?_, dvd_zero _, ?_,
    by intro i; fin_cases i <;> rfl, ?_⟩
  · have ht := ((tail (visible_head 1 0 (by decide)).tail 2).mul d).sub
      ((supplement_tail a).mono (by decide : 0 ≤ 8))
    simpa only [mul_comm _ (d : ℤ)] using ht
  · intro x
    simp only [rest, last_value]; ring
  · refine ⟨e, ?_⟩
    rw [hde, pow_succ]
    push_cast
    ring
  rw [eval_unit, last_defect, hde, supplement, sub_zero]
  push_cast
  rw [mul_assoc, pow_succ, mul_dvd_mul_iff_left (by positivity : (2 : ℤ) ^ s ≠ 0)]
  omega

theorem last_ne (h : r.eval lastTest ≠ 0) (s : MonodromyRecord) :
    opOrdinary s 2 ≠ op r 2 := by
  intro he
  apply h
  rw [lastTest, ← eval_op, ← he, opOrdinary_two_eval_r2DivAtomTest]

end

end Paley.Arithmetic.MellinBlocks.Radial
