/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.SquareAxisSupplement
import all Paley.Arithmetic.LocalMonodromyCones
import all Paley.Arithmetic.MonodromyDescent
import all Paley.Arithmetic.StabilizerStripping
import all Paley.Arithmetic.Toolkit.AdmissiblePaths
import Mathlib.Tactic

/-!
The sine obstruction for a square block reduces to a correction at length two.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Arithmetic.MellinBlocks.SquareAxis

open MonodromyRecord Finset
open Radial (grid grid_zero)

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
    lastTest x = pull 2 (point 1 0 0) x - point 1 0 1 x := by
  have hp (w : ℤ) : (grid 2 w).eval (point 1 0 0) = 0 :=
    grid_zero _ _ (by intro i n hi; simp [point, hi])
  have hr (w : ℤ) : (grid 2 w).eval r2DivAtomTest = 0 := by
    apply grid_zero
    intro i n hi
    fin_cases i <;> first | rfl | contradiction
  have he : (body 2 x).eval r2DivAtomTest =
      (body 2 x).eval (point 1 0 0) - point 1 0 1 x := by
    cases x with
    | defect => rfl
    | block i c n =>
      by_cases hi : i = 1
      · subst i
        by_cases hc : c = 0
        · subst c
          match n with
          | 0 | 1 => rfl
          | n + 2 =>
            simp only [body, ite_true, tensor_two_eval _ _ (n + 2) 1 (by omega),
              Nat.add_sub_cancel, point, r2DivAtomTest]
            push_cast
            simp [show (n : ℤ) + 2 + 1 + 1 = n + 1 + 1 + 2 by ring, osc_add_two]
        fin_cases c <;> first | contradiction | simp [body, tensor, Arithmetic.eval_series,
          point, r2DivAtomTest]
      fin_cases i <;> by_cases hc : c = 0 <;>
        simp_all [body, point, r2DivAtomTest]
  simp only [lastTest, pull, ray, raw, eval_add, eval_scale, eval_unit, he, hr, hp,
    show r2DivAtomTest (.block 1 0 0) = 1 from rfl, show point 1 0 0 (.block 1 0 0) = 1 from rfl]
  ring

theorem last_defect : lastTest .defect = 3 := by decide

theorem last_gap (d : ℕ) (hd : 0 < d) (a : Fin 3 → ℤ) :
    OscillatoryOrAffineTail 8 (fun x ↦ d * lastTest x - supplement a x) := by
  refine Or.inl ⟨?_, unit .defect, by intro i; fin_cases i <;> rfl, ?_⟩
  · have hp : Tail 8 (point 1 0 1) := by
      intro i c n hn
      simp [Flat, point, show 1 ≠ n by omega, show n ≠ 0 by omega]
    have ht := (((tail (visible_head 1 0 (by decide)).tail 2).sub hp).mul d).sub
      ((supplement_tail a).mono (by decide : 0 ≤ 8))
    simpa only [last_value, mul_comm _ (d : ℤ)] using ht
  rw [eval_unit, last_defect, supplement, sub_zero]
  positivity

theorem last_ne (h : r.eval lastTest ≠ 0) (s : MonodromyRecord) :
    opOrdinary s 2 ≠ op r 2 := by
  intro he
  apply h
  rw [lastTest, ← eval_op, ← he, opOrdinary_two_eval_r2DivAtomTest]

end

end Paley.Arithmetic.MellinBlocks.SquareAxis
