/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.SquareAxisRank
public import Paley.Arithmetic.RadialCosine
import all Paley.Arithmetic.LocalMonodromyCones
import all Paley.Arithmetic.MonodromyDescent
import all Paley.Arithmetic.StabilizerStripping
import all Paley.Arithmetic.Toolkit.AdmissiblePaths
import Mathlib.Tactic

/-!
The cosine test rules out an ordinary predecessor of the square axis.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Arithmetic.MellinBlocks.SquareAxis

open MonodromyRecord Finset
open Radial (grid cost cost_grid cost_ord firstTest)

noncomputable section

open AppendixAAdmissible AppendixACofactor AppendixAPermTransport StabilizerStripping
open AppendixAUnified AppendixAPreparation
open AppendixAWeil AppendixAWeil.QuadraticVariation

variable {r s : MonodromyRecord}

theorem cost_op (hr : Balanced r) : (op r 2).eval cost = D' (op r 2) := by
  have he : (fun x ↦ (body 2 x).eval cost) = fun x ↦ 2 * Arithmetic.endpoints 0 x := by
    funext x
    cases x with
    | defect => simp [body, cost, Arithmetic.endpoints, heads]
    | block i c n =>
      by_cases hi : i = 1
      · subst i
        rw [body, ite_eq_left rfl, tensor_zero (by intro c n; simp [cost])]
        simp [Arithmetic.endpoints, heads]
      fin_cases i <;> by_cases hc : c = 0 <;>
        simp_all [body, cost_grid, cost, Arithmetic.endpoints, heads]
  rw [evaluate _ _ _ rfl, he, cost_grid, dim hr, Arithmetic.dim_split]
  rw [show r.eval (fun x ↦ 2 * Arithmetic.endpoints 0 x) =
    2 * r.eval (Arithmetic.endpoints 0) by
      simpa only [mul_comm _ (2 : ℤ)] using Arithmetic.mul_eval r (Arithmetic.endpoints 0) 2]
  push_cast
  ring

theorem cos_match (hr : Balanced r) (h : opOrdinary s 2 = op r 2) :
    2 * transportGain s 0 + s.eval centralTrivialSingleton = 0 := by
  rw [← cost_ord, h, cost_op hr, sub_self]

theorem first_ne (hr : Balanced r) (hs : Balanced s) (F : Frame)
    (h : ∀ a i c, s.eval (firstTest a i c) ≠ 0) :
    opOrdinary (F.put s) 2 ≠ op r 2 := by
  intro he
  obtain ⟨a, -, -, ha⟩ := F.step_put hs 0
  have hf := cos_match hr he
  rw [ha, Frame.singleton, transportGain_eq_conference] at hf
  apply h a (F.perm.symm 1) (F.bits (F.perm.symm 1))
  unfold firstTest
  rw [Arithmetic.plus_eval]
  rw [show s.eval (fun x ↦ 2 * parabolic (oddSign a) x) =
    2 * s.eval (parabolic (oddSign a)) by
      simpa only [mul_comm _ (2 : ℤ)] using Arithmetic.mul_eval s (parabolic (oddSign a)) 2]
  exact hf

end

end Paley.Arithmetic.MellinBlocks.SquareAxis
