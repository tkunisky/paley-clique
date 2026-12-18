/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.SquareAxisTail
public import Paley.Arithmetic.RadialProgressions
import all Paley.Arithmetic.LocalMonodromyCones
import all Paley.Arithmetic.MonodromyDescent
import Mathlib.Tactic

/-!
Dimension and evaluation on tests that ignore the central singleton.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Arithmetic.MellinBlocks.SquareAxis

open MonodromyRecord Finset
open Radial (grid)

noncomputable section

variable {r : MonodromyRecord}

theorem dim {r : MonodromyRecord} (br : Balanced r) (d : ℕ) :
    D' (op r d) = d * D' r := by
  have e (u : MonodromyRecord) (bu : Balanced u) : D' u = Mellin.euler u := by
    rw [Mellin.euler, bu, D', tt]
  rw [e r br, e _ (balanced r br d), euler_op br]

theorem evaluate (r : MonodromyRecord) (e : ℕ) (y : Test)
    (hy : y (.block 1 0 0) = 0) :
    (op r e).eval y = r.eval (fun x => (body e x).eval y) +
      r.eval (parabolic (evenSign 0)) * (grid e 0).eval y := by
  simp only [op, MonodromyRecord.bind, ray, raw, eval_add, eval_scale,
    eval_unit, hy, mul_zero, add_zero]
  rw [Arithmetic.plus_eval, Arithmetic.mul_eval]

theorem tensor_zero {y : Test} (hc : ∀ c n, y (.block 1 c n) = 0) (s : Fin 3) (k d o : ℕ) :
    (tensor 1 s k d o).eval y = 0 := by simp [tensor, Arithmetic.eval_series, hc]

end

end Paley.Arithmetic.MellinBlocks.SquareAxis
