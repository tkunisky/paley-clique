/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.SquareAxisDegrees
public import Paley.Arithmetic.RadialExtent
import all Paley.Arithmetic.LocalMonodromyCones

import Mathlib.Tactic

/-!
Lengths of valid words and their initial deterministic runs.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Arithmetic.MellinBlocks.SquareAxis

open MonodromyRecord Finset

noncomputable section

open AppendixAAdmissible AppendixACofactor AppendixAPermTransport StabilizerStripping
open AppendixAUnified AppendixAPreparation
open AppendixAWeil AppendixAWeil.QuadraticVariation

variable {r s : MonodromyRecord}
variable {d b m n t : ℕ} {z y : Test}
variable {P Q : MonodromyRecord → Prop}

theorem span_length (w : Script) : span (project w) ≤ w.length := by
  induction w with
  | nil => rfl
  | cons l w ih =>
    change span (mark l :: project w) ≤ w.length + 1
    cases l <;> simp only [mark, span] <;> omega

theorem length_extent {w : Script} (h : ValidDegrees (project w)) :
    w.length ≤ extent w := by
  induction w with
  | nil => exact le_rfl
  | cons l w ih =>
    change ValidDegrees (mark l :: project w) at h
    obtain ⟨hl, hw⟩ := valid_cons.mp h
    rw [List.length_cons, extent_cons]
    specialize ih hw
    cases l <;> simp [mark, ValidDegrees] at hl <;> simp only [length] <;> omega

theorem extent_append (w u : Script) : extent (w ++ u) = extent w + extent u := by
  simp [extent]

theorem extent_reverse (w : Script) : extent w.reverse = extent w := by
  simp [extent]

end

end Paley.Arithmetic.MellinBlocks.SquareAxis
