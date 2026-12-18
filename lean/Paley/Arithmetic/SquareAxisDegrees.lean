/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.SquareAxisWords
public import Paley.Arithmetic.RadialDegrees
import all Paley.Arithmetic.LocalMonodromyCones

import Mathlib.Tactic

/-!
Defect factors and lengths for words with three pairs of Mellin directions.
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

def multiplicity : Token → ℕ
  | .det _ => 1
  | .ordinary d => d
  | .mellin a b c d e f => (a + 1) * (b + 1) * ((c + 1) * (d + 1)) * ((e + 1) * (f + 1))

def amplification (w : Script) := (w.map multiplicity).prod

theorem multiplicity_le (l : Token) : (mark l).defectFactor ≤ multiplicity l := by
  cases l with
  | det | ordinary => exact le_rfl
  | mellin a b c d e f =>
    rw [mark, OpenLetter.defectFactor, multiplicity,
      mul_mul_mul_comm (a + 1) (b + 1) (c + 1) (d + 1),
      mul_mul_mul_comm ((a + 1) * (c + 1)) ((b + 1) * (d + 1)) (e + 1) (f + 1)]
    have h (x y z : ℕ) : x + y + z + 1 ≤ (x + 1) * (y + 1) * (z + 1) := by
      nlinarith [Nat.zero_le (x * y * z)]
    exact Nat.mul_le_mul (h ..) (h ..)

theorem amplification_le (w : Script) :
    openPathDefectFactor (project w) ≤ amplification w := by
  induction w with
  | nil => exact le_rfl
  | cons l w ih =>
    exact Nat.mul_le_mul (multiplicity_le l) ih

theorem amplification_ge {w : Script} (h : AdmissibleChronological (project w)) :
    2 ≤ amplification w :=
  le_trans (openPathDefectFactor_ge_two_of_chronological h) (amplification_le w)

def length : Token → ℕ
  | .det _ => 1
  | .ordinary d => d
  | .mellin a b c d e f => a + b + (c + d) + (e + f)

def extent (w : Script) := (w.map length).sum

theorem extent_cons (l : Token) (w : Script) : extent (l :: w) = length l + extent w := rfl

end

end Paley.Arithmetic.MellinBlocks.SquareAxis
