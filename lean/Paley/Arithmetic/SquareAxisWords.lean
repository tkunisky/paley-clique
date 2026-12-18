/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.SquareAxisPreparation
public import Paley.Arithmetic.RadialWords
import all Paley.Arithmetic.LocalMonodromyCones

import Mathlib.Tactic

/-!
Words with six Mellin exponents and their projection to admissible paths.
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

inductive Token
  | det (l : DetLetter)
  | ordinary (d : ℕ)
  | mellin (a b c d e f : ℕ)

abbrev Script := List Token

def mark : Token → OpenLetter
  | .det l => .det l
  | .ordinary d => .ordinary d
  | .mellin a b c d e f => .mellin (a+c+e) (b+d+f)

def project (w : Script) : OpenPath := w.map mark

def Valid (w : Script) := AdmissibleOpenPath (project w)

theorem reverse_valid (w : Script) : AdmissibleChronological (project w.reverse) ↔ Valid w := by
  simp [AdmissibleChronological, Valid, project]

end

end Paley.Arithmetic.MellinBlocks.SquareAxis
