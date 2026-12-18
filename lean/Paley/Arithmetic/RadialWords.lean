/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.RadialPreparation
import all Paley.Arithmetic.LocalMonodromyCones

import Mathlib.Tactic

/-!
A letter records both signed Jacobi convolutions and their quadratic twists.
For admissibility only the support of an insertion matters.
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

inductive Token
  | det (l : DetLetter)
  | ordinary (d : ℕ)
  | mellin (a b c d : ℕ)

abbrev Script := List Token

def mark : Token → OpenLetter
  | .det l => .det l
  | .ordinary d => .ordinary d
  | .mellin a b c d => .mellin (a+c) (b+d)

def project (w : Script) : OpenPath := w.map mark

def leading : OpenPath → List DetLetter
  | .det l :: w => l :: leading w
  | _ => []

def trim (w : OpenPath) : OpenPath := (leading w).map .det

theorem leading_span (w : OpenPath) : (leading w).length = span w := by
  induction w with
  | nil => rfl
  | cons l w ih => cases l <;> simp [leading, span, ih]

theorem trim_det (g : List DetLetter) (w : OpenPath) :
    trim (g.map .det ++ w) = g.map .det ++ trim w := by
  induction g with
  | nil => simp
  | cons l g ih => exact congrArg (OpenLetter.det l :: ·) ih

theorem valid_trim (w : OpenPath) : ValidDegrees (trim w) := valid_det _

def Valid (w : Script) := AdmissibleOpenPath (project w)

theorem reverse_valid (w : Script) : AdmissibleChronological (project w.reverse) ↔ Valid w := by
  simp [AdmissibleChronological, Valid, project]

theorem valid_axis {a b : ℕ} (h : 0 < a + b) : ValidDegrees [.mellin a b] := by
  simp [ValidDegrees]
  omega

theorem two_mellin {a b c d : ℕ} {g : List DetLetter} {w : OpenPath}
    (ha : AdmissibleFrom none []
      (OpenLetter.mellin a b :: (g.map .det ++ .mellin c d :: w)).reverse) :
    isOutsidePairStabGap g.reverse := by
  let u : OpenPath := .mellin a b :: (g.map .det ++ [.mellin c d])
  have hu : AdmissibleChronological u := by
    have e : OpenLetter.mellin a b :: (g.map .det ++ .mellin c d :: w) = u ++ w := by
      simp [u]
    rw [e, List.reverse_append] at ha
    exact ⟨⟨_, List.mem_reverse.mpr List.mem_cons_self, rfl⟩, admissibleFrom_append_right ha⟩
  exact ((admissibleChronological_mellin_gap_mellin a b c d g).mp hu).2.2

theorem zero_mellin (r : MonodromyRecord) : applyOpenLetter r (.mellin 0 0) = r := rfl

theorem Typical.mellin {U : MonodromyRecord → Prop} (h : Typical U) (a b : ℕ) :
    Typical (fun r ↦ U (applyOpenLetter r (.mellin a b))) := by
  by_cases ha : 0 < a + b
  · exact h.path (valid_axis ha)
  rw [show a = 0 by omega, show b = 0 by omega]
  exact h

theorem Typical.old_if {a b : ℕ} {w : OpenPath} (hw : ValidDegrees w) :
    Typical (fun r ↦ 0 < a + b → PreparedAll r (.mellin a b :: w)) := by
  by_cases ha : 0 < a + b
  · exact (old (valid_cons.mpr ⟨valid_axis ha, hw⟩)).mono fun _ hr _ ↦ hr
  exact trivial (by simp [ha])

end

end Paley.Arithmetic.MellinBlocks.Radial
