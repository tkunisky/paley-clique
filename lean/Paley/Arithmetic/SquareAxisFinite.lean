/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.SquareAxisReflections
public import Paley.Arithmetic.RadialFinite
import all Paley.Arithmetic.LocalMonodromyCones

import Mathlib.Tactic

/-!
Reduce every unstabilized finite gap to one reflection.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Arithmetic.MellinBlocks.SquareAxis

open MonodromyRecord Finset
open Radial (Tilt Wide opposite)

noncomputable section

open AppendixAAdmissible AppendixACofactor AppendixAPermTransport StabilizerStripping
open MellinBlocks.Frame

variable {r s : MonodromyRecord} {d e : ℕ}

abbrev Other (s : MonodromyRecord) (e : ℕ) := HasAxis s e ∨ Radial.Active s e ∨ Active s e

theorem Other.out (h : Other s e) : Cofactor s :=
  h.elim HasAxis.out (Or.elim · Radial.Active.out Active.out)

theorem Other.tilt (h : Other s e) : Tilt s :=
  h.elim HasAxis.tilt (Or.elim · Radial.Active.tilt Active.tilt)

theorem Other.abs (h : Other s e) : 2 * D' s ≤ part s 0 0 + part s 2 0 :=
  h.elim HasAxis.abs (Or.elim · Radial.two two)

theorem Other.gain (h : Other s e) {P : Frame} {a : Fin 4} (ha : ¬P.fixes a) :
    0 < transportGain (P.put s) a := by
  rcases h with h|h
  · obtain ⟨u, hu, rfl⟩ := h.src
    exact P.gain hu h.big ha
  exact h.elim (fun h ↦ h.gain_frame ha) (fun h ↦ h.gain_frame ha)

theorem wide (h : Radial.Active s e ∨ Active s e) : Wide s :=
  h.elim Radial.Active.abs Active.abs

theorem finite (hr : Active r d) (hs : Other s e) {P : Frame} (hn : P.Normal)
    (he : P.put r = s) : (reflection false false).put r = s := by
  rcases hn.cases r with ⟨b, h⟩ | ⟨a, b, h⟩
  · have eq := h.symm.trans he
    rcases hs with hs|hs
    · exact (mask_old hr hs b eq).elim
    exact (mask_wide hr (wide hs) b eq).elim
  rw [h] at he
  cases a <;> cases b
  · exact he
  · exact (opposite hr.out hr.tilt (Other.abs hs) he).elim
  · exact (opposite (Other.out hs) (Other.tilt hs) (two hr) (by
      rw [← he, reflect_inverse])).elim
  rcases hs with hs|hs
  · exact (reflected_old hr hs he).elim
  exact (both_wide hr (wide hs) he).elim

theorem reflect (hr : Active r d) (hs : Other s e) (he : (reflection true true).put r = s) :
    False := by
  rcases hs with hs|hs
  · exact reflected_old hr hs he
  exact both_wide hr (wide hs) he

end

end Paley.Arithmetic.MellinBlocks.SquareAxis
