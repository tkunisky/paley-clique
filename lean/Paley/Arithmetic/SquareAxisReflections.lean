/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.SquareAxisMasks
public import Paley.Arithmetic.RadialReflections
import all Paley.Arithmetic.LocalMonodromyCones
import all Paley.Arithmetic.MonodromyDescent
import Mathlib.Tactic

/-!
Exclude the reflected orientation by endpoint weights and two small tests.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Arithmetic.MellinBlocks.SquareAxis

open MonodromyRecord Finset
open Radial (Wide sizes shared wide_old)

noncomputable section

open AppendixAAdmissible AppendixACofactor AppendixAPermTransport StabilizerStripping
open MellinBlocks.Frame

variable {r s : MonodromyRecord} {d e : ℕ}

theorem two (hr : Active r d) : 2 * D' r ≤ part r 0 0 + part r 2 0 := by
  linarith only [hr.abs, Arithmetic.dim_nonneg hr.out.1 hr.out.2.2.2]

theorem both_wide (hr : Active r d) (hs : Wide s) (he : (reflection true true).put r = s) :
    False := by
  have h2 : part s 2 0 = part r 2 0 := shared he _
  obtain ⟨h,h'⟩ := sizes hr.out he
  have hp := (part_le hr.out.1 2 0).trans_eq (hr.out.2.1 2)
  unfold Wide at hs
  linarith only [h,h',h2,hp,hr.abs,hs]

theorem reflected_old (hr : Active r d) (hs : HasAxis s e)
    (he : (reflection true true).put r = s) : False := by
  by_cases h4 : 4 ≤ e
  · exact both_wide hr (wide_old hs h4) he
  rcases hr.big.eq_or_lt with rfl | h3
  · obtain ⟨x,hx,rfl⟩ := hr.src
    obtain ⟨y,hy,rfl⟩ := hs.src
    have h : orient (op x 2) 0 true true = opMellin y e := by
      rw [orient_eq_opTwist, Equiv.swap_comm]
      exact he
    rcases (show e = 2 ∨ e = 3 by have := hs.big; omega) with rfl|rfl
    · exact small_sound hx hy small_2011_ok h
    exact small_sound hx hy small_3011_ok h
  have hu := (sizes hr.out he).2
  rcases hs.big.eq_or_lt with rfl|ht
  · have t := hs.near rfl
    rw [shared he] at t
    linarith only [t, hr.far h3, hu]
  have h2 : part s 2 0 = part r 2 0 := shared he _
  linarith only [hr.large h3, hs.large ht, part_nonneg hr.out.1 0 0, h2, hu]

end

end Paley.Arithmetic.MellinBlocks.SquareAxis
