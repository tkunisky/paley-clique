/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.SquareAxisSmall
public import Paley.Arithmetic.RadialMasks
import all Paley.Arithmetic.LocalMonodromyCones
import all Paley.Arithmetic.MonodromyDescent
import Mathlib.Tactic

/-!
Exclude a mask between a centered square and a Mellin axis.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Arithmetic.MellinBlocks.SquareAxis

open MonodromyRecord Finset
open Radial (Wide mask_size wide_old)

noncomputable section

open AppendixAAdmissible AppendixACofactor AppendixAPermTransport StabilizerStripping
open MellinBlocks.Frame

variable {r s : MonodromyRecord} {d e : ℕ}

theorem mask_wide (hr : Active r d) (hs : Wide s) (b : Bool)
    (he : opMask r b true = s) : False := by
  obtain ⟨a, t⟩ := mask_size hr.out b he
  unfold Wide at hs
  linarith only [a,t,hr.abs,hs]

theorem mask_old (hr : Active r d) (hs : HasAxis s e) (b : Bool)
    (he : opMask r b true = s) : False := by
  by_cases h4 : 4 ≤ e
  · exact mask_wide hr (wide_old hs h4) b he
  rcases hr.big.eq_or_lt with rfl | ht
  · obtain ⟨x,hx,rfl⟩ := hr.src
    obtain ⟨y,hy,rfl⟩ := hs.src
    have h : orient (op x 2) 1 true b = opMellin y e := by
      rw [orient_eq_opTwist, Equiv.swap_self]
      rw [opMask_eq_opTwist] at he
      exact he
    rcases (show e = 2 ∨ e = 3 by have := hs.big; omega) with rfl|rfl <;> cases b
    · exact small_sound hx hy small_2110_ok h
    · exact small_sound hx hy small_2111_ok h
    · exact small_sound hx hy small_3110_ok h
    exact small_sound hx hy small_3111_ok h
  obtain ⟨a, t⟩ := mask_size hr.out b he
  let P : Frame := ⟨1, orientFlip true b, evenFlip_orientFlip ..⟩
  have h : P.put r = s := (opMask_eq_opTwist r b true).symm.trans he
  have hu : head s 1 1 = head r 1 0 := by rw [← h]; exact P.head_put r 1 0
  have hv : part s 1 1 = part r 1 0 := by rw [← h]; exact P.part_put r 1 0
  have h' : rk r 0 < 2 * D' r := by
    unfold D'
    linarith only [hu, hv, hs.half, hr.out.2.1 1, part_le hr.out.1 1 0,
      show rk r 0 < tt r from lt_add_of_pos_right _ hr.out.2.2.1]
  linarith only [a,t,h',hr.large ht,hs.abs]

end

end Paley.Arithmetic.MellinBlocks.SquareAxis
