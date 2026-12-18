/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.RadialSmall
import all Paley.Arithmetic.LocalMonodromyCones
import all Paley.Arithmetic.MonodromyDescent
import Mathlib.Tactic

/-!
A flip of the center separates a cubic axis from either type of Mellin axis.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Arithmetic.MellinBlocks.Radial

open MonodromyRecord Finset

noncomputable section

open AppendixAAdmissible AppendixACofactor AppendixAPermTransport StabilizerStripping
open MellinBlocks.Frame

variable {r s : MonodromyRecord} {d e : ℕ}

def Wide (r : MonodromyRecord) := 3 * D' r ≤ part r 0 0 + part r 2 0
def Tilt (r : MonodromyRecord) := D' r ≤ part r 0 0 - 2 * head r 0 0 + part r 2 0

theorem wide_old (h : HasAxis r d) (hd : 4 ≤ d) : Wide r := by
  have ha : 4 * D' r ≤ part r 0 0 + part r 2 0 :=
    h.linear (t := fun w ↦ |w|) (by
      simpa using abs_bound 0 (d := d) (c := 4) (by omega) (.inr rfl)) _ _ (abs_zero)
      (fun _ _ ↦ by simp) (fun _ _ ↦ by simp)
  unfold Wide
  linarith only [ha, Arithmetic.dim_nonneg h.out.1 h.out.2.2.2]

theorem total_eq (hr : Cofactor r) (P : Frame) (he : P.put r = s) : tt s = tt r := by
  rw [← he, tt, tt, P.size_put hr.2.1, Frame.put, extra_opTwist]

theorem mask_size (hr : Cofactor r) (b : Bool) (he : opMask r b true = s) :
    rk r 0 < D' r + D' s ∧
    part r 0 0 + part r 2 0 + (part s 0 0 + part s 2 0) ≤ 3 * rk r 0 := by
  let P : Frame := ⟨1, orientFlip true b, evenFlip_orientFlip ..⟩
  have h : P.put r = s := (opMask_eq_opTwist r b true).symm.trans he
  have t := total_eq hr P h
  have u : head s 1 0 = head r 1 1 := by rw [← h]; exact P.head_put r 1 1
  have c := part_sum hr.1 1
  rw [hr.2.1 1] at c
  constructor
  · rw [D', D', t, u]
    linarith only [c, head_part hr.1 1 0, head_part hr.1 1 1,
      show rk r 0 < tt r from lt_add_of_pos_right _ hr.2.2.1]
  rw [← h]
  have h2 := hr.2.1 2
  cases b
  · have s0 : part (P.put r) 0 0 = part r 0 0 := P.part_put r 0 0
    have s2 : part (P.put r) 2 0 = part r 2 1 := P.part_put r 2 1
    linarith only [part_le hr.1 0 0, part_sum hr.1 2, h2, s0, s2]
  have s0 : part (P.put r) 0 0 = part r 0 1 := P.part_put r 0 1
  have s2 : part (P.put r) 2 0 = part r 2 0 := P.part_put r 2 0
  linarith only [part_sum hr.1 0, part_le hr.1 2 0, h2, s0, s2]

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

end Paley.Arithmetic.MellinBlocks.Radial
