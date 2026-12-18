/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.RadialMasks
import all Paley.Arithmetic.LocalMonodromyCones
import all Paley.Arithmetic.MonodromyDescent
import Mathlib.Tactic

/-!
A reflection cannot identify a cubic output with a different active axis.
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

theorem two (hr : Active r d) : 2 * D' r ≤ part r 0 0 + part r 2 0 := by
  linarith only [hr.abs, Arithmetic.dim_nonneg hr.out.1 hr.out.2.2.2]

theorem opposite (hr : Cofactor r) (ht : Tilt r)
    (hs : 2 * D' s ≤ part s 0 0 + part s 2 0)
    (he : (reflection false true).put r = s) : False := by
  let P := reflection false true
  have s1 : head s 1 0 = head r 0 0 := by rw [← he]; exact P.head_put r 0 0
  have s0 : part s 0 0 = part r 1 1 := by rw [← he]; exact P.part_put r 1 1
  have s2 : part s 2 0 = part r 2 1 := by rw [← he]; exact P.part_put r 2 1
  have a := ht
  unfold Tilt at a
  have a' := hs
  rw [D', total_eq hr _ he, s1, s0, s2] at a'
  rw [D'] at a
  have h1 := part_sum hr.1 1
  have h2 := part_sum hr.1 2
  rw [hr.2.1] at h1 h2
  linarith only [a, a', part_le hr.1 0 0, h1, h2, head_part hr.1 1 0,
    show rk r 0 < tt r by exact lt_add_of_pos_right _ hr.2.2.1]

theorem sizes (hr : Cofactor r) (he : (reflection true true).put r = s) :
    rk r 0 < D' r + D' s ∧
    part r 0 0 + part s 0 0 + part r 2 0 < 2 * D' r + 2 * D' s := by
  let P := reflection true true
  have s1 : head s 1 0 = head r 0 1 := by rw [← he]; exact P.head_put r 0 1
  have s0 : part s 0 0 = part r 1 1 := by rw [← he]; exact P.part_put r 1 1
  have u0 : part r 0 0 + head s 1 0 ≤ rk r 0 := by
    rw [s1]
    exact (add_le_add_right (head_part hr.1 0 1) _).trans (part_sum hr.1 0)
  have u1 : part s 0 0 + head r 1 0 ≤ rk r 0 := by
    rw [s0, add_comm, ← hr.2.1 1]
    exact (add_le_add_left (head_part hr.1 1 0) _).trans (part_sum hr.1 1)
  have u2 : part r 2 0 ≤ rk r 0 := (part_le hr.1 2 0).trans_eq (hr.2.1 2)
  have u3 : head s 1 0 ≤ D' r := by
    rw [s1]
    have hp := Arithmetic.physical_even hr.2.2.2 2
    rw [eval_parabolic] at hp
    change 0 ≤ tt r - (head r 0 1 + head r 1 0 + head r 2 1) at hp
    have hn : 0 ≤ head r 2 1 := by
      apply eval_nonneg hr.1
      rintro (_ | ⟨j,a,n⟩)
      · exact le_rfl
      simp only [heads]
      split <;> decide
    unfold D'
    omega
  have ht : rk r 0 < tt r := lt_add_of_pos_right _ hr.2.2.1
  have hD : D' s = tt r - head s 1 0 := by rw [D', total_eq hr _ he]
  have hD' : D' r = tt r - head r 1 0 := rfl
  omega

theorem shared (he : (reflection true true).put r = s) (f : ℕ → ℤ) :
    tally s 2 0 f = tally r 2 0 f := by
  rw [← he]
  exact (reflection true true).tally_put r 2 0 _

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

end Paley.Arithmetic.MellinBlocks.Radial
