/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.MellinBlocksAxis
import all Paley.Arithmetic.MonodromyDescent
import Mathlib.Tactic

/-!
Finite-gap inequalities for a change of sign or of central mark.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Arithmetic.MellinBlocks

open MonodromyRecord Finset

noncomputable section

open AppendixAAdmissible AppendixACofactor AppendixAPermTransport StabilizerStripping

namespace HasAxis

open MellinBlocks.Frame

variable {r s : MonodromyRecord} {d e : ℕ}

theorem total_eq (hr : HasAxis r d) (P : Frame) (he : P.put r = s) : tt s = tt r := by
  rw [← he, tt, tt, P.size_put hr.out.2.1, Frame.put, extra_opTwist]

theorem mask (hr : HasAxis r d) (hs : HasAxis s e) (b : Bool) (he : opMask r b true = s) :
    False := by
  let P : Frame := ⟨1, orientFlip true b, evenFlip_orientFlip ..⟩
  have h : P.put r = s := (opMask_eq_opTwist r b true).symm.trans he
  have t := hr.total_eq P h
  have u : head s 1 1 = head r 1 0 := by rw [← h]; exact P.head_put r 1 0
  have u' : head s 1 0 = head r 1 1 := by rw [← h]; exact P.head_put r 1 1
  have v : part s 1 1 = part r 1 0 := by rw [← h]; exact P.part_put r 1 0
  have c : 2 * head r 1 0 + 2 * head s 1 0 ≤ rk r 0 := by
    have b1 := part_sum hr.out.1 1
    rw [hr.out.2.1] at b1
    linarith only [hr.half, hs.half, b1, u, u', v]
  have e0 : part r 0 0 + part s 0 0 + part r 2 0 + part s 2 0 ≤ 3 * rk r 0 := by
    rw [← h]
    have h2 := hr.out.2.1 2
    cases b
    · have s0 : part (P.put r) 0 0 = part r 0 0 := P.part_put r 0 0
      have s2 : part (P.put r) 2 0 = part r 2 1 := P.part_put r 2 1
      linarith only [part_le hr.out.1 0 0, part_sum hr.out.1 2, h2, s0, s2]
    have s0 : part (P.put r) 0 0 = part r 0 1 := P.part_put r 0 1
    have s2 : part (P.put r) 2 0 = part r 2 0 := P.part_put r 2 0
    linarith only [part_sum hr.out.1 0, part_le hr.out.1 2 0, h2, s0, s2]
  have a := hr.abs
  have a' := hs.abs
  rw [D', t] at a'
  rw [D'] at a
  linarith only [a, a', c, e0, show rk r 0 < tt r by exact lt_add_of_pos_right _ hr.out.2.2.1]

theorem opposite (hr : HasAxis r d) (hs : HasAxis s e)
    (he : (reflection false true).put r = s) : False := by
  let P := reflection false true
  have s1 : head s 1 0 = head r 0 0 := by rw [← he]; exact P.head_put r 0 0
  have s0 : part s 0 0 = part r 1 1 := by rw [← he]; exact P.part_put r 1 1
  have s2 : part s 2 0 = part r 2 1 := by rw [← he]; exact P.part_put r 2 1
  have a := hr.tilt
  have a' := hs.abs
  rw [D', hr.total_eq _ he, s1, s0, s2] at a'
  rw [D'] at a
  have h1 := part_sum hr.out.1 1
  have h2 := part_sum hr.out.1 2
  rw [hr.out.2.1] at h1 h2
  linarith only [a, a', part_le hr.out.1 0 0, h1, h2, head_part hr.out.1 1 0,
    show rk r 0 < tt r by exact lt_add_of_pos_right _ hr.out.2.2.1]

theorem reflected (hr : HasAxis r d) (hs : HasAxis s e)
    (he : (reflection true true).put r = s) (hd : 3 ≤ d) : False := by
  let P := reflection true true
  have s1 : head s 1 0 = head r 0 1 := by rw [← he]; exact P.head_put r 0 1
  have s0 : part s 0 0 = part r 1 1 := by rw [← he]; exact P.part_put r 1 1
  have s2 (f : ℕ → ℤ) : tally s 2 0 f = tally r 2 0 f := by
    rw [← he]
    exact P.tally_put r 2 0 f
  have u0 : part r 0 0 + head s 1 0 ≤ rk r 0 := by
    rw [s1]
    exact (add_le_add_right (head_part hr.out.1 0 1) _).trans (part_sum hr.out.1 0)
  have u1 : part s 0 0 + head r 1 0 ≤ rk r 0 := by
    rw [s0, add_comm, ← hr.out.2.1 1]
    exact (add_le_add_left (head_part hr.out.1 1 0) _).trans (part_sum hr.out.1 1)
  have u2 : part r 2 0 ≤ rk r 0 := (part_le hr.out.1 2 0).trans_eq (hr.out.2.1 2)
  have u3 : head s 1 0 ≤ D' r := by
    rw [s1]
    have hp := Arithmetic.physical_even hr.out.2.2.2 2
    rw [eval_parabolic] at hp
    change 0 ≤ tt r - (head r 0 1 + head r 1 0 + head r 2 1) at hp
    have hn : 0 ≤ head r 2 1 := by
      apply eval_nonneg hr.out.1
      rintro (_ | ⟨j,a,n⟩)
      · exact le_rfl
      simp only [heads]
      split <;> decide
    unfold D'
    omega
  have ht : rk r 0 < tt r := lt_add_of_pos_right _ hr.out.2.2.1
  have hD : D' s = tt r - head s 1 0 := by rw [D', hr.total_eq _ he]
  have hD' : D' r = tt r - head r 1 0 := rfl
  have upper : part r 0 0 + part s 0 0 + part r 2 0 < 2 * D' r + 2 * D' s := by
    linarith only [u0, u1, u2, u3, ht, hD, hD']
  rcases (show 3 ≤ e ∨ e = 2 by have := hs.big; omega) with hh | rfl
  · have te : part s 2 0 = part r 2 0 := s2 _
    linarith only [hr.large hd, hs.large hh, te, upper]
  rcases hd.eq_or_lt with rfl | h4
  · have e0 : tally s 0 0 delta = tally r 1 1 delta := by rw [← he]; exact P.tally_put r 1 1 _
    have b := hs.double rfl
    rw [e0, s2] at b
    linarith only [hr.triple rfl, b, hr.correction rfl, u0, upper, ht, hD]
  have b := hs.near rfl
  rw [s2] at b
  linarith only [b, hr.far h4, upper]

theorem reflected_needed (hr : HasAxis r d) (hs : HasAxis s e)
    (he : (reflection true true).put r = s) :
    d = 2 ∧ e = 2 ∧ r.eval (oscSinTest 0 0) = 0 := by
  have h : (reflection true true).put s = r := by rw [← he, reflect_inverse]
  have hd : d = 2 := by
    have := hr.big
    have : ¬ 3 ≤ d := hr.reflected hs he
    omega
  have hh : e = 2 := by
    have := hs.big
    have : ¬ 3 ≤ e := hs.reflected hr h
    omega
  refine ⟨hd, hh, ?_⟩
  have hep : tally s 1 1 (fun n ↦ osc n) = tally r 0 0 (fun n ↦ osc n) := by
    rw [← he]
    exact (reflection true true).tally_put r 0 0 _
  have os : countAt 0 0 (fun n ↦ osc n) = oscSinTest 0 0 := by
    funext x
    cases x <;> simp [countAt, oscSinTest]
  rw [← os]
  exact hep.symm.trans (hs.sine hh)

theorem finite (hr : HasAxis r d) (hs : HasAxis s e)
    {P : Frame} (hn : P.Normal) (he : P.put r = s) :
    (d = 2 ∧ e = 2 ∧ r.eval (oscSinTest 0 0) = 0) ∨
      (reflection false false).put r = s := by
  rcases hn.cases r with ⟨b, h⟩ | ⟨a, b, h⟩
  · exact (hr.mask hs b (h.symm.trans he)).elim
  rw [h] at he
  cases a <;> cases b
  · exact .inr he
  · exact (hr.opposite hs he).elim
  · exact (hs.opposite hr (by rw [← he, reflect_inverse])).elim
  exact .inl (hr.reflected_needed hs he)

end HasAxis

end

end Paley.Arithmetic.MellinBlocks
