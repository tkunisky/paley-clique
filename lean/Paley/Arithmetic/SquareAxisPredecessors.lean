/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.SquareAxisPriorCoverage
import all Paley.Arithmetic.LocalMonodromyCones
import all Paley.Arithmetic.MonodromyDescent
import Mathlib.Tactic

/-!
An earlier centered-square insertion rules out the exceptional ordinary switch.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Arithmetic.MellinBlocks.SquareAxis

open MonodromyRecord Finset

noncomputable section

variable {u v s y t : MonodromyRecord} {d : ℕ} {side : Bool}

def Earlier (z : MonodromyRecord) :=
  ∃ u d i c f, ∃ w : List (Fin 4), Active u d ∧
    (∀ a, w.head? = some a → oddSign a i ≠ sector c) ∧ ReducedWord w ∧
    PhysicalChain (orient u i c f) w ∧ runWord (orient u i c f) w = z

theorem Active.far_valid (h : Active u d) (hd : 4 ≤ d) (i : Fin 3) (c f : Bool) :
    (farPlan (.mellin i (sector c))).valid (orient u i c f) := by
  rw [farPlan, Plan.valid]
  unfold farMel
  simp only [Arithmetic.minus_eval, Arithmetic.mul_eval, Arithmetic.plus_eval]
  rw [mul_comm, mul_comm _ (12 : ℤ)]
  apply sub_nonneg.mpr
  change 12 * (tt (orient u i c f) - head (orient u i c f) i (sector c)) ≤
    5 * rk (orient u i c f) 0
  rw [Arithmetic.orient_tt h.out.2.1, Arithmetic.orient_center, Arithmetic.orient_rank h.out.2.1]
  exact h.beyond hd

theorem prior_impossible (hy : Cofactor y) (ht : Cofactor t)
    (eq : (switchPlan side).output y + (switchPlan (!side)).output t = 0)
    (h : Earlier y) : False := by
  obtain ⟨r, e, i, c, f, w, hr, first, red, chain, run⟩ := h
  have path := Arithmetic.backward_of_forward red chain (fun a ha ↦ by
    obtain ⟨b,hb,he⟩ := Arithmetic.orient_gain hr.out.2.1 i c f a (first a ha)
    rw [he]
    exact (hr.gain hb).le)
  rw [run] at path
  have hw := Arithmetic.backward_alive hy ht eq path
  by_cases large : 4 ≤ e
  · exact Arithmetic.end_impossible hy ht eq path (.mellin i (sector c))
      (hr.far_valid large i c f) (Arithmetic.mellin_cases hw i c first (.inl rfl))
  obtain ⟨u,hu,rfl⟩ := hr.src
  obtain ⟨z,hz⟩ := covered_prior (f := f) (i := i) (c := c) hw
    (by rw [List.getLast?_reverse]; exact first) hr.big (by omega)
  refine prior_sound (r := u) (s := t) (side := side) (w := w.reverse) (d := e)
    (i := i) (c := c) (f := f) hu ht ?_ (z := z) hz ?_
  · rw [List.reverse_reverse]
    exact ⟨Arithmetic.chain_start chain, Arithmetic.forward_valid chain (switchPlan side)
      (Arithmetic.switch_valid _ _) 0⟩
  rw [predecessor, List.reverse_reverse, Plan.output, Arithmetic.walk_output, run]
  exact eq

theorem earlier_no_match (hv : Cofactor v) (hs : Cofactor s)
    (eq : opOrdinary v 3 = opMellin s 2) (prior : Earlier v ∨ Earlier s) : False := by
  rcases prior with h | h
  · apply prior_impossible (side := true) hv hs _ h
    apply MonodromyRecord.ext
    funext y
    simp [switchPlan, Plan.output, eq]
  · apply prior_impossible (side := false) hs hv _ h
    apply MonodromyRecord.ext
    funext y
    simp [switchPlan, Plan.output, eq]

end

end Paley.Arithmetic.MellinBlocks.SquareAxis
