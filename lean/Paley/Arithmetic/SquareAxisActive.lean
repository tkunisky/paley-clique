/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.SquareAxisRank
public import Paley.Arithmetic.RadialActive
import all Paley.Arithmetic.LocalMonodromyCones
import all Paley.Arithmetic.MonodromyDescent
import Mathlib.Tactic

/-!
Bounds on rank and endpoint weights for the centered square.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Arithmetic.MellinBlocks.SquareAxis

open MonodromyRecord Finset
open Radial (grid grid_abs_bound)

noncomputable section

variable {r s : MonodromyRecord} {d : ℕ}

structure Active (r : MonodromyRecord) (d : ℕ) : Prop where
  out : Cofactor r
  big : 2 ≤ d
  src : ∃ u, Cofactor u ∧ op u d = r

namespace Active

variable (h : Active r d)
include h

theorem abs : 3 * D' r ≤ part r 0 0 + part r 2 0 := by
  obtain ⟨u, hu, rfl⟩ := h.src
  exact abs_three hu h.big

theorem large (hd : 3 ≤ d) : 4 * D' r ≤ part r 0 0 + part r 2 0 := by
  obtain ⟨u, hu, rfl⟩ := h.src
  apply lower hu
  nlinarith [show (3 : ℤ) ≤ d by omega, show ((d % 2 : ℕ) : ℤ) ≤ 1 by omega]

theorem beyond (hd : 4 ≤ d) : 12 * D' r ≤ 5 * rk r 0 := by
  obtain ⟨u, hu, rfl⟩ := h.src
  have ht : 5 * D' (op u d) ≤ 2 * rk (op u d) 0 := by
    apply rank_from hu _ h.out.1
    nlinarith [show (4 : ℤ) ≤ d by omega, show ((d % 2 : ℕ) : ℤ) ≤ 1 by omega]
  linarith only [ht, Arithmetic.dim_nonneg h.out.1 h.out.2.2.2]

theorem far (hd : 3 ≤ d) :
    2 * D' r ≤ part r 0 0 + (part r 2 0 - tally r 2 0 (fun n ↦ dist8 n)) := by
  obtain ⟨u, hu, rfl⟩ := h.src
  have hb (w : ℤ) :
      2 * d ≤ ∑ j ∈ range d, farCost (w + 6 * j - 3 * (d - 1 : ℤ)) := by
    apply le_trans (b := ∑ j ∈ range d, (|w - 2 + 6 * j - 3 * (d - 1 : ℤ)| - 2))
    · rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
      have h' := grid_abs_bound d (w-2)
      nlinarith [show (3 : ℤ) ≤ d by omega, show ((d % 2 : ℕ) : ℤ) ≤ 1 by omega]
    apply sum_le_sum
    intro i _
    unfold farCost dist8
    rw [abs_eq_max_neg]
    split <;> omega
  have ht := apply_grid hb hu (fun n ↦ n) (fun n ↦ n - dist8 n) (by decide)
    (fun _ _ ↦ by unfold farCost; split <;> omega) (fun _ _ ↦ by unfold farCost; split <;> omega)
  rw [tally_sub] at ht
  exact ht

theorem tilt : D' r ≤ part r 0 0 - 2 * head r 0 0 + part r 2 0 := by
  linarith only [h.abs, first_le h.out]

theorem gain_large (hd : 3 ≤ d) {a : Fin 4} (ha : oddSign a 1 = 1) :
    0 < transportGain r a := by
  have ht := part_le h.out.1 2 0
  have hh := part_sum h.out.1 1
  rw [h.out.2.1 2] at ht
  rw [h.out.2.1 1] at hh
  have hr : 2 * D' r ≤ rk r 0 := by
    linarith only [ht, h.large hd, part_le h.out.1 0 0]
  have he : head r 0 (oddSign a 0) + head r 2 (oddSign a 2) ≤ D' r := by
    rcases (show ∀ a, oddSign a 1 = 1 → a = 1 ∨ a = 3 by decide) a ha with rfl | rfl
    · exact parabolic_heads h.out.2.2.2
    have h' := Arithmetic.physical_even h.out.2.2.2 2
    rw [eval_parabolic] at h'
    change 0 ≤ tt r - (head r 0 1 + head r 1 0 + head r 2 1) at h'
    change head r 0 1 + head r 2 1 ≤ tt r - head r 1 0
    omega
  rw [transportGain_eq_conference, opConference, eval_parabolic, ha]
  have hm : head r 1 1 < D' r := by
    unfold D' tt
    linarith only [hh, head_part h.out.1 1 0, head_part h.out.1 1 1, h.out.2.2.1]
  have hlt : rk r 0 < tt r := lt_add_of_pos_right _ h.out.2.2.1
  omega

end Active

end

end Paley.Arithmetic.MellinBlocks.SquareAxis
