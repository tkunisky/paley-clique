/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.SquareAxisPullback
public import Paley.Arithmetic.RadialLocalCosts
import all Paley.Arithmetic.LocalMonodromyCones

import Mathlib.Tactic

/-!
The existing preparation predicates also pass through a centered-square insertion.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Arithmetic.MellinBlocks.Radial

open MonodromyRecord Finset

noncomputable section

open AppendixAAdmissible AppendixAPreparation

variable {y : Test} {m b d : ℕ} {P : MonodromyRecord → Prop}

theorem Robust.squared : Robust SquareAxis.lastTest :=
  Robust.of_adjusted SquareAxis.last_other fun m hm a ↦ ⟨8, SquareAxis.last_gap m hm a⟩

theorem Robust.square (h : Robust y) (hd : 1 ≤ d) : Robust (SquareAxis.pull d y) :=
  h.back (SquareAxis.op · d) _ (fun _ _ ↦ rfl) (fun ht ↦ ⟨_, SquareAxis.oscillatory hd ht⟩)
    (SquareAxis.other h.linear d) d hd 1 (fun a ↦ SquareAxis.supp a d)

theorem Typical.square (hp : Typical P) (hd : 1 ≤ d) : Typical (fun r ↦ P (SquareAxis.op r d)) := by
  obtain ⟨xs, hx, he⟩ := hp
  refine ⟨xs.map (SquareAxis.pull d), ?_, fun r hr ↦ he _ fun y hy ↦ hr _ (List.mem_map_of_mem hy)⟩
  intro z hz
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hz
  exact (hx y hy).square hd

theorem Limited.square (hp : Limited m b P) (hd : 1 ≤ d) :
    Limited m (b + 1 + 3 * d) (fun r ↦ P (SquareAxis.op r d)) := by
  obtain ⟨xs, hl, hx, he⟩ := hp
  refine ⟨xs.map (SquareAxis.pull d), by simpa using hl, ?_, fun r hr ↦ he _ fun y hy ↦
    hr _ (List.mem_map_of_mem hy)⟩
  intro z hz
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hz
  exact ⟨(hx y hy).1.square hd, SquareAxis.oscillatory hd (hx y hy).2⟩

theorem Limited.squared : Limited 1 8 (fun r ↦ r.eval SquareAxis.lastTest ≠ 0) := by
  have e : (fun x ↦ (1 : ℕ) * SquareAxis.lastTest x - supplement (fun _ ↦ 0) x) =
      SquareAxis.lastTest := by
    funext x
    cases x <;> simp [supplement]
  exact Limited.test .squared (by rw [← e]; exact SquareAxis.last_gap 1 (by decide) _)

end

end Paley.Arithmetic.MellinBlocks.Radial
