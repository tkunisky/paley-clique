/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.RadialWords
import all Paley.Arithmetic.LocalMonodromyCones

import Mathlib.Tactic

/-!
Bounds on the number of tests and the onset of their affine or oscillatory tails.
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
variable {d b m n t : ℕ} {z y : Test}
variable {P Q : MonodromyRecord → Prop}

def Limited (m b : ℕ) (P : MonodromyRecord → Prop) : Prop :=
  ∃ xs : List Test, xs.length ≤ m ∧
    (∀ y ∈ xs, Robust y ∧ OscillatoryOrAffineTail b y) ∧
    ∀ r : MonodromyRecord, (∀ y ∈ xs, r.eval y ≠ 0) → P r

namespace Limited

theorem prepare (h : Limited m b P) (r : MonodromyRecord) :
    ∃ s, Route r s (24 * (4 * (b + 8 + 2) + 6) + m) ∧ P s := by
  obtain ⟨xs, hl, hx, he⟩ := h
  have hd : Detects (directions (b + 8)) xs :=
    fun y hy ↦ detects_periodic (hx y hy).2 (hx y hy).1.seen
  have ht : Variation (fun s ↦ ∃ k, Perturb (directions (b + 8)) r s k ∧ k ≤ m) xs :=
    variation_of_directions (u := r) hd fun _ k p hk ↦ ⟨k, p, hk.trans hl⟩
  obtain ⟨s, ⟨k, hs, hk⟩, hp⟩ := ht.select
  exact ⟨s, (directions_budget _ hs).weaken (Nat.add_le_add_left hk _), he s hp⟩

theorem mono (hp : Limited m b P) (h : ∀ r, P r → Q r) : Limited m b Q := by
  obtain ⟨xs, hl, hx, he⟩ := hp
  exact ⟨xs, hl, hx, fun r hr ↦ h r (he r hr)⟩

theorem weaken (hp : Limited m b P) (hm : m ≤ n) (hb : b ≤ t) : Limited n t P := by
  obtain ⟨xs, hl, hx, he⟩ := hp
  exact ⟨xs, hl.trans hm, fun y hy ↦ ⟨(hx y hy).1, (hx y hy).2.mono hb⟩, he⟩

theorem trivial (h : ∀ r, P r) : Limited m b P := ⟨[], by simp, by simp, fun r _ ↦ h r⟩

theorem and (hp : Limited m b P) (hq : Limited n t Q) :
    Limited (m + n) (max b t) (fun r ↦ P r ∧ Q r) := by
  obtain ⟨xs, hl, hx, he⟩ := hp.weaken le_rfl (le_max_left _ t)
  obtain ⟨ys, hk, hy, hf⟩ := hq.weaken le_rfl (le_max_right b _)
  exact ⟨xs ++ ys, by rw [List.length_append]; omega,
    fun y h ↦ (List.mem_append.mp h).elim (hx y) (hy y),
    fun r hr ↦ ⟨he r fun y h ↦ hr y (List.mem_append_left _ h),
      hf r fun y h ↦ hr y (List.mem_append_right _ h)⟩⟩

theorem all {α : Type} {xs : List α} {U : MonodromyRecord → α → Prop}
    (h : ∀ i ∈ xs, Limited m b (fun r ↦ U r i)) :
    Limited (xs.length * m) b (fun r ↦ ∀ i ∈ xs, U r i) := by
  induction xs with
  | nil => exact trivial (by simp)
  | cons x xs ih =>
    rw [List.length_cons, Nat.succ_mul, add_comm]
    have hu := (h x List.mem_cons_self).and (ih fun i hi ↦ h i (List.mem_cons_of_mem _ hi))
    rw [max_self] at hu
    apply hu.mono
    intro r hr i hi
    rcases List.mem_cons.mp hi with rfl | hv
    · exact hr.1
    exact hr.2 i hv

theorem every {α : Type} [Fintype α] {U : MonodromyRecord → α → Prop}
    (h : ∀ i, Limited m b (fun r ↦ U r i)) :
    Limited (Fintype.card α * m) b (fun r ↦ ∀ i, U r i) := by
  have hh := all (U := U) (xs := (univ : Finset α).toList) fun i _ ↦ h i
  rw [Finset.length_toList, card_univ] at hh
  exact hh.mono fun r hr i ↦ hr i (by simp)

theorem test (h : Robust y) (ht : OscillatoryOrAffineTail b y) :
    Limited 1 b (fun r ↦ r.eval y ≠ 0) :=
  ⟨[y], le_rfl, by simpa using And.intro h ht, fun _ hr ↦ hr _ List.mem_cons_self⟩

theorem path (hp : Limited m b P) {w : OpenPath} (hw : ValidDegrees w) :
    Limited m (b + 2 * wordComplexity w) (fun r ↦ P (applyOpenPath r w)) := by
  obtain ⟨xs, hl, hx, he⟩ := hp
  refine ⟨xs.map (pullbackOpenPath w), by simpa using hl, ?_, fun r hr ↦ he _ fun y hy ↦ ?_⟩
  · intro z hz
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hz
    exact ⟨(hx y hy).1.path hw, pullbackOpenPath_oscOrAffine_of_valid (hx y hy).2 hw⟩
  rw [← eval_pullbackOpenPath]
  exact hr _ (List.mem_map_of_mem hy)

theorem radial (hp : Limited m b P) (hd : 1 ≤ d) :
    Limited m (b + 1 + 3 * d) (fun r ↦ P (op r d)) := by
  obtain ⟨xs, hl, hx, he⟩ := hp
  refine ⟨xs.map (pull d), by simpa using hl, ?_, fun r hr ↦ he _ fun y hy ↦
    hr _ (List.mem_map_of_mem hy)⟩
  intro z hz
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hz
  exact ⟨(hx y hy).1.radial hd, oscillatory hd (hx y hy).2⟩

end Limited

end

end Paley.Arithmetic.MellinBlocks.Radial
