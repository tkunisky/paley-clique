/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.RadialRobust
import all Paley.Arithmetic.LocalMonodromyCones

import Mathlib.Tactic

/-!
Finite systems of tests. For each fixed word the cost is independent of the field and seed.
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
variable {d b : ℕ} {M : ℤ} {z y : Test}

def Typical (P : MonodromyRecord → Prop) : Prop :=
  ∃ xs : List Test, (∀ y ∈ xs, Robust y) ∧
    ∀ r : MonodromyRecord, (∀ y ∈ xs, r.eval y ≠ 0) → P r

namespace Typical

variable {P Q : MonodromyRecord → Prop}

theorem choose_cutoff {xs : List Test} (h : ∀ y ∈ xs, Robust y) :
    ∃ b, ∀ y ∈ xs, OscillatoryOrAffineTail b y := by
  induction xs with
  | nil => exact ⟨0, by simp⟩
  | cons x xs ih =>
    obtain ⟨a, ha⟩ := (h x List.mem_cons_self).wave
    obtain ⟨b, hb⟩ := ih (fun _ hv ↦ h _ (List.mem_cons_of_mem _ hv))
    refine ⟨max a b, fun y hy ↦ ?_⟩
    rcases List.mem_cons.mp hy with rfl | hv
    · exact ha.mono (le_max_left _ _)
    exact (hb y hv).mono (le_max_right _ _)

theorem prepare (h : Typical P) :
    ∃ B : ℕ, ∀ r, ∃ s, Route r s B ∧ P s := by
  obtain ⟨xs, hx, he⟩ := h
  obtain ⟨b, hb⟩ := choose_cutoff hx
  refine ⟨24 * (4 * (b + 8 + 2) + 6) + xs.length, fun r ↦ ?_⟩
  have hd : Detects (directions (b + 8)) xs :=
    fun y hy ↦ detects_periodic (hb y hy) (hx y hy).seen
  have ht : Variation (fun s ↦ ∃ k, Perturb (directions (b + 8)) r s k ∧ k ≤ xs.length) xs :=
    variation_of_directions (u := r) hd fun _ k p hk ↦ ⟨k, p, hk⟩
  obtain ⟨s, ⟨k, hs, hk⟩, hp⟩ := ht.select
  exact ⟨s, (directions_budget _ hs).weaken (Nat.add_le_add_left hk _), he s hp⟩

theorem mono (hp : Typical P) (h : ∀ r, P r → Q r) : Typical Q := by
  obtain ⟨xs, hx, he⟩ := hp
  exact ⟨xs, hx, fun r hr ↦ h r (he r hr)⟩

theorem trivial (h : ∀ r, P r) : Typical P := ⟨[], by simp, fun r _ ↦ h r⟩

theorem and (hp : Typical P) (hq : Typical Q) : Typical (fun r ↦ P r ∧ Q r) := by
  obtain ⟨xs, hx, he⟩ := hp
  obtain ⟨ys, hy, hf⟩ := hq
  exact ⟨xs ++ ys, fun y h ↦ (List.mem_append.mp h).elim (hx y) (hy y),
    fun r hr ↦ ⟨he r fun y h ↦ hr y (List.mem_append_left _ h),
      hf r fun y h ↦ hr y (List.mem_append_right _ h)⟩⟩

theorem all {α : Type} {xs : List α} {Q : MonodromyRecord → α → Prop}
    (h : ∀ i ∈ xs, Typical (fun r ↦ Q r i)) : Typical (fun r ↦ ∀ i ∈ xs, Q r i) := by
  induction xs with
  | nil => exact trivial (by simp)
  | cons x xs ih =>
    refine ((h x List.mem_cons_self).and (ih fun i hi ↦ h i (List.mem_cons_of_mem _ hi))).mono ?_
    intro r hr i hi
    rcases List.mem_cons.mp hi with rfl | hv
    · exact hr.1
    exact hr.2 i hv

theorem every {α : Type} [Finite α] {Q : MonodromyRecord → α → Prop}
    (h : ∀ i, Typical (fun r ↦ Q r i)) : Typical (fun r ↦ ∀ i, Q r i) := by
  let := Fintype.ofFinite α
  have hh := all (Q := Q) (xs := (univ : Finset α).toList) fun i _ ↦ h i
  exact hh.mono fun r hr i ↦ hr i (by simp)

theorem test (h : Robust y) : Typical (fun r ↦ r.eval y ≠ 0) :=
  ⟨[y], by simpa using h, fun _ hr ↦ hr _ List.mem_cons_self⟩

theorem path (hp : Typical P) {w : OpenPath} (hw : ValidDegrees w) :
    Typical (fun r ↦ P (applyOpenPath r w)) := by
  obtain ⟨xs, hx, he⟩ := hp
  refine ⟨xs.map (pullbackOpenPath w), ?_, fun r hr ↦ he _ fun y hy ↦ ?_⟩
  · intro z hz
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hz
    exact (hx y hy).path hw
  rw [← eval_pullbackOpenPath]
  exact hr _ (List.mem_map_of_mem hy)

theorem radial (hp : Typical P) (hd : 1 ≤ d) : Typical (fun r ↦ P (op r d)) := by
  obtain ⟨xs, hx, he⟩ := hp
  refine ⟨xs.map (pull d), ?_, fun r hr ↦ he _ fun y hy ↦ hr _ (List.mem_map_of_mem hy)⟩
  intro z hz
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hz
  exact (hx y hy).radial hd

theorem old {w : OpenPath} (hw : ValidDegrees w) : Typical (fun r ↦ PreparedAll r w) := by
  have h₁ : Typical (fun r ↦ Prepared r w) := by
    apply all
    intro v hv
    exact (test Robust.signed).path (trial_spec hw v hv).1
  have h₂ : Typical (fun r ↦ ∀ p ∈ checks w, (applyOpenPath r p.1).eval p.2 ≠ 0) := by
    apply all
    intro p hp
    obtain ⟨hv, hy, -⟩ := checks_spec hw p hp
    exact (test (.visible hy)).path hv
  exact (h₁.and h₂).mono fun _ hr ↦ ⟨hr.1, hr.2⟩

theorem beforeOrd : Typical (fun r ↦ ∀ a i c, r.eval (firstTest a i c) ≠ 0) := by
  apply every; intro a
  apply every; intro i
  apply every; intro c
  exact test (.visible (first_visible a i c))

end Typical

end

end Paley.Arithmetic.MellinBlocks.Radial
