/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.MellinBlocksVisible
public import Paley.Arithmetic.MellinBlocksPlan

import Mathlib.Tactic

/-!
Additional tests for the three kinds of gaps with an ordinary end
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Arithmetic.MellinBlocks

open MonodromyRecord Finset

noncomputable section

open AppendixAAdmissible AppendixACofactor AppendixAPermTransport StabilizerStripping
open AppendixAUnified AppendixAPreparation
open AppendixAWeil AppendixAWeil.QuadraticVariation

abbrev Check := OpenPath × Test

def mixedAt (a b n : ℕ) : List Check :=
  [false, true].map fun inv ↦
    (lead a b ++ (drift inv n).map .det, mellinPullback 2 r2DivAtomTest)

def singletons : List Check :=
  (List.finRange 3).flatMap fun i ↦ [false, true].map fun c ↦ ([], point i (sector c) 0)

def gains (d : ℕ) : List Check :=
  (List.finRange 4).map fun a ↦ ([.ordinary d], parabolic (oddSign a))

def checksAt (k : ℕ) : OpenLetter → List Check
  | .det _ => []
  | .ordinary d => singletons ++ gains d
  | .mellin a b => (List.range (k + 1)).flatMap (mixedAt a b)

def checks : OpenPath → List Check
  | [] => []
  | s :: w => checksAt (span w) s ++ (checks w).map fun p ↦ (s :: p.1, p.2)

theorem mixed_length (a b k : ℕ) :
    (checksAt k (.mellin a b)).length = 2 * (k + 1) := by
  have e (v : List ℕ) : (v.flatMap (mixedAt a b)).length = 2 * v.length := by
    induction v with
    | nil => rfl
    | cons n v ih =>
      rw [List.flatMap_cons, List.length_append, ih, List.length_cons,
        show (mixedAt a b n).length = 2 by rfl]
      omega
  rw [checksAt, e, List.length_range]

theorem count_all (w : OpenPath) :
    (trials w).length + (checks w).length + 10 * span w ≤ 10 * w.length := by
  induction w with
  | nil => rfl
  | cons l w ih =>
    rw [trials, checks, List.length_append, List.length_append, List.length_map, List.length_map,
      List.length_cons]
    cases l with
    | det d => simp only [span, choices, checksAt, List.length_nil]; omega
    | ordinary d =>
      rw [show (checksAt (span w) (.ordinary d)).length = 10 by rfl]
      simp only [span, choices, List.length_nil]
      omega
    | mellin a b => simp only [span, choices_length, mixed_length]; omega

theorem checksAt_spec {w : OpenPath} {l : OpenLetter} (hl : ValidDegrees [l])
    (p : Check) (hp : p ∈ checksAt (span w) l) :
    ValidDegrees p.1 ∧ Visible p.2 ∧ wordComplexity p.1 ≤ l.complexity + 2 * wordComplexity w := by
  cases l with
  | det => cases hp
  | ordinary d =>
    rcases List.mem_append.mp hp with hs|hg
    · obtain ⟨i, -, hh⟩ := List.mem_flatMap.mp hs
      obtain ⟨c, -, rfl⟩ := List.mem_map.mp hh
      exact ⟨by simp [ValidDegrees], visible_head i _ (by cases c <;> decide), Nat.zero_le _⟩
    obtain ⟨a, -, rfl⟩ := List.mem_map.mp hg
    exact ⟨hl, visible_gain a, Nat.le_add_right _ _⟩
  | mellin a b =>
    obtain ⟨n, hn, h⟩ := List.mem_flatMap.mp hp
    obtain ⟨inv, -, rfl⟩ := List.mem_map.mp h
    refine ⟨valid_append.mpr ⟨valid_lead a b, valid_det _⟩, visible_mixed, ?_⟩
    simp only [wordComplexity_append, cost_det, drift_length]
    have := span_le w
    have := cost_lead a b
    rw [List.mem_range] at hn
    omega

theorem checks_spec {w : OpenPath} (hw : ValidDegrees w) (p : Check) (hp : p ∈ checks w) :
    ValidDegrees p.1 ∧ Visible p.2 ∧ wordComplexity p.1 ≤ 2 * wordComplexity w := by
  induction w generalizing p with
  | nil => cases hp
  | cons l w ih =>
    obtain ⟨hl, hw'⟩ := valid_cons.mp hw
    rw [wordComplexity_cons]
    rcases List.mem_append.mp hp with h | h
    · obtain ⟨hv, hy, hc⟩ := checksAt_spec hl p h
      exact ⟨hv, hy, by omega⟩
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp h
    obtain ⟨hv, hy, hc⟩ := ih hw' u hu
    exact ⟨valid_cons.mpr ⟨hl, hv⟩, hy, by simp only [wordComplexity_cons]; omega⟩

/-- A single initial record passes the old oscillatory tests and the new affine ones. -/
structure PreparedAll (r : MonodromyRecord) (w : OpenPath) : Prop where
  signed : Prepared r w
  ordinary : ∀ p ∈ checks w, (applyOpenPath r p.1).eval p.2 ≠ 0

namespace PreparedAll

variable {r : MonodromyRecord} {w : OpenPath} {l : OpenLetter} {a b n d : ℕ}

theorem tail (h : PreparedAll r (l :: w)) : PreparedAll (applyOpenLetter r l) w :=
  ⟨h.signed.tail, fun p hp ↦ h.ordinary (l :: p.1, p.2)
    (List.mem_append_right _ (List.mem_map_of_mem hp))⟩

theorem mixed (h : PreparedAll r (.mellin a b :: w)) (hn : n ≤ span w) (inv : Bool) :
    (opMellin (applyOpenPath (applyOpenPath r (lead a b)) ((drift inv n).map .det)) 2).eval
      r2DivAtomTest ≠ 0 := by
  rw [← applyOpenPath_append, ← eval_mellinPullback]
  exact h.ordinary (_, mellinPullback 2 r2DivAtomTest) (List.mem_append_left _
    (List.mem_flatMap.mpr ⟨n, List.mem_range.mpr (by omega), List.mem_map.mpr
      ⟨inv, by cases inv <;> simp, rfl⟩⟩))

theorem head (h : PreparedAll r (.ordinary d :: w)) (i : Fin 3) (c : Bool) :
    r.eval (point i (sector c) 0) ≠ 0 := by
  exact h.ordinary ([], _) (List.mem_append_left _ (List.mem_append_left _
    (List.mem_flatMap.mpr ⟨i, List.mem_finRange _, List.mem_map.mpr
      ⟨c, by cases c <;> simp, rfl⟩⟩)))

theorem gain (h : PreparedAll r (.ordinary d :: w)) (a : Fin 4) :
    transportGain (opOrdinary r d) a ≠ 0 := by
  rw [transportGain_eq_conference]
  exact h.ordinary ([.ordinary d], parabolic (oddSign a)) (List.mem_append_left _
    (List.mem_append_right _ (List.mem_map.mpr ⟨a, List.mem_finRange _, rfl⟩)))

end PreparedAll

theorem prepare_all {w : OpenPath} (hw : AdmissibleChronological w) (r : MonodromyRecord) :
    ∃ s, Route r s (400 * wordComplexity w + 1800) ∧ PreparedAll s w := by
  let n := 2 * wordComplexity w + 3
  let xs := (trials w).map fun u ↦ pullbackOpenPath u sineTest
  let zs := (checks w).map fun p ↦ pullbackOpenPath p.1 p.2
  have hv := validDegrees_of_chronological hw
  have hd : Detects (suite n) (xs ++ zs) := by
    intro y hy
    rcases List.mem_append.mp hy with hx|hz
    · obtain ⟨v, h, rfl⟩ := List.mem_map.mp hx
      exact detects_sine (trial_spec hv v h).1 (trial_spec hv v h).2
    obtain ⟨p, h, rfl⟩ := List.mem_map.mp hz
    obtain ⟨h₁, h₂, h₃⟩ := checks_spec hv p h
    exact h₂.detect h₁ (by unfold n; omega)
  have hlen : (xs ++ zs).length ≤ 10 * wordComplexity w := by
    simp only [List.length_append, xs, zs, List.length_map]
    have := count_all w
    have := length_le_wordComplexity_of_chronological hw
    omega
  have ht : Variation (fun s ↦ ∃ k, Perturb (suite n) r s k ∧ k ≤ 10 * wordComplexity w)
      (xs ++ zs) := variation_of_directions (u := r) hd fun _ k p hk ↦ ⟨k, p, hk.trans hlen⟩
  obtain ⟨s, ⟨k, hs, hk⟩, he⟩ := ht.select
  refine ⟨s, (directions_budget _ hs).weaken (by unfold n; omega), ?_, ?_⟩
  · intro u hu
    rw [← eval_pullbackOpenPath]
    exact he _ (List.mem_append_left _ (List.mem_map_of_mem hu))
  intro p hp
  rw [← eval_pullbackOpenPath]
  exact he _ (List.mem_append_right _ (List.mem_map_of_mem hp))

end

end Paley.Arithmetic.MellinBlocks
