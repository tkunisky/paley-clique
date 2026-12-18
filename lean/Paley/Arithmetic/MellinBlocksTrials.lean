/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.MellinBlocksSine
import Mathlib.Tactic

/-!
A linear list of tests for the gaps in chronological order.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Arithmetic.MellinBlocks

open MonodromyRecord Finset

noncomputable section

open AppendixAAdmissible AppendixACofactor AppendixAPermTransport StabilizerStripping
open AppendixAUnified AppendixAPreparation

theorem valid_append {u v : OpenPath} :
    ValidDegrees (u ++ v) ↔ ValidDegrees u ∧ ValidDegrees v := by
  unfold ValidDegrees
  simp only [List.mem_append]
  grind

theorem valid_cons {l : OpenLetter} {w : OpenPath} :
    ValidDegrees (l :: w) ↔ ValidDegrees [l] ∧ ValidDegrees w := valid_append (u := [l])

theorem valid_det (g : List DetLetter) : ValidDegrees (g.map .det) := by
  simp [ValidDegrees]

theorem cost_det (g : List DetLetter) : wordComplexity (g.map .det) = g.length := by
  induction g with
  | nil => rfl
  | cons l g ih =>
    simp only [List.map_cons, wordComplexity_cons, OpenLetter.complexity, ih, List.length_cons]
    omega

def span : OpenPath → ℕ
  | .det _ :: w => span w + 1
  | _ => 0

theorem span_det (g : List DetLetter) (w : OpenPath) :
    span (g.map .det ++ w) = g.length + span w := by
  induction g with
  | nil => simp
  | cons l g ih => simp only [List.map_cons, List.cons_append, span, ih, List.length_cons]; omega

theorem span_le (w : OpenPath) : span w ≤ wordComplexity w := by
  induction w with
  | nil => exact le_rfl
  | cons s w ih =>
    rw [wordComplexity_cons]
    cases s <;> simp only [span, OpenLetter.complexity] <;> omega

/-- The subpath before the last active signed axis. -/
def lead (a b : ℕ) : OpenPath :=
  if 0 < b then (if 0 < a then [.mellin a 0] else []) ++ [.det (.mask true false)]
  else []

theorem valid_lead (a b : ℕ) : ValidDegrees (lead a b) := by
  unfold lead
  split_ifs <;> simp [ValidDegrees]
  omega

theorem cost_lead (a b : ℕ) :
    wordComplexity (lead a b) ≤ (OpenLetter.mellin a b).complexity := by
  unfold lead
  split_ifs <;> simp_all [wordComplexity, OpenLetter.complexity]

def drift (inv : Bool) : ℕ → List DetLetter
  | 0 => []
  | n + 1 => drift inv n ++ if inv then [.confStep, .mask true false]
                            else [.mask true false, .confStep]

theorem drift_length (inv : Bool) (n : ℕ) : (drift inv n).length = 2 * n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    cases inv <;> simp only [drift, List.length_append, ih, Bool.false_eq_true, ↓reduceIte,
      List.length_cons, List.length_nil] <;> omega

def travel (n : ℕ) (inv rev back : Bool) : List DetLetter :=
  drift inv n ++ (if rev then [.perm permRj] else []) ++
    if back then [.confStep, .mask true false] else []

theorem travel_length (n : ℕ) (inv rev back : Bool) :
    (travel n inv rev back).length ≤ 2 * n + 3 := by
  unfold travel
  split_ifs <;> simp only [List.length_append, List.length_cons, List.length_nil, drift_length] <;>
    omega

def optionsAt (a b n : ℕ) : List OpenPath :=
  [false, true].flatMap fun inv ↦ [false, true].flatMap fun rev ↦
    [false, true].map fun back ↦ lead a b ++ (travel n inv rev back).map .det

theorem options_length (a b n : ℕ) : (optionsAt a b n).length = 8 := rfl

theorem options_mem (a b n : ℕ) (inv rev back : Bool) :
    lead a b ++ (travel n inv rev back).map .det ∈ optionsAt a b n := by
  have h (c : Bool) : c ∈ [false, true] := by cases c <;> simp
  exact List.mem_flatMap.mpr ⟨inv, h _, List.mem_flatMap.mpr
    ⟨rev, h _, List.mem_map.mpr ⟨back, h _, rfl⟩⟩⟩

def choices (l : OpenLetter) (k : ℕ) : List OpenPath :=
  match l with
  | .mellin a b => (List.range (k + 1)).flatMap (optionsAt a b)
  | _ => []

theorem choices_length (a b k : ℕ) : (choices (.mellin a b) k).length = 8 * (k + 1) := by
  have e (v : List ℕ) : (v.flatMap (optionsAt a b)).length = 8 * v.length := by
    induction v with
    | nil => simp
    | cons n v ih =>
      rw [List.flatMap_cons, List.length_append, options_length, ih, List.length_cons]
      omega
  rw [choices, e, List.length_range]

theorem choices_spec {l : OpenLetter} {k : ℕ} {v : OpenPath} (hv : v ∈ choices l k) :
    ValidDegrees v ∧ wordComplexity v ≤ l.complexity + 2 * k + 3 := by
  cases l with
  | det | ordinary => cases hv
  | mellin a b =>
    obtain ⟨i, hi, h⟩ := List.mem_flatMap.mp hv
    obtain ⟨inv, -, h⟩ := List.mem_flatMap.mp h
    obtain ⟨rev, -, h⟩ := List.mem_flatMap.mp h
    obtain ⟨back, -, rfl⟩ := List.mem_map.mp h
    refine ⟨valid_append.mpr ⟨valid_lead _ _, valid_det _⟩, ?_⟩
    rw [wordComplexity_append, cost_det]
    have := travel_length i inv rev back
    have := cost_lead a b
    rw [List.mem_range] at hi
    omega

def trials : OpenPath → List OpenPath
  | [] => []
  | l :: w => choices l (span w) ++ (trials w).map (l :: ·)

theorem count_trials (w : OpenPath) :
    (trials w).length + 8 * span w ≤ 8 * w.length := by
  induction w with
  | nil => exact le_rfl
  | cons s w ih =>
    rw [trials, List.length_append, List.length_map, List.length_cons]
    cases s with
    | det l => simp only [span, choices, List.length_nil]; omega
    | ordinary d => simp only [span, choices, List.length_nil]; omega
    | mellin a b => simp only [span, choices_length]; omega

theorem trial_spec {w : OpenPath} (hw : ValidDegrees w) (v : OpenPath) (hv : v ∈ trials w) :
    ValidDegrees v ∧ wordComplexity v ≤ 2 * wordComplexity w + 3 := by
  induction w generalizing v with
  | nil => cases hv
  | cons l w ih =>
    obtain ⟨hl, hw'⟩ := valid_cons.mp hw
    rw [wordComplexity_cons]
    rcases List.mem_append.mp hv with h | h
    · have hv' := choices_spec h
      exact ⟨hv'.1, by have := span_le w; omega⟩
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp h
    obtain ⟨h1, h2⟩ := ih hw' u hu
    exact ⟨valid_cons.mpr ⟨hl, h1⟩, by rw [wordComplexity_cons]; omega⟩

def Prepared (r : MonodromyRecord) (w : OpenPath) : Prop :=
  ∀ v ∈ trials w, (applyOpenPath r v).eval sineTest ≠ 0

theorem Prepared.tail {r : MonodromyRecord} {w : OpenPath} {l : OpenLetter}
    (h : Prepared r (l :: w)) : Prepared (applyOpenLetter r l) w :=
  fun v hv ↦ h (l :: v) (List.mem_append_right _ (List.mem_map_of_mem hv))

theorem Prepared.here {r : MonodromyRecord} {w : OpenPath} {a b n : ℕ}
    (h : Prepared r (.mellin a b :: w)) (hn : n ≤ span w) (inv rev back : Bool) :
    (applyOpenPath (applyOpenPath r (lead a b)) ((travel n inv rev back).map .det)).eval
      sineTest ≠ 0 := by
  rw [← applyOpenPath_append]
  exact h _ (List.mem_append_left _ (List.mem_flatMap.mpr
    ⟨n, List.mem_range.mpr (by omega), options_mem a b n inv rev back⟩))

end

end Paley.Arithmetic.MellinBlocks
