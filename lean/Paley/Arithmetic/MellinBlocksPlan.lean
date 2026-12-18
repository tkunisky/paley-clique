/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.MellinBlocksDetection
import Mathlib.Tactic

/-!
Compile a family of conjugated perturbations into a single traversal of the Jacobi powers.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Arithmetic.MellinBlocks

open MonodromyRecord Finset

noncomputable section

open AppendixAAdmissible AppendixACofactor StabilizerStripping
open AppendixAUnified AppendixAPreparation
open AppendixAWeil AppendixAWeil.QuadraticVariation

/-- A fresh instruction adjoins a pair of unused rational roots. -/
inductive Instruction where
  | det (d : DetLetter)
  | fresh

def width (r : MonodromyRecord) := max 1 (rk r 0).toNat

def writeRecord (r : MonodromyRecord) : Instruction → MonodromyRecord
  | .det d => applyDetLetter r d
  | .fresh => r + natMul (2 * width r) (unit .defect)

def play (r : MonodromyRecord) (w : List Instruction) := w.foldl writeRecord r

def Route (r s : MonodromyRecord) (b : ℕ) : Prop :=
  ∃ w, play r w = s ∧ w.length ≤ b

variable {r s z : MonodromyRecord} {a b c n t : ℕ}

theorem Route.id (r : MonodromyRecord) : Route r r 0 := ⟨[], rfl, le_rfl⟩

theorem Route.trans (h : Route r s a) (g : Route s z b) : Route r z (a + b) := by
  obtain ⟨u, rfl, hu⟩ := h
  obtain ⟨v, rfl, hv⟩ := g
  exact ⟨u ++ v, List.foldl_append, by rw [List.length_append]; omega⟩

theorem Route.weaken (h : Route r s a) (hab : a ≤ b) : Route r s b := by
  obtain ⟨w, hw, h⟩ := h
  exact ⟨w, hw, h.trans hab⟩

theorem Route.act (r : MonodromyRecord) (g : List DetLetter) :
    Route r (QuadraticVariation.act g r) g.length := by
  refine ⟨g.map .det, ?_, by simp⟩
  induction g generalizing r with
  | nil => rfl
  | cons d g ih => exact ih (applyDetLetter r d)

theorem width_add (r : MonodromyRecord) (n : ℕ) :
    width (r + natMul n (unit .defect)) = width r := by
  simp [width, rk, eval_natMul, rankTest]

theorem Route.fresh (r : MonodromyRecord) (t : ℕ) :
    Route r (r + natMul (2 * t * width r) (unit .defect)) t := by
  induction t with
  | zero =>
    rw [show r + natMul (2 * 0 * width r) (unit .defect) = r by
      apply MonodromyRecord.ext; funext y; simp [eval_natMul]]
    exact .id _
  | succ t ih =>
    let s := r + natMul (2 * t * width r) (unit .defect)
    have ht : Route s (writeRecord s .fresh) 1 := ⟨[.fresh], rfl, le_rfl⟩
    have e : writeRecord s .fresh =
        r + natMul (2 * (t + 1) * width r) (unit .defect) := by
      apply MonodromyRecord.ext
      funext f
      simp only [writeRecord, s, width_add, eval_add, eval_natMul, Nat.cast_mul, Nat.cast_succ]
      ring
    rw [e] at ht
    exact ih.trans ht

variable {gs ds : List MaskDirection}

theorem split_perturb (h : Perturb (gs ++ ds) r s n) :
    ∃ z a b, Perturb gs r z a ∧ Perturb ds z s b ∧ n = a + b := by
  induction gs generalizing r n with
  | nil => exact ⟨_, 0, _, .nil _, h, (Nat.zero_add _).symm⟩
  | cons g gs ih =>
    cases h with
    | cons _ t h =>
      obtain ⟨z, a, b, h₁, h₂, e⟩ := ih h
      exact ⟨z, t + a, b, .cons _ _ h₁, h₂, by omega⟩

theorem single_perturb {g : List DetLetter} (h : Perturb [direction g] r s n) :
    Route (act (detPathAdj g) r) (act (detPathAdj g) s) n := by
  cases h with
  | cons _ t h =>
    cases h
    rw [Nat.add_zero, ← change_chart]
    have e (v : MonodromyRecord) : act (detPathAdj g) (act g v) = v := by
      simpa only [detPathAdj_involutive] using act_inverse (detPathAdj g) v
    rw [e]
    exact .fresh _ _

theorem jacobi_left (n : ℕ) :
    jacobi (n + 1) = [.mask true false, .confStep] ++ jacobi n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [jacobi, congrArg (· ++ [DetLetter.mask true false, .confStep]) ih,
      List.append_assoc, jacobi]

theorem jacobi_length (n : ℕ) : (jacobi n).length = 2 * n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [jacobi, List.length_append, ih]; simp; omega

def group (g : List DetLetter) (m : ℕ) : List MaskDirection :=
  (List.range m).map fun k ↦ direction (jacobi (k + 1) ++ g)

theorem climb {g : List DetLetter} {m : ℕ} (h : Perturb (group g m) r s n) :
    Route (act (detPathAdj g) r) (act (detPathAdj (jacobi m ++ g)) s) (2 * m + n) := by
  induction m generalizing s n with
  | zero =>
    cases h
    exact .id _
  | succ m ih =>
    have e : group g (m + 1) = group g m ++ [direction (jacobi (m + 1) ++ g)] := by
      simp only [group, List.range_succ, List.map_append, List.map_singleton]
    rw [e] at h
    obtain ⟨z, a, b, h₁, h₂, rfl⟩ := split_perturb h
    have step : Route (act (detPathAdj (jacobi m ++ g)) z)
        (act (detPathAdj (jacobi (m + 1) ++ g)) z) 2 := by
      rw [jacobi_left, List.append_assoc, detPathAdj_append [.mask true false, .confStep],
        act_append]
      exact Route.act _ _
    exact (((ih h₁).trans step).trans (single_perturb h₂)).weaken (by omega)

theorem loop {g : List DetLetter} {m : ℕ} (h : Perturb (group g m) r s n) (hg : g.length ≤ 3) :
    Route r s (4 * m + 6 + n) := by
  have start := Route.act r (detPathAdj g)
  have finish := Route.act (act (detPathAdj (jacobi m ++ g)) s) (jacobi m ++ g)
  rw [act_inverse] at finish
  refine ((start.trans (climb h)).trans finish).weaken ?_
  rw [List.length_append, jacobi_length, detPathAdj, List.length_reverse, List.length_map]
  omega

def Budget (gs : List MaskDirection) (a : ℕ) : Prop :=
  ∀ {r s n}, Perturb gs r s n → Route r s (a + n)

theorem Budget.flat {α : Type} (xs : List α) (f : α → List MaskDirection)
    (h : ∀ x, Budget (f x) a) : Budget (xs.flatMap f) (xs.length * a) := by
  induction xs with
  | nil =>
    intro r s n hp
    cases hp
    exact (Route.id _).weaken (Nat.zero_le _)
  | cons x xs ih =>
    intro r s n hp
    rw [List.flatMap_cons] at hp
    obtain ⟨z, i, j, h₁, h₂, rfl⟩ := split_perturb hp
    refine ((h x h₁).trans (ih h₂)).weaken ?_
    rw [List.length_cons, Nat.succ_mul]
    omega

theorem directions_budget (b : ℕ) :
    Budget (directions b) (24 * (4 * (b + 2) + 6)) := by
  let B := 4 * (b + 2) + 6
  have hg (t : Bool) (i : Fin 3) (m : Fin 4) :
      Budget (group (suffix i m t) (b + 2)) B := by
    intro r s n h
    exact loop h (by cases t <;> simp [suffix])
  have h : Budget ([false, true].flatMap fun t ↦ (List.finRange 3).flatMap fun i ↦
      (List.finRange 4).flatMap fun m ↦ group (suffix i m t) (b + 2))
      ([false, true].length * ((List.finRange 3).length * ((List.finRange 4).length * B))) :=
    Budget.flat _ _ fun t ↦ Budget.flat _ _ fun i ↦ Budget.flat _ _ (hg t i)
  intro r s n hp
  unfold directions at hp
  obtain ⟨z, i, j, h₁, h₂, rfl⟩ := split_perturb hp
  have h0 : Route r z i := single_perturb h₁
  refine (h0.trans (h h₂)).weaken ?_
  simp only [List.length_cons, List.length_nil, List.length_finRange, B]
  omega

theorem suite_route {L : ℕ} (h : Perturb (suite (2 * L + 3)) r s n) (hn : n ≤ 8 * L) :
    Route r s (400 * L + 1800) := by
  exact (directions_budget _ h).weaken (by omega)

end

end Paley.Arithmetic.MellinBlocks
