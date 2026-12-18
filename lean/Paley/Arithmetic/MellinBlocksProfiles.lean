/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.LocalMonodromyCones
public import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic

/-!
Finite records from the counts of blocks longer than each cutoff.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Arithmetic.MellinBlocks

open MonodromyRecord Finset

noncomputable section

/-- The count at cutoff zero is the ordinary head count. -/
def high (i c : Fin 3) (k : ℕ) : Test
  | .defect => 0
  | .block j a n => if j = i ∧ a = c ∧ k ≤ n then 1 else 0

def point (i c : Fin 3) (k : ℕ) : Test
  | .defect => 0
  | .block j a n => if j = i ∧ a = c ∧ k = n then 1 else 0

theorem high_zero (i c : Fin 3) : high i c 0 = heads i c := by
  funext x
  cases x <;> simp [high, heads]

theorem point_eval (r : MonodromyRecord) (i c : Fin 3) (n : ℕ) :
    r.eval (point i c n) = r.eval (high i c n) - r.eval (high i c (n + 1)) := by
  induction r using MonodromyRecord.induction with
  | hz => simp
  | hu x =>
    cases x with
    | defect => simp [point, high]
    | block j a k =>
      by_cases h : j = i ∧ a = c
      · simp only [eval_unit, point, high, h.1, h.2, true_and]
        split_ifs <;> omega
      simp only [eval_unit, point, high, ← and_assoc, h, false_and, ite_false, sub_self]
  | ha _ _ h k => rw [eval_add, h, k, eval_add, eval_add]; ring
  | hs _ _ h => rw [eval_scale, h, eval_scale, eval_scale, mul_sub]

theorem expand (r : MonodromyRecord) :
    ∃ m : ℕ, ∀ n ≥ m, ∀ y : Test, r.eval y = r.eval extra * y .defect +
      ∑ i, ∑ c, ∑ k ∈ range n, r.eval (point i c k) * y (.block i c k) := by
  induction r using MonodromyRecord.induction with
  | hz => exact ⟨0, by simp⟩
  | hu x =>
    cases x with
    | defect => exact ⟨0, by simp [extra, point]⟩
    | block i c m =>
      refine ⟨m + 1, fun n hn y ↦ ?_⟩
      simp [extra, point, ite_mul, Nat.lt_of_succ_le hn, ite_and, Finset.sum_ite_irrel]
  | ha _ _ hr hs =>
    obtain ⟨m, hm⟩ := hr
    obtain ⟨k, hk⟩ := hs
    refine ⟨max m k, fun n hn y ↦ ?_⟩
    simp only [eval_add, add_mul, Finset.sum_add_distrib]
    rw [hm n (le_trans (le_max_left m k) hn), hk n (le_trans (le_max_right m k) hn)]
    ring
  | hs _ _ h =>
    obtain ⟨m, hm⟩ := h
    refine ⟨m, fun n hn y ↦ ?_⟩
    rw [eval_scale, hm n hn]
    simp only [eval_scale, mul_assoc, Finset.mul_sum, mul_add]

theorem ext {r s : MonodromyRecord} (he : r.eval extra = s.eval extra)
    (h : ∀ i c n, r.eval (high i c n) = s.eval (high i c n)) : r = s := by
  obtain ⟨m, hm⟩ := expand r
  obtain ⟨k, hk⟩ := expand s
  apply MonodromyRecord.ext
  funext y
  rw [hm _ (le_max_left m k), hk _ (le_max_right m k)]
  simp only [point_eval, h, he]

theorem supported_sum {I : Type*} (s : Finset I) (f : I → MonodromyRecord) :
    Supported (fun t ↦ ∑ i ∈ s, (f i).eval t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact .zero
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact .add (f i).finite ih

def gather {I : Type*} (s : Finset I) (f : I → MonodromyRecord) : MonodromyRecord :=
  ⟨_, supported_sum s f⟩

theorem eval_gather {I : Type*} (s : Finset I) (f : I → MonodromyRecord) (y : Test) :
    (gather s f).eval y = ∑ i ∈ s, (f i).eval y := rfl

theorem nn_add {r s : MonodromyRecord} (h : r.Nonnegative) (hs : s.Nonnegative) :
    (r + s).Nonnegative := by
  induction h with
  | zero =>
    rwa [show (0 : MonodromyRecord) + s = s from MonodromyRecord.ext (by funext y; simp)]
  | @cons x r _ ih =>
    rw [show unit x + r + s = unit x + (r + s) from
      MonodromyRecord.ext (by funext y; simp [add_assoc])]
    exact .cons x ih

theorem nn_gather {I : Type*} (s : Finset I) (f : I → MonodromyRecord)
    (h : ∀ i, (f i).Nonnegative) : (gather s f).Nonnegative := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [show gather ∅ f = 0 from MonodromyRecord.ext (by funext y; simp [eval_gather])]
    exact .zero
  | @insert i s hi ih =>
    rw [show gather (insert i s) f = f i + gather s f from
      MonodromyRecord.ext (by funext y; simp [eval_gather, hi])]
    exact nn_add (h i) ih

theorem nn_unit (x : Atom) {k : ℤ} (hk : 0 ≤ k) : (k • unit x).Nonnegative := by
  lift k to ℕ using hk
  induction k with
  | zero =>
    rw [show ((0 : ℕ) : ℤ) • unit x = (0 : MonodromyRecord) from
      MonodromyRecord.ext (by funext y; simp)]
    exact .zero
  | succ k ih =>
    rw [show ((k + 1 : ℕ) : ℤ) • unit x = unit x + (k : ℤ) • unit x from
      MonodromyRecord.ext (by funext y; simp; ring)]
    exact .cons x ih

/-- Counts of lengths strictly above a cutoff, indexed by mark, sign and cutoff. -/
abbrev Profiles := Fin 3 → Fin 3 → ℕ → ℤ

def record (e : ℤ) (a : Profiles) (m : ℕ) :=
  e • unit .defect + gather univ fun i : Fin 3 ↦ gather univ fun c : Fin 3 ↦
    gather (range m) fun k ↦ (a i c k - a i c (k + 1)) • unit (.block i c k)

theorem nn_record {e : ℤ} {a : Profiles} (he : 0 ≤ e)
    (ha : ∀ i c n, a i c (n + 1) ≤ a i c n) (m : ℕ) : (record e a m).Nonnegative :=
  nn_add (nn_unit _ he) (nn_gather _ _ fun i ↦ nn_gather _ _ fun c ↦ nn_gather _ _
    fun n ↦ nn_unit _ (sub_nonneg.mpr (ha i c n)))

theorem extra_record (e : ℤ) (a : Profiles) (m : ℕ) : (record e a m).eval extra = e := by
  simp [record, eval_gather, extra]

theorem point_record (e : ℤ) (a : Profiles) (m : ℕ) (i c : Fin 3) (n : ℕ) :
    (record e a m).eval (point i c n) = if n < m then a i c n - a i c (n + 1) else 0 := by
  simp [record, eval_gather, point, ite_and, mul_ite, Finset.sum_ite_irrel]

theorem high_vanish (r : MonodromyRecord) :
    ∃ m : ℕ, ∀ n ≥ m, ∀ i c, r.eval (high i c n) = 0 := by
  induction r using MonodromyRecord.induction with
  | hz => exact ⟨0, by simp⟩
  | hu x =>
    cases x with
    | defect => exact ⟨0, by simp [high]⟩
    | block i c k =>
      exact ⟨k + 1, fun n hn _ _ ↦ by simp [high, not_le.mpr (Nat.lt_of_succ_le hn)]⟩
  | ha _ _ hr hs =>
    obtain ⟨m, hm⟩ := hr
    obtain ⟨k, hk⟩ := hs
    refine ⟨max m k, fun n hn i c ↦ ?_⟩
    rw [eval_add, hm n (le_trans (le_max_left m k) hn), hk n (le_trans (le_max_right m k) hn),
      add_zero]
  | hs _ _ h =>
    obtain ⟨m, hm⟩ := h
    exact ⟨m, fun n hn i c ↦ by rw [eval_scale, hm n hn, mul_zero]⟩

theorem high_record (e : ℤ) (a : Profiles) {m : ℕ}
    (hm : ∀ i c n, m ≤ n → a i c n = 0) (i c : Fin 3) (n : ℕ) :
    (record e a m).eval (high i c n) = a i c n := by
  let r := record e a m
  have step (k : ℕ) : r.eval (high i c k) - r.eval (high i c (k + 1)) =
      a i c k - a i c (k + 1) := by
    rw [← point_eval, point_record]
    split
    · rfl
    next h => rw [hm i c _ (by omega), hm i c _ (by omega), sub_self]
  obtain ⟨k, hk⟩ := high_vanish r
  have he (d : ℕ) : r.eval (high i c n) - r.eval (high i c (n + d)) =
      a i c n - a i c (n + d) := by
    induction d with
    | zero => simp
    | succ d ih =>
      rw [← Nat.add_assoc]
      have := step (n + d)
      omega
  have he' := he (k + m)
  rw [hk (n + (k + m)) (by omega), hm _ _ (n + (k + m)) (by omega), sub_zero, sub_zero] at he'
  exact he'

theorem rank_sum (r : MonodromyRecord) :
    ∃ m : ℕ, ∀ n ≥ m, ∀ i, rk r i = ∑ c, ∑ k ∈ range n, r.eval (high i c k) := by
  unfold rk
  induction r using MonodromyRecord.induction with
  | hz => exact ⟨0, by simp⟩
  | hu x =>
    cases x with
    | defect => exact ⟨0, by simp [high, rankTest]⟩
    | block j a k =>
      refine ⟨k + 1, fun n hn i ↦ ?_⟩
      have he : (range n).filter (· ≤ k) = range (k + 1) := by
        ext u
        simp only [mem_filter, mem_range]
        omega
      have ht : (∑ z ∈ range n, if z ≤ k then (1 : ℤ) else 0) = k + 1 := by
        rw [← Finset.sum_filter, he]
        simp
      simp [high, rankTest, ite_and, Finset.sum_ite_irrel, ht]
  | ha _ _ hr hs =>
    obtain ⟨m, hm⟩ := hr
    obtain ⟨k, hk⟩ := hs
    refine ⟨max m k, fun n hn i ↦ ?_⟩
    simp only [eval_add, Finset.sum_add_distrib, hm n (le_trans (le_max_left m k) hn),
      hk n (le_trans (le_max_right m k) hn)]
  | hs _ _ h =>
    obtain ⟨m, hm⟩ := h
    refine ⟨m, fun n hn i ↦ ?_⟩
    simp only [eval_scale, hm n hn, Finset.mul_sum]

end

end Paley.Arithmetic.MellinBlocks
