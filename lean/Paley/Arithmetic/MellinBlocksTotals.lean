/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.MellinBlocksProfiles
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Tactic

/-!
Summing a length profile recovers the rank.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Arithmetic.MellinBlocks

open MonodromyRecord Finset

noncomputable section

open Filter

def FiniteRow (f : ℕ → ℤ) : Prop := ∀ᶠ n in atTop, f n = 0
def total (f : ℕ → ℤ) : ℤ := ∑ᶠ n, f n

variable {f g : ℕ → ℤ}

theorem FiniteRow.sum_eq (h : FiniteRow f) :
    ∀ᶠ n in atTop, ∑ k ∈ range n, f k = total f := by
  obtain ⟨m, hm⟩ := eventually_atTop.1 h
  filter_upwards [eventually_ge_atTop m] with n hn
  refine (finsum_eq_sum_of_support_subset f (s := range n) ?_).symm
  exact fun k hk ↦ mem_range.mpr (lt_of_not_ge fun e ↦ hk (hm k (hn.trans e)))

theorem FiniteRow.succ (h : FiniteRow f) : FiniteRow (fun n ↦ f (n + 1)) :=
  (tendsto_add_atTop_nat 1).eventually h

theorem FiniteRow.pred (h : FiniteRow f) : FiniteRow (fun n ↦ f (n - 1)) := by
  obtain ⟨m, hm⟩ := eventually_atTop.1 h
  exact eventually_atTop.2 ⟨m + 1, fun n hn ↦ hm _ (by omega)⟩

theorem FiniteRow.add (hf : FiniteRow f) (hg : FiniteRow g) :
    FiniteRow (fun n ↦ f n + g n) :=
  (hf.and hg).mono fun _ h ↦ by simp only [h.1, h.2, add_zero]

theorem FiniteRow.total_add (hf : FiniteRow f) (hg : FiniteRow g) :
    total (fun n ↦ f n + g n) = total f + total g := by
  obtain ⟨n, hn, hf, hg⟩ := ((hf.add hg).sum_eq.and (hf.sum_eq.and hg.sum_eq)).exists
  rw [← hn, ← hf, ← hg, sum_add_distrib]

theorem FiniteRow.total_succ (h : FiniteRow f) :
    total (fun n ↦ f (n + 1)) + f 0 = total f := by
  obtain ⟨n, hn, hm⟩ := (h.succ.sum_eq.and ((tendsto_add_atTop_nat 1).eventually h.sum_eq)).exists
  rw [← hn, ← hm, sum_range_succ']

theorem FiniteRow.total_pred (h : FiniteRow f) :
    total (fun n ↦ f (n - 1)) = total f + f 0 := by
  simpa only [Nat.add_sub_cancel, Nat.zero_sub] using h.pred.total_succ.symm

theorem FiniteRow.total_neighbours (h : FiniteRow f) :
    total (fun n ↦ f (n + 1) + f (n - 1)) = 2 * total f := by
  rw [h.succ.total_add h.pred, h.total_pred]
  have := h.total_succ
  omega

theorem total_list {I : Type*} (l : List I) (u : I → ℕ → ℤ) (hu : ∀ i, FiniteRow (u i)) :
    (l.map fun i ↦ total (u i)).sum = total (fun n ↦ (l.map fun i ↦ u i n).sum) := by
  have he (t : List I) : FiniteRow (fun n ↦ (t.map fun i ↦ u i n).sum) := by
    induction t with
    | nil => simp [FiniteRow]
    | cons i t ih => simpa only [List.map_cons, List.sum_cons] using (hu i).add ih
  induction l with
  | nil => simp [total]
  | cons i l ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    exact ((hu i).total_add (he l)).symm

theorem profile_cutoff (a : Profiles) (ha : ∀ i c, FiniteRow (a i c)) :
    ∃ m, ∀ i c n, m ≤ n → a i c n = 0 := by
  obtain ⟨m, hm⟩ := eventually_atTop.1
    (show ∀ᶠ n in atTop, ∀ i c, a i c n = 0 from
      eventually_all.mpr fun i ↦ eventually_all.mpr (ha i))
  exact ⟨m, fun i c n hn ↦ hm n hn i c⟩

def fromProfiles (e : ℤ) (a : Profiles) (ha : ∀ i c, FiniteRow (a i c)) :=
  record e a (profile_cutoff a ha).choose

theorem from_high (e : ℤ) (a : Profiles) (ha : ∀ i c, FiniteRow (a i c))
    (i c : Fin 3) (n : ℕ) : (fromProfiles e a ha).eval (high i c n) = a i c n :=
  high_record _ _ (profile_cutoff a ha).choose_spec _ _ _

theorem from_extra (e : ℤ) (a : Profiles) (ha : ∀ i c, FiniteRow (a i c)) :
    (fromProfiles e a ha).eval extra = e := extra_record _ _ _

theorem from_rank (e : ℤ) (a : Profiles) (ha : ∀ i c, FiniteRow (a i c))
    (i : Fin 3) : rk (fromProfiles e a ha) i = ∑ c, total (a i c) := by
  obtain ⟨m, hm⟩ := rank_sum (fromProfiles e a ha)
  obtain ⟨n, hn, he⟩ := ((eventually_ge_atTop m).and
    (show ∀ᶠ n in atTop, ∀ c, ∑ k ∈ range n, a i c k = total (a i c)
      from eventually_all.mpr fun c ↦ (ha i c).sum_eq)).exists
  rw [hm n hn]
  simp only [from_high, he]

end

end Paley.Arithmetic.MellinBlocks
