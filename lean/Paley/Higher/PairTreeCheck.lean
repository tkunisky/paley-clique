/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.Row13TreeCert

import Mathlib.Tactic

/-!
# Testing integer tree matrices directly

The packed lower triangular congruence from Row 13 also works for three inputs.
Here the matrices can be read from the words directly. Zero entries can be
skipped without changing the integer matrix action.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Higher.AnchorTree

open Matrix Finset Paley.Tree Paley.Tree.Cholesky
open Row13Tree (chunks embed)

noncomputable section

variable {n : ℕ}

lemma every_iff {p : ℕ → Bool} :
    every n p = true ↔ ∀ i < n, p i = true := by
  induction n with
  | zero => simp [every]
  | succ n ih =>
    change (every n p && p n) = true ↔ _
    rw [Bool.and_eq_true, ih, Nat.forall_lt_succ_right]

private lemma total_eq (f : ℕ → ℤ) : total n f = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    change total n f + f n = _
    rw [ih, sum_range_succ]

def action (n : ℕ) (A : Table) : Row13Tree.Op := fun v i =>
  total n fun j => let a := A i j; if a = 0 then 0 else a * v j

theorem action_eq (n : ℕ) (A : Table) (v : ℕ → ℤ) (i : ℕ) :
    action n A v i = Row13Tree.dot n (A i) v := by
  rw [action, total_eq, Row13Tree.dot]
  refine sum_congr rfl fun j _ => ?_
  dsimp only
  split <;> simp_all

def inBatches (n : ℕ) (p : ℕ → Bool) : Bool :=
  every ((n + 15) / 16) fun a =>
    every (min 16 (n - 16 * a)) fun b => p (16 * a + b)

lemma batches_sound {p : ℕ → Bool} (h : inBatches n p = true) :
    every n p = true := by
  simp only [inBatches, every_iff] at h ⊢
  intro i hi
  have := h (i / 16) (by omega) (i % 16) (by omega)
  rwa [Nat.div_add_mod] at this

def entries (n : ℕ) (A : Table) : Bool :=
  inBatches n fun i => every n fun j => decide (A i j = A j i ∧ |A i j| ≤ 2 ^ 116)

def check (n : ℕ) (A : Table) (W : ℕ → ℕ) (d : ℤ) :=
  inBatches n (Row13Tree.checkRow n (action n A) W d)

theorem positive {A : Table} {q d : ℤ} {W : ℕ → ℕ} (hq : 0 < q) (hn : n ≤ 256)
    (hd : (n + 2 : ℤ) * 2 ^ 121 < d) (hd' : d ≤ 2 ^ 130)
    (ha : entries n A = true) (hc : check n A W d = true) : (scaled n A q).PosDef := by
  have h := batches_sound ha
  simp only [every_iff, decide_eq_true_eq] at h
  exact Row13Tree.posDef_of_sparseCongruence hq hn hd hd' (fun v i _ => action_eq _ _ v i)
    (fun i hi j hj => (h i hi j hj).1) (fun i hi j hj => (h i hi j hj).2) (batches_sound hc)

end

end Paley.Higher.AnchorTree
