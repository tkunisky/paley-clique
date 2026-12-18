/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.Row14TreeGeometry
public import Paley.Higher.Row13MoveHistory
import Mathlib.Tactic

/-!
# The words at the three cuts

The alternating distances end at four. The other supported words are the
ordered triples of distinct colors. Count both directions of every remote hop.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Higher.AnchorTree

open Paley.FreeProb Rows7To12ModelComparisonsPush
open Paley.Tree Paley.Tree.Cholesky SignedLines
open Row13Tree (embed)
open scoped RealInnerProductSpace

noncomputable section

variable (ho : Rows6To23.OpenWordCancellationStmt)

def shortPair (i j : Color) : List Item :=
  if i = j then [] else
    ((List.range 3).map fun k => (k + 3, zig i j (k + 2))) ++
      ((List.finRange 4).flatMap fun q =>
        if i = q ∨ j = q then [] else [(6, [i,j,q])])

def moves : List Item :=
  (1, []) :: (List.finRange 4).flatMap fun i =>
    (2, [i]) :: (List.finRange 4).flatMap fun j => shortPair i j

theorem mass_shortPair (σ : Label) (f : Item → ℝ) (i j : Color) :
    mass (shortPair i j) (fun t => f (shade σ t)) = mass (shortPair (σ i) (σ j)) f := by
  by_cases h : i = j
  · simp [shortPair, h]
  simp only [shortPair, h, σ.injective.eq_iff, ite_false, mass_append, mass_map, mass_flat,
    mass_fin]
  congr 1
  · refine Fintype.sum_equiv σ _ _ fun q => ?_
    by_cases e : i = q ∨ j = q
    · simp [e]
    · simp [e, shade]

theorem moves_invariant : IdentityUnderLabels moves := by
  intro σ f
  rw [moves, mass_cons, mass_cons, mass_flat, mass_flat, mass_fin, mass_fin]
  congr 1
  refine Fintype.sum_equiv σ _ _ fun i => ?_
  rw [mass_cons, mass_cons, mass_flat, mass_flat, mass_fin, mass_fin]
  congr 1
  exact Fintype.sum_equiv σ _ _ (fun j => mass_shortPair σ f i j)

private def checkWalk : Walk → Bool
  | [] => true
  | i :: v => decide (v.head? ≠ some i) && checkWalk v

private theorem checkWalk_ok (w : Walk) : checkWalk w = true ↔ Arithmetic.ReducedWord w := by
  induction w with
  | nil => exact iff_of_true rfl trivial
  | cons i w ih => simp only [checkWalk, Bool.and_eq_true, decide_eq_true_eq, ih,
      Arithmetic.ReducedWord]

theorem moves_reduced : ∀ t ∈ moves, Arithmetic.ReducedWord t.2 := by
  have h : moves.all (fun t => checkWalk t.2) = true := by decide +kernel
  simpa only [List.all_eq_true, checkWalk_ok] using h

theorem moves_cost (x y : Space ho) (a : ℕ → ℝ) :
    ∑ σ : Label, (localCost ho moves x y a 4 σ + 4 * localCost ho moves x y a 3 σ +
      6 * localCost ho moves x y a 2 σ) = 24 * walkCost ho moves x y a :=
  walkCost_local ho moves_invariant moves_reduced x y a

def cell (k i : ℕ) := colors (node k i)

def axisWord (i : ℕ) : Walk :=
  if i < 33 then cell 2 i else back (lagOf (i - 33)) (cell 2 (past (i - 33)))

def axisCut (i j : ℕ) : Cut :=
  if i < 33 then (cell 2 i, axisWord j)
  else (cell 2 (past (i - 33)), ahead (lagOf (i - 33)) (cell 2 j))

def diagList (k : ℕ) : List Entry :=
  squareList (1 + 16 * k) (diag k) (fun i j => (cell k i, cell k j))

def axisList : List Entry := squareList 49 axisCode axisCut

def distanceCode (c : ℕ) : ℕ := if c < 7 then c else c - 6

def lineCharges : List Entry :=
  (7, [], []) :: (List.range 4).flatMap fun r =>
    [(8 + r, [], zig 0 1 (r+1)), (8 + r, [], zig 1 0 (r+1))]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
-- Kernel evaluation scans the full matrix and sorts both sparse lists.
theorem root_paths : (diagList 4).Perm (localList moves 4) := by
  apply same_entries
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
-- Kernel evaluation scans the full matrix and sorts both sparse lists.
theorem branch_paths : (diagList 3).Perm (localList moves 3) := by
  apply same_entries
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
-- Kernel evaluation scans the full matrix and sorts both sparse lists.
theorem axis_paths : (axisList.map fun t => (distanceCode t.1, t.2)).Perm
    (localList moves 2) := by
  apply same_entries
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
-- Kernel evaluation scans the full matrix and sorts both sparse lists.
theorem charge_paths : (axisList.filter fun t => decide (7 ≤ t.1)).Perm lineCharges := by
  apply same_entries
  decide +kernel

end

end Paley.Higher.AnchorTree
