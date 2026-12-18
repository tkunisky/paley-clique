/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.SignedLineRelabel
public import Paley.Higher.Row13TreeCert
import Mathlib.Tactic

/-!
# The path lists behind the three tree matrices

Read each nonzero distance code as a pair of words at its cut.
For a stored row, move the origin to the earlier node on the line.
For a stored column, leave it at the current node.
The two orientations in the symmetric matrix then account for the
two directions of the line. We compare multisets including multiplicities.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Higher.SignedLines

open Paley.FreeProb Rows7To12ModelComparisonsPush
open Paley.Tree
open scoped RealInnerProductSpace

noncomputable section

open Row13Tree

def colors (w : List ℕ) : Walk := w.map fun i => ⟨i % 4, by omega⟩

def cell (k i : ℕ) := colors (node k i)

def flip01 : Label := Equiv.swap 0 1

def alternate (d : ℕ) : Label := if d % 2 = 1 then flip01 else 1

def back (d : ℕ) (v : Walk) := zig 1 0 d ++ v.map (alternate d)
def ahead (d : ℕ) (v : Walk) := zig 0 1 d ++ v.map (alternate d)

def axisWord (i : ℕ) : Walk :=
  if i < 57 then cell 2 i else back (lagOf (i - 57)) (cell 2 (past (i - 57)))

def axisCut (i j : ℕ) : Cut :=
  if i < 57 then (cell 2 i, axisWord j)
  else (cell 2 (past (i - 57)), ahead (lagOf (i - 57)) (cell 2 j))

def squareList (n : ℕ) (f : ℕ → ℕ → ℕ) (c : ℕ → ℕ → Cut) : List Entry :=
  (List.range n).flatMap fun i => (List.range n).flatMap fun j =>
    if f i j = 0 then [] else [(f i j, c i j)]

def diagList (k : ℕ) : List Entry :=
  squareList (1 + 28 * k) (diag k) (fun i j => (cell k i, cell k j))

def axisList : List Entry := squareList 85 axisCode axisCut

def distanceCode (c : ℕ) : ℕ := if c < 11 then c else c - 10

def lineCharges : List Entry :=
  (11, [], []) :: (List.range 8).flatMap fun r =>
    [(12 + r, [], zig 0 1 (r+1)), (12 + r, [], zig 1 0 (r+1))]

def rankWord (w : Walk) : ℕ := w.foldl (fun a i => 5 * a + 1 + i.val) 0

def rankEntry (x : Entry) := (x.1 * 5^9 + rankWord x.2.1) * 5^9 + rankWord x.2.2

def onBit (j : ℕ) (x : Entry) := (rankEntry x >>> j) &&& 1 == 0

def arrange : ℕ → List Entry → List Entry
  | 0, l => l
  | n+1, l =>
    let r := arrange n l
    r.filter (onBit n) ++ r.filter (fun x => !onBit n x)

theorem arrange_perm (n : ℕ) (l : List Entry) : (arrange n l).Perm l := by
  induction n with
  | zero => exact List.Perm.refl _
  | succ n ih => exact (List.filter_append_perm _ _).trans ih

theorem same_entries {l r : List Entry}
    (h : arrange 49 l = arrange 49 r) : l.Perm r :=
  (arrange_perm 49 l).symm.trans (h.symm ▸ arrange_perm 49 r)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
-- Kernel evaluation scans the full matrix and sorts both sparse lists.
theorem root_paths : (diagList 4).Perm (localList support 4) := by
  apply same_entries
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
-- Kernel evaluation scans the full matrix and sorts both sparse lists.
theorem branch_paths : (diagList 3).Perm (localList support 3) := by
  apply same_entries
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
-- Kernel evaluation scans the full matrix and sorts both sparse lists.
theorem axis_paths : (axisList.map fun t => (distanceCode t.1, t.2)).Perm
    (localList support 2) := by
  apply same_entries
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
-- Kernel evaluation scans the full matrix and sorts both sparse lists.
theorem charge_paths : (axisList.filter fun t => decide (11 ≤ t.1)).Perm lineCharges := by
  apply same_entries
  decide +kernel

end

end Paley.Higher.SignedLines
