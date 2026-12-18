/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.Row14TreeData
public import Paley.Higher.Row14PairData
import Mathlib.Tactic

/-!
# The three tree matrices for the pair test

Each cell has three coordinates per word. The distinguished two directions
form a line with four lags. The root source uses only the first two inputs.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Higher.AnchorTree

open Matrix Finset Paley.Tree Paley.Tree.Cholesky
open Row13Tree (chunks embed)

noncomputable section

def slot (ix i : ℕ) := 3 * ((ix >>> (7 * (i / 3))) &&& 127) + i % 3

def start (k j : ℕ) := 3 + 48 * k + j

def localIndex (k i : ℕ) :=
  if 3 + 48 * k ≤ i then i - (3 + 48 * k) else 48

def rootIndex (i : ℕ) := if i < 3 then i else 3 + 48 * (i / 3 - 1) + i % 3

def rootSlot (i : ℕ) :=
  if i < 3 then i else if (i - 3) % 48 < 3 then 3 + 3 * ((i - 3) / 48) + i % 3 else 15

def weight (i : ℕ) := if i < 3 then 0 else 1

def rootR : Table := fun i j =>
  let a := weight i
  let b := weight j
  if i % 3 < 2 ∧ j % 3 < 2 then
    PairCert.Row14.RNum (2 * a + i % 3) (2 * b + j % 3) *
      (treeDen / PairCert.Row14.den) / 4 ^ (a + b)
  else 0

def past (r : ℕ) : ℕ := (rowIds >>> (7 * r)) &&& 127

def lagOf (r : ℕ) : ℕ := (lagIds >>> (7 * r)) &&& 127

def alternating (a b d : ℕ) : List ℕ :=
  (List.range d).map fun j => if j % 2 = 0 then a else b

def core (i : ℕ) : List ℕ :=
  if i = 0 then []
  else if i < 10 then alternating (1 + (i - 1) % 3) 0 (1 + (i - 1) / 3)
  else [[1, 2], [1, 3], [2, 1], [2, 3], [3, 1], [3, 2]][i - 10]?.getD []

def swap (a : ℕ) (w : List ℕ) : List ℕ :=
  w.map fun b => if b = 0 then a else if b = a then 0 else b

def node (k i : ℕ) : List ℕ :=
  if i = 0 then [] else
    let a := 4 - k + (i - 1) / 16
    a :: swap a (core ((i - 1) % 16))

def remote (lag j : ℕ) : List ℕ :=
  alternating 0 1 lag ++ if lag % 2 = 1 then swap 1 (node 2 j) else node 2 j

def letters (w : List ℕ) : ℕ :=
  w.foldr (fun a m => (1 <<< a) ||| m) 0

/- The same-direction blocks are replaced, and every remote word starts with zero.
All remaining pairs have empty common prefix. Reversal preserves length and support.
Clearing the two lowest set bits tests whether the support has at most two letters.
Code zero is absent, and codes 1 through 6 index the distance and cubic powers. -/
def kind (u v : List ℕ) : ℕ :=
  let d := u.length + v.length
  if d > 4 then 0 else
    let s := letters u ||| letters v
    let t := s &&& (s - 1)
    if t &&& (t - 1) == 0 then d + 1 else if d = 3 then 6 else 0

def diag (k i j : ℕ) : ℕ :=
  if 0 < i && 0 < j && (i - 1) / 16 == (j - 1) / 16 then 0
  else kind (node k i) (node k j)

def link (r j : ℕ) : ℕ :=
  if past r = 0 && j = 0 then 7 + lagOf r else kind (node 2 (past r)) (remote (lagOf r) j)

def axisCode (i j : ℕ) : ℕ :=
  if i < 33 then
    if j < 33 then if i = 0 && j = 0 then 7 else diag 2 i j
    else link (j - 33) i
  else if j < 33 then link (i - 33) j else 0

def mix (rows : ℕ → ℕ → ℕ) : Table := fun i j =>
  power (rows (i / 3) (j / 3)) (i % 3) (j % 3)

def sep (k : ℕ) : Table := embed 48 (localIndex k) sepNum

def pastIndex (i : ℕ) := if i < 99 then 48 else i - 99

def axisInt : Table :=
  mix axisCode + sep 0 + sep 1 + embed 48 pastIndex stateNum -
    embed 48 (slot nextInv) stateNum

def branchInt : Table :=
  mix (diag 3) + sep 0 + sep 1 + sep 2 - embed 48 (slot keepInv) sepNum

def rootInt : Table :=
  mix (diag 4) + sep 0 + sep 1 + sep 2 + sep 3 - embed 15 rootSlot rootR

end

end Paley.Higher.AnchorTree
