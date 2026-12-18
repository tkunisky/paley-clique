/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.Row15TreeData
public import Paley.Higher.Row15PairData
import Mathlib.Tactic

/-!
The full quartic tree and the three compressed matrices
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Higher.ResidualTree

open Matrix Finset Paley.Tree Paley.Tree.Cholesky
open Row13Tree (chunks embed)

noncomputable section

def readIndex (f i : ℕ) : ℕ := (f >>> (10 * i)) &&& 1023

def sepNum : Table := embed 57 (readIndex sepIds) sepSmall

def stateNum : Table := embed 78 (readIndex stateIds) stateSmall

def slot (ix i : ℕ) := 3 * readIndex ix (i / 3) + i % 3

def start (k j : ℕ) := 3 + 138 * k + j

def localIndex (k i : ℕ) :=
  if 3 + 138 * k ≤ i then i - (3 + 138 * k) else 138

def rootIndex (i : ℕ) := if i < 3 then i else 3 + 138 * (i / 3 - 1) + i % 3

def rootSlot (i : ℕ) :=
  if i < 3 then i else if (i - 3) % 138 < 3 then 3 + 3 * ((i - 3) / 138) + i % 3 else 15

def weight (i : ℕ) := if i < 3 then 0 else 1

def rootR : Table := fun i j =>
  let a := weight i
  let b := weight j
  if i % 3 < 2 ∧ j % 3 < 2 then
    PairCert.Row15.RNum (2 * a + i % 3) (2 * b + j % 3) *
      (treeDen / PairCert.Row15.den) / 4 ^ (a + b)
  else 0

def past (r : ℕ) : ℕ := readIndex rowIds r

def lagOf (r : ℕ) : ℕ := readIndex lagIds r

def alternating (a b d : ℕ) : List ℕ :=
  (List.range d).map fun j => if j % 2 = 0 then a else b

def swap (a : ℕ) (w : List ℕ) : List ℕ :=
  w.map fun b => if b = 0 then a else if b = a then 0 else b

def node (k i : ℕ) : List ℕ :=
  if i = 0 then [] else
    let a := 4 - k + (i - 1) / 46
    a :: swap a (core ((i - 1) % 46))

def remote (lag j : ℕ) : List ℕ :=
  alternating 0 1 lag ++ if lag % 2 = 1 then swap 1 (node 2 j) else node 2 j

def letters (w : List ℕ) : ℕ :=
  w.foldr (fun a m => (1 <<< a) ||| m) 0

/- Inside any one branch the separator replaces the diagonal block.
Off those blocks the path is the reverse of the first word followed by
the second. Codes 9 and 10 distinguish the two three-color quartics by
whether their endpoints have the same color. -/
def kind (u v : List ℕ) : ℕ :=
  let d := u.length + v.length
  if d > 6 then 0 else
    let s := letters u ||| letters v
    let t := s &&& (s - 1)
    if t &&& (t - 1) == 0 then d + 1 else
    if d = 3 then 8 else
    if d = 4 && s != 15 then
      let w := u.reverse ++ v
      if w.head? == w.getLast? then 10 else 9
    else 0

def diag (k i j : ℕ) : ℕ :=
  if 0 < i && 0 < j && (i - 1) / 46 == (j - 1) / 46 then 0
  else kind (node k i) (node k j)

def link (r j : ℕ) : ℕ :=
  if past r = 0 && j = 0 then 12 + lagOf r else kind (node 2 (past r)) (remote (lagOf r) j)

def axisCode (i j : ℕ) : ℕ :=
  if i < 93 then
    if j < 93 then if i = 0 && j = 0 then 12 else diag 2 i j
    else link (j - 93) i
  else if j < 93 then link (i - 93) j else 0

def mix (rows : ℕ → ℕ → ℕ) : Table := fun i j =>
  power (rows (i / 3) (j / 3)) (i % 3) (j % 3)

def sep (k : ℕ) : Table := embed 138 (localIndex k) sepNum

def pastIndex (i : ℕ) := if i < 279 then 138 else i - 279

def axisInt : Table :=
  mix axisCode + sep 0 + sep 1 + embed 138 pastIndex stateNum -
    embed 138 (slot nextInv) stateNum

def branchInt : Table :=
  mix (diag 3) + sep 0 + sep 1 + sep 2 - embed 138 (slot keepInv) sepNum

def rootInt : Table :=
  mix (diag 4) + sep 0 + sep 1 + sep 2 + sep 3 - embed 15 rootSlot rootR

def restrict (rows : ℕ) (A : Table) : Table :=
  fun i j => A (readIndex rows i) (readIndex rows j)

def axisShort := restrict axisRows axisInt

def branchShort := restrict branchRows branchInt

def rootShort := restrict rootRows rootInt

end

end Paley.Higher.ResidualTree
