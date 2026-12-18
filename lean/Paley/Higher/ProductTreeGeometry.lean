/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.ProductTreeData
public import Paley.Higher.ProductPairData
public import Paley.Higher.Row17TreePullback
import Mathlib.Tactic

/-!
The full quartic tree and the three compressed matrices
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Higher.ProductTree

open Matrix Finset Paley.Tree Paley.Tree.Cholesky
open Row13Tree (chunks embed)

noncomputable section

export ExchangeTree (readIndex slot start localIndex rootIndex rootSlot weight past lagOf
  alternating swap node remote letters kind diag link axisCode pastIndex restrict
  pullback pullback_pos)

def sepNum : Table := embed 73 (readIndex sepIds) sepSmall

def stateNum : Table := embed 94 (readIndex stateIds) stateSmall

def rootR : Table := fun i j =>
  let a := weight i
  let b := weight j
  if i % 4 < 2 ∧ j % 4 < 2 then
    PairCert.Product.RNum (2 * a + i % 4) (2 * b + j % 4) *
      (treeDen / PairCert.Product.den) / 4 ^ (a + b)
  else 0

def mix (rows : ℕ → ℕ → ℕ) : Table := fun i j =>
  power (rows (i / 4) (j / 4)) (i % 4) (j % 4)

def sep (k : ℕ) : Table := embed 184 (localIndex k) sepNum

def axisInt : Table :=
  mix axisCode + sep 0 + sep 1 + embed 184 pastIndex stateNum -
    embed 184 (slot nextInv) stateNum

def branchInt : Table :=
  mix (diag 3) + sep 0 + sep 1 + sep 2 - embed 184 (slot keepInv) sepNum

def rootInt : Table :=
  mix (diag 4) + sep 0 + sep 1 + sep 2 + sep 3 - embed 20 rootSlot rootR

def axisShort := restrict axisRows axisInt

def branchShort := restrict branchRows branchInt

def rootShort := restrict rootRows rootInt

end

end Paley.Higher.ProductTree
