/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.Row15TreePullback

import Mathlib.Tactic

/-!
Verifying each row in the three full matrices
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Higher.ResidualTree

open Matrix Finset Paley.Tree Paley.Tree.Cholesky
open Row13Tree (chunks embed)

noncomputable section

open AnchorTree (every_iff inBatches)

/-- Split the check so row evaluation can release memory between proofs. -/
def rows (n m : ℕ) (A B : Table) (tags a b : ℕ) :=
  every (b - a) fun i => every n fun j =>
    decide (A (a+i) j = embed m (readIndex tags) B (a+i) j)

private theorem join {n m : ℕ} {A B : Table} {t a b c : ℕ}
    (h : rows n m A B t a b = true) (h' : rows n m A B t b c = true) :
    rows n m A B t a c = true := by
  simp only [rows, every_iff] at *
  intro i hi
  by_cases hlt : a+i < b
  · exact h i (by omega)
  · have he := h' (a+i-b) (by omega)
    rwa [show b + (a+i-b) = a+i by omega] at he

private theorem finish {n m : ℕ} {A B : Table} {t : ℕ}
    (h : rows n m A B t 0 n = true) : pullback n m A B t = true := by
  simp only [pullback, inBatches, every_iff, rows, Nat.sub_zero, Nat.zero_add] at *
  intro i _ j hj
  exact h (16*i+j) (by omega)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
-- The columns include repeated and omitted coordinates.
private theorem axis_0 :
    rows 417 195 axisInt axisShort axisTags 0 32 = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
-- The columns include repeated and omitted coordinates.
private theorem axis_32 :
    rows 417 195 axisInt axisShort axisTags 32 64 = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
-- The columns include repeated and omitted coordinates.
private theorem axis_64 :
    rows 417 195 axisInt axisShort axisTags 64 96 = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
-- The columns include repeated and omitted coordinates.
private theorem axis_96 :
    rows 417 195 axisInt axisShort axisTags 96 128 = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
-- The columns include repeated and omitted coordinates.
private theorem axis_128 :
    rows 417 195 axisInt axisShort axisTags 128 160 = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
-- The columns include repeated and omitted coordinates.
private theorem axis_160 :
    rows 417 195 axisInt axisShort axisTags 160 192 = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
-- The columns include repeated and omitted coordinates.
private theorem axis_192 :
    rows 417 195 axisInt axisShort axisTags 192 224 = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
-- The columns include repeated and omitted coordinates.
private theorem axis_224 :
    rows 417 195 axisInt axisShort axisTags 224 256 = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
-- The columns include repeated and omitted coordinates.
private theorem axis_256 :
    rows 417 195 axisInt axisShort axisTags 256 288 = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
-- The columns include repeated and omitted coordinates.
private theorem axis_288 :
    rows 417 195 axisInt axisShort axisTags 288 320 = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
-- The columns include repeated and omitted coordinates.
private theorem axis_320 :
    rows 417 195 axisInt axisShort axisTags 320 352 = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
-- The columns include repeated and omitted coordinates.
private theorem axis_352 :
    rows 417 195 axisInt axisShort axisTags 352 384 = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
-- The columns include repeated and omitted coordinates.
private theorem axis_384 :
    rows 417 195 axisInt axisShort axisTags 384 416 = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
-- The columns include repeated and omitted coordinates.
private theorem axis_416 :
    rows 417 195 axisInt axisShort axisTags 416 417 = true := by
  decide +kernel

theorem axis_pullback : pullback 417 195 axisInt axisShort axisTags = true :=
  finish (join (join (join axis_0 (join axis_32 axis_64))
    (join (join axis_96 axis_128)
    (join axis_160 axis_192)))
    (join (join axis_224 (join axis_256 axis_288))
    (join (join axis_320 axis_352)
    (join axis_384 axis_416))))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
-- The columns include repeated and omitted coordinates.
private theorem branch_0 :
    rows 417 174 branchInt branchShort branchTags 0 32 = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
-- The columns include repeated and omitted coordinates.
private theorem branch_32 :
    rows 417 174 branchInt branchShort branchTags 32 64 = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
-- The columns include repeated and omitted coordinates.
private theorem branch_64 :
    rows 417 174 branchInt branchShort branchTags 64 96 = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
-- The columns include repeated and omitted coordinates.
private theorem branch_96 :
    rows 417 174 branchInt branchShort branchTags 96 128 = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
-- The columns include repeated and omitted coordinates.
private theorem branch_128 :
    rows 417 174 branchInt branchShort branchTags 128 160 = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
-- The columns include repeated and omitted coordinates.
private theorem branch_160 :
    rows 417 174 branchInt branchShort branchTags 160 192 = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
-- The columns include repeated and omitted coordinates.
private theorem branch_192 :
    rows 417 174 branchInt branchShort branchTags 192 224 = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
-- The columns include repeated and omitted coordinates.
private theorem branch_224 :
    rows 417 174 branchInt branchShort branchTags 224 256 = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
-- The columns include repeated and omitted coordinates.
private theorem branch_256 :
    rows 417 174 branchInt branchShort branchTags 256 288 = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
-- The columns include repeated and omitted coordinates.
private theorem branch_288 :
    rows 417 174 branchInt branchShort branchTags 288 320 = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
-- The columns include repeated and omitted coordinates.
private theorem branch_320 :
    rows 417 174 branchInt branchShort branchTags 320 352 = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
-- The columns include repeated and omitted coordinates.
private theorem branch_352 :
    rows 417 174 branchInt branchShort branchTags 352 384 = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
-- The columns include repeated and omitted coordinates.
private theorem branch_384 :
    rows 417 174 branchInt branchShort branchTags 384 416 = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
-- The columns include repeated and omitted coordinates.
private theorem branch_416 :
    rows 417 174 branchInt branchShort branchTags 416 417 = true := by
  decide +kernel

theorem branch_pullback : pullback 417 174 branchInt branchShort branchTags = true :=
  finish (join (join (join branch_0 (join branch_32 branch_64))
    (join (join branch_96 branch_128)
    (join branch_160 branch_192)))
    (join (join branch_224 (join branch_256 branch_288))
    (join (join branch_320 branch_352)
    (join branch_384 branch_416))))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
-- The columns include repeated and omitted coordinates.
private theorem root_0 :
    rows 555 231 rootInt rootShort rootTags 0 32 = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
-- The columns include repeated and omitted coordinates.
private theorem root_32 :
    rows 555 231 rootInt rootShort rootTags 32 64 = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
-- The columns include repeated and omitted coordinates.
private theorem root_64 :
    rows 555 231 rootInt rootShort rootTags 64 96 = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
-- The columns include repeated and omitted coordinates.
private theorem root_96 :
    rows 555 231 rootInt rootShort rootTags 96 128 = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
-- The columns include repeated and omitted coordinates.
private theorem root_128 :
    rows 555 231 rootInt rootShort rootTags 128 160 = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
-- The columns include repeated and omitted coordinates.
private theorem root_160 :
    rows 555 231 rootInt rootShort rootTags 160 192 = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
-- The columns include repeated and omitted coordinates.
private theorem root_192 :
    rows 555 231 rootInt rootShort rootTags 192 224 = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
-- The columns include repeated and omitted coordinates.
private theorem root_224 :
    rows 555 231 rootInt rootShort rootTags 224 256 = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
-- The columns include repeated and omitted coordinates.
private theorem root_256 :
    rows 555 231 rootInt rootShort rootTags 256 288 = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
-- The columns include repeated and omitted coordinates.
private theorem root_288 :
    rows 555 231 rootInt rootShort rootTags 288 320 = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
-- The columns include repeated and omitted coordinates.
private theorem root_320 :
    rows 555 231 rootInt rootShort rootTags 320 352 = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
-- The columns include repeated and omitted coordinates.
private theorem root_352 :
    rows 555 231 rootInt rootShort rootTags 352 384 = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
-- The columns include repeated and omitted coordinates.
private theorem root_384 :
    rows 555 231 rootInt rootShort rootTags 384 416 = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
-- The columns include repeated and omitted coordinates.
private theorem root_416 :
    rows 555 231 rootInt rootShort rootTags 416 448 = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
-- The columns include repeated and omitted coordinates.
private theorem root_448 :
    rows 555 231 rootInt rootShort rootTags 448 480 = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
-- The columns include repeated and omitted coordinates.
private theorem root_480 :
    rows 555 231 rootInt rootShort rootTags 480 512 = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
-- The columns include repeated and omitted coordinates.
private theorem root_512 :
    rows 555 231 rootInt rootShort rootTags 512 544 = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
-- The columns include repeated and omitted coordinates.
private theorem root_544 :
    rows 555 231 rootInt rootShort rootTags 544 555 = true := by
  decide +kernel

theorem root_pullback : pullback 555 231 rootInt rootShort rootTags = true :=
  finish (join (join (join (join root_0 root_32)
    (join root_64 root_96))
    (join (join root_128 root_160)
    (join root_192 (join root_224 root_256))))
    (join (join (join root_288 root_320)
    (join root_352 root_384))
    (join (join root_416 root_448)
    (join root_480 (join root_512 root_544)))))

end

end Paley.Higher.ResidualTree
