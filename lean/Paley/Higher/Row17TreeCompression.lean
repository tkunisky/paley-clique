/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.Row17TreePullback

import Mathlib.Tactic

/-!
Verifying each row in the three full matrices
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Higher.ExchangeTree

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

-- Check one set of rows at a time to control the memory use of kernel reduction.
set_option Elab.async false

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
-- The columns include repeated and omitted coordinates.
private theorem axis_0 :
    rows 556 244 axisInt axisShort axisTags 0 32 = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
-- The columns include repeated and omitted coordinates.
private theorem axis_32 :
    rows 556 244 axisInt axisShort axisTags 32 64 = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
-- The columns include repeated and omitted coordinates.
private theorem axis_64 :
    rows 556 244 axisInt axisShort axisTags 64 96 = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
-- The columns include repeated and omitted coordinates.
private theorem axis_96 :
    rows 556 244 axisInt axisShort axisTags 96 128 = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
-- The columns include repeated and omitted coordinates.
private theorem axis_128 :
    rows 556 244 axisInt axisShort axisTags 128 160 = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
-- The columns include repeated and omitted coordinates.
private theorem axis_160 :
    rows 556 244 axisInt axisShort axisTags 160 192 = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
-- The columns include repeated and omitted coordinates.
private theorem axis_192 :
    rows 556 244 axisInt axisShort axisTags 192 224 = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
-- The columns include repeated and omitted coordinates.
private theorem axis_224 :
    rows 556 244 axisInt axisShort axisTags 224 256 = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
-- The columns include repeated and omitted coordinates.
private theorem axis_256 :
    rows 556 244 axisInt axisShort axisTags 256 288 = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
-- The columns include repeated and omitted coordinates.
private theorem axis_288 :
    rows 556 244 axisInt axisShort axisTags 288 320 = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
-- The columns include repeated and omitted coordinates.
private theorem axis_320 :
    rows 556 244 axisInt axisShort axisTags 320 352 = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
-- The columns include repeated and omitted coordinates.
private theorem axis_352 :
    rows 556 244 axisInt axisShort axisTags 352 384 = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
-- The columns include repeated and omitted coordinates.
private theorem axis_384 :
    rows 556 244 axisInt axisShort axisTags 384 416 = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
-- The columns include repeated and omitted coordinates.
private theorem axis_416 :
    rows 556 244 axisInt axisShort axisTags 416 448 = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
-- The columns include repeated and omitted coordinates.
private theorem axis_448 :
    rows 556 244 axisInt axisShort axisTags 448 480 = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
-- The columns include repeated and omitted coordinates.
private theorem axis_480 :
    rows 556 244 axisInt axisShort axisTags 480 512 = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
-- The columns include repeated and omitted coordinates.
private theorem axis_512 :
    rows 556 244 axisInt axisShort axisTags 512 544 = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
-- The columns include repeated and omitted coordinates.
private theorem axis_544 :
    rows 556 244 axisInt axisShort axisTags 544 556 = true := by
  decide +kernel

theorem axis_pullback : pullback 556 244 axisInt axisShort axisTags = true :=
  finish (join (join (join (join axis_0 axis_32)
    (join axis_64 axis_96))
    (join (join axis_128 axis_160)
    (join axis_192 (join axis_224 axis_256))))
    (join (join (join axis_288 axis_320)
    (join axis_352 axis_384))
    (join (join axis_416 axis_448)
    (join axis_480 (join axis_512 axis_544)))))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
-- The columns include repeated and omitted coordinates.
private theorem branch_0 :
    rows 556 223 branchInt branchShort branchTags 0 32 = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
-- The columns include repeated and omitted coordinates.
private theorem branch_32 :
    rows 556 223 branchInt branchShort branchTags 32 64 = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
-- The columns include repeated and omitted coordinates.
private theorem branch_64 :
    rows 556 223 branchInt branchShort branchTags 64 96 = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
-- The columns include repeated and omitted coordinates.
private theorem branch_96 :
    rows 556 223 branchInt branchShort branchTags 96 128 = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
-- The columns include repeated and omitted coordinates.
private theorem branch_128 :
    rows 556 223 branchInt branchShort branchTags 128 160 = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
-- The columns include repeated and omitted coordinates.
private theorem branch_160 :
    rows 556 223 branchInt branchShort branchTags 160 192 = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
-- The columns include repeated and omitted coordinates.
private theorem branch_192 :
    rows 556 223 branchInt branchShort branchTags 192 224 = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
-- The columns include repeated and omitted coordinates.
private theorem branch_224 :
    rows 556 223 branchInt branchShort branchTags 224 256 = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
-- The columns include repeated and omitted coordinates.
private theorem branch_256 :
    rows 556 223 branchInt branchShort branchTags 256 288 = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
-- The columns include repeated and omitted coordinates.
private theorem branch_288 :
    rows 556 223 branchInt branchShort branchTags 288 320 = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
-- The columns include repeated and omitted coordinates.
private theorem branch_320 :
    rows 556 223 branchInt branchShort branchTags 320 352 = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
-- The columns include repeated and omitted coordinates.
private theorem branch_352 :
    rows 556 223 branchInt branchShort branchTags 352 384 = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
-- The columns include repeated and omitted coordinates.
private theorem branch_384 :
    rows 556 223 branchInt branchShort branchTags 384 416 = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
-- The columns include repeated and omitted coordinates.
private theorem branch_416 :
    rows 556 223 branchInt branchShort branchTags 416 448 = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
-- The columns include repeated and omitted coordinates.
private theorem branch_448 :
    rows 556 223 branchInt branchShort branchTags 448 480 = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
-- The columns include repeated and omitted coordinates.
private theorem branch_480 :
    rows 556 223 branchInt branchShort branchTags 480 512 = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
-- The columns include repeated and omitted coordinates.
private theorem branch_512 :
    rows 556 223 branchInt branchShort branchTags 512 544 = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
-- The columns include repeated and omitted coordinates.
private theorem branch_544 :
    rows 556 223 branchInt branchShort branchTags 544 556 = true := by
  decide +kernel

theorem branch_pullback : pullback 556 223 branchInt branchShort branchTags = true :=
  finish (join (join (join (join branch_0 branch_32)
    (join branch_64 branch_96))
    (join (join branch_128 branch_160)
    (join branch_192 (join branch_224 branch_256))))
    (join (join (join branch_288 branch_320)
    (join branch_352 branch_384))
    (join (join branch_416 branch_448)
    (join branch_480 (join branch_512 branch_544)))))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
-- The columns include repeated and omitted coordinates.
private theorem root_0 :
    rows 740 296 rootInt rootShort rootTags 0 32 = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
-- The columns include repeated and omitted coordinates.
private theorem root_32 :
    rows 740 296 rootInt rootShort rootTags 32 64 = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
-- The columns include repeated and omitted coordinates.
private theorem root_64 :
    rows 740 296 rootInt rootShort rootTags 64 96 = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
-- The columns include repeated and omitted coordinates.
private theorem root_96 :
    rows 740 296 rootInt rootShort rootTags 96 128 = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
-- The columns include repeated and omitted coordinates.
private theorem root_128 :
    rows 740 296 rootInt rootShort rootTags 128 160 = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
-- The columns include repeated and omitted coordinates.
private theorem root_160 :
    rows 740 296 rootInt rootShort rootTags 160 192 = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
-- The columns include repeated and omitted coordinates.
private theorem root_192 :
    rows 740 296 rootInt rootShort rootTags 192 224 = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
-- The columns include repeated and omitted coordinates.
private theorem root_224 :
    rows 740 296 rootInt rootShort rootTags 224 256 = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
-- The columns include repeated and omitted coordinates.
private theorem root_256 :
    rows 740 296 rootInt rootShort rootTags 256 288 = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
-- The columns include repeated and omitted coordinates.
private theorem root_288 :
    rows 740 296 rootInt rootShort rootTags 288 320 = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
-- The columns include repeated and omitted coordinates.
private theorem root_320 :
    rows 740 296 rootInt rootShort rootTags 320 352 = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
-- The columns include repeated and omitted coordinates.
private theorem root_352 :
    rows 740 296 rootInt rootShort rootTags 352 384 = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
-- The columns include repeated and omitted coordinates.
private theorem root_384 :
    rows 740 296 rootInt rootShort rootTags 384 416 = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
-- The columns include repeated and omitted coordinates.
private theorem root_416 :
    rows 740 296 rootInt rootShort rootTags 416 448 = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
-- The columns include repeated and omitted coordinates.
private theorem root_448 :
    rows 740 296 rootInt rootShort rootTags 448 480 = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
-- The columns include repeated and omitted coordinates.
private theorem root_480 :
    rows 740 296 rootInt rootShort rootTags 480 512 = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
-- The columns include repeated and omitted coordinates.
private theorem root_512 :
    rows 740 296 rootInt rootShort rootTags 512 544 = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
-- The columns include repeated and omitted coordinates.
private theorem root_544 :
    rows 740 296 rootInt rootShort rootTags 544 576 = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
-- The columns include repeated and omitted coordinates.
private theorem root_576 :
    rows 740 296 rootInt rootShort rootTags 576 608 = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
-- The columns include repeated and omitted coordinates.
private theorem root_608 :
    rows 740 296 rootInt rootShort rootTags 608 640 = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
-- The columns include repeated and omitted coordinates.
private theorem root_640 :
    rows 740 296 rootInt rootShort rootTags 640 672 = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
-- The columns include repeated and omitted coordinates.
private theorem root_672 :
    rows 740 296 rootInt rootShort rootTags 672 704 = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
-- The columns include repeated and omitted coordinates.
private theorem root_704 :
    rows 740 296 rootInt rootShort rootTags 704 736 = true := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
-- The columns include repeated and omitted coordinates.
private theorem root_736 :
    rows 740 296 rootInt rootShort rootTags 736 740 = true := by
  decide +kernel

theorem root_pullback : pullback 740 296 rootInt rootShort rootTags = true :=
  finish (join (join (join (join root_0 (join root_32 root_64))
    (join root_96 (join root_128 root_160)))
    (join (join root_192 (join root_224 root_256))
    (join root_288 (join root_320 root_352))))
    (join (join (join root_384 (join root_416 root_448))
    (join root_480 (join root_512 root_544)))
    (join (join root_576 (join root_608 root_640))
    (join root_672 (join root_704 root_736)))))

end

end Paley.Higher.ExchangeTree
