/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.ProductTreeGeometry
public import Paley.Higher.ProductTreeFactors
public import Paley.Higher.WideTreeCheck
public import Paley.Higher.WideBlockTests
import Mathlib.Tactic

/-!
Positivity of the three compressed four-input tree matrices
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Higher.ProductTree

open Matrix Finset Paley.Tree Paley.Tree.Cholesky
open Row13Tree (chunks embed)

noncomputable section

open AnchorTree (entries every_iff inBatches)
open WideTree (check positive)
open WideCert (part combine finish)

-- Limit the memory used to reduce the large integer matrices.
set_option Elab.async false

private def entryRow (n : ℕ) (A : Table) (i : ℕ) :=
  every n fun j => decide (A i j = A j i ∧ |A i j| ≤ 2 ^ 116)

private theorem entryCheck {n : ℕ} {A : Table}
    (h : part (entryRow n A) 0 n = true) : entries n A = true := by
  have hh := finish h
  simp only [entries, entryRow, every_iff, inBatches] at hh ⊢
  intro i _ j hj
  exact hh (16*i+j) (by omega)

set_option maxHeartbeats 0 in
-- Check symmetry and both bounds for each entry of these rows.
private theorem axis_0 :
    part (entryRow 244 axisShort) 0 48 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
-- Check symmetry and both bounds for each entry of these rows.
private theorem axis_48 :
    part (entryRow 244 axisShort) 48 96 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
-- Check symmetry and both bounds for each entry of these rows.
private theorem axis_96 :
    part (entryRow 244 axisShort) 96 144 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
-- Check symmetry and both bounds for each entry of these rows.
private theorem axis_144 :
    part (entryRow 244 axisShort) 144 192 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
-- Check symmetry and both bounds for each entry of these rows.
private theorem axis_192 :
    part (entryRow 244 axisShort) 192 240 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
-- Check symmetry and both bounds for each entry of these rows.
private theorem axis_240 :
    part (entryRow 244 axisShort) 240 244 = true := by
  decide +kernel

private theorem axis_entries : entries 244 axisShort = true :=
  entryCheck (combine (combine axis_0 (combine axis_48 axis_96))
    (combine axis_144 (combine axis_192 axis_240)))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
-- Multiply by a packed column of 244 entries.
private theorem axis_product : check 244 axisShort axisBits target = true := by
  decide +kernel

theorem axis_positive : (scaled 244 axisShort treeDen).PosDef :=
  positive (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
    axis_entries axis_product

set_option maxHeartbeats 0 in
-- Check symmetry and both bounds for each entry of these rows.
private theorem branch_0 :
    part (entryRow 223 branchShort) 0 48 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
-- Check symmetry and both bounds for each entry of these rows.
private theorem branch_48 :
    part (entryRow 223 branchShort) 48 96 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
-- Check symmetry and both bounds for each entry of these rows.
private theorem branch_96 :
    part (entryRow 223 branchShort) 96 144 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
-- Check symmetry and both bounds for each entry of these rows.
private theorem branch_144 :
    part (entryRow 223 branchShort) 144 192 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
-- Check symmetry and both bounds for each entry of these rows.
private theorem branch_192 :
    part (entryRow 223 branchShort) 192 223 = true := by
  decide +kernel

private theorem branch_entries : entries 223 branchShort = true :=
  entryCheck (combine (combine branch_0 branch_48)
    (combine branch_96 (combine branch_144 branch_192)))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
-- Multiply by a packed column of 223 entries.
private theorem branch_product : check 223 branchShort branchBits target = true := by
  decide +kernel

theorem branch_positive : (scaled 223 branchShort treeDen).PosDef :=
  positive (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
    branch_entries branch_product

set_option maxHeartbeats 0 in
-- Check symmetry and both bounds for each entry of these rows.
private theorem root_0 :
    part (entryRow 296 rootShort) 0 48 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
-- Check symmetry and both bounds for each entry of these rows.
private theorem root_48 :
    part (entryRow 296 rootShort) 48 96 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
-- Check symmetry and both bounds for each entry of these rows.
private theorem root_96 :
    part (entryRow 296 rootShort) 96 144 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
-- Check symmetry and both bounds for each entry of these rows.
private theorem root_144 :
    part (entryRow 296 rootShort) 144 192 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
-- Check symmetry and both bounds for each entry of these rows.
private theorem root_192 :
    part (entryRow 296 rootShort) 192 240 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
-- Check symmetry and both bounds for each entry of these rows.
private theorem root_240 :
    part (entryRow 296 rootShort) 240 288 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
-- Check symmetry and both bounds for each entry of these rows.
private theorem root_288 :
    part (entryRow 296 rootShort) 288 296 = true := by
  decide +kernel

private theorem root_entries : entries 296 rootShort = true :=
  entryCheck (combine (combine root_0 (combine root_48 root_96))
    (combine (combine root_144 root_192)
    (combine root_240 root_288)))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
-- Multiply by a packed column of 296 entries.
private theorem root_product : check 296 rootShort rootBits target = true := by
  decide +kernel

theorem root_positive : (scaled 296 rootShort treeDen).PosDef :=
  positive (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
    root_entries root_product

end

end Paley.Higher.ProductTree
