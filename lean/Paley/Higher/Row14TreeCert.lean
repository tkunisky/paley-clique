/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.Row14TreeGeometry

import Mathlib.Tactic

/-!
# Kernel certificates for the three tree matrices

The tests act directly on the entries defined by distance, the two separator
embeddings and the root source. A single packed product handles each matrix.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Higher.AnchorTree

open Matrix Finset Paley.Tree Paley.Tree.Cholesky
open Row13Tree (chunks embed)

noncomputable section

set_option maxHeartbeats 0 in
-- Check every entry of the 147 rows, including both orders in the symmetry test.
private theorem axis_entries : entries 147 axisInt = true := by
  decide +kernel

set_option maxHeartbeats 0 in
-- The packed product checks 147 columns in each congruence row.
private theorem axis_product : check 147 axisInt axisBits target = true := by
  decide +kernel

theorem axis_positive : (scaled 147 axisInt treeDen).PosDef :=
  positive (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
    axis_entries axis_product

set_option maxHeartbeats 0 in
-- Check every entry of the 147 rows, including both orders in the symmetry test.
private theorem branch_entries : entries 147 branchInt = true := by
  decide +kernel

set_option maxHeartbeats 0 in
-- The packed product checks 147 columns in each congruence row.
private theorem branch_product : check 147 branchInt branchBits target = true := by
  decide +kernel

theorem branch_positive : (scaled 147 branchInt treeDen).PosDef :=
  positive (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
    branch_entries branch_product

set_option maxHeartbeats 0 in
-- Check every entry of the 195 rows, including both orders in the symmetry test.
private theorem root_entries : entries 195 rootInt = true := by
  decide +kernel

set_option maxHeartbeats 0 in
-- The packed product checks 195 columns in each congruence row.
private theorem root_product : check 195 rootInt rootBits target = true := by
  decide +kernel

theorem root_positive : (scaled 195 rootInt treeDen).PosDef :=
  positive (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
    root_entries root_product

end

end Paley.Higher.AnchorTree
