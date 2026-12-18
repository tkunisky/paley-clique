/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.Row15TreeGeometry

import Mathlib.Tactic

/-!
Positivity of the three reduced quartic matrices
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Higher.ResidualTree

open Matrix Finset Paley.Tree Paley.Tree.Cholesky
open Row13Tree (chunks embed)

noncomputable section

open AnchorTree (entries check positive)

set_option maxHeartbeats 0 in
-- Check symmetry and the integer bound on every restricted entry.
private theorem axis_entries : entries 195 axisShort = true := by
  decide +kernel

set_option maxHeartbeats 0 in
-- Multiply the full congruence by a packed column of 195 entries.
private theorem axis_product : check 195 axisShort axisBits target = true := by
  decide +kernel

theorem axis_positive : (scaled 195 axisShort treeDen).PosDef :=
  positive (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
    axis_entries axis_product

set_option maxHeartbeats 0 in
-- Check symmetry and the integer bound on every restricted entry.
private theorem branch_entries : entries 174 branchShort = true := by
  decide +kernel

set_option maxHeartbeats 0 in
-- Multiply the full congruence by a packed column of 174 entries.
private theorem branch_product : check 174 branchShort branchBits target = true := by
  decide +kernel

theorem branch_positive : (scaled 174 branchShort treeDen).PosDef :=
  positive (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
    branch_entries branch_product

set_option maxHeartbeats 0 in
-- Check symmetry and the integer bound on every restricted entry.
private theorem root_entries : entries 231 rootShort = true := by
  decide +kernel

set_option maxHeartbeats 0 in
-- Multiply the full congruence by a packed column of 231 entries.
private theorem root_product : check 231 rootShort rootBits target = true := by
  decide +kernel

theorem root_positive : (scaled 231 rootShort treeDen).PosDef :=
  positive (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
    root_entries root_product

end

end Paley.Higher.ResidualTree
