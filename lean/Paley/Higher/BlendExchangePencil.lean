/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.BlendAccounts
public import Paley.Higher.BlendCoefficientSymmetry
public import Paley.Higher.BlendReadNode0
public import Paley.Higher.BlendReadNode1
public import Paley.Higher.BlendReadNode2
public import Paley.Higher.BlendReadNode3

import Mathlib.Tactic

/-!
Join the four univariate tests and the common charge.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Higher.WideCert.Blend

open Paley.Tree Paley.Tree.Cholesky PairCert.Blend
open FourAxis.BlendRule
open FourAxis.ProductRule (ledger scale)

noncomputable section

theorem nodes (i : Fin 4) : NodeCheck spec supp.real 7 i (budget i) := by
  fin_cases i
  · exact check_0
  · exact check_1
  · exact check_2
  · exact check_3

theorem valid : FourAxis.ProductRule.Valid grid spec supp.real 7 := by
  refine ⟨by decide,
    (show (realMat rat.M).PosDef from mass_eq.symm ▸ BlendDual.mass_posDef),
    ?_, ?_, symm, ?_⟩
  · change 0 ≤ (rat.ρ : ℝ)
    exact_mod_cast show 0 ≤ rat.ρ by decide +kernel
  · simp [supp, spec, Spec.real]
  intro s hs
  refine ⟨fun i => Allocation 7 (budget i) s, ?_, common_cost hs,
    fun i => (nodes i s hs).1, fun i => (nodes i s hs).2⟩
  intro i
  fin_cases i <;> norm_num [scale]

end

end Paley.Higher.WideCert.Blend
