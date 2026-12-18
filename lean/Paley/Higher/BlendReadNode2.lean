/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.BlendExchangeData
public import Paley.Higher.BlendNode2ChainCert

import Mathlib.Tactic

/-!
Check all coefficients in the shifted pencil at node 2.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Higher.WideCert.Blend

open Paley.Tree Paley.Tree.Cholesky PairCert.Blend
open FourAxis.BlendRule
open FourAxis.ProductRule (ledger scale)

noncomputable section

open BlendNode2

set_option maxHeartbeats 0 in
-- Two matrices of order twelve at each of nine degrees.
theorem agreeNode2 : MatchNode rat supp 7 2 lineDen base slope := by
  unfold MatchNode Matches
  simp only [agree_iff]
  decide +kernel

theorem check_2 : NodeCheck spec supp.real 7 2 (account lineDen toll) :=
  node_check agreeNode2 (fun _ => Toll.positive) (fun _ => chain_positive)

end

end Paley.Higher.WideCert.Blend
