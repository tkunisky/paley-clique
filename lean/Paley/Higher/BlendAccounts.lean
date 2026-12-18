/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.BlendExchangeData
public import Paley.Higher.BlendLedgerCert
public import Paley.Higher.BlendNode0ChainCert
public import Paley.Higher.BlendNode1ChainCert
public import Paley.Higher.BlendNode2ChainCert
public import Paley.Higher.BlendNode3ChainCert

import Mathlib.Tactic

/-!
Join the four rational accounts with the original charge in a single inequality.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Higher.WideCert.Blend

open Paley.Tree Paley.Tree.Cholesky PairCert.Blend
open FourAxis.BlendRule
open FourAxis.ProductRule (ledger scale)

noncomputable section

def budget : Fin 4 → ℕ → PairCert.Mat ℚ 12 :=
  ![account BlendNode0.lineDen BlendNode0.toll, account BlendNode1.lineDen BlendNode1.toll,
    account BlendNode2.lineDen BlendNode2.toll, account BlendNode3.lineDen BlendNode3.toll]

set_option maxHeartbeats 0 in
-- Compare the 48 by 48 matrix with the rational charge at all nine degrees.
theorem accounts : ∀ k : Fin 9, ∀ i j : Fin 48,
    rationalLedger (fun b => budget b k) (rat.charge 7 k) i j = (matrix k i j : ℚ) / ledgerDen := by
  simp only [agree_iff]
  decide +kernel

theorem common_cost {s : ℝ} (hs : s ∈ Set.Icc (-1 : ℝ) 1) :
    (ledger four.w (scale ℝ) (fun i => Allocation 7 (budget i) s)
      (chebEval 8 (fun k => spec.charge 7 k) s)).PosDef := by
  have h := Ledger.positive hs
  rw [ledger_poly (m := 7) (M := budget) (w := rat) accounts] at h
  exact h

end

end Paley.Higher.WideCert.Blend
