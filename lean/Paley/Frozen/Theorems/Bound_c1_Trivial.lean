/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Paley.Frozen.Defs.PaleyCliqueConst
public import Paley.Frozen.Defs.PaleyGraph
public import Paley.Frozen.Defs.ProjConferenceMatrix

import Paley.Basic.ConferenceMatrix

/-!
# `Paley.cliqueBound_c1_trivial`

Implements Proposition 2.3 (`thm:trivial`, Table 1 Row 1): `C^2 = q I`, `ω(G_q) ≤ √q`,
equality when `q` is a square, and `c_* ≤ 1`.
-/

public section

namespace Paley

theorem cliqueBound_c1_trivial :
    (∀ (K : Type*) [Field K] [Fintype K] [DecidableEq K] (hq : Fintype.card K % 4 = 1),
      projConferenceMatrix K hq * projConferenceMatrix K hq =
        (Fintype.card K : ℤ) • (1 : Matrix (Option K) (Option K) ℤ) ∧
      ((paleyGraph K hq).cliqueNum : ℝ) ≤ Real.sqrt (Fintype.card K : ℝ) ∧
      (IsSquare (Fintype.card K) →
        ((paleyGraph K hq).cliqueNum : ℝ) = Real.sqrt (Fintype.card K : ℝ))) ∧
    paleyCliqueConst ≤ (1 : EReal) :=
  ⟨fun _ _ _ _ hq =>
      ⟨Paley.Basic.projConferenceMatrix_mul_self hq,
        Paley.Basic.paleyGraph_cliqueNum_le_sqrt hq,
        Paley.Basic.paleyGraph_cliqueNum_eq_sqrt_of_isSquare hq⟩,
    Paley.Basic.paleyCliqueConst_le_one⟩

end Paley

end
