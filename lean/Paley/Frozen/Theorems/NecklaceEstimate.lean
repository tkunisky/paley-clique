/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic

import Paley.Arithmetic.NecklaceSealingComplete

/-!
# `Paley.necklace_estimate`

Implements Theorem 3.1 (`thm:neck`) via the unconditional
stalk-rank inequality and removable-puncture proof in `Paley.Arithmetic.NecklaceSealingComplete`.
-/

public section

namespace Paley

theorem necklace_estimate :
    ∀ (a : ℕ), ∃ C : ℝ, 0 < C ∧
      ∀ (K : Type) [Field K] [Fintype K] [DecidableEq K],
        Fintype.card K % 4 = 1 →
      ∀ (B : Finset K), B.card ≤ a →
      ∀ (k : ℕ) (hk : 1 ≤ k) (Z : Fin k → Finset K),
        (∀ i, (Z i).Nonempty ∧ Z i ⊆ B) →
        |∑ x : Fin k → K,
            ∏ i : Fin k,
              (∏ z ∈ Z i, (quadraticChar K (x i - z) : ℝ)) *
                (quadraticChar K
                  (x ⟨(i.val + 1) % k,
                    Nat.mod_lt _ (Nat.lt_of_lt_of_le Nat.zero_lt_one hk)⟩ -
                    x i) : ℝ)| ≤
          C * ((a + 1 : ℝ) ^ (k - 2)) * (Fintype.card K : ℝ) ^ (((k : ℝ) + 1) / 2) :=
  Paley.Arithmetic.NecklaceSealingComplete.necklace_estimate_unconditional

end Paley

end
