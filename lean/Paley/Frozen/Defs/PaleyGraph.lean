/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic

/-!
# Paley.paleyGraph

Definition of the Paley graph on a finite field of order `q ≡ 1 (mod 4)`.
-/

@[expose] public section

namespace Paley

/-- The Paley graph on a finite field `K` with `|K| ≡ 1 (mod 4)`: distinct `x, y ∈ K` are
adjacent iff `x - y` is a square. -/
def paleyGraph (K : Type*) [Field K] [Fintype K]
    (hq : Fintype.card K % 4 = 1) : SimpleGraph K where
  Adj x y := x ≠ y ∧ IsSquare (x - y)
  symm := ⟨fun _ _ h => by
    refine ⟨h.1.symm, ?_⟩
    have hneg : IsSquare (-1 : K) :=
      FiniteField.isSquare_neg_one_iff.mpr (by omega)
    simpa [neg_sub] using hneg.mul h.2⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

end Paley

end
