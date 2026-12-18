/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Set.Card
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.LinearAlgebra.Projectivization.Action
public import Mathlib.LinearAlgebra.Projectivization.Cardinality

import Paley.Incidence.RichProjectivities

/-!
# `Paley.rich_projectivities`

Implements Theorem 1.3 (`thm:rich`): projective incidence bound
`#{g ∈ PGL₂(𝔽_p) : |S ∩ g·S| ≥ k} ≤ C |S|⁶ / k⁵` for `|S| ≤ 2√p` and `3 ≤ k ≤ |S|`.
-/

open scoped LinearAlgebra.Projectivization MatrixGroups Pointwise

public section

namespace Paley

theorem rich_projectivities :
    ∃ C : ℝ, 0 < C ∧
      ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 →
      ∀ (S : Set (ℙ (ZMod p) (Fin 2 → ZMod p))),
        (S.ncard : ℝ) ≤ 2 * Real.sqrt (p : ℝ) →
      ∀ (k : ℕ), 3 ≤ k → k ≤ S.ncard →
        ({g : PGL(Fin 2, ZMod p) | k ≤ (S ∩ g • S).ncard}.ncard : ℝ) ≤
          C * (S.ncard : ℝ) ^ 6 / (k : ℝ) ^ 5 :=
  Paley.Incidence.rich_projectivities

end Paley

end
