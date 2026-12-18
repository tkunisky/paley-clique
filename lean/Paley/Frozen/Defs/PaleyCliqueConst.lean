/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Data.EReal.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.ZMod.Basic
public import Paley.Frozen.Defs.PaleyGraph

/-!
# Paley.paleyCliqueConst

Asymptotic Paley clique constant `c_*` (eq. (1.2)).
-/

@[expose] public section

namespace Paley

/-- The asymptotic Paley clique constant `c_* = limsup_{p ≡ 1 (mod 4) prime, p → ∞} ω(G_p)/√p`,
valued in `EReal` so the limsup carries no unboundedness fallback. `(1.1)` (`eq:c-star`, ). -/
noncomputable def paleyCliqueConst : EReal :=
  Filter.limsup
    (fun p : {p : ℕ // p.Prime ∧ p % 4 = 1} =>
      letI : Fact p.val.Prime := ⟨p.property.1⟩
      ((SimpleGraph.cliqueNum
        (paleyGraph (ZMod p.val) (by simpa [ZMod.card] using p.property.2)) : ℝ) /
        Real.sqrt (p.val : ℝ) : EReal))
    (Filter.comap Subtype.val Filter.atTop)

end Paley

end
