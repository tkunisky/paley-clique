/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Data.Finset.Basic

/-!
# Paley.indepLocalization

Independent-set localization `G_{p,I}`.
-/

@[expose] public section

namespace Paley

/-- The localization `G_{p,I}` of a graph `G` at a vertex set `I`: the subgraph induced on
vertices outside `I` adjacent to none of `I`. -/
def indepLocalization {V : Type*} (G : SimpleGraph V) (I : Finset V) :
    SimpleGraph {v : V // v ∉ I ∧ ∀ u ∈ I, ¬ G.Adj v u} :=
  G.induce {v : V | v ∉ I ∧ ∀ u ∈ I, ¬ G.Adj v u}

end Paley

end
