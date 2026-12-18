/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Data.ZMod.Basic
public import Paley.Frozen.Defs.PaleyCliqueConst
public import Paley.Frozen.Defs.PaleyGraph

import Paley.Basic.HansonPetridis

/-!
# `Paley.cliqueBound_c70711_hansonPetridis`

Implements Theorem 7.1 (`thm:hp`, Table 1 Row 4): `k (k - 1) ≤ (p - 1) / 2`,
`ω(G_p) ≤ (1 + √(2p - 1)) / 2`, and `c_* ≤ 1 / √2`.
-/

public section

namespace Paley

theorem cliqueBound_c70711_hansonPetridis :
    (∀ (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 1),
      let G := paleyGraph (ZMod p) (by simpa [ZMod.card] using hp4)
      (∀ (k : ℕ) (A : Finset (ZMod p)), G.IsNClique k A → k * (k - 1) ≤ (p - 1) / 2) ∧
      (G.cliqueNum : ℝ) ≤ (1 + Real.sqrt (2 * (p : ℝ) - 1)) / 2) ∧
    paleyCliqueConst ≤ ((1 / Real.sqrt 2 : ℝ) : EReal) :=
  ⟨fun p _ hp4 =>
      ⟨fun _ _ hA => Paley.Basic.hansonPetridis_clique_sq_le p hp4 hA,
        Paley.Basic.hansonPetridis_cliqueNum_le p hp4⟩,
    Paley.Basic.paleyCliqueConst_le_inv_sqrt_two⟩

end Paley

end
