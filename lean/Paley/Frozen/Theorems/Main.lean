/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.ZMod.Basic
public import Paley.Frozen.Defs.PaleyGraph
import Paley.Higher.BlendCliqueBound
import Paley.Higher.Row23CliqueBound
import Paley.Higher.Table1Assembly

/-!
# Main eventual Paley graph clique bounds (`thm:main` and `thm:final-cubic`)
-/

public section

namespace Paley

/-- Theorem 1.1 (`thm:main`): for all sufficiently large primes `p ≡ 1 (mod 4)`,
`α(G_p) = ω(G_p) < 0.58300 * √p`. -/
theorem main :
    ∃ P₀ : ℕ, ∀ (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 1), P₀ ≤ p →
      let G := paleyGraph (ZMod p) (by simpa [ZMod.card] using hp4)
      G.indepNum = G.cliqueNum ∧
        (G.cliqueNum : ℝ) < (583 : ℝ) / 1000 * Real.sqrt (p : ℝ) :=
  eventually_cliqueNum_lt_c583

/-- Four-axis signed-cubic bound (`thm:final-cubic`): for all sufficiently large primes
`p ≡ 1 (mod 4)`, `α(G_p) = ω(G_p) ≤ (11879 / 20000) * √p = 0.59395 * √p`. -/
theorem main_c59395 :
    ∃ P₀ : ℕ, ∀ (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 1), P₀ ≤ p →
      let G := paleyGraph (ZMod p) (by simpa [ZMod.card] using hp4)
      G.indepNum = G.cliqueNum ∧
        (G.cliqueNum : ℝ) ≤ (11879 : ℝ) / 20000 * Real.sqrt (p : ℝ) :=
  Higher.main_of_final paleyCliqueConst_lt_c59395

end Paley

end
