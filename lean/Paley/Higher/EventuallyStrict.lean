/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Basic.ConferenceMatrix
import Mathlib.Order.LiminfLimsup
import Mathlib.Tactic

/-!
# From a strict limsup bound to the eventual strict graph inequality

This is the variable-constant version of the argument in `Higher.main_of_final`.
Primality already gives the positivity needed to clear the denominator.
-/

public section

namespace Paley

theorem eventually_cliqueNum_lt_of_const_lt {c : ℝ}
    (h : paleyCliqueConst < (c : EReal)) :
    ∃ P₀ : ℕ, ∀ (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 1), P₀ ≤ p →
      let G := paleyGraph (ZMod p) (by simpa [ZMod.card] using hp4)
      G.indepNum = G.cliqueNum ∧ (G.cliqueNum : ℝ) < c * Real.sqrt (p : ℝ) := by
  have hev := Filter.eventually_lt_of_limsup_lt h
  rw [Filter.eventually_comap] at hev
  obtain ⟨P₀, hP₀⟩ := Filter.eventually_atTop.mp hev
  refine ⟨P₀, fun p hp hp4 hle => ?_⟩
  have hq4 : Fintype.card (ZMod p) % 4 = 1 := by simpa [ZMod.card] using hp4
  refine ⟨Basic.paleyGraph_indepNum_eq_cliqueNum hq4, ?_⟩
  have hpos : (0 : ℝ) < Real.sqrt (p : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hp.out.pos)
  apply (div_lt_iff₀ hpos).mp
  exact EReal.coe_lt_coe_iff.mp (hP₀ p hle ⟨p, hp.out, hp4⟩ rfl)

end Paley

end
