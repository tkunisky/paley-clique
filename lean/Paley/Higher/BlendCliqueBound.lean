/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.EventuallyStrict
import Paley.Higher.BlendJointLimits
import Mathlib.Tactic

/-!
# Six signed Mellin coordinates and an upper bound of 0.583

The additional pair kernel uses the centered square of the quartet value.
Its diagonal correction is retained in the finite clique comparison.
-/

public section

namespace Paley

theorem paleyCliqueConst_lt_c583 :
    paleyCliqueConst < ((583 / 1000 : ℝ) : EReal) :=
  Higher.BlendTree.blend_bound

theorem strictImprovement_blend :
    paleyCliqueConst < ((583 / 1000 : ℝ) : EReal) ∧
      (583 / 1000 : ℝ) < 11697 / 20000 :=
  ⟨paleyCliqueConst_lt_c583, by norm_num⟩

theorem blend_lt_hansonPetridis :
    paleyCliqueConst < ((583 / 1000 : ℝ) : EReal) ∧
      (583 / 1000 : ℝ) < 1 / Real.sqrt 2 := by
  refine ⟨paleyCliqueConst_lt_c583, (lt_div_iff₀ (by positivity)).mpr ?_⟩
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]

/-- For every sufficiently large prime congruent to one modulo four. -/
theorem eventually_cliqueNum_lt_c583 :
    ∃ P₀ : ℕ, ∀ (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 1), P₀ ≤ p →
      let G := paleyGraph (ZMod p) (by simpa [ZMod.card] using hp4)
      G.indepNum = G.cliqueNum ∧ (G.cliqueNum : ℝ) < 583 / 1000 * Real.sqrt (p : ℝ) :=
  eventually_cliqueNum_lt_of_const_lt paleyCliqueConst_lt_c583

end Paley

end
