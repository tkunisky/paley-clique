/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Frozen.Defs.PaleyCliqueConst
import Paley.Arithmetic.OpenWordCancellation
import Paley.Higher.Row14JointBound
import Mathlib.Tactic

/-!
# Averaging over the third anchor

The signed line and deterministic tree estimates give a joint price for two anchor
polynomials. The prime frame estimate transfers the comparison to clique sequences.
-/

public section

namespace Paley

/-- Table 1, Row 14. -/
theorem paleyCliqueConst_lt_c6100 :
    paleyCliqueConst < ((6100 / 10000 : ℝ) : EReal) :=
  Higher.AnchorTree.row14_of_openWord Arithmetic.MellinByConference.openWordCancellation

theorem strictImprovement_anchorAverage :
    paleyCliqueConst < ((6100 / 10000 : ℝ) : EReal) ∧
      (6100 / 10000 : ℝ) < 1 / Real.sqrt 2 := by
  refine ⟨paleyCliqueConst_lt_c6100, (lt_div_iff₀ (by positivity)).mpr ?_⟩
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]

end Paley

end
