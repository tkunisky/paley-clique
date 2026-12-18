/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Frozen.Defs.PaleyCliqueConst
import Paley.Arithmetic.OpenWordCancellation
import Paley.Higher.Row13JointLimit
import Mathlib.Tactic

/-!
# The length-three path bound

The joint scalar limit uses the open-word cancellation estimate for all field sizes.
The last step applies the resulting obstruction to prime clique sequences.
-/

public section

namespace Paley

/-- Table 1, Row 13. -/
theorem paleyCliqueConst_lt_c6148 :
    paleyCliqueConst < ((6148 / 10000 : ℝ) : EReal) :=
  Higher.SignedLines.row13_of_openWord Arithmetic.MellinByConference.openWordCancellation

theorem strictImprovement_lengthThree :
    paleyCliqueConst < ((6148 / 10000 : ℝ) : EReal) ∧
      (6148 / 10000 : ℝ) < 1 / Real.sqrt 2 := by
  refine ⟨paleyCliqueConst_lt_c6148, (lt_div_iff₀ (by positivity)).mpr ?_⟩
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]

end Paley

end
