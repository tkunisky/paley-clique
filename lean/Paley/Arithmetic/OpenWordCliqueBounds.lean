/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Frozen.Defs.PaleyCliqueConst
import Paley.Arithmetic.OpenWordCancellation
import Paley.FreeProb.Rows7To12MomentBoundDischarge
import Mathlib.Tactic

/-!
# The open-word bounds through the two-weight test

The arithmetic input is proved uniformly over finite fields.
The model comparison and the certificate in the tree give the last bound.
-/

public section

namespace Paley

private theorem openWordBounds : FreeProb.Rows7To12UnconditionalComparisonPush.Bounds :=
  FreeProb.Rows7To12MomentBoundDischargePush.rows7To12_of_openWord_only
    Arithmetic.MellinByConference.openWordCancellation

/-- Table 1, Row 7. -/
theorem paleyCliqueConst_lt_c66605 : paleyCliqueConst < ((66605 / 100000 : ℝ) : EReal) :=
  openWordBounds.1

/-- Table 1, Row 8. -/
theorem paleyCliqueConst_lt_c66195 : paleyCliqueConst < ((66195 / 100000 : ℝ) : EReal) :=
  openWordBounds.2.1

/-- Table 1, Row 9. -/
theorem paleyCliqueConst_lt_c65785 : paleyCliqueConst < ((65785 / 100000 : ℝ) : EReal) :=
  openWordBounds.2.2.1

/-- Table 1, Row 10. -/
theorem paleyCliqueConst_lt_c64180 : paleyCliqueConst < ((64180 / 100000 : ℝ) : EReal) :=
  openWordBounds.2.2.2.1

/-- Table 1, Row 11. -/
theorem paleyCliqueConst_lt_c63299 : paleyCliqueConst < ((63299 / 100000 : ℝ) : EReal) :=
  openWordBounds.2.2.2.2.1

/-- Table 1, Row 12. -/
theorem paleyCliqueConst_lt_c625 : paleyCliqueConst < ((5 / 8 : ℝ) : EReal) :=
  openWordBounds.2.2.2.2.2

theorem strictImprovement_fiveEighths :
    paleyCliqueConst < ((5 / 8 : ℝ) : EReal) ∧ (5 / 8 : ℝ) < 1 / Real.sqrt 2 := by
  refine ⟨paleyCliqueConst_lt_c625, (lt_div_iff₀ (by positivity)).mpr ?_⟩
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]

end Paley

end
