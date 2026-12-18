/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Frozen.Defs.PaleyCliqueConst
import Paley.Arithmetic.OpenWordCancellation
import Paley.Higher.Row15JointBound
import Mathlib.Tactic

/-!
# The signed pair residual

The three-mask comparison and the five-vector inequality account for the
signed pair response. The prime frame theorem supplies the open-word input.
-/

public section

namespace Paley

/-- Table 1, Row 15. -/
theorem paleyCliqueConst_lt_c6055 :
    paleyCliqueConst < ((6055 / 10000 : ℝ) : EReal) :=
  Higher.ResidualTree.row15_of_openWord Arithmetic.MellinByConference.openWordCancellation

theorem strictImprovement_signedResidual :
    paleyCliqueConst < ((6055 / 10000 : ℝ) : EReal) ∧
      (6055 / 10000 : ℝ) < 1 / Real.sqrt 2 := by
  refine ⟨paleyCliqueConst_lt_c6055, (lt_div_iff₀ (by positivity)).mpr ?_⟩
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]

end Paley

end
