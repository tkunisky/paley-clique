/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Frozen.Defs.PaleyCliqueConst
import Paley.Arithmetic.OpenWordCancellation
import Paley.Higher.ExchangeJointLimits
import Mathlib.Tactic

/-!
# The two bounds from anchor exchange

The projection and weighted exchange argument gives the stronger entry.
The preceding row follows by weakening the numerical constant.
-/

public section

namespace Paley

/-- Table 1, Row 17. -/
theorem paleyCliqueConst_lt_c5989 :
    paleyCliqueConst < ((5989 / 10000 : ℝ) : EReal) :=
  Higher.ExchangeTree.row17_of_openWord Arithmetic.MellinByConference.openWordCancellation

/-- Table 1, Row 16. -/
theorem paleyCliqueConst_lt_c5996 :
    paleyCliqueConst < ((5996 / 10000 : ℝ) : EReal) :=
  lt_trans paleyCliqueConst_lt_c5989 (EReal.coe_lt_coe_iff.mpr (by norm_num))

theorem strictImprovement_refinedAnchorExchange :
    paleyCliqueConst < ((5989 / 10000 : ℝ) : EReal) ∧
      (5989 / 10000 : ℝ) < 1 / Real.sqrt 2 := by
  refine ⟨paleyCliqueConst_lt_c5989, (lt_div_iff₀ (by positivity)).mpr ?_⟩
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]

end Paley

end
