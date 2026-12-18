/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Frozen.Defs.PaleyCliqueConst
import Paley.Higher.Row23JointLimits
import Mathlib.Tactic

/-!
# Clique bounds from the signed third Jacobi convolution

The four-axis argument gives Row 23.
Rows 18 to 22 follow by weakening its constant.
-/

public section

namespace Paley

/-- Table 1, Row 23. -/
theorem paleyCliqueConst_lt_c59395 :
    paleyCliqueConst < ((11879 / 20000 : ℝ) : EReal) := by
  rw [show (11879 / 20000 : ℝ) = 59395 / 100000 by norm_num]
  exact Higher.RadialTree.row23

/-- Table 1, Row 22. -/
theorem paleyCliqueConst_lt_c59455 :
    paleyCliqueConst < ((59455 / 100000 : ℝ) : EReal) :=
  lt_trans paleyCliqueConst_lt_c59395 (EReal.coe_lt_coe_iff.mpr (by norm_num))

/-- Table 1, Row 21. -/
theorem paleyCliqueConst_lt_c59525 :
    paleyCliqueConst < ((59525 / 100000 : ℝ) : EReal) :=
  lt_trans paleyCliqueConst_lt_c59395 (EReal.coe_lt_coe_iff.mpr (by norm_num))

/-- Table 1, Row 20. -/
theorem paleyCliqueConst_lt_c59650 :
    paleyCliqueConst < ((59650 / 100000 : ℝ) : EReal) :=
  lt_trans paleyCliqueConst_lt_c59395 (EReal.coe_lt_coe_iff.mpr (by norm_num))

/-- Table 1, Row 19. -/
theorem paleyCliqueConst_lt_c59760 :
    paleyCliqueConst < ((59760 / 100000 : ℝ) : EReal) :=
  lt_trans paleyCliqueConst_lt_c59395 (EReal.coe_lt_coe_iff.mpr (by norm_num))

/-- Table 1, Row 18. -/
theorem paleyCliqueConst_lt_c59795 :
    paleyCliqueConst < ((59795 / 100000 : ℝ) : EReal) :=
  lt_trans paleyCliqueConst_lt_c59395 (EReal.coe_lt_coe_iff.mpr (by norm_num))

theorem strictImprovement_signedCube :
    paleyCliqueConst < ((11879 / 20000 : ℝ) : EReal) ∧
      (11879 / 20000 : ℝ) < 1 / Real.sqrt 2 := by
  refine ⟨paleyCliqueConst_lt_c59395, (lt_div_iff₀ (by positivity)).mpr ?_⟩
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]

end Paley

end
