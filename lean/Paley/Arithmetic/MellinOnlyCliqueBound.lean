/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Frozen.Defs.PaleyCliqueConst
import Paley.Arithmetic.MellinOnlyOpenWord
import Paley.FreeProb.Rows5And6FromCenteredWords

/-!
# Strict improvement of the Hanson–Petridis constant

Both estimates use the same cancellation theorem.
The first uses the quartet comparison with its exact square root.
The second uses the linear moment bound and the sign-chart certificate.
-/

public section

namespace Paley

open Arithmetic.MellinByConference

/-- The full statement of Table 1, Row 5. -/
theorem paleyCliqueConst_quartet :
    paleyCliqueConst ≤ ((Real.sqrt (4 * (35330 / 100000 : ℝ) / 3) : ℝ) : EReal) ∧
      Real.sqrt (4 * (35330 / 100000 : ℝ) / 3) < (68634297 / 100000000 : ℝ) :=
  Arithmetic.Row5ExactFrozen.cliqueBound_c68634297_of_mellinOnly_openWord
    mellinOnlyOpenWordCancellation

/-- The strict decimal bound of Table 1, Row 5. -/
theorem paleyCliqueConst_lt_c68634297 :
    paleyCliqueConst < ((68634297 / 100000000 : ℝ) : EReal) :=
  lt_of_le_of_lt paleyCliqueConst_quartet.1
    (EReal.coe_lt_coe_iff.mpr paleyCliqueConst_quartet.2)

/-- The full statement of Table 1, Row 6. -/
theorem paleyCliqueConst_lt_c68030 : paleyCliqueConst < ((68030 / 100000 : ℝ) : EReal) :=
  FreeProb.Row6FiberUniformAndShardCertPush.cliqueBound_c68030_of_mellinOnly
    mellinOnlyOpenWordCancellation

/-- The linear bound and its strict separation from the Hanson–Petridis constant. -/
theorem strictImprovement_hansonPetridis :
    paleyCliqueConst < ((68030 / 100000 : ℝ) : EReal) ∧
      (68030 / 100000 : ℝ) < 1 / Real.sqrt 2 :=
  ⟨paleyCliqueConst_lt_c68030, FreeProb.Rows5And6FromCenteredWords.row6_lt_hansonPetridis⟩

theorem paleyCliqueConst_lt_inv_sqrt_two :
    paleyCliqueConst < ((1 / Real.sqrt 2 : ℝ) : EReal) :=
  strictImprovement_hansonPetridis.1.trans (EReal.coe_lt_coe_iff.mpr
    strictImprovement_hansonPetridis.2)

end Paley

end
