/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Frozen.Defs.PaleyCliqueConst
import Paley.Arithmetic.MellinOnlyCliqueBound

/-!
# `Paley.cliqueBound_c68634297_quartet`
-/

public section

namespace Paley

/-- Table 1, Row 5: Theorem 10.3 (`thm:quartet`). -/
theorem cliqueBound_c68634297_quartet :
    paleyCliqueConst ≤ ((Real.sqrt (4 * (35330 / 100000 : ℝ) / 3) : ℝ) : EReal) ∧
      Real.sqrt (4 * (35330 / 100000 : ℝ) / 3) < (68634297 / 100000000 : ℝ) :=
  Paley.paleyCliqueConst_quartet

end Paley

end
