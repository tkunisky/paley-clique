/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Frozen.Defs.PaleyCliqueConst
import Paley.Higher.Row23CliqueBound

/-!
Note: proved formally by weakening the four-axis `0.59395` bound (`Row23CliqueBound`).

# `Paley.cliqueBound_c59455_fourthMomentSplit`
-/

public section

namespace Paley

/-- Table 1, Row 22: Theorem 21.5 (`thm:split`). -/
theorem cliqueBound_c59455_fourthMomentSplit :
    paleyCliqueConst < ((59455 / 100000 : ℝ) : EReal) :=
  paleyCliqueConst_lt_c59455

end Paley

end
