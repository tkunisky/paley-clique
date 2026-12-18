/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Frozen.Defs.PaleyCliqueConst
import Paley.Higher.Row23CliqueBound

/-!
Note: proved formally by weakening the four-axis `0.59395` bound (`Row23CliqueBound`).

# `Paley.cliqueBound_c59525_squareColumns`
-/

public section

namespace Paley

/-- Table 1, Row 21: Theorem 20.4 (`thm:columns`). -/
theorem cliqueBound_c59525_squareColumns :
    paleyCliqueConst < ((59525 / 100000 : ℝ) : EReal) :=
  paleyCliqueConst_lt_c59525

end Paley

end
