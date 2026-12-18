/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Frozen.Defs.PaleyCliqueConst
import Paley.Higher.Row23CliqueBound

/-!
Note: proved formally by weakening the four-axis `0.59395` bound (`Row23CliqueBound`).

# `Paley.cliqueBound_c59650_squareKernel`
-/

public section

namespace Paley

/-- Table 1, Row 20: Theorem 20.3 (`thm:square`). -/
theorem cliqueBound_c59650_squareKernel :
    paleyCliqueConst < ((59650 / 100000 : ℝ) : EReal) :=
  paleyCliqueConst_lt_c59650

end Paley

end
