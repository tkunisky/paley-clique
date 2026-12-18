/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Frozen.Defs.PaleyCliqueConst
import Paley.Higher.Row23CliqueBound

/-!
Note: proved formally by weakening the four-axis `0.59395` bound (`Row23CliqueBound`).

# `Paley.cliqueBound_c59795_vertexCross`
-/

public section

namespace Paley

/-- Table 1, Row 18: Theorem 19.2 (`thm:vertexcross`). -/
theorem cliqueBound_c59795_vertexCross :
    paleyCliqueConst < ((59795 / 100000 : ℝ) : EReal) :=
  paleyCliqueConst_lt_c59795

end Paley

end
