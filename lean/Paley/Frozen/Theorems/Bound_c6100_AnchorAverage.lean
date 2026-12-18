/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Frozen.Defs.PaleyCliqueConst
import Paley.Higher.Row14CliqueBound

/-!
# `Paley.cliqueBound_c6100_anchorAverage`
-/

public section

namespace Paley

/-- Table 1, Row 14: Theorem 17.3 (`thm:avg`). -/
theorem cliqueBound_c6100_anchorAverage :
    paleyCliqueConst < ((6100 / 10000 : ℝ) : EReal) :=
  Paley.paleyCliqueConst_lt_c6100

end Paley

end
