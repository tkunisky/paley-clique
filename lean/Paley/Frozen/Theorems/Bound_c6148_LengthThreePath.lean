/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Frozen.Defs.PaleyCliqueConst
import Paley.Higher.Row13CliqueBound

/-!
# `Paley.cliqueBound_c6148_lengthThreePath`
-/

public section

namespace Paley

/-- Table 1, Row 13: Theorem 16.4 (`thm:path`). -/
theorem cliqueBound_c6148_lengthThreePath :
    paleyCliqueConst < ((6148 / 10000 : ℝ) : EReal) :=
  Paley.paleyCliqueConst_lt_c6148

end Paley

end
