/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Frozen.Defs.PaleyCliqueConst
import Paley.Arithmetic.OpenWordCliqueBounds

/-!
# `Paley.cliqueBound_c625_twoWeight`
-/

public section

namespace Paley

/-- Table 1, Row 12: Theorem 15.3 (`thm:two`). -/
theorem cliqueBound_c625_twoWeight :
    paleyCliqueConst < ((5 / 8 : ℝ) : EReal) :=
  Paley.paleyCliqueConst_lt_c625

end Paley

end
