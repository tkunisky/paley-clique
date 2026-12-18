/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Frozen.Defs.PaleyCliqueConst
import Paley.Arithmetic.OpenWordCliqueBounds

/-!
# `Paley.cliqueBound_c66195_refinedDilation`
-/

public section

namespace Paley

/-- Table 1, Row 8: Theorem 12.6 (`thm:refined`). -/
theorem cliqueBound_c66195_refinedDilation :
    paleyCliqueConst < ((66195 / 100000 : ℝ) : EReal) :=
  Paley.paleyCliqueConst_lt_c66195

end Paley

end
