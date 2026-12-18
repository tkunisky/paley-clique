/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Frozen.Defs.PaleyCliqueConst
import Paley.Arithmetic.OpenWordCliqueBounds

/-!
# `Paley.cliqueBound_c63299_weightedSemicircle`
-/

public section

namespace Paley

/-- Table 1, Row 11: Theorem 14.3 (`thm:semiweight`). -/
theorem cliqueBound_c63299_weightedSemicircle :
    paleyCliqueConst < ((63299 / 100000 : ℝ) : EReal) :=
  Paley.paleyCliqueConst_lt_c63299

end Paley

end
