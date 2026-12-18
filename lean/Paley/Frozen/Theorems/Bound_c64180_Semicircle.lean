/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Frozen.Defs.PaleyCliqueConst
import Paley.Arithmetic.OpenWordCliqueBounds

/-!
# `Paley.cliqueBound_c64180_semicircle`
-/

public section

namespace Paley

/-- Table 1, Row 10: Theorem 14.2 (`thm:semi`). -/
theorem cliqueBound_c64180_semicircle :
    paleyCliqueConst < ((64180 / 100000 : ℝ) : EReal) :=
  Paley.paleyCliqueConst_lt_c64180

end Paley

end
