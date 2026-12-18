/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Frozen.Defs.PaleyCliqueConst
import Paley.Arithmetic.OpenWordCliqueBounds

/-!
# `Paley.cliqueBound_c66605_dilation`
-/

public section

namespace Paley

/-- Table 1, Row 7: Theorem 12.5 (`thm:dilation`). -/
theorem cliqueBound_c66605_dilation :
    paleyCliqueConst < ((66605 / 100000 : ℝ) : EReal) :=
  Paley.paleyCliqueConst_lt_c66605

end Paley

end
