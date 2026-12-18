/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Frozen.Defs.PaleyCliqueConst
import Paley.Higher.Row17CliqueBound

/-!
# `Paley.cliqueBound_c5996_anchorExchange`
-/

public section

namespace Paley

/-- Table 1, Row 16: Theorem 18.3 (`thm:exchange`). -/
theorem cliqueBound_c5996_anchorExchange :
    paleyCliqueConst < ((5996 / 10000 : ℝ) : EReal) :=
  Paley.paleyCliqueConst_lt_c5996

end Paley

end
