/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Frozen.Defs.PaleyCliqueConst
import Paley.Higher.Row17CliqueBound

/-!
# `Paley.cliqueBound_c5989_refinedAnchorExchange`
-/

public section

namespace Paley

/-- Table 1, Row 17: Theorem 18.4 (`thm:exchangeref`). -/
theorem cliqueBound_c5989_refinedAnchorExchange :
    paleyCliqueConst < ((5989 / 10000 : ℝ) : EReal) :=
  Paley.paleyCliqueConst_lt_c5989

end Paley

end
