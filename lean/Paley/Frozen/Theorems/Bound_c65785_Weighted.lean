/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Frozen.Defs.PaleyCliqueConst
import Paley.Arithmetic.OpenWordCliqueBounds

/-!
# `Paley.cliqueBound_c65785_weighted`
-/

public section

namespace Paley

/-- Table 1, Row 9: Theorem 13.4 (`thm:weighted`). -/
theorem cliqueBound_c65785_weighted :
    paleyCliqueConst < ((65785 / 100000 : ℝ) : EReal) :=
  Paley.paleyCliqueConst_lt_c65785

end Paley

end
