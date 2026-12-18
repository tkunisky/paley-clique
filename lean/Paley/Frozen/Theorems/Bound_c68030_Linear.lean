/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Frozen.Defs.PaleyCliqueConst
import Paley.Arithmetic.MellinOnlyCliqueBound

/-!
# `Paley.cliqueBound_c68030_linear`
-/

public section

namespace Paley

/-- Table 1, Row 6: Theorem 11.3 (`thm:linear`). -/
theorem cliqueBound_c68030_linear :
    paleyCliqueConst < ((68030 / 100000 : ℝ) : EReal) :=
  Paley.paleyCliqueConst_lt_c68030

end Paley

end
