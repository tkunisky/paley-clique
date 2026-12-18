/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Frozen.Defs.PaleyCliqueConst

import Paley.Arithmetic.NecklaceSealingComplete

/-!
# `Paley.cliqueBound_c81650_secondMoment`

Implements Table 1, Row 3: Theorem 6.2 (`thm:second`),
`c_* ≤ √(2 / 3)`, via `Paley.Arithmetic.NecklaceSealingComplete`.
-/

public section

namespace Paley

theorem cliqueBound_c81650_secondMoment :
    paleyCliqueConst ≤ ((Real.sqrt (2 / 3) : ℝ) : EReal) :=
  Paley.Arithmetic.NecklaceSealingComplete.cliqueBound_c81650_secondMoment_unconditional

end Paley

end
