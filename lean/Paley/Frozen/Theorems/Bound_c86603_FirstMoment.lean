/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Frozen.Defs.PaleyCliqueConst

import Paley.Arithmetic.NecklaceSealingComplete

/-!
# `Paley.cliqueBound_c86603_firstMoment`

Implements Table 1, Row 2: Theorem 5.2 (`thm:firstmoment`),
`c_* ≤ √3 / 2`, via `Paley.Arithmetic.NecklaceSealingComplete`.
-/

public section

namespace Paley

theorem cliqueBound_c86603_firstMoment :
    paleyCliqueConst ≤ ((Real.sqrt 3 / 2 : ℝ) : EReal) :=
  Paley.Arithmetic.NecklaceSealingComplete.cliqueBound_c86603_firstMoment_unconditional

end Paley

end
