/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Frozen.Defs.PaleyCliqueConst
import Paley.Higher.Row15CliqueBound

/-!
# `Paley.cliqueBound_c6055_signedResidual`
-/

public section

namespace Paley

/-- Table 1, Row 15: Theorem 17.5 (`thm:residual`). -/
theorem cliqueBound_c6055_signedResidual :
    paleyCliqueConst < ((6055 / 10000 : ℝ) : EReal) :=
  Paley.paleyCliqueConst_lt_c6055

end Paley

end
