/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Frozen.Defs.PaleyCliqueConst
import Paley.Higher.Row23CliqueBound

/-!
# `Paley.cliqueBound_c59395_cubicKernel`
-/

public section

namespace Paley

/-- Table 1, Row 23: Theorem 22.6 (`thm:final`). -/
theorem cliqueBound_c59395_cubicKernel :
    paleyCliqueConst < ((11879 / 20000 : ℝ) : EReal) :=
  paleyCliqueConst_lt_c59395

end Paley

end
