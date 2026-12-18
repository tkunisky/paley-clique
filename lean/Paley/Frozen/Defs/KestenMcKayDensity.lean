/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Paley.kestenMcKayDensity

Kesten-McKay density `KM(d)` for `d ≥ 2`.
-/

@[expose] public section

namespace Paley

/-- The Kesten-McKay density `KM(d)` for `d ≥ 2` on `ℝ`:
`d * √(4(d - 1) - x^2) / (2π (d^2 - x^2))` for `|x| < 2√(d - 1)` and `0` otherwise. -/
noncomputable def kestenMcKayDensity (d : ℝ) (_hd : 2 ≤ d) (x : ℝ) : ℝ :=
  if |x| < 2 * Real.sqrt (d - 1) then
    d * Real.sqrt (4 * (d - 1) - x ^ 2) / (2 * Real.pi * (d ^ 2 - x ^ 2))
  else 0

end Paley

end
