/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.NumberTheory.JacobiSum.Basic
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic

/-!
# Paley.jacobiPhase

Normalized Jacobi sum `ζ_J(η) = J(η, χ) / √q`.
-/

@[expose] public section

namespace Paley

/-- The normalized Jacobi sum `ζ_J(η) = J(η, χ) / √q` for `q ≡ 1 (mod 4)`. `(8.1)` (`eq:lifts`, ). -/
noncomputable def jacobiPhase (K : Type*) [Field K] [Fintype K] [DecidableEq K]
    (_hq : Fintype.card K % 4 = 1) (η : MulChar K ℂ) : ℂ :=
  jacobiSum η ((quadraticChar K).ringHomComp (Int.castRingHom ℂ)) /
    (Real.sqrt (Fintype.card K : ℝ) : ℂ)

end Paley

end
