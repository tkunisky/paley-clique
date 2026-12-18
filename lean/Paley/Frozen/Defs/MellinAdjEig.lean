/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic

/-!
# Paley.mellinAdjEig

Mellin adjacency eigenvalue `s` on `Q_q`.
-/

@[expose] public section

namespace Paley

/-- The Mellin eigenvalue `s` of the restriction of `η` to `Q_q = (𝔽_q^×)^2` (`q ≡ 1 (mod 4)`)
for `(χ(x - y) / √q)_{x, y ∈ Q_q}`, i.e., `q^{-1/2} ∑_{t ∈ Q_q} χ(1 - t) η(t)`. -/
noncomputable def mellinAdjEig (K : Type*) [Field K] [Fintype K] [DecidableEq K]
    (_hq : Fintype.card K % 4 = 1) (η : MulChar K ℂ) : ℂ :=
  letI : DecidablePred (fun t : K => t ≠ 0 ∧ IsSquare t) := Classical.decPred _
  ((Real.sqrt (Fintype.card K : ℝ) : ℂ)⁻¹) *
    ∑ t ∈ Finset.univ.filter (fun t : K => t ≠ 0 ∧ IsSquare t),
      (quadraticChar K (1 - t) : ℂ) * η t

end Paley

end
