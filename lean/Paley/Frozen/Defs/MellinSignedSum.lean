/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic

/-!
# Paley.mellinSignedSum

Signed Mellin character sum `h_0(η)` (eq. (8.1)).
-/

@[expose] public section

namespace Paley

/-- The signed Mellin character sum (`q ≡ 1 (mod 4)`)
`h_0(η) = q^{-1} ∑_{t ≠ 0, 1} η(t) χ(1 - t) ∑_z χ(z(z - 1)(z - t))`. `(8.1)` (`eq:lifts`, ). -/
noncomputable def mellinSignedSum (K : Type*) [Field K] [Fintype K] [DecidableEq K]
    (_hq : Fintype.card K % 4 = 1) (η : MulChar K ℂ) : ℂ :=
  ((Fintype.card K : ℂ)⁻¹) *
    ∑ t ∈ (Finset.univ.erase (0 : K)).erase (1 : K),
      η t * (quadraticChar K (1 - t) : ℂ) *
        ∑ z : K, (quadraticChar K (z * (z - 1) * (z - t)) : ℂ)

end Paley

end
