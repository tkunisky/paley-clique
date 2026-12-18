/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.LegendreIrreducibility
public import Paley.Arithmetic.MellinModTwoEuler

/-!
# Unconditional Uniform Mellin Bound

Combines two unconditional arithmetic results on `Y = 𝔸¹ \ {0, 1}` over finite fields of odd
characteristic:
- `Paley.Arithmetic.LegendreIrred.isGeometricallyIrreducible_legendreSheaf` (geometric
 irreducibility of the Legendre sheaf `ℰ` from the exact finite-field second moment), and
- `Paley.Arithmetic.MellinModTwoEuler.eulerChar_mellinLegendreSheaf_two` (`χ_c = -2` for the
 Kummer-twisted Legendre sheaf `mellinLegendreSheaf k₀ 2 η` at coefficient prime `l = 2`),

to prove `Paley.Quartet.MellinUniformBound` unconditionally:
for every prime `p ≡ 1 (mod 4)` and every multiplicative character `η : MulChar (ZMod p) ℂ`,
`‖Paley.mellinSignedSum (ZMod p) hq4 η‖ ≤ 2`.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Arithmetic.MellinBound

/-- Unconditional uniform Mellin bound `‖Paley.mellinSignedSum (ZMod p) hq4 η‖ ≤ 2` over all
primes `p ≡ 1 (mod 4)` and all multiplicative characters `η : MulChar (ZMod p) ℂ`. -/
theorem mellinUniformBound_unconditional : Paley.Quartet.MellinUniformBound :=
  Paley.Arithmetic.MellinModTwoEuler.mellinUniformBound_of_legendre_irred fun p _ _ _ =>
    Paley.Arithmetic.LegendreIrred.isGeometricallyIrreducible_legendreSheaf (ZMod p) 2

/-- Direct pointwise specialization of `mellinUniformBound_unconditional` for every prime
`p ≡ 1 (mod 4)` and every multiplicative character `η : MulChar (ZMod p) ℂ`. -/
theorem norm_mellinSignedSum_le_two (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 1)
    (η : MulChar (ZMod p) ℂ) :
    ‖Paley.mellinSignedSum (ZMod p) (by simpa [ZMod.card] using hp4) η‖ ≤ 2 :=
  mellinUniformBound_unconditional p hp4 η

end Paley.Arithmetic.MellinBound
