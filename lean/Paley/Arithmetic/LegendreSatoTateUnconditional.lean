/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.LegendreSymPowerEuler
public import Paley.Arithmetic.LegendreSymPowerIrred

/-!
# Unconditional Sato–Tate Chebyshev Law for the Legendre Family

Combines two unconditional arithmetic results on `Y = 𝔸¹ \ {0, 1}` over finite fields of odd
characteristic:
- `Paley.Arithmetic.LegendreSymIrred.isGeometricallyIrreducible_legendreSymPower` (geometric
 irreducibility of `Sym^k ℰ` for every `k ≥ 0` via unipotent monodromy and `SL2SymPowerAlg`), and
- `Paley.Arithmetic.LegendreSymEuler.eulerChar_legendreSymPower_two` (`χ_c(Sym^k ℰ) = -(k + 1)`
 at coefficient prime `l = 2` via Frobenius orbit divisibility),

to prove the full unconditional Sato–Tate Chebyshev cancellation bound for the Legendre elliptic
curve family over every finite field `k₀` of odd characteristic and every degree `k ≥ 1`:
`|∑_{a ≠ 0, 1} U_k(V(a) / 2)| ≤ (k + 1) * √|k₀|`.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Arithmetic.LegendreSatoTate

open Polynomial.Chebyshev

/-- Full unconditional Sato–Tate Chebyshev cancellation bound for the Legendre elliptic curve
family over every finite field `k₀` of odd characteristic and every positive degree `k ≥ 1`:
`|∑_{a ≠ 0, 1} U_k(V(a) / 2)| ≤ (k + 1) * √|k₀|`. -/
theorem norm_sum_legendreV_le (k₀ : Type*) [Field k₀] [Fintype k₀] [DecidableEq k₀]
    [Fact (ringChar k₀ ≠ 2)] (k : ℕ) (hk : 1 ≤ k) :
    |∑ a ∈ (Finset.univ.erase (0 : k₀)).erase 1,
        (U ℝ k).eval (LegendreSymPower.legendreV k₀ a / 2)| ≤
      (k + 1 : ℝ) * Real.sqrt (Fintype.card k₀) :=
  LegendreSymEuler.norm_sum_legendreV_of_symPower_irred k₀ k hk
    (LegendreSymIrred.isGeometricallyIrreducible_legendreSymPower k₀ 2 k)

/-- Unconditional prime-field specialization of `norm_sum_legendreV_le` for primes `p ≡ 1 (mod 4)`
and every positive degree `k ≥ 1`. -/
theorem norm_sum_legendreV_prime_le (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 1)
    (k : ℕ) (hk : 1 ≤ k) :
    |∑ a ∈ (Finset.univ.erase (0 : ZMod p)).erase 1,
        (U ℝ k).eval (LegendreSymPower.legendreV (ZMod p) a / 2)| ≤
      (k + 1 : ℝ) * Real.sqrt (p : ℝ) := by
  have : Fact (ringChar (ZMod p) ≠ 2) :=
    ⟨Basic.ringChar_ne_two_of_card_mod_four (by simpa [ZMod.card] using hp4)⟩
  simpa [ZMod.card] using norm_sum_legendreV_le (ZMod p) k hk

end Paley.Arithmetic.LegendreSatoTate
