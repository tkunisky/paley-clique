/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.NumberTheory.MulChar.Duality
public import Mathlib.RingTheory.Polynomial.Chebyshev
public import Paley.Frozen.Defs.JacobiPhase
public import Paley.Frozen.Defs.MellinSignedSum
import Paley.Arithmetic.MellinMarginal

/-!
# `Paley.mellin_marginal`

Formalized statement (`lem:marginal`).
-/

public section

namespace Paley

/-- Formalized statement (`lem:marginal`). -/
theorem mellin_marginal :
    ∃ C : ℝ, 0 < C ∧
      ∀ (K : Type) [Field K] [Fintype K] [DecidableEq K]
        (hq : Fintype.card K % 4 = 1),
        letI : Fintype (MulChar K ℂ) := Fintype.ofFinite _
        letI : DecidableEq (MulChar K ℂ) := Classical.decEq _
        let adm : Finset (MulChar K ℂ) := Finset.univ.filter (fun η => η ^ 4 ≠ 1)
        adm.Nonempty →
      ∀ (m n : ℕ) (j : ℤ), (m ≠ 0 ∨ n ≠ 0 ∨ j ≠ 0) →
        let χℂ : MulChar K ℂ := (quadraticChar K).ringHomComp (Int.castRingHom ℂ)
        ‖(adm.card : ℂ)⁻¹ *
          ∑ η ∈ adm,
            (Polynomial.Chebyshev.U ℂ (m : ℤ)).eval (mellinSignedSum K hq η / 2) *
            (Polynomial.Chebyshev.U ℂ (n : ℤ)).eval (mellinSignedSum K hq (η * χℂ) / 2) *
            (jacobiPhase K hq η) ^ j‖ ≤
          C * ((m + 1 : ℝ) * (n + 1 : ℝ) *
            (1 + (|j| : ℝ) + (m : ℝ) * (m + 2) + (n : ℝ) * (n + 2))) /
            Real.sqrt (Fintype.card K : ℝ) :=
  Paley.Arithmetic.MellinByConference.mellinMarginal

end Paley

end
