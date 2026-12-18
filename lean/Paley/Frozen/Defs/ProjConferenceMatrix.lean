/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic

/-!
# Paley.projConferenceMatrix

Projective conference matrix `C` on `ℙ¹(𝔽_q)` (`q ≡ 1 (mod 4)`).
-/

@[expose] public section

namespace Paley

/-- The projective conference matrix `C` on `ℙ¹(𝔽_q)` (`q ≡ 1 (mod 4)`) represented by `Option K`
(`some x ↦ (x, 1)`, `none ↦ (1, 0)`), with `C_{u,v} = χ(det(rep u, rep v))`. -/
noncomputable def projConferenceMatrix (K : Type*) [Field K] [Fintype K] [DecidableEq K]
    (_hq : Fintype.card K % 4 = 1) : Matrix (Option K) (Option K) ℤ :=
  fun u v =>
    let rep : Option K → Fin 2 → K
      | some x => ![x, 1]
      | none => ![1, 0]
    quadraticChar K (Matrix.det ![rep u, rep v])

end Paley

end
