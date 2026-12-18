/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.WideRationalPencil
public import Paley.Higher.Row17ChainCert
public import Paley.Higher.Row17DualData
import Mathlib.Tactic

/-!
The exchange test at the rational point 5989/10000
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Higher.WideCert.Row17

open Paley.Tree Paley.Tree.Cholesky PairCert.Row17

noncomputable section

def rat : Spec ℚ where
  c := centerC
  γ := shiftG
  u := sigmaA
  v := sigmaB
  ρ := aux
  D k := input 4 (dNum k)
  T k := input 4 (TNum k)
  U := input 4 UNum
  M := input 8 MNum
  f i k := (FNum k i : ℚ) / den
  l i k := (FNum (k+7) i : ℚ) / den

def spec := rat.real

private def agree (a b : ℚ) := decide (a = b)

private theorem agree_iff (a b : ℚ) : a = b ↔ agree a b = true := by simp [agree]

set_option maxHeartbeats 0 in
-- The two shifts require two additional Chebyshev coefficients.
theorem match_tables : ∀ k : Fin 9,
    Matches lineDen (rat.leading 7 k) (base k) ∧
    Matches lineDen (rat.coupling 7 k) (slope k) ∧
    Matches lineDen (rat.charge 7 k) (toll k) := by
  unfold Matches
  simp only [agree_iff]
  decide +kernel

theorem mass_eq : realMat rat.M = ExchangeDual.mass := by
  ext i j
  simp only [realMat, rat, Matrix.map_apply, input, Matrix.of_apply, ExchangeDual.mass,
    scaled, Rat.cast_div, Rat.cast_intCast]

theorem valid : spec.Valid 7 :=
  Spec.verify (by decide +kernel) (mass_eq.symm ▸ ExchangeDual.mass_posDef)
    match_tables (fun _ => Toll.positive) (fun _ => chain_positive)

end

end Paley.Higher.WideCert.Row17
