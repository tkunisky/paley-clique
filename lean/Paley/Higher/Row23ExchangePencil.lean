/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.FourAxisPolynomialTest
public import Paley.Higher.Row23ChainCert
public import Paley.Higher.Row23DualData
public import Paley.Higher.Row23EndpointCert

import Mathlib.Tactic

/-!
The signed test at $11879/20000$ with the two cubic axes.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Higher.WideCert.Row23

open Paley.Tree Paley.Tree.Cholesky PairCert.Row23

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
    Matches lineDen (FourAxis.changeAt rat 7 levy 0 k) (base k) ∧
    Matches lineDen (rat.coupling 7 k) (slope k) ∧
    Matches lineDen (rat.charge 7 k) (toll k) := by
  unfold Matches
  simp only [agree_iff]
  decide +kernel

theorem mass_eq : realMat rat.M = RadialDual.mass := by
  ext i j
  simp only [realMat, rat, Matrix.map_apply, input, Matrix.of_apply, RadialDual.mass,
    scaled, Rat.cast_div, Rat.cast_intCast]

set_option maxHeartbeats 0 in
-- Check every coefficient of the lower endpoint polynomial.
theorem match_lo : ∀ k : Fin 9,
    Matches loDen (FourAxis.changeAt rat 7 reserve (-2) k) (loCheb k) := by
  unfold Matches
  simp only [agree_iff]
  decide +kernel

set_option maxHeartbeats 0 in
-- Check every coefficient of the upper endpoint polynomial.
theorem match_hi : ∀ k : Fin 9,
    Matches hiDen (FourAxis.changeAt rat 7 reserve 2 k) (hiCheb k) := by
  unfold Matches
  simp only [agree_iff]
  decide +kernel

theorem scalar : FourAxis.ScalarTest (levy : ℝ) reserve lambdaC := by
  constructor <;> norm_num [levy, reserve, lambdaC]

theorem valid : FourAxis.Feasible spec 7 levy reserve lambdaC :=
  FourAxis.verify scalar (by decide +kernel) (mass_eq.symm ▸ RadialDual.mass_posDef)
    match_tables match_lo match_hi (fun _ => Toll.positive) (fun _ => chain_positive)
    (fun _ => Lo.positive) (fun _ => Hi.positive)

end

end Paley.Higher.WideCert.Row23
