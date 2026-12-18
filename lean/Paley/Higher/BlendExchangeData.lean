/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.BlendNodeComparison
public import Paley.Higher.BlendDualData

import Mathlib.Tactic

/-!
The coefficients of the two signed variables. The second one has the opposite sign.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Higher.WideCert.Blend

open Paley.Tree Paley.Tree.Cholesky PairCert.Blend
open FourAxis.BlendRule
open FourAxis.ProductRule (ledger scale)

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

def weight (R : Type) [Field R] (x y z : R) : PairCert.Mat R 4 :=
  Matrix.of fun i j => if i = 0 ∧ j = 0 then x
    else if i = 1 ∧ j = 1 then z
    else if i = 0 ∧ j = 1 ∨ i = 1 ∧ j = 0 then y else 0

def supp : Spec ℚ :=
  { rat with
    U := weight ℚ lambdaC lambdaOff lambdaDiag
    l := fun i k => (FNum (k+14) i : ℚ) / den
    γ := 0
    u := 0
    v := 0 }

theorem mass_eq : realMat rat.M = BlendDual.mass := by
  ext i j
  simp only [realMat, rat, Matrix.map_apply, input, Matrix.of_apply, BlendDual.mass,
    scaled, Rat.cast_div, Rat.cast_intCast]

def agree (a b : ℚ) := decide (a = b)

theorem agree_iff (a b : ℚ) : a = b ↔ agree a b = true := by simp [agree]

end

end Paley.Higher.WideCert.Blend
