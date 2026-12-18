/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.VertexUpper
public import Paley.Higher.Row13JointLimit
import Mathlib.Tactic

/-!
A common scalar comparison for two anchor weights
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Higher

noncomputable section

/-- A common comparison for the anchor and signed residual tests.
The extra terms are affine in the bias moment and the exterior mean.
Their coefficients can also depend on the finite clique density. -/
structure EnergyPlan extends VertexTest where
  a : ℝ
  x : ℝ
  α : ℝ
  β : ℝ
  pen : ℝ
  ma : ℝ
  origin : ℝ → ℝ
  linear : ℝ → ℝ
  gain : ℝ
  s₀ : ℝ
  s₁ : ℝ
  low : 1/2 < c
  high : c < 1
  hpen : 0 < pen
  hb : 0 < β + gain
  disc : ((β + gain) / 8)^2 < (α - 3/4 * c * (1-c) * (β + gain)) * pen
  price : ∀ t : ℝ, |t| ≤ 2 → |a + β * t| ≤ 3
  cross : |2 * x| ≤ 2
  origin_cont : Continuous origin
  linear_cont : Continuous linear
  outside : ∀ t ∈ Set.Icc (-2 : ℝ) 2, ∀ w w' : ℝ,
    a * w^2 + β * (t * w^2) + 2 * x * (w * w') ≤ toVertexTest.energyAt t ![0, 0, w, w']

namespace EnergyPlan

variable (P : EnergyPlan)

def innerPay (d j q : ℝ) :=
  P.a * ((1 - P.c ^ 2 + 3 * P.c * d) / 4) +
  2 * P.x * ((1 - P.c ^ 2) * d / 4 + 3 * P.c * j / 4) -
  P.α * d - P.pen * (P.c * (q - P.c ^ 2)) +
  (P.origin P.c + P.linear P.c * (P.c * d))

def innerSlope (m : ℝ) := P.s₀ + P.s₁ * m

def Inside : Prop :=
  ∀ t ∈ Set.Icc (-2 : ℝ) 2, ∀ m : ℝ,
    0 < P.energyAt t ![1, t-P.c, P.c, P.c*m] +
      (P.innerPay m (m^2) (t^2) - P.ma * m^2 + P.innerSlope m * (P.shift t - m))

theorem positive : 0 < P.c := lt_trans (by norm_num) P.low

theorem bounded : |P.c| ≤ 1 := by rw [abs_of_pos P.positive]; exact P.high.le

end EnergyPlan

end

end Paley.Higher
