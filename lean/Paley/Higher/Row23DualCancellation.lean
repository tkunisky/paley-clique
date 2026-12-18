/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.Row23GramWeights

import Mathlib.Tactic

/-!
Cancellation of the auxiliary moments at 0.59395. The identity includes the two different
finite-size ratios. The error tends to zero as they approach a common limit.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Higher.RadialTree

open Paley.Tree Matrix Finset Paley.Tree.Cholesky PairCert.Row23 WideCert.Row23
open ExchangeTree
open scoped BigOperators

noncomputable section

/-- Exact finite-size correction computed by scripts/pairs/radial_drift.py. -/
def gramDrift (b r H M1 M2 H6 Z0 T0 : ℝ) :=
  (-12793906212171 / 50000000000000) * (b - c23) +
  (-12412201784467 / 400000000000000) * (b^4 - c23^4) +
  (-164621550897 / 50000000000000) * (b^3 - c23^3) +
  (4156290104209 / 12500000000000) * (b^2 - c23^2) +
  (-44853871860981 / 400000000000000) * (-M1 * c23^2 + M1 * r^2) +
  (-23230821164781 / 200000000000000) * (-M2 * c23^2 + M2 * r^2) +
  (-8297444001849 / 400000000000000) * (Z0 * b - Z0 * c23) +
  (-7903429009213 / 400000000000000) * (T0 * b - T0 * c23) +
  (-6481585076293 / 100000000000000) * (H * b^2 - H * c23^2) +
  (-2596329654559 / 10000000000000) * (-M2 * c23 + M2 * r) +
  (-686153555481 / 20000000000000) * (H6 * b - H6 * c23) +
  (4306339638157 / 25000000000000) * (H / r - H / c23) +
  (4401900871079 / 100000000000000) * (H * b - H * c23) +
  (-494026134427 / 5000000000000) * (H * b^2 / r - H * c23) +
  (2499305768991 / 50000000000000) * (H * b / r - H)

theorem gramDrift_zero (H M1 M2 H6 Z0 T0 : ℝ) :
    gramDrift c23 c23 H M1 M2 H6 Z0 T0 = 0 := by
  norm_num [gramDrift, c23, centerC]
  ring

theorem sum5 (f : Fin 5 → ℝ) :
    ∑ i, f i = f 0 + f 1 + f 2 + f 3 + f 4 := by
  simp [Fin.sum_univ_succ]
  ring

theorem sum8 (f : Fin 8 → ℝ) :
    ∑ i, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 := by
  simp [Fin.sum_univ_succ]
  ring

theorem asCons {n : ℕ} {α : Type} (x : α) (f : Fin n → α) :
    Fin.cons (α := fun _ => α) x f = Matrix.vecCons x f := rfl

theorem tail1 {n : ℕ} {α : Type} (x : α) (f : Fin (n + 1) → α) :
    Matrix.vecCons x f 1 = f 0 := rfl

theorem tail2 {n : ℕ} {α : Type} (x : α) (f : Fin (n + 2) → α) :
    Matrix.vecCons x f 2 = f 1 := rfl

theorem tail3 {n : ℕ} {α : Type} (x : α) (f : Fin (n + 3) → α) :
    Matrix.vecCons x f 3 = f 2 := rfl

theorem tail4 {n : ℕ} {α : Type} (x : α) (f : Fin (n + 4) → α) :
    Matrix.vecCons x f 4 = f 3 := rfl

theorem tail5 {n : ℕ} {α : Type} (x : α) (f : Fin (n + 5) → α) :
    Matrix.vecCons x f 5 = f 4 := rfl

theorem tail6 {n : ℕ} {α : Type} (x : α) (f : Fin (n + 6) → α) :
    Matrix.vecCons x f 6 = f 5 := rfl

theorem tail7 {n : ℕ} {α : Type} (x : α) (f : Fin (n + 7) → α) :
    Matrix.vecCons x f 7 = f 6 := rfl

set_option maxHeartbeats 2000000 in
-- Expand the ten pairings and normalize the resulting polynomial over ℚ.
set_option maxRecDepth 8000 in
theorem cancellation (b r : ℝ) (p : Data) :
    multipliers.weighted p b r = gramTarget p + gramDrift b r p.H p.M1 p.M2 p.H6 p.Z0 p.T0 := by
  simp only [PairGram.Weights.weighted, pairTrace, Fin.sum_univ_two, Fin.sum_univ_three,
    Fin.sum_univ_four, sum5, sum8]
  simp only [Data.mass, Data.mean, Data.variation, Data.plus, Data.minus, Data.odd,
    Data.twist, Data.rest, Data.enlarged, Data.moment, PairGram.Weights.prize,
    PairGram.Weights.credit, Data.cash,
    Data.restrict, select, submatrix_apply, Matrix.add_apply, Matrix.sub_apply, of_apply,
    cons_val_zero, tail1, tail2, tail3, tail4, tail5, tail6, tail7]
  simp only [Data.combined, Data.extended, attachRow, of_apply, asCons,
    cons_val_zero, tail1, tail2, tail3, tail4, tail5, tail6]
  simp only [Data.cross, crossRow, Data.E, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  simp only [Data.T, Data.Q, border, of_apply, cons_val_zero, tail1, tail2, tail3, tail4]
  simp only [Data.A, Data.D, Matrix.sub_apply, initial, inGram,
    tag, ExchangeTree.base, delta, of_apply,
    cons_val_zero, tail1, tail2, tail3, tail4]
  norm_num [gramTarget, multipliers, RadialDual.mass, RadialDual.mean,
    RadialDual.variation, RadialDual.plus, RadialDual.minus, RadialDual.odd,
    RadialDual.twist, RadialDual.remainder, RadialDual.extended, RadialDual.moment,
    RadialDual.prizes, scaled, den, MNum, RadialDual.meanNum, RadialDual.variationNum,
    RadialDual.plusNum, RadialDual.minusNum, RadialDual.oddNum, RadialDual.twistNum,
    RadialDual.remainderNum, RadialDual.extendedNum, RadialDual.momentNum,
    Degree8.readTable, gramDrift, c23, α23, total23, j23, q23, l23, chargeA, chargeB, chargeC,
    chargeZ, centerC, α, totalB, jRat, qRat, lRat]
  ring

open Filter Topology

theorem gramDrift_limit {ι : Type*} {f : Filter ι} {b r h x y g z t : ι → ℝ}
    {H M1 M2 H6 Z0 T0 : ℝ} (hb : Tendsto b f (𝓝 c23)) (hr : Tendsto r f (𝓝 c23))
    (hh : Tendsto h f (𝓝 H)) (hx : Tendsto x f (𝓝 M1)) (hy : Tendsto y f (𝓝 M2))
    (hg : Tendsto g f (𝓝 H6)) (hz : Tendsto z f (𝓝 Z0)) (ht : Tendsto t f (𝓝 T0)) :
    Tendsto (fun i => gramDrift (b i) (r i) (h i) (x i) (y i) (g i) (z i) (t i)) f (𝓝 0) := by
  rw [← gramDrift_zero H M1 M2 H6 Z0 T0]
  have hc : c23 ≠ 0 := by norm_num [c23, centerC]
  unfold gramDrift
  repeat' first | assumption | exact tendsto_const_nhds | apply Tendsto.sub |
    apply Tendsto.add | apply Tendsto.div | apply Tendsto.mul | apply Tendsto.neg

end

end Paley.Higher.RadialTree
