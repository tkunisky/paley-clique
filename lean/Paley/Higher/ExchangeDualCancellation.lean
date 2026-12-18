/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.ExchangeGramTemplate

import Mathlib.Tactic

/-!
Exact rational cancellation of the auxiliary moments

The certificate from Row17DualData is evaluated on the matrices themselves.
After expansion, the discrepancy with the desired six moments vanishes at
the center. At finite size the displayed correction remains.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Higher.ExchangeTree

open Paley.Tree
open Matrix Finset
open scoped BigOperators
noncomputable section

open Paley.Tree.Cholesky PairCert.Row17 WideCert.Row17

/-- Exact finite-size correction. Here b = (n-1)/√q and r = n/√q. -/
def gramDrift (b r H M1 M2 H6 Z0 T0 : ℝ) :=
  -(12804995920847 / 400000000000000) * (b ^ 4 - c17 ^ 4) -
  (128376657451 / 50000000000000) * (b ^ 3 - c17 ^ 3) +
  (8591212223091 / 20000000000000) * (b ^ 2 - c17 ^ 2) -
  (18158483966923 / 50000000000000) * (b - c17) +
  H * (-(12611461831809 / 200000000000000) * (b ^ 2 - c17 ^ 2) -
       (7150083920697 / 50000000000000) * (b ^ 2 / r - c17) +
       (503898062323 / 25000000000000) * (b - c17) -
       (759891611841 / 10000000000000) * (b / r - 1) +
       (9885751910769 / 50000000000000) * (1/r - 1/c17)) -
  (39110372060263 / 400000000000000) * M1 * (r ^ 2 - c17 ^ 2) -
  (981110990219 / 8000000000000) * M2 * (r ^ 2 - c17 ^ 2) -
  (7118564951961 / 25000000000000) * M2 * (r - c17) -
  ((6324664269381 / 200000000000000) * H6 +
    (9813364705647 / 400000000000000) * Z0 +
    (1417370362569 / 80000000000000) * T0) * (b - c17)

theorem gramDrift_zero (H M1 M2 H6 Z0 T0 : ℝ) :
    gramDrift c17 c17 H M1 M2 H6 Z0 T0 = 0 := by
  norm_num [gramDrift, c17, centerC]

private theorem sum5 (f : Fin 5 → ℝ) :
    ∑ i, f i = f 0 + f 1 + f 2 + f 3 + f 4 := by
  simp [Fin.sum_univ_succ]
  ring

private theorem sum8 (f : Fin 8 → ℝ) :
    ∑ i, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 := by
  simp [Fin.sum_univ_succ]
  ring

private theorem asCons {n : ℕ} {α : Type} (x : α) (f : Fin n → α) :
    Fin.cons (α := fun _ => α) x f = Matrix.vecCons x f := rfl

private theorem tail1 {n : ℕ} {α : Type} (x : α) (f : Fin (n + 1) → α) :
    Matrix.vecCons x f 1 = f 0 := rfl

private theorem tail2 {n : ℕ} {α : Type} (x : α) (f : Fin (n + 2) → α) :
    Matrix.vecCons x f 2 = f 1 := rfl

private theorem tail3 {n : ℕ} {α : Type} (x : α) (f : Fin (n + 3) → α) :
    Matrix.vecCons x f 3 = f 2 := rfl

private theorem tail4 {n : ℕ} {α : Type} (x : α) (f : Fin (n + 4) → α) :
    Matrix.vecCons x f 4 = f 3 := rfl

private theorem tail5 {n : ℕ} {α : Type} (x : α) (f : Fin (n + 5) → α) :
    Matrix.vecCons x f 5 = f 4 := rfl

private theorem tail6 {n : ℕ} {α : Type} (x : α) (f : Fin (n + 6) → α) :
    Matrix.vecCons x f 6 = f 5 := rfl

private theorem tail7 {n : ℕ} {α : Type} (x : α) (f : Fin (n + 7) → α) :
    Matrix.vecCons x f 7 = f 6 := rfl

set_option maxHeartbeats 2000000 in
-- Expand the ten pairings and normalize the resulting polynomial over ℚ.
set_option maxRecDepth 8000 in
theorem cancellation (b r : ℝ) (p : Data) :
    p.weighted b r = p.target + gramDrift b r p.H p.M1 p.M2 p.H6 p.Z0 p.T0 := by
  simp only [Data.weighted, pairTrace, Fin.sum_univ_two, Fin.sum_univ_three,
    Fin.sum_univ_four, sum5, sum8]
  simp only [Data.mass, Data.mean, Data.variation, Data.plus, Data.minus, Data.odd,
    Data.twist, Data.rest, Data.enlarged, Data.moment, Data.prize, Data.credit, Data.cash,
    Data.restrict, select, submatrix_apply, Matrix.add_apply, Matrix.sub_apply, of_apply,
    cons_val_zero, tail1, tail2, tail3, tail4, tail5, tail6, tail7]
  simp only [Data.combined, Data.extended, attachRow, of_apply, asCons,
    cons_val_zero, tail1, tail2, tail3, tail4, tail5, tail6]
  simp only [Data.cross, crossRow, Data.E, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  simp only [Data.T, Data.Q, border, of_apply, cons_val_zero, tail1, tail2, tail3, tail4]
  simp only [Data.A, Data.D, Matrix.sub_apply, initial, inGram, tag, base, delta, of_apply,
    cons_val_zero, tail1, tail2, tail3, tail4]
  norm_num [Data.target, ExchangeDual.mass, ExchangeDual.mean,
    ExchangeDual.variation, ExchangeDual.plus, ExchangeDual.minus, ExchangeDual.odd,
    ExchangeDual.twist, ExchangeDual.remainder, ExchangeDual.extended, ExchangeDual.moment,
    ExchangeDual.prizes, scaled, den, MNum, ExchangeDual.meanNum, ExchangeDual.variationNum,
    ExchangeDual.plusNum, ExchangeDual.minusNum, ExchangeDual.oddNum, ExchangeDual.twistNum,
    ExchangeDual.remainderNum, ExchangeDual.extendedNum, ExchangeDual.momentNum,
    Degree8.readTable, gramDrift, c17, α17, total17, j17, q17, l17, chargeA, chargeB, chargeC,
    chargeZ, centerC, α, totalB, jRat, qRat, lRat]
  ring

open Filter Topology

theorem gramDrift_limit {ι : Type*} {f : Filter ι} {b r h x y g z t : ι → ℝ}
    {H M1 M2 H6 Z0 T0 : ℝ} (hb : Tendsto b f (𝓝 c17)) (hr : Tendsto r f (𝓝 c17))
    (hh : Tendsto h f (𝓝 H)) (hx : Tendsto x f (𝓝 M1)) (hy : Tendsto y f (𝓝 M2))
    (hg : Tendsto g f (𝓝 H6)) (hz : Tendsto z f (𝓝 Z0)) (ht : Tendsto t f (𝓝 T0)) :
    Tendsto (fun i => gramDrift (b i) (r i) (h i) (x i) (y i) (g i) (z i) (t i)) f (𝓝 0) := by
  rw [← gramDrift_zero H M1 M2 H6 Z0 T0]
  have hc : c17 ≠ 0 := by norm_num [c17, centerC]
  unfold gramDrift
  repeat' first | assumption | exact tendsto_const_nhds | apply Tendsto.sub |
    apply Tendsto.add | apply Tendsto.div | apply Tendsto.mul

end

end Paley.Higher.ExchangeTree
