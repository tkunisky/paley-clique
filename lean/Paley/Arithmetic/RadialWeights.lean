/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.RadialRecords
import all Paley.Arithmetic.LocalMonodromyCones
import all Paley.Arithmetic.Toolkit.MellinConvolutionAlgebra
import Mathlib.Tactic

/-!
The signed weights at zero and infinity translate in steps of six.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Arithmetic.MellinBlocks.Radial

open MonodromyRecord Finset Mellin LaurentPolynomial

noncomputable section

def kernel (d : ℕ) : Poly :=
  ∑ j ∈ range d, T (6 * (j : ℤ) - 3 * ((d : ℤ) - 1))

private theorem wt_grid (g : ℤ → ℤ) (w : ℤ) (d : ℕ) :
    (grid d w).eval (wt g) =
      pair g (T w * kernel d) - d * g 0 := by
  simp only [grid, Mellin.eval_series, wt_block, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul, kernel, Finset.mul_sum, ← T_add, map_sum,
    pair_T, ← add_sub_assoc]

private theorem wt_center (g : ℤ → ℤ) (c : Fin 3) (k d : ℕ) :
    ((d : ℤ) • shorten 1 c (k + if c = 0 then 1 else 0)).eval (wt g) =
      (k : ℤ) * d * g 0 := by
  by_cases hc : c = 0
  · subst c
    simp only [ite_true, eval_scale, shorten, eval_unit, wt, weightRay, map_add,
      map_smul, pair_T, true_or, map_zero]
    simp [rankTest, heads, extra, -T_zero]; ring
  cases k <;> simp [wt, shorten, weightRay, rankTest, heads, extra, hc, -zsmul_eq_mul, -T_zero]
  ring

private theorem wt_radial (g : ℤ → ℤ) (d : ℕ) (x : Atom) :
    (ray d x).eval (wt g) = pair g (weightRay x * kernel d) +
      (rankTest 0 x - rankTest 1 x) * (pair g (kernel d) - d * g 0) := by
  have s : wt g (.block 1 0 0) = 0 := by
    simp [wt, weightRay, heads, rankTest, extra]
  simp only [ray, raw, eval_add, eval_scale, eval_unit, s, mul_zero, add_zero,
    wt_grid, T_zero, one_mul]
  cases x with
  | defect =>
    simp [body, wt, weightRay, rankTest, extra, heads, parabolic, -T_zero,
      show (T 0 : Poly) * kernel d = kernel d by rw [T_zero, one_mul]]
  | block i c n =>
    by_cases hi : i = 1
    · subst i
      simp only [body, ite_true, wt_center]
      simp only [weightRay, true_or, ite_true, add_zero, smul_mul_assoc, map_smul]
      by_cases hc : c = 0 <;>
        simp [hc, parabolic, evenSign, heads, rankTest, extra] <;> ring
    fin_cases i <;> simp at hi
    all_goals
      have hb (m : Fin 3) : wt g (.block m c n) = pair g (weightRay (.block m c n)) := rfl
      by_cases hc : c = 0
      all_goals
        simp [body, hc, wt_grid, hb, parabolic, evenSign, heads, rankTest,
        weightRay, extra, -zsmul_eq_mul, sub_mul, -T_zero,
        show (T 0 : Poly) * kernel d = kernel d by rw [T_zero, one_mul]]
    ring

theorem weightPoly_op (u : MonodromyRecord) (hu : Balanced u) (d : ℕ) :
    weightPoly (op u d) = weightPoly u * kernel d := by
  apply pair_ext
  intro g
  rw [pair_weightPoly, pair_mul]
  change u.eval (fun x => (ray d x).eval (wt g)) = _
  simp_rw [wt_radial]
  let a := pair g (kernel d) - d * g 0
  have h (v : MonodromyRecord) (t : Test) :
      v.eval (fun x => t x + (rankTest 0 x - rankTest 1 x) * a) =
        v.eval t + (rk v 0 - rk v 1) * a := by
    unfold rk
    induction v using MonodromyRecord.induction with
    | hz => simp
    | hu => rfl
    | ha _ _ h k => simp only [eval_add, h, k]; ring
    | hs _ _ h => simp only [eval_scale, h]; ring
  rw [h, hu 1, sub_self, zero_mul, add_zero]

theorem cdf_op {r : MonodromyRecord} (hr : Balanced r) (t : ℕ) (z : ℤ) :
    cdf (op r (t + 1)) z = wave t (-3) (cdf r) z := by
  rw [cdf, weightPoly_op r hr, kernel, mul_sum, map_sum]
  unfold wave
  apply sum_congr rfl
  intro j _
  rw [cdf_translate]
  congr 1
  push_cast
  ring

theorem euler_op {r : MonodromyRecord} (hr : Balanced r) (t : ℕ) :
    Mellin.euler (op r t) = t * Mellin.euler r := by
  rw [← weightPoly_one, weightPoly_op r hr, kernel, mul_sum, map_sum]
  simp only [pair_translate, weightPoly_one, sum_const, card_range, nsmul_eq_mul]

end

end Paley.Arithmetic.MellinBlocks.Radial
