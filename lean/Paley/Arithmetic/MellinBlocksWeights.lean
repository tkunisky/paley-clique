/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.MellinBlocksCenter
public import Paley.Arithmetic.Toolkit.MellinConvolutionAlgebra
import all Paley.Arithmetic.Toolkit.MellinConvolutionAlgebra
import Mathlib.Tactic

/-!
Cumulative counts of signed Mellin weights.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Arithmetic.MellinBlocks

open MonodromyRecord Finset

noncomputable section

open Mellin LaurentPolynomial

def testLE (z w : ℤ) : ℤ := if w ≤ z then 1 else 0
def cdf (r : MonodromyRecord) (z : ℤ) := pair (testLE z) (weightPoly r)

theorem cdf_first (r : MonodromyRecord) (n : ℕ) :
    cdf r (-(n + 1 : ℤ)) = r.eval (high 0 0 n) := by
  rw [cdf, pair_weightPoly]
  congr 1
  funext x
  have h : testLE (-(n + 1 : ℤ)) 0 = 0 := by unfold testLE; split <;> omega
  cases x with
  | defect =>
    simp only [weightRay, high, add_zero, map_smul, pair_T, h]
    simp
  | block i c m =>
    simp only [weightRay, map_add, map_smul, pair_T, h, smul_zero, zero_add, high]
    fin_cases i <;> fin_cases c <;> simp [testLE, -T_zero] <;> split_ifs <;> omega

theorem cdf_last (r : MonodromyRecord) (n : ℕ) :
    cdf r n = Mellin.euler r - r.eval (high 2 0 n) := by
  rw [cdf, ← weightPoly_one, pair_weightPoly, pair_weightPoly]
  have h : testLE n 0 = 1 := by simp [testLE]
  suffices ht : ∀ x, pair (testLE n) (weightRay x) =
      pair (fun _ ↦ 1) (weightRay x) - high 2 0 n x by
    induction r using MonodromyRecord.induction with
    | hz => simp
    | hu x => exact ht x
    | ha _ _ a b => rw [eval_add, a, b, eval_add, eval_add]; ring
    | hs _ _ a => rw [eval_scale, a, eval_scale, eval_scale, mul_sub]
  intro x
  cases x with
  | defect =>
    simp only [weightRay, high, add_zero, map_smul, pair_T, h]
    simp
  | block i c m =>
    simp only [weightRay, map_add, map_smul, pair_T, h, high]
    fin_cases i <;> fin_cases c <;> simp [testLE, -T_zero] <;> split_ifs <;> omega

theorem pair_translate (r : MonodromyRecord) (a : ℤ) (g : ℤ → ℤ) :
    pair g (weightPoly r * T a) = pair (fun w ↦ g (w + a)) (weightPoly r) := by
  rw [Mellin.pair_mul, pair_weightPoly]
  congr 1
  funext x
  cases x with
  | defect =>
    simp only [weightRay, add_mul, smul_mul_assoc, zero_mul, map_add, map_smul,
      ← T_add, pair_T, map_zero]
  | block i c n =>
    simp only [weightRay]
    split <;> simp only [add_mul, smul_mul_assoc, sub_mul, zero_mul, map_add, map_smul,
      map_sub, ← T_add, pair_T, map_zero]

theorem cdf_translate (r : MonodromyRecord) (z a : ℤ) :
    pair (testLE z) (weightPoly r * T a) = cdf r (z - a) := by
  rw [pair_translate, cdf]
  have h (w : ℤ) : testLE z (w + a) = testLE (z - a) w := by
    simp [testLE, le_sub_iff_add_le]
  simp only [h]

theorem cdf_op {r : MonodromyRecord} (hr : Balanced r) (t : ℕ) (z : ℤ) :
    cdf (opMellin r (t + 1)) z = wave t (-2) (cdf r) z := by
  rw [cdf, weightPoly_opMellin r hr, mellinKernelPoly, mul_sum, map_sum]
  unfold wave
  apply sum_congr rfl
  intro j _
  rw [cdf_translate]
  congr 1
  push_cast
  ring

theorem euler_op {r : MonodromyRecord} (hr : Balanced r) (t : ℕ) :
    Mellin.euler (opMellin r t) = t * Mellin.euler r := by
  rw [← weightPoly_one, weightPoly_opMellin r hr, mellinKernelPoly, mul_sum, map_sum]
  simp only [pair_translate, weightPoly_one, sum_const, card_range, nsmul_eq_mul]

theorem eq_op {r s : MonodromyRecord} (hr : Balanced r) (hs : Balanced s) (t : ℕ)
    (he : s.eval extra = (t + 1 : ℤ) * r.eval extra)
    (hd : Mellin.euler s = (t + 1 : ℤ) * Mellin.euler r)
    (hw : ∀ z, cdf s z = wave t (-2) (cdf r) z)
    (hc : ∀ c n, s.eval (central c n) =
      wave t 1 (fun z ↦ r.eval (central (turn t c) (foldZ z))) n)
    (ho : ∀ i : Fin 3, i ≠ 1 → ∀ c : Fin 3, c ≠ 0 → ∀ n,
      s.eval (high i c n) = (t + 1 : ℤ) * r.eval (high i c n)) :
    s = opMellin r (t + 1) := by
  apply ext_balanced hs (balanced_mellin r hr _)
  · rw [defect_opMellin, he, Nat.cast_add, Nat.cast_one]
  · intro i hi c n
    by_cases hz : c = 0
    · subst c
      have hi' : i = 0 ∨ i = 2 := by omega
      rcases hi' with rfl | rfl
      · rw [← cdf_first, ← cdf_first, cdf_op hr, hw]
      have h := (hw n).trans (cdf_op hr t n).symm
      rw [cdf_last, cdf_last, hd, euler_op hr, Nat.cast_add, Nat.cast_one] at h
      exact sub_right_injective h
    rw [side_op r hi hz, ho i hi c hz, Nat.cast_add, Nat.cast_one]
  intro c n
  rw [hc, central_op]

end

end Paley.Arithmetic.MellinBlocks
