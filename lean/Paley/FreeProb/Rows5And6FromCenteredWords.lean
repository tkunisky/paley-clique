/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.Row5ExactFrozenAndMixedPerm
public import Paley.FreeProb.Row6FiberUniformAndShardCert
import all Paley.Arithmetic.Toolkit.GeneralRestartClosure
import Mathlib.Tactic

/-!
# The Mellin marginals needed for the first two strict bounds

For a single generator the exponential estimate from the raw convolution is enough.
Symmetrizing over the two lifts and the two Jacobi powers cancels the dimension factor.
Only the estimate for cyclically alternating centered words remains in the two implications.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.FreeProb.Rows5And6FromCenteredWords

open Paley.Arithmetic Paley.Tree Row5SineSpaceModel AmalgamatedCentering
open Row5SineDiagonalization Row5FiniteFieldChart Row5TrueSymbolicBridge
open Row5DetAndAltOpenPaths Row5CenteringAndRule Row5FromOpenWordOnly
open Row5FromMellinOnlyOpenWord Row6AmalgArithmeticBridge

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

/-- An exponential estimate for the ordered marginal, including both signs of the phase. -/
theorem norm_margAvg_le (hq : Fintype.card K % 4 = 1) (m n : ℕ) (j : ℤ)
    (hne : m ≠ 0 ∨ n ≠ 0 ∨ j ≠ 0) :
    ‖margAvg hq m n j‖ ≤ 144 * 5 ^ (m + n) * (((m : ℝ) + 1) * (n + 1) *
      (1 + |(j : ℝ)| + (m : ℝ) * (m + 2) + (n : ℝ) * (n + 2))) /
      Real.sqrt (Fintype.card K : ℝ) := by
  let : Fintype (MulChar K ℂ) := Fintype.ofFinite _
  let : DecidableEq (MulChar K ℂ) := Classical.decEq _
  by_cases ha : (admChars K).Nonempty
  · refine (MellinMultConv.norm_admissible_marginal_of_minimal_axis_parity
      AppendixAColumnL2.minimalParity hq m n j hne ha).trans ?_
    exact div_le_div_of_nonneg_right (AppendixAColumnL2.fixed_le (m, n) j le_rfl)
      (Real.sqrt_nonneg _)
  rw [margAvg, Finset.not_nonempty_iff_eq_empty.mp ha, Finset.sum_empty, mul_zero, norm_zero]
  positivity

/-- The sine-space average has no dimension factor. -/
theorem abs_mean_chebT_phiMult_le (hq : Fintype.card K % 4 = 1) (j a b : ℕ)
    (hne : j ≠ 0 ∨ a ≠ 0 ∨ b ≠ 0) :
    |((admChars K).card : ℝ)⁻¹ * ∑ η ∈ admChars K,
      (Polynomial.Chebyshev.T ℝ (j : ℤ)).eval (sMult hq η) * phiMult hq a b η| ≤
      144 * 5 ^ (a + b) * (1 + (j : ℝ) + (a : ℝ) * (a + 2) + (b : ℝ) * (b + 2)) /
        Real.sqrt (Fintype.card K : ℝ) := by
  let D : ℝ := ((a : ℝ) + 1) * (b + 1)
  let R : ℝ := 144 * 5 ^ (a + b) *
    (1 + (j : ℝ) + (a : ℝ) * (a + 2) + (b : ℝ) * (b + 2)) / Real.sqrt (Fintype.card K : ℝ)
  have hD : 0 < 4 * D := by unfold D; positivity
  have h₁ : ‖margAvg hq a b j‖ ≤ D * R := by
    refine (norm_margAvg_le hq a b j (by omega)).trans_eq ?_
    rw [Int.cast_natCast, Nat.abs_cast]
    unfold D R
    ring
  have h₂ : ‖margAvg hq a b (-j)‖ ≤ D * R := by
    refine (norm_margAvg_le hq a b (-j) (by omega)).trans_eq ?_
    rw [Int.cast_neg, abs_neg, Int.cast_natCast, Nat.abs_cast]
    unfold D R
    ring
  have h₃ : ‖margAvg hq b a j‖ ≤ D * R := by
    refine (norm_margAvg_le hq b a j (by omega)).trans_eq ?_
    rw [add_comm b a, Int.cast_natCast, Nat.abs_cast]
    unfold D R
    ring
  have h₄ : ‖margAvg hq b a (-j)‖ ≤ D * R := by
    refine (norm_margAvg_le hq b a (-j) (by omega)).trans_eq ?_
    rw [add_comm b a, Int.cast_neg, abs_neg, Int.cast_natCast, Nat.abs_cast]
    unfold D R
    ring
  rw [← Real.norm_eq_abs, ← Complex.norm_real, ofReal_mean_chebT_phiMult, norm_mul, norm_inv,
    show (4 * (((a : ℂ) + 1) * ((b : ℂ) + 1))) = ((4 * D : ℝ) : ℂ) by
      unfold D; push_cast; rfl, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hD]
  refine (inv_mul_le_iff₀ hD).mpr ?_
  refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans
    (add_le_add ((norm_add_le _ _).trans (add_le_add h₁ h₂)) h₃)) h₄).trans_eq ?_)
  change _ = 4 * D * R
  ring

/-- Uniform in the prime and all three degrees. -/
theorem mellin_marginals :
    ∃ C C_Q : ℝ, 0 < C ∧ 1 ≤ C_Q ∧ ∀ (p : ℕ) [Fact p.Prime] (hp : p % 4 = 1), 13 ≤ p →
      ∀ g : MelWord,
        |sineCornerTrace p hp ((primeRow5TrueRealization p hp).evalG .mel g) -
          quartetTau (evalLin chebT (melWordExp g))| ≤ C * C_Q ^ g.deg / Real.sqrt p := by
  refine ⟨432 + baseC, 20, by have := baseC_pos; positivity, by norm_num, ?_⟩
  rintro p _ hp hp13 ⟨j, a, b⟩
  rw [show MelWord.deg (j, (a, b)) = j + a + b by simp [MelWord.deg, add_assoc]]
  by_cases h : a = 0 ∧ b = 0
  · obtain ⟨rfl, rfl⟩ := h
    have he : (primeRow5TrueRealization p hp).evalG .mel (j, (0, 0)) =
        (primeRow5TrueRealization p hp).evalB j := by
      rw [primeRow5TrueRealization_evalG_mel, primeRow5TrueRealization_evalB]
      simp only [sineCornerPhi_zero_zero, mul_one]
    rw [he, show melWordExp (j, (0, 0)) = [(1, j)] by simp [melWordExp]]
    simp only [evalLin_cons, evalLin_nil, one_smul, add_zero]
    refine (abs_base_sub_le_unconditional p hp hp13 j).trans ?_
    have := baseC_pos
    gcongr <;> linarith
  rw [show melWordExp (j, (a, b)) = [] from ite_eq_right h, evalLin_nil, map_zero, sub_zero,
    sineCornerTrace_primeRow5TrueRealization_mel, ← sqrt_card_zmod p]
  refine (abs_mean_chebT_phiMult_le (card_zmod_mod_four p hp) j a b (by omega)).trans
    (div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _))
  calc
    _ ≤ (144 : ℝ) * 5 ^ (j + a + b) * (3 * 4 ^ (j + a + b)) := by
      apply mul_le_mul _ (melPoly_le j a b) (by positivity) (by positivity)
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 5) (by omega : a + b ≤ j + a + b))
        (by norm_num)
    _ = 432 * 20 ^ (j + a + b) := by rw [show (20 : ℝ) = 5 * 4 by norm_num, mul_pow]; ring
    _ ≤ _ := by gcongr; exact le_add_of_nonneg_right baseC_pos.le

open Rows6And8And10ChartBridge

/-- Both rows now use only the centered alternating estimate, on prime fields. -/
theorem row6_of_centered (h : CenteredAltWordStmt) :
    paleyCliqueConst < ((68030 / 100000 : ℝ) : EReal) := by
  have hmom := row6_moment_comparison_of_bounds
    ⟨baseC, 12, baseC_pos, by norm_num, fun p _ hp hp13 k =>
      abs_base_sub_le_unconditional p hp hp13 k⟩
    abs_det_sub_le_unconditional mellin_marginals h
  refine paleyCliqueConst_lt_68030_of_chart_moments fun δ hδ => ?_
  exact (signChartMoments_row6_of_shift (row6_shift_comparison_of_moment hmom)
    Row6FiberUniformAndShardCertPush.row6ModelEdgeStmt_unconditional).mono
      (add_nonneg (signRadius_nonneg _ _ _ _) (by norm_num)) (by linarith)

/-- The full conjunction of the Row 5 target. -/
theorem row5_of_centered (h : CenteredAltWordStmt) :
    paleyCliqueConst ≤ ((Real.sqrt (4 * (35330 / 100000 : ℝ) / 3) : ℝ) : EReal) ∧
      Real.sqrt (4 * (35330 / 100000 : ℝ) / 3) < (68634297 / 100000000 : ℝ) := by
  refine ⟨(row6_of_centered h).le.trans (EReal.coe_le_coe_iff.mpr ?_),
    Row5ExactFrozen.sqrt_frozen_lt⟩
  rw [Real.le_sqrt (by norm_num) (by norm_num)]
  norm_num

theorem row6_lt_hansonPetridis : (68030 / 100000 : ℝ) < 1 / Real.sqrt 2 := by
  rw [lt_div_iff₀ (by positivity)]
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]

end Paley.FreeProb.Rows5And6FromCenteredWords
