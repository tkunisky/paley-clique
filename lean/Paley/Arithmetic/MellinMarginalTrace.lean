/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.MellinMarginalAverage
import all Paley.Arithmetic.MellinAndOpenWordSealing
import all Paley.Arithmetic.MellinSealing
import Mathlib.Tactic

/-!
# The normalized trace and the Mellin marginal

The arithmetic Jacobi step uses the negative conference operator.
Its sign disappears in the absolute value. The character average is real
by the existing symmetry under inversion of the Jacobi phase.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Arithmetic.MellinByConference.Curve.Convolution

open AlgebraicGeometry FiniteField MellinMultConv

noncomputable section

variable {K : Type} [Field K] [Fintype K] [Fact (ringChar K ≠ 2)]

local notation "E" => PadicAlgCl 2
variable {ι : E →+* ℂ}

namespace Vertex

local notation "q" => Fintype.card K
local notation "V" => Vertex K ι
variable (hq : Fintype.card K % 4 = 1)
variable {x y : Vertex K ι}

open MellinBlocks AppendixAAdmissible AppendixAMellinStep AppendixAL2 AppendixAColumnL2
open Paley.FreeProb.Row5PunctureAndRuleCombinatorics
  (vecNorm vecNorm_nonneg vecNorm_neg vecNorm_mulVec_le)
open scoped Matrix

local notation "δ" => Real.sqrt (q : ℝ)
local notation "nK" => (Fintype.card Kˣ : ℝ)
local notation "M" => Matrix Kˣ Kˣ ℝ

namespace Marginal

variable [DecidableEq K]

open MellinOpenWord

omit [Fact (ringChar K ≠ 2)] in
private theorem phase_sign (k : ℕ) :
    phaseMatrix K ^ k = MellinOpenWord.step K true ^ k ∨
      phaseMatrix K ^ k = -(MellinOpenWord.step K true ^ k) := by
  have he : phaseMatrix K = -MellinOpenWord.step K true := by
    rw [phaseMatrix, Matrix.neg_mul]
    rfl
  rw [he]
  induction k with
  | zero => exact .inl (by rw [pow_zero, pow_zero])
  | succ k ih =>
    rw [pow_succ, pow_succ]
    rcases ih with h|h
    · exact .inr (by rw [h, Matrix.mul_neg])
    exact .inl (by rw [h, neg_mul_neg])

theorem absolute_trace (ι : E →+* ℂ) (m n k : ℕ) :
    |(operator hq m n k).trace / nK| = |(sumTrace ι (marginalTerms K ι m n k) 1).re| := by
  have h := fourier_alt ι hq m n true k
  rw [Matrix.mul_assoc, alt_factor] at h
  have he : (mellinOp K hq m n * MellinOpenWord.step K true ^ k).trace =
      nK * (sumTrace ι (marginalTerms K ι m n k) 1).re := by
    rw [h, Matrix.trace]
    simp only [Matrix.diag_apply, fourier_diag ι hq, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
  have hp : nK ≠ 0 := by positivity
  rw [operator]
  rcases phase_sign (K := K) k with hs|hs
  · rw [hs, he, mul_div_cancel_left₀ _ hp]
  rw [hs, Matrix.mul_neg, Matrix.trace_neg, neg_div, abs_neg, he, mul_div_cancel_left₀ _ hp]

include hq in
omit [DecidableEq K] in
theorem real_marginal (ι : E →+* ℂ) (m n k : ℕ) :
    (sumTrace ι (marginalTerms K ι m n k) 1).im = 0 := by
  classical
  let _ := mulCharFintype K
  have h := congrArg Complex.im (real_test_average ι hq m n k)
  rw [Complex.ofReal_im, ← Complex.ofReal_natCast, Complex.im_ofReal_mul] at h
  exact (mul_eq_zero.mp h.symm).resolve_left (by positivity)

theorem normalized (ι : E →+* ℂ) (m n k : ℕ) :
    ‖sumTrace ι (marginalTerms K ι m n k) 1‖ = |(operator hq m n k).trace / nK| := by
  have he : ((sumTrace ι (marginalTerms K ι m n k) 1).re : ℂ) =
      sumTrace ι (marginalTerms K ι m n k) 1 := by
    apply Complex.ext
    · exact Complex.ofReal_re _
    rw [Complex.ofReal_im, real_marginal hq]
  rw [absolute_trace hq ι, ← Real.norm_eq_abs, ← Complex.norm_real, he]

include hq in
omit [DecidableEq K] in
theorem cost (ι : E →+* ℂ) {m n : ℕ} (hm : 0 < m + n) {l : ℤ} (hl : 0 ≤ l) :
    ‖sumTrace ι (marginalTerms K ι m n l) 1‖ ≤
      582 * marginalCost m n l * ((m + 1 : ℝ) * (n + 1)) / δ := by
  classical
  lift l to ℕ using hl
  rw [normalized hq ι, mul_assoc]
  exact average hq ι hm l

end Marginal

end Vertex

end

end Paley.Arithmetic.MellinByConference.Curve.Convolution
