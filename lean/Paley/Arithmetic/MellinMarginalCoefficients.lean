/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.MellinMarginalExact
import Mathlib.Tactic

/-!
# Estimating both endpoint coefficients just once

The two modes are orthogonal of squared norm equal to the size of the torus.
The operator norm bounds the input term and the rank bounds the terminal term.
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

include hq in
omit [Fact (ringChar K ≠ 2)] in
theorem boundary_sq (a b : ℝ) :
    vecNorm (boundary a b : Kˣ → ℝ) ^ 2 = nK * (a^2 + b^2) := by
  have h (t : Kˣ) : boundary a b t * boundary a b t =
      (a^2 + b^2) + 2*a*b*(quadraticChar K t.val : ℝ) := by
    rw [boundary_apply]
    have hs : quadratic t ^ 2 = 1 := chi_sq t.ne_zero
    change (a + b * quadratic t) * (a + b * quadratic t) =
      (a^2 + b^2) + 2*a*b*quadratic t
    linear_combination b^2 * hs
  rw [vecNorm, Real.sq_sqrt (Quartet.dotProduct_self_nonneg _), dotProduct]
  simp only [h, Finset.sum_add_distrib, ← Finset.mul_sum, sum_units_quadraticChar hq,
    mul_zero, add_zero, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [mul_add]

include hq in
omit [Fact (ringChar K ≠ 2)] in
theorem coefficients {a b r : ℝ} (hr : 0 ≤ r)
    (h : vecNorm (boundary a b : Kˣ → ℝ) ≤ Real.sqrt nK * r) :
    |a| ≤ r ∧ |b| ≤ r := by
  have he := pow_le_pow_left₀ (vecNorm_nonneg _) h 2
  rw [boundary_sq hq, mul_pow, Real.sq_sqrt (by positivity)] at he
  have ht := le_of_mul_le_mul_left he (by positivity : 0 < nK)
  constructor <;> apply (sq_le_sq₀ (abs_nonneg _) hr).mp <;>
    rw [sq_abs] <;> nlinarith only [ht, sq_nonneg a, sq_nonneg b]

theorem vector_norm (x : V) : vecNorm x.vector ≤ Real.sqrt nK * x.weight := by
  simpa only [Finset.card_univ] using vecNorm_le_of_supported (u := x.vector)
    Finset.univ x.weight_pos.le (by simp) (fun t _ ↦ x.abs_vector t)

omit [DecidableEq K] in
theorem seed_weight {t a c : K} (hs : x.Seed t a c) : x.weight = 5 := by
  rw [weight_eq, hs.size, hs.cost]
  norm_num

theorem limited {t a c : K} (hs : x.Seed t a c) (ht : t ≠ 0) (m n k : ℕ) :
    ∃ d e : ℝ, operator hq m n k *ᵥ x.vector - (output hq x m n k).vector = boundary d e ∧
      |d| ≤ 16 * polynomialBound m n k ∧ |e| ≤ 16 * polynomialBound m n k := by
  obtain ⟨d, e, he⟩ := operator_agrees hq hs ht m n k
  refine ⟨d, e, he, coefficients hq (mul_nonneg (by norm_num) (bound_pos _ _ _).le) ?_⟩
  rw [← he]
  refine (vecNorm_sub _ _).trans ?_
  have ha := (vecNorm_mulVec_le (operator_norm hq m n k) x.vector).trans
    (mul_le_mul_of_nonneg_left (vector_norm x) (degree_pos _ _).le)
  rw [seed_weight hs] at ha
  have hb := (vector_norm (output hq x m n k)).trans
    (mul_le_mul_of_nonneg_left (output_bound hq hs ht _ _ _) (Real.sqrt_nonneg _))
  linarith only [ha, hb, mul_le_mul_of_nonneg_left (degree_le m n k) (Real.sqrt_nonneg nK)]

end Marginal

end Vertex

end

end Paley.Arithmetic.MellinByConference.Curve.Convolution
