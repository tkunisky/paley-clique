/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.MellinMarginalPairing
import Mathlib.Tactic

/-!
# A polynomial bound for the normalized trace

The frame uses two fixed masks. Only the unit and the two mask points
must be left out of the seed estimate.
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

theorem column (ι : E →+* ℂ) {a c : K} {t : Kˣ} (ht : t.val ≠ 1)
    (ha : away a) (hc : away c) (hta : t.val ≠ a) (htc : t.val ≠ c) (hac : a ≠ c)
    {m n : ℕ} (hm : 0 < m + n) (k : ℕ) :
    |npair (prepCol (basis [] a c) t)
      (operator hq m n k *ᵥ prepCol (basis [] a c) t)| ≤
        568 * polynomialBound m n k / δ := by
  obtain ⟨x, hs⟩ := exists_seed hq ι ⟨t.ne_zero, ht⟩ ha hc hta htc hac
  rw [pairing_eq hq, program, Matrix.transpose_one, Matrix.one_mulVec,
    Matrix.one_mulVec, abs_mul, abs_of_pos (by positivity : 0 < (q : ℝ)⁻¹)]
  refine (mul_le_mul_of_nonneg_left (seed_pair hq hs t.ne_zero hm k)
    (by positivity)).trans (le_of_eq ?_)
  have h₂ := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) q)
  field_simp
  rw [h₂, mul_comm]

omit [Fact (ringChar K ≠ 2)] in
theorem overhead (m n k : ℕ) :
    degreeProduct m n / nK ≤ 2 * polynomialBound m n k / δ := by
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  refine (mul_le_mul (degree_le m n k) sqrt_units (Real.sqrt_nonneg _)
    (bound_pos _ _ _).le).trans_eq ?_
  ring

theorem average (ι : E →+* ℂ) {m n : ℕ} (hm : 0 < m + n) (k : ℕ) :
    |(operator hq m n k).trace / nK| ≤ 582 * polynomialBound m n k / δ := by
  have hq' : 5 ≤ q := by exact_mod_cast five_le_card hq
  obtain ⟨a, c, ha, hc, _, _, hac⟩ := choose_pair (S := (∅ : Finset K)) (by simp; omega)
  let excluded : Finset K := {1, a, c}
  let bad := Finset.univ.filter fun t : Kˣ ↦ t.val ∈ excluded
  have hb : (bad.card : ℝ) ≤ 3 := by
    have he : bad.card ≤ excluded.card :=
      Finset.card_le_card_of_injOn Units.val (fun t ht ↦ (Finset.mem_filter.mp ht).2)
        Units.val_injective.injOn
    have h₁ : excluded.card ≤ 3 := by
      unfold excluded
      grw [Finset.card_insert_le, Finset.card_insert_le, Finset.card_singleton]
    exact_mod_cast he.trans h₁
  let f := prepCol (basis [] a c)
  have h := abs_trace_div_le_of_columns (operator_norm hq m n k) (gram_basis hq [] a c)
    bad f (fun t ↦ operator hq m n k *ᵥ f t) (le_refl 0) (le_refl 0)
    (show 0 ≤ 568 * polynomialBound m n k / δ by
      have := bound_pos m n k
      positivity)
    (by simp [f, torusL2, torusL2Sq]) (by simp [f, torusL2, torusL2Sq])
    (by
      intro t ht
      simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and, excluded, Finset.mem_insert,
        Finset.mem_singleton, not_or] at ht
      exact column hq ι ht.1 ha hc ht.2.1 ht.2.2 hac hm k)
  simp only [List.length_nil, Nat.cast_zero, mul_zero, zero_add, add_zero] at h
  have hl := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hb
    (degree_pos m n).le) (by positivity : 0 ≤ nK)
  have he := overhead (K := K) m n k
  simp only [div_eq_mul_inv] at h hl he ⊢
  linarith only [h, hl, he]

end Marginal

end Vertex

end

end Paley.Arithmetic.MellinByConference.Curve.Convolution
