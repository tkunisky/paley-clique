/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.MellinMarginalCoefficients
import all Paley.Arithmetic.NecklaceKatzSealing
import all Paley.Arithmetic.MellinConferenceTerminal
import all Paley.Arithmetic.NecklaceTwistedOrigin
import Mathlib.Tactic

/-!
# Pair a marginal column with its input seed

The output has rank at least two. For the two boundary terms it suffices
to sum a seed or its quadratic twist. Either still has a nonzero drop.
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

open NecklaceTwistedOrigin NecklaceSealing NecklaceMC Splitting WeilSheaf
attribute [local instance 1100] CategoryTheory.instOverClass
attribute [local instance] extensionFintype extensionDecidableEq

local notation "A₁" => algebraMap K (galoisExtension K 1)

/-- The rank-one version of the terminal sum estimate uses a drop instead
of the hypothesis of higher rank. -/
theorem full_sum {D : LisseOnDenseOpen K 2} (hp : SimplePure ι D) (hx : Marked D) :
    |∑ t, sample ι D t| ≤ (middleRank D : ℝ) * δ + rk D := by
  obtain ⟨_, _, _, _, _, _, _, hd, _⟩ := hx 0
  have e : ∑ t : K, values D 1 (A₁ t) = ∑ t, values D 1 t :=
    Fintype.sum_equiv (degreeOneEquiv K).toEquiv _ _ fun _ ↦ rfl
  have hm : ‖ι (tr (middle D) 1)‖ ≤ (middleRank D : ℝ) * δ := by
    simpa only [tr, middleRank, pow_one, ← Real.sqrt_eq_rpow, Nat.card_eq_fintype_card]
      using hp.pure_middle.hasWeightsAtMost.norm_map_trace_frobeniusEnd_pow_le 1
  unfold sample
  rw [← Complex.re_sum _ (fun t ↦ ι (values D 1 (A₁ t))), ← map_sum, e,
    eq_sub_of_add_eq (hd.sum hp.simple one_ne_zero), map_sub, map_neg]
  refine (Complex.abs_re_le_norm _).trans ((norm_sub_le _ _).trans ?_)
  rw [norm_neg]
  exact add_le_add hm (norm_far hp 1)

variable [DecidableEq K]

theorem torus_sum (x : V) : |∑ t, x.vector t| ≤ 3 * x.weight * δ := by
  unfold vector
  rw [nonzero_sum (sample ι x.rep)]
  refine (abs_sub _ _).trans ((add_le_add (full_sum x.pure x.marked)
    (abs_sample x.pure 0)).trans ?_)
  have hp : (middleRank x.rep : ℝ) ≤ x.weight := by simpa [p] using x.p_le_weight
  have hr := x.rank_le_weight.trans (le_mul_of_one_le_right x.weight_pos.le (delta_one K))
  linarith only [hr, mul_le_mul_of_nonneg_right hp (Real.sqrt_nonneg (q : ℝ))]

theorem boundary_pair (x : V) (d e : ℝ) :
    |x.vector ⬝ᵥ boundary d e| ≤ (|d| + |e|) * (3 * x.weight * δ) := by
  have he : x.vector ⬝ᵥ boundary d e =
      d * (∑ t, x.vector t) + e * (∑ t, x.twist.vector t) := by
    rw [dotProduct, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [boundary_apply, vector, vector, sample_zero_mask _ t.ne_zero, quadratic]
    ring
  rw [he, add_mul]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  have htw := torus_sum x.twist
  rw [weight_twist] at htw
  exact add_le_add (mul_le_mul_of_nonneg_left (torus_sum x) (abs_nonneg _))
    (mul_le_mul_of_nonneg_left htw (abs_nonneg _))

theorem seed_pair {t a c : K} (hs : x.Seed t a c) (ht : t ≠ 0)
    {m n : ℕ} (hm : 0 < m + n) (k : ℕ) :
    |initial t a c ⬝ᵥ (operator hq m n k *ᵥ initial t a c)| ≤
      568 * polynomialBound m n k * δ := by
  obtain ⟨d, e, hf, hd, he⟩ := limited hq hs ht m n k
  have hv : |x.vector ⬝ᵥ (output hq x m n k).vector| ≤
      8 * (output hq x m n k).weight * δ := by
    rw [hs.initial]
    exact terminal _ (output_large hq hs ht hm k) t a c
  have hb := boundary_pair x d e
  rw [seed_weight hs] at hb
  rw [← hs.initial, eq_add_of_sub_eq hf, dotProduct_add]
  refine (abs_add_le _ _).trans ((add_le_add hb hv).trans ?_)
  linarith only [mul_le_mul_of_nonneg_right (output_bound hq hs ht m n k)
      (Real.sqrt_nonneg (q : ℝ)),
    mul_le_mul_of_nonneg_right (add_le_add hd he) (Real.sqrt_nonneg (q : ℝ))]

end Marginal

end Vertex

end

end Paley.Arithmetic.MellinByConference.Curve.Convolution
