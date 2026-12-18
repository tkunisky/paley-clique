/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.MellinMarginalModes
import Paley.Arithmetic.Toolkit.MellinMultiStep
import Paley.Arithmetic.Row5ExactFrozenAndMixedPerm
import all Paley.Arithmetic.MellinConferenceSign
import Mathlib.Tactic

/-!
# Jacobi powers modulo the two boundary modes

Apply the quadratic mask, then the negative conference operator.
The boundary terms remain in a fixed plane.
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

open NecklaceTwistedOrigin
include hq

omit [Fact (ringChar K ≠ 2)] in
theorem conf_swap (t u : Kˣ) : confTorusOp K t u = confTorusOp K u t :=
  congrFun (congrFun (confTorusOp_transpose hq) u) t

omit [Fact (ringChar K ≠ 2)] in
theorem conf_constant :
    -confTorusOp K *ᵥ constant K = δ⁻¹ • quadratic := by
  funext t
  rw [Matrix.neg_mulVec, Pi.neg_apply, Matrix.mulVec, dotProduct]
  simp only [conf_swap hq t, constant, mul_one, AppendixAMellinMulti.sum_confTorusOp_col hq,
    neg_neg, Pi.smul_apply, smul_eq_mul]
  rfl

omit [Fact (ringChar K ≠ 2)] in
theorem conf_quadratic :
    -confTorusOp K *ᵥ quadratic = δ⁻¹ • constant K := by
  funext t
  have hs : (∑ u : Kˣ, (quadraticChar K (u.val * (u.val - t.val)) : ℝ)) = -1 := by
    rw [AppendixAMellinMulti.sum_units_eq_sub (fun u : K ↦
      (quadraticChar K (u * (u - t.val)) : ℝ)), Row5ExactFrozen.sum_quadraticChar_mul_sub hq
        t.ne_zero]
    simp
  have he : ∀ u : Kˣ, confTorusOp K t u * quadratic u =
      δ⁻¹ * (quadraticChar K (u.val * (u.val - t.val)) : ℝ) := by
    intro u
    rw [conf_swap hq, AppendixASheaf.confTorusOp_apply hq,
      map_mul, Int.cast_mul]
    unfold quadratic chi
    ring
  rw [Matrix.neg_mulVec, Pi.neg_apply, Matrix.mulVec, dotProduct]
  simp only [he, ← Finset.mul_sum, hs, Pi.smul_apply, constant, smul_eq_mul]
  ring

omit [Fact (ringChar K ≠ 2)] in
theorem Agrees.conference {f g : Kˣ → ℝ} (e : Agrees f g) :
    Agrees (-confTorusOp K *ᵥ f) (-confTorusOp K *ᵥ g) := by
  obtain ⟨a, b, ha⟩ := e
  refine ⟨b * δ⁻¹, a * δ⁻¹, ?_⟩
  rw [← Matrix.mulVec_sub, ha, boundary, Matrix.mulVec_add, Matrix.mulVec_smul,
    Matrix.mulVec_smul, conf_constant hq, conf_quadratic hq, smul_smul, smul_smul, add_comm]
  rfl

theorem conf_vector (x : V) : Agrees (-confTorusOp K *ᵥ x.vector) (conf hq x).vector := by
  refine ⟨δ⁻¹ * (ι (tr (atInfinity x.rep.kummerTwist) 1)).re, δ⁻¹ * sample ι x.rep 0, ?_⟩
  funext t
  have he := congrFun ((pair hq x).forward 1 one_ne_zero)
    (algebraMap K (galoisExtension K 1) t.val)
  rw [pow_one, Pi.add_apply] at he
  have hf := map_H hq x t
  rw [he, map_add, Complex.add_re, map_mul, map_halfTwist, ← Complex.ofReal_inv,
    Complex.re_ofReal_mul] at hf
  rw [Pi.sub_apply, boundary_apply, quadratic]
  unfold vector sample at *
  linarith only [hf]

def phaseMatrix (K : Type) [Field K] [Fintype K] [DecidableEq K] :=
  -confTorusOp K * maskMat K true false

theorem phase_iterate (x : V) (k : ℕ) :
    Agrees (phaseMatrix K ^ k *ᵥ x.vector) (iterateJ hq x k).vector := by
  induction k with
  | zero => rw [pow_zero, Matrix.one_mulVec]; exact Agrees.self _
  | succ k ih =>
    rw [iterate_succ, pow_succ', ← Matrix.mulVec_mulVec, phaseMatrix, ← Matrix.mulVec_mulVec]
    have h := ih.mask.conference hq
    rw [← vector_twist] at h
    exact h.trans (conf_vector hq _)

end Marginal

end Vertex

end

end Paley.Arithmetic.MellinByConference.Curve.Convolution
