/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.MellinMarginalJacobi
import Paley.FreeProb.QuartetWordExpansion
import Mathlib.Tactic

/-!
# The mixed operator on a seed, modulo two characters

Use the Chebyshev recurrence before taking any norms. The reverse neighbor
cancels exactly, so the terminal comparison uses just one vertex.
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

theorem step_agrees (x : V) :
    Agrees (mellinOp K hq 1 0 *ᵥ x.vector) ((step hq x).map vector).sum := by
  refine ⟨(ι (ends ι x.rep 1)).re, 0, ?_⟩
  funext t
  rw [Pi.sub_apply, boundary_apply, axis_formula, zero_mul]
  ring

theorem ray_agrees (hx : tip hq x) (n : ℕ) :
    Agrees (mellinOp K hq n 0 *ᵥ x.vector) (ray hq x n).vector := by
  induction n using Nat.twoStepInduction with
  | zero =>
    rw [zero_axis, Matrix.one_mulVec, ray_zero]
    exact Agrees.self _
  | one =>
    simpa only [start hq hx, List.map_singleton, List.sum_singleton] using step_agrees hq x
  | more n ih ih' =>
    have e := (ih'.mellin hq 1 0).trans (step_agrees hq _)
    rw [((interior hq x n).map vector).sum_eq, List.map_cons, List.map_singleton,
      List.sum_cons, List.sum_singleton] at e
    rw [axis_step, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec]
    simpa only [add_sub_cancel_right] using e.diff ih

theorem both_agree (hx : ready hq x) (m n : ℕ) :
    Agrees (mellinOp K hq m n *ᵥ x.vector) (insertBoth hq x m n).vector := by
  have ha := (ray_agrees hq hx.1 m).mask
  rw [← vector_twist] at ha
  have hb := (ha.mellin hq n 0).trans (ray_agrees hq (tip_twist_ray hq hx.2 m) n)
  rw [both_axes, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    insertBoth, vector_twist]
  exact hb.mask

def operator (m n k : ℕ) : M := mellinOp K hq m n * phaseMatrix K ^ k

theorem operator_agrees {t a c : K} (hs : x.Seed t a c) (ht : t ≠ 0) (m n k : ℕ) :
    Agrees (operator hq m n k *ᵥ x.vector) (output hq x m n k).vector := by
  rw [operator, ← Matrix.mulVec_mulVec]
  exact ((phase_iterate hq x k).mellin hq m n).trans
    (both_agree hq (seed_ready hq hs ht k) m n)

omit [Fact (ringChar K ≠ 2)] in
theorem operator_norm (m n k : ℕ) :
    Quartet.matOpNormLe (operator hq m n k) (degreeProduct m n) := by
  have hm : Quartet.matOpNormLe (mellinOp K hq m n) (degreeProduct m n) := by
    simpa [degreeProduct] using matOpNormLe_mellinOp hq (norm_mellinSignedSum_le_two hq) m n
  have hc : Quartet.matOpNormLe (-confTorusOp K) 1 := by
    refine ⟨zero_le_one, fun v ↦ ?_⟩
    simpa [Matrix.neg_mulVec] using (matOpNormLe_confTorusOp hq).2 v
  have hs := Quartet.matOpNormLe_mul hc (matOpNormLe_maskMat K true false)
  simpa [phaseMatrix, operator] using
    Quartet.matOpNormLe_mul hm (Paley.FreeProb.QuartetWordExpansion.matOpNormLe_pow hs k)

end Marginal

end Vertex

end

end Paley.Arithmetic.MellinByConference.Curve.Convolution
