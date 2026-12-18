/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.MellinMarginalWeight
import all Paley.Arithmetic.MellinAndOpenWordSealing
import Mathlib.Tactic

/-!
The constant and quadratic modes contain the endpoint corrections.
The mask and both Mellin polynomials preserve their span.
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

abbrev constant (K : Type) [Field K] : Kˣ → ℝ := fun _ ↦ 1

variable [DecidableEq K]

def quadratic (t : Kˣ) : ℝ := chi ℝ t.val

def boundary (a b : ℝ) : Kˣ → ℝ := a • constant K + b • quadratic

def Agrees (f g : Kˣ → ℝ) : Prop := ∃ a b, f - g = boundary a b

omit [Fact (ringChar K ≠ 2)] in
theorem boundary_apply (a b : ℝ) (t : Kˣ) :
    boundary a b t = a + b * quadratic t := by simp [boundary, constant]

omit [Fact (ringChar K ≠ 2)] in
theorem Agrees.self (f : Kˣ → ℝ) : Agrees f f := by
  exact ⟨0, 0, by simp [boundary]⟩

omit [Fact (ringChar K ≠ 2)] in
theorem Agrees.trans {f g h : Kˣ → ℝ} (e : Agrees f g) (e' : Agrees g h) : Agrees f h := by
  obtain ⟨a, b, ha⟩ := e
  obtain ⟨c, d, hc⟩ := e'
  refine ⟨a+c, b+d, ?_⟩
  rw [← sub_add_sub_cancel f g h, ha, hc]
  simp only [boundary, add_smul]
  abel

omit [Fact (ringChar K ≠ 2)] in
theorem Agrees.diff {f g f' g' : Kˣ → ℝ} (e : Agrees f g) (e' : Agrees f' g') :
    Agrees (f-f') (g-g') := by
  obtain ⟨a, b, ha⟩ := e
  obtain ⟨c, d, hc⟩ := e'
  refine ⟨a-c, b-d, ?_⟩
  rw [show f - f' - (g - g') = (f - g) - (f' - g') by abel, ha, hc]
  simp only [boundary, sub_smul]
  abel

omit [Fact (ringChar K ≠ 2)] in
theorem mask_constant : maskMat K true false *ᵥ constant K = quadratic := by
  funext t
  rw [maskMat, Matrix.mulVec_diagonal]
  simp [maskVal, constant, quadratic, chi]

omit [Fact (ringChar K ≠ 2)] in
theorem mask_quadratic : maskMat K true false *ᵥ quadratic = constant K := by
  rw [← mask_constant, Matrix.mulVec_mulVec, MellinOpenWord.mask_sq, Matrix.one_mulVec]

omit [Fact (ringChar K ≠ 2)] in
theorem Agrees.mask {f g : Kˣ → ℝ} (e : Agrees f g) :
    Agrees (maskMat K true false *ᵥ f) (maskMat K true false *ᵥ g) := by
  obtain ⟨a, b, ha⟩ := e
  refine ⟨b, a, ?_⟩
  rw [← Matrix.mulVec_sub, ha, boundary, Matrix.mulVec_add, Matrix.mulVec_smul,
    Matrix.mulVec_smul, mask_constant, mask_quadratic, add_comm]
  rfl

omit [Fact (ringChar K ≠ 2)] in
theorem mellin_quadratic (m n : ℕ) :
    mellinOp K hq m n *ᵥ quadratic = mellinMult K hq n m 1 • quadratic := by
  have h := d0_mellinOp_d0 hq m n
  have he := congrArg (fun A ↦ maskMat K true false * A) h
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, MellinOpenWord.mask_sq, Matrix.one_mul] at he
  rw [← mask_constant, Matrix.mulVec_mulVec, he, ← Matrix.mulVec_mulVec]
  have he' : mellinOp K hq n m *ᵥ constant K = mellinMult K hq n m 1 • constant K := by
    refine (mellinOp_mulVec_ones hq n m).trans ?_
    funext t
    simp [constant]
  rw [he', Matrix.mulVec_smul]

omit [Fact (ringChar K ≠ 2)] in
theorem Agrees.mellin {f g : Kˣ → ℝ} (e : Agrees f g) (m n : ℕ) :
    Agrees (mellinOp K hq m n *ᵥ f) (mellinOp K hq m n *ᵥ g) := by
  obtain ⟨a, b, ha⟩ := e
  refine ⟨a * mellinMult K hq m n 1, b * mellinMult K hq n m 1, ?_⟩
  have hc : mellinOp K hq m n *ᵥ constant K = mellinMult K hq m n 1 • constant K := by
    refine (mellinOp_mulVec_ones hq m n).trans ?_
    funext t
    simp [constant]
  rw [← Matrix.mulVec_sub, ha, boundary, Matrix.mulVec_add, Matrix.mulVec_smul,
    Matrix.mulVec_smul, hc, mellin_quadratic, smul_smul, smul_smul]
  rfl

end Marginal

end Vertex

end

end Paley.Arithmetic.MellinByConference.Curve.Convolution
