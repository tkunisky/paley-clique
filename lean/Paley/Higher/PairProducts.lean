/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.PairInputs
import all Paley.FreeProb.Rows7To12UnconditionalComparison
import all Paley.FreeProb.Rows7To12ModelComparisons
import all Paley.Arithmetic.Toolkit.AdmissiblePaths
import all Paley.FreeProb.Rows7To12FromOpenWordCascade
import Mathlib.Tactic

/-!
Products before chart compression.

Reversing an expression computes its adjoint in both models.
The same pair polynomial hence gives the squared penalty in both models.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Higher.SignedLines

open Paley.FreeProb Paley.Quartet Paley.Spectral Paley.Tree
open CliqueFrameArithmeticBridge Row12TwoCopyOperatorBridge Row12FromOpenWordBridge
open Row12AndRows911BulkMomentsPush FiveFaceCliqueBridge
open Paley.Arithmetic Row5SineDiagonalization ChartToOpenPathComparison
open Filter Topology Matrix Finset
open scoped BigOperators

noncomputable section

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
variable {S : Finset (Option K)} {T : Option K × Option K × Option K}

open Row12IndependentMarkBridge Row12SpectralTailAndAnchorBridge AppendixAAdmissible

local notation "C" => projConfR K
local notation "U" => projU K

variable (hq : Fintype.card K % 4 = 1)
variable (hc : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → projConfR K x y = 1)
variable (ht : T ∈ orderedTriples S)

open Row5DetAndAltOpenPaths Row5FiniteFieldChart

open Row5SineSpaceModel AmalgamatedCentering Row5PunctureAndRuleCombinatorics
open Rows7To12FromOpenWordCascadePush Rows9And11And12OutlierSectorBridge
open Rows7To12ModelComparisonsPush
open scoped RealInnerProductSpace

namespace PairExpr

def rev : PairExpr → PairExpr
  | .one => .one
  | .adj => .adj
  | .signed => .signed
  | .scale r p => .scale r p.rev
  | .add p q => .add p.rev q.rev
  | .mul p q => .mul q.rev p.rev

def cross (p q : PairExpr) := p.rev.mul q

include hq in
theorem adj_proj (i j : Option K) (p : PairExpr) :
    p.rev.proj i j = (p.proj i j)ᵀ := by
  unfold proj
  induction p with
  | one => exact (diagonal_transpose _).symm
  | adj =>
    simp only [rev, eval, pairAdj, pairProj, transpose_mul, (projU_isSymm hq).eq,
      diagonal_transpose, Matrix.mul_assoc]
  | signed =>
    ext z x
    have e : quartetV K i j z x = quartetV K i j x z := by
      unfold quartetV
      congr 1
      exact sum_congr rfl fun _ _ => mul_right_comm _ _ _
    have u : U z x = U x z := congrFun (congrFun (projU_isSymm hq).eq x) z
    simp only [rev, eval, pairSigned, transpose_apply, of_apply, e, u]
    ring
  | scale r p h => rw [rev, eval, eval, h, transpose_smul]
  | add p q h g => rw [rev, eval, eval, h, g, transpose_add]
  | mul p q h g => rw [rev, eval, eval, h, g, transpose_mul]

include hq in
theorem cross_dot (i j : Option K) (p q : PairExpr) (u v : Option K → ℝ) :
    u ⬝ᵥ ((p.cross q).proj i j *ᵥ v) = (p.proj i j *ᵥ u) ⬝ᵥ (q.proj i j *ᵥ v) := by
  change u ⬝ᵥ ((p.rev.proj i j * q.proj i j) *ᵥ v) = _
  rw [adj_proj hq, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
    transpose_transpose]

variable (ho : Rows6To23.OpenWordCancellationStmt)

theorem line_rev (a : Axis) (p : PairExpr) (x y : Space ho) :
    ⟪x, p.rev.lineOp ho a y⟫ = ⟪p.lineOp ho a x,y⟫ := by
  unfold lineOp
  induction p generalizing x y with
  | one => rfl
  | adj => exact (lineAdj_symm ho a x y).symm
  | signed => exact (lineMean_symm ho a x y).symm
  | scale r p h =>
    rw [rev, eval, eval, _root_.smul_apply, _root_.smul_apply, real_inner_smul_left,
      real_inner_smul_right, h]
  | add p q h g =>
    rw [rev, eval, eval, _root_.add_apply, _root_.add_apply, inner_add_left,
      inner_add_right, h, g]
  | mul p q h g =>
    rw [rev, eval, eval, mul_apply_eq_comp, mul_apply_eq_comp, g, h]

theorem line_cross (a : Axis) (p q : PairExpr) (x y : Space ho) :
    ⟪x, (p.cross q).lineOp ho a y⟫ = ⟪p.lineOp ho a x, q.lineOp ho a y⟫ :=
  p.line_rev ho a x _

end PairExpr

structure PairMetric where
  a : ℝ
  b : ℝ
  d : ℝ

namespace PairMetric

def det (m : PairMetric) := m.a * m.d - m.b ^ 2

def Positive (m : PairMetric) := 0 < m.a ∧ 0 < m.det

theorem Positive.last {m : PairMetric} (h : m.Positive) : 0 < m.d := by
  have he := h.2
  unfold det at he
  exact pos_of_mul_pos_right (by nlinarith [sq_nonneg m.b] : 0 < m.a * m.d) h.1.le

theorem Positive.form {m : PairMetric} (h : m.Positive) (x y : ℝ) :
    0 ≤ m.a * x ^ 2 + 2 * m.b * x * y + m.d * y ^ 2 := by
  apply nonneg_of_mul_nonneg_left _ h.1
  have hd := mul_nonneg h.2.le (sq_nonneg y)
  unfold det at hd
  nlinarith only [sq_nonneg (m.a * x + m.b * y), hd]

def first (m : PairMetric) (f g : PairExpr) :=
  PairExpr.add (.scale (m.d / m.det) f) (.scale (-m.b / m.det) g)

def second (m : PairMetric) (f g : PairExpr) :=
  PairExpr.add (.scale (-m.b / m.det) f) (.scale (m.a / m.det) g)

def cost (m : PairMetric) (f g : PairExpr) :=
  PairExpr.add (f.cross (m.first f g)) (g.cross (m.second f g))

theorem solve {m : PairMetric} (h : m.Positive) {E : Type*} [AddCommGroup E] [Module ℝ E]
    (x y : E) :
    let u := (m.d / m.det) • x + (-m.b / m.det) • y
    let v := (-m.b / m.det) • x + (m.a / m.det) • y
    m.a • u + m.b • v = x ∧ m.b • u + m.d • v = y := by
  dsimp only
  have hd := h.2.ne'
  have he : m.a * (m.d / m.det) + m.b * (-m.b / m.det) = 1 := by
    field_simp
    unfold det
    ring
  have hf : m.a * (-m.b / m.det) + m.b * (m.a / m.det) = 0 := by ring
  have hg : m.b * (m.d / m.det) + m.d * (-m.b / m.det) = 0 := by ring
  have hk : m.b * (-m.b / m.det) + m.d * (m.a / m.det) = 1 := by
    rw [← he]
    ring
  constructor <;>
    simp only [smul_add, smul_smul] <;>
    rw [add_add_add_comm, ← add_smul, ← add_smul]
  · rw [he,hf,one_smul,zero_smul,add_zero]
  · rw [hg,hk,zero_smul,one_smul,zero_add]

theorem dot_nonneg {m : PairMetric} (h : m.Positive) {ι : Type*} [Fintype ι] (x y : ι → ℝ) :
    0 ≤ m.a * (x ⬝ᵥ x) + 2 * m.b * (x ⬝ᵥ y) + m.d * (y ⬝ᵥ y) := by
  unfold dotProduct
  simp only [Finset.mul_sum, ← sum_add_distrib]
  refine sum_nonneg fun i _ => ?_
  convert h.form (x i) (y i) using 1
  ring

theorem complete {m : PairMetric} (h : m.Positive) {ι : Type*} [Fintype ι]
    (x y u v b e : ι → ℝ)
    (hu : m.a • u + m.b • v = x) (hv : m.b • u + m.d • v = y) (hb : b ⬝ᵥ e = 0) :
    0 ≤ x ⬝ᵥ u + y ⬝ᵥ v + 2 * (b ⬝ᵥ x) + 2 * (y ⬝ᵥ e) +
      m.a * (b ⬝ᵥ b) + m.d * (e ⬝ᵥ e) := by
  subst x y
  have hh := dot_nonneg h (u + b) (v + e)
  simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul, hb,
    dotProduct_comm v u, dotProduct_comm b u, dotProduct_comm b v, dotProduct_comm e v] at hh ⊢
  linarith only [hh]

end PairMetric

end

end Paley.Higher.SignedLines
