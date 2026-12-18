/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.PairMultiplier
import all Paley.FreeProb.Rows7To12UnconditionalComparison
import all Paley.FreeProb.Rows7To12ModelComparisons
import all Paley.Arithmetic.Toolkit.AdmissiblePaths
import all Paley.FreeProb.Rows7To12FromOpenWordCascade
import Mathlib.Tactic

/-!
The chart family of a pair expression, for every permutation of the marks.

The torus restriction is exact. The existing local lifting lemma accounts
for the puncture of the third mark.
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

def restrictToChart (K : Type) [Field K] [Fintype K] [DecidableEq K] (a : PairExpr) :
    ChartMat K :=
  (a.square K).submatrix inclLocalToSquare inclLocalToSquare

def rotated (hq : Fintype.card K % 4 = 1) (σ : Marks) (a : PairExpr) : ChartMat K :=
  (a.restrictToChart K).submatrix (permLocal hq σ) (permLocal hq σ)

def family (σ : Marks) (a : PairExpr) : Family := fun p =>
  if hp : p % 4 = 1 then a.rotated (card_zmod_mod_four p hp) σ else 0

def turned (σ : Marks) (a : PairExpr) :=
  comboMul (comboMul (permCombo σ⁻¹) a.combo) (permCombo σ)

def framed (σ : Marks) (a : PairExpr) :=
  comboMul (comboMul dPlusCombo (a.turned σ)) dPlusCombo

include hq in
theorem on_chart (a : PairExpr) (x y : localSet K) :
    a.restrictToChart K x y = evalCombo K hq a.combo (localToUnit x) (localToUnit y) := by
  have he : a.square K = torusRestrict (evalCombo K hq a.combo) := by
    rw [← a.lift hq, torusRestrict_torusExt]
  rw [restrictToChart, he]
  simp [torusRestrict, sqToUnit_inclLocalToSquare]

theorem eval_turned (σ : Marks) (a : PairExpr) :
    evalCombo K hq (a.turned σ) =
      permTorusMat K σ⁻¹ * evalCombo K hq a.combo * permTorusMat K σ := by
  rw [turned, evalCombo_comboMul, evalCombo_comboMul, evalCombo_permCombo, evalCombo_permCombo]

theorem as_restriction (σ : Marks) (a : PairExpr) :
    a.rotated hq σ = localRestrict (evalCombo K hq (a.turned σ)) := by
  ext x y
  rw [rotated, submatrix_apply, on_chart hq, localRestrict_eq_submatrix,
    submatrix_apply, eval_turned hq, permConj_apply_localToUnit hq]

theorem norm_turned (σ : Marks) (a : PairExpr) :
    matOpNormLe (evalCombo K hq (a.turned σ)) a.bound := by
  rw [eval_turned]
  simpa only [one_mul, mul_one] using matOpNormLe_mul
    (matOpNormLe_mul (matOpNormLe_permTorusMat K σ⁻¹) (a.norm_combo hq))
    (matOpNormLe_permTorusMat K σ)

theorem bound_nonneg (a : PairExpr) : 0 ≤ a.bound := by
  induction a <;> simp only [bound] <;> positivity

theorem represented (σ : Marks) (a : PairExpr) : Represents (a.family σ) (a.framed σ) := by
  refine ⟨a.bound, a.bound, max 1 a.bound, a.bound_nonneg, le_max_left .., le_max_right .., ?_⟩
  intro p _ hp
  have hq := card_zmod_mod_four p hp
  have hn := a.norm_turned hq σ
  rw [family, dite_eq_left hp, as_restriction]
  exact ⟨localOpenLift_localRestrict hq rfl hn,
    matOpNormLe_mono (matOpNormLe_localRestrict hn) (le_max_right ..)⟩

theorem framed_form (ho : Rows6To23.OpenWordCancellationStmt) (i : Fin 3) (a : PairExpr)
    (x y : Space ho) :
    ⟪x, op ho (a.framed (rot i)) y⟫ =
      ⟪act ho (detPathAdj (frame (evenLine i))) (chart ho x),
        op ho a.combo (act ho (detPathAdj (frame (evenLine i))) (chart ho y))⟫ := by
  have f : frame (evenLine i) = [.perm (rot i)⁻¹] := by fin_cases i <;> rfl
  have g : detPathAdj (frame (evenLine i)) = [.perm (rot i)] := by
    rw [f]
    change [DetLetter.perm ((rot i)⁻¹)⁻¹] = _
    rw [inv_inv]
  rw [framed, turned, op_mul, op_mul, op_mul, op_mul, mul_apply_eq_comp, mul_apply_eq_comp,
    ← chart, ← chart_symm, mul_apply_eq_comp, mul_apply_eq_comp, act_adjoint,
    detPathAdj_involutive, g, f]
  rfl

end PairExpr

end

end Paley.Higher.SignedLines
