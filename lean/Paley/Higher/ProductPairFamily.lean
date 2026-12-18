/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.ProductPairBounds
public import Paley.Higher.PairModelLines

import Mathlib.Tactic

/-!
Rotate the full pair test, then restrict it to the three-anchor chart.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Higher.ProductPairs

open Paley.FreeProb Paley.Quartet Paley.Spectral Paley.Tree
open CliqueFrameArithmeticBridge Row12TwoCopyOperatorBridge Row12FromOpenWordBridge
open Row12AndRows911BulkMomentsPush FiveFaceCliqueBridge
open Paley.Arithmetic Row5SineDiagonalization ChartToOpenPathComparison
open Filter Topology Matrix Finset
open SignedLines
open scoped BigOperators
open Paley.Arithmetic AppendixAAdmissible AppendixAL2 AppendixAMellinStep
open MellinByConference MellinByConference.Curve.Convolution
open MellinByConference.Curve.Convolution.Vertex
open Row5RuleAndCenterClosing
open scoped Matrix
open AmalgamatedCentering Row10AndRow7OpenWordBridge Row5PunctureAndRuleCombinatorics
open FourAxis (Combo times promote runCombo)
open Row5SineSpaceModel Rows7To12FromOpenWordCascadePush Rows9And11And12OutlierSectorBridge
open Rows7To12ModelComparisonsPush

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

namespace PairWord

def restrictToChart (K : Type) [Field K] [Fintype K] [DecidableEq K] (a : PairWord) :
    ChartMat K :=
  (a.square K).submatrix inclLocalToSquare inclLocalToSquare

def rotated (hq : Fintype.card K % 4 = 1) (σ : Marks) (a : PairWord) : ChartMat K :=
  (a.restrictToChart K).submatrix (permLocal hq σ) (permLocal hq σ)

def family (σ : Marks) (a : PairWord) : Family := fun p =>
  if hp : p % 4 = 1 then a.rotated (card_zmod_mod_four p hp) σ else 0

def turned (σ : Marks) (a : PairWord) :=
  times (times (promote (permCombo σ⁻¹)) a.combo) (promote (permCombo σ))

def framed (σ : Marks) (a : PairWord) :=
  times (times (promote dPlusCombo) (a.turned σ)) (promote dPlusCombo)

include hq in
theorem on_chart (a : PairWord) (x y : localSet K) :
    a.restrictToChart K x y = runCombo K hq a.combo (localToUnit x) (localToUnit y) := by
  have he : a.square K = torusRestrict (runCombo K hq a.combo) := by
    rw [← a.lift hq, torusRestrict_torusExt]
  rw [restrictToChart, he]
  simp [torusRestrict, sqToUnit_inclLocalToSquare]

theorem eval_turned (σ : Marks) (a : PairWord) :
    runCombo K hq (a.turned σ) =
      permTorusMat K σ⁻¹ * runCombo K hq a.combo * permTorusMat K σ := by
  rw [turned, FourAxis.runCombo_times, FourAxis.runCombo_times, FourAxis.run_promote,
    FourAxis.run_promote, evalCombo_permCombo, evalCombo_permCombo]

theorem as_restriction (σ : Marks) (a : PairWord) :
    a.rotated hq σ = localRestrict (runCombo K hq (a.turned σ)) := by
  ext x y
  rw [rotated, submatrix_apply, on_chart hq, localRestrict_eq_submatrix,
    submatrix_apply, eval_turned hq, permConj_apply_localToUnit hq]

theorem norm_turned (σ : Marks) (a : PairWord) :
    matOpNormLe (runCombo K hq (a.turned σ)) a.bound := by
  rw [eval_turned]
  simpa only [one_mul, mul_one] using matOpNormLe_mul
    (matOpNormLe_mul (matOpNormLe_permTorusMat K σ⁻¹) (a.norm_combo hq))
    (matOpNormLe_permTorusMat K σ)

theorem represented (σ : Marks) (a : PairWord) : FourAxis.Realizes (a.family σ) (a.framed σ) := by
  refine ⟨a.bound, a.bound, max 1 a.bound, a.bound_nonneg, le_max_left .., le_max_right .., ?_⟩
  intro p _ hp
  have hq := card_zmod_mod_four p hp
  have hn := a.norm_turned hq σ
  rw [family, dite_eq_left hp, as_restriction]
  exact ⟨FourAxis.lift_localRestrict hq rfl hn,
    matOpNormLe_mono (matOpNormLe_localRestrict hn) (le_max_right ..)⟩

end PairWord

def PairWord.mixed (A B : Family) (p : PairWord) : Family := fun l =>
  (1/3 : ℝ) • ∑ i, selfPart ((A l)ᵀ * (p.family (rot i) l * B l))

theorem PairWord.mixed_dot (A B : Family) (p : PairWord) {l : ℕ} [Fact l.Prime]
    (hp : l % 4 = 1) (v : Paley.Spectral.localSet (ZMod l) → ℝ) :
    v ⬝ᵥ (p.mixed A B l *ᵥ v) = (∑ i, (A l *ᵥ v) ⬝ᵥ
      (p.rotated (Row5SineDiagonalization.card_zmod_mod_four l hp) (rot i) *ᵥ (B l *ᵥ v))) / 3 := by
  rw [mixed, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Matrix.sum_mulVec,
    dotProduct_sum]
  simp_rw [selfPart_dot, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec v (A l)ᵀ,
    ← Matrix.mulVec_transpose, transpose_transpose, PairWord.family, dite_eq_left hp]
  ring

end

end Paley.Higher.ProductPairs
