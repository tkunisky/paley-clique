/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.ProductPairTests
public import Paley.Higher.PairRotation
public import Paley.Higher.PairEmbeddedTriple

import all Paley.Quartet.PairChartMixed
import Mathlib.Tactic

/-!
Exact reindexing of rotated terms and their embeddings on a triple.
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
open TwoCopiesRowLimitBridge Row12DistinctTripleRepair
open ResidualTree Paley.Tree.Cholesky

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

variable {A B : ChartMat K}

include ht in
private theorem rotated_input (σ : Marks) (ha : Equivariant K A) (x : localSet K) :
    (A *ᵥ cliqueChartVec S (Quartet.reorder σ T)) (permLocal hq σ x) =
      (A *ᵥ cliqueChartVec S T) x := by
  rw [Quartet.reorder_vec hq σ ht, Matrix.mulVec_mulVec, ← ha, ← Matrix.mulVec_mulVec,
    Quartet.perm_vec hq]

include ht in
private theorem rotated_scalar (σ : Marks) (ha : Equivariant K A) (hb : Equivariant K B)
    (p : PairWord) :
    (A *ᵥ cliqueChartVec S T) ⬝ᵥ (p.rotated hq σ *ᵥ (B *ᵥ cliqueChartVec S T)) =
      (A *ᵥ cliqueChartVec S (Quartet.reorder σ T)) ⬝ᵥ (p.restrictToChart K *ᵥ
        (B *ᵥ cliqueChartVec S (Quartet.reorder σ T))) := by
  have he : Function.Bijective (permLocal hq σ) :=
    Finite.injective_iff_bijective.mp (permLocal_injective hq σ)
  refine Fintype.sum_bijective _ he _ _ fun x => ?_
  rw [rotated_input hq ht σ ha]
  congr 1
  refine Fintype.sum_bijective _ he _ _ fun y => ?_
  rw [rotated_input hq ht σ hb]
  rfl

theorem rotated_mean (S : Finset (Option K)) (σ : Marks)
    (ha : Equivariant K A) (hb : Equivariant K B) (p : PairWord) :
    (𝔼 t ∈ orderedTriples S, (A *ᵥ cliqueChartVec S t) ⬝ᵥ (p.rotated hq σ *ᵥ
      (B *ᵥ cliqueChartVec S t))) =
    𝔼 t ∈ orderedTriples S, (A *ᵥ cliqueChartVec S t) ⬝ᵥ (p.restrictToChart K *ᵥ
      (B *ᵥ cliqueChartVec S t)) := by
  unfold Finset.expect
  congr 1
  refine Finset.sum_bij (fun t _ => Quartet.reorder σ t) (fun _ h => Quartet.reorder_mem σ h)
    (fun t _ u _ h => ?_) (fun u hu => ?_) (fun _ h => rotated_scalar hq h σ ha hb p)
  · simpa only [Quartet.undo_reorder] using congrArg (Quartet.reorder σ⁻¹) h
  · exact ⟨_, Quartet.reorder_mem σ⁻¹ hu,
      by simpa only [inv_inv] using Quartet.undo_reorder σ⁻¹ u⟩

theorem mixed_state (p : PairWord) {L N : Family} {l : ℕ} [Fact l.Prime] (hp : l % 4 = 1)
    (S : Finset (Option (ZMod l))) (ha : Equivariant (ZMod l) (L l))
    (hb : Equivariant (ZMod l) (N l)) :
    state S (p.mixed L N l) =
      𝔼 t ∈ orderedTriples S, (L l *ᵥ cliqueChartVec S t) ⬝ᵥ (p.restrictToChart (ZMod l) *ᵥ
        (N l *ᵥ cliqueChartVec S t)) := by
  rw [state_eq]
  simp_rw [p.mixed_dot L N hp, ← expect_div, expect_sum_comm,
    rotated_mean (card_zmod_mod_four l hp) S _ ha hb p]
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

include hq hc in
theorem tripleEmb_kernel (p : PairWord) :
    (tripleEmb ht)ᵀ * p.proj T.1 T.2.1 * tripleEmb ht = p.restrictToChart K := by
  have h : (pairEmb ht)ᵀ * p.proj T.1 T.2.1 * pairEmb ht = p.square K := by
    rw [← p.transport hq hc ht, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      pairEmb_isometry hq ht, Matrix.one_mul, Matrix.mul_assoc, pairEmb_isometry hq ht,
      Matrix.mul_one]
  rw [PairWord.restrictToChart, ← h]
  ext x y
  rfl

include hq hc in
theorem tripleEmb_dot (p : PairWord) (v w : localSet K → ℝ) :
    v ⬝ᵥ (p.restrictToChart K *ᵥ w) =
      (tripleEmb ht *ᵥ v) ⬝ᵥ (p.proj T.1 T.2.1 *ᵥ (tripleEmb ht *ᵥ w)) := by
  rw [← tripleEmb_kernel hq hc ht, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec v, ← Matrix.mulVec_transpose, transpose_transpose]

end

end Paley.Higher.ProductPairs
