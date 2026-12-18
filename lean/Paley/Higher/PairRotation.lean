/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.PairModelLines
import all Paley.Quartet.PairChartMixed
import Mathlib.Tactic

/-!
Rotate the three anchors inside a mixed clique average.

The inputs may involve both adjacency and vertex weights. Only the pair
kernel is rotated. In particular the other factors can be evaluated in
the original coordinates.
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

def Equivariant (K : Type) [Field K] [Fintype K] [DecidableEq K] (A : ChartMat K) :=
  ∀ σ : Marks, permMat K σ * A = A * permMat K σ

theorem equivariant_one (K : Type) [Field K] [Fintype K] [DecidableEq K] :
    Equivariant K 1 := by intro σ; simp

include hq in
theorem equivariant_center (c : ℝ) : Equivariant K (centerV K c) := by
  intro σ
  rw [centerV, Matrix.mul_add, Matrix.add_mul, commute_permMat_opV hq, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.one_mul, Matrix.mul_one]

include hq in
theorem equivariant_x : Equivariant K (localX K) := commute_permMat_localX hq

variable {A B : ChartMat K}

include ht in
private theorem rotated_input (σ : Marks) (ha : Equivariant K A) (x : localSet K) :
    (A *ᵥ cliqueChartVec S (Quartet.reorder σ T)) (permLocal hq σ x) =
      (A *ᵥ cliqueChartVec S T) x := by
  rw [Quartet.reorder_vec hq σ ht, Matrix.mulVec_mulVec, ← ha, ← Matrix.mulVec_mulVec,
    Quartet.perm_vec hq]

include ht in
private theorem rotated_scalar (σ : Marks) (ha : Equivariant K A) (hb : Equivariant K B)
    (p : PairExpr) :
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
    (ha : Equivariant K A) (hb : Equivariant K B) (p : PairExpr) :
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

theorem mixed_state (p : PairExpr) {L N : Family} {l : ℕ} [Fact l.Prime] (hp : l % 4 = 1)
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

end

end Paley.Higher.SignedLines
