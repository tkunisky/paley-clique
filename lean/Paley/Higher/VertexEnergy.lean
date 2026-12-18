/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.VertexDefect

import Mathlib.Tactic

/-!
Evaluating the vertex energy in the finite chart
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Higher.VertexTest

open Paley.FreeProb Paley.Quartet Paley.Spectral Paley.Tree
open CliqueFrameArithmeticBridge Row12TwoCopyOperatorBridge Row12FromOpenWordBridge
open Row12AndRows911BulkMomentsPush FiveFaceCliqueBridge
open Paley.Arithmetic Row5SineDiagonalization ChartToOpenPathComparison
open Filter Topology Matrix Finset
open scoped BigOperators

noncomputable section

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
variable {S : Finset (Option K)} {T : Option K × Option K × Option K}

open Rows7To12ModelComparisonsPush Realization
open SignedLines

variable (d : VertexTest)

def energyAt (t : ℝ) (v : Fin 4 → ℝ) :=
  v ⬝ᵥ (twoCopiesG d.R (d.Q (t/2))⁻¹ - d.H) *ᵥ v

theorem slot_diagonal (hq : Fintype.card K % 4 = 1) (i j : Fin 4) :
    (Rows7To12ModelComparisonsPush.extend (d.energy i j)).diag K =
      diagonal (fun x : localSet K =>
        (twoCopiesG d.R (d.Q (vertexV K x / 2))⁻¹ - d.H) i j) := by
  refine congrArg diagonal (funext fun x => ?_)
  change d.energy i j (clip (vertexV K x)) = _
  rw [clip_eq (vertex_box hq x)]
  exact congrArg (fun M => M i j) (d.energy_eval ⟨vertexV K x, vertex_box hq x⟩)

def priceAt (K : Type) [Field K] [Fintype K] [DecidableEq K] (x : localSet K) :=
  twoCopiesG d.R (d.Q (vertexV K x / 2))⁻¹ - d.H

theorem run_slot (hq : Fintype.card K % 4 = 1) (i j : Fin 4) :
    run K 1 (d.slots i j) = (frameCol K d.shift i)ᵀ *
      diagonal (fun x => d.priceAt K x i j) * frameCol K d.shift j := by
  have he (a : Fin 4) : (frameCol K d.shift a)ᵀ = frameColT K d.shift a := by
    fin_cases a <;> simp [frameCol, frameColT, transpose_mul, (localX_isSymm hq).eq, diagF]
  rw [he]
  fin_cases i <;> fin_cases j <;>
    simp [slots, run, Weight.diag_mul, d.weight_diag, d.slot_diagonal hq, priceAt,
      liftCol, frameColT, frameCol, Matrix.mul_assoc, coord]

def packed (S : Finset (Option K)) (T : Option K × Option K × Option K) :=
  stackVec (localX K) (chartPair d.shift S T)

theorem packed_eq (S : Finset (Option K)) (T : Option K × Option K × Option K)
    (x : localSet K) (i : Fin 4) :
    d.packed S T x i = (frameCol K d.shift i *ᵥ cliqueChartVec S T) x := by
  fin_cases i <;>
    simp [packed, stackVec, chartPair, twoCopiesRow, frameCol, ← mulVec_mulVec]

theorem slot_dot (hq : Fintype.card K % 4 = 1) (S : Finset (Option K))
    (T : Option K × Option K × Option K) (i j : Fin 4) :
    cliqueChartVec S T ⬝ᵥ run K 1 (d.slots i j) *ᵥ cliqueChartVec S T =
      ∑ x, d.packed S T x i * (d.priceAt K x i j * d.packed S T x j) := by
  rw [d.run_slot hq, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_transpose_mulVec,
    dotProduct_comm]
  simp only [d.packed_eq, dotProduct, mulVec_diagonal]

def energyRow (S : Finset (Option K)) (T : Option K × Option K × Option K) :=
  ∑ x, d.energyAt (vertexV K x) (d.packed S T x)

def energyMean (S : Finset (Option K)) :=
  𝔼 T ∈ orderedTriples S, d.energyRow S T

theorem slots_form (hq : Fintype.card K % 4 = 1) (S : Finset (Option K))
    (T : Option K × Option K × Option K) :
    cliqueChartVec S T ⬝ᵥ (∑ i, ∑ j, run K 1 (d.slots i j)) *ᵥ cliqueChartVec S T =
      d.energyRow S T := by
  simp only [Matrix.sum_mulVec, dotProduct_sum, d.slot_dot hq]
  simp only [energyRow, energyAt,
    dotProduct, mulVec, Finset.mul_sum]
  rw [← sum_triple (fun x i j => d.packed S T x i * (d.priceAt K x i j * d.packed S T x j))]
  rfl

theorem state_combo (hq : Fintype.card K % 4 = 1) (S : Finset (Option K)) :
    state S (Row12AndRows911BulkMomentsPush.combo K 1 d.terms) =
      state S (d.correctionMatrix K) + d.energyMean S := by
  rw [Row12AndRows911BulkMomentsPush.combo, Fintype.sum_sum_type, map_add]
  simp only [Fintype.sum_prod_type, d.correction_terms, correctionMatrix]
  congr 1
  simp only [terms, one_smul, state_eq, d.slots_form hq, energyMean]

end

end Paley.Higher.VertexTest
