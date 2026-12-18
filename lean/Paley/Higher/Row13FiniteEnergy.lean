/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.Row13FiniteDefect

import Mathlib.Tactic

/-!
Recovering the pointwise energies in the finite chart

Each of the sixteen coefficient functions acts on two frame columns.
After summing the entries the result is the certified energy at each vertex.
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

open Rows7To12ModelComparisonsPush Realization

theorem slot_diagonal (hq : Fintype.card K % 4 = 1) (i j : Fin 4) :
    (Rows7To12ModelComparisonsPush.extend (energy i j)).diag K =
      diagonal (fun x : localSet K =>
        (twoCopiesG row13R (row13V (vertexV K x / 2))⁻¹ - row13H) i j) := by
  refine congrArg diagonal (funext fun x => ?_)
  change energy i j (clip (vertexV K x)) = _
  rw [clip_eq (vertex_box hq x)]
  exact congrArg (fun M => M i j) (energy_eval ⟨vertexV K x, vertex_box hq x⟩)

def priceAt (K : Type) [Field K] [Fintype K] [DecidableEq K] (x : localSet K) :=
  twoCopiesG row13R (row13V (vertexV K x / 2))⁻¹ - row13H

theorem run_slot (hq : Fintype.card K % 4 = 1) (i j : Fin 4) :
    run K 1 (slots i j) = (frameCol K shift i)ᵀ *
      diagonal (fun x => priceAt K x i j) * frameCol K shift j := by
  have he (a : Fin 4) : (frameCol K shift a)ᵀ = frameColT K shift a := by
    fin_cases a <;> simp [frameCol, frameColT, transpose_mul, (localX_isSymm hq).eq, diagF]
  rw [he]
  fin_cases i <;> fin_cases j <;>
    simp [slots, run, Weight.diag_mul, weight_diag, slot_diagonal hq, priceAt,
      liftCol, frameColT, frameCol, Matrix.mul_assoc, coord]

def packed (S : Finset (Option K)) (T : Option K × Option K × Option K) :=
  stackVec (localX K) (chartPair shift S T)

theorem packed_eq (S : Finset (Option K)) (T : Option K × Option K × Option K)
    (x : localSet K) (i : Fin 4) :
    packed S T x i = (frameCol K shift i *ᵥ cliqueChartVec S T) x := by
  fin_cases i <;>
    simp [packed, stackVec, chartPair, twoCopiesRow, frameCol, ← mulVec_mulVec]

theorem slot_dot (hq : Fintype.card K % 4 = 1) (S : Finset (Option K))
    (T : Option K × Option K × Option K) (i j : Fin 4) :
    cliqueChartVec S T ⬝ᵥ run K 1 (slots i j) *ᵥ cliqueChartVec S T =
      ∑ x, packed S T x i * (priceAt K x i j * packed S T x j) := by
  rw [run_slot hq, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_transpose_mulVec,
    dotProduct_comm]
  simp only [packed_eq, dotProduct, mulVec_diagonal]

def energyRow (S : Finset (Option K)) (T : Option K × Option K × Option K) :=
  ∑ x, row13Energy (vertexV K x) (packed S T x)

def energyMean (S : Finset (Option K)) :=
  𝔼 T ∈ orderedTriples S, energyRow S T

theorem slots_form (hq : Fintype.card K % 4 = 1) (S : Finset (Option K))
    (T : Option K × Option K × Option K) :
    cliqueChartVec S T ⬝ᵥ (∑ i, ∑ j, run K 1 (slots i j)) *ᵥ cliqueChartVec S T =
      energyRow S T := by
  simp only [Matrix.sum_mulVec, dotProduct_sum, slot_dot hq]
  simp only [energyRow, row13Energy,
    dotProduct, mulVec, Finset.mul_sum]
  rw [← sum_triple (fun x i j => packed S T x i * (priceAt K x i j * packed S T x j))]
  rfl

theorem state_combo (hq : Fintype.card K % 4 = 1) (S : Finset (Option K)) :
    state S (Row12AndRows911BulkMomentsPush.combo K 1 terms) =
      state S (correctionMatrix K) + energyMean S := by
  rw [Row12AndRows911BulkMomentsPush.combo, Fintype.sum_sum_type, map_add]
  simp only [Fintype.sum_prod_type, correction_terms, correctionMatrix]
  congr 1
  simp only [terms, one_smul, state_eq, slots_form hq, energyMean]

def energyAndCubic (seq : PrimeCliqueSeq) (k : ℕ) :=
  have : Fact (seq.p k).Prime := seq.prime k
  energyMean (seq.S k) + row13Theta * testValue seq fieldCubic k

theorem energy_upper (ho : Rows6To23.OpenWordCancellationStmt) (seq : PrimeCliqueSeq)
    {c : ℝ} (hc : 0 < c) (hp : Tendsto seq.p atTop atTop)
    (hr : Tendsto (fun k => ((seq.S k).card : ℝ) / Real.sqrt (seq.p k : ℝ)) atTop (𝓝 c)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, energyAndCubic seq k ≤ ε := by
  have : ∀ k, Fact (seq.p k).Prime := seq.prime
  have h := row13_upper ho seq hc hp hr
  have hd := (errorSize_limit.comp (tendsto_natCast_atTop_atTop.comp hp)).const_mul correctionFactor
  rw [mul_zero] at hd
  intro ε hε
  filter_upwards [h _ (half_pos hε), hd.eventually (ge_mem_nhds (half_pos hε))] with k hk he
  have hq := card_zmod_mod_four _ (seq.mod_four k)
  have herr := state_correction hq (seq.clique k) (seq.card_ge_five k)
  rw [ZMod.card] at herr
  simp only [testValue, row13Field, map_add, map_smul, smul_eq_mul, state_combo hq,
    zero_add] at hk
  simp only [Function.comp_apply] at he
  simp only [energyAndCubic, testValue]
  linarith only [herr, hk, he]

end

end Paley.Higher.SignedLines
