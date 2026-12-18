/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.ExchangeRemainderRow

import Mathlib.Tactic

/-!
Adjoining the weighted residual to the five projected paths
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Higher.ExchangeTree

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

open TwoCopiesRowLimitBridge Row12DistinctTripleRepair

local notation "yq" => ((1 : ℝ) / Real.sqrt (Fintype.card K : ℝ))

open SignedLines

open PairCert.Row17 Rows7To12ModelComparisonsPush

open Rows9And11And12OutlierSectorBridge

open WideCert.Row17

open ResidualTree
open Row5FiniteFieldChart

variable {i j k : Option K}
variable (hi : i ∈ S) (hj : j ∈ S) (hk : k ∈ S)

local notation "n" => (S.card : ℝ)
local notation "bS" => cliqueVec S
local notation "ws" => (U *ᵥ cliqueVec S)

def attachRow {m : ℕ} (d : ℝ) (q : Fin m → ℝ) (B : Matrix (Fin m) (Fin m) ℝ) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  Matrix.of (Fin.cons (Fin.cons d q) (fun a => Fin.cons (q a) (B a)))

def rr (S : Finset (Option K)) :=
  𝔼 i ∈ S, 𝔼 j ∈ S, remainder S i j ⬝ᵥ remainder S i j

def tailColumns (S : Finset (Option K)) (i j : Option K) : Fin 6 → Option K → ℝ :=
  Fin.cons (remainder S i j) (project S i j)

def bigger (S : Finset (Option K)) :=
  attachRow (rr S) (crossRow (cliqueCp S) (Tex S) (Dex S)) (Eex S)

def together (S : Finset (Option K)) :=
  attachRow (rr S) (crossRow (cliqueCp S) (Tex S) (Dex S)) (Eex S +
    inGram (cliqueCp S) (TwoCopies.scale S) (fourthBias S) ((M₂ S + M₁ S) / 2))

theorem along_remainder (S : Finset (Option K)) (i j : Option K) (v : Option K → ℝ) :
    along Sᶜ v (remainder S i j) = v ⬝ᵥ remainder S i j :=
  sum_subset (subset_univ Sᶜ) fun z _ hz => by
    rw [inside_remainder _ _ (not_not.mp (mt mem_compl.mpr hz)), mul_zero]

include hq in
theorem bigger_eq (S : Finset (Option K)) :
    bigger S = pairGram S Sᶜ (tailColumns S) := by
  ext a d
  cases a using Fin.cases <;> cases d using Fin.cases <;>
    simp only [bigger, attachRow, of_apply, Fin.cons_zero, Fin.cons_succ, pairGram,
      tailColumns, along_remainder, rr, cross_row hq]
  · refine Eq.trans (cross_row hq S _).symm ?_
    refine expect_congr rfl fun i _ => expect_congr rfl fun j _ => ?_
    rw [along_comm, along_remainder]
  · rfl

include hq in
theorem positive_bigger (S : Finset (Option K)) : Positive (bigger S) := by
  rw [bigger_eq hq]
  exact pos_pairGram _ _ _

include hq hc in
theorem project_gram (hs : S.Nonempty) (a d : Fin 5) :
    (𝔼 i ∈ S, 𝔼 j ∈ S, project S i j a ⬝ᵥ project S i j d) =
      Eex S a d +
        inGram (cliqueCp S) (TwoCopies.scale S) (fourthBias S) ((M₂ S + M₁ S) / 2) a d := by
  simp only [along_split S, expect_add_distrib, along_project hq hc hs]
  exact add_comm _ _

include hq hc in
theorem together_eq (hs : S.Nonempty) (a d : Fin 6) :
    (𝔼 i ∈ S, 𝔼 j ∈ S, tailColumns S i j a ⬝ᵥ tailColumns S i j d) = together S a d := by
  cases a using Fin.cases <;> cases d using Fin.cases <;>
    simp only [together, attachRow, of_apply, Fin.cons_zero, Fin.cons_succ, Matrix.add_apply,
      tailColumns, rr, cross_row hq, project_gram hq hc hs]
  simp only [dotProduct_comm (remainder S _ _), cross_row hq]

def tag (b r H m : ℝ) (a : Fin 5) := H / r * base b a + r * m * delta a

def packedColumns (S : Finset (Option K)) (i j : Option K) : Fin 7 → Option K → ℝ :=
  Fin.cons (bMean S i j) (tailColumns S i j)

def packedGram (S : Finset (Option K)) :=
  attachRow (TwoCopies.second S)
    (Fin.cons 0 (tag (cliqueCp S) (TwoCopies.scale S) (fourthBias S) (M₂ S))) (together S)

include hq hc in
theorem first_tail (hs : S.Nonempty) (a : Fin 6) :
    (𝔼 i ∈ S, 𝔼 j ∈ S, bMean S i j ⬝ᵥ tailColumns S i j a) =
      Fin.cons (α := fun _ : Fin 6 => ℝ) 0
        (tag (cliqueCp S) (TwoCopies.scale S) (fourthBias S) (M₂ S)) a := by
  cases a using Fin.cases <;>
    simp only [tailColumns, Fin.cons_zero, Fin.cons_succ, bMean_remainder hs, expect_const hs,
      bMean_project hq hc hs, tag]

include hq hc in
theorem packedGram_eq (hs : S.Nonempty) (a d : Fin 7) :
    (𝔼 i ∈ S, 𝔼 j ∈ S, packedColumns S i j a ⬝ᵥ packedColumns S i j d) = packedGram S a d := by
  cases a using Fin.cases <;> cases d using Fin.cases <;>
    simp only [packedColumns, packedGram, attachRow, of_apply, Fin.cons_zero, Fin.cons_succ,
      bMean_self hs, first_tail hq hc hs, together_eq hq hc hs]
  simp only [dotProduct_comm (tailColumns S _ _ _), first_tail hq hc hs]

def select : Fin 8 → Fin 7 := ![0,4,2,3,4,5,6,1]

theorem targets_eq (S : Finset (Option K)) (i j : Option K) (a : Fin 8) :
    targets S i j a = packedColumns S i j (select a) := by fin_cases a <;> rfl

include hq hc in
theorem expense_eq (hs : S.Nonempty) :
    expense S = pairTrace ExchangeDual.mass ((packedGram S).submatrix select select) := by
  simp only [expense, WideCert.form, targets_eq, expect_sum_comm, ← mul_expect, pairTrace,
    packedGram_eq hq hc hs, submatrix_apply]

end

end Paley.Higher.ExchangeTree
