/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.QuarticGramEntries
public import Paley.Higher.Row15GramCoefficients
import Mathlib.Tactic

/-!
The five-vector inequality from a positive dual matrix
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Higher.ResidualTree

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

open PairCert.Row15 Rows7To12ModelComparisonsPush

open Rows9And11And12OutlierSectorBridge

def dual5 (A M : Matrix (Fin 5) (Fin 5) ℝ) :=
  A 0 0 * M 0 0 + A 1 1 * M 1 1 + A 2 2 * M 2 2 +
    A 3 3 * M 3 3 + A 4 4 * M 4 4 +
    2 * (A 0 1 * M 1 0 + A 0 2 * M 2 0 + A 0 3 * M 3 0 +
      A 0 4 * M 4 0 + A 1 2 * M 2 1 + A 1 3 * M 3 1 +
      A 1 4 * M 4 1 + A 2 3 * M 3 2 + A 2 4 * M 4 2 +
      A 3 4 * M 4 3)

theorem dual5_eq (A M : Matrix (Fin 5) (Fin 5) ℝ) (hA : A.IsSymm) (hM : M.IsSymm) :
    dual5 A M = ∑ i, ∑ j, A i j * M i j := by
  have ha (i j : Fin 5) : A j i = A i j := congrArg (fun X => X i j) hA.eq
  have hm (i j : Fin 5) : M i j = M j i := congrArg (fun X => X j i) hM.eq
  have hs (f : Fin 5 → ℝ) : ∑ i, f i = f 0 + f 1 + f 2 + f 3 + f 4 := by
    simp [Fin.sum_univ_succ]
    ring
  simp only [hs, dual5, ha 0 1, hm 0 1, ha 0 2, hm 0 2, ha 0 3, hm 0 3,
    ha 0 4, hm 0 4, ha 1 2, hm 1 2, ha 1 3, hm 1 3,
    ha 1 4, hm 1 4, ha 2 3, hm 2 3, ha 2 4, hm 2 4,
    ha 3 4, hm 3 4]
  ring

def avgGram {ι α : Type} [Fintype α] (s : Finset ι) (x : ι → Fin 5 → α → ℝ) :=
  Matrix.of fun a b => 𝔼 i ∈ s, x i a ⬝ᵥ x i b

theorem dual5_nonneg {ι α : Type} [Fintype α] (s : Finset ι) (x : ι → Fin 5 → α → ℝ)
    {A : Matrix (Fin 5) (Fin 5) ℝ} (ha : A.PosSemidef) : 0 ≤ dual5 A (avgGram s x) := by
  have hm : (avgGram s x).IsSymm := by
    ext a b
    simp only [transpose_apply, avgGram, of_apply]
    exact expect_congr rfl fun i _ => dotProduct_comm _ _
  rw [dual5_eq _ _ (isHermitian_iff_isSymm.mp ha.isHermitian) hm]
  simp only [avgGram, of_apply, mul_expect, ← expect_sum_comm]
  refine expect_nonneg fun i _ => ?_
  simp only [dotProduct, Finset.mul_sum]
  have h (a : Fin 5) :
      (∑ b, ∑ z, A a b * (x i a z * x i b z)) = ∑ z, ∑ b, A a b * (x i a z * x i b z) :=
    sum_comm
  simp_rw [h]
  rw [sum_comm]
  refine sum_nonneg fun z _ => ?_
  have ht := ha.dotProduct_mulVec_nonneg (fun a => x i a z)
  simpa only [star_trivial, dotProduct, mulVec, Finset.mul_sum, mul_left_comm] using ht

def columns (S : Finset (Option K)) (i : Option K) :=
  ![cliqueVec S, U *ᵥ cliqueVec S, residualSign S i, U *ᵥ residualSign S i, back S i]

def gram (S : Finset (Option K)) := avgGram S (columns S)

theorem gram_nonneg (S : Finset (Option K)) : 0 ≤ dual5 N (gram S) :=
  dual5_nonneg _ _ N_posDef.posSemidef

end

end Paley.Higher.ResidualTree
