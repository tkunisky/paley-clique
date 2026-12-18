/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.SixAxisCliqueRows
public import Paley.Higher.ProductPairSampling

import Mathlib.Tactic

/-!
The square kernel with constant and conditional row weights.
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

open Rows7To12ModelComparisonsPush TwoCopiesRowLimitBridge
open Row12DistinctTripleRepair Rows9And11And12OutlierSectorBridge

def squareTerms (u v : ℝ) : Tests :=
  (-u) • term 0 .centered + (-v) • term 1 .centered

def rowTerms (c u v : ℝ) (S : Finset (Option K)) (T : Option K × Option K × Option K) :=
  -(u + v * (𝔼 a ∈ S, pairWeight c S T a)) * squareRow S T

theorem image_centered (S : Finset (Option K)) (i j z : Option K) :
    pairImage S i j .centered z = squareRow S (i,j,z) / Real.sqrt S.card := by
  change (squarePair i j *ᵥ cliqueVec S) z = _
  rw [Matrix.mulVec, dotProduct, ← sum_subset (subset_univ S)
    (fun a _ ha => by simp [cliqueVec, ha]), squareRow, Finset.sum_div]
  exact sum_congr rfl fun a ha => by simp [cliqueVec, ha, div_eq_mul_inv]

theorem read_square (c u v : ℝ) (S : Finset (Option K)) (i j : Option K) :
    readAt (observed c S i j) (squareTerms u v) =
      𝔼 z ∈ S, rowTerms c u v S (i,j,z) := by
  rw [squareTerms, map_add, map_smul, map_smul, read_term, read_term, smul_eq_mul, smul_eq_mul]
  change -u * (cliqueVec S ⬝ᵥ pairImage S i j .centered) +
    -v * (conditionalD c S i j ⬝ᵥ pairImage S i j .centered) = _
  rw [dotProduct, dotProduct, mul_sum, mul_sum, ← sum_add_distrib,
    ← sum_subset (subset_univ S) (fun z _ hz => by simp [conditionalD_entry, cliqueVec, hz]),
    expect_eq_sum_div_card, Finset.sum_div]
  refine sum_congr rfl fun z hz => ?_
  rw [conditionalD_entry, cliqueVec, ite_eq_left hz, image_centered, rowTerms]
  have hn := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) S.card)
  simp only [div_eq_mul_inv]
  conv_rhs => rw [← hn, ← inv_pow]
  ring

theorem actual_square (c u v : ℝ) (S : Finset (Option K)) :
    actual c S (squareTerms u v) =
      𝔼 T ∈ S ×ˢ S ×ˢ S, rowTerms c u v S T := by
  simp only [actual, read_square, expect_product]

include hq hc in
theorem sum_rowTerms (c u v : ℝ) :
    (∑ T ∈ S ×ˢ S ×ˢ S, rowTerms c u v S T) =
      ∑ T ∈ orderedTriples S, rowTerms c u v S T := by
  refine (sum_subset (filter_subset _ _) fun T hT h => ?_).symm
  rw [rowTerms, off_triples hq hc hT h, mul_zero]

end

end Paley.Higher.ProductPairs
