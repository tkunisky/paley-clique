/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.SixAxisWeights

import Mathlib.Tactic

/-!
Exchange the third anchor and the row and keep the exact finite corrections.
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

local notation "yq" => ((1 : ℝ) / Real.sqrt (Fintype.card K : ℝ))
local notation "n" => (S.card : ℝ)

/-- Here r is the clique size divided by √q, y is 1/√q and x is the reciprocal size.
The term y³ accounts for the diagonal. -/
def squareBonus (u v r y x t m : ℝ) :=
  (1 - x) * (1 - 2*x) * (u + v * (1 - 3*x) * m) *
    ((r - 3*y) * (t^2 - 1) + y^3)

def exchanged (c u v : ℝ) (S : Finset (Option K)) :=
  𝔼 T ∈ orderedTriples S, 𝔼 a ∈ rest S T,
    squareBonus u v (TwoCopies.scale S) yq (S.card : ℝ)⁻¹ (anchorV T a) (pairShift c S T)

include hq hc ht in
theorem bonus_row (c u v : ℝ) (hn : 4 ≤ S.card) :
    (1 - n⁻¹) * (1 - 2*n⁻¹) * rowTerms c u v S T =
      𝔼 a ∈ rest S T,
        squareBonus u v (TwoCopies.scale S) yq n⁻¹ (anchorV T a) (pairShift c S T) := by
  let f (a : Option K) := anchorV T a ^ 2 - 1
  have hs := rest_nonempty ht hn
  have he : (∑ a ∈ rest S T, f a) = (n-3) * (𝔼 a ∈ rest S T, f a) := by
    have hpos : ((rest S T).card : ℝ) ≠ 0 := (Nat.cast_pos.mpr hs.card_pos).ne'
    rw [expect_eq_sum_div_card, ← show ((rest S T).card : ℝ) = n-3 by
      rw [card_rest ht, Nat.cast_sub (by omega : 3 ≤ S.card), Nat.cast_ofNat]]
    field_simp
  rw [rowTerms, pairWeight_average ht c hn, card_rest ht,
    Nat.cast_sub (by omega : 3 ≤ S.card), Nat.cast_ofNat, squareRow_eq hq hc ht, he]
  unfold squareBonus TwoCopies.scale
  rw [← mul_expect, expect_add_distrib, ← mul_expect, expect_const hs]
  have hn' : n ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  dsimp only [f]
  field_simp

include hq hc in
theorem square_exchange (c u v : ℝ) (hn : 4 ≤ S.card) :
    actual c S (squareTerms u v) = exchanged c u v S := by
  rw [actual_square, exchanged, expect_congr rfl fun _ h => (bonus_row hq hc h c u v hn).symm,
    ← mul_expect, expect_eq_sum_div_card, sum_rowTerms hq hc, card_cube_real,
    expect_eq_sum_div_card, card_orderedTriples_real (by omega : 3 ≤ S.card)]
  have hn' : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have h₁ : n - 1 ≠ 0 := by linarith
  have h₂ : n - 2 ≠ 0 := by linarith
  have h₃ : n ≠ 0 := by linarith
  field_simp

end

end Paley.Higher.ProductPairs
