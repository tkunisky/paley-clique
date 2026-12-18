/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.ProductGramComparison
public import Paley.Higher.PairGramWeights

import Mathlib.Tactic

/-!
Apply the ten multipliers to the finite Gram objective.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Higher.ProductTree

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

open Rows7To12ModelComparisonsPush Rows9And11And12OutlierSectorBridge
open ExchangeTree
open PairCert.Product WideCert.Product
open ResidualTree Row5FiniteFieldChart

def multipliers : PairGram.Weights where
  mass := ProductDual.mass
  mean := ProductDual.mean
  variation := ProductDual.variation
  plus := ProductDual.plus
  minus := ProductDual.minus
  odd := ProductDual.odd
  twist := ProductDual.twist
  remainder := ProductDual.remainder
  extended := ProductDual.extended
  moment := ProductDual.moment
  prizes i := (ProductDual.prizes i : ℝ)
  mean_posDef := ProductDual.mean_posDef
  variation_posDef := ProductDual.variation_posDef
  plus_posDef := ProductDual.plus_posDef
  minus_posDef := ProductDual.minus_posDef
  odd_posDef := ProductDual.odd_posDef
  twist_posDef := ProductDual.twist_posDef
  remainder_posDef := ProductDual.remainder_posDef
  extended_posDef := ProductDual.extended_posDef
  moment_posDef := ProductDual.moment_posDef
  prizes_pos i := by exact_mod_cast ProductDual.prizes_pos i

def tailFee := multipliers.tailFee

theorem tailFee_pos : 0 < tailFee := multipliers.tailFee_pos

include hq hc in
theorem expense_le (hs : S.Nonempty) :
    expense S + tailFee * (fourthBias S / 2 - rr S) ≤
      multipliers.weighted (observedData S) (cliqueCp S) (TwoCopies.scale S) :=
  multipliers.expense_le hq hc hs

def gramTarget (p : Data) := (chargeA : ℝ) + (chargeB : ℝ) * p.H + (chargeC : ℝ) * p.M3 +
  (chargeZ : ℝ) * p.Z - qP * p.R + jP * p.J + lP * p.L -
  αP * cP * p.M2 + (αP + totalP / 4) * cP * p.H6

end

end Paley.Higher.ProductTree
