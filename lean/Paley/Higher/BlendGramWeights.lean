/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.BlendGramComparison
public import Paley.Higher.PairGramWeights

import Mathlib.Tactic

/-!
Apply the ten multipliers to the finite Gram objective.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Higher.BlendTree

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
open PairCert.Blend WideCert.Blend
open ResidualTree Row5FiniteFieldChart

def multipliers : PairGram.Weights where
  mass := BlendDual.mass
  mean := BlendDual.mean
  variation := BlendDual.variation
  plus := BlendDual.plus
  minus := BlendDual.minus
  odd := BlendDual.odd
  twist := BlendDual.twist
  remainder := BlendDual.remainder
  extended := BlendDual.extended
  moment := BlendDual.moment
  prizes i := (BlendDual.prizes i : ℝ)
  mean_posDef := BlendDual.mean_posDef
  variation_posDef := BlendDual.variation_posDef
  plus_posDef := BlendDual.plus_posDef
  minus_posDef := BlendDual.minus_posDef
  odd_posDef := BlendDual.odd_posDef
  twist_posDef := BlendDual.twist_posDef
  remainder_posDef := BlendDual.remainder_posDef
  extended_posDef := BlendDual.extended_posDef
  moment_posDef := BlendDual.moment_posDef
  prizes_pos i := by exact_mod_cast BlendDual.prizes_pos i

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

end Paley.Higher.BlendTree
