/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.ExchangeMomentBounds

import Mathlib.Tactic

/-!
A general family of positive multipliers for the ten Gram matrices.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Higher.PairGram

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
open ResidualTree Row5FiniteFieldChart

structure Weights where
  mass : Square 8
  mean : Square 4
  variation : Square 3
  plus : Square 3
  minus : Square 2
  odd : Square 3
  twist : Square 3
  remainder : Square 3
  extended : Square 5
  moment : Square 2
  prizes : Fin 5 → ℝ
  mean_posDef : mean.PosDef
  variation_posDef : variation.PosDef
  plus_posDef : plus.PosDef
  minus_posDef : minus.PosDef
  odd_posDef : odd.PosDef
  twist_posDef : twist.PosDef
  remainder_posDef : remainder.PosDef
  extended_posDef : extended.PosDef
  moment_posDef : moment.PosDef
  prizes_pos : ∀ a, 0 < prizes a

namespace Weights
variable (w : Weights) (p : Data) (b r : ℝ)

def credit (i : Fin 5) := w.prizes i * p.cash r i

def prize := w.credit p r 0 + w.credit p r 1 + w.credit p r 2 + w.credit p r 3 + w.credit p r 4

def weighted := pairTrace w.mass (p.mass b r) +
    pairTrace w.mean (p.mean b r) +
    pairTrace w.variation (p.variation b r) +
    pairTrace w.plus (p.plus b r) +
    pairTrace w.minus (p.minus b r) +
    pairTrace w.odd (p.odd b r) +
    pairTrace w.twist (p.twist b r) +
    pairTrace w.remainder (p.rest b r) +
    pairTrace w.extended (p.enlarged b r) +
    pairTrace w.moment (p.moment r) + w.prize p r

def expense (S : Finset (Option K)) :=
  𝔼 i ∈ S, 𝔼 j ∈ S, WideCert.form w.mass (targets S i j)

def tailFee := w.prizes 4

theorem tailFee_pos : 0 < w.tailFee := w.prizes_pos 4

local notation "pS" => observedData S
local notation "cp" => cliqueCp S
local notation "rS" => TwoCopies.scale S

include hq hc

theorem expense_eq (hs : S.Nonempty) :
    w.expense S = pairTrace w.mass ((packedGram S).submatrix select select) := by
  simp only [expense, WideCert.form, targets_eq, expect_sum_comm, ← mul_expect, pairTrace,
    packedGram_eq hq hc hs, submatrix_apply]

theorem observed_mass (hs : S.Nonempty) :
    pairTrace w.mass ((pS).mass cp rS) = w.expense S := by
  rw [Data.mass, Data.combined, Data.cross, observed_E hq hc hs, observed_T hq hc hs,
    observed_D hq hc hs, w.expense_eq hq hc hs]
  rfl

theorem observed_matrices (hs : S.Nonempty) :
    w.expense S + w.prize pS rS ≤ w.weighted pS cp rS := by
  rw [weighted, w.observed_mass hq hc hs, Data.mean, Data.variation, Data.plus, Data.minus,
    Data.odd, Data.twist, Data.rest, Data.enlarged, observed_extended hq hc hs,
    observed_A hq hc hs, observed_D hq hc hs, observed_T hq hc hs, observed_Q hq hc hs]
  refine add_le_add_left ?_ _
  refine le_add_of_le_of_nonneg ?_ ((observed_moment hq hc hs).full w.moment_posDef)
  refine le_add_of_le_of_nonneg ?_ ((positive_bigger hq S).pay w.extended_posDef _)
  refine le_add_of_le_of_nonneg ?_ ((positive_AL hq hs).pay w.remainder_posDef _)
  refine le_add_of_le_of_nonneg ?_ ((positive_L S).pay w.twist_posDef _)
  refine le_add_of_le_of_nonneg ?_ ((positive_odd hq hs).pay w.odd_posDef _)
  refine le_add_of_le_of_nonneg ?_ ((positive_minus hq hs).pay w.minus_posDef _)
  refine le_add_of_le_of_nonneg ?_ ((positive_plus hq hs).pay w.plus_posDef _)
  refine le_add_of_le_of_nonneg ?_ ((positive_AD hq hs).pay w.variation_posDef _)
  exact le_add_of_nonneg_right ((positive_D S).pay w.mean_posDef _)

theorem prize_lower (hs : S.Nonempty) :
    w.tailFee * (fourthBias S / 2 - rr S) ≤ w.prize (observedData S) (TwoCopies.scale S) := by
  have hn (a : Fin 5) : 0 ≤ (w.prizes a : ℝ) := by
    exact (w.prizes_pos a).le
  have h₀ := mul_nonneg (hn 0) (square_difference hs)
  have h₁ := mul_nonneg (hn 1) (second_ge hs)
  have h₂ := mul_nonneg (hn 2) (sub_nonneg.mpr (H₆_ge hq hc hs))
  have h₃ := mul_nonneg (hn 3) (sub_nonneg.mpr (H₆_le hq hc hs))
  exact le_add_of_nonneg_left (add_nonneg (add_nonneg (add_nonneg h₀ h₁) h₂) h₃)

theorem expense_le (hs : S.Nonempty) :
    w.expense S + w.tailFee * (fourthBias S / 2 - rr S) ≤
      w.weighted (observedData S) (cliqueCp S) (TwoCopies.scale S) :=
  (add_le_add_right (w.prize_lower hq hc hs) _).trans (w.observed_matrices hq hc hs)

end Weights

end

end Paley.Higher.PairGram
