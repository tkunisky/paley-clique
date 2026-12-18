/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.BlendPairBalance
public import Paley.Higher.BlendPayment
public import Paley.Higher.Row17GramComparison

import Mathlib.Tactic

/-!
Compare the value of the four-axis tests with the finite Gram cost.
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

def contrastValue (S : Finset (Option K)) :=
  θP * independentCubic S + jP * fourMean S (fun a _ => a) + lP * fourMean S third -
    (cliqueCp S * jP + qP) * altMean S

def loss (n b r e : ℝ) :=
  |θP| * samplingError n + |jP| * sampling n + |lP| * sampling n +
    |-(cP * jP + qP)| * sampling n + |jP| * |b - cP| +
    pairLoss n b r e

include hq hc in
theorem change_center (hs : S.Nonempty) :
    (cP - cliqueCp S) * jP * altMean S ≤ |jP| * |cliqueCp S - cP| := by
  refine (le_abs_self _).trans ?_
  rw [abs_mul, abs_mul, abs_sub_comm, mul_comm _ |jP|]
  exact mul_le_of_le_one_right (by positivity) (altMean_bound hq hc hs)

theorem finite_lower {p : ℕ} [Fact p.Prime] (hp : p % 4 = 1)
    {S : Finset (Option (ZMod p))} (hS : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → projConfR (ZMod p) x y = 1)
    (hn : 4 ≤ S.card) (hm : SmallMeans S) :
    contrastValue S + 2 * γP * idealResponse S (exteriorMeanModel S) - expense S +
      ProductPairs.exchanged cP squareConstant squareSlope S ≤
      state S (extra p) + loss S.card (cliqueCp S) (TwoCopies.scale S)
        (PairSampling.offsetD cP S) := by
  have hq := card_zmod_mod_four _ hp
  have hs : S.Nonempty := card_pos.mp (by omega)
  have h₁ := weighted_loss θP (SignedLines.sampling_bound hq hS hn)
  have h₂ := weighted_loss jP (four_sample hp hS hn (fun a _ => a))
  have h₃ := weighted_loss lP (four_sample hp hS hn third)
  have h₄ := weighted_loss (-(cP * jP + qP)) (alt_sample hp hS hn)
  have h₅ := change_center hq hS hs
  have h₆ := main_pair_lower hp hS hn hm
  simp only [contrastValue, loss, extra, plain, map_add, map_smul,
    smul_eq_mul, cubic_projective hp hS hn]
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆]

theorem loss_limit {ι : Type*} {l : Filter ι} {n b r e : ι → ℝ}
    (hn : Tendsto n l atTop) (hb : Tendsto b l (𝓝 cP))
    (hr : Tendsto r l (𝓝 cP)) (he : Tendsto e l (𝓝 0)) :
    Tendsto (fun i => loss (n i) (b i) (r i) (e i)) l (𝓝 0) := by
  have hs := sampling_limit.comp hn
  have ht := (samplingError_limit.comp hn).const_mul |θP|
  have h := ((((ht.add (hs.const_mul |jP|)).add (hs.const_mul |lP|)).add
    (hs.const_mul |-(cP * jP + qP)|)).add
    ((hb.sub_const cP).abs.const_mul |jP|)).add
    (pairLoss_limit hn hb hr he)
  simpa [loss, Function.comp_def] using h

def value (S : Finset (Option K)) :=
  vertex.energyMean S +
    (contrastValue S + 2 * γP * idealResponse S (exteriorMeanModel S) - expense S +
      ProductPairs.exchanged cP squareConstant squareSlope S)

end

end Paley.Higher.BlendTree
