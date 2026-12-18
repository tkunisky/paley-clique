/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.SignedResidualAverage
public import Paley.Higher.Row15JointUpper
import Mathlib.Tactic

/-!
The lower estimate for the actual chart expression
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

def loss (n b : ℝ) :=
  |θ15| * samplingError n + |j15| * sampling n + |l15| * sampling n +
    |-(c15 * j15 + q15)| * sampling n + |j15| * |b - c15| +
    2 * γ15 * PairExpr.signed.responseError c15 n b

theorem weighted_loss {a b r : ℝ} (t : ℝ) (h : |a - b| ≤ r) :
    t * a - t * b ≤ |t| * r := by
  rw [← mul_sub]
  exact (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left h (abs_nonneg _))

include hq hc in
theorem change_center (hs : S.Nonempty) :
    (c15 - cliqueCp S) * j15 * altMean S ≤ |j15| * |cliqueCp S - c15| := by
  refine (le_abs_self _).trans ?_
  rw [abs_mul, abs_mul, abs_sub_comm, mul_comm _ |j15|]
  exact mul_le_of_le_one_right (by positivity) (altMean_bound hq hc hs)

theorem finite_lower {p : ℕ} [Fact p.Prime] (hp : p % 4 = 1)
    {S : Finset (Option (ZMod p))} (hS : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → projConfR (ZMod p) x y = 1)
    (hn : 4 ≤ S.card) :
    lower (cliqueCp S) (fourthBias S) (exteriorMeanModel S) ≤
      state S (extra p) + loss S.card (cliqueCp S) := by
  have hq := card_zmod_mod_four _ hp
  have hs : S.Nonempty := card_pos.mp (by omega)
  have ha : |c15| ≤ 1 := by norm_num [c15, centerC]
  have hg : 0 ≤ 2 * γ15 := by norm_num [γ15, shiftG]
  have h₁ := weighted_loss θ15 (sampling_bound hq hS hn)
  have h₂ := weighted_loss j15 (four_sample hp hS hn (fun a _ => a))
  have h₃ := weighted_loss l15 (four_sample hp hS hn third)
  have h₄ := weighted_loss (-(c15 * j15 + q15)) (alt_sample hp hS hn)
  have h₅ := change_center hq hS hs
  have h₆ := mul_le_mul_of_nonneg_left (signed_lower hq hS (by omega)) hg
  have h₇ := mul_le_mul_of_nonneg_left (abs_le.mp
    (PairExpr.response_bound hp hS hn ha .signed)).1 hg
  refine (dual_lower hq hS hs _).trans ?_
  simp only [independentContrast, loss, extra, contrastField, map_add, map_smul,
    smul_eq_mul, cubic_projective hp hS hn]
  linarith only [h₁,h₂,h₃,h₄,h₅,h₆,h₇]

theorem loss_limit {ι : Type*} {l : Filter ι} {n b : ι → ℝ}
    (hn : Tendsto n l atTop) (hb : Tendsto b l (𝓝 c15)) :
    Tendsto (fun i => loss (n i) (b i)) l (𝓝 0) := by
  have hs := sampling_limit.comp hn
  have ht := (samplingError_limit.comp hn).const_mul |θ15|
  have h := ((((ht.add (hs.const_mul |j15|)).add (hs.const_mul |l15|)).add
    (hs.const_mul |-(c15 * j15 + q15)|)).add
    ((hb.sub_const c15).abs.const_mul |j15|)).add
    ((PairExpr.responseError_limit hn hb .signed).const_mul (2 * γ15))
  simpa [loss, Function.comp_def] using h

end

end Paley.Higher.ResidualTree
