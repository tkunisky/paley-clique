/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.QuarticRestoration

import Mathlib.Tactic

/-!
Replacing the distinct triple by three independent uniform anchors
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

def sampling (n : ℝ) := 3 / n * (1 + 1) + repair n

theorem sampling_limit : Tendsto sampling atTop (𝓝 0) := by
  have hn : Tendsto (fun n : ℝ => 3 / n) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  have hs : Tendsto (fun n : ℝ => 1 / Real.sqrt n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_sqrt_atTop
  have h := (hn.mul_const (1 + 1)).add ((hs.const_mul 3).add
    (((deleteSize_limit.const_mul 2).sqrt).const_mul 2))
  unfold sampling repair
  simpa using h

omit [Field K] [Fintype K] in
theorem resample (hn : 4 ≤ S.card) (f g : Option K × Option K × Option K → ℝ)
    (hf : ∀ t ∈ S ×ˢ S ×ˢ S, |f t| ≤ 1)
    (hg : ∀ t ∈ orderedTriples S, |f t - g t| ≤ repair S.card) :
    |(𝔼 t ∈ S ×ˢ S ×ˢ S, f t) - 𝔼 t ∈ orderedTriples S, g t| ≤ sampling S.card := by
  rw [sampling]
  refine (abs_sub_le _ (𝔼 t ∈ orderedTriples S, f t) _).trans
    (add_le_add (repeat_cost (by omega) _ (by norm_num) hf) ?_)
  rw [← expect_sub_distrib]
  exact abs_expect_le hg (repair_nonneg _)

def altMean (S : Finset (Option K)) :=
  𝔼 t ∈ S ×ˢ S ×ˢ S, altEdges (fullColumn S t)

def fourMean (S : Finset (Option K)) (d : Fin 3 → Fin 3 → Fin 3) :=
  𝔼 t ∈ S ×ˢ S ×ˢ S, fourEdges d (filled S t) (fullColumn S t)

include hq hc in
theorem altMean_bound (hs : S.Nonempty) : |altMean S| ≤ 1 :=
  abs_expect_le (fun _ ha => alt_bound hq hc hs ha) zero_le_one

theorem alt_sample {p : ℕ} [Fact p.Prime] (hp : p % 4 = 1)
    {S : Finset (Option (ZMod p))} (hS : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → projConfR (ZMod p) x y = 1)
    (hn : 4 ≤ S.card) :
    |altMean S - state S (fieldAlt p)| ≤ sampling S.card := by
  have hq := card_zmod_mod_four _ hp
  have hs : S.Nonempty := card_pos.mp (by omega)
  rw [alt_projective hp hS hn]
  exact resample hn _ _ (fun _ ha => alt_bound hq hS hs ha) (fun _ ht => alt_gap hq hS ht hn)

theorem four_sample {p : ℕ} [Fact p.Prime] (hp : p % 4 = 1)
    {S : Finset (Option (ZMod p))} (hS : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → projConfR (ZMod p) x y = 1)
    (hn : 4 ≤ S.card) (d : Fin 3 → Fin 3 → Fin 3) :
    |fourMean S d - state S (field4 d p)| ≤ sampling S.card := by
  have hq := card_zmod_mod_four _ hp
  have hs : S.Nonempty := card_pos.mp (by omega)
  rw [four_projective hp hS hn]
  exact resample hn _ _ (fun _ ha => four_bound hq hS hs ha d)
    (fun _ ht => four_gap hq hS ht hn d)

end

end Paley.Higher.ResidualTree
