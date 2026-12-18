/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.Row15FiniteLower

import Mathlib.Tactic

/-!
The signed residual comparison excludes the target density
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

theorem bounded (ho : Rows6To23.OpenWordCancellationStmt) (seq : PrimeCliqueSeq)
    (hp : Tendsto seq.p atTop atTop)
    (hr : Tendsto (fun i => ((seq.S i).card : ℝ) / Real.sqrt (seq.p i : ℝ)) atTop (𝓝 c15)) :
    plan.BoundedAbove seq := by
  have : ∀ k, Fact (seq.p k).Prime := seq.prime
  have h := joint_upper ho seq hp hr
  have hd := loss_limit (tendsto_natCast_atTop_atTop.comp seq.card_tendsto)
    (vertex.cp_limit seq hp hr)
  intro ε hε
  filter_upwards [h _ (half_pos hε), hd.eventually (ge_mem_nhds (half_pos hε))] with k hk he
  have hq := card_zmod_mod_four _ (seq.mod_four k)
  have hn : 4 ≤ (seq.S k).card := le_trans (by decide) (seq.card_ge_five k)
  have hs := card_pos.mp (show 0 < (seq.S k).card by omega)
  have hl := finite_lower (seq.mod_four k) (seq.clique k) hn
  simp only [VertexTest.withExtra, testValue] at hk
  simp only [Function.comp_apply] at he
  change plan.net (seq.S k) ≤ ε
  rw [net_eq hq (seq.clique k) hs]
  linarith only [hk, he, hl]

theorem row15_of_openWord (ho : Rows6To23.OpenWordCancellationStmt) :
    paleyCliqueConst < ((6055 / 10000 : ℝ) : EReal) := by
  have h := plan.strict plan_inside (bounded ho)
  change paleyCliqueConst < (c15 : EReal) at h
  rw [show c15 = 6055 / 10000 by norm_num [c15, centerC]] at h
  exact h

end

end Paley.Higher.ResidualTree
