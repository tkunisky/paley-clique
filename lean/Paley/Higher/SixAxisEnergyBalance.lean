/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.SixAxisEnergyMargin

import Mathlib.Tactic

/-!
Balance the two parts of the energy with the additional payment on the clique.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Higher.EnergyPlan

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

local notation "n" => (S.card : ℝ)
local notation "yq" => ((1 : ℝ) / Real.sqrt (Fintype.card K : ℝ))

open SignedLines

variable (P : EnergyPlan)

open ProductPairs (exchanged squareBonus)

variable (u v : ℝ)

def BlendStable (S : Finset (Option K)) (ε : ℝ) : Prop :=
  ∀ t ∈ Set.Icc (-2 : ℝ) 2, ∀ m ∈ Set.Icc (-3 : ℝ) 3,
    ε ≤ P.blendGap u v (TwoCopies.scale S) yq (S.card : ℝ)⁻¹ t m

include hq hc ht in
theorem blend_lower (hn : 4 ≤ S.card) (h : HasseRest S T) {ε : ℝ} (he : P.BlendStable u v S ε) :
    ε ≤ P.innerEnergy S T + (P.innerPay (markMean S T) ((markMean S T) ^ 2) (restSquare S T) -
      P.ma * (P.restShift S T)^2) +
        𝔼 a ∈ rest S T, squareBonus u v (TwoCopies.scale S) yq n⁻¹
          (anchorV T a) (P.restShift S T) := by
  have hs := rest_nonempty ht hn
  have h0 := expect_le_expect (s := rest S T)
    (fun a ha => he _ (abs_le.mp (h a ha)) _ (P.rest_bound h))
  simp only [blendGap] at h0
  rw [expect_const hs, expect_add_distrib,
    P.expect_balance hs (anchorV T) (m := P.restShift S T) rfl,
    P.mean_correct hq hc ht, ← P.inner_energy_formula hq hc ht hn] at h0
  exact h0

include hq hc in
theorem blend_average (hn : 4 ≤ S.card) (hv : ∀ t ∈ orderedTriples S, HasseRest S t)
    {ε : ℝ} (he : P.BlendStable u v S ε) :
    ε ≤ P.innerMean S + (P.innerPay (dUnique S) (jUnique S) (quartetMeanSq S) -
      P.ma * pairJ P.c S) + exchanged P.c u v S := by
  have hs := anchors_ne (S := S) (by omega)
  have h := expect_le_expect (s := orderedTriples S) fun t ht => by
    have hm : P.restShift S t = pairShift P.c S t := by
      simp only [restShift, VertexTest.shift, expect_sub_distrib,
        expect_const (rest_nonempty ht hn), pairShift]
    have hb := P.blend_lower hq hc ht u v hn (hv t ht) he
    rw [hm] at hb
    exact hb
  rw [expect_const hs, expect_add_distrib, expect_add_distrib, expect_sub_distrib,
    P.expect_pay hs, q_unique, ← mul_expect] at h
  exact h

theorem blend_balance (h : Regular S) {ε : ℝ} (he : P.BlendStable u v S ε) :
    ε ≤ P.net S + P.adjustment S + exchanged P.c u v S := by
  have hrow := expect_congr (s := orderedTriples S) rfl (fun _ ht =>
    P.row_split h.modfour h.clique ht h.size)
  rw [expect_add_distrib] at hrow
  rw [net, VertexTest.energyMean, hrow, adjustment, surplus]
  have hi := P.blend_average h.modfour h.clique u v h.size h.face he
  have ho := P.outer_lower h
  unfold innerMean at hi
  unfold outerMean at ho
  linarith only [hi, ho]

end

end Paley.Higher.EnergyPlan
