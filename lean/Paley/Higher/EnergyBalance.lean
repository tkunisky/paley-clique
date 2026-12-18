/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.EnergyExteriorColumns

import Mathlib.Tactic

/-!
Combining the interior gap with the exterior restoration bound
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

theorem payment_expand (S : Finset (Option K)) :
    cleanOuterRows S P.outerPay =
      P.a * TwoCopies.outerRows S (fun _ w _ => w ^ 2) +
      P.β * TwoCopies.outerRows S (fun s w _ => s * w ^ 2) +
      2 * P.x * cleanOuterRows S (fun _ w w' => w * w') := by
  rw [← cleanOuterRows_mass, ← cleanOuterRows_cubic]
  have he (s a b : ℝ) :
      P.outerPay s a b = P.a * a^2 + P.β * (s * a^2) + 2 * P.x * (a * b) := by
    unfold outerPay vertexPrice
    ring
  simp only [cleanOuterRows, TwoCopies.marks, he, sum_add_distrib, ← mul_sum,
    expect_add_distrib, ← mul_expect]

def outerFloor (b r d j w : ℝ) :=
  P.a * ((1 - b^2 + 3*r*d)/4) + P.β * w +
  2 * P.x * ((1-b^2)*d/4 + 3*r*j/4)

def repairCost (x r y : ℝ) :=
  30 * Real.sqrt (P.columnCost x r y) + 3 * x * (13 + 13) + 2 * Real.sqrt (3 * x * 42)

theorem outer_lower (h : Regular S) :
    P.outerFloor (cliqueCp S) (TwoCopies.scale S) (TwoCopies.first S)
        (TwoCopies.second S) (exteriorMeanModel S) ≤
      P.outerMean S + P.repairCost n⁻¹ (TwoCopies.scale S) yq := by
  have he := P.repaired_le h
  rw [P.payment_expand, TwoCopies.exterior_mass h.modfour h.clique h.nonempty,
    TwoCopies.exterior_cubic h.modfour] at he
  have hx := h.cross_error
  have hb := mul_le_mul P.cross_bound hx (abs_nonneg _) (by norm_num)
  rw [← abs_mul, TwoCopies.exterior_cross h.modfour h.clique h.nonempty] at hb
  rw [outerFloor, exteriorMeanModel, repairCost]
  rw [cost, div_eq_mul_inv (3 : ℝ) n] at he
  rw [div_eq_mul_inv (3 : ℝ) n] at hb
  linarith only [he, (abs_le.mp hb).2]

def surplus (b r d j w d' j' q : ℝ) :=
  P.innerPay d' j' q - P.outerFloor b r d j w -
    (P.origin b + P.linear b * (r*d) + P.gain * w)

def net (S : Finset (Option K)) :=
  P.energyMean S - P.ma * pairJ P.c S +
    (P.origin (cliqueCp S) + P.linear (cliqueCp S) * (TwoCopies.scale S * TwoCopies.first S) +
      P.gain * exteriorMeanModel S)

def adjustment (S : Finset (Option K)) :=
  P.surplus (cliqueCp S) (TwoCopies.scale S) (TwoCopies.first S) (TwoCopies.second S)
    (exteriorMeanModel S) (dUnique S) (jUnique S) (quartetMeanSq S) +
    P.repairCost (S.card : ℝ)⁻¹ (TwoCopies.scale S) yq

theorem balance (h : Regular S) {ε : ℝ} (he : P.StableInside S ε) :
    ε ≤ P.net S + P.adjustment S := by
  have hrow := expect_congr (s := orderedTriples S) rfl (fun _ ht =>
    P.row_split h.modfour h.clique ht h.size)
  rw [expect_add_distrib] at hrow
  rw [net, VertexTest.energyMean, hrow, adjustment, surplus]
  have hi := P.inner_average h.modfour h.clique h.size h.face he
  have ho := P.outer_lower h
  unfold innerMean at hi
  unfold outerMean at ho
  linarith only [hi, ho]

end

end Paley.Higher.EnergyPlan
