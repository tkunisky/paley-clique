/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.Row13ExteriorPay
public import Paley.Higher.ChartCoreAndRoundingBridge
import Mathlib.Tactic

/-!
Restoring the cross term and evaluating the full exterior payment.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Higher.SignedLines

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

open FinalChartCoreAndRoundingBridge (quartetMeanSq_nonneg normalizedFourth_le)

namespace Regular

variable (h : Regular S)
include h

theorem second_column : TwoCopies.outerRows S (fun _ _ w => w ^ 2) ≤ 42 := by
  refine (TwoCopies.column_bound h.modfour).trans ?_
  have hn : (3 : ℝ) ≤ n := by exact_mod_cast h.three
  have hq' : (1 : ℝ) ≤ Fintype.card K := by exact_mod_cast Fintype.card_pos
  have hq0 : (0 : ℝ) < Fintype.card K := by positivity
  have hn0 : 0 < n := by linarith
  have hr : 1 / 4 ≤ n ^ 2 / Fintype.card K := by
    have hr := pow_le_pow_left₀ (by norm_num) h.lo 2
    rw [TwoCopies.scale, div_pow n, Real.sq_sqrt hq0.le] at hr
    norm_num at hr
    exact hr
  have h₁ : n⁻¹ ≤ 1 / 3 := by rw [← one_div]; gcongr
  have h₂ : (Fintype.card K : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hq'
  have h₃ := normalizedFourth_le (inv_nonneg.mpr hn0.le) h₁ (by positivity) h₂
    (by positivity : 0 < n ^ 2 / Fintype.card K) (quartetMeanSq_nonneg S)
  have h₄ : 6 / (n ^ 2 / Fintype.card K) ≤ 24 := by
    rw [div_le_iff₀ (by positivity)]; linarith only [hr]
  have h₅ : 2 * (Fintype.card K : ℝ) / n ^ 2 ≤ 8 := by
    rw [le_div_iff₀ hq0] at hr
    rw [div_le_iff₀ (by positivity)]; linarith only [hr]
  rw [normalizedFourth_eq h.nonempty]
  linarith only [h₃, h₄, h₅, (abs_le.mp h.q_bound).2]

theorem cross_error :
    |TwoCopies.outerRows S (fun _ w w' => w * w') - cleanOuterRows S (fun _ w w' => w * w')| ≤
      Real.sqrt (3 / n * 42) := by
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt ((sq_outerRows_cross_sub_le h.modfour h.three).trans
    (mul_le_mul_of_nonneg_left h.second_column (by positivity)))

theorem model_bound : |exteriorMeanModel S| ≤ 2 := by
  have e : exteriorMeanModel S = TwoCopies.outerRows S (fun s w _ => s * w^2) :=
    (TwoCopies.exterior_cubic h.modfour S).symm
  rw [e, TwoCopies.outerRows, TwoCopies.marks, marks_eq_expect]
  refine abs_expect_le (fun t ht => ?_) (by norm_num)
  have hv := h.outside t ht
  simp only [mem_product] at ht
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g := fun z =>
    2 * TwoCopies.weight S t.1 t.2.1 t.2.2 z ^ 2) fun z hz => ?_).trans ?_)
  · rw [abs_mul, abs_of_nonneg (sq_nonneg (TwoCopies.weight S t.1 t.2.1 t.2.2 z))]
    exact mul_le_mul_of_nonneg_right (hv z hz) (sq_nonneg _)
  rw [← mul_sum]
  linarith only [sum_sq_weight_le_one h.modfour ht.1 ht.2.1 ht.2.2]

end Regular

theorem payment_expand (S : Finset (Option K)) :
    cleanOuterRows S outerPay =
      row13A * TwoCopies.outerRows S (fun _ w _ => w ^ 2) +
      row13Beta * TwoCopies.outerRows S (fun s w _ => s * w ^ 2) +
      2 * row13X * cleanOuterRows S (fun _ w w' => w * w') := by
  rw [← cleanOuterRows_mass, ← cleanOuterRows_cubic]
  have he (s a b : ℝ) :
      outerPay s a b = row13A * a^2 + row13Beta * (s * a^2) + 2 * row13X * (a * b) := by
    unfold outerPay vertexPrice
    ring
  simp only [cleanOuterRows, TwoCopies.marks, he, sum_add_distrib, ← mul_sum,
    expect_add_distrib, ← mul_expect]

def outerFloor (b r d j w : ℝ) :=
  row13A * ((1 - b^2 + 3*r*d)/4) + row13Beta * w +
  2 * row13X * ((1-b^2)*d/4 + 3*r*j/4)

def repairCost (x r y : ℝ) :=
  24 * Real.sqrt (columnCost x r y) + 3 * x * (12 + 12) + 2 * Real.sqrt (3 * x * 42)

theorem Regular.outer_lower (h : Regular S) :
    outerFloor (cliqueCp S) (TwoCopies.scale S) (TwoCopies.first S)
        (TwoCopies.second S) (exteriorMeanModel S) ≤
      outerMean S + repairCost n⁻¹ (TwoCopies.scale S) yq := by
  have he := h.repaired_le
  rw [payment_expand, TwoCopies.exterior_mass h.modfour h.clique h.nonempty,
    TwoCopies.exterior_cubic h.modfour] at he
  have hx := h.cross_error
  have hb := mul_le_mul cross_bound hx (abs_nonneg _) (by norm_num)
  rw [← abs_mul, TwoCopies.exterior_cross h.modfour h.clique h.nonempty] at hb
  rw [outerFloor, exteriorMeanModel, repairCost]
  rw [cost, div_eq_mul_inv (3 : ℝ) n] at he
  rw [div_eq_mul_inv (3 : ℝ) n] at hb
  linarith only [he, (abs_le.mp hb).2]

def surplus (b r d j w d' j' q : ℝ) :=
  innerPay d' j' q - outerFloor b r d j w -
    row13Theta * (6 * (b ^ 3 + (2*b - 1) * (r*d)))

def adjustment (S : Finset (Option K)) :=
  surplus (cliqueCp S) (TwoCopies.scale S) (TwoCopies.first S) (TwoCopies.second S)
    (exteriorMeanModel S) (dUnique S) (jUnique S) (quartetMeanSq S) +
    repairCost (S.card : ℝ)⁻¹ (TwoCopies.scale S) yq

theorem Regular.balance (h : Regular S) {ε : ℝ} (he : StableInside S ε) :
    ε ≤ energyMean S + row13Theta * cubicFloor S + adjustment S := by
  have hrow := expect_congr (s := orderedTriples S) rfl (fun _ ht =>
    row_split h.modfour h.clique ht h.size)
  rw [expect_add_distrib] at hrow
  rw [energyMean, hrow, adjustment, surplus, cubicFloor]
  have hi := inner_average h.modfour h.clique h.size h.face he
  have ho := h.outer_lower
  unfold innerMean at hi
  unfold outerMean at ho
  linarith only [hi, ho]

end

end Paley.Higher.SignedLines
