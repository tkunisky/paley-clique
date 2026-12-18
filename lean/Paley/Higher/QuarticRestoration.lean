/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.QuarticMaskRepair

import Mathlib.Tactic

/-!
Norm estimates for restoring all three anchors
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

def repair (n : ℝ) := 3 * (1 / Real.sqrt n) + 2 * Real.sqrt (2 * deleteSize n)

theorem repair_nonneg (n : ℝ) : 0 ≤ repair n := by
  unfold repair
  positivity

include hq hc ht in
theorem middle_gap (hn : 4 ≤ S.card) (a b d : Fin 3) (hab : a ≠ b) :
    |middle (filled S T d) (fullColumn S T a) (fullColumn S T b) -
      middle (anchorMask T d) (outsideColumn S T a) (outsideColumn S T b)| ≤ repair S.card := by
  let v := fullColumn S T
  let w := outsideColumn S T
  let m := anchorMask T d
  have hs : S.Nonempty := ⟨_,(anchors_mem ht).1.1⟩
  have h1 : |middle m (v a - w a) (v b)| ≤ Real.sqrt (2 * deleteSize S.card) := by
    refine (middle_le hq m _ _ (anchor_small hq T d)).trans ?_
    rw [show v b ⬝ᵥ v b = 1 from full_norm hq hc hs (orderedTriples_subset ht) b,
      Real.sqrt_one, mul_one]
    exact Real.sqrt_le_sqrt (column_gap hq hc ht hn a)
  have h2 : |middle m (w a) (v b - w b)| ≤ Real.sqrt (2 * deleteSize S.card) := by
    refine (middle_le hq m _ _ (anchor_small hq T d)).trans ?_
    exact (mul_le_of_le_one_left (Real.sqrt_nonneg _)
      (Real.sqrt_le_one.mpr (column_small hq hn ht a))).trans
      (Real.sqrt_le_sqrt (column_gap hq hc ht hn b))
  rw [repair, two_mul]
  refine (abs_sub_le _ _ _).trans (add_le_add (middle_change hq hc ht a b d hab) ?_)
  refine le_trans (le_of_eq ?_) ((abs_add_le _ _).trans (add_le_add h1 h2))
  simp only [middle, Matrix.mulVec_sub, mul_sub, dotProduct_sub, sub_dotProduct, v, w, m]
  congr 1
  ring

theorem three_le (f : Fin 3 → ℝ) {r : ℝ} (hf : ∀ i, |f i| ≤ r) :
    |1/3 * ∑ i, f i| ≤ r := by
  rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1/3)]
  have h := (abs_sum_le_sum_abs f univ).trans (sum_le_card_nsmul _ _ r fun i _ => hf i)
  rw [card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at h
  linarith

theorem six_le (f : Fin 3 → Fin 3 → ℝ) {r : ℝ}
    (hf : ∀ i j, i ≠ j → |f i j| ≤ r) :
    |1/6 * ∑ i, ∑ j, if i = j then 0 else f i j| ≤ r := by
  rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1/6)]
  have h (i : Fin 3) : |∑ j, if i = j then (0 : ℝ) else f i j| ≤ 2 * r := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    rw [two_mul]
    fin_cases i <;> simp (config := { decide := true }) only [Fin.sum_univ_three, ite_true,
      ite_false, abs_zero, zero_add, add_zero] <;>
      exact add_le_add (hf _ _ (by decide)) (hf _ _ (by decide))
  have e := (abs_sum_le_sum_abs _ univ).trans
    (sum_le_card_nsmul _ _ _ (fun i _ => h i))
  rw [card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at e
  linarith

include hq hc in
theorem alt_bound (hs : S.Nonempty) (ha : T ∈ S ×ˢ S ×ˢ S) :
    |altEdges (fullColumn S T)| ≤ 1 := by
  apply three_le
  intro a
  simpa only [full_norm hq hc hs ha, Real.sqrt_one, mul_one] using
    (matOpNormLe_projU hq).abs_dotProduct_mulVec_le (fullColumn S T a) (fullColumn S T a)

include hq hc ht in
theorem alt_gap (hn : 4 ≤ S.card) :
    |altEdges (fullColumn S T) - altEdges (outsideColumn S T)| ≤ repair S.card := by
  rw [altEdges, altEdges, ← mul_sub, ← sum_sub_distrib]
  apply three_le
  intro a
  exact (edge_gap hq hc ht hn a a).trans (le_add_of_nonneg_left (by positivity))

include hq hc in
theorem four_bound (hs : S.Nonempty) (ha : T ∈ S ×ˢ S ×ˢ S) (d : Fin 3 → Fin 3 → Fin 3) :
    |fourEdges d (filled S T) (fullColumn S T)| ≤ 1 := by
  apply six_le
  intro a b _
  simpa only [full_norm hq hc hs ha, Real.sqrt_one, mul_one] using
    middle_le hq (filled S T (d a b)) (fullColumn S T a) (fullColumn S T b)
      (fun z => (filled_sq hq ha _ z).le)

include hq hc ht in
theorem four_gap (hn : 4 ≤ S.card) (d : Fin 3 → Fin 3 → Fin 3) :
    |fourEdges d (filled S T) (fullColumn S T) -
      fourEdges d (anchorMask T) (outsideColumn S T)| ≤ repair S.card := by
  rw [fourEdges, fourEdges, ← mul_sub]
  have e (p : Prop) [Decidable p] (x y : ℝ) :
      (if p then 0 else x) - (if p then 0 else y) = if p then 0 else x - y := by
    split <;> simp
  simp only [← sum_sub_distrib, e]
  exact six_le _ fun a b => middle_gap hq hc ht hn a b (d a b)

end

end Paley.Higher.ResidualTree
