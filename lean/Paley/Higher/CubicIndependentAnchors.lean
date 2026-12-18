/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.CubicDeletedAnchors

import Mathlib.Tactic

/-!
The error from independent sampling in the cubic contrast

Restoring the three points changes each edge by at most twice the column error.
The probability of repeated marks is at most three divided by the clique size.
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

theorem nine_bound (f : Fin 3 → Fin 3 → ℝ) {r : ℝ} (h : ∀ i j, |f i j| ≤ r) :
    |∑ i, ∑ j, f i j| ≤ 9 * r := by
  calc
    _ ≤ ∑ _ : Fin 3, ∑ _ : Fin 3, r := by
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
      exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => h i j)
    _ = _ := by simp; ring

include hq hc in
theorem full_bound (hs : S.Nonempty) (ha : T ∈ S ×ˢ S ×ˢ S) :
    |sixEdges (fullColumn S T)| ≤ 9 := by
  rw [sixEdges, ← mul_one (9 : ℝ)]
  apply nine_bound
  intro i j
  split
  · norm_num
  · have h := (matOpNormLe_projU hq).abs_dotProduct_mulVec_le (fullColumn S T i)
      (fullColumn S T j)
    simpa only [full_norm hq hc hs ha, Real.sqrt_one, mul_one] using h

include hq hc ht in
theorem edge_gap (hn : 4 ≤ S.card) (i j : Fin 3) :
    |fullColumn S T i ⬝ᵥ U *ᵥ fullColumn S T j -
      outsideColumn S T i ⬝ᵥ U *ᵥ outsideColumn S T j| ≤
      2 * Real.sqrt (2 * deleteSize S.card) := by
  let v := fullColumn S T
  let w := outsideColumn S T
  have hs : S.Nonempty := card_pos.mp (by omega)
  have h1 : |(v i - w i) ⬝ᵥ U *ᵥ v j| ≤ Real.sqrt (2 * deleteSize S.card) := by
    refine ((matOpNormLe_projU hq).abs_dotProduct_mulVec_le _ _).trans ?_
    rw [one_mul, show v j ⬝ᵥ v j = 1 from full_norm hq hc hs (orderedTriples_subset ht) j,
      Real.sqrt_one, mul_one]
    exact Real.sqrt_le_sqrt (column_gap hq hc ht hn i)
  have h2 : |w i ⬝ᵥ U *ᵥ (v j - w j)| ≤ Real.sqrt (2 * deleteSize S.card) := by
    refine ((matOpNormLe_projU hq).abs_dotProduct_mulVec_le _ _).trans ?_
    rw [one_mul]
    exact (mul_le_of_le_one_left (Real.sqrt_nonneg _)
      (Real.sqrt_le_one.mpr (column_small hq hn ht i))).trans
      (Real.sqrt_le_sqrt (column_gap hq hc ht hn j))
  rw [two_mul]
  refine le_trans (le_of_eq ?_) ((abs_add_le _ _).trans (add_le_add h1 h2))
  rw [sub_dotProduct, mulVec_sub, dotProduct_sub]
  unfold v w
  congr 1
  ring

include hq hc ht in
theorem six_gap (hn : 4 ≤ S.card) :
    |sixEdges (fullColumn S T) - sixEdges (outsideColumn S T)| ≤
      9 * (2 * Real.sqrt (2 * deleteSize S.card)) := by
  simp only [sixEdges, ← sum_sub_distrib]
  apply nine_bound
  intro i j
  split
  · rw [sub_zero, abs_zero]; positivity
  · exact edge_gap hq hc ht hn i j

omit [Field K] [Fintype K] in
theorem repeat_cost (hn : 3 ≤ S.card) (f : Option K × Option K × Option K → ℝ)
    {m : ℝ} (hm : 0 ≤ m) (hf : ∀ t ∈ S ×ˢ S ×ˢ S, |f t| ≤ m) :
    |(𝔼 t ∈ S ×ˢ S ×ˢ S, f t) - 𝔼 t ∈ orderedTriples S, f t| ≤ 3 / S.card * (m + m) := by
  let d := orderedTriples S
  let s := S ×ˢ S ×ˢ S
  let n := (S.card : ℝ)
  let ρ := 1 - d.card / n^3
  have e : ρ = ((s \ d).card : ℝ) / n^3 := by
    have hsub : d ⊆ s := orderedTriples_subset
    have h : 0 < n := by unfold n; exact_mod_cast (show 0 < S.card by omega)
    rw [card_sdiff_of_subset hsub, Nat.cast_sub (card_le_card hsub)]
    have hs : (s.card : ℝ) = n^3 := card_cube_real
    rw [hs, sub_div, div_self (by positivity)]
  have h : |(∑ t ∈ s \ d, f t) / n^3| ≤ ρ * m := by
    rw [e, abs_div, abs_of_nonneg (by unfold n; positivity : 0 ≤ n^3), div_mul_eq_mul_div]
    gcongr
    rw [← nsmul_eq_mul]
    exact (abs_sum_le_sum_abs _ _).trans
      (sum_le_card_nsmul _ _ m (fun t ht => hf t (mem_sdiff.mp ht).1))
  obtain ⟨h₁,h₀⟩ := one_sub_card_orderedTriples_le (S := S) hn
  have hd : |ρ * 𝔼 t ∈ d, f t| ≤ ρ * m := by
    rw [abs_mul, abs_of_nonneg (show 0 ≤ ρ from h₀)]
    exact mul_le_mul_of_nonneg_left (abs_expect_le (fun t ht => hf t (orderedTriples_subset ht))
      hm) h₀
  rw [expect_cube_eq hn]
  refine (le_trans (le_of_eq ?_) (abs_sub _ _ |>.trans (add_le_add h hd))).trans ?_
  · unfold ρ n d s; congr 1; ring
  · rw [← mul_add]
    exact mul_le_mul_of_nonneg_right h₁ (add_nonneg hm hm)

def independentCubic (S : Finset (Option K)) :=
  𝔼 T ∈ S ×ˢ S ×ˢ S, sixEdges (fullColumn S T)

def samplingError (n : ℝ) := 3 / n * (9 + 9) + 9 * (2 * Real.sqrt (2 * deleteSize n))

include hq hc in
theorem sampling_bound (hn : 4 ≤ S.card) :
    |independentCubic S - projectiveCubic S| ≤ samplingError S.card := by
  have hs : S.Nonempty := card_pos.mp (by omega)
  rw [samplingError]
  refine (abs_sub_le _ (𝔼 t ∈ orderedTriples S, sixEdges (fullColumn S t)) _).trans
    (add_le_add (repeat_cost (by omega) _ (by norm_num) fun _ => full_bound hq hc hs) ?_)
  rw [projectiveCubic, ← expect_sub_distrib]
  exact abs_expect_le (fun _ h => six_gap hq hc h hn) (by positivity)

theorem samplingError_limit : Tendsto samplingError atTop (𝓝 0) := by
  have h : Tendsto (fun n : ℝ => 3 / n) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  have h' := (h.mul_const (9 + 9)).add
    ((((deleteSize_limit.const_mul 2).sqrt).const_mul 2).const_mul 9)
  unfold samplingError
  simpa using h'

end

end Paley.Higher.SignedLines
