/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.CubicLower

import Mathlib.Tactic

/-!
Uniform interior margin for the cubic certificate on a finite clique.

The centered mean over the unused points differs slightly from the mean over all four marks.
Keep that correction inside the continuous inequality before taking the average.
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

open Rows7To12ModelComparisonsPush Realization

def innerPay (d j q : ℝ) :=
  row13A * ((1 - row13C ^ 2 + 3 * row13C * d) / 4) +
  2 * row13X * ((1 - row13C ^ 2) * d / 4 + 3 * row13C * j / 4) -
  row13Alpha * d - row13Pen * (row13C * (q - row13C ^ 2)) +
  row13Theta * (6 * (row13C ^ 3 + (2 * row13C - 1) * row13C * d))

def innerSlope (m : ℝ) :=
  3 * row13C * row13A / 4 + row13X * (1 - row13C ^ 2) / 2 - row13Alpha +
  6 * row13Theta * (2 * row13C - 1) * row13C + 2 * row13U +
  (3 * row13C * row13X / 2 + 2 * row13VParam) * m

theorem inner_balance (t m : ℝ) :
    innerPay m (m ^ 2) (t ^ 2) + innerSlope m * (shift t - m) =
      ![1, m] ⬝ᵥ row13K t *ᵥ ![1, m] := by
  rw [row13K, twoCopiesK_quad, twoCopiesKScalar]
  unfold innerPay innerSlope shift
  ring

def meanCorrect (r y x m : ℝ) :=
  (1 - 3*x) * (m + row13C - (r - 4*y)) - 3*x * (r - 2*y)

def insideVector (r y t m : ℝ) : Fin 4 → ℝ :=
  ![1, shift t, r - 4*y, (r - 3*y) * m - y * shift t]

def insideGap (r y x t m : ℝ) :=
  let d := meanCorrect r y x m
  row13Energy t (insideVector r y t m) +
    (innerPay d (d ^ 2) (t ^ 2) + innerSlope m * (shift t - m))

theorem insideGap_pos {t : ℝ} (ht : t ∈ Set.Icc (-2 : ℝ) 2) (m : ℝ) :
    0 < insideGap row13C 0 0 t m := by
  have e : meanCorrect row13C 0 0 m = m := by unfold meanCorrect; ring
  simp only [insideGap, e, inner_balance, insideVector, mul_zero, sub_zero, zero_mul]
  exact row13_interior_energy ht m

abbrev InnerBox := Box × Set.Icc (-3 : ℝ) 3
abbrev Parameters := ℝ × ℝ × ℝ

def parameters : Parameters := (row13C, 0, 0)

theorem continuous_row_energy {α : Type*} [TopologicalSpace α] {t : α → Box}
    {v : α → Fin 4 → ℝ} (ht : Continuous t) (hv : Continuous v) :
    Continuous fun u => row13Energy (t u) (v u) := by
  have he (z : Box) (w : Fin 4 → ℝ) :
      row13Energy z w = w ⬝ᵥ atBox energy z *ᵥ w := by rw [energy_eval]; rfl
  simp_rw [he, dotProduct, mulVec]
  refine continuous_finsetSum _ fun i _ => ((continuous_apply _).comp hv).mul ?_
  refine continuous_finsetSum _ fun j _ => ?_
  exact ((energy i j).continuous.comp ht).mul ((continuous_apply j).comp hv)

theorem continuous_inside :
    Continuous fun u : Parameters × InnerBox =>
      insideGap u.1.1 u.1.2.1 u.1.2.2 u.2.1 u.2.2 := by
  unfold insideGap
  refine Continuous.add (continuous_row_energy (by fun_prop) ?_) ?_
  · apply continuous_pi
    intro i
    fin_cases i <;> simp only [insideVector, Fin.reduceFinMk, Matrix.cons_val, shift] <;> fun_prop
  · unfold innerPay meanCorrect innerSlope shift
    fun_prop

def gapAt (p : Parameters) (z : InnerBox) :=
  insideGap p.1 p.2.1 p.2.2 z.1 z.2

theorem margin :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ p in 𝓝 parameters, ∀ t ∈ Set.Icc (-2 : ℝ) 2,
      ∀ m ∈ Set.Icc (-3 : ℝ) 3, ε ≤ insideGap p.1 p.2.1 p.2.2 t m := by
  have hc : Continuous (gapAt parameters) :=
    continuous_inside.comp (f := fun z : InnerBox => (parameters, z)) (by fun_prop)
  have hn : (Set.univ : Set InnerBox).Nonempty :=
    ⟨(⟨0, by constructor <;> norm_num⟩, ⟨0, by constructor <;> norm_num⟩), Set.mem_univ _⟩
  obtain ⟨z, _, hmin⟩ := isCompact_univ.exists_isMinOn hn hc.continuousOn
  have hp : 0 < gapAt parameters z := insideGap_pos z.1.property z.2
  let ε := gapAt parameters z / 2
  have h : ∀ᶠ p in 𝓝 parameters, ∀ v ∈ (Set.univ : Set InnerBox), ε < gapAt p v := by
    apply isCompact_univ.eventually_forall_of_forall_eventually
    intro v hv
    have hv' : ε < gapAt parameters v := (half_lt_self hp).trans_le (hmin hv)
    have hc' : ContinuousAt (fun u : Parameters × InnerBox => gapAt u.1 u.2) (parameters, v) :=
      continuous_inside.continuousAt
    exact hc'.eventually (lt_mem_nhds hv')
  refine ⟨ε, half_pos hp, ?_⟩
  filter_upwards [h] with p hp' t ht m hm
  exact (hp' (⟨t, ht⟩, ⟨m, hm⟩) (Set.mem_univ _)).le

theorem expect_pay {ι : Type*} {s : Finset ι} (hs : s.Nonempty) (f g h : ι → ℝ) :
    (𝔼 i ∈ s, innerPay (f i) (g i) (h i)) =
      innerPay (𝔼 i ∈ s, f i) (𝔼 i ∈ s, g i) (𝔼 i ∈ s, h i) := by
  simp only [innerPay, ← mul_expect, ← expect_div, expect_add_distrib, expect_sub_distrib,
    expect_const hs]

theorem expect_balance {ι : Type*} {s : Finset ι} (hs : s.Nonempty) (t : ι → ℝ)
    {m : ℝ} (hm : (𝔼 i ∈ s, shift (t i)) = m) (r y x : ℝ) :
    (𝔼 i ∈ s, insideGap r y x (t i) m) =
      (𝔼 i ∈ s, row13Energy (t i) (insideVector r y (t i) m)) +
        innerPay (meanCorrect r y x m) ((meanCorrect r y x m)^2) (𝔼 i ∈ s, t i^2) := by
  simp only [insideGap, expect_add_distrib, expect_pay hs, expect_const hs, ← mul_expect,
    expect_sub_distrib, hm, sub_self, mul_zero, add_zero]

end

end Paley.Higher.SignedLines
