/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.EnergyPlan

import Mathlib.Tactic

/-!
Uniform interior gain with the squared conditional mean kept exact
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

open Rows7To12ModelComparisonsPush Realization
open SignedLines

variable (P : EnergyPlan)

def meanCorrect (r y x m : ℝ) :=
  (1 - 3*x) * (m + P.c - (r - 4*y)) - 3*x * (r - 2*y)

def insideVector (r y t m : ℝ) : Fin 4 → ℝ :=
  ![1, P.shift t, r - 4*y, (r - 3*y) * m - y * P.shift t]

def insideGap (r y x t m : ℝ) :=
  let d := P.meanCorrect r y x m
  P.energyAt t (P.insideVector r y t m) +
    (P.innerPay d (d ^ 2) (t ^ 2) - P.ma * m^2 + P.innerSlope m * (P.shift t - m))

theorem insideGap_pos (h : P.Inside) {t : ℝ} (ht : t ∈ Set.Icc (-2 : ℝ) 2) (m : ℝ) :
    0 < P.insideGap P.c 0 0 t m := by
  have e : P.meanCorrect P.c 0 0 m = m := by unfold meanCorrect; ring
  simp only [insideGap, e, insideVector, mul_zero, sub_zero, zero_mul]
  exact h t ht m

abbrev InnerBox := Box × Set.Icc (-3 : ℝ) 3
abbrev Parameters := ℝ × ℝ × ℝ

def parameters : Parameters := (P.c, 0, 0)

theorem continuous_row_energy {α : Type*} [TopologicalSpace α] {t : α → Box}
    {v : α → Fin 4 → ℝ} (ht : Continuous t) (hv : Continuous v) :
    Continuous fun u => P.energyAt (t u) (v u) := by
  have he (z : Box) (w : Fin 4 → ℝ) :
      P.energyAt z w = w ⬝ᵥ atBox P.energy z *ᵥ w := by rw [P.energy_eval]; rfl
  simp_rw [he, dotProduct, mulVec]
  refine continuous_finsetSum _ fun i _ => ((continuous_apply _).comp hv).mul ?_
  refine continuous_finsetSum _ fun j _ => ?_
  exact ((P.energy i j).continuous.comp ht).mul ((continuous_apply j).comp hv)

theorem continuous_inside :
    Continuous fun u : Parameters × InnerBox =>
      P.insideGap u.1.1 u.1.2.1 u.1.2.2 u.2.1 u.2.2 := by
  unfold insideGap
  refine Continuous.add (P.continuous_row_energy (by fun_prop) ?_) ?_
  · apply continuous_pi
    intro i
    fin_cases i <;>
      simp only [insideVector, Fin.reduceFinMk, Matrix.cons_val, VertexTest.shift] <;> fun_prop
  · unfold innerPay meanCorrect innerSlope VertexTest.shift
    fun_prop

def gapAt (p : Parameters) (z : InnerBox) :=
  P.insideGap p.1 p.2.1 p.2.2 z.1 z.2

theorem margin (hI : P.Inside) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ p in 𝓝 P.parameters, ∀ t ∈ Set.Icc (-2 : ℝ) 2,
      ∀ m ∈ Set.Icc (-3 : ℝ) 3, ε ≤ P.insideGap p.1 p.2.1 p.2.2 t m := by
  have hc : Continuous (P.gapAt P.parameters) :=
    P.continuous_inside.comp (f := fun z : InnerBox => (P.parameters, z)) (by fun_prop)
  have hn : (Set.univ : Set InnerBox).Nonempty :=
    ⟨(⟨0, by constructor <;> norm_num⟩, ⟨0, by constructor <;> norm_num⟩), Set.mem_univ _⟩
  obtain ⟨z, _, hmin⟩ := isCompact_univ.exists_isMinOn hn hc.continuousOn
  have hp : 0 < P.gapAt P.parameters z := P.insideGap_pos hI z.1.property z.2
  let ε := P.gapAt P.parameters z / 2
  have h : ∀ᶠ p in 𝓝 P.parameters, ∀ v ∈ (Set.univ : Set InnerBox), ε < P.gapAt p v := by
    apply isCompact_univ.eventually_forall_of_forall_eventually
    intro v hv
    have hv' : ε < P.gapAt P.parameters v := (half_lt_self hp).trans_le (hmin hv)
    have hc' : ContinuousAt (fun u : Parameters × InnerBox => P.gapAt u.1 u.2) (P.parameters, v) :=
      P.continuous_inside.continuousAt
    exact hc'.eventually (lt_mem_nhds hv')
  refine ⟨ε, half_pos hp, ?_⟩
  filter_upwards [h] with p hp' t ht m hm
  exact (hp' (⟨t, ht⟩, ⟨m, hm⟩) (Set.mem_univ _)).le

theorem expect_pay {ι : Type*} {s : Finset ι} (hs : s.Nonempty) (f g h : ι → ℝ) :
    (𝔼 i ∈ s, P.innerPay (f i) (g i) (h i)) =
      P.innerPay (𝔼 i ∈ s, f i) (𝔼 i ∈ s, g i) (𝔼 i ∈ s, h i) := by
  simp only [innerPay, ← mul_expect, ← expect_div, expect_add_distrib, expect_sub_distrib,
    expect_const hs]

theorem expect_balance {ι : Type*} {s : Finset ι} (hs : s.Nonempty) (t : ι → ℝ)
    {m : ℝ} (hm : (𝔼 i ∈ s, P.shift (t i)) = m) (r y x : ℝ) :
    (𝔼 i ∈ s, P.insideGap r y x (t i) m) =
      (𝔼 i ∈ s, P.energyAt (t i) (P.insideVector r y (t i) m)) +
        (P.innerPay (P.meanCorrect r y x m) ((P.meanCorrect r y x m)^2) (𝔼 i ∈ s, t i^2) -
          P.ma * m ^ 2) := by
  simp only [insideGap, expect_add_distrib, P.expect_pay hs, expect_const hs, ← mul_expect,
    expect_sub_distrib, hm, sub_self, mul_zero, add_zero]

end

end Paley.Higher.EnergyPlan
