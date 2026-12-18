/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.SixAxisExchange
public import Paley.Higher.EnergyBalance

import Mathlib.Tactic

/-!
A strict interior margin with the full square payment, uniform in the finite parameters.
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

open ProductPairs (squareBonus)

def blendGap (u v r y x t m : ℝ) :=
  P.insideGap r y x t m + squareBonus u v r y x t m

def BlendInside (u v : ℝ) : Prop :=
  ∀ t ∈ Set.Icc (-2 : ℝ) 2, ∀ m : ℝ, 0 < P.blendGap u v P.c 0 0 t m

variable (u v : ℝ)

def blendAt (p : Parameters) (z : InnerBox) :=
  P.blendGap u v p.1 p.2.1 p.2.2 z.1 z.2

theorem continuous_blend :
    Continuous fun z : Parameters × InnerBox => P.blendAt u v z.1 z.2 := by
  unfold blendAt blendGap
  apply P.continuous_inside.add
  unfold squareBonus
  fun_prop

theorem blend_margin (hI : P.BlendInside u v) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ p in 𝓝 P.parameters, ∀ t ∈ Set.Icc (-2 : ℝ) 2,
      ∀ m ∈ Set.Icc (-3 : ℝ) 3, ε ≤ P.blendGap u v p.1 p.2.1 p.2.2 t m := by
  have hc : Continuous (P.blendAt u v P.parameters) :=
    (P.continuous_blend u v).comp (f := fun z : InnerBox => (P.parameters, z)) (by fun_prop)
  have hn : (Set.univ : Set InnerBox).Nonempty :=
    ⟨(⟨0, by constructor <;> norm_num⟩, ⟨0, by constructor <;> norm_num⟩), Set.mem_univ _⟩
  obtain ⟨z, _, hmin⟩ := isCompact_univ.exists_isMinOn hn hc.continuousOn
  have hp : 0 < P.blendAt u v P.parameters z := hI z.1 z.1.property z.2
  let ε := P.blendAt u v P.parameters z / 2
  have h : ∀ᶠ p in 𝓝 P.parameters, ∀ z ∈ (Set.univ : Set InnerBox),
      ε < P.blendAt u v p z := by
    apply isCompact_univ.eventually_forall_of_forall_eventually
    intro w hv
    have hv' : ε < P.blendAt u v P.parameters w := (half_lt_self hp).trans_le (hmin hv)
    have hc' : ContinuousAt (fun q : Parameters × InnerBox =>
        P.blendAt u v q.1 q.2) (P.parameters, w) :=
      (P.continuous_blend u v).continuousAt
    exact hc'.eventually (lt_mem_nhds hv')
  refine ⟨ε, half_pos hp, ?_⟩
  filter_upwards [h] with p hp' t ht m hm
  exact (hp' (⟨t, ht⟩, ⟨m, hm⟩) (Set.mem_univ _)).le

end

end Paley.Higher.EnergyPlan
