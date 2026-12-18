/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.ExchangePairTests
public import Paley.Higher.Row17ChartUpper
import Mathlib.Tactic

/-!
Recovering the alternating cubic from the third mode
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Higher.ExchangeTree

open Paley.FreeProb Rows7To12ModelComparisonsPush
open Paley.Tree Paley.Tree.Cholesky SignedLines
open Row13Tree (embed)
open scoped RealInnerProductSpace

noncomputable section

variable (ho : Rows6To23.OpenWordCancellationStmt)

open PairCert.Row17 Finset

open WideCert.Row17

open Row12AndRows911BulkMomentsPush Rows9And11And12OutlierSectorBridge
open Row12IndependentMarkBridge PairInput

theorem mode_three (x y : Space ho) :
    (∑ a, ⟪x,PairCert.mode ho a 3 y⟫) / 6 = alternatingThree ho x y := by
  let f := fun i j => ⟪x,travel ho [i,j,i] y⟫
  have h : distinctPairs (fun i j => f j i) = distinctPairs f := by
    unfold distinctPairs
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by
      by_cases e : i = j
      · simp [e]
      · simp [e, Ne.symm e]
  have e : (∑ σ : Label, ⟪x,PairCert.mode ho (axis σ) 3 y⟫) =
      1/2 * ((∑ σ : Label, f (σ 0) (σ 1)) + ∑ σ : Label, f (σ 1) (σ 0)) := by
    rw [← sum_add_distrib, Finset.mul_sum]
    refine sum_congr rfl fun σ _ => ?_
    rw [mode_axis, PairCert.wave, _root_.smul_apply, real_inner_smul_right,
      _root_.add_apply, inner_add_right]
    rfl
  rw [sum_pair f, sum_pair (fun i j => f j i), h] at e
  have hs := sum_axis (fun a => ⟪x,PairCert.mode ho a 3 y⟫)
  rw [e] at hs
  change _ = distinctPairs f / 12
  linarith only [hs]

theorem alt_symm (x y : Space ho) : alternatingThree ho x y = alternatingThree ho y x := by
  rw [← mode_three, ← mode_three]
  congr 1
  refine sum_congr rfl fun a _ => ?_
  rw [← PairCert.mode_symm ho a 3, real_inner_comm]

def exchange (i : Fin 4) :=
  term i (.cross .signed .adj) - term i (PairCert.harmonic 3)

-- Choose this order in the finite chart so the signed kernel acts on the weighted input.
theorem exchange_order (a : Axis) :
    (PairExpr.signed.cross .adj).lineOp ho a = (PairExpr.adj.cross .signed).lineOp ho a :=
  (lineAdj_commutes ho a).eq

def corrections :=
  (2 * γ17) • first c17 .signed + σ₀ • exchange 0 + (2 * σ₁) • exchange 1

def bill := corrections + price spec.M spec.c (spec.test 7)

theorem read_corrections (x : Space ho) :
    (∑ a, readAt (inspect ho x a) corrections) / 6 =
      (∑ a, WideCert.adjustment ho a c17 γ17 σ₀ σ₁ (aug ho x)
        (lineMean ho a (chart ho x))) / 6 -
      σ₀ * alternatingThree ho (chart ho x) (chart ho x) -
      2 * σ₁ * alternatingThree ho (aug ho x 1) (chart ho x) := by
  simp only [← read_adjusted, corrections, exchange, adjusted, map_add, map_smul, map_sub,
    smul_eq_mul, read_term, inspect, exchange_order, base_input, PairCert.harmonic_op,
    sum_add_distrib, sum_sub_distrib, ← Finset.mul_sum, ← mode_three]
  ring

end

end Paley.Higher.ExchangeTree
