/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.Row17EliminatePenalty
public import Paley.Higher.VertexPairInputs
import all Paley.FreeProb.Rows7To12UnconditionalComparison
import all Paley.FreeProb.Rows7To12ModelComparisons
import all Paley.Arithmetic.Toolkit.AdmissiblePaths
import all Paley.FreeProb.Rows7To12FromOpenWordCascade
import Mathlib.Tactic

/-!
Representing the second compressed step and linear combinations of pair tests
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

open Rows7To12UnconditionalComparisonPush Rows7To12FromOpenWordCascadePush
open Paley.Arithmetic AppendixAAdmissible Row5PunctureAndRuleCombinatorics
open ChartToOpenPathComparison Row5DetAndAltOpenPaths

attribute [local instance] Rows7To12ModelComparisonsPush.instPrime

def squareStep : Family := fun p =>
  PairInput.step.fam c17 p * PairInput.step.fam c17 p

def basic : Fin 4 → PairExpr → Family :=
  ![unit.test c17, PairInput.weight.test c17, PairInput.step.test c17,
    fun p => p.mixed squareStep (unit.fam c17)]

def aug (x : Space ho) := augment ho (vertex.weighted ho x)

theorem square_input (x : Space ho) :
    chart ho (op ho (comboMul localXCombo localXCombo) x) = aug ho x 3 := by
  have ha : chart ho * X ho = X ho := chart_left ho (represents_poly 0 .edge)
  have h (z : Space ho) : chart ho (X ho z) = X ho z := by
    rw [← mul_apply_eq_comp, ha]
  have h₁ : X ho x = meanStep ho (vertex.weighted ho x 0) :=
    (h x).symm.trans (vertex.step_input ho x)
  rw [op_mul, mul_apply_eq_comp]
  change chart ho (X ho (X ho x)) = meanStep ho (meanStep ho (vertex.weighted ho x 0))
  rw [h, ← h₁, SignedLines.on_chart ho (X ho x) (h x)]

theorem base_input (x : Space ho) : aug ho x 0 = chart ho x := vertex.weighted_zero ho x

theorem basic_link (i : Fin 4) (p : PairExpr) :
    Link ho (basic i p) (fun x =>
      (∑ a, ⟪aug ho x i,p.lineOp ho a (chart ho x)⟫) / 6) := by
  have u (x : Space ho) : chart ho (op ho (unit.words c17) x) = aug ho x 0 :=
    vertex.unit_input ho x
  have d (x : Space ho) : chart ho (op ho (PairInput.weight.words c17) x) = aug ho x 1 :=
    vertex.weight_input ho x
  have e (x : Space ho) : chart ho (op ho (PairInput.step.words c17) x) = aug ho x 2 :=
    vertex.step_input ho x
  fin_cases i
  · simpa only [u] using! unit.test_link ho c17 p
  · simpa only [d] using! PairInput.weight.test_link ho c17 p
  · simpa only [e] using! PairInput.step.test_link ho c17 p
  · have hf : Represents squareStep (comboMul localXCombo localXCombo) := rep_mul rep_x rep_x
    have h := p.mixed_link ho hf (unit.represented c17)
    simpa only [u, base_input, square_input] using! h

abbrev Tests := (Fin 4 × PairExpr) →₀ ℝ

def readAt (f : Fin 4 → PairExpr → ℝ) : Tests →ₗ[ℝ] ℝ :=
  Finsupp.linearCombination ℝ (fun r => f r.1 r.2)

def term (i : Fin 4) (p : PairExpr) : Tests := Finsupp.single (i,p) 1

theorem read_term (f : Fin 4 → PairExpr → ℝ) (i : Fin 4) (p : PairExpr) :
    readAt f (term i p) = f i p := by
  rw [readAt, term, Finsupp.linearCombination_single, one_smul]

def matrix (t : Tests) : Family := fun q =>
  ∑ r ∈ t.support, t r • basic r.1 r.2 q

def inspect (x : Space ho) (a : Axis) (i : Fin 4) (p : PairExpr) :=
  ⟪aug ho x i, p.lineOp ho a (chart ho x)⟫

theorem tests_link (t : Tests) :
    Link ho (matrix t) (fun x => (∑ a, readAt (inspect ho x a) t) / 6) := by
  have h := Link.sum t.support (fun r => (basic_link ho r.1 r.2).scale (t r))
  obtain ⟨hs,L,hr,he⟩ := h
  refine ⟨hs,L,hr,fun x => ?_⟩
  rw [he]
  simp only [readAt, Finsupp.linearCombination_apply, Finsupp.sum, smul_eq_mul,
    inspect, ← mul_div_assoc, Finset.mul_sum]
  rw [← Finset.sum_div, sum_comm]

end

end Paley.Higher.ExchangeTree
