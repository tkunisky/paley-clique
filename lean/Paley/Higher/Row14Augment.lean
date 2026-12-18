/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.Row14Schur
public import Paley.Higher.VertexReduction
public import Paley.Higher.Row14SourceBound
import Mathlib.Tactic

/-!
Eliminating the penalty on the third input
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Higher.AnchorTree

open Paley.FreeProb Rows7To12ModelComparisonsPush
open Paley.Tree Paley.Tree.Cholesky SignedLines
open Row13Tree (embed)
open scoped RealInnerProductSpace

noncomputable section

variable (ho : Rows6To23.OpenWordCancellationStmt)

open PairCert.Row14 Finset

open Realization Row12AndRows911BulkMomentsPush Row12IndependentMarkBridge
open scoped Matrix.Norms.Elementwise

def vertex : VertexTest where
  c := c14
  U := U2
  H := H
  R := R
  Q := V
  Qpos := V_posDef
  Qcont := by
    unfold V chebEval
    exact continuous_finsetSum _ fun k _ => ((continuous_chebHalf k).comp
      (by fun_prop : Continuous fun z : Box => 2 * ((z : ℝ) / 2))).smul continuous_const
  Rpos := R_posDef
  mean := mean_positive

def augment (x : Inputs ho) : TripleVec ho :=
  ![x 0, x 1, meanStep ho (x 0)]

theorem original_augment (x : Inputs ho) :
    original ho (augment ho x) = x := by
  ext i
  fin_cases i <;> rfl

theorem signed_augment (x : Inputs ho) (a : Axis) :
    signedCost ho (augment ho x) a =
      evalForm ho U2 (lineMean ho a) x + PairCert.price ho c14 a (spec.test 5) (augment ho x) := by
  have h : spec.U = PairCert.realMat (input 3 UNum) := rfl
  have hc : spec.c = c14 := rfl
  rw [signedCost, h, hc]
  congr 1
  simp [evalForm, Fin.sum_univ_three, Fin.sum_univ_two, augment, PairCert.realMat, input,
    U2, scaled, UNum, Degree8.readTable]

theorem polynomial_augment (x : Inputs ho) :
    polynomialForm ho (augment ho x) =
      quad A2 x + evalForm ho B2 (meanStep ho) x +
        quad C2 (fun i => meanStep ho (x i)) - θ14 * cubic ho (x 0) (x 0) := by
  simp [polynomialForm, quad, evalForm, Fin.sum_univ_three, Fin.sum_univ_two,
    augment, A, B, C, pa, pb, pc, padded, PairCert.realMat, input, A2, B2, C2, scaled, θ14,
    ← meanStep_symm ho (x 0) (meanStep ho (x 0))]
  ring

theorem chart_upper (x : Space ho) :
    ⟪x,vertex.chartTest ho x⟫ +
      (θ14 * cubic ho (chart ho x) (chart ho x) +
        (∑ a, PairCert.price ho c14 a (spec.test 5)
          (augment ho (vertex.weighted ho x))) / 6) ≤ 0 := by
  apply vertex.reduce ho (A := A2) (F := B2) (C := C2) H_eq
  have h := source_bound ho (augment ho (vertex.weighted ho x))
  simp only [original_augment, signed_augment, polynomial_augment, sum_add_distrib,
    vertex.weighted_zero] at h
  change quad R _ + (∑ a, evalForm ho U2 (lineMean ho a) (vertex.weighted ho x)) / 6 + _ ≤ _
  linarith only [h]

end

end Paley.Higher.AnchorTree
