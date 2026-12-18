/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.Row17QuarticForm
public import Paley.Higher.Row17Plan
public import Paley.Higher.VertexReduction
import Mathlib.Tactic

/-!
Eliminating the penalty while retaining the signed residual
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

open PairCert.Row17 Finset WideCert.Row17

open Realization Row12AndRows911BulkMomentsPush Row12IndependentMarkBridge
open scoped Matrix.Norms.Elementwise

def augment (x : Inputs ho) : FourVec ho :=
  ![x 0, x 1, meanStep ho (x 0), meanStep ho (meanStep ho (x 0))]

theorem original_augment (x : Inputs ho) :
    original ho (augment ho x) = x := by
  ext i
  fin_cases i <;> rfl

theorem signed_augment (x : Inputs ho) (a : Axis) :
    signedCost ho (augment ho x) a =
      evalForm ho U2 (lineMean ho a) x + spec.price ho 7 a (augment ho x) +
        WideCert.adjustment ho a c17 γ17 σ₀ σ₁ (augment ho x) (lineMean ho a (x 0)) := by
  have h : spec.U = WideCert.realMat (input 4 UNum) := rfl
  rw [signedCost, h]
  change _ + WideCert.adjustment ho a c17 γ17 σ₀ σ₁ (augment ho x) (lineMean ho a (x 0)) = _
  congr 1
  congr 1
  simp [evalForm, Fin.sum_univ_four, Fin.sum_univ_two, augment, WideCert.realMat, input,
    U2, scaled, UNum, Degree8.readTable]

theorem polynomial_augment (x : Inputs ho) :
    polynomialForm ho (augment ho x) =
      quad A2 x + evalForm ho B2 (meanStep ho) x +
        quad C2 (fun i => meanStep ho (x i)) - contrast ho (x 0) (x 1) := by
  simp [polynomialForm, quad, evalForm, Fin.sum_univ_four, Fin.sum_univ_two,
    augment, A, B, C, pa, pb, pc, padded, WideCert.realMat, input, A2, B2, C2, scaled,
    ← meanStep_symm ho (x 0) (meanStep ho (x 0)),
    ← meanStep_symm ho (meanStep ho (x 0)) (meanStep ho (meanStep ho (x 0)))]
  ring

end

end Paley.Higher.ExchangeTree
