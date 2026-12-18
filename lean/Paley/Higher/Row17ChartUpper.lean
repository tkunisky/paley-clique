/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.Row17SourceBound
public import Paley.Higher.Row17EliminatePenalty
import Mathlib.Tactic

/-!
The chart estimate with both exchange terms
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

open Realization Row12AndRows911BulkMomentsPush Row12IndependentMarkBridge
open scoped Matrix.Norms.Elementwise

theorem chart_upper (x : Space ho) :
    ⟪x,vertex.chartTest ho x⟫ +
      (contrast ho (chart ho x) (vertex.weighted ho x 1) +
        (∑ a, WideCert.adjustment ho a c17 γ17 σ₀ σ₁ (augment ho (vertex.weighted ho x))
          (lineMean ho a (chart ho x))) / 6 +
        (∑ a, spec.price ho 7 a (augment ho (vertex.weighted ho x))) / 6) ≤ 0 := by
  apply vertex.reduce ho (A := A2) (F := B2) (C := C2) H_eq
  have h := source_bound ho (augment ho (vertex.weighted ho x))
  simp only [original_augment, signed_augment, polynomial_augment, sum_add_distrib,
    vertex.weighted_zero] at h
  change quad R _ + (∑ a, evalForm ho U2 (lineMean ho a) (vertex.weighted ho x)) / 6 + _ ≤ _
  linarith only [h]

end

end Paley.Higher.ExchangeTree
