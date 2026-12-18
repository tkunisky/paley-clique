/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.Row15OuterMean
public import Paley.Higher.Row15QuarticForm
public import Paley.Higher.Row15DeterministicComparison
import Mathlib.Tactic

/-!
# A simultaneous bound for the source and the pair multipliers

Use the first two projections of the source, leaving the third input
free for the penalty.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Higher.ResidualTree

open Paley.FreeProb Rows7To12ModelComparisonsPush
open Paley.Tree Paley.Tree.Cholesky SignedLines
open Row13Tree (embed)
open scoped RealInnerProductSpace

noncomputable section

variable (ho : Rows6To23.OpenWordCancellationStmt)

open PairCert.Row15 Finset

theorem simultaneous (x : TripleVec ho) :
    (∑ σ, rootPrice x σ) + (∑ σ : Label, signedCost ho x (axis σ)) ≤
      24 * fullForm ho x + ∑ σ, axisDrift ho x σ := by
  have ht := deterministic_comparison x
  have hs := sum_le_sum (s := univ) (fun σ _ => line_comparison ho x σ)
  rw [sum_add_distrib, ← mul_sum] at hs
  linarith only [ht, hs]

theorem comparison_forms (x : TripleVec ho) :
    (∑ σ, rootPrice x σ) + (∑ σ : Label, signedCost ho x (axis σ)) ≤
      24 * polynomialForm ho x :=
  (simultaneous ho x).trans_eq (polynomial_identity ho x)

theorem source_bound (x : TripleVec ho) :
    quad R (fun i => starts ho (source ho (original ho x) i)) +
      (∑ a, signedCost ho x a) / 6 ≤ polynomialForm ho x := by
  have h := comparison_forms ho x
  simp only [root_price, sum_const, card_univ, labels_card, nsmul_eq_mul, Nat.cast_ofNat] at h
  have e := sum_axis (signedCost ho x)
  have hh := quad_proj_mono R_posDef.posSemidef (starts_proj ho)
    (proj_ortho ho (.inl none)) (proj_vertex ho) (source ho (original ho x))
  linarith only [h, e, hh]

end

end Paley.Higher.ResidualTree
