/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.ProductOuterMean
public import Paley.Higher.ProductQuarticForm
public import Paley.Higher.ProductDeterministicComparison

import Mathlib.Tactic

/-!
Control both the source and all six signed costs.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Higher.ProductTree

open Paley.FreeProb Paley.Tree Paley.Tree.Cholesky
open scoped RealInnerProductSpace
open SignedLines (Color Axis Marks maskLetters rot frame edge edges edge_nf edges_nf frame_gap
  frames_separate frame_cover pull Along axis_stabilizer edge_stabilizer frame_mask Tracks Position
  Outward first second pairAxis along_iff along_pair first_ne axis_ext Label relabel relabel_along
  relabel_pair relabel_mul onLines axis axis_along axis_mul axis_surjective labels_card
  label_sum scalar_sum sum_branch sum_axis site sum_positions)
open SignedLines (mass mass_nil mass_cons mass_append mass_map mass_flat mass_filter mass_congr
  mass_perm mass_fin mass_range mass_add mass_scale mass_sum mass_comm Walk Cut cuts forward
  incoming keep Item Entry shade paint IdentityUnderLabels localList local_permute zig zig_map
  fromPair sum_triple)
open SignedLines (alternate_fix zig_on_line zig_back)
open ResidualTree (moves moves_invariant moves_reduced cell axisWord axisCut diagList axisList
  distanceCode lineCharges root_paths branch_paths axis_paths charge_paths charge)
open SignedLines (copies visible visible_two visible_three visible_four)
open FourAxis Finset
open Row13Tree (embed)
open SignedLines (colors flip01 flip_fix squareList)
open SignedLines (quad Selects gather gather_eq sum_four foldRoot bundle quad_proj_mono)
open PairCert.Product

noncomputable section

variable (ho : Rate)

theorem simultaneous (x : FourVec ho) :
    (∑ σ, rootPrice x σ) + (∑ σ : Label, signedCost ho x (axis σ)) ≤
      24 * fullForm ho x + ∑ σ, axisDrift ho x σ := by
  have ht := deterministic_comparison x
  have hs := sum_le_sum (s := univ) (fun σ _ => line_comparison ho x σ)
  rw [sum_add_distrib, ← mul_sum] at hs
  linarith only [ht, hs]

theorem comparison_forms (x : FourVec ho) :
    (∑ σ, rootPrice x σ) + (∑ σ : Label, signedCost ho x (axis σ)) ≤
      24 * polynomialForm ho x :=
  (simultaneous ho x).trans_eq (polynomial_identity ho x)

theorem source_bound (x : FourVec ho) :
    quad R (fun i => starts ho (source ho (original ho x) i)) +
      (∑ a, signedCost ho x a) / 6 ≤ polynomialForm ho x := by
  have h := comparison_forms ho x
  simp only [root_price, sum_const, card_univ, labels_card, nsmul_eq_mul, Nat.cast_ofNat] at h
  have e := sum_axis (signedCost ho x)
  have hh := quad_proj_mono R_posDef.posSemidef (starts_proj ho)
    (proj_ortho ho (.inl none)) (proj_vertex ho) (source ho (original ho x))
  linarith only [h, e, hh]

end

end Paley.Higher.ProductTree
