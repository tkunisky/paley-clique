/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.ProductSourceBound
public import Paley.Higher.ProductEliminatePenalty
public import Paley.Higher.FourAxisVertexReduction
public import Paley.Higher.ProductPlan

import Mathlib.Tactic

/-!
Control the complete chart form, including the new signed cubic.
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
open WideCert.Product

noncomputable section

variable (ho : Rate)

theorem chart_upper (x : Space ho) :
    ⟪x,vertex.radial_chartTest ho x⟫ +
      (contrast ho (chart ho x) (vertex.radial_weighted ho x 1) +
        (∑ a, adjustment ho a cP γP σ₀ σ₁ (augment ho (vertex.radial_weighted ho x))
          (lineMean ho a (chart ho x))) / 6 +
        (∑ a, ProductRule.price ho ProductRule.cubicGrid spec supp.real 7 a
          (augment ho (vertex.radial_weighted ho x))) / 6 -
        (∑ a, cubicPayment ho a (chart ho x) (vertex.radial_weighted ho x 1)) / 6) ≤ 0 := by
  apply vertex.radial_reduce ho (A := A2) (F := B2) (C := C2) H_eq
  have h := source_bound ho (augment ho (vertex.radial_weighted ho x))
  simp only [original_augment, signed_augment, polynomial_augment, sum_add_distrib,
    sum_sub_distrib,
    vertex.radial_weighted_zero] at h
  change quad R _ + (∑ a, evalForm ho U2 (lineMean ho a) (vertex.radial_weighted ho x)) / 6 +
    _ ≤ _
  rw [show RadialTree.source ho = source ho from rfl,
    show RadialTree.meanStep ho = meanStep ho from rfl]
  linarith only [h]

end

end Paley.Higher.ProductTree
