/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.BlendPayment
public import Paley.Higher.BlendChartUpper
import Mathlib.Tactic

/-!
Combine the two terms with the chart bound.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Higher.BlendTree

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
open Paley.Arithmetic AppendixAAdmissible Row5PunctureAndRuleCombinatorics
open ChartToOpenPathComparison Row5DetAndAltOpenPaths
open Row12AndRows911BulkMomentsPush Rows9And11And12OutlierSectorBridge Row12IndependentMarkBridge
open Rows7To12FromOpenWordCascadePush (Represents)
open SignedLines (PairInput PairExpr rep_x rep_mul)
open SignedLines.PairInput (unit)
open ProductPairs
open PairCert.Blend WideCert.Blend
open SignedLines (fieldCubic)
open ResidualTree (field4 fieldAlt third)

noncomputable section

variable (ho : Rate)

theorem linked_upper (x : Space ho) :
    ⟪x,vertex.radial_chartTest ho x⟫ +
      ((principal ho (chart ho x) (chart ho x) -
        (cP*jP+qP) * alternatingThree ho (chart ho x) (chart ho x)) +
        (∑ a, readAt (inspect ho x a) bill) / 6 +
        (-1) * jointCost ho (chart ho x) (aug ho x 1)) ≤ 0 := by
  have h := chart_upper ho x
  change ⟪x, vertex.radial_chartTest ho x⟫ +
      (contrast ho (chart ho x) (aug ho x 1) +
        (∑ a, adjustment ho a cP γP σ₀ σ₁ (aug ho x)
          (lineMean ho a (chart ho x))) / 6 +
        (∑ a, ProductRule.price ho BlendRule.grid spec supp.real 7 a (aug ho x)) / 6 -
        (∑ a, blendedPayment ho a (chart ho x) (aug ho x 1)) / 6) ≤ 0 at h
  rw [contrast, alt_symm ho (chart ho x) (aug ho x 1)] at h
  simp only [payment ho x, bill, map_add, read_price, sum_add_distrib, add_div, read_corrections,
    alt_symm ho (chart ho x) (aug ho x 1)]
  linarith only [h]

end

end Paley.Higher.BlendTree
