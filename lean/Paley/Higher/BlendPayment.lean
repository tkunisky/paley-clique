/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.BlendWeightedLink
public import Paley.Higher.FourAxisQuarticWords

import Mathlib.Tactic

/-!
Separate the signed cubic discrepancy from the existing finite chart terms.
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

def plain : Family := fun p =>
  θP • fieldCubic p + jP • field4 (fun a _ => a) p + lP • field4 third p +
    (-(cP*jP+qP)) • fieldAlt p

def extra : Family := fun p => plain p + matrix cP bill p

variable (ho : Rate)

theorem plain_link :
    Link ho plain (fun x => principal ho (chart ho x) (chart ho x) -
      (cP*jP+qP) * alternatingThree ho (chart ho x) (chart ho x)) := by
  simp_rw [principal, show nearFour ho = RadialTree.nearFour ho from rfl,
    show endFour ho = RadialTree.endFour ho from rfl, sub_eq_add_neg, ← neg_mul,
    near_form ho _ ((chart_projection ho).idem _),
    end_form ho _ ((chart_projection ho).idem _)]
  exact ((((cubic_link ho).scale θP).add ((four_link ho (fun a _ => a)).scale jP)).add
    ((four_link ho third).scale lP)).add ((alt_link ho).scale _)

theorem allocation (a : Axis) (x : Space ho) :
    let z := chart ho x
    let y := aug ho x 1
    blendedPayment ho a z y + readAt (inspect ho x a) (squareTerms squareConstant squareSlope) =
      cubePay * ⟪z,cubeLine ho a z⟫ + cubeMix * (⟪z,cubeLine ho a y⟫ + ⟪y,cubeLine ho a z⟫) +
        cubeDiag * ⟪y,cubeLine ho a y⟫ := by
  have h (y z : Space ho) : ⟪y,squareLine ho a z⟫ = ⟪z,squareLine ho a y⟫ := by
    rw [← squareLine_symm, real_inner_comm]
  simp only [blendedPayment, blendLine_eq, squareTerms, squareConstant, squareSlope, map_add,
    map_smul, smul_eq_mul, read_term, inspect, base_input,
    show PairWord.centered.radialOp ho a = squareLine ho a from rfl,
    _root_.add_apply, _root_.smul_apply, inner_add_right, real_inner_smul_right,
    h (chart ho x) (aug ho x 1), show cubeDiag = 0 by norm_num [cubeDiag, lambdaDiag]]
  ring

theorem payment (x : Space ho) :
    let z := chart ho x
    let y := aug ho x 1
    jointCost ho z y =
      cubePay * alternatingThree ho z z +
      cubeMix * (alternatingThree ho z y + alternatingThree ho y z) +
      cubeDiag * alternatingThree ho y y +
        (∑ a, (blendedPayment ho a z y +
          readAt (inspect ho x a) (squareTerms squareConstant squareSlope))) / 6 := by
  simp only [allocation, jointCost, discrepancy, sum_add_distrib, ← Finset.mul_sum]
  ring

end

end Paley.Higher.BlendTree
