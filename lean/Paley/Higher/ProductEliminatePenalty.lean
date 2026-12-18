/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.ProductPlan
public import Paley.Higher.FourAxisVertexReduction

import Mathlib.Tactic

/-!
Extending the pair by two powers of the step cancels both penalty terms.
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
open PairCert.Product WideCert.Product
open SignedLines (quad)

noncomputable section

variable (ho : Rate)

def augment (x : Inputs ho) : FourVec ho :=
  ![x 0, x 1, meanStep ho (x 0), meanStep ho (meanStep ho (x 0))]

theorem original_augment (x : Inputs ho) :
    original ho (augment ho x) = x := by
  ext i
  fin_cases i <;> rfl

def cubicPayment (a : Axis) (x y : Space ho) :=
  cubePay * ⟪x,cubeLine ho a x⟫ + cubeMix * (⟪x,cubeLine ho a y⟫ + ⟪y,cubeLine ho a x⟫) +
    cubeDiag * ⟪y,cubeLine ho a y⟫

theorem cube_payment (x : Inputs ho) (a : Axis) :
    evalForm ho supp.real.U (cubeLine ho a) (augment ho x) =
      cubicPayment ho a (x 0) (x 1) := by
  simp [cubicPayment, evalForm, Fin.sum_univ_four, supp, WideCert.Spec.real, WideCert.realMat,
    WideCert.Product.weight, augment, cubePay, cubeMix, cubeDiag]
  ring

theorem signed_augment (x : Inputs ho) (a : Axis) :
    signedCost ho (augment ho x) a =
      evalForm ho U2 (lineMean ho a) x +
      ProductRule.price ho ProductRule.cubicGrid spec supp.real 7 a (augment ho x) +
        adjustment ho a cP γP σ₀ σ₁ (augment ho x) (lineMean ho a (x 0)) -
        cubicPayment ho a (x 0) (x 1) := by
  have h : spec.U = WideCert.realMat (input 4 UNum) := rfl
  rw [signedCost, h, cube_payment]
  congr 1
  change _ + adjustment ho a cP γP σ₀ σ₁ (augment ho x) (lineMean ho a (x 0)) = _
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

end Paley.Higher.ProductTree
