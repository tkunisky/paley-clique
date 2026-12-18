/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.BlendPairEvaluation
public import Paley.Higher.ExchangeAlternatingMode

import Mathlib.Tactic

/-!
Identify the third harmonic and the two corrections for exchanging anchors.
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
open SignedLines (distinctPairs)

noncomputable section

variable (ho : Rate)

theorem mode_three (x y : Space ho) :
    (∑ a, ⟪x,mode ho a 3 y⟫) / 6 = alternatingThree ho x y := by
  let f := fun i j => ⟪x,travel ho [i,j,i] y⟫
  have h : distinctPairs (fun i j => f j i) = distinctPairs f := by
    unfold distinctPairs
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by
      by_cases e : i = j
      · simp [e]
      · simp [e, Ne.symm e]
  have e : (∑ σ : Label, ⟪x,mode ho (axis σ) 3 y⟫) =
      1/2 * ((∑ σ : Label, f (σ 0) (σ 1)) + ∑ σ : Label, f (σ 1) (σ 0)) := by
    rw [← sum_add_distrib, Finset.mul_sum]
    refine sum_congr rfl fun σ _ => ?_
    rw [mode_axis, wave, _root_.smul_apply, real_inner_smul_right,
      _root_.add_apply, inner_add_right]
    rfl
  rw [SignedLines.sum_pair f, SignedLines.sum_pair (fun i j => f j i), h] at e
  have hs := sum_axis (fun a => ⟪x,mode ho a 3 y⟫)
  rw [e] at hs
  change _ = distinctPairs f / 12
  linarith only [hs]

theorem alt_symm (x y : Space ho) : alternatingThree ho x y = alternatingThree ho y x := by
  rw [← mode_three, ← mode_three]
  congr 1
  refine sum_congr rfl fun a _ => ?_
  rw [← mode_symm ho a 3, real_inner_comm]

-- Choose this order in the finite chart so the signed kernel acts on the weighted input.
theorem exchange_order (a : Axis) :
    (PairWord.signed.cross .adj).radialOp ho a = (PairWord.adj.cross .signed).radialOp ho a :=
  (lineAdj_commutes ho a).eq

def corrections :=
  (2 * γP) • ProductPairs.first cP .signed + σ₀ • ProductPairs.exchange 0 +
    (2 * σ₁) • ProductPairs.exchange 1

def bill := corrections + ProductPairs.price spec.M spec.c (blendTest spec supp.real 7) +
  squareTerms squareConstant squareSlope

theorem read_corrections (x : Space ho) :
    (∑ a, readAt (inspect ho x a) corrections) / 6 =
      (∑ a, adjustment ho a cP γP σ₀ σ₁ (aug ho x)
        (lineMean ho a (chart ho x))) / 6 -
      σ₀ * alternatingThree ho (chart ho x) (chart ho x) -
      2 * σ₁ * alternatingThree ho (aug ho x 1) (chart ho x) := by
  simp only [← read_adjusted, corrections, ProductPairs.exchange, ProductPairs.adjusted, map_add,
    map_smul, map_sub,
    smul_eq_mul, read_term, inspect, exchange_order, base_input,
    show ∀ a, (PairWord.basic (PairCert.harmonic 3)).radialOp ho a = mode ho a 3
      from fun a => harmonic_op ho a 3,
    sum_add_distrib, sum_sub_distrib, ← Finset.mul_sum, ← mode_three]
  ring

end

end Paley.Higher.BlendTree
