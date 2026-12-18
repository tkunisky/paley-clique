/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.ProductTreeCoefficients

import Mathlib.Tactic

/-!
The signed charge for a line includes the first input paired against the cubic action.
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

noncomputable section

variable (ho : Rate)

def dualEntry (i j : Color) (L : Op ho) (x y : Space ho) (k : Fin 7) :=
  (⟪x,L (travel ho (zig i j k) y)⟫ + ⟪x,L (travel ho (zig j i k) y)⟫) / 2

theorem mode_axis (σ : Label) (k : ℕ) :
    mode ho (axis σ) k = wave ho (σ 0) (σ 1) k := by
  have h : ∀ i j : Color, i ≠ j →
      first (pairAxis i j) = i ∧ second (pairAxis i j) = j ∨
      first (pairAxis i j) = j ∧ second (pairAxis i j) = i := by decide +kernel
  unfold mode wave axis
  rcases h (σ 0) (σ 1) (σ.injective.ne (by decide)) with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · rw [h₁, h₂]
  · rw [h₁, h₂, add_comm]

theorem line_entry (σ : Label) (x y : Space ho) (w : Walk) :
    inFrame ho 2 σ x y [] w = ⟪x, axisQ ho (axis σ) (travel ho (w.map σ) y)⟫ := by
  rw [inFrame, bend, List.map_nil, travel_nil, one_apply_eq_self,
    show proj ho (site 2 σ) = axisQ ho (axis σ) from proj_axis ho _, (axisQ_proj ho _).symm]

theorem axisCost_eq (σ : Label) (x y : Space ho) (a b : Fin 4) :
    6 * axisCost ho (entry a b) x y σ =
      ∑ k, tollAt k a b * dualEntry ho (σ 0) (σ 1) (axisQ ho (axis σ)) x y k := by
  rw [axisCost, lineCharges, mass_cons, mass_flat, mass_range, mul_add, mul_sum]
  conv_rhs => rw [Fin.sum_univ_succ]
  congr 1
  · have ht := charge_toll a b 0
    change charge (entry a b) 12 = tollAt 0 a b / 6 at ht
    simp only [atEntry, ht, line_entry, List.map_nil, dualEntry, Fin.val_zero,
      show ∀ i j, zig i j 0 = [] from fun _ _ => rfl]
    ring
  · apply sum_congr rfl
    intro r _
    have ht := charge_toll a b r.succ
    rw [Fin.val_succ, show 12 + (r.val + 1) = 13 + r.val from by omega] at ht
    simp only [Nat.succ_ne_zero, ite_false] at ht
    simp only [mass_cons, mass_nil, add_zero, atEntry, line_entry, ht, dualEntry,
      Fin.val_succ, zig_map]
    ring

theorem series_double (σ : Label) (D : ℕ → Square 4) (L : Op ho) (x : FourVec ho) :
    weighted ho 7 (axis σ) D L x =
      ∑ a, ∑ b, ∑ k : Fin 7, D k a b * dualEntry ho (σ 0) (σ 1) L (x a) (x b) k := by
  simp only [FourAxis.weighted, evalForm, mode_axis, wave, mul_apply_eq_comp,
    _root_.smul_apply, _root_.add_apply, map_smul, map_add, real_inner_smul_right, inner_add_right]
  rw [sum_triple]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun k _ => ?_
  unfold dualEntry
  ring

theorem axisForm_eq (x : FourVec ho) (σ : Label) :
    6 * axisForm ho x σ =
      weighted ho 7 (axis σ) spec.T (axisQ ho (axis σ)) x := by
  simp only [axisForm, mul_sum, axisCost_eq, series_double, tollAt]

def axisDrift (x : FourVec ho) (σ : Label) := weighted ho 7 (axis σ) spec.D 1 x

def signedCost (x : FourVec ho) (a : Axis) :=
  evalForm ho spec.U (lineMean ho a) x +
      ProductRule.price ho ProductRule.cubicGrid spec supp.real 7 a x +
    adjustment ho a cP γP σ₀ σ₁ x (lineMean ho a (x 0)) -
    evalForm ho supp.real.U (cubeLine ho a) x

theorem line_comparison (x : FourVec ho) (σ : Label) :
    signedCost ho x (axis σ) ≤ axisDrift ho x σ + 6 * axisForm ho x σ := by
  rw [axisForm_eq]
  exact ProductRule.comparison ho ProductRule.cubicGrid WideCert.Product.valid (axis σ) x

end

end Paley.Higher.ProductTree
