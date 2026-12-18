/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.Row23QuarticForm
public import Paley.Higher.Row13RootSource

import Mathlib.Tactic

/-!
The ten root coordinates give the same four-dimensional quadratic form for every label.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Higher.RadialTree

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
open PairCert.Row23

noncomputable section

variable (ho : Rate)

abbrev Inputs := Fin 2 → Space ho

def source (x : Inputs ho) := bundle x (fun i => meanStep ho (x i))

def R := scaled 4 RNum den

def rootIn (i : ℕ) := 4 * (i / 2) + i % 2

def rootOut (i : ℕ) := if i % 4 ≥ 2 then 10 else 2 * (i / 4) + i % 4

def sourceTable : Table := fun i j => rootR (rootIn i) (rootIn j)

theorem subroot (i j : Fin 10) :
    (sourceTable i j : ℝ) / ExchangeTree.treeDen =
      R (foldRoot i) (foldRoot j) / 4 ^ (Row13Tree.weight i + Row13Tree.weight j) := by
  have h : ∀ i j : Fin 10, (sourceTable i j : ℚ) / ExchangeTree.treeDen =
      (RNum (foldRoot i) (foldRoot j) : ℚ) / den /
        4 ^ (Row13Tree.weight i + Row13Tree.weight j) := by decide +kernel
  simpa only [Rat.cast_div, Rat.cast_intCast, Rat.cast_pow, Rat.cast_ofNat, R,
    scaled, Matrix.of_apply] using congrArg (Rat.cast : ℚ → ℝ) (h i j)

theorem select_subroot : Selects 10 20 rootIn rootOut := by decide +kernel

theorem root_embed (i j : Fin 20) : rootR i j = embed 10 rootOut sourceTable i j := by
  revert i j
  decide +kernel

section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem gather_form (v : ℕ → H) :
    qform 10 sourceTable v = quad R (gather fun i => v i) := by
  rw [qform_eq]
  simp only [quad, scaled, Matrix.of_apply, subroot, gather, sum_inner]
  simp only [inner_sum, mul_sum]
  conv_rhs => rw [sum_four]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rw [sum_eq_single (foldRoot i)]
  · rw [sum_eq_single (foldRoot j)]
    · simp only [ite_true, real_inner_smul_left, real_inner_smul_right, foldRoot, pow_add]
      ring
    · intro b _ hb; simp [Ne.symm hb]
    · simp
  · intro a _ ha; simp [Ne.symm ha]
  · simp

theorem root_restrict (v : ℕ → H) :
    qform 20 rootR v = quad R (gather fun i => v (rootIn i)) := by
  have h : qform 20 rootR v = qform 20 (embed 10 rootOut sourceTable) v := by
    simp only [qform, sum_range, root_embed]
  rw [h, qform_embed select_subroot, gather_form]

end

def original (x : FourVec ho) : Inputs ho := fun a => x a.castSucc.castSucc

def rootVector (x : FourVec ho) (σ : Label) (i : Fin 10) :=
  atNodes ho 4 σ x (rootIndex (rootIn i))

theorem root_zero (x : FourVec ho) (σ : Label) (a : Fin 2) :
    rootVector ho x σ ⟨a.val, by omega⟩ = proj ho (.inl none) (original ho x a) := by
  fin_cases a <;> change proj ho (.inl none) (travel ho [] _) = _ <;>
    rw [travel_nil, one_apply_eq_self] <;> rfl

theorem root_step (x : FourVec ho) (σ : Label) (a : Fin 2) (i : Color) :
    rootVector ho x σ ⟨2 + 2 * i.val + a.val, by omega⟩ =
      proj ho (.inl none) (step ho (σ i) (original ho x a)) := by
  have h : ∀ b : Fin 2, ∀ j : Color,
      cell 4 (rootIndex (rootIn (2 + 2 * j.val + b.val)) / 4) = [j] ∧
      coord (rootIndex (rootIn (2 + 2 * j.val + b.val))) = b.castSucc.castSucc := by decide +kernel
  unfold rootVector atNodes packet
  rw [(h a i).1, (h a i).2, marked, List.map_cons, List.map_nil, travel_cons,
    travel_nil, mul_one]
  rfl

theorem gather_root (x : FourVec ho) (σ : Label) :
    gather (rootVector ho x σ) = fun i => proj ho (.inl none) (source ho (original ho x) i) := by
  rw [gather_eq]
  simp_rw [root_zero, root_step, ← map_sum, ← map_smul]
  have h (a : Fin 2) : ∑ i : Color, step ho (σ i) (original ho x a) =
      ∑ i : Color, step ho i (original ho x a) :=
    Equiv.sum_comp σ (fun i => step ho i (original ho x a))
  simp_rw [h]
  funext i
  fin_cases i <;> simp [source, bundle, meanStep, _root_.smul_apply, _root_.sum_apply]

theorem root_price (x : FourVec ho) (σ : Label) :
    rootPrice x σ = quad R (fun i => proj ho (.inl none) (source ho (original ho x) i)) := by
  rw [rootPrice, root_restrict, ← gather_root ho x σ]
  rfl

end

end Paley.Higher.RadialTree
