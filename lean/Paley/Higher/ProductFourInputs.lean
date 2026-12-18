/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.FourAxisVertexInputs
public import Paley.Higher.ProductEliminatePenalty
public import Paley.Higher.ProductPairTests

import Mathlib.Tactic

/-!
Lift a finite sum of four different pair tests.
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
open Paley.Arithmetic AppendixAAdmissible Row5PunctureAndRuleCombinatorics
open ChartToOpenPathComparison Row5DetAndAltOpenPaths
open Row12AndRows911BulkMomentsPush Rows9And11And12OutlierSectorBridge Row12IndependentMarkBridge
open Rows7To12FromOpenWordCascadePush (Represents)
open SignedLines (PairInput PairExpr rep_x rep_mul)
open SignedLines.PairInput (unit)
open ProductPairs
open PairCert.Product WideCert.Product

noncomputable section

variable (ho : Rate)

theorem input_link (c : ℝ)
    (p : PairWord) (a : PairInput) :
    Link ho (testInput c a p) (fun x =>
      (∑ b, ⟪chart ho (old ho (a.words c) x),p.radialOp ho b (chart ho x)⟫) / 6) := by
  have h := PairWord.mixed_link ho (p := p) (a.represented c) (unit.represented c)
  have he : old ho (unit.words c) = chart ho := rfl
  simp_rw [he, (chart_projection ho).idem] at h
  exact h

def aug (x : Space ho) := augment ho (vertex.radial_weighted ho x)

theorem square_input (x : Space ho) :
    chart ho (old ho (comboMul localXCombo localXCombo) x) = aug ho x 3 := by
  have ha : chart ho * X ho = X ho := chart_left ho (realizes_promote rep_x)
  have h (z : Space ho) : chart ho (X ho z) = X ho z := by
    rw [← mul_apply_eq_comp, ha]
  have h₁ : X ho x = meanStep ho (vertex.radial_weighted ho x 0) :=
    (h x).symm.trans (vertex.radial_step_input ho x)
  rw [old_mul, mul_apply_eq_comp]
  change chart ho (X ho (X ho x)) = meanStep ho (meanStep ho (vertex.radial_weighted ho x 0))
  rw [h, ← h₁]
  exact (FourAxis.on_chart ho (X ho x) (h x)).symm

theorem base_input (x : Space ho) : aug ho x 0 = chart ho x := vertex.radial_weighted_zero ho x

theorem basic_link (i : Fin 4) (p : PairWord) :
    Link ho (basic cP i p) (fun x =>
      (∑ a, ⟪aug ho x i,p.radialOp ho a (chart ho x)⟫) / 6) := by
  have u (x : Space ho) : chart ho (old ho (unit.words cP) x) = aug ho x 0 :=
    vertex.radial_unit_input ho x
  have d (x : Space ho) : chart ho (old ho (PairInput.weight.words cP) x) = aug ho x 1 :=
    vertex.radial_weight_input ho x
  have e (x : Space ho) : chart ho (old ho (PairInput.step.words cP) x) = aug ho x 2 :=
    vertex.radial_step_input ho x
  fin_cases i
  · simpa only [u] using! input_link ho cP p unit
  · simpa only [d] using! input_link ho cP p PairInput.weight
  · simpa only [e] using! input_link ho cP p PairInput.step
  · have hf : Represents squareStep (comboMul localXCombo localXCombo) := rep_mul rep_x rep_x
    have h := PairWord.mixed_link ho hf (unit.represented cP) p
    simpa only [u, base_input, square_input] using! h

def inspect (x : Space ho) (a : Axis) (i : Fin 4) (p : PairWord) :=
  ⟪aug ho x i, p.radialOp ho a (chart ho x)⟫

theorem tests_link (t : Tests) :
    Link ho (matrix cP t) (fun x => (∑ a, readAt (inspect ho x a) t) / 6) := by
  have h := Link.sum t.support (fun r => (basic_link ho r.1 r.2).scale (t r))
  obtain ⟨hs,L,hr,he⟩ := h
  refine ⟨hs,L,hr,fun x => ?_⟩
  rw [he]
  simp only [readAt, Finsupp.linearCombination_apply, Finsupp.sum, smul_eq_mul,
    inspect, ← mul_div_assoc, Finset.mul_sum]
  rw [← Finset.sum_div, sum_comm]

end

end Paley.Higher.ProductTree
