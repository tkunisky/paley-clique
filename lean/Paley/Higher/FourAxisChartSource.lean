/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.FourAxisMarkAverage
public import Paley.Higher.Row23RootGather

import Mathlib.Tactic

/-!
The two weights and their first steps give the source vector.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Higher.FourAxis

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
open RadialTree (Inputs source meanStep)
open SignedLines (bundle)

noncomputable section

variable (ho : Rate)

theorem on_chart (x : Space ho) (hx : chart ho x = x) : meanStep ho x = X ho x :=
  T_chart ho x hx

def defect : Op ho := B ho 1 - X ho * X ho + (1/4 : ℝ) • 1

def chartSource (x : Inputs ho) : Column 4 (Space ho) :=
  WithLp.toLp 2 (bundle x (fun i => X ho (x i)))

theorem chartSource_eq (x : Inputs ho) (hx : ∀ i, chart ho (x i) = x i) :
    (chartSource ho x : Fin 4 → Space ho) = source ho x := by
  simp only [chartSource, WithLp.ofLp_toLp, source, on_chart ho _ (hx _)]

end

end Paley.Higher.FourAxis
