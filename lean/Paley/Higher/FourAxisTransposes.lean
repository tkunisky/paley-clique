/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.FourAxisCross
import all Paley.FreeProb.Rows7To12FromOpenWordCascade
import all Paley.Arithmetic.Toolkit.AdmissiblePaths
import all Paley.Tree.FreeProductRealization
import all Paley.Tree.FreeProductProjection
import all Paley.Tree.CliqueStateFaces
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
import all Paley.FreeProb.Rows7To12ModelComparisons
import all Paley.FreeProb.Rows7To12UnconditionalComparison

import Mathlib.Tactic

/-!
Products and adjoints of arbitrary four-axis combinations.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Higher.FourAxis

open Paley.Arithmetic AppendixAAdmissible AppendixAL2
open MellinByConference.Curve.Convolution.Vertex
open MellinBlocks.Radial (Token Script project extent)
open Paley.FreeProb Row5PunctureAndRuleCombinatorics Row5DetAndAltOpenPaths Row5SineDiagonalization
open AmalgamatedCentering Row10AndRow7OpenWordBridge ChartToOpenPathComparison
open Rows6And8And10ChartBridge QuartetFreeMoments
open Rows9And11And12OutlierSectorBridge CliqueFrameArithmeticBridge
open Paley.Tree Paley.Quartet Filter Topology Matrix
open scoped RealInnerProductSpace Matrix
open AppendixACofactor MonodromyRecord Row5PureCovariantMarginalClosure
open Row5DetRuleAndCenterComplete
open scoped Matrix.Norms.Elementwise
open SignedLines (Color Axis Marks maskLetters rot frame edge edges edge_nf edges_nf frame_gap
  frames_separate frame_cover pull Along axis_stabilizer edge_stabilizer frame_mask Tracks Position
  Outward first second pairAxis along_iff along_pair first_ne axis_ext Label relabel relabel_along
  relabel_pair relabel_mul onLines axis axis_along axis_mul axis_surjective labels_card
  label_sum scalar_sum sum_branch sum_axis site sum_positions)
open Finset

noncomputable section

attribute [local instance] instPrime
open UniformSpace

variable (ho : Rate)

open SignedLines (adj_rem selfPart)

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
variable {A B D : Family} {L N : Combo}

def transposeCombo (L : Combo) : Combo := L.map fun t => (t.1, adj t.2)

theorem run_transpose (hq : Fintype.card K % 4 = 1) (L : Combo) :
    runCombo K hq (transposeCombo L) = (runCombo K hq L)ᵀ := by
  induction L <;> simp_all only [transposeCombo, List.map_cons, List.map_nil, runCombo_cons,
    runCombo_nil, transpose_zero, transpose_add, transpose_smul, eval_transpose]

theorem realizes_adj (h : Realizes A L) : Realizes (fun p => (A p)ᵀ) (transposeCombo L) := by
  obtain ⟨R, a, c, hr, hc', ha, he⟩ := h
  refine ⟨R,a,c,hr,hc',ha,?_⟩
  intro p _ hp
  obtain ⟨⟨h₁,h₂⟩,h₃⟩ := he p hp
  refine ⟨⟨?_,?_⟩, matOpNormLe_transpose h₃⟩
  · rw [run_transpose]
    have h := adj_rem h₁
    rw [transpose_sub, localTorusExt, transpose_mul, transpose_mul, transpose_transpose,
      ← Matrix.mul_assoc] at h
    exact h
  · rw [run_transpose]
    exact matOpNormLe_transpose h₂

theorem realizes_mul (h : Realizes A L) (g : Realizes B N) :
    Realizes (fun p => A p * B p) (times L N) := by
  obtain ⟨R,a,c,hr,hc',ha,he⟩ := h
  obtain ⟨S,b,d,hs,hd,hb,hf⟩ := g
  have hc0 := zero_le_one.trans hc'
  have hd0 := zero_le_one.trans hd
  refine ⟨R*d+c*S,c*d,c*d,by positivity,one_le_mul_of_one_le_of_one_le hc' hd, le_rfl,?_⟩
  intro p _ hp
  obtain ⟨h₁,h₂⟩ := he p hp
  obtain ⟨g₁,g₂⟩ := hf p hp
  exact ⟨(h₁.mono le_rfl ha).mul (g₁.mono le_rfl hb) g₂, matOpNormLe_mul h₂ g₂⟩

theorem op_transpose (L : Combo) (x y : Space ho) :
    ⟪op ho L x, y⟫ = ⟪x, op ho (transposeCombo L) y⟫ := by
  refine (dense ho).induction_on x (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro a
  refine (dense ho).induction_on y (isClosed_eq (by fun_prop) (by fun_prop)) ?_
  intro b
  rw [op_vec, op_vec]
  refine tendsto_nhds_unique (inner_limit ho _ _) ((inner_limit ho _ _).congr ?_)
  intro n
  simp only [Subalgebra.coe_mul, Pi.mul_apply, elt, ev, run_transpose, transpose_mul,
    Matrix.mul_assoc]

theorem link_self (h : Realizes A L) :
    Link ho (fun p => selfPart (A p)) (fun x => ⟪x,op ho L x⟫) := by
  refine ⟨?_,_,rep_scale (1/2) (rep_add h (realizes_adj h)),?_⟩
  · intro p _ hp
    change (selfPart (A p)).IsHermitian
    rw [selfPart, isHermitian_iff_isSymm, IsSymm, transpose_smul, transpose_add,
      transpose_transpose, add_comm]
  · intro x
    rw [op_scale, op_append, _root_.smul_apply, _root_.add_apply, real_inner_smul_right,
      inner_add_right, ← op_transpose, real_inner_comm x (op ho L x)]
    ring

theorem link_cross (h : Realizes A L) (g : Realizes D N) :
    Link ho (fun p => selfPart ((A p)ᵀ * D p)) (fun x => ⟪op ho L x, op ho N x⟫) := by
  have he := link_self ho (realizes_mul (realizes_adj h) g)
  simp_rw [op_mul, mul_apply_eq_comp, ← op_transpose] at he
  exact he

end

end Paley.Higher.FourAxis
