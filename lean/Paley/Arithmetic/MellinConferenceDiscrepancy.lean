/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.MellinConferenceRecords
import all Paley.Arithmetic.MellinPhaseAndMixed
import all Paley.Arithmetic.NecklaceLocalFourier
import all Paley.Arithmetic.NecklaceTwistedOrigin
import all Paley.Arithmetic.NecklaceKatzSealing
import all Paley.Arithmetic.MellinModTwoEuler
import all Paley.Arithmetic.FourierGeometricIrred
import WeilConjectures.WeilSheaf.ExtensionByZeroAdjunction
import WeilConjectures.WeilSheaf.StalkExtensionByZero
import all Paley.Arithmetic.MellinConferenceFourier
import all Paley.Arithmetic.MellinParityAndKatzMonodromy
import WeilConjectures.EtaleCohomology.Purity.RealSheaves.BoundaryStalkInvariantsUnconditional
import WeilConjectures.RepresentationTheory.WeilGroupBoundedExtension
import WeilConjectures.WeilSheaf.RealPurity
import WeilConjectures.WeilSheaf.BaseChangeField.Stalk
import WeilConjectures.WeilSheaf.BaseChangeField.Comparison
import WeilConjectures.WeilSheaf.FrobeniusTwistSubobject
import WeilConjectures.WeilSheaf.GeometricConstituentMono
import WeilConjectures.WeilSheaf.LisseFiltration
import WeilConjectures.WeilSheaf.CondensedModelWeil
import all Paley.Arithmetic.MellinConferenceGerms
import all Paley.Arithmetic.MellinConferenceSplitting
import all Paley.Arithmetic.MellinMixedMiddle
import all Paley.Arithmetic.MellinUniformRankBounds
import all Paley.Arithmetic.MellinRawCurvePerversity
import all Paley.Arithmetic.MellinMultConv
import all Paley.Arithmetic.LegendreIrreducibility
import WeilConjectures.DeligneLaumon.Reduction.QuasiFiniteMixed
import WeilConjectures.DeligneLaumon.AffineLine.CurvePunctualPart
import WeilConjectures.DeligneLaumon.Reduction.MixedLisseOpen
import Mathlib.Tactic

/-!
The difference between actual and recorded rank transforms by the dimension.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Arithmetic.MellinByConference.Curve.Convolution

open AlgebraicGeometry CategoryTheory WeilSheaf FiniteField
open QuadraticKummer NecklaceMC NecklaceSealing FourierGeom MellinMultConv
open NecklaceTwistedOrigin MellinModTwoEuler

noncomputable section

variable {K : Type} [Field K] [Fintype K] [Fact (ringChar K ≠ 2)]
attribute [local instance] extensionFintype extensionDecidableEq

local notation "E" => PadicAlgCl 2
local notation "L" n:max => galoisExtension K n
local notation "W" => LisseOnDenseOpen K 2
local notation "pt" => Spec (CommRingCat.of K)
local notation "Y" => affineLine K
local notation "i∞" => ProjectiveLine.infinityChart pt

open Limits LegendreSymPower MellinSheaf
local notation "T" => gmScheme K
local notation "π₀" => T ↘ pt
attribute [local instance 1100] CategoryTheory.instOverClass

variable {ι : E →+* ℂ}

open Splitting

local notation "q" => Fintype.card K
variable {D : LisseOnDenseOpen K 2}

open Recurrence Filter Topology Scheme.Hom Extension TameCurveBound

variable {u : Eˣ}

local notation "Q" => (Nat.card K : ℝ)
local notation "ρ" => (Q ^ ((1 : ℝ) / 2))
open scoped ComplexConjugate

variable {G : LisseOnDenseOpen K 2}

namespace Vertex

local notation "V" => Vertex K ι
local notation "b" => (halfTwist K 2 ι : E)
variable (hq : Fintype.card K % 4 = 1)

open MellinBlocks

theorem total_first_j (x : V) :
    total (j hq x).first = total x.first + (j hq x).z := by
  simpa only [first_j, first_zero] using (j hq x).finite_first.total_succ.symm

theorem total_first_ji (x : V) :
    total (ji hq x).first = total x.first - x.z := by
  have h := total_first_j hq (ji hq x)
  rw [j_ji] at h
  omega

theorem total_last_j (x : V) :
    total (j hq x).last = total x.last - x.i := by
  have h := total_first_ji hq x.rev
  have hr (y : V) : y.rev.first = y.last := funext y.first_rev
  rw [ji_rev, hr, hr, z_rev] at h
  exact h

theorem total_last_ji (x : V) :
    total (ji hq x).last = total x.last + (ji hq x).i := by
  have h := total_last_j hq (ji hq x)
  rw [j_ji] at h
  omega

theorem three_cases : ∀ m : Fin 3, m = 0 ∨ m = 1 ∨ m = 2 := by decide

theorem gap_twist (x : V) (m : Fin 3) : x.twist.gap m = x.gap m := by
  rcases three_cases m with rfl | rfl | rfl
  · rw [gap_zero, gap_zero, twist_twist, size_twist, add_comm]
  · rw [gap_one, gap_one, defect_twist _ one_ne_zero, funext x.pos_twist, funext x.neg_twist]
  rw [gap_two, gap_two, twist_twist, size_twist, add_comm]

theorem gap_conf (x : V) (m : Fin 3) : (conf hq x).gap m = x.gap m := by
  rcases three_cases m with rfl | rfl | rfl
  · rw [gap_zero, gap_zero, ← size_twist (conf hq x)]
    have hx : conf hq x = j hq x.twist := by rw [j, twist_twist]
    have h₁ : total (conf hq x).first = total x.twist.first + x.p + x.i - x.twist.i + x.z := by
      rw [hx, total_first_j, z_j]
      have e := mass_twist x
      unfold mass at e
      omega
    rw [h₁, show (conf hq x).twist = ji hq x from rfl, total_first_ji, size_ji]
    ring
  · rw [gap_one, gap_one, defect_conf, funext (pos_conf hq x), funext (neg_conf hq x),
      add_comm]
  rw [gap_two, gap_two, size_conf, show (conf hq x).twist = ji hq x from rfl,
    show conf hq x = j hq x.twist by rw [j, twist_twist], total_last_j, total_last_ji, i_ji]
  ring

theorem gap_rev_zero (x : V) : x.rev.gap 0 = x.gap 2 := by
  rw [gap_zero, gap_two, size_rev, ← rev_twist, funext x.first_rev, funext x.twist.first_rev]

include hq in
theorem gap_rev_one (x : V) : x.rev.gap 1 = x.gap 1 := by
  rw [gap_one, gap_one, defect, defect, size_rev, fixedAt_rev _ one_ne_zero, inv_one,
    funext x.pos_rev, funext (neg_rev hq x)]

variable {x : Vertex K ι}

include hq in
theorem Stable.gap_mirror_zero (h : x.Stable) : x.mirror.gap 0 = x.gap 1 := by
  rw [gap_zero, gap, data_rank, h.size_mirror, funext (h.first_twist_mirror hq)]
  have he : x.mirror.first = x.atCenter := by rw [first, h.atZero_mirror]; rfl
  rw [he]
  rfl

include hq in
theorem Stable.gap_mirror_two (h : x.Stable) : x.mirror.gap 2 = x.gap 2 := by
  rw [gap_two, gap_two, h.size_mirror, funext (h.last_mirror hq), funext (h.last_twist_mirror hq)]

theorem Quadratic.twist (h : x.Quadratic) : x.twist.Quadratic := by
  intro m
  rw [gap_twist, h m]

include hq in
theorem Quadratic.rev (h : x.Quadratic) : x.rev.Quadratic := by
  intro m
  rcases three_cases m with rfl | rfl | rfl
  · rw [gap_rev_zero, h]
  · rw [gap_rev_one hq, h]
  rw [← gap_rev_zero x.rev, rev_rev, h]

include hq in
theorem Quadratic.mirror (h : x.Quadratic) (hs : x.Stable) : x.mirror.Quadratic := by
  intro m
  rcases three_cases m with rfl | rfl | rfl
  · rw [hs.gap_mirror_zero hq, h]
  · rw [← hs.mirror.gap_mirror_zero hq, hs.twice, h]
  rw [hs.gap_mirror_two hq, h]

theorem Quadratic.conf (h : x.Quadratic) : (Vertex.conf hq x).Quadratic := by
  intro m
  rw [gap_conf, h]

theorem gap_step_zero (x : V) : ((step hq x).map fun y ↦ y.gap 0).sum = 2 * x.gap 0 := by
  simp only [gap_zero, sum_sub, List.sum_map_add, size_step]
  rw [total_list (step hq x) first finite_first,
    total_list (step hq x) (fun y ↦ y.twist.first) (fun y ↦ y.twist.finite_first)]
  simp only [first_step hq, first_twist_step hq, two_mul]
  rw [(j hq (j hq x)).finite_first.total_add (ji hq (ji hq x)).finite_first,
    x.twist.finite_first.total_add x.twist.finite_first, total_first_j, total_first_j,
    total_first_ji, total_first_ji, z_j, z_j, z_j, z_ji]
  ring

theorem gap_step_one (x : V) : ((step hq x).map fun y ↦ y.gap 1).sum = 2 * x.gap 1 := by
  simp only [gap_one, sum_sub, List.sum_map_add, defect_step hq _ one_ne_zero]
  rw [total_list (step hq x) positive finite_pos, total_list (step hq x) negative finite_neg]
  simp only [pos_step hq, neg_step hq, x.finite_neg.total_neighbours,
    x.finite_pos.total_neighbours]
  ring

theorem gap_step (x : V) (m : Fin 3) :
    ((step hq x).map fun y ↦ y.gap m).sum = 2 * x.gap m := by
  rcases three_cases m with rfl | rfl | rfl
  · exact gap_step_zero hq x
  · exact gap_step_one hq x
  have h := ((rev_perm hq x).map (fun y ↦ y.gap 0)).sum_eq
  simpa only [List.map_map, Function.comp_def, gap_step_zero hq, gap_rev_zero] using h

end Vertex

end

end Paley.Arithmetic.MellinByConference.Curve.Convolution
