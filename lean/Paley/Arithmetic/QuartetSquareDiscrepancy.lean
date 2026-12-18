/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.QuartetSquarePreservation
public import Paley.Arithmetic.JacobiCubeDiscrepancy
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
import all Paley.Arithmetic.LegendreSymPower
import all Paley.Arithmetic.MellinConferenceSpectrum

/-!
The rank discrepancies double in the successor sum.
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

open MellinConstituents

namespace QuartetSquare

open MellinBlocks

theorem gap_step_zero (x : V) : ((step hq x).map fun y ↦ y.gap 0).sum = 2 * x.gap 0 := by
  simp only [gap_zero, sum_sub, List.sum_map_add, size_step]
  rw [total_list (step hq x) first finite_first,
    total_list (step hq x) (fun y ↦ y.twist.first) (fun y ↦ y.twist.finite_first)]
  simp only [first_step hq, first_twist_step hq, two_mul]
  rw [(j hq (j hq (j hq x))).finite_first.total_add (ji hq (ji hq (ji hq x))).finite_first,
    x.twist.finite_first.total_add x.twist.finite_first]
  simp only [total_first_j, total_first_ji, z_j, z_ji]
  ring

theorem gap_step_one (x : V) : ((step hq x).map fun y ↦ y.gap 1).sum = 2 * x.gap 1 := by
  simp only [gap_one, sum_sub, List.sum_map_add, defect_step hq _ one_ne_zero]
  rw [total_list (step hq x) positive finite_pos, total_list (step hq x) negative finite_neg]
  simp only [pos_step hq, neg_step hq,
    show (fun n ↦ x.positive (n - 1) + x.positive (n + 1)) =
      (fun n ↦ x.positive (n + 1) + x.positive (n - 1)) from funext fun _ ↦ add_comm ..,
    show (fun n ↦ x.negative (n - 1) + x.negative (n + 1)) =
      (fun n ↦ x.negative (n + 1) + x.negative (n - 1)) from funext fun _ ↦ add_comm ..,
    x.finite_neg.total_neighbours, x.finite_pos.total_neighbours]
  ring

theorem gap_step (x : V) (m : Fin 3) :
    ((step hq x).map fun y ↦ y.gap m).sum = 2 * x.gap m := by
  rcases three_cases m with rfl | rfl | rfl
  · exact gap_step_zero hq x
  · exact gap_step_one hq x
  have h := ((rev_perm hq x).map (fun y ↦ y.gap 0)).sum_eq
  simpa only [List.map_map, Function.comp_def, gap_step_zero hq, gap_rev_zero] using h

end QuartetSquare

end Vertex

end

end Paley.Arithmetic.MellinByConference.Curve.Convolution
