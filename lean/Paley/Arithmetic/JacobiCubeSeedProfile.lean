/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.JacobiCubeSeedRoots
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
Defects and the cumulative profile of the signed cubic image.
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

namespace Third

variable {x y : Vertex K ι} {a c d : K}

theorem nonneg (x : V) (t : K) : 0 ≤ x.defect t :=
  sub_nonneg.mpr (Int.ofNat_le.mpr (rk_le _ _))

theorem pos {t : K} (ht : t ≠ 0) (hx : 0 < x.defect t) (hy : y ∈ step hq x) :
    0 < y.defect t := by
  have h : x.defect t ≤ ((step hq y).map fun z ↦ z.defect t).sum := by
    refine List.single_le_sum ?_ _ (List.mem_map_of_mem (f := fun z ↦ z.defect t) (step_back hq hy))
    intro i hi
    obtain ⟨z, _, rfl⟩ := List.mem_map.mp hi
    exact nonneg _ _
  rw [defect_step hq _ ht] at h
  omega

include hq in
theorem lower_le (x : V) (t : K) :
    ((lower ι (stalkRoots x t)).card : ℤ) ≤ x.defect t := by
  rw [stalkRoots, ((pair hq x).flip.finite t).smaller, Multiset.card_map,
    show rootsOf (stalkAt (twistAt t (conf hq x).rep) t) = opp (conf hq x) t from rfl,
    opp, opposite_card, ← defect_conf hq, defect, fixedAt, size]
  have := lineRank_opposite (conf hq x).rep t
  omega

theorem cum_step (x : V) (z : ℤ) :
    ((step hq x).map fun y ↦ y.cumulative z).sum =
      x.cumulative (z - 3) + x.cumulative (z + 3) := by
  suffices h : ((step hq x).map fun y ↦ y.cumulative z).sum =
      (ji hq (ji hq (ji hq x))).cumulative z + (j hq (j hq (j hq x))).cumulative z by
    rw [h, cum_ji, cum_ji, cum_ji, cum_j, cum_j, cum_j,
      show z - 1 - 1 - 1 = z - 3 by ring, show z + 1 + 1 + 1 = z + 3 by ring]
  cases z with
  | negSucc n => exact (first_step hq x n).trans (add_comm ..)
  | ofNat n =>
    simp only [cumulative, sum_sub, mass_step, last_step, mass_ji, mass_j]
    ring

open MellinBlocks AppendixAAdmissible AppendixACofactor AppendixAPermTransport StabilizerStripping
open MonodromyRecord AppendixAPreparation AppendixAWeil AppendixAWeil.QuadraticVariation

theorem seed_z (h : x.Seed a c d) : ((step hq x).map z).sum = 3 := by
  have e := cum_step hq x (-1)
  have hz : (fun y : V ↦ y.cumulative (-1)) = z := funext first_zero
  rw [hz, ← h.good.quad.cdf, h.data,
    show (-1 - 3 : ℤ) = -((3 : ℕ) + 1 : ℤ) by norm_num, cdf_first,
    show (-1 + 3 : ℤ) = ((2 : ℕ) : ℤ) by norm_num, cdf_last] at e
  rw [e]
  decide

end Third

end Vertex

end

end Paley.Arithmetic.MellinByConference.Curve.Convolution
