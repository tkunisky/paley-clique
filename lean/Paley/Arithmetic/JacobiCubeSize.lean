/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.JacobiCubeOuterCounts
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
Rank growth is a sum with coefficients one, two, three, two, one.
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

theorem size_step (x : V) : ((step hq x).map size).sum =
    2 * x.size + 3 * x.p + 2 * ((j hq x).p + (ji hq x).p) +
      (j hq (j hq x)).p + (ji hq (ji hq x)).p := by
  obtain ⟨G, P, R, h⟩ := (x.marked.mask 1).triple hq x.pure
  obtain ⟨hz, hi, hmid⟩ := inner_counts hq x h.first
  obtain ⟨hz', hi', hmid'⟩ := outer_counts hq x h.first
  rw [z_ji hq] at hz
  rw [i_j hq] at hi
  rw [z_ji hq, z_ji hq] at hz'
  rw [i_j hq, i_j hq] at hi'
  have hg := mask_rank x.pure x.marked.protected h.first.inside
  have hp := mask_rank h.first.inside.right h.first.inside.keep h.first.outside
  have hr := mask_rank h.first.outside.right h.first.outside.keep h.last
  have h0 := defect_pair h.first.inside 0
  rw [rk_twistAt, lineRank_mask zero_ne_one] at h0
  have h1 := defect_pair h.first.outside 1
  rw [rk_twistAt, lineRank_mask one_ne_zero] at h1
  have h2 := defect_pair h.first.inside 1
  rw [rk_twistAt] at h2
  have h3 := defect_pair h.first.outside 0
  rw [rk_twistAt] at h3
  have h4 := defect_pair h.last 1
  rw [rk_twistAt, lineRank_mask one_ne_zero] at h4
  have h5 := last_count x h
  have he := defect_step hq x one_ne_zero
  simp only [defect, sum_sub, fixedAt_step hq x one_ne_zero h] at he
  simp only [fixedAt] at he
  unfold z fixedAt at hz hz'
  unfold i at hi hi'
  unfold size p at *
  omega

end Third

end Vertex

end

end Paley.Arithmetic.MellinByConference.Curve.Convolution
