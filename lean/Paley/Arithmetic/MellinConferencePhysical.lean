/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.MellinConferenceDeterministic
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
All four parabolic tests are middle dimensions after a change of variables.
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

variable {x : Vertex K ι}

theorem Good.para0 (h : x.Good) :
    0 ≤ x.data.eval (parabolic (evenSign 0)) := by
  rw [h.quad.parabolic]
  exact Int.natCast_nonneg _

theorem Good.para2 (h : x.Good) :
    0 ≤ x.data.eval (parabolic (evenSign 2)) := by
  have H := h.twist.para0
  rw [eval_parabolic, Arithmetic.tt, h.twist.quad.rank, data_extra, size_twist, off_twist,
    data_head, data_head, data_head] at H
  rw [eval_parabolic, Arithmetic.tt, h.quad.rank, data_extra, data_head, data_head, data_head]
  change 0 ≤ x.size + x.off - (x.twist.first 0 + x.twist.atCenter 0 + x.twist.last 0) at H
  rw [atCenter, atOne_twist] at H
  exact H

include hq in
theorem Good.para1 (h : x.Good) :
    0 ≤ x.data.eval (parabolic (evenSign 1)) := by
  have H := (h.mirror hq).para2
  rw [eval_parabolic, Arithmetic.tt, (h.mirror hq).quad.rank, data_extra, h.stable.size_mirror,
    h.stable.off_mirror hq, data_head, data_head, data_head] at H
  rw [eval_parabolic, Arithmetic.tt, h.quad.rank, data_extra, data_head, data_head, data_head]
  change 0 ≤ x.size + x.off -
    (x.mirror.twist.first 0 + x.mirror.atCenter 0 + x.mirror.twist.last 0) at H
  rw [h.stable.first_twist_mirror hq, h.stable.last_twist_mirror hq, atCenter,
    h.stable.atOne_mirror, add_comm (x.negative 0)] at H
  exact H

include hq in
theorem Good.para3 (h : x.Good) :
    0 ≤ x.data.eval (parabolic (evenSign 3)) := by
  have H := (h.rev hq).para1 hq
  rw [eval_parabolic, Arithmetic.tt, (h.rev hq).quad.rank, data_extra, size_rev,
    off_rev hq, data_head, data_head, data_head] at H
  rw [eval_parabolic, Arithmetic.tt, h.quad.rank, data_extra, data_head, data_head, data_head]
  change 0 ≤ x.size + x.off - (x.rev.first 0 + x.rev.negative 0 + x.rev.twist.last 0) at H
  rw [first_rev, neg_rev hq, ← rev_twist, last_rev] at H
  change 0 ≤ x.size + x.off - (x.twist.first 0 + x.negative 0 + x.last 0)
  omega

include hq in
theorem Good.cofactor (h : x.Good) : Cofactor x.data := by
  have hn := data_nonnegative h.extra.le
  refine ⟨hn, h.quad.balanced, x.data_extra.symm ▸ h.extra, fun j ↦ ?_⟩
  rw [physTest]
  split
  · rename_i hj
    generalize (⟨j, hj⟩ : Fin 4) = a
    fin_cases a
    · exact h.para0
    · exact h.para1 hq
    · exact h.para2
    · exact h.para3 hq
  apply MonodromyRecord.eval_nonneg hn
  rintro (_ | ⟨i,c,_ | n⟩)
  · exact le_rfl
  · simp only
    split <;> decide
  exact le_rfl

end Vertex

end

end Paley.Arithmetic.MellinByConference.Curve.Convolution
