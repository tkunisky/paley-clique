/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.MellinConferenceMarkedPoints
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
Reflection commutes with conference and transports all local counts.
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

variable {x : Vertex K ι}

theorem first_conf (x : V) (n : ℕ) : (Vertex.conf hq x).first (n + 1) = x.twist.first n := by
  simpa only [j, twist_twist] using first_j hq x.twist n

theorem first_twist_conf (x : V) (n : ℕ) :
    (Vertex.conf hq x).twist.first n = x.first (n + 1) :=
  first_ji hq x n

theorem last_twist_conf (x : V) (n : ℕ) :
    (Vertex.conf hq x).twist.last (n + 1) = x.last n :=
  last_ji hq x n

theorem last_conf (x : V) (n : ℕ) : (Vertex.conf hq x).last n = x.twist.last (n + 1) := by
  simpa only [j, twist_twist] using last_j hq x.twist n

theorem Stable.pos_mirror (h : x.Stable) (n : ℕ) :
    x.mirror.positive n = x.first (n + 1) := by
  rw [positive, h.atOne_mirror]
  rfl

theorem Stable.first_mirror (h : x.Stable) (n : ℕ) :
    x.mirror.first (n + 1) = x.positive n := by
  rw [← h.mirror.pos_mirror, h.twice]

section Symmetry
variable (h : x.Stable)
include h hq

theorem Stable.h_mirror {n : ℕ} (hn : n ≠ 0) (t : L n) :
    values (Vertex.conf hq x.mirror).rep n t + b ^ n * x.mirror.twist.far n =
      values (Vertex.conf hq x).mirror.rep n t + b ^ n * x.twist.far n := by
  rw [(h.conf hq).val_mirror, ← h_val hq _ hn, ← h_val hq _ hn, H, H]
  congr 1
  refine Fintype.sum_equiv (Equiv.subLeft 1) _ _ fun z ↦ ?_
  change _ = chi E (1 - t - (1 - z)) * values x.rep n (1 - z)
  rw [h.val_mirror, show 1 - t - (1 - z) = z - t by ring, chi_sub (extension_card hq hn)]

theorem Stable.conf_mirror : Vertex.conf hq x.mirror = (Vertex.conf hq x).mirror := by
  have he : [Vertex.conf hq x.mirror].Perm [(Vertex.conf hq x).mirror] := by
    refine ((Vanish.right x.twist).sub (Vanish.right x.mirror.twist)).unique
      (g := fun _ ↦ 0) (by simp [Vanish]) ?_
    intro n hn t _
    simp only [seriesAt_eq, List.map_singleton, List.sum_singleton, mul_zero, add_zero]
    linear_combination h.h_mirror hq hn t
  simpa using he

theorem Stable.last_twist_mirror (n : ℕ) : x.mirror.twist.last n = x.twist.last n := by
  have he : x.mirror.twist.atInf = x.twist.atInf := by
    refine psum_ext (roots_nonzero _) (roots_nonzero _) fun m hm ↦ ?_
    have ht := h.h_mirror hq hm 0
    rw [h.conf_mirror hq, add_right_inj, mul_right_inj' (pow_ne_zero m (Units.ne_zero _))] at ht
    rw [atInf, atInf, psum_roots, psum_roots]
    exact ht
  rw [last, he]
  rfl

theorem Stable.last_mirror (n : ℕ) : x.mirror.last n = x.last n := by
  rw [← last_twist_conf hq _ n, h.conf_mirror hq,
    (h.conf hq).last_twist_mirror hq, last_twist_conf]

theorem Stable.i_mirror : x.mirror.i = x.i := by
  rw [← last_zero, h.last_mirror hq, last_zero]

theorem Stable.p_mirror : x.mirror.p = x.p := by
  have he := (h.conf hq).last_twist_mirror hq 0
  rw [← h.conf_mirror hq, last_zero, last_zero] at he
  change (Vertex.ji hq x.mirror).i = (Vertex.ji hq x).i at he
  rw [i_ji, i_ji, h.i_mirror hq, add_left_inj] at he
  exact he

theorem Stable.neg_mirror (n : ℕ) : x.mirror.negative n = x.twist.first n := by
  rw [← pos_conf hq, h.conf_mirror hq, (h.conf hq).pos_mirror, first_conf]

theorem Stable.first_twist_mirror (n : ℕ) : x.mirror.twist.first n = x.negative n := by
  rw [← h.mirror.neg_mirror hq, h.twice]

theorem Stable.off_mirror : x.mirror.off = x.off := by
  rw [off, off, mass, mass, defect, defect, z, z, h.size_mirror, h.fixed_mirror,
    h.fixed_mirror, sub_self, sub_zero, h.i_mirror hq, h.p_mirror hq]
  ring

end Symmetry

end Vertex

end

end Paley.Arithmetic.MellinByConference.Curve.Convolution
