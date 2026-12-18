/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.QuartetSquareMovingPoint
public import Paley.Arithmetic.JacobiCubeComparison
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
Keep the off-center witness away from every fresh root during preparation.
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

open Ordinary

namespace QuartetSquare

open MellinBlocks AppendixAAdmissible

variable {x y : Vertex K ι} {t a c d : K} {P : K → Prop}

structure Witness (P : K → Prop) (x : V) : Prop where
  reg : Region P
  point : ∃ t, P t ∧ 0 < depth t 0 x

theorem Witness.visible (h : Witness P x) : Visible x := by
  obtain ⟨hr,t,ht,he⟩ := h
  exact ⟨t, ⟨hr.nz ht, hr.ne ht⟩, he⟩

theorem Witness.paint (h : Witness P x) (ha : ¬P a) (g : x.Paint a y) : Witness P y := by
  obtain ⟨hr,t,ht,he⟩ := h
  have hn : t ≠ a := by rintro rfl; contradiction
  have h₁ : plus y t 0 = plus x t 0 :=
    congrFun (height_mask (ι := ι) hn g) _
  have h₂ : minus y t = minus x t := by
    apply height_mask hn
    rw [twistAt_congr y.pure (x.pure.atRoot a) g, (x.pure.commute t a).1]
  exact ⟨hr, t, ht, by rw [depth, h₁, h₂]; exact he⟩

include hq in
theorem witness_seed (h : x.Seed a c d) (hr : Region P) (h₀ : P a) (ha : a ≠ c) (hb : a ≠ d)
    (hc : c ≠ d) :
    Witness P x := by
  have e : minus x a 0 = 1 := by
    rw [minus, height, opposite_card, Third.seed_opp_rank hq h ha hb hc]
    norm_num
  refine ⟨hr, a, h₀, ?_⟩
  rw [depth, e]
  exact add_pos_of_nonneg_of_pos (height_nonneg ..) (by decide)

theorem Witness.twist (h : Witness P x) : Witness P x.twist := by
  obtain ⟨hr, t, ht, he⟩ := h
  exact ⟨hr, t, ht, by rw [depth_twist _ (hr.nz ht)]; exact he⟩

include hq

theorem Witness.rev (h : Witness P x) : Witness P x.rev := by
  obtain ⟨hr, t, ht, he⟩ := h
  exact ⟨hr, _, hr.inv ht, by
    rw [depth_rev hq _ (inv_ne_zero (hr.nz ht)), inv_inv]; exact he⟩

theorem Witness.conf (h : Witness P x) : Witness P (Vertex.conf hq x) := by
  obtain ⟨hr, t, ht, he⟩ := h
  exact ⟨hr, t, ht, by rw [depth_conf]; exact he⟩

theorem Witness.mirror (h : Witness P x) (hs : x.Stable) : Witness P x.mirror := by
  obtain ⟨hr, t, ht, he⟩ := h
  exact ⟨hr, _, hr.sub ht, by rw [depth_mirror hq hs, sub_sub_cancel]; exact he⟩

theorem Witness.rename (h : Witness P x) (hs : x.Stable) (w : List Bool) :
    Witness P (x.rename w) := by
  induction w generalizing x with
  | nil => exact h
  | cons i w ih =>
    cases i
    · exact ih (h.mirror hq hs) hs.mirror
    exact ih (h.rev hq) hs.rev

theorem Witness.move (h : Witness P x) (hs : x.Stable) (d : DetLetter) :
    Witness P (Vertex.move hq x d) := by
  cases d with
  | mask u v =>
    have he : Witness P (if u then x.twist else x) ∧ Stable (if u then x.twist else x) := by
      cases u
      · exact ⟨h,hs⟩
      exact ⟨h.twist,hs.twist⟩
    cases v
    · exact he.1
    exact (he.1.mirror hq he.2).twist.mirror hq he.2.mirror.twist
  | perm π => exact h.rename hq hs _
  | confStep => exact h.conf hq

theorem Witness.run (h : Witness P x) {u : List (Op K)} (hs : Sequence hq x u y)
    (hu : ∀ t, Op.root t ∈ u → ¬P t) : Witness P y := by
  induction hs with
  | nil => exact h
  | cons p _ ih =>
    refine ih ?_ (fun t ht ↦ hu _ (List.mem_cons_of_mem _ ht))
    cases p with
    | det hg d => exact h.move hq hg d
    | root _ g => exact h.paint (hu _ List.mem_cons_self) g

end QuartetSquare

end Vertex

end

end Paley.Arithmetic.MellinByConference.Curve.Convolution
