/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.QuartetSquareDistinction
public import Paley.Arithmetic.MellinConferenceMoves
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
A visible moving point survives the deterministic letters.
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

open MellinBlocks AppendixAAdmissible AppendixACofactor AppendixAPermTransport StabilizerStripping
variable {x : Vertex K ι} {t a c d : K}

theorem plus_rev (x : V) (ht : t ≠ 0) (n : ℕ) :
    plus x.rev t n = plus x t⁻¹ n := by
  have h : stalkRoots x.rev t = stalkRoots x t⁻¹ := by
    refine psum_ext (roots_nonzero _) (roots_nonzero _) fun i _ ↦ ?_
    rw [stalkRoots, stalkRoots, psum_roots, psum_roots, stalkAt, stalkAt,
      ← rational, ← rational, rev_val _ _ ((map_ne_zero _).mpr ht), map_inv₀]
  rw [plus, h]
  rfl

include hq in
theorem depth_rev (x : V) (ht : t ≠ 0) (n : ℕ) :
    depth t n x.rev = depth t⁻¹ n x := by
  rw [depth, plus_rev _ ht, ← plus_j hq _ ht, j_rev, plus_rev _ ht,
    ji, plus_twist _ (inv_ne_zero ht), plus_conf, depth]

theorem plus_mirror (hs : x.Stable) (t : K) (n : ℕ) :
    plus x.mirror t n = plus x (1-t) n := by
  have h : stalkRoots x.mirror t = stalkRoots x (1-t) := by
    refine psum_ext (roots_nonzero _) (roots_nonzero _) fun i _ ↦ ?_
    rw [stalkRoots, stalkRoots, psum_roots, psum_roots, stalkAt, stalkAt,
      ← rational, ← rational, hs.val_mirror, map_sub, map_one]
  rw [plus, h]
  rfl

include hq in
theorem depth_mirror (hs : x.Stable) (t : K) (n : ℕ) :
    depth t n x.mirror = depth (1-t) n x := by
  rw [depth, plus_mirror hs, ← plus_conf hq, hs.conf_mirror hq, plus_mirror (hs.conf hq),
    plus_conf, depth]

include hq in
theorem visible_seed (h : x.Seed a c d) (h₀ : away a) (ha : a ≠ c) (hb : a ≠ d) (hc : c ≠ d) :
    Visible x := by
  have e : minus x a 0 = 1 := by
    rw [minus, height, opposite_card, Third.seed_opp_rank hq h ha hb hc]
    norm_num
  refine ⟨a, h₀, ?_⟩
  rw [depth, e]
  exact add_pos_of_nonneg_of_pos (height_nonneg ..) (by decide)

theorem Visible.twist (h : Visible x) : Visible x.twist := by
  obtain ⟨t, ht, he⟩ := h
  exact ⟨t, ht, by rw [depth_twist _ ht.1]; exact he⟩

include hq

theorem Visible.rev (h : Visible x) : Visible x.rev := by
  obtain ⟨t, ht, he⟩ := h
  exact ⟨_, away_inv ht, by rw [depth_rev hq _ (inv_ne_zero ht.1), inv_inv]; exact he⟩

theorem Visible.conf (h : Visible x) : Visible (Vertex.conf hq x) := by
  obtain ⟨t, ht, he⟩ := h
  exact ⟨t, ht, by rw [depth_conf]; exact he⟩

theorem Visible.mirror (h : Visible x) (hs : x.Stable) : Visible x.mirror := by
  obtain ⟨t, ht, he⟩ := h
  exact ⟨_, away_sub ht, by rw [depth_mirror hq hs, sub_sub_cancel]; exact he⟩

theorem Visible.rename (h : Visible x) (hs : x.Stable) (w : List Bool) :
    Visible (x.rename w) := by
  induction w generalizing x with
  | nil => exact h
  | cons i w ih =>
    cases i
    · exact ih (h.mirror hq hs) hs.mirror
    exact ih (h.rev hq) hs.rev

theorem Visible.move (h : Visible x) (hs : x.Stable) (d : DetLetter) :
    Visible (Vertex.move hq x d) := by
  cases d with
  | mask u v =>
    have he : Visible (if u then x.twist else x) ∧ Stable (if u then x.twist else x) := by
      cases u
      · exact ⟨h,hs⟩
      exact ⟨h.twist,hs.twist⟩
    cases v
    · exact he.1
    exact (he.1.mirror hq he.2).twist.mirror hq he.2.mirror.twist
  | perm π => exact h.rename hq hs _
  | confStep => exact h.conf hq

end QuartetSquare

end Vertex

end

end Paley.Arithmetic.MellinByConference.Curve.Convolution
