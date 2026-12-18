/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.QuartetSquareSegment
public import Paley.Arithmetic.JacobiCubePrior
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
An oriented square segment supplies the predecessor used by the small comparisons.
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
variable (hq : Fintype.card K % 4 = 1)

open MellinConstituents

namespace QuartetSquare

open MellinBlocks
open AppendixAAdmissible AppendixACofactor AppendixAPermTransport StabilizerStripping

variable {x y : Vertex K ι} {P R : Frame} {m n : ℕ} {w : List (Fin 4)}
variable {r s : MonodromyRecord}

theorem Start.orient (hx : Start hq x) (hm : 0 < m) (P : Frame) :
    ∃ u f, SquareAxis.Active u (m+1) ∧ P.put (edge x m) = orient u P.place (P.bits 1) f := by
  let σ := P.perm.trans (Equiv.swap 1 P.place)
  have h1 : σ 1 = 1 := Equiv.swap_apply_right ..
  have hσ : σ.trans (Equiv.swap 1 P.place) = P.perm := by
    ext i
    simp only [σ, Equiv.trans_apply, Equiv.swap_apply_self]
  have hs : σ.symm 1 = 1 := by rw [Equiv.symm_apply_eq, h1]
  have hφ : (fun i => P.bits (σ.symm i)) = orientFlip (P.bits 1) (P.bits (σ.symm 0)) := by
    simpa only [hs] using eq_orientFlip_of_evenFlip (evenFlip_comp P.even σ.symm)
  obtain ⟨a,ha⟩ : ∃ a, opTwist (edge x m) σ (fun _ ↦ false) = (Frame.spin a).put (edge x m) := by
    rcases perm_fix_one h1 with e|e
    · exact ⟨false, by rw [e, opTwist_one]; simp [Frame.spin, Frame.axis_put]⟩
    exact ⟨true, by rw [e]; rfl⟩
  refine ⟨edge (x.turnOver a) m, P.bits (σ.symm 0),
    (hx.turnOver hq a).active hq hm, ?_⟩
  rw [hx.edge_turn hq, ← ha, orient_eq_opTwist, ← hφ, opTwist_opTwist, hσ, Frame.put]
  simp only [Equiv.symm_apply_apply, Bool.false_xor]

theorem Start.earlier (hx : Start hq x) (hm : 0 < m)
    (h : Frame.Segment (P.put (edge x m)) s w)
    (hf : ∀ a, w.head? = some a → ¬P.fixes a) : SquareAxis.Earlier s := by
  obtain ⟨u, f, hu, hu'⟩ := hx.orient hq hm P
  rw [hu'] at h
  exact ⟨u, m+1, P.place, P.bits 1, f, w, hu, hf, h.red, h.legal, h.eqn⟩

theorem Start.prior (hx : Start hq x) (hm : 0 < m)
    (h : Frame.Segment (P.put (edge x m)) s w) : SquareAxis.Earlier s := by
  induction w generalizing x P with
  | nil => exact hx.earlier hq hm h (by simp)
  | cons a w ih =>
    by_cases ha : P.fixes a
    · obtain ⟨z, -, hz, he⟩ := hx.slide hq m ha
      exact ih hz (h.tail he)
    exact hx.earlier hq hm h (by simpa using ha)

end QuartetSquare

end Vertex

end

end Paley.Arithmetic.MellinByConference.Curve.Convolution
