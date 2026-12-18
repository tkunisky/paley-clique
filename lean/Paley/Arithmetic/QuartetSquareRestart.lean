/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.QuartetSquareInsertion
public import Paley.Arithmetic.JacobiCubeRestart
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
Restart all six directions after a gap outside the stabilizer.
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
local notation "S" => StableVertex K ι
variable {v : StableVertex K ι} {a b c d e f : ℕ} {g : List DetLetter} {word : OpenPath}
variable (hp : ringChar K % 4 = 1)
open Radial (Typical)
open SquareAxis (Token Script project mark)
open AppendixAPreparation
variable {w' : Script}

open Third (bridge_run)

include hp in
theorem restart_square (h : x.Good) (hx : ready hq x) (hab : 0 < a + b)
    (hg : isOutsidePairStabGap g.reverse) :
    AllReady hq (run hq (insertBoth hq x a b) g) := by
  have hi := insert_good hq h hx a b
  have ht := last_eq hq h hx a b
  have hc : NewAxis hq ι (edge (lastBase hq x a b) (lastDegree a b)) :=
    ⟨_, _, start_last hq h hx a b, last_pos hab, rfl⟩
  have hr := (hi.run hq g).good
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · by_contra hn
    obtain ⟨u,n,t,hu,hm,he,-⟩ := hr.mel_factor hq hn
    exact hc.no_bridge hq (.inr (.inr ⟨u,n,hu,hm,rfl⟩)) (bridge_run hq hi hg ht he)
  · by_contra hn
    obtain ⟨s,t,hs,he⟩ := Third.not_ready hq hp hr hn
    exact hc.no_bridge hq (.inr (.inl hs)) (bridge_run hq hi hg ht he)
  by_contra hn
  obtain ⟨s,t,hs,he⟩ := not_ready hq hr hn
  exact hc.no_bridge hq (.inl hs) (bridge_run hq hi hg ht he)

theorem restart_three (h : x.Good) (hx : Third.ready hq x) (hab : 0 < a + b)
    (hg : isOutsidePairStabGap g.reverse) :
    AllReady hq (run hq (Third.insertBoth hq hp x a b) g) := by
  refine ⟨Third.restart_three hq hp h hx hab hg, ?_⟩
  have hi := Third.insert_good hq hp h hx a b
  by_contra hn
  obtain ⟨s,t,hs,he⟩ := not_ready hq (hi.run hq g).good hn
  exact hs.separate hq (.inr (.inl ⟨_, _, Third.start_last hq hp h hx a b, last_pos hab, rfl⟩))
    (bridge_run hq hi hg (Third.last_eq hq hp h hx a b) he)

include hp in
theorem restart_two (h : x.Good) (hx : Vertex.ready hq x) (hab : 0 < a + b)
    (ht : PreparedAll x.data (.mellin a b :: (g.map .det ++ word)))
    (hg : isOutsidePairStabGap g.reverse) :
    AllReady hq (run hq (Vertex.insertBoth hq x a b) g) := by
  refine ⟨Third.restart_two hq hp h hx hab ht hg, ?_⟩
  have hi := h.insertBoth hq hx a b
  by_contra hn
  obtain ⟨s,t,hs,he⟩ := not_ready hq (hi.run hq g).good hn
  exact hs.separate hq (.inr (.inr ⟨_, _, Vertex.start_last hq h hx a b, last_pos hab, rfl⟩))
    (bridge_run hq hi hg (Vertex.last_eq hq h hx a b) he)

end QuartetSquare

end Vertex

end

end Paley.Arithmetic.MellinByConference.Curve.Convolution
