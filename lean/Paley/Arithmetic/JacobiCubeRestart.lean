/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.JacobiCubePrepare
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
Restart both pairs of Mellin axes after a gap outside the stabilizer.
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

namespace Third

open MellinBlocks
open AppendixAAdmissible AppendixACofactor AppendixAPermTransport StabilizerStripping

variable {x y : Vertex K ι} {P R : Frame} {m n : ℕ} {w : List (Fin 4)}
variable {r s : MonodromyRecord}
local notation "S" => StableVertex K ι
variable {v : StableVertex K ι} {a b c d : ℕ} {g : List DetLetter} {word : OpenPath}
variable (hp : ringChar K % 4 = 1)
open Radial (Typical)
open Radial (Token Script project mark)
open AppendixAPreparation
variable {w' : Script}

theorem bridge_run (h : x.Good) (hg : isOutsidePairStabGap g.reverse)
    {u v : Bool} (he : x.data = (Frame.axis u).put r)
    (hf : (run hq x g).data = (Frame.axis v).put s) :
    Frame.Bridge ((Frame.axis u).thenDo (Frame.source g)) (Frame.axis v)
      r s (Frame.letters g) := by
  apply Frame.from_gap hg
  · rw [← he]
    exact (h.cofactor hq).2.1
  · intro i _
    rw [← he, ← (h.run hq (g.take i)).data]
    exact ((h.run hq (g.take i)).good.cofactor hq).2.2.2
  rw [← he, ← (h.run hq g).data, hf]

theorem restart_three (h : x.Good) (hx : ready hq x) (hab : 0 < a + b)
    (hg : isOutsidePairStabGap g.reverse) :
    AllReady hq (run hq (insertBoth hq hp x a b) g) := by
  have hi := insert_good hq hp h hx a b
  have ht := last_eq hq hp h hx a b
  have hc : CubicAxis hq ι (edge (lastBase hq hp x a b) (lastDegree a b)) :=
    ⟨_, _, start_last hq hp h hx a b, last_pos hab, rfl⟩
  constructor
  · by_contra hn
    obtain ⟨u,n,t,hu,hm,he,-⟩ := (hi.run hq g).good.mel_factor hq hn
    exact hc.no_bridge hq (.inr ⟨u,n,hu,hm,rfl⟩) (bridge_run hq hi hg ht he)
  by_contra hn
  obtain ⟨s,t,hs,he⟩ := not_ready hq hp (hi.run hq g).good hn
  exact hc.no_bridge hq (.inl hs) (bridge_run hq hi hg ht he)

include hp in
theorem restart_two (h : x.Good) (hx : Vertex.ready hq x) (hab : 0 < a + b)
    (ht : PreparedAll x.data (.mellin a b :: (g.map .det ++ word)))
    (hg : isOutsidePairStabGap g.reverse) :
    AllReady hq (run hq (Vertex.insertBoth hq x a b) g) := by
  have hi := h.insertBoth hq hx a b
  have hr := hi.run hq g
  constructor
  · refine prepared_next hq h hx hab ht.signed hg hr.good ?_ hr.data.symm
    intro i _
    have hj := hi.run hq (g.take i)
    rw [← hj.data]
    exact (hj.good.cofactor hq).2.2.2
  by_contra hn
  obtain ⟨s,t,hs,he⟩ := not_ready hq hp hr.good hn
  exact hs.separate hq (.inr ⟨_, _, Vertex.start_last hq h hx a b, last_pos hab, rfl⟩)
    (bridge_run hq hi hg (Vertex.last_eq hq h hx a b) he)

end Third

end Vertex

end

end Paley.Arithmetic.MellinByConference.Curve.Convolution
