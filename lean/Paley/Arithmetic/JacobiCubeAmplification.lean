/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.JacobiCubeWalk
public import Paley.Arithmetic.RadialDegrees
public import Paley.Arithmetic.MellinConferenceComparison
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
Three protected points keep the comparison column at rank at least two.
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
open Radial (multiplicity amplification extent)

variable {U : K → Prop} {e : ℤ}

theorem four_triple (hg : x.Good) (hx : AllReady hq x) (h : x.Triple U e) (a b c d : ℕ) :
    (insertFour hq hp x a b c d).Triple U
      (((a : ℤ) + 1) * (b + 1) * ((c + 1) * (d + 1)) * e) := by
  have := h.pos
  refine ⟨h.reg, by positivity, h.pts.mono fun t ht hs ↦ ⟨hs.1, ?_⟩⟩
  rw [insertFour, defect_insertBoth hq hp (hg.insertBoth hq hx.1 a b)
    (intermediate hq hp hg hx a b) c d ht.1, Vertex.defect_insertBoth hq hx.1 a b ht.1, hs.2]
  ring

variable {hq : Fintype.card K % 4 = 1} {hp : ringChar K % 4 = 1}

theorem Walk.triple (j : Walk hq hp x w' y) (h : x.Triple U e) :
    y.Triple U (amplification w' * e) := by
  induction j generalizing e with
  | nil => simpa [amplification]
  | @det x y d w hg _ ih =>
    simpa [amplification, Radial.multiplicity] using ih (h.move hq d)
  | @ord x y n w hg hx _ ih =>
    have he : (oray hq ⟨x,hg.stable⟩ n).val.Triple U ((n + 1 : ℤ) * e) := by
      have := h.pos
      refine ⟨h.reg, by positivity, h.pts.mono fun t ht hp ↦ ⟨hp.1, ?_⟩⟩
      rw [defect_oray hq hx n ht, hp.2]
    have hc := ih he
    simp only [amplification, List.map_cons, List.prod_cons, Radial.multiplicity,
      Nat.cast_mul, Nat.cast_add, Nat.cast_one] at hc ⊢
    convert hc using 1
    ring
  | @four x y a b c d w hg hx _ ih =>
    have hc := ih (four_triple hq hp hg hx h a b c d)
    simp only [amplification, List.map_cons, List.prod_cons, Radial.multiplicity,
      Nat.cast_mul, Nat.cast_add, Nat.cast_one] at hc ⊢
    convert hc using 1
    ring

end Third

end Vertex

end

end Paley.Arithmetic.MellinByConference.Curve.Convolution
