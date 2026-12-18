/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.OrdinaryReciprocity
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
The Legendre action on simple sheaves with three persistent rank drops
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

/-- Fix the ambient field and the three marked points throughout both types of moves. -/
abbrev StableVertex (K : Type) [Field K] [Fintype K] [Fact (ringChar K ≠ 2)] (ι : E →+* ℂ) :=
  {x : Vertex K ι // x.Stable}

open MellinConstituents
local notation "S" => StableVertex K ι

def oout (hq : q % 4 = 1) (x : S) : OrdinaryExpansion ι x.val.rep :=
  Classical.choice (ordinary_expansion hq x.val.pure)

def asOrdinary (x : S) (H : {G // G ∈ (oout hq x).terms}) : S :=
  let h := (oout hq x).stable hq x.val.pure x.property H.property
  ⟨make ((oout hq x).simple _ H.property) h.marked, stable_make _ h⟩

def ostep (x : S) := (oout hq x).terms.attach.map (asOrdinary hq x)

theorem mem_ostep {x y : S} :
    y ∈ ostep hq x ↔ ∃ G ∈ (oout hq x).terms, values y.val.rep = values G := by
  rw [ostep, List.mem_map]
  constructor
  · rintro ⟨⟨G, hG⟩, -, rfl⟩
    exact ⟨G, hG, by simp only [asOrdinary, rep_make]⟩
  rintro ⟨G, hG, he⟩
  exact ⟨⟨G, hG⟩, List.mem_attach _ _, Subtype.ext (ext (by
    simp only [asOrdinary, rep_make, he]))⟩

theorem ostep_map {A : Type*} (x : S) (f : S → A) (g : W → A)
    (h : ∀ (G : W) (hG : G ∈ (oout hq x).terms), f (asOrdinary hq x ⟨G, hG⟩) = g G) :
    (ostep hq x).map f = (oout hq x).terms.map g := by
  rw [ostep, List.map_map]
  rw [show f ∘ asOrdinary hq x = fun z ↦ g z.val from funext fun z ↦ h _ _]
  simp

theorem ostep_twice (x : S) :
    ((ostep hq x).map fun y ↦ rk y.val.rep).sum = 2 * rk x.val.rep := by
  rw [ostep_map hq x _ rk (fun _ h ↦
    iso_rank (rep_iso ((oout hq x).simple _ h)
      ((oout hq x).stable hq x.val.pure x.property h).marked).some)]
  exact (oout hq x).rank

theorem ostep_trace (x : S) {n : ℕ} (hn : n ≠ 0) {t : L n} (ht : t ≠ 0) (hu : t ≠ 1) :
    ((ostep hq x).map fun y ↦ values y.val.rep n t).sum =
      legTrace ι n t * values x.val.rep n t := by
  rw [ostep_map hq x _ (fun G ↦ values G n t) (fun _ _ ↦ by
    simp only [asOrdinary, rep_make])]
  exact (oout hq x).trace hn ht hu

theorem ostep_back {x y : S} (h : y ∈ ostep hq x) : x ∈ ostep hq y := by
  obtain ⟨G, hG, he⟩ := (mem_ostep hq).mp h
  apply (mem_ostep hq).mpr
  by_contra! hn
  let o := oout hq x
  let p := oout hq y
  obtain ⟨c, -, hp, hc⟩ := total_positive o.terms o.simple (o.simple _ hG)
  have he' : tor G = tor y.val.rep := by unfold tor; rw [he]
  rw [he'] at hc
  have hz := total_zero p.terms x.val.rep ι (fun A hA ↦
    dot_distinct (p.simple _ hA) x.val.pure (Ne.symm (hn A hA)))
  exact (hp hG).ne (tendsto_nhds_unique hz (o.swap p x.val.pure y.val.pure hc))

def ordinary : Action S where
  dim x := rk x.val.rep
  step := ostep hq
  pos x := rank_positive x.val.rep x.val.pure.simple
  back := ostep_back hq
  twice := ostep_twice hq

end Vertex

end

end Paley.Arithmetic.MellinByConference.Curve.Convolution
