/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.QuartetSquareGerms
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
The scalar and rank-three summands account for the whole tensor square.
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

theorem split {α : Type*} {l : List α} {D : α} (h : D ∈ l) : ∃ r, l.Perm (D :: r) := by
  obtain ⟨s, t, rfl⟩ := List.append_of_mem h
  exact ⟨_, List.perm_middle⟩

theorem two_terms (hl : Leg ι D) (hg : Datum ι G)
    {A : W} (ha : Blank ι A) (o : OrdinaryExpansion ι D) :
    ∃ F B : W, o.terms.Perm [F, B] ∧ Nonempty (F.directImage ≅ A.directImage) ∧
      Nonempty (B.directImage ≅ G.directImage) := by
  obtain ⟨⟨F,hF,he⟩,⟨B,hB,hf⟩⟩ := leg_hit hl hg ha o
  obtain ⟨e⟩ := values_iso (o.simple _ hF) ha.pure he
  obtain ⟨f⟩ := values_iso (o.simple _ hB) hg.pure hf
  have ha' := (iso_rank e).trans ha.rank
  have hb' := (iso_rank f).trans hg.rank
  obtain ⟨l,hl'⟩ := split hF
  have hb : B ∈ l := (List.mem_cons.mp (hl'.mem_iff.mp hB)).resolve_left
    (by intro h; rw [h] at hb'; omega)
  obtain ⟨m,hm⟩ := split hb
  have h := hl'.trans (hm.cons F)
  refine ⟨F,B,?_,⟨e⟩,⟨f⟩⟩
  have hr := o.rank
  rw [(h.map rk).sum_eq, List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, hl.rank] at hr
  cases m with
  | nil => exact h
  | cons Z m =>
    have heZ : Z ∈ o.terms := h.mem_iff.mpr (by simp)
    have := rank_positive Z (o.simple Z heZ).simple
    rw [List.map_cons, List.sum_cons] at hr
    omega

theorem pool_eq (hl : Leg ι D) (hg : Datum ι G) {A : W} (ha : Blank ι A)
    (o : OrdinaryExpansion ι D) (x : (Y).finitePoints) :
    (pool o.terms fun F ↦ spectrumAt F x) = spectrumAt A x + spectrumAt G x := by
  obtain ⟨F,B,h,⟨e⟩,⟨f⟩⟩ := two_terms hl hg ha o
  rw [pool, (h.map _).sum_eq, List.map_cons, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_cons, List.sum_nil, add_zero]
  simp only [spectrumAt, iso_roots e, iso_roots f]

end QuartetSquare

end Vertex

end

end Paley.Arithmetic.MellinByConference.Curve.Convolution
