/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.QuartetSquareAverage
public import Paley.Arithmetic.QuartetSquareOutputNorm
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
Reciprocity and preservation of the rational drops of the input.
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

theorem raw_factors (hq : q % 4 = 1) (hd : SimplePure ι D) :
    Nonempty (Factors ι (part hq ι D 1)) :=
  factors (part_clean hq ι D) (part_one hq hd.pure)

theorem Output.swap_nonzero (o : Output ι D) (hd : SimplePure ι D)
    (hq : q % 4 = 1) (hm : Marked D) (hg : G ∈ o.terms) :
    ¬ Mean (fun n ↦ dot ι n (act ι G n) (tor D n)) 0 := by
  obtain ⟨c, -, hp, hc⟩ := total_positive o.terms o.simple (o.simple G hg)
  have hs := o.mean hd hq hm (o.simple G hg) hc
  intro hz
  have ht := mean_eq (g := fun n ↦ dot ι n (act ι D n) (tor G n)) hz
    (Eventually.of_forall fun _ ↦ dot_swap ι G D)
  exact (hp hg).ne (tendsto_nhds_unique ht hs)

theorem Output.backward (o : Output ι D) (hd : SimplePure ι D)
    (hq : q % 4 = 1) (hm : Marked D) (hg : G ∈ o.terms)
    (f : Factors ι (part hq ι G 1)) :
    ∃ A ∈ f.terms, SimplePure ι A ∧ Nonempty (D.directImage ≅ A.directImage) := by
  by_contra! hn
  apply o.swap_nonzero hd hq hm hg
  apply factor_mean hq f (o.simple G hg) hd
  refine total_zero _ _ _ fun A ha ↦ ?_
  obtain ⟨hs, w, hw, hp⟩ := f.good A ha
  rcases hw.eq_or_lt with h | h
  · subst w
    have hA : SimplePure ι A := ⟨hs, hp⟩
    exact dot_distinct hA hd fun e ↦
      (hn A ha hA).false (values_iso hd hA e.symm).some
  exact dot_negative hd h hp

theorem Output.drop (o : Output ι D) (hd : SimplePure ι D)
    (hq : q % 4 = 1) (hm : Marked D) (hg : G ∈ o.terms)
    {a : K} (ha : a ≠ 0) (hx : Drop D a) : Drop G a := by
  obtain ⟨f⟩ := raw_factors hq (o.simple G hg)
  obtain ⟨A, hA, -, ⟨e⟩⟩ := o.backward hd hq hm hg f
  exact o.reverse_drop hq hd hm hg f hA e ha hx

theorem Output.marked (o : Output ι D) (hd : SimplePure ι D)
    (hq : q % 4 = 1) (hm : Marked D) (hg : G ∈ o.terms) : Marked G :=
  hm.move (RingHom.id K) (fun _ ha hx ↦ o.drop hd hq hm hg ha hx)

theorem Output.reciprocal (o : Output ι D) (hd : SimplePure ι D)
    (hq : q % 4 = 1) (hm : Marked D) (hg : G ∈ o.terms) (p : Output ι G) :
    ∃ A ∈ p.terms, values A = values D := by
  by_contra! h
  apply o.swap_nonzero hd hq hm hg
  apply p.mean (o.simple G hg) hq (o.marked hd hq hm hg) hd
  exact total_zero _ _ _ fun A ha ↦ dot_distinct (p.simple A ha) hd (h A ha)

end QuartetSquare

end Vertex

end

end Paley.Arithmetic.MellinByConference.Curve.Convolution
