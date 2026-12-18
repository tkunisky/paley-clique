/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.MellinConferenceAverage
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
Reverse occurrence and preservation of the marked points.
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

theorem total_cons (A : W) (l : List W) (n : ℕ) :
    totalTor (A :: l) n = tor A n + totalTor l n := by
  funext x
  simp [totalTor, traceList, tor]

theorem total_nil (G : W) (ι : E →+* ℂ) :
    Mean (fun n ↦ dot ι n (totalTor [] n) (tor G n)) 0 := by
  simpa only [dot, totalTor, traceList, List.map_nil, List.sum_nil, innerValue,
    map_zero, zero_mul, Complex.zero_re, Finset.sum_const_zero, zero_div] using mean_zero

theorem total_zero (l : List W) (G : W) (ι : E →+* ℂ)
    (h : ∀ A ∈ l, Mean (fun n ↦ dot ι n (tor A n) (tor G n)) 0) :
    Mean (fun n ↦ dot ι n (totalTor l n) (tor G n)) 0 := by
  induction l with
  | nil => exact total_nil G ι
  | cons A l ih =>
    have h' := mean_add (h A List.mem_cons_self)
      (ih (fun H hH ↦ h H (List.mem_cons_of_mem _ hH)))
    simpa only [total_cons, dot_add, zero_add] using h'

theorem total_positive (l : List W) (hs : ∀ A ∈ l, SimplePure ι A) (hg : SimplePure ι G) :
    ∃ c : ℝ, 0 ≤ c ∧ (G ∈ l → 0 < c) ∧
      Mean (fun n ↦ dot ι n (totalTor l n) (tor G n)) c := by
  classical
  induction l with
  | nil => exact ⟨0, le_rfl, by simp, total_nil _ _⟩
  | cons A l ih =>
    obtain ⟨c, hc, hpos, hm⟩ := ih fun H hH ↦ hs H (List.mem_cons_of_mem _ hH)
    by_cases h : values A = values G
    · obtain ⟨d, hd, he⟩ := dot_self hg
      have ht : tor A = tor G := by unfold tor; rw [h]
      refine ⟨↑d + c, by positivity, fun _ ↦ by positivity, ?_⟩
      simpa only [total_cons, dot_add, ht] using mean_add he hm
    refine ⟨c, hc, fun hG ↦ hpos ?_, ?_⟩
    · exact (List.mem_cons.mp hG).resolve_left fun e ↦ h (by rw [e])
    simpa only [total_cons, dot_add, zero_add] using mean_add
      (dot_distinct (hs A List.mem_cons_self) hg h) hm

theorem Output.swap_nonzero (o : Output ι D) (hd : SimplePure ι D)
    (hq : q % 4 = 1) (hm : Marked D) (hg : G ∈ o.terms) :
    ¬ Mean (fun n ↦ dot ι n (act ι G n) (tor D n)) 0 := by
  obtain ⟨c, -, hp, hc⟩ := total_positive o.terms o.simple (o.simple G hg)
  have hs := o.mean hd hq hm (o.simple G hg) hc
  intro hz
  have ht := mean_eq (g := fun n ↦ dot ι n (act ι D n) (tor G n)) hz
    ((eventually_gt_atTop 0).mono fun _ hn ↦ dot_swap ι G D hq hn.ne')
  exact (hp hg).ne (tendsto_nhds_unique ht hs)

theorem Output.backward (o : Output ι D) (hd : SimplePure ι D)
    (hq : q % 4 = 1) (hm : Marked D) (hg : G ∈ o.terms)
    (f : Factors ι (part ι G 1)) :
    ∃ A ∈ f.terms, SimplePure ι A ∧ Nonempty (D.directImage ≅ A.directImage) := by
  by_contra! hn
  apply o.swap_nonzero hd hq hm hg
  apply f.mean (o.simple G hg) hq hd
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
  obtain ⟨f⟩ := raw_factors (o.simple G hg)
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

end

end Paley.Arithmetic.MellinByConference.Curve.Convolution
