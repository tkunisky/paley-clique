/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.QuartetSquareRaise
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
Remove the copy of the input from the tensor square by reciprocity.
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

local notation "R" => raiseRoots K ι

def stalks (s : List W) (t : K) := pool s (fun G ↦ rootsOf (stalkAt G t))

structure Pass (ι : E →+* ℂ) (a : K) (l s : List W) : Prop where
  simple : ∀ G ∈ s, SimplePure ι G
  drop : ∀ G ∈ s, Drop G a
  trace : ∀ {n : ℕ}, n ≠ 0 → ∀ t : L n, t ≠ 0 → t ≠ 1 →
    traceList s n t = legTrace ι n t * traceList l n t
  mark : ∀ t : K, t = 0 ∨ t = 1 → stalks s t = raiseRoots K ι (stalks l t)
  cover : ∀ G ∈ l, ∃ o : OrdinaryExpansion ι G, ∀ F ∈ o.terms, F ∈ s

include hq in
theorem second {a : K} (ha : away a) (l : List W) (hl : ∀ G ∈ l, SimplePure ι G)
    (hd : ∀ G ∈ l, Drop G a) : ∃ s, Pass ι a l s := by
  induction l with
  | nil =>
    exact ⟨[], by constructor <;> simp [traceList, stalks, raiseRoots, lower]⟩
  | cons G l ih =>
    have hg := hl G List.mem_cons_self
    obtain ⟨o⟩ := ordinary_expansion hq hg
    obtain ⟨s, hs⟩ := ih (fun _ h ↦ hl _ (List.mem_cons_of_mem _ h))
      (fun _ h ↦ hd _ (List.mem_cons_of_mem _ h))
    refine ⟨o.terms ++ s, ?_, ?_, ?_, ?_, ?_⟩
    · intro H h
      exact (List.mem_append.mp h).elim (o.simple H) (hs.simple H)
    · intro H h
      exact (List.mem_append.mp h).elim
        (fun hh ↦ o.drop hq hg hh ha (hd G List.mem_cons_self)) (hs.drop H)
    · intro n hn t ht hu
      have e : traceList (o.terms ++ s) n t = traceList o.terms n t + traceList s n t := by
        simp [traceList]
      rw [e, o.trace hn ht hu, hs.trace hn t ht hu]
      simp [traceList, mul_add]
    · intro t ht
      have e : stalks (o.terms ++ s) t = stalks o.terms t + stalks s t := by simp [stalks, pool]
      rw [e, hs.mark t ht, show stalks (G :: l) t = rootsOf (stalkAt G t) + stalks l t by
        simp [stalks], raise_add]
      exact congrArg (· + R (stalks l t)) (o.marked_spectrum hq ht)
    intro H h
    rcases List.mem_cons.mp h with rfl | hh
    · exact ⟨o, fun _ h ↦ List.mem_append.mpr (.inl h)⟩
    obtain ⟨p,hp⟩ := hs.cover H hh
    exact ⟨p, fun _ h ↦ List.mem_append.mpr (.inr (hp _ h))⟩

include hq in
theorem twice {a : K} (ha : away a) (hd : SimplePure ι D) (hx : Drop D a) :
    ∃ s : List W, (∀ G ∈ s, SimplePure ι G) ∧ (∀ G ∈ s, Drop G a) ∧
    (∀ {n : ℕ}, n ≠ 0 → ∀ t : L n, t ≠ 0 → t ≠ 1 →
      traceList s n t = legTrace ι n t ^ 2 * values D n t) ∧
    (∀ t : K, t = 0 ∨ t = 1 → stalks s t = R (R (rootsOf (stalkAt D t)))) ∧
    ∃ G ∈ s, values G = values D := by
  obtain ⟨o⟩ := ordinary_expansion hq hd
  obtain ⟨s,hs⟩ := second hq ha o.terms o.simple (fun _ hh ↦ o.drop hq hd hh ha hx)
  refine ⟨s, hs.simple, hs.drop, ?_, ?_, ?_⟩
  · intro n hn t ht hu
    rw [hs.trace hn t ht hu, o.trace hn ht hu, ← mul_assoc, ← sq]
  · intro t ht
    rw [hs.mark t ht, show stalks o.terms t = R (rootsOf (stalkAt D t)) from
      o.marked_spectrum hq ht]
  have hne : o.terms ≠ [] := by
    intro he
    have hr := o.rank
    rw [he, List.map_nil, List.sum_nil] at hr
    unfold Drop at hx
    omega
  obtain ⟨G,hg⟩ := List.exists_mem_of_ne_nil _ hne
  obtain ⟨p,hp⟩ := hs.cover G hg
  obtain ⟨A,hA,he⟩ := o.reciprocal p hd hg
  exact ⟨A,hp _ hA,he⟩

end QuartetSquare

end Vertex

end

end Paley.Arithmetic.MellinByConference.Curve.Convolution
