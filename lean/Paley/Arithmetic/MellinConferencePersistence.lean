/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.MellinConferenceFactors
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
Full rank passes to every simple factor above the 2-adic threshold.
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
local notation "b" => (halfTwist K 2 ι : E)

variable {u : Eˣ}

def ranks (r : ℝ) (l : List W) (z : (T).finitePoints) :=
  (l.map fun G ↦ mass r (input G) z).sum

theorem projected_combined (r : ℝ) (l : List W) (z : (T).finitePoints) :
    countHigh (r ^ (π₀).degreeOver z.val) (combined l z) = ranks r l z := by
  induction l with
  | nil => simp [combined, ranks, countHigh]
  | cons G l ih =>
    change countHigh _ (_ + combined l z) = _
    rw [countHigh_add, ih]
    simp [ranks, mass]

theorem factor_regular {l : List W} (h : ∀ G ∈ l, Factor ι G)
    {r : ℝ} (hr : 0 ≤ r) {x y : (T).finitePoints}
    (hy : ∀ G ∈ l, fullAt G ((torusIn K).mapFinitePoints y))
    (he : ranks r l y ≤ ranks r l x) (G : W) (hg : G ∈ l)
    {s : ℝ} (hs : r ≤ s) (hn : Slope G.directImage s) :
    fullAt G ((torusIn K).mapFinitePoints x) := by
  let f (z : (T).finitePoints) (A : W) := mass r (input A) z
  have hle (A : W) (ha : A ∈ l) : f x A ≤ f y A := by
    obtain ⟨v, hv⟩ := exists_normal (h A ha).1
    dsimp only [f]
    rw [mass_input hv.line hr (norm_nonneg _), mass_input hv.line hr (norm_nonneg _)]
    split
    · rw [hy A ha]
      exact rk_le _ _
    exact le_rfl
  have hsum (l : List W) (f g : W → ℕ)
      (h : ∀ a ∈ l, f a ≤ g a) :
      (l.map f).sum ≤ (l.map g).sum := by
    induction l with
    | nil => exact le_rfl
    | cons a l ih =>
      simp only [List.map_cons, List.sum_cons]
      exact add_le_add (h _ List.mem_cons_self) (ih fun z hz ↦ h z (List.mem_cons_of_mem _ hz))
  have eq : f x G = f y G := by
    obtain ⟨l₁, l₂, h⟩ := List.append_of_mem hg
    have ha := hsum l₁ (f x) (f y) fun z hz ↦ hle z (by rw [h]; simp [hz])
    have hb := hsum l₂ (f x) (f y) fun z hz ↦ hle z (by rw [h]; simp [hz])
    have hc := hle _ hg
    change (l.map (f y)).sum ≤ (l.map (f x)).sum at he
    rw [h] at he
    simp only [List.map_append, List.sum_append, List.map_cons, List.sum_cons] at he
    omega
  dsimp only [f] at eq
  rw [mass_input hn hr (hr.trans hs), mass_input hn hr (hr.trans hs), ite_eq_left hs,
    ite_eq_left hs, hy G hg] at eq
  exact eq

theorem regular_point (D : W) (l : List W) {B : Set (T).finitePoints} (hb : B.Finite) :
    ∃ (m : ℕ) (_ : m ≠ 0) (y : (L m)ˣ), place y ∉ B ∧
      ∀ G ∈ l, fullAt G (locus y.val) := by
  classical
  let S := ((torusIn K).mapFinitePoints '' B) ∪
    ⋃ G ∈ (l.toFinset : Finset W), {z : (Y).finitePoints | ¬fullAt G z}
  have hs : S.Finite :=
    (hb.image _).union (Set.Finite.biUnion l.toFinset.finite_toSet fun G _ ↦ nonfull_finite G)
  obtain ⟨z, hz, -⟩ := exists_full D (insert (linePoint 0) hs.toFinset)
  rw [Finset.mem_insert, hs.mem_toFinset, not_or] at hz
  let m := (Y ↘ pt).degreeOver z.val
  have hm : m ≠ 0 := (Y ↘ pt).degreeOver_ne_zero z.property
  obtain ⟨u, hu⟩ := (Y ↘ pt).exists_fieldPoints_base_eq_of_degreeOver_dvd hm z.property
    (dvd_refl m)
  let v := AffineSpace.fieldPointsEquiv K (L m) u
  have he : locus v = z := by
    rw [locus, show v = _ from rfl, Equiv.symm_apply_apply]
    exact Subtype.ext hu
  have hv : v ≠ 0 := by
    intro h
    apply hz.1
    rw [← he, h, ← locus_base _ m, map_zero]
  refine ⟨m, hm, Units.mk0 v hv, fun h ↦ hz.2 (.inl ⟨_, h, ?_⟩), fun G hG ↦ not_not.mp fun h ↦ ?_⟩
  · exact (place_locus (Units.mk0 v hv)).trans he
  exact hz.2 (.inr (Set.mem_biUnion (List.mem_toFinset.mpr hG)
    (show ¬fullAt G z by rw [← he]; exact h)))

theorem Factors.full (o : Factors ι (part ι D 1)) (hq : q % 4 = 1)
    (hd : SimplePure ι D) (hn : Slope D.directImage ‖(u : E)‖)
    (G : W) (hg : G ∈ o.terms) {s : ℝ} (hs : ‖(u : E)‖ ≤ s) (hG : Slope G.directImage s)
    {a : K} (ha : a ≠ 0) (hx : fullAt D (linePoint a)) :
    fullAt G (linePoint a) := by
  obtain ⟨m, hm, y, hy, hy'⟩ :=
    regular_point D o.terms (o.finite.union (part_two hq hd.pure))
  let x : (L m)ˣ := Units.mk0 (algebraMap K (L m) a)
    ((map_ne_zero_iff _ (algebraMap K _).injective).mpr ha)
  have he : locus x.val = linePoint a := locus_base a m
  have he' := (place_locus x).trans he
  have hl := mass_le_at_full ι hn hm x y (he.symm ▸ hx) (fun h ↦ hy (.inr h))
  have hb := countHigh_le (‖(u : E)‖ ^ (π₀).degreeOver (place x).val) (o.bound (place x))
  rw [mass, o.equal _ (fun h ↦ hy (.inl h)), projected_combined] at hl
  rw [projected_combined] at hb
  rw [← he']
  exact factor_regular o.good (norm_nonneg _) (fun H hH ↦ by rw [place_locus]; exact hy' H hH)
    (hl.trans hb) G hg hs hG

theorem Factors.drop (o : Factors ι (part ι D 1)) (hq : q % 4 = 1)
    (hd : SimplePure ι D) (hn : Slope D.directImage ‖(u : E)‖)
    (G : W) (hg : G ∈ o.terms) {s : ℝ} (hs : ‖(u : E)‖ ≤ s) (hG : Slope G.directImage s)
    {a : K} (ha : a ≠ 0) (hx : Drop G a) : Drop D a := by
  by_contra h
  have hh := o.full hq hd hn G hg hs hG ha
    (le_antisymm (rk_le D (linePoint a)) (le_of_not_gt h))
  exact hx.ne hh

end

end Paley.Arithmetic.MellinByConference.Curve.Convolution
