/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.MellinConferenceReverse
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
Each finite rank defect away from zero doubles under the signed generator.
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

theorem Output.normal {r : ℝ} (o : Output ι D) (hq : q % 4 = 1) (hd : SimplePure ι D)
    (hm : Marked D) (hr : 0 < r) (hn : Normal D r) (hg : G ∈ o.terms) :
    Normal G r := by
  have hG := o.simple G hg
  have mk := o.marked hd hq hm hg
  obtain ⟨p⟩ := output hq hG mk
  obtain ⟨A, ha, he⟩ := o.reciprocal hd hq hm hg p
  obtain ⟨v, hv⟩ := exists_normal hG.simple
  have hA : Normal A r := by
    have hs := hn.line.of_iso (values_iso hd (p.simple A ha) he.symm).some
    exact normal_of_lisse hr.le (p.simple A ha).simple
      ((hs.pull A.j).of_iso A.nonempty_upperStar_directImage_iso.some)
  have heq := le_antisymm (o.norm_le hq hd hm hr hn hg (norm_nonneg _) hv)
    (p.norm_le hq hG mk (norm_pos_iff.mpr v.ne_zero) hv ha hr.le hA)
  exact heq ▸ hv

theorem Output.all_roots (o : Output ι D) (hq : q % 4 = 1) (hd : SimplePure ι D)
    (hm : Marked D) {m : ℕ} (hn : m ≠ 0) (x : (L m)ˣ) :
    spectrum (part ι D 1) x =
      listRoots o.terms x + ((endRoots ι D).map (· ^ m) + spectrum (part ι D 0) x) +
        spectrum (part ι D 2) x := by
  obtain ⟨f⟩ := fiber hq hd hm hn x.ne_zero
  rw [o.roots hq hd hm hn x f]
  refine psum_ext (roots_dilate _ _) ?_ ?_
  · simp only [Multiset.mem_add, spectrum, roots_dilate, f.pure.nonzero, f.small.1,
      (small_power (endRoots_small hd) hn).1, or_self, not_false_eq_true]
  intro i hi
  obtain ⟨u, hu, hu', hv⟩ := f.powers i hi
  let y := Units.mk0 u hu
  simp only [psum_add, spectrum_power _ x y hu', part_trace _ _ (mul_ne_zero hn hi),
    psum_dilate, endRoots_trace]
  rw [signed] at hv
  change C _ _ u + _ + _ = _
  rw [sub_eq_iff_eq_add.mp hv]
  abel

def sizeAt (D : W) (z : (Y).finitePoints) :=
  Module.finrank E (D.directImage.stalk z).carrier

theorem list_mass {r : ℝ} (hr : 0 ≤ r) (l : List W) (h : ∀ G ∈ l, Normal G r)
    {m : ℕ} (hm : m ≠ 0) (x : (L m)ˣ) :
    countHigh (r ^ m) (listRoots l x) = (l.map fun G ↦ sizeAt G (locus x.val)).sum := by
  induction l with
  | nil => simp [listRoots, countHigh]
  | cons A l ih =>
    have he := mass_input (h A List.mem_cons_self).line hr hr (place x)
    rw [ite_eq_left le_rfl, place_locus] at he
    change countHigh _ (spectrum (input A) x + listRoots l x) = _
    rw [countHigh_add, mass_power _ hr _ hm, he, ih (fun G hG ↦ h G (List.mem_cons_of_mem _ hG)),
      List.map_cons, List.sum_cons]
    rfl

theorem Output.index {r : ℝ} (o : Output ι D) (hq : q % 4 = 1) (hd : SimplePure ι D)
    (hm : Marked D) (hr : 0 < r) (hn : Normal D r) {m : ℕ} (hdm : m ≠ 0) (x : (L m)ˣ) :
    index r ι D (place x) =
      ↑((o.terms.map fun G ↦ sizeAt G (locus x.val)).sum) + (countHigh r (endRoots ι D) : ℤ)
        - 2 * sizeAt D (locus x.val) := by
  have he := congrArg (countHigh (r ^ m)) (o.all_roots hq hd hm hdm x)
  rw [countHigh_add, countHigh_add, countHigh_add, countHigh_power _ hr.le _ hdm,
    list_mass hr.le _ (fun _ ↦ o.normal hq hd hm hr hn) hdm] at he
  simp only [mass_power _ hr.le _ hdm] at he
  have ht := mass_input hn.line hr.le hr.le (place x)
  rw [ite_eq_left le_rfl, place_locus] at ht
  rw [Convolution.index, ht, he, sizeAt]
  omega

def deficit (G : W) (a : K) := rk G - lineRank G a

theorem deficit_plus (G : W) (a : K) :
    deficit G a + lineRank G a = rk G :=
  Nat.sub_add_cancel (rk_le G (linePoint a))

theorem Output.deficit (o : Output ι D) (hq : q % 4 = 1)
    (hd : SimplePure ι D) (hm : Marked D) {a : K} (ha : a ≠ 0) :
    (o.terms.map fun G ↦ deficit G a).sum = 2 * deficit D a := by
  obtain ⟨u, hu⟩ := exists_normal hd.simple
  have hr := norm_pos_iff.mpr u.ne_zero
  obtain ⟨m, hdm, y, -, hy⟩ := regular_point D (D :: o.terms) Set.finite_empty
  let x : (L m)ˣ := Units.mk0 (algebraMap K (L m) a)
    ((map_ne_zero_iff _ (algebraMap K _).injective).mpr ha)
  have he := index_eq ι hu.line hdm x y
  have hx : locus x.val = linePoint a := locus_base a m
  have h₁ : sizeAt D (locus y.val) = rk D := hy D List.mem_cons_self
  have h₂ : (o.terms.map fun G ↦ sizeAt G (locus y.val)).sum = (o.terms.map rk).sum :=
    sum_congr fun G hG ↦ hy G (List.mem_cons_of_mem _ hG)
  rw [o.index hq hd hm hr hu hdm x, o.index hq hd hm hr hu hdm y, hx, h₁, h₂] at he
  have h₃ : (o.terms.map fun G ↦ Convolution.deficit G a + sizeAt G (linePoint a)).sum =
      (o.terms.map rk).sum :=
    sum_congr fun G _ ↦ deficit_plus G a
  rw [sum_add] at h₃
  have h₄ : Convolution.deficit D a + sizeAt D (linePoint a) = rk D := deficit_plus D a
  omega

open Classical in
/-- A positive dimension for marked objects. It only needs the rational
points. It is invariant under every Kummer twist at zero. -/
def dimension (D : W) : ℕ := ∑ x : Kˣ, deficit D x.val

theorem dimension_pos (hm : Marked D) : 0 < dimension D := by
  classical
  obtain ⟨a, _, ha, _, _, hx, _⟩ := hm.protected
  refine lt_of_lt_of_le (b := deficit D (Units.mk0 a ha).val) (Nat.sub_pos_of_lt hx) ?_
  exact Finset.single_le_sum (f := fun x : Kˣ ↦ deficit D x.val)
    (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ _)

theorem dimension_twist (D : W) : dimension D.kummerTwist = dimension D := by
  classical
  exact Finset.sum_congr rfl fun x _ ↦ by rw [deficit, deficit, rk_twist, lineRank_twist x.ne_zero]

theorem dimension_mask (D : W) : dimension (twistAt 0 D) = dimension D := by
  classical
  exact Finset.sum_congr rfl fun x _ ↦ by
    rw [deficit, deficit, rk_twistAt, lineRank_mask x.ne_zero]

theorem dimension_iso (e : D.directImage ≅ G.directImage) : dimension D = dimension G := by
  classical
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [deficit, deficit, iso_rank e, lineRank, lineRank,
    (nonempty_equiv_stalk_of_iso e (linePoint x.val)).some.toLinearEquiv.finrank_eq]

theorem Output.twice (o : Output ι D) (hq : q % 4 = 1)
    (hd : SimplePure ι D) (hm : Marked D) :
    (o.terms.map dimension).sum = 2 * dimension D := by
  classical
  have he (l : List W) : (l.map dimension).sum =
      ∑ x : Kˣ, (l.map fun G ↦ Convolution.deficit G x.val).sum := by
    induction l with
    | nil => simp
    | cons G l ih =>
      simp only [List.map_cons, List.sum_cons, ih, Finset.sum_add_distrib]
      rfl
  rw [he, dimension, Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ ↦ o.deficit hq hd hm x.ne_zero

end

end Paley.Arithmetic.MellinByConference.Curve.Convolution
