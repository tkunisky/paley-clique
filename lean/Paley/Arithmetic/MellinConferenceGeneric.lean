/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.MellinConferenceFiltration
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
import Mathlib.Tactic

/-!
Matching the relative and pointwise descriptions of the signed sum.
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

section FiniteLevel
omit [Fintype K]
variable [Finite K]

section Points

omit [Fact (ringChar K ≠ 2)]

theorem place_locus {m : ℕ} (x : (L m)ˣ) :
    (torusIn K).mapFinitePoints (place x) = locus x.val := by
  rw [locus, gm_line_point]
  rfl

theorem place_eq {m n : ℕ} {x : (L m)ˣ} {y : (L n)ˣ} (he : locus y.val = locus x.val) :
    place y = place x := by
  rw [← place_locus, ← place_locus] at he
  have e := congrArg Subtype.val he
  exact Subtype.ext ((torusIn K).isOpenEmbedding.injective e)

theorem exponent_ne {m : ℕ} (hm : m ≠ 0) (x : (L m)ˣ) : exponent x ≠ 0 := by
  exact Nat.ne_of_gt (Nat.div_pos
    (Nat.le_of_dvd (Nat.pos_of_ne_zero hm) (degreeOver_finitePointOfFieldPoint_dvd (gmPoint K m x)))
    (Nat.pos_of_ne_zero ((π₀).degreeOver_ne_zero (place x).property)))

end Points

theorem spectrum_power (F : WeilSheaf K 2 T) {m n : ℕ} (x : (L m)ˣ) (y : (L(m * n))ˣ)
    (he : locus y.val = locus x.val) :
    psum (spectrum F x) n = F.traceFunction (m * n) (gmPoint K (m * n) y) := by
  have hd : (π₀).degreeOver (place x).val ∣ m :=
    degreeOver_finitePointOfFieldPoint_dvd (gmPoint K m x)
  rw [spectrum, psum_dilate, psum_roots, traceFunction_eq_trace]
  change tr _ _ = tr (F.stalk (place y)) _
  change _ = tr (F.stalk (place y)) (m * n / (π₀).degreeOver (place y).val)
  rw [place_eq he, exponent, Nat.mul_comm m n, Nat.mul_div_assoc n hd, Nat.mul_comm]

theorem small_power {s : Multiset E} {m : ℕ} (hs : SmallRoots ι s) (hm : m ≠ 0) :
    SmallRoots ι (s.map (· ^ m)) := by
  constructor
  · intro h
    obtain ⟨a, ha, e⟩ := Multiset.mem_map.mp h
    exact pow_ne_zero _ (show a ≠ 0 from fun h ↦ hs.1 (h ▸ ha)) e
  intro a ha
  obtain ⟨u, hu, rfl⟩ := Multiset.mem_map.mp ha
  rw [map_pow, norm_pow]
  exact pow_lt_one₀ (norm_nonneg _) (hs.2 _ hu) hm

theorem upper_power (s : Multiset E) {m : ℕ} (hm : m ≠ 0) :
    upper ι (s.map (· ^ m)) = (upper ι s).map (· ^ m) := by
  rw [upper, upper, Multiset.filter_map]
  have h (x : E) : ¬ ‖ι (x ^ m)‖ < 1 ↔ ¬ ‖ι x‖ < 1 := by
    rw [map_pow, norm_pow, pow_lt_one_iff_of_nonneg (norm_nonneg _) hm]
  simp only [Function.comp_def, h]

theorem leading_eq (F : WeilSheaf K 2 T) {m : ℕ} (hm : m ≠ 0) (x : (L m)ˣ) :
    leading ι F x = psum (upper ι (spectrum F x)) 1 := by
  rw [spectrum, upper_power _ (exponent_ne hm _), psum_dilate, mul_one]
  rfl

theorem no_trace (F : WeilSheaf K 2 T) {n : ℕ} (y : (L n)ˣ) (hy : place y ∉ F.support) :
    F.traceFunction n (gmPoint K n y) = 0 := by
  have hu : Subsingleton (F.stalk (place y)).carrier := by
    by_contra! hn
    exact hy hn
  rw [traceFunction_eq_trace]
  unfold place at hu
  exact LinearMap.trace_eq_zero_of_subsingleton _

end FiniteLevel

def endRoots (ι : E →+* ℂ) (D : W) :=
  extraRoots K ι (rootsOf (stalkAt D 0)) + extraRoots K ι (rootsOf (atInfinity D))

theorem endRoots_small (hd : SimplePure ι D) : SmallRoots ι (endRoots ι D) :=
  (extraRoots_small K (roots_nonzero _)
    (fun _ hx ↦ hd.stalk_bound 0 _ (NecklaceTwistedOrigin.eigen hx))).add
      (extraRoots_small K (roots_nonzero _) (infinity_small hd))

theorem endRoots_trace (ι : E →+* ℂ) (D : W) (n : ℕ) : psum (endRoots ι D) n = ends ι D n := by
  rw [endRoots, psum_add, extraRoots_psum, extraRoots_psum]
  rfl

theorem spectrum_eq (hd : SimplePure ι D) {m : ℕ} (hm : m ≠ 0) (x : (L m)ˣ)
    (f : Fiber ι D x.val) (hx : place x ∉ (part ι D 2).support) :
    spectrum (part ι D 1) x =
      f.top + (f.rest + (endRoots ι D).map (· ^ m) + spectrum (part ι D 0) x) := by
  have hz : SmallRoots ι (spectrum (part ι D 0) x) :=
    small_power (small_stalk neg_one_lt_zero (part_zero hd.pure) (place x))
      (exponent_ne hm x)
  have hs := (f.small.add (small_power (endRoots_small hd) hm)).add hz
  refine psum_ext (roots_dilate _ _) (fun h ↦ (Multiset.mem_add.mp h).elim f.pure.nonzero hs.1) ?_
  intro n hn
  obtain ⟨u, hu, he, hv⟩ := f.powers n hn
  let y := Units.mk0 u hu
  have hp : place y = place x := place_eq he
  have hy : place y ∉ (part ι D 2).support := by rwa [hp]
  rw [spectrum_power _ x y he, part_trace _ _ (mul_ne_zero hm hn), no_trace _ _ hy, add_zero,
    psum_add, psum_add, psum_add, psum_dilate, endRoots_trace, spectrum_power _ x y he]
  rw [signed] at hv
  change C _ _ u + _ = _
  rw [sub_eq_iff_eq_add.mp hv]
  abel

theorem leading_signed (hd : SimplePure ι D) {m : ℕ} (hm : m ≠ 0) (x : (L m)ˣ)
    (f : Fiber ι D x.val) (hx : place x ∉ (part ι D 2).support)
    (hu : fullAt D (locus x.val)) :
    leading ι (part ι D 1) x = signed ι D m x.val := by
  have hz : SmallRoots ι (spectrum (part ι D 0) x) :=
    small_power (small_stalk neg_one_lt_zero (part_zero hd.pure) (place x))
      (exponent_ne hm x)
  have hs := (f.small.add (small_power (endRoots_small hd) hm)).add hz
  have cut {s t : Multiset E} (hs : UnitRoots ι s) (ht : SmallRoots ι t) :
      upper ι (s + t) = s := by
    apply add_left_cancel (a := t)
    have hh := Curve.split ι (s + t)
    rw [ht.sep hs, add_comm s t] at hh
    rw [add_comm s t]
    exact hh
  rw [leading_eq _ hm, spectrum_eq hd hm x f hx, cut f.pure hs, f.first, f.regular hu]
  simp [psum]

def traceList (l : List W) (n : ℕ) (x : L n) : E := (l.map fun G ↦ values G n x).sum

/-- Agreement with the signed sum away from a fixed finite set. -/
structure Output (ι : E →+* ℂ) (D : W) where
  terms : List W
  simple : ∀ G ∈ terms, SimplePure ι G
  bad : Set (T).finitePoints
  finite : bad.Finite
  eqn : ∀ {n : ℕ}, n ≠ 0 → ∀ x : (L n)ˣ, place x ∉ bad →
    signed ι D n x.val = traceList terms n x.val

theorem output (hq : q % 4 = 1) (hd : SimplePure ι D) (hm : Marked D) :
    Nonempty (Output ι D) := by
  have := torus_smooth K
  have hu : Dense (D.j.opensRange : Set Y) := D.j.denseRange
  have : SmoothOfRelativeDimension 1 (Y ↘ pt) := by
    simpa using AffineSpace.smoothOfRelativeDimension_over PUnit.{1} pt
  have hf := finite_setOf_notMem_of_dense (k₀ := K) D.j.opensRange.isOpen hu
  have hin : Function.Injective (torusIn K).mapFinitePoints := by
    intro x y he
    have h := congrArg Subtype.val he
    exact Subtype.ext ((torusIn K).isOpenEmbedding.injective h)
  obtain ⟨l, B, hb, hs, he⟩ := generic_mixed (part_one hd.pure)
  refine ⟨l, hs, _, (hb.union (part_two hq hd.pure)).union (hf.preimage hin.injOn),
    fun {n} hn x hx ↦ ?_⟩
  have h₁ : place x ∉ B := fun h ↦ hx (.inl (.inl h))
  have h₂ : place x ∉ (part ι D 2).support := fun h ↦ hx (.inl (.inr h))
  have h₃ : (locus x.val).val ∈ Set.range D.j := by
    rw [← place_locus]
    exact not_not.mp fun h ↦ hx (.inr h)
  obtain ⟨f⟩ := fiber hq hd hm hn x.ne_zero
  exact (leading_signed hd hn x f h₂ (full_open _ _ h₃)).symm.trans (he n x h₁)

end

end Paley.Arithmetic.MellinByConference.Curve.Convolution
