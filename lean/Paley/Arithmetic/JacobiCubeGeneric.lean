/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.JacobiCubeBaseChange
public import Paley.Arithmetic.JacobiCubeIndex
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
# Generic trace decomposition
Remove the endpoint terms and the diagonal copy of the input.
They all have weight below zero.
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

namespace Cube

open LegendreSheaf
attribute [local instance] parameter_open parameter_qc torus_smooth
variable (hq : Fintype.card K % 4 = 1)

variable {s : Multiset E}
local notation "b" => (halfTwist K 2 ι : E)

omit [Fact (ringChar K ≠ 2)] in
theorem extra_small (K : Type) [Field K] [Fintype K] (h : 0 ∉ s)
    (hs : ∀ x ∈ s, ‖ι x‖ ≤ 1) : SmallRoots ι (cubeExtraRoots K ι s) := by
  have hl : 0 ∉ lower ι s := fun h' ↦ h (Multiset.mem_filter.mp h').1
  unfold cubeExtraRoots
  refine SmallRoots.add (SmallRoots.add ?_ ?_) ?_
  · apply scale_small (pow_ne_zero 3 (Units.ne_zero _)) _ h hs
    rw [map_pow, norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) (half_lt_one K ι) (by decide)
  · exact scale_small (Units.ne_zero _) (half_lt_one K ι) hl
      (fun _ hx ↦ hs _ (Multiset.mem_filter.mp hx).1)
  exact ⟨fun hh ↦ scaled_ne_zero (inv_ne_zero (Units.ne_zero _)) hl
    (Multiset.mem_filter.mp hh).1, fun _ hx ↦ (Multiset.mem_filter.mp hx).2⟩

def endRoots (ι : E →+* ℂ) (D : W) :=
  cubeExtraRoots K ι (rootsOf (stalkAt D 0)) + cubeExtraRoots K ι (rootsOf (atInfinity D))

theorem endRoots_small (hd : SimplePure ι D) : SmallRoots ι (endRoots ι D) :=
  (extra_small K (roots_nonzero _) (fun _ hx ↦
    hd.stalk_bound 0 _ (NecklaceTwistedOrigin.eigen hx))).add
      (extra_small K (roots_nonzero _) (infinity_small hd))

theorem endRoots_trace (ι : E →+* ℂ) (D : W) (n : ℕ) :
    psum (endRoots ι D) n = cubeEnds ι D n := psum_add _ _ _

def diag (ι : E →+* ℂ) (D : W) {m : ℕ} (x : (L m)ˣ) :=
  (spectrum (input D) x).map (((halfTwist K 2 ι : E) ^ m) * ·)

theorem diag_small (hd : SimplePure ι D) {m : ℕ} (hm : m ≠ 0) (x : (L m)ˣ) :
    SmallRoots ι (diag ι D x) := by
  apply scale_small (pow_ne_zero _ (Units.ne_zero _)) _ (roots_dilate _ _)
  · intro z hz
    obtain ⟨y,hy,rfl⟩ := Multiset.mem_map.mp hz
    have he := (mixed_input hd.pure).hasWeightsAtMost (place x) y
      (NecklaceTwistedOrigin.eigen hy)
    rw [map_pow, norm_pow]
    exact pow_le_one₀ (norm_nonneg _) (by simpa using he)
  · rw [map_pow, norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) (half_lt_one K ι) hm

theorem diag_trace (ι : E →+* ℂ) (D : W) {m n : ℕ} (x : (L m)ˣ) (y : (L(m * n))ˣ)
    (he : locus y.val = locus x.val) :
    psum (diag ι D x) n = (halfTwist K 2 ι : E) ^ (m * n) * values D (m*n) y.val := by
  rw [diag, psum_mul, spectrum_power _ x y he, input_trace, pow_mul]

theorem spectrum_eq (hd : SimplePure ι D) {m : ℕ} (hm : m ≠ 0) (x : (L m)ˣ)
    (f : CubeFiber ι D x.val) (hx : place x ∉ (part hq ι D 2).support) :
    spectrum (part hq ι D 1) x =
      f.top + (f.rest + (endRoots ι D).map (· ^ m) + diag ι D x) := by
  have hz := diag_small hd hm x
  have hs := (f.small.add (small_power (endRoots_small hd) hm)).add hz
  refine psum_ext (roots_dilate _ _) (fun h ↦ (Multiset.mem_add.mp h).elim f.pure.nonzero hs.1) ?_
  intro n hn
  obtain ⟨u, hu, he, hv⟩ := f.powers n hn
  let y := Units.mk0 u hu
  have hp : place y = place x := place_eq he
  have hy : place y ∉ (part hq ι D 2).support := by rwa [hp]
  rw [spectrum_power _ x y he, part_trace hq _ _ (mul_ne_zero hm hn), no_trace _ _ hy, add_zero,
    psum_add, psum_add, psum_add, psum_dilate, endRoots_trace, diag_trace ι D x y he,
    traceFunction_eq_zero_of_isZero _ (no_zero hq ι D)]
  rw [signedCube, cubeAct] at hv
  change cubeRaw _ _ u + _ = _
  change _ = _ + (_ + _ + _ * values D _ u)
  linear_combination hv

theorem leading_signed (hd : SimplePure ι D) {m : ℕ} (hm : m ≠ 0) (x : (L m)ˣ)
    (f : CubeFiber ι D x.val) (hx : place x ∉ (part hq ι D 2).support)
    (hu : fullAt D (locus x.val)) :
    leading ι (part hq ι D 1) x = signedCube ι D m x.val := by
  have hz := diag_small hd hm x
  have hs := (f.small.add (small_power (endRoots_small hd) hm)).add hz
  have cut {s t : Multiset E} (hs : UnitRoots ι s) (ht : SmallRoots ι t) :
      upper ι (s + t) = s := by
    apply add_left_cancel (a := t)
    have hh := Curve.split ι (s + t)
    rw [ht.sep hs, add_comm s t] at hh
    rw [add_comm s t]
    exact hh
  rw [leading_eq _ hm, spectrum_eq hq hd hm x f hx, cut f.pure hs, f.first, f.regular hu]
  simp [psum]

/-- Agreement with the signed sum away from a fixed finite set. -/
structure Output (ι : E →+* ℂ) (D : W) where
  terms : List W
  simple : ∀ G ∈ terms, SimplePure ι G
  bad : Set (T).finitePoints
  finite : bad.Finite
  eqn : ∀ {n : ℕ}, n ≠ 0 → ∀ x : (L n)ˣ, place x ∉ bad →
    signedCube ι D n x.val = traceList terms n x.val

include hq in
theorem output (hd : SimplePure ι D) (hm : Marked D) :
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
  obtain ⟨l, B, hb, hs, he⟩ := generic_mixed (part_one hq hd.pure)
  refine ⟨l, hs, _, (hb.union (part_two hq hd.pure)).union (hf.preimage hin.injOn),
    fun {n} hn x hx ↦ ?_⟩
  have h₁ : place x ∉ B := fun h ↦ hx (.inl (.inl h))
  have h₂ : place x ∉ (part hq ι D 2).support := fun h ↦ hx (.inl (.inr h))
  have h₃ : (locus x.val).val ∈ Set.range D.j := by
    rw [← place_locus]
    exact not_not.mp fun h ↦ hx (.inr h)
  obtain ⟨f⟩ := cube_fiber hq hd hm hn x.ne_zero
  exact (leading_signed hq hd hn x f h₂ (full_open _ _ h₃)).symm.trans (he n x h₁)

end Cube

end

end Paley.Arithmetic.MellinByConference.Curve.Convolution
