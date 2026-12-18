/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.MellinConferenceLeftExact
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
Simple constituents from a dense open, with a bound at every closed point.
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

def Factor (ι : E →+* ℂ) (D : W) : Prop :=
  D.sheaf.IsIrreducibleLisse ∧ ∃ w : ℝ, w ≤ 0 ∧ D.sheaf.IsPunctuallyPureOfWeight ι w

def combined (l : List W) (z : (T).finitePoints) :=
  pool l fun G ↦ rootsOf ((input G).stalk z)

theorem combined_append (l m : List W) (z : (T).finitePoints) :
    combined (l ++ m) z = combined l z + combined m z := by
  simp [combined, pool]

section Open

variable {U : Scheme} [U.Over (Spec (.of K))] [LocallyOfFiniteType (U ↘ Spec (.of K))]
    [QuasiCompact (U ↘ Spec (.of K))] (j : U ⟶ gmScheme K) [j.IsOver (Spec (.of K))]
    [IsOpenImmersion j] [QuasiCompact j] [IsDominant j]
    {F G : WeilSheaf K 2 U}

def Dominated (ι : E →+* ℂ) (H : WeilSheaf K 2 U) : Prop :=
  ∃ l : List W, (∀ D ∈ l, Factor ι D) ∧
    (∀ z : (T).finitePoints, rootsOf (((lowerStar j).obj H).stalk z) ≤ combined l z) ∧
    ∀ z : U.finitePoints, rootsOf (H.stalk z) = combined l (j.mapFinitePoints z)

omit [LocallyOfFiniteType (U ↘ pt)] [QuasiCompact (U ↘ pt)] [IsDominant j] in
theorem dominated_zero (hz : IsZero F) : Dominated j ι F := by
  refine ⟨[], by simp, fun z ↦ ?_, fun z ↦ ?_⟩
  · rw [zero_roots ((lowerStar j).map_isZero hz)]
    exact le_rfl
  rw [zero_roots hz]
  rfl

omit [QuasiCompact (U ↘ pt)] [IsDominant j] in
theorem dominated_add (i : F ⟶ G) [Mono i]
    (hf : Dominated j ι F) (hg : Dominated j ι (cokernel i)) :
    Dominated j ι G := by
  obtain ⟨l, hl, hu, hv⟩ := hf
  obtain ⟨m, hm, ha, hb⟩ := hg
  refine ⟨l ++ m, fun A h ↦ (List.mem_append.mp h).elim (hl A) (hm A),
    fun z ↦ ?_, fun z ↦ ?_⟩
  · rw [combined_append]
    exact (lowerStar_roots j i z).trans (add_le_add (hu z) (ha z))
  rw [roots_short i, hv, hb, combined_append]

omit [LocallyOfFiniteType (U ↘ pt)] [QuasiCompact (U ↘ pt)] in
theorem make_factor (hs : F.IsIrreducibleLisse) {w : ℝ} (hw : w ≤ 0)
    (hf : F.IsPunctuallyPureOfWeight ι w) :
    ∃ A : W, Factor ι A ∧ Nonempty (input A ≅ (lowerStar j).obj F) := by
  have : IsDominant (torusIn K) := gm_dense K
  let A : W := ⟨U, j ≫ torusIn K, F, hs.1⟩
  refine ⟨A, ⟨hs, w, hw, hf⟩, ?_⟩
  have he : A.directImage = (lowerStar (j ≫ torusIn K)).obj F := rfl
  rw [input, he]
  exact NecklaceTwistedOrigin.restrict j (torusIn K) F

omit [LocallyOfFiniteType (U ↘ pt)] [QuasiCompact (U ↘ pt)] [IsDominant j] in
theorem dominated_single {A : W} (ha : Factor ι A) (e : input A ≅ (lowerStar j).obj F) :
    Dominated j ι F := by
  have he (z : (T).finitePoints) :
      combined [A] z = rootsOf (((lowerStar j).obj F).stalk z) := by
    simpa only [combined, pool_cons, pool_nil, add_zero] using iso_roots e z
  refine ⟨[A], by simpa, fun z ↦ (he z).symm.le, fun z ↦ ?_⟩
  rw [he, ← pull_roots j]
  exact iso_roots (upperStarDirectImageIso j F).symm z

omit [LocallyOfFiniteType (U ↘ pt)] [QuasiCompact (U ↘ pt)] in
theorem dominated_simple (hs : F.IsIrreducibleLisse) {w : ℝ} (hw : w ≤ 0)
    (hf : F.IsPunctuallyPureOfWeight ι w) : Dominated j ι F := by
  obtain ⟨A, ha, e⟩ := make_factor j hs hw hf
  exact dominated_single j ha e.some

theorem dominated_pure (hl : F.IsLisse) {w : ℝ} (hw : w ≤ 0)
    (hf : F.IsPunctuallyPureOfWeight ι w) : Dominated j ι F := by
  have h := hl.filtrationClosure_isIrreducibleLisse
  clear hl
  induction h with
  | of_isZero hz => exact dominated_zero j hz
  | of_mono i _ hi ih =>
    exact dominated_add j i (ih (hf.of_mono i))
      (dominated_simple j hi hw (hf.of_epi (cokernel.π i)))

theorem dominated_mixed (h : (isLissePunctuallyPure ι).filtrationClosure F)
    (hf : F.IsMixedOfWeightsAtMost ι 0) : Dominated j ι F := by
  induction h with
  | of_isZero hz => exact dominated_zero j hz
  | of_mono i _ hi ih =>
    apply dominated_add j i (ih (hf.of_mono i))
    by_cases hz : IsZero (cokernel i)
    · exact dominated_zero j hz
    obtain ⟨hl, v, hv⟩ := hi
    have hw := hv.le_of_hasWeightsAtMost (hf.of_epi (cokernel.π i)).hasWeightsAtMost hz
    exact dominated_pure j hl hw hv

end Open

/-- The simple factors of a mixed sheaf on a dense open. The inclusion at
missing points can be strict. -/
structure Factors (ι : E →+* ℂ) (F : WeilSheaf K 2 T) where
  terms : List W
  good : ∀ D ∈ terms, Factor ι D
  bound : ∀ z, rootsOf (F.stalk z) ≤ combined terms z
  bad : Set (T).finitePoints
  finite : bad.Finite
  equal : ∀ z ∉ bad, rootsOf (F.stalk z) = combined terms z

theorem factors {F : WeilSheaf K 2 T} (hf : NoPunctual F)
    (hw : F.IsMixedOfWeightsAtMost ι 0) : Nonempty (Factors ι F) := by
  have := torus_smooth K
  have : IsNoetherian T := isNoetherian_of_locallyOfFiniteType π₀
  obtain ⟨U, hu, h⟩ := hw.isMixed.exists_opens_filtrationClosure_isLissePunctuallyPure
  have hd : Dense (U : Set T) := U.isOpen.dense hu
  have : IsDominant U.ι := ⟨by rwa [DenseRange, Scheme.Opens.range_ι]⟩
  obtain ⟨l, hl, hv, he⟩ := dominated_mixed U.ι (h U le_rfl) (hw.upperStar U.ι)
  obtain ⟨i, hi⟩ := hf.embed U hd
  refine ⟨l, hl, fun z ↦ (roots_mono i z).trans (hv z),
    _, finite_setOf_notMem_of_dense (k₀ := K) U.isOpen hd, fun z hz ↦ ?_⟩
  let x : U.toScheme := ⟨z.val, not_not.mp hz⟩
  have hx : U.ι.base x = z.val := rfl
  have hx' : x ∈ U.toScheme.finitePoints :=
    Scheme.Hom.mem_finitePoints_of_isOpenImmersion U.ι (hx ▸ z.property)
  have hx'' := he ⟨x, hx'⟩
  rw [pull_roots, show U.ι.mapFinitePoints ⟨x, hx'⟩ = z from Subtype.ext hx] at hx''
  exact hx''

theorem raw_factors (hd : SimplePure ι D) : Nonempty (Factors ι (part ι D 1)) :=
  factors (part_clean ι D) (part_one hd.pure)

end

end Paley.Arithmetic.MellinByConference.Curve.Convolution
