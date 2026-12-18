/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.QuartetSquareFiber
import all Paley.Arithmetic.Row5CubicMellinConicClosure
import all Paley.Arithmetic.Row5CubicPairingsClosure
import WeilConjectures.WeilSheaf.UnramifiedBoundaryPurity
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
The convolution kernel on the twice punctured line.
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

def model (ι : E →+* ℂ) : W := (exists_datum (K := K) ι).choose

theorem canonical (ι : E →+* ℂ) : Datum ι (model (K := K) ι) :=
  (exists_datum (K := K) ι).choose_spec

open LegendreSheaf
attribute [local instance] parameter_open parameter_qc torus_smooth
local notation "B" => legendreBase K
local notation "p₀" => parameterMap K
local notation "j₀" => p₀ ≫ torusIn K
local notation "idPt" => finitePointOfFieldPoint (gmBasePoint K 1)

include hq

theorem input_rank (hd : Datum ι D) (z : (T).finitePoints) (hz : z ≠ idPt) :
    (input D).finrankStalk z = 3 := by
  rw [finrankStalk, input, finrank_stalk_upperStar]
  apply hd.full hq
  · intro h
    apply (linePoint_mem_gm_iff (0 : K)).mp _ rfl
    rw [← h]
    exact z.val.property
  · intro h
    have he : (torusIn K).mapFinitePoints (place (1 : (L 1)ˣ)) = linePoint 1 := by
      rw [place_locus, Units.val_one, ← map_one (algebraMap K (L 1)), locus_base]
    apply hz
    have hv := congrArg Subtype.val (h.trans he.symm)
    exact Subtype.ext ((torusIn K).isOpenEmbedding.injective hv)

theorem lisse (hd : Datum ι D) : (Cube.restricted D).IsLisse := by
  exact Row5CubicMellinConicClosurePush.lisseOfRank _ (input_clean D) (input_rank hq hd) p₀
    Row5CubicPairingsClosurePush.parameter_off

theorem pure (hd : Datum ι D) :
    (Cube.restricted D).IsPunctuallyPureOfWeight ι 0 := by
  exact Cube.two_pure hd.pure p₀ (input D) rfl (lisse hq hd)

def kernel (ι : E →+* ℂ) : Kernel K 2 :=
  fromParameter K ((Cube.restricted (model (K := K) ι)).constantTwist (halfTwist K 2 ι))
    (isLisse_constantTwist.mpr (lisse hq (canonical ι)))

theorem kernel_pure (ι : E →+* ℂ) :
    (kernel hq ι).sheaf.IsPunctuallyPureOfWeight ι (-1) := by
  have hδ : 1 < (Fintype.card K : ℝ) := by exact_mod_cast Fintype.one_lt_card
  have h := (pure hq (canonical ι)).constantTwist («b» := halfTwist K 2 ι) (c := -1) (by
    rw [map_halfTwist, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), Nat.card_eq_fintype_card, Real.sqrt_eq_rpow,
      ← Real.rpow_neg (by positivity), Real.logb_rpow (by positivity) hδ.ne']
    ring)
  rw [zero_add] at h
  exact h

theorem kernel_trace (ι : E →+* ℂ) {n : ℕ} (hn : n ≠ 0) (x : (L n)ˣ) :
    (kernel hq ι).extend.traceFunction n (gmPoint K n x) =
      -(-((halfTwist K 2 ι : E) ^ n) * signal ((halfTwist K 2 ι : E) ^ n) x.val +
        if x = 1 then ((halfTwist K 2 ι : E) ^ n) ^ 3 else 0) := by
  rw [kernel, Kernel.extend, fromParameter]
  by_cases h : x.val = 1
  · have he : gmPoint K n x ∉ Set.range ((parameterMap K).mapFieldPoints (L n)) := by
      rintro ⟨y, hy⟩
      have hc := congrArg (fun t ↦ (gmPointsEquiv K (L n) t).val) hy
      rw [gmPointsEquiv_val, Scheme.Hom.mapFieldPoints_coe, Scheme.Hom.comp_appTop,
        CommRingCat.comp_apply, parameterMap, gmOfUnit_coord, gmPoint,
        Equiv.apply_symm_apply, h] at hc
      have hu := ((isUnit_parameter_sub_one K).map y.val.appTop.hom).map
        (Scheme.ΓSpecIso (.of (L n))).hom.hom
      rw [map_sub, map_one, map_sub, map_one, hc, sub_self] at hu
      exact hu.ne_zero rfl
    rw [WeilComplex.traceFunction_derivedLowerShriek_of_notMem_range _ _ hn _ he, h,
      ite_eq_left (show x = 1 from Units.ext h), signal_one (by
        rw [← Algebra.ringChar_eq K]
        exact Fact.out)]
    ring
  have hx : ∀ s ∈ punctures K, x.val ≠ algebraMap K (L n) s := by
    simp [punctures, h]
  let e := puncturedAffineLinePointsEquiv K (punctures K) (L n)
  let y := e.symm ⟨x.val, hx⟩
  have hv : (Scheme.ΓSpecIso (.of (L n))).hom.hom
      (y.val.appTop (parameter K)) = x.val :=
    congrArg Subtype.val (e.apply_symm_apply ⟨x.val, hx⟩)
  have he : (parameterMap K).mapFieldPoints (L n) y = gmPoint K n x := by
    apply (gmPointsEquiv K (L n)).injective
    rw [gmPoint, Equiv.apply_symm_apply]
    apply Units.ext
    rw [gmPointsEquiv_val, Scheme.Hom.mapFieldPoints_coe, Scheme.Hom.comp_appTop,
      CommRingCat.comp_apply, parameterMap, gmOfUnit_coord, hv]
  rw [← he, WeilComplex.traceFunction_derivedLowerShriek_mapFieldPoints _ _ hn,
    WeilComplex.traceFunction_toComplex, WeilSheaf.traceFunction_constantTwist]
  have hv' := Cube.restricted_trace (model (K := K) ι) y x he
  rw [(canonical ι).signal hq hn] at hv'
  rw [hv', ite_eq_right (show x ≠ 1 from fun hx ↦ h (by rw [hx]; rfl))]
  ring

end QuartetSquare

end Vertex

end

end Paley.Arithmetic.MellinByConference.Curve.Convolution
