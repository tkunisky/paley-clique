/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.JacobiCubeLisse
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
# The raw kernel
Use the rank-three germ on the twice punctured line with a half Tate twist.
Extending by zero omits the correction at one.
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

def model (ι : E →+* ℂ) : W := (Vertex.signed_cubic hq ι).choose

theorem canonical (ι : E →+* ℂ) : Vertex.SignedCubic ι (model hq ι) :=
  (Vertex.signed_cubic hq ι).choose_spec

def kernel (ι : E →+* ℂ) : Kernel K 2 :=
  fromParameter K ((restricted (model hq ι)).constantTwist (halfTwist K 2 ι))
    (isLisse_constantTwist.mpr (lisse (canonical hq ι)))

theorem kernel_pure (ι : E →+* ℂ) :
    (kernel hq ι).sheaf.IsPunctuallyPureOfWeight ι (-1) := by
  have hδ : 1 < (Fintype.card K : ℝ) := by exact_mod_cast Fintype.one_lt_card
  have h := (pure (canonical hq ι)).constantTwist (b := halfTwist K 2 ι) (c := -1) (by
    rw [map_halfTwist, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), Nat.card_eq_fintype_card, Real.sqrt_eq_rpow,
      ← Real.rpow_neg (by positivity), Real.logb_rpow (by positivity) hδ.ne']
    ring)
  rw [zero_add] at h
  exact h

theorem restricted_trace (D : W) {n : ℕ}
    (y : (legendreBase K ↘ pt).fieldPoints (L n)) (x : (L n)ˣ)
    (he : (parameterMap K).mapFieldPoints (L n) y = gmPoint K n x) :
    (restricted D).traceFunction n y = values D n x.val := by
  rw [restricted, WeilSheaf.traceFunction_upperStar, he, input_trace]

theorem kernel_trace (ι : E →+* ℂ) {n : ℕ} (hn : n ≠ 0) (x : (L n)ˣ) :
    (kernel hq ι).extend.traceFunction n (gmPoint K n x) =
      ((halfTwist K 2 ι : E) ^ n) ^ 3 * cubeSign E x.val := by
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
    rw [WeilComplex.traceFunction_derivedLowerShriek_of_notMem_range _ _ hn _ he, h]
    simp [cubeSign]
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
  have hv' := restricted_trace (model hq ι) y x he
  rw [(canonical hq ι).val n hn, ite_eq_right h, add_zero] at hv'
  refine (congrArg (((halfTwist K 2 ι : E) ^ n) * ·) hv').trans ?_
  ring

theorem kernel_bound (ι : E →+* ℂ) (n : ℕ) (hn : n ≠ 0) (η : MulChar (L n) ℂ) :
    ‖mellinTransform (fun x ↦ ι ((kernel hq ι).extend.traceFunction n (gmPoint K n x))) η‖ ≤
      3 := by
  have hc := extension_card hq hn
  have : Fact (ringChar (L n) ≠ 2) := ⟨Basic.ringChar_ne_two_of_card_mod_four hc⟩
  refine le_trans (le_of_eq ?_) (raw_bound hc η)
  congr 2
  funext x
  have hsq : Real.sqrt ((q : ℝ) ^ n) = Real.sqrt q ^ n := by
    rw [← Real.sqrt_sq (show 0 ≤ Real.sqrt q ^ n by positivity), ← pow_mul,
      mul_comm n, pow_mul, Real.sq_sqrt (by positivity)]
  have hu : Fintype.card (L n) = q ^ n := by
    rw [← Nat.card_eq_fintype_card, nat_card_galoisExtension _ _ hn, Nat.card_eq_fintype_card]
  rw [kernel_trace hq ι hn, map_mul, map_pow, map_pow, map_halfTwist, hu, Nat.cast_pow, hsq]
  simp [cubeSign, cubeSum, chi]

end Cube

end

end Paley.Arithmetic.MellinByConference.Curve.Convolution
