/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.MellinConferenceFibers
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
The signed convolution as a compactly supported direct image.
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

local notation "q" => Fintype.card K
variable {ι : E →+* ℂ}
open Filter Topology

open QuadraticGauss TameCurveBound

variable {D P : LisseOnDenseOpen K 2}

local notation "A" n:max => algebraMap K (galoisExtension K n)
local notation "b" => (halfTwist K 2 ι : E)

open Limits LegendreSymPower
local notation "T" => gmScheme K
local notation "R" i:max => WeilComplex.homologySheaf i

theorem mixed_image {K : Type} [Field K] [Finite K] [Fact (ringChar K ≠ 2)]
    {D : LisseOnDenseOpen K 2} {w : ℝ} (h : D.sheaf.IsPunctuallyPureOfWeight ι w) :
    D.directImage.IsMixedOfWeightsAtMost ι w := by
  have : IsNoetherian (affineLine K) :=
    isNoetherian_of_locallyOfFiniteType (affineLine K ↘ Spec (.of K))
  let U := D.j.opensRange
  obtain ⟨_, ⟨s, hs⟩, hf⟩ :=
    AffineSpace.exists_basicOpen_forall_exists_mem_and_finite U (Set.range_nonempty D.j)
  have hfin : ((U : Set (affineLine K))ᶜ).Finite :=
    (hf s hs).2.subset fun _ hx ↦ ⟨hx, Subsingleton.elim _ _⟩
  obtain ⟨Z, _, i, _, _, hi, _⟩ := U.exists_isClosedImmersion_isFinite_compl (k₀ := K) hfin
  have hc : IsCompl (Set.range D.j) (Set.range i) := by rw [hi]; exact isCompl_compl
  obtain ⟨e⟩ := D.nonempty_upperStar_directImage_iso
  have hu := h.isMixedOfWeightsAtMost.of_iso e.symm
  obtain ⟨v, hv⟩ := isMixed_of_locallyQuasiFinite ι ((upperStar i).obj D.directImage)
  exact (IsMixedOfWeightsAtMost.of_openClosed hc (hu.mono_weight (le_max_left w v))
    (hv.mono_weight (le_max_right w v))).of_hasWeightsAtMost
    (D.hasWeightsAtMost_directImage h.hasWeightsAtMost)

/-- The canonical input restricted to the torus. -/
def input (D : W) := (upperStar (torusIn K)).obj D.directImage

theorem mixed_input {w : ℝ} (h : D.sheaf.IsPunctuallyPureOfWeight ι w) :
    (input D).IsMixedOfWeightsAtMost ι w := (mixed_image h).upperStar (torusIn K)

theorem input_trace (D : W) (n : ℕ) (x : (L n)ˣ) :
    (input D).traceFunction n (gmPoint K n x) = values D n x.val := by
  rw [input, traceFunction_upperStar, values, affineLineTraceFunction, gm_line_point]
  rfl

/-- The sign change makes the full convolution trace equal to the negative
of the signed sum at every degree, including even degrees. -/
def flipSign (J : Kernel K 2) : Kernel K 2 :=
  { J with
    sheaf := J.sheaf.constantTwist (-1)
    lisse := isLisse_constantTwist.mpr J.lisse }

theorem flipSign_trace (J : Kernel K 2) {n : ℕ} (hn : n ≠ 0) (x : (L n)ˣ) :
    (flipSign J).extend.traceFunction n (gmPoint K n x) =
      (-1 : E) ^ n * J.extend.traceFunction n (gmPoint K n x) := by
  by_cases hx : gmPoint K n x ∈ Set.range (J.inc.mapFieldPoints (L n))
  · obtain ⟨y, hy⟩ := hx
    rw [← hy, flipSign, Kernel.extend, Kernel.extend]
    simp only [WeilComplex.traceFunction_derivedLowerShriek_mapFieldPoints _ _ hn,
      WeilComplex.traceFunction_toComplex, traceFunction_constantTwist, Units.val_neg,
      Units.val_one]
  rw [flipSign, Kernel.extend, Kernel.extend]
  simp only [WeilComplex.traceFunction_derivedLowerShriek_of_notMem_range _ _ hn _ hx, mul_zero]

theorem flipSign_pure (J : Kernel K 2) {w : ℝ} (h : J.sheaf.IsPunctuallyPureOfWeight ι w) :
    (flipSign J).sheaf.IsPunctuallyPureOfWeight ι w := by
  have hw := h.constantTwist («b» := -1) (c := 0) (by simp)
  rw [add_zero] at hw
  exact hw

def kernel (K : Type) [Field K] [Fintype K] [Fact (ringChar K ≠ 2)] (ι : E →+* ℂ) :=
  flipSign (legendreKernel K 2 ι)

theorem kernel_trace (ι : E →+* ℂ) {n : ℕ} (hn : n ≠ 0) (x : (L n)ˣ) :
    (kernel K ι).extend.traceFunction n (gmPoint K n x) =
      -(((halfTwist K 2 ι : E) ^ n) ^ 2 * MellinByConference.signed E x.val) := by
  rw [kernel, flipSign_trace _ hn, trace_signed_extension ι hn, ← mul_assoc, ← mul_pow,
    neg_mul_neg, one_mul, pow_right_comm]
  change _ * (chi E (1 - x.val) * -(LegendreSecondMoment.legendreTraceSum _ x.val : E)) = _
  rw [mul_neg, mul_neg]
  rfl

theorem kernel_bound (ι : E →+* ℂ) (hq : q % 4 = 1) (n : ℕ) (hn : n ≠ 0)
    (η : MulChar (L n) ℂ) :
    ‖mellinTransform (fun x ↦ ι ((kernel K ι).extend.traceFunction n (gmPoint K n x))) η‖ ≤ 2 := by
  have hu := legendre_multiplier ι hq n hn η
  have he : mellinTransform (fun x ↦ ι ((kernel K ι).extend.traceFunction n (gmPoint K n x))) η =
      (-1 : ℂ) ^ n * mellinTransform
        (fun x ↦ ι ((legendreKernel K 2 ι).extend.traceFunction n (gmPoint K n x))) η := by
    rw [mellinTransform, mellinTransform, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [kernel, flipSign_trace _ hn, map_mul, map_pow, map_neg, map_one, mul_left_comm]
  rw [he, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  exact hu

def raw (ι : E →+* ℂ) (D : W) := multConv (kernel K ι) (toComplex.obj (input D))

def part (ι : E →+* ℂ) (D : W) (i : ℤ) := (R i).obj (raw ι D)

theorem kernel_pure (K : Type) [Field K] [Fintype K] [Fact (ringChar K ≠ 2)] (ι : E →+* ℂ) :
    (kernel K ι).sheaf.IsPunctuallyPureOfWeight ι (-1) :=
  flipSign_pure _ (isPure_legendreKernel ι)

theorem raw_mixed (hd : D.sheaf.IsPunctuallyPureOfWeight ι 0) :
    (raw ι D).IsMixedOfWeightsAtMost ι (-1) := by
  have he := hasWeightsAtMost_multConv _ _ (kernel_pure K ι).isMixedOfWeightsAtMost
    ((WeilComplex.isMixedOfWeightsAtMost_toComplex_iff _).mpr (mixed_input hd))
  rw [add_zero] at he
  exact he

theorem part_one (hd : D.sheaf.IsPunctuallyPureOfWeight ι 0) :
    (part ι D 1).IsMixedOfWeightsAtMost ι 0 := by
  simpa only [part, Int.cast_one, neg_add_cancel] using raw_mixed hd 1

theorem part_zero (hd : D.sheaf.IsPunctuallyPureOfWeight ι 0) :
    (part ι D 0).HasWeightsAtMost ι (-1) := by
  simpa only [part, Int.cast_zero, add_zero] using (raw_mixed hd 0).hasWeightsAtMost

theorem part_two (hq : q % 4 = 1) (hd : D.sheaf.IsPunctuallyPureOfWeight ι 0) :
    (part ι D 2).support.Finite := by
  have : IsAffine (kernel K ι).X := inferInstanceAs (IsAffine (LegendreSheaf.legendreBase K))
  have : SmoothOfRelativeDimension 1 ((kernel K ι).X ↘ pt) :=
    inferInstanceAs (SmoothOfRelativeDimension 1 (LegendreSheaf.legendreBase K ↘ pt))
  exact finite_support_top_multConv ι _ (kernel_pure K ι) (kernel_bound ι hq)
    (input D) (isMixedOfWeightsIn_Iic_iff.mpr (mixed_input hd))

theorem raw_trace (D : W) (ι : E →+* ℂ) {n : ℕ} (hn : n ≠ 0) (z : (L n)ˣ) :
    (raw ι D).traceFunction n (gmPoint K n z) =
      -C ((halfTwist K 2 ι : E) ^ n) (values D n) z.val := by
  rw [raw, traceFunction_multConv _ _ hn, C_units, ← Finset.sum_neg_distrib]
  refine Fintype.sum_equiv ((Equiv.inv _).trans (Equiv.mulLeft z)) _ _ fun x ↦ ?_
  change _ = -(_ * (_ * MellinByConference.signed E (↑(z * (z * x⁻¹)⁻¹) : L n)))
  rw [kernel_trace ι hn, WeilComplex.traceFunction_toComplex, input_trace, mul_inv_rev, inv_inv,
    mul_left_comm z, mul_inv_cancel, mul_one, neg_mul, mul_comm _ (values D _ _)]
  rfl

theorem part_trace (D : W) (ι : E →+* ℂ) {n : ℕ} (hn : n ≠ 0) (x : (L n)ˣ) :
    (part ι D 1).traceFunction n (gmPoint K n x) =
      C ((halfTwist K 2 ι : E) ^ n) (values D n) x.val +
      (part ι D 0).traceFunction n (gmPoint K n x) +
      (part ι D 2).traceFunction n (gmPoint K n x) := by
  have : IsAffine (kernel K ι).X := inferInstanceAs (IsAffine (LegendreSheaf.legendreBase K))
  have : SmoothOfRelativeDimension 1 ((kernel K ι).X ↘ pt) :=
    inferInstanceAs (SmoothOfRelativeDimension 1 (LegendreSheaf.legendreBase K ↘ pt))
  have hs (i : ℤ) (hi : i ∉ ({0, 1, 2} : Finset ℤ)) : IsZero ((R i).obj (raw ι D)) :=
    isZero_multConv_sheaf_outside _ _ i (by simp at hi; omega)
  have h := raw_trace D ι hn x
  rw [(raw ι D).traceFunction_eq_sum _ hs] at h
  norm_num [show (2 : ℤ).negOnePow = 1 by decide] at h
  unfold part
  linear_combination -h

end

end Paley.Arithmetic.MellinByConference.Curve.Convolution
