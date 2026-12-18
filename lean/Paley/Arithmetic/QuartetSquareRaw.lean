/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.QuartetSquareSupport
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
Restriction to the open curve gives a mixed complex with no punctual subobject in degree one.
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

open LegendreSheaf
attribute [local instance] parameter_open parameter_qc torus_smooth

local notation "R" i:max => WeilComplex.homologySheaf i

def raw (ι : E →+* ℂ) (D : W) := multConv (kernel hq ι) (toComplex.obj (input D))

def part (ι : E →+* ℂ) (D : W) (i : ℤ) := (R i).obj (raw hq ι D)

theorem raw_mixed (hd : D.sheaf.IsPunctuallyPureOfWeight ι 0) :
    (raw hq ι D).IsMixedOfWeightsAtMost ι (-1) := by
  have he := hasWeightsAtMost_multConv _ _ (kernel_pure hq ι).isMixedOfWeightsAtMost
    ((WeilComplex.isMixedOfWeightsAtMost_toComplex_iff _).mpr (mixed_input hd))
  rw [add_zero] at he
  exact he

theorem part_one (hd : D.sheaf.IsPunctuallyPureOfWeight ι 0) :
    (part hq ι D 1).IsMixedOfWeightsAtMost ι 0 := by
  simpa only [part, Int.cast_one, neg_add_cancel] using raw_mixed hq hd 1

theorem part_zero (hd : D.sheaf.IsPunctuallyPureOfWeight ι 0) :
    (part hq ι D 0).HasWeightsAtMost ι (-1) := by
  simpa only [part, Int.cast_zero, add_zero] using (raw_mixed hq hd 0).hasWeightsAtMost

theorem part_two (hd : D.sheaf.IsPunctuallyPureOfWeight ι 0) :
    (part hq ι D 2).support.Finite := by
  have : IsAffine (kernel hq ι).X := inferInstanceAs (IsAffine (LegendreSheaf.legendreBase K))
  have : SmoothOfRelativeDimension 1 ((kernel hq ι).X ↘ pt) :=
    inferInstanceAs (SmoothOfRelativeDimension 1 (LegendreSheaf.legendreBase K ↘ pt))
  exact Bounded.finite_support_top_multConv ι _ (kernel_pure hq ι) (kernel_bound hq ι)
    (input D) (isMixedOfWeightsIn_Iic_iff.mpr (mixed_input hd))

theorem raw_trace (D : W) (ι : E →+* ℂ) {n : ℕ} (hn : n ≠ 0) (z : (L n)ˣ) :
    (raw hq ι D).traceFunction n (gmPoint K n z) =
      -squareRaw ((halfTwist K 2 ι : E) ^ n) (values D n) z.val := by
  rw [raw, traceFunction_multConv _ _ hn, squareRaw_units, convolve, ← Finset.sum_neg_distrib]
  refine Fintype.sum_equiv ((Equiv.inv _).trans (Equiv.mulLeft z)) _ _ fun x ↦ ?_
  simp only [Equiv.trans_apply, Equiv.inv_apply, Equiv.coe_mulLeft]
  rw [kernel_trace hq ι hn, WeilComplex.traceFunction_toComplex, input_trace, mul_inv_rev, inv_inv,
    mul_left_comm z, mul_inv_cancel, mul_one]
  ring

theorem part_trace (D : W) (ι : E →+* ℂ) {n : ℕ} (hn : n ≠ 0) (x : (L n)ˣ) :
    (part hq ι D 1).traceFunction n (gmPoint K n x) =
      squareRaw ((halfTwist K 2 ι : E) ^ n) (values D n) x.val +
      (part hq ι D 0).traceFunction n (gmPoint K n x) +
      (part hq ι D 2).traceFunction n (gmPoint K n x) := by
  have : IsAffine (kernel hq ι).X := inferInstanceAs (IsAffine (LegendreSheaf.legendreBase K))
  have : SmoothOfRelativeDimension 1 ((kernel hq ι).X ↘ pt) :=
    inferInstanceAs (SmoothOfRelativeDimension 1 (LegendreSheaf.legendreBase K ↘ pt))
  have hs (i : ℤ) (hi : i ∉ ({0, 1, 2} : Finset ℤ)) : IsZero ((R i).obj (raw hq ι D)) :=
    isZero_multConv_sheaf_outside _ _ i (by simp at hi; omega)
  have h := raw_trace hq D ι hn x
  rw [(raw hq ι D).traceFunction_eq_sum _ hs] at h
  norm_num [show (2 : ℤ).negOnePow = 1 by decide] at h
  unfold part
  linear_combination -h

open WeilComplex

theorem raw_lower (ι : E →+* ℂ) (D : W) : (raw hq ι D).IsCurvePerverseGE 2 := by
  have : IsAffine (kernel hq ι).X := inferInstanceAs (IsAffine (LegendreSheaf.legendreBase K))
  have : SmoothOfRelativeDimension 1 ((kernel hq ι).X ↘ pt) :=
    inferInstanceAs (SmoothOfRelativeDimension 1 (LegendreSheaf.legendreBase K ↘ pt))
  have : IsOpenImmersion (kernel hq ι).inc := parameter_open K
  have hc := compact_input D
  have hp := MellinMultConv.perverse_of_compact _ 1 (isGE_toComplex_obj (input D)) hc
  exact MellinMultConv.perverse_of_compact _ 2 (isGE_multConv_of_perverse (kernel hq ι) _ 1 hp)
    (MellinMultConv.compact_mult (kernel hq ι) _ hc)

theorem part_clean (ι : E →+* ℂ) (D : W) : NoPunctual (part hq ι D 1) :=
  (raw_lower hq ι D).2

theorem no_zero (ι : E →+* ℂ) (D : W) : IsZero (part hq ι D 0) :=
  (raw_lower hq ι D).1 0 (by decide)

end QuartetSquare

end Vertex

end

end Paley.Arithmetic.MellinByConference.Curve.Convolution
