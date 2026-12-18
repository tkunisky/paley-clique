/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.OrdinaryRays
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
Reciprocal eigenvalues at every closed point off the two Legendre marks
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

open LegendreSheaf LegendreSecondMoment NecklaceLocalFourier
local notation "deg₀" => Scheme.Hom.degreeOver (Y ↘ pt)

omit [Fact (ringChar K ≠ 2)] in
theorem coord_marks (z : (Y).finitePoints) (hz : z ≠ linePoint 0)
    (hy : z ≠ linePoint 1) {d : ℕ} (hd : d ≠ 0) (he : deg₀ z.val ∣ d) :
    ∃ t : L d, locus t = z ∧ t ≠ 0 ∧ t ≠ 1 := by
  obtain ⟨t, ht⟩ := coord_exists z hd he
  refine ⟨t, ht, fun h ↦ hz ?_, fun h ↦ hy ?_⟩
  · rw [← ht, h, ← map_zero (algebraMap K _), locus_base]
  rw [← ht, h, ← map_one (algebraMap K _), locus_base]

theorem Leg.spectrum (h : Leg ι D) {d : ℕ} (hd : d ≠ 0) (t : L d)
    [Fact (ringChar (galoisExtension K d) ≠ 2)] (ht : t ≠ 0) (hu : t ≠ 1)
    (he : deg₀ (locus t).val = d) :
    spectrumAt D (locus t) =
      (rootsOf ((legendreSheaf (L d) 2).stalk (parameterPoint t ht hu))).map (b ^ d * ·) := by
  apply psum_ext (roots_nonzero _) (scaled_ne_zero (pow_ne_zero _ (Units.ne_zero _))
    (roots_nonzero _))
  intro n hn
  have hv := spectrum_value D _ (liftPoint hd t n)
  rw [locus_lift hd t n hn, he, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hd)] at hv
  refine hv.trans ?_
  rw [h.val _ (mul_ne_zero hd hn), legTrace, psum_mul, psum_roots, pow_mul, neg_mul,
    ← mul_neg]
  congr 1
  unfold tr
  rw [LegendreSymPower.trace_pow, traceFunction_legendreSheaf_extension t ht hu (by omega)]
  unfold cubicSum
  congr 1
  refine Fintype.sum_equiv (tower hd n hn).toEquiv _ _ fun y ↦ ?_
  have hχ (x : L (d * n)) : chi E (tower hd n hn x) = chi E x := sign_equiv (tower hd n hn) x
  rw [← hχ, map_mul, map_mul, map_sub, map_one, map_sub, tower_lift]
  rfl

theorem Leg.pair (h : Leg ι D) (z : (Y).finitePoints) (hz : z ≠ linePoint 0)
    (hy : z ≠ linePoint 1) :
    ∃ a c : E, spectrumAt D z = {a, c} ∧ a * c = 1 := by
  let d := deg₀ z.val
  have hd : d ≠ 0 := (Y ↘ pt).degreeOver_ne_zero z.property
  obtain ⟨t, ht, ht₀, ht₁⟩ := coord_marks z hz hy hd (dvd_refl _)
  have : Fact (ringChar (L d) ≠ 2) := ⟨by rw [← Algebra.ringChar_eq K]; exact Fact.out⟩
  let M := (legendreSheaf (L d) 2).stalk (parameterPoint t ht₀ ht₁)
  have hm : (rootsOf M).card = 2 := (roots_card _).trans (finrank_stalk_legendreSheaf _ _ _)
  obtain ⟨a, c, hac⟩ := Multiset.card_eq_two.mp hm
  have hp : (rootsOf M).prod = (Fintype.card (L d) : E) := by
    rw [rootsOf, ← Module.End.det_eq_prod_roots_charpoly_of_splits (IsAlgClosed.splits _)]
    exact (det_frob_legendreSheaf t ht₀ ht₁).trans (by rw [Nat.card_eq_fintype_card])
  rw [hac, Multiset.prod_pair] at hp
  refine ⟨b ^ d * a, b ^ d * c, ?_, ?_⟩
  · have e := h.spectrum hd t ht₀ ht₁ (by rw [ht])
    rw [ht] at e
    exact e.trans (by rw [show (rootsOf M) = _ from hac]; simp)
  rw [mul_mul_mul_comm, ← sq, hp, half_pow_sq ι hd]

end Vertex

end

end Paley.Arithmetic.MellinByConference.Curve.Convolution
