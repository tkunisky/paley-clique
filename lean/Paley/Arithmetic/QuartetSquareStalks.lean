/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.QuartetSquareConstituents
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
Each marked point contributes a single root of weight minus two.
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

include hq in
theorem Datum.mark (h : Datum ι G) {a : K} (ha : a = 0 ∨ a = 1) :
    rootsOf (stalkAt G a) = {b ^ 2} := by
  obtain ⟨D,hd⟩ := exists_leg hq ι
  obtain ⟨o⟩ := ordinary_expansion hq hd.pure
  obtain ⟨A,ha'⟩ := exists_blank (K := K) ι
  have he := o.marked_spectrum hq ha
  have hu : rootsOf (stalkAt A a) = {1} := by
    apply roots_single _ one_ne_zero
    intro n hn
    rw [one_pow, ← ha'.val n hn (algebraMap K _ a), rational]
  have hl : lower ι {b} = {b} := by
    apply Multiset.filter_eq_self.mpr
    intro u hu
    rw [Multiset.mem_singleton.mp hu]
    exact half_lt_one K ι
  have eq : (pool o.terms fun F ↦ rootsOf (stalkAt F a)) =
      rootsOf (stalkAt A a) + rootsOf (stalkAt G a) := pool_eq hd h ha' o (linePoint a)
  rw [eq, hu, hd.mark hq ha, hl, Multiset.map_singleton, Multiset.map_singleton,
    inv_mul_cancel₀ (Units.ne_zero _), add_comm, ← sq] at he
  exact add_right_cancel he

include hq in
theorem Datum.full (h : Datum ι G) (x : (Y).finitePoints)
    (hx : x ≠ linePoint 0) (hy : x ≠ linePoint 1) :
    Module.finrank E (G.directImage.stalk x).carrier = 3 := by
  obtain ⟨D,hd⟩ := exists_leg hq ι
  obtain ⟨o⟩ := ordinary_expansion hq hd.pure
  obtain ⟨A,ha'⟩ := exists_blank (K := K) ι
  have he := o.regular x hx hy 0
  rw [pool_eq hd h ha' o, psum_zero, Multiset.card_add, psum_zero, psum_zero,
    spectrumAt, spectrumAt, spectrumAt, spectrumAt, roots_card, roots_card, roots_card,
    roots_card, o.leg.regular x hx hy, hd.regular x hx hy] at he
  have hr := Nat.cast_injective (R := E) (he.trans (Nat.cast_mul 2 2).symm)
  have ha := rk_le A x
  have hg := rk_le G x
  rw [ha'.rank] at ha
  rw [h.rank] at hg
  omega

include hq in
theorem Datum.value (h : Datum ι G) {n : ℕ} (hn : n ≠ 0) (t : L n) :
    values G n t = legTrace ι n t ^ 2 - if t = 0 ∨ t = 1 then 0 else 1 := by
  split
  next he =>
    obtain ⟨a, ha, rfl⟩ : ∃ a : K, (a = 0 ∨ a = 1) ∧ t = algebraMap K _ a := by
      rcases he with rfl | rfl
      · exact ⟨0, .inl rfl, (map_zero _).symm⟩
      exact ⟨1, .inr rfl, (map_one _).symm⟩
    obtain ⟨D,hd⟩ := exists_leg hq ι
    rw [← hd.val _ hn, rational, rational, ← psum_roots, ← psum_roots,
      h.mark hq ha, hd.mark hq ha, sub_zero]
    simp [psum, pow_right_comm]
  next he => exact h.val n hn _ (not_or.mp he).1 (not_or.mp he).2

end QuartetSquare

end Vertex

end

end Paley.Arithmetic.MellinByConference.Curve.Convolution
