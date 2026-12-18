/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.OrdinaryParity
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
All ordinary factors have the same two-adic slope as the input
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

include hq in
theorem Leg.normal (h : Leg ι D) : Normal D 1 := by
  obtain ⟨v, hv⟩ := exists_normal h.pure.simple
  have he : b ∈ rootsOf (stalkAt D 0) := by rw [h.mark hq (.inl rfl)]; simp
  have hr := hv.stalk 0 b (NecklaceTwistedOrigin.eigen he)
  rwa [← hr, norm_half] at hv

namespace OrdinaryExpansion

variable (o : OrdinaryExpansion ι D)

include o hq in
theorem slope_at {r : ℝ} (hn : Normal D r) (hg : G ∈ o.terms)
    (z : (Y).finitePoints) (hz : z ≠ linePoint 0) (hy : z ≠ linePoint 1)
    (x : E) (hx : x ∈ spectrumAt G z) : ‖x‖ = r ^ deg₀ z.val := by
  obtain ⟨a, c, he, -⟩ := o.leg.pair z hz hy
  have hs : pool o.terms (fun F ↦ spectrumAt F z) =
      (spectrumAt D z).map (a * ·) + (spectrumAt D z).map (c * ·) := by
    apply power_sums
    intro n
    change psum _ n = psum _ n
    rw [o.regular z hz hy, he, psum_add, psum_mul, psum_mul]
    simp [psum, add_mul]
  have hp : x ∈ pool o.terms (fun F ↦ spectrumAt F z) :=
    (mem_pool _ _ _).mpr ⟨G, hg, hx⟩
  have hb (w : E) (hw : w ∈ spectrumAt o.kernel z) : ‖w‖ = 1 := by
    have ht := (o.leg.normal hq).line z w (NecklaceTwistedOrigin.eigen hw)
    rwa [one_pow] at ht
  have hf (w : E) (hw : w ∈ spectrumAt o.kernel z)
      (hm : x ∈ (spectrumAt D z).map (w * ·)) : ‖x‖ = r ^ deg₀ z.val := by
    obtain ⟨t, ht, rfl⟩ := Multiset.mem_map.mp hm
    rw [norm_mul, hb w hw, one_mul]
    exact hn.line z t (NecklaceTwistedOrigin.eigen ht)
  rw [hs] at hp
  exact (Multiset.mem_add.mp hp).elim (hf a (by rw [he]; simp)) (hf c (by rw [he]; simp))

include o hq in
theorem normal {r : ℝ} (hr : 0 ≤ r) (hn : Normal D r) (hg : G ∈ o.terms) :
    Normal G r := by
  classical
  have hG := o.simple _ hg
  obtain ⟨v, hv⟩ := exists_normal hG.simple
  obtain ⟨z, hz, he⟩ := exists_full G {linePoint 0, linePoint 1}
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz
  have hp : 0 < (spectrumAt G z).card := by
    rw [spectrumAt, roots_card, he]
    exact rank_positive G hG.simple
  obtain ⟨x, hx⟩ := Multiset.card_pos_iff_exists_mem.mp hp
  have hx' := hv.line z x (NecklaceTwistedOrigin.eigen hx)
  have hu := o.slope_at hq hn hg z hz.1 hz.2 x hx
  have hs := (pow_left_inj₀ (norm_nonneg _) hr ((Y ↘ pt).degreeOver_ne_zero z.property)).mp
    (hx'.symm.trans hu)
  rwa [hs] at hv

end OrdinaryExpansion

end Vertex

end

end Paley.Arithmetic.MellinByConference.Curve.Convolution
