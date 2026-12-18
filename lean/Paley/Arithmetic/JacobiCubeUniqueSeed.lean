/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.JacobiCubeSameStep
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
Recover a three-point column from its full cubic image.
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

open MellinConstituents

namespace Third

variable {x y : Vertex K ι} {a c d : K}

theorem seed_rotate (h : x.Seed a c d) : x.Seed c d a := by
  classical
  refine ⟨h.good, h.data, h.size, ?_, ?_, ?_⟩
  · intro n hn t
    rw [h.val _ hn]
    simp only [characterProduct, List.map_cons, List.prod_cons, List.map_nil, List.prod_nil]
    ring
  · intro t ht
    apply h.unit
    simp only [List.mem_cons, List.not_mem_nil] at ht ⊢
    tauto
  intro t ht
  apply h.full
  simp only [List.mem_cons, List.not_mem_nil] at ht ⊢
  tauto

theorem seed_sums (h : x.Seed a c d) : middleRank x.rep + infRank x.rep = 2 := by
  have hm : x.mass = 3 := by rw [← h.good.quad.euler, h.data]; decide
  have hz : x.z = 1 := by
    rw [← first_zero, show x.first 0 = x.cumulative (-1) from rfl, ← h.good.quad.cdf, h.data]
    rw [show (-1 : ℤ) = -((0 : ℕ) + 1 : ℤ) by norm_num, MellinBlocks.cdf_first]
    decide
  rw [mass, hz, p, i] at hm
  omega

include hq in
theorem seed_opp_rank (h : x.Seed a c d) (ha : a ≠ c) (hb : a ≠ d) (hc : c ≠ d) :
    lineRank (twistAt a x.rep) a = 1 := by
  obtain ⟨u, -, -, he⟩ := opposite_seed hq h ha hb hc
  rw [← opposite_card]
  change (opp x a).card = _
  rw [he, Multiset.card_singleton]

theorem flat_of_same_step (h : x.Seed a c d) (h0 : a ≠ 0) (h1 : c ≠ 0) (h2 : d ≠ 0)
    (ha : a ≠ c) (hb : a ≠ d) (hc : c ≠ d) (e : step hq y = step hq x) :
    ∃ u : Eˣ, ∀ n, n ≠ 0 → ∀ t,
      values (twistAt d (twistAt c (twistAt a y.rep))) n t = (u : E) ^ n := by
  apply three_mask y.pure ha hb hc
  · have he := (size_inj hq e).trans h.size
    unfold size at he
    omega
  · rw [sums_inj hq e, seed_sums h]
  · rw [opp_card_inj hq e h0, seed_opp_rank hq h ha hb hc]
  · rw [opp_card_inj hq e h1, seed_opp_rank hq (seed_rotate h) hc ha.symm hb.symm]
  · rw [opp_card_inj hq e h2, seed_opp_rank hq (seed_rotate (seed_rotate h)) hb.symm hc.symm ha]

theorem seed_inj (hp : ringChar K % 4 = 1) (h : x.Seed a c d)
    (h0 : a ≠ 0) (h1 : c ≠ 0) (h2 : d ≠ 0) (ha : a ≠ c) (hb : a ≠ d) (hc : c ≠ d)
    (e : step hq y = step hq x) : y = x := by
  obtain ⟨u, hu⟩ := flat_of_same_step hq h h0 h1 h2 ha hb hc e
  obtain ⟨v, hv⟩ := flat_of_same_step hq h h0 h1 h2 ha hb hc rfl
  let A := algebraMap K (L 1)
  have he := opp_value_inj hq hp e h0
  have he' := hu 1 one_ne_zero (A a)
  have he'' := hv 1 one_ne_zero (A a)
  rw [pow_one, values_twistAt _ _ one_ne_zero (A.injective.ne hb),
    values_twistAt _ _ one_ne_zero (A.injective.ne ha), he] at he'
  rw [pow_one, values_twistAt _ _ one_ne_zero (A.injective.ne hb),
    values_twistAt _ _ one_ne_zero (A.injective.ne ha)] at he''
  have heq : (u : E) = v := he'.symm.trans he''
  apply ext
  apply unmask y.pure x.pure (t := a)
  apply unmask (y.pure.atRoot a) (x.pure.atRoot a) (t := c)
  apply unmask ((y.pure.atRoot a).atRoot c) ((x.pure.atRoot a).atRoot c) (t := d)
  refine ((((y.pure.atRoot a).atRoot c).atRoot d).same
    (((x.pure.atRoot a).atRoot c).atRoot d) ?_).1
  refine ⟨0, ?_⟩
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact ⟨∅, le_rfl, fun t _ ↦ by rw [hu n hn.ne', hv n hn.ne', heq, sub_self]⟩

end Third

end Vertex

end

end Paley.Arithmetic.MellinByConference.Curve.Convolution
