/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.OrdinaryExpansionTrace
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
Reversing an edge of the ordinary constituent graph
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

omit [Fact (ringChar K ≠ 2)] in
theorem leg_inner (ι : E →+* ℂ) (n : ℕ) (t : L n) (u v : E) :
    innerValue ι (legTrace ι n t * u) v = innerValue ι (legTrace ι n t * v) u := by
  rw [innerValue_symm ι _ u]
  simp only [innerValue, map_mul, legTrace_real]
  ring_nf

theorem total_unit_bound (o : OrdinaryExpansion ι D) (hg : SimplePure ι G) :
    ∃ C : ℝ, ∀ n, ‖innerValue ι (totalTor o.terms n 1) (tor G n 1)‖ ≤ C := by
  obtain ⟨r, hr, he⟩ := list_bound o.terms o.simple
  obtain ⟨s, hs⟩ := uniform_values hg.pure
  exact ⟨r * s, fun n ↦ (innerValue_bound _ _ _).trans
    (mul_le_mul (he n _) (hs n _) (norm_nonneg _) hr)⟩

namespace OrdinaryExpansion

variable (o : OrdinaryExpansion ι D) (p : OrdinaryExpansion ι G)

include o p in
theorem swap (hd : SimplePure ι D) (hg : SimplePure ι G) {a : ℝ}
    (ha : Mean (fun n ↦ dot ι n (totalTor o.terms n) (tor G n)) a) :
    Mean (fun n ↦ dot ι n (totalTor p.terms n) (tor D n)) a := by
  obtain ⟨r, hr⟩ := total_unit_bound o hg
  obtain ⟨s, hs⟩ := total_unit_bound p hd
  have hc : 1 < Q := by exact_mod_cast Finite.one_lt_card
  apply ha.of_diff
  refine squeeze_zero_norm' ?_ ((tendsto_const_nhds (x := s + r)).div_atTop
    (tendsto_pow_atTop_atTop_of_one_lt hc))
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [dot, dot, ← sub_div, ← Finset.sum_sub_distrib, Finset.sum_eq_single (1 : (L n)ˣ),
    norm_div, Real.norm_of_nonneg (by positivity : 0 ≤ Q ^ n)]
  · exact div_le_div_of_nonneg_right ((norm_sub_le _ _).trans (add_le_add (hs n) (hr n)))
      (by positivity)
  · intro x _ hx
    have hx' : x.val ≠ 1 := fun h ↦ hx (Units.ext h)
    rw [totalTor, totalTor, p.trace hn.ne' x.ne_zero hx', o.trace hn.ne' x.ne_zero hx',
      tor, tor, leg_inner, sub_self]
  simp

include o p in
theorem reciprocal (hd : SimplePure ι D) (hg : G ∈ o.terms) :
    ∃ A ∈ p.terms, values A = values D := by
  by_contra! h
  obtain ⟨c, -, hp, hc⟩ := total_positive o.terms o.simple (o.simple G hg)
  have hz := total_zero p.terms D ι (fun A hA ↦ dot_distinct (p.simple A hA) hd (h A hA))
  exact (hp hg).ne (tendsto_nhds_unique hz (o.swap p hd (o.simple _ hg) hc))

include o in
theorem reflects {G : W} (hg : G ∈ o.terms) {a : K} (ha : away a) (h : Drop G a) :
    Drop D a := by
  have hle : deficit G a ≤ (o.terms.map fun F ↦ deficit F a).sum :=
    List.single_le_sum (fun _ _ ↦ Nat.zero_le _) _
      (List.mem_map_of_mem (f := fun F ↦ deficit F a) hg)
  rw [o.deficit_regular ha.1 ha.2] at hle
  unfold Drop at *
  unfold deficit at hle
  omega

include hq o in
theorem drop (hd : SimplePure ι D) (hg : G ∈ o.terms) {a : K} (ha : away a) (h : Drop D a) :
    Drop G a := by
  obtain ⟨p⟩ := ordinary_expansion hq (o.simple G hg)
  obtain ⟨A, hA, he⟩ := o.reciprocal p hd hg
  exact p.reflects hA ha (iso_drop (values_iso hd (p.simple A hA) he.symm).some h)

include hq o in
theorem stable (hd : SimplePure ι D) (hs : Three (Drop D)) (hg : G ∈ o.terms) :
    Three (Drop G) :=
  hs.mono fun _ ha h ↦ o.drop hq hd hg ha h

end OrdinaryExpansion

end Vertex

end

end Paley.Arithmetic.MellinByConference.Curve.Convolution
