/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.QuartetSquareMatch
public import Paley.Arithmetic.OrdinarySlope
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
At a regular point the ordinary kernel has two roots of absolute value one.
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

variable {x y : StableVertex K ι} {t : K}

theorem regular_roots (o : OrdinaryExpansion ι D) (ht : away t) :
    ∃ a c : E, ‖ι a‖ = 1 ∧ ‖ι c‖ = 1 ∧
      pool o.terms (fun F ↦ rootsOf (stalkAt F t)) =
        (rootsOf (stalkAt D t)).map (a * ·) + (rootsOf (stalkAt D t)).map (c * ·) := by
  have h₀ := linePoint_injective.ne ht.1
  have h₁ := linePoint_injective.ne ht.2
  obtain ⟨a, c, he, hac⟩ := o.leg.pair _ h₀ h₁
  have ha := o.leg.pure.stalk_bound t a (NecklaceTwistedOrigin.eigen
    (show a ∈ spectrumAt o.kernel (linePoint t) by rw [he]; simp))
  have hc := o.leg.pure.stalk_bound t c (NecklaceTwistedOrigin.eigen
    (show c ∈ spectrumAt o.kernel (linePoint t) by rw [he]; simp))
  have h : ‖ι a‖ * ‖ι c‖ = 1 := by rw [← norm_mul, ← map_mul, hac, map_one, norm_one]
  refine ⟨a, c, ha.antisymm (h ▸ mul_le_of_le_one_right (norm_nonneg _) hc),
    hc.antisymm (h ▸ mul_le_of_le_one_left (norm_nonneg _) ha), ?_⟩
  apply power_sums
  intro n
  change psum (pool o.terms fun F ↦ spectrumAt F (linePoint t)) n =
    psum ((spectrumAt D (linePoint t)).map (a * ·) + (spectrumAt D (linePoint t)).map (c * ·)) n
  rw [o.regular _ h₀ h₁, he, psum_add, psum_mul, psum_mul]
  simp [psum, add_mul]

theorem plus_ordinary (ht : away t) (h : 0 < plus x.val t 0) (hy : y ∈ ostep hq x) :
    0 < plus y.val t 0 := by
  let o := oactual hq y
  have hm : x.val.rep ∈ o.terms := List.mem_map_of_mem (ostep_back hq hy)
  obtain ⟨a, c, ha, hc, he⟩ := regular_roots o ht
  simp only [plus, height, pow_zero, Nat.cast_pos, Multiset.card_pos] at h ⊢
  obtain ⟨z, hz⟩ := Multiset.exists_mem_of_ne_zero h
  obtain ⟨hz, hl⟩ := Multiset.mem_filter.mp hz
  have hz' : z ∈ pool o.terms (fun F ↦ rootsOf (stalkAt F t)) :=
    (mem_pool _ _ _).mpr ⟨_, hm, hz⟩
  rw [he] at hz'
  intro hn
  have aux (v : E) (hv : ‖ι v‖ = 1) (hm : z ∈ (stalkRoots y.val t).map (v * ·)) : False := by
    obtain ⟨w, hw, rfl⟩ := Multiset.mem_map.mp hm
    rw [map_mul, norm_mul, hv, one_mul] at hl
    exact Multiset.notMem_zero _ (hn ▸ Multiset.mem_filter.mpr ⟨hw, hl⟩)
  exact (Multiset.mem_add.mp hz').elim (aux _ ha) (aux _ hc)

theorem minus_ordinary (ht : away t) (h : 0 < minus x.val t 0) (hy : y ∈ ostep hq x) :
    0 < minus y.val t 0 := by
  let o := oactual hq y
  have hm : x.val.rep ∈ o.terms := List.mem_map_of_mem (ostep_back hq hy)
  obtain ⟨p⟩ := ordinary_expansion hq (y.val.pure.atRoot t)
  obtain ⟨A, ha, he⟩ := mask_ordinary o p hm
  have hr := p.rank_regular ht.1 ht.2
  have hh : lineRank A t ≤ (p.terms.map fun F ↦ lineRank F t).sum :=
    List.single_le_sum (fun _ _ ↦ Nat.zero_le _) _ (List.mem_map_of_mem ha)
  rw [minus, height, oppositeRoots, ← roots_congr he t, NecklaceTwistedOrigin.roots_card] at h
  rw [minus, height, opposite_card]
  change (0 : ℤ) < lineRank A t at h
  omega

theorem Visible.ordinary (h : Visible x.val) (hy : y ∈ ostep hq x) : Visible y.val := by
  obtain ⟨t, ht, he⟩ := h
  refine ⟨t, ht, ?_⟩
  rw [depth] at he ⊢
  rcases lt_or_ge 0 (plus x.val t 0) with hp | hp
  · exact add_pos_of_pos_of_nonneg (plus_ordinary hq ht hp hy) (height_nonneg ..)
  exact add_pos_of_nonneg_of_pos (height_nonneg ..) (minus_ordinary hq ht (by omega) hy)

theorem Visible.oray (h : Visible x.val) (n : ℕ) : Visible (Vertex.oray hq x n).val := by
  induction n with
  | zero => exact h
  | succ n ih =>
    apply ih.ordinary hq
    unfold Vertex.oray
    rw [MellinConstituents.Action.ray_succ]
    exact (Vertex.ordinary hq).up_mem _ _

end QuartetSquare

end Vertex

end

end Paley.Arithmetic.MellinByConference.Curve.Convolution
