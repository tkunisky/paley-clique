/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.QuartetSquareDatum
public import Paley.Arithmetic.OrdinaryReciprocity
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
Recover constituents of a sum on the punctured torus.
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

variable {l m : List (LisseOnDenseOpen K 2)}

theorem common (hl : ∀ A ∈ l, SimplePure ι A) (hm : ∀ A ∈ m, SimplePure ι A)
    (he : ∀ n, n ≠ 0 → ∀ t, t ≠ 0 → t ≠ 1 → traceList l n t = traceList m n t)
    (hd : D ∈ l) : ∃ F ∈ m, values F = values D := by
  have hs := hl D hd
  obtain ⟨a, -, ha, h⟩ := total_positive l hl hs
  by_contra! hn
  have hz := total_zero m D ι fun A hA ↦ dot_distinct (hm A hA) hs (hn A hA)
  apply (ha hd).ne
  apply tendsto_nhds_unique hz
  apply h.of_diff
  obtain ⟨r, hr, hl'⟩ := list_bound l hl
  obtain ⟨s, hv, hm'⟩ := list_bound m hm
  obtain ⟨u, hu⟩ := uniform_values hs.pure
  have hc : 1 < Q := by exact_mod_cast Finite.one_lt_card
  refine squeeze_zero_norm' ?_ ((tendsto_const_nhds (x := s * u + r * u)).div_atTop
    (tendsto_pow_atTop_atTop_of_one_lt hc))
  filter_upwards [eventually_gt_atTop 0] with n hn'
  rw [dot, dot, ← sub_div, ← Finset.sum_sub_distrib, Finset.sum_eq_single (1 : (L n)ˣ),
    norm_div, Real.norm_of_nonneg (by positivity : 0 ≤ Q ^ n)]
  · apply div_le_div_of_nonneg_right _ (by positivity)
    exact (norm_sub_le _ _).trans (add_le_add
      ((innerValue_bound _ _ _).trans (mul_le_mul (hm' n _) (hu n _) (norm_nonneg _) hv))
      ((innerValue_bound _ _ _).trans (mul_le_mul (hl' n _) (hu n _) (norm_nonneg _) hr)))
  · intro x _ hx
    have hx' : x.val ≠ 1 := fun h ↦ hx (Units.ext h)
    rw [totalTor, totalTor, he n hn'.ne' _ x.ne_zero hx', sub_self]
  simp

theorem leg_hit (hl : Leg ι D) (hg : Datum ι G)
    {A : W} (ha : Blank ι A) (o : OrdinaryExpansion ι D) :
    (∃ F ∈ o.terms, values F = values A) ∧ (∃ F ∈ o.terms, values F = values G) := by
  have hs : ∀ F ∈ [A, G], SimplePure ι F := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro _ (rfl|rfl)
    · exact ha.pure
    exact hg.pure
  have he : ∀ n, n ≠ 0 → ∀ t, t ≠ 0 → t ≠ 1 → traceList [A, G] n t = traceList o.terms n t := by
    intro n hn t ht hu
    rw [o.trace hn ht hu, hl.val n hn]
    simp only [traceList, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      ha.val n hn, hg.val n hn t ht hu]
    ring
  exact ⟨common hs o.simple he (by simp), common hs o.simple he (by simp)⟩

end QuartetSquare

end Vertex

end

end Paley.Arithmetic.MellinByConference.Curve.Convolution
