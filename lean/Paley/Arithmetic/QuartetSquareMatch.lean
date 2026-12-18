/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.QuartetSquarePropagation
public import Paley.Arithmetic.JacobiCubeMean
public import Paley.Arithmetic.OrdinaryRecords
public import Paley.Arithmetic.OrdinaryLegendrePair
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
An identity of sums away from finitely many points matches every simple constituent.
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

theorem uniform_list (l : List W) (hl : ∀ A ∈ l, SimplePure ι A) :
    ∃ C : ℝ, ∀ n x, ‖ι (traceList l n x)‖ ≤ C := by
  induction l with
  | nil => exact ⟨0, fun _ _ ↦ by simp [traceList]⟩
  | cons A l ih =>
    obtain ⟨C, hc⟩ := uniform_values (hl A List.mem_cons_self).pure
    obtain ⟨B, hb⟩ := ih (fun _ hx ↦ hl _ (List.mem_cons_of_mem _ hx))
    refine ⟨C + B, fun n x ↦ ?_⟩
    change ‖ι (values A n x + traceList l n x)‖ ≤ C + B
    rw [map_add]
    exact (norm_add_le ..).trans (add_le_add (hc _ _) (hb _ _))

theorem match_term {l r : List W} (hl : ∀ A ∈ l, SimplePure ι A)
    (hr : ∀ A ∈ r, SimplePure ι A)
    (he : Sparse (K := K) (fun n t ↦ traceList l n t - traceList r n t)) (hg : G ∈ l) :
    ∃ A ∈ r, values A = values G := by
  by_contra! hn
  obtain ⟨c, _, hp, hc⟩ := total_positive l hl (hl G hg)
  have hz := total_zero r G ι (fun A ha ↦ dot_distinct (hr A ha) (hl G hg) (hn A ha))
  have hd : Third.small (K := K) (fun n t ↦ ι (traceList l n t - traceList r n t)) := by
    obtain ⟨B, hb⟩ := uniform_list l hl
    obtain ⟨C, hC⟩ := uniform_list r hr
    refine Third.small.sparse ?_ (B := B+C) (fun n t ↦ ?_)
    · obtain ⟨M, hM⟩ := he
      refine ⟨M, ?_⟩
      filter_upwards [hM] with n hn
      obtain ⟨s, hs, ht⟩ := hn
      exact ⟨s, hs, fun z hz ↦ by rw [ht z hz, map_zero]⟩
    rw [map_sub]
    exact (norm_sub_le ..).trans (add_le_add (hb _ _) (hC _ _))
  have hm : Mean (fun n ↦ dot ι n (totalTor l n) (tor G n)) 0 := by
    apply hz.of_diff
    simp_rw [← dot_sub]
    exact hd.dot_limit (F := fun n t ↦ traceList l n t - traceList r n t) (hl G hg)
  exact (hp hg).ne (tendsto_nhds_unique hm hc)

theorem mask_ordinary {t : K} (o : OrdinaryExpansion ι D)
    (p : OrdinaryExpansion ι (twistAt t D)) (hg : G ∈ o.terms) :
    ∃ A ∈ p.terms, values A = values (twistAt t G) := by
  classical
  let l := o.terms.map (twistAt t)
  have hl (A : W) (ha : A ∈ l) : SimplePure ι A := by
    obtain ⟨B, hb, rfl⟩ := List.mem_map.mp ha
    exact (o.simple B hb).atRoot t
  refine match_term hl p.simple ?_ (List.mem_map_of_mem hg)
  refine ⟨3, ?_⟩
  filter_upwards [eventually_gt_atTop 0] with n hn
  refine ⟨{0, 1, algebraMap K (L n) t}, ?_, ?_⟩
  · grw [Finset.card_insert_le, Finset.card_insert_le, Finset.card_singleton]
  intro u hu
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu
  have he : traceList l n u =
      chi E (u - algebraMap K (L n) t) * traceList o.terms n u := by
    simp only [l, traceList, List.map_map, Function.comp_def,
      values_twistAt _ _ hn.ne' hu.2.2, sum_scale]
  rw [he, p.trace hn.ne' hu.1 hu.2.1, o.trace hn.ne' hu.1 hu.2.1,
    values_twistAt _ _ hn.ne' hu.2.2, mul_left_comm, sub_self]

end QuartetSquare

end Vertex

end

end Paley.Arithmetic.MellinByConference.Curve.Convolution
