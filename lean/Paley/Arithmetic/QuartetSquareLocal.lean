/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.QuartetSquareScaling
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
Local terms for sums and for points of full stalk rank.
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

local notation "A" n:max => algebraMap K (L n)

omit [Fact (ringChar K ≠ 2)] in
theorem slight_add (s u : Multiset E) :
    slight K ι (s + u) = slight K ι s + slight K ι u := by
  simp only [slight, lower_sum, Multiset.map_add]
  abel

omit [Fact (ringChar K ≠ 2)] in
theorem slight_zero : slight K ι 0 = 0 := by simp [slight, lower]

theorem small_at (hd : SimplePure ι D) (t : K) :
    SmallRoots ι (slight K ι (rootsOf (stalkAt D t))) :=
  slight_small K (roots_nonzero _) (fun _ hz ↦ hd.stalk_bound t _ (NecklaceTwistedOrigin.eigen hz))

theorem values_list (hq : q % 4 = 1) (l : List W)
    (hs : ∀ D ∈ l, SimplePure ι D) (hm : ∀ D ∈ l, Marked D)
    {t : K} (ht : t ≠ 0) :
    let r := slight K ι (pool l (fun D ↦ rootsOf (stalkAt D t)))
    SmallRoots ι r ∧ ∃ s, UnitRoots ι s ∧ ∀ n : ℕ, n ≠ 0 →
      (l.map fun D ↦ signedSquare ι D n ((A n) t)).sum = psum s n + psum r n := by
  induction l with
  | nil =>
    simp only [pool_nil, slight_zero, List.map_nil, List.sum_nil]
    exact ⟨by simp [SmallRoots], 0, by simp [UnitRoots], by simp [psum]⟩
  | cons D l ih =>
    have hd := hs D List.mem_cons_self
    obtain ⟨hr, s, h₁, he⟩ := ih (fun _ hx ↦ hs _ (List.mem_cons_of_mem _ hx))
      (fun _ hx ↦ hm _ (List.mem_cons_of_mem _ hx))
    obtain ⟨u, h₂, hf⟩ := at_point hq hd (hm D List.mem_cons_self) ht
    simp only [pool_cons, slight_add]
    refine ⟨(small_at hd t).add hr, u + s, h₂.add h₁, fun n hn ↦ ?_⟩
    rw [List.map_cons, List.sum_cons, he n hn, hf n hn, psum_add, psum_add]
    abel

include hq in
theorem slight_of_full (l : List W) (hs : ∀ D ∈ l, SimplePure ι D)
    (hm : ∀ D ∈ l, Marked D) (t : K)
    (he : (l.map fun G ↦ lineRank G t).sum = (l.map rk).sum) :
    slight K ι (pool l (fun D ↦ rootsOf (stalkAt D t))) = 0 := by
  have hl (G : W) (hG : G ∈ l) : lineRank G t = rk G := by
    have hd : (l.map fun D ↦ deficit D t + lineRank D t).sum = (l.map rk).sum :=
      sum_congr fun D _ ↦ deficit_plus D t
    have hle : deficit G t ≤ (l.map fun D ↦ deficit D t).sum :=
      List.single_le_sum (fun _ _ ↦ Nat.zero_le _) _
        (List.mem_map_of_mem (f := fun D ↦ deficit D t) hG)
    rw [sum_add, he] at hd
    have := deficit_plus G t
    omega
  have hh : lower ι (pool l (fun D ↦ rootsOf (stalkAt D t))) = 0 := by
    rw [lower, filter_pool, pool, List.sum_eq_zero]
    intro x hx
    obtain ⟨G, hG, rfl⟩ := List.mem_map.mp hx
    exact no_low hq (hs _ hG) (hm _ hG).protected t (hl _ hG)
  rw [slight, hh]
  simp [lower]

end QuartetSquare

end Vertex

end

end Paley.Arithmetic.MellinByConference.Curve.Convolution
