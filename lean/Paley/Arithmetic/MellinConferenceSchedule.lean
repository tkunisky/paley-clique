/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.MellinConferenceSeed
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
public import Paley.Arithmetic.MellinBlocksPlan

/-!
Choose one schedule of auxiliary roots for all columns outside a small exceptional set.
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
variable (hq : Fintype.card K % 4 = 1)

open MellinBlocks
open AppendixAAdmissible AppendixACofactor AppendixAPermTransport StabilizerStripping

variable {P Q' : K → Prop}

omit [Fintype K] [Fact (ringChar K ≠ 2)] in
theorem Region.union (h : Region P) (g : Region Q') : Region (fun t ↦ P t ∨ Q' t) where
  nz he := he.elim (fun e ↦ h.nz e) (fun e ↦ g.nz e)
  ne he := he.elim (fun e ↦ h.ne e) (fun e ↦ g.ne e)
  inv he := he.imp (fun e ↦ h.inv e) (fun e ↦ g.inv e)
  sub he := he.imp (fun e ↦ h.sub e) (fun e ↦ g.sub e)

omit [Fintype K] [Fact (ringChar K ≠ 2)] in
theorem Region.outside (h : Region P) : Region (fun t ↦ away t ∧ ¬ P t) where
  nz he := he.1.1
  ne he := he.1.2
  inv he := ⟨away_inv he.1, fun e ↦ he.2 (by simpa using h.inv e)⟩
  sub he := ⟨away_sub he.1, fun e ↦ he.2 (by simpa using h.sub e)⟩

variable [DecidableEq K]

def cluster (a : K) : Finset K := {a, a⁻¹, 1 - a, (1 - a)⁻¹, 1 - a⁻¹, (1 - a⁻¹)⁻¹}

def Area (S : Finset K) := Region (· ∈ S)

section
omit [Fintype K] [Fact (ringChar K ≠ 2)]

theorem cluster_mem (a : K) : a ∈ cluster a := by simp [cluster]

theorem cluster_size (a : K) : (cluster a).card ≤ 6 := by
  unfold cluster
  grw [Finset.card_insert_le, Finset.card_insert_le, Finset.card_insert_le,
    Finset.card_insert_le, Finset.card_insert_le]
  simp

theorem cluster_area {a : K} (ha : away a) : Area (cluster a) := by
  have he : 1 - (1 - a)⁻¹ = (1 - a⁻¹)⁻¹ := by
    have h₀ := ha.1
    have h₁ := (away_sub ha).1
    have h₂ := (away_sub (away_inv ha)).1
    apply (mul_left_inj' h₂).mp
    rw [inv_mul_cancel₀ h₂]
    field_simp
    ring
  have hf : 1 - (1 - a⁻¹)⁻¹ = (1 - a)⁻¹ := by rw [← he, sub_sub_cancel]
  have hall (t : K) (ht : t ∈ cluster a) : away t ∧ t⁻¹ ∈ cluster a ∧ 1 - t ∈ cluster a := by
    simp only [cluster, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨ha, by simp [cluster], by simp [cluster]⟩
    · exact ⟨away_inv ha, by simp [cluster], by simp [cluster]⟩
    · exact ⟨away_sub ha, by simp [cluster], by simp [cluster]⟩
    · exact ⟨away_inv (away_sub ha), by simp [cluster], by rw [he]; simp [cluster]⟩
    · exact ⟨away_sub (away_inv ha), by simp [cluster], by simp [cluster]⟩
    exact ⟨away_inv (away_sub (away_inv ha)), by simp [cluster], by rw [hf]; simp [cluster]⟩
  exact ⟨fun ht ↦ (hall _ ht).1.1, fun ht ↦ (hall _ ht).1.2,
    fun ht ↦ (hall _ ht).2.1, fun ht ↦ (hall _ ht).2.2⟩

theorem Area.union {S T' : Finset K} (h : Area S) (g : Area T') : Area (S ∪ T') := by
  unfold Area
  simp only [Finset.mem_union]
  exact Region.union h g

end

omit [Fact (ringChar K ≠ 2)] [DecidableEq K] in
theorem choose_pair {S : Finset K} (hs : S.card + 4 ≤ q) :
    ∃ a c, away a ∧ away c ∧ a ∉ S ∧ c ∉ S ∧ a ≠ c := by
  classical
  let G := Finset.univ \ (insert 0 (insert 1 S))
  have hg : 1 < G.card := by
    rw [show G = _ from rfl, Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_univ]
    have := Finset.card_insert_le (0 : K) (insert (1 : K) S)
    have := Finset.card_insert_le (1 : K) S
    omega
  obtain ⟨a, ha, c, hc, he⟩ := Finset.one_lt_card.mp hg
  simp only [G, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert, not_or] at ha hc
  exact ⟨a, c, ⟨ha.1, ha.2.1⟩, ⟨hc.1, hc.2.1⟩, ha.2.2, hc.2.2, he⟩

inductive Op (K : Type) where
  | det (d : DetLetter)
  | root (t : K)

inductive Layout : List Instruction → List (Op K) → Finset K → Prop
  | nil : Layout [] [] ∅
  | det {w u S} (d : DetLetter) (h : Layout w u S) :
      Layout (.det d :: w) (.det d :: u) S
  | fresh {w u S T'} (a c : K) (h : Layout w u S) (hT : Area T') (hs : S ⊆ T')
      (ha : a ∈ T') (hc : c ∈ T') (hna : a ∉ S) (hnc : c ∉ S) (hne : a ≠ c) :
      Layout (.fresh :: w) (.root a :: .root c :: u) T'

omit [Fintype K] [Fact (ringChar K ≠ 2)] [DecidableEq K] in
theorem Layout.area {w : List Instruction} {u : List (Op K)} {S : Finset K}
    (h : Layout w u S) : Area S := by
  induction h with
  | nil => constructor <;> simp
  | det _ _ ih => exact ih
  | fresh _ _ _ hT _ _ _ _ _ _ _ => exact hT

omit [Fact (ringChar K ≠ 2)] [DecidableEq K] in
theorem layout (w : List Instruction) (hq : 12 * w.length + 4 ≤ q) :
    ∃ u, ∃ S : Finset K, Layout w u S ∧ u.length ≤ 2 * w.length ∧ S.card ≤ 12 * w.length := by
  classical
  induction w with
  | nil => exact ⟨_, _, .nil, by simp, by simp⟩
  | cons i w ih =>
    rw [List.length_cons] at hq
    obtain ⟨u, S, h, hu, hs⟩ := ih (by omega)
    cases i with
    | det d => exact ⟨_, _, .det d h, by simp; omega, by simp; omega⟩
    | fresh =>
      obtain ⟨a, c, ha, hc, hna, hnc, he⟩ := choose_pair (S := S) (by omega)
      have ht := h.area.union ((cluster_area ha).union (cluster_area hc))
      refine ⟨_, _, .fresh a c h ht (Finset.subset_union_left)
        (by simp [cluster_mem]) (by simp [cluster_mem]) hna hnc he, by simp; omega, ?_⟩
      grw [Finset.card_union_le, Finset.card_union_le, cluster_size, cluster_size]
      rw [List.length_cons]
      omega

omit [Fintype K] [Fact (ringChar K ≠ 2)] [DecidableEq K] in
theorem Layout.roots {w : List Instruction} {u : List (Op K)} {S : Finset K}
    (h : Layout w u S) (t : K) (ht : Op.root t ∈ u) : t ∈ S := by
  induction h with
  | nil => simp at ht
  | det _ _ ih => exact ih (by simpa using ht)
  | fresh a c _ _ hs ha hc _ _ _ ih =>
    simp only [List.mem_cons, Op.root.injEq] at ht
    rcases ht with rfl | rfl | ht
    · exact ha
    · exact hc
    exact hs (ih ht)

end Vertex

end

end Paley.Arithmetic.MellinByConference.Curve.Convolution
