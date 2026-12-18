/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.MellinConferenceTriples
public import Paley.Arithmetic.MellinConferenceFullWalk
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
A common change of columns realizes every admissible path and separates the two endpoint ranks.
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

open AppendixAWeil AppendixAWeil.QuadraticVariation

variable {x y : Vertex K ι} {P : K → Prop} {e : ℤ}

theorem Layout.play {w : List Instruction} {u : List (Op K)} {S : Finset K}
    (f : Layout w u S) (hx : x.Good) (ht : x.Triple P e) (hs : ∀ t ∈ S, ¬ P t)
    (hf : ∀ t ∈ S, x.defect t = 0) :
    ∃ y, Sequence hq x u y ∧ y.Good ∧ y.Triple P e ∧ y.data = MellinBlocks.play x.data w := by
  induction f generalizing x with
  | nil => exact ⟨x, .nil _, hx, ht, rfl⟩
  | @det w u S d h ih =>
    have hm := hx.move hq d
    have hf' (t : K) (he : t ∈ S) : (move hq x d).defect t = 0 := by
      obtain ⟨s, hs, he⟩ := (hm.moves h.area _).mp ⟨_, he, rfl⟩
      exact he.symm.trans (hf s hs)
    obtain ⟨y, hy, hg, hp, hd⟩ := ih hm.good (ht.move hq d) hs hf'
    refine ⟨y, .cons (.det hx.stable _) hy, hg, hp, ?_⟩
    rw [hd, hm.data]; rfl
  | @fresh w u S T' a c h hT hST ha hc hna hnc hac ih =>
    have hr : Region (· ∈ T') := hT
    have ha' : away a := ⟨hr.nz ha, hr.ne ha⟩
    have hc' : away c := ⟨hr.nz hc, hr.ne hc⟩
    obtain ⟨z, hz, ht'⟩ := ht.paint (hs _ ha)
    obtain ⟨v, hv, ht''⟩ := ht'.paint (hs _ hc)
    have he := (hz.defect hac.symm).trans (hf c hc)
    have hg := hz.good ha' (hf a ha) hx ht'.stable
    have hg' := hv.good hc' he hg ht''.stable
    have hf' (t : K) (he : t ∈ S) : v.defect t = 0 := by
      have hta : t ≠ a := by rintro rfl; contradiction
      have htc : t ≠ c := by rintro rfl; contradiction
      rw [hv.defect htc, hz.defect hta, hf t (hST he)]
    obtain ⟨y, hy, hy', hy'', hd⟩ := ih hg' ht'' (fun t h ↦ hs t (hST h)) hf'
    refine ⟨y, .cons (.root ha' hz) (.cons (.root hc' hv) hy), hy', hy'', ?_⟩
    have hw : width x.data = x.size.toNat := by
      have := x.size_pos
      rw [width, hx.quad.rank]
      omega
    change y.data = MellinBlocks.play (writeRecord x.data .fresh) w
    rw [hd, hz.pair_data hv ha' hc' (hf _ ha) he, writeRecord, hw]

theorem Triple.rank (h : x.Triple P e) : e ≤ x.size := by
  obtain ⟨t, _, ht⟩ := h.has
  rw [← ht, defect, fixedAt]
  omega

/-- Forward preparation, the word itself, and the adjoint preparation.
The last vertex has higher rank than the initial character. -/
def Column (ι : E →+* ℂ) (u : List (Op K)) (w : OpenPath) (t a c : K) : Prop :=
  ∃ x y z v : Vertex K ι, x.Seed t a c ∧ Sequence hq x u y ∧ Journey hq y w z ∧
    Sequence hq z (backwards u) v ∧ 2 ≤ v.size

theorem Layout.column_of_walk {w : List Instruction} {u : List (Op K)} {S : Finset K}
    (f : Layout w u S) {v : OpenPath} (ha : AdmissibleChronological v)
    (ι : E →+* ℂ) (hw : ∀ y : Vertex K ι, y.Good → y.HasOne →
      y.data = MellinBlocks.play seedRecord w → ∃ z, Journey hq y v z)
    {t a c : K} (ht : away t) (ha' : away a) (hc : away c)
    (hnt : t ∉ S) (hna : a ∉ S) (hnc : c ∉ S) (hta : t ≠ a) (htc : t ≠ c) (hac : a ≠ c) :
    Column hq ι u v t a c := by
  let P := fun s ↦ away s ∧ s ∉ S
  have hr : Region (· ∈ S) := f.area
  have hP : Region P := hr.outside
  obtain ⟨x, hx⟩ := exists_seed hq ι ht ha' hc hta htc hac
  have h₁ := hx.triple hP ⟨ht, hnt⟩ ⟨ha', hna⟩ ⟨hc, hnc⟩ hta htc hac
  have hn (s : K) (hs : s ∈ S) : ¬ P s := fun h ↦ h.2 hs
  have hf (s : K) (hs : s ∈ S) : x.defect s = 0 := by
    apply hx.full
    simp only [List.mem_cons, List.not_mem_nil]
    rintro (rfl | rfl | rfl | h) <;> contradiction
  obtain ⟨y, hy, hg, ht', he⟩ := f.play hq hx.good h₁ hn hf
  rw [hx.data] at he
  obtain ⟨z, hz⟩ := hw y hg ⟨P, hP, ht'.has⟩ he
  have ht'' := hz.triple ht'
  have he' (s : K) (hs : Op.root s ∈ backwards u) : away s ∧ ¬ P s := by
    have hs' := f.roots s (root_backwards.mp hs)
    exact ⟨⟨hr.nz hs', hr.ne hs'⟩, hn _ hs'⟩
  obtain ⟨r, hr', htr⟩ := ht''.run hq he'
  refine ⟨x, y, z, r, hx, hy, hz, hr', le_trans ?_ htr.rank⟩
  rw [mul_one]
  exact_mod_cast openPathDefectFactor_ge_two_of_chronological ha

theorem Layout.column {w : List Instruction} {u : List (Op K)} {S : Finset K}
    (f : Layout w u S) {v : OpenPath} (hw : Only v) (ha : AdmissibleChronological v)
    (hp : Prepared (MellinBlocks.play seedRecord w) v)
    (ι : E →+* ℂ) {t a c : K} (ht : away t) (ha' : away a) (hc : away c)
    (hnt : t ∉ S) (hna : a ∉ S) (hnc : c ∉ S) (hta : t ≠ a) (htc : t ≠ c) (hac : a ≠ c) :
    Column hq ι u v t a c := by
  apply f.column_of_walk hq ha ι _ ht ha' hc hnt hna hnc hta htc hac
  rintro y hg ⟨P, hP, he⟩ hy
  exact walk hq hg hw ha.2 (hy.symm ▸ hp) (begins_of_unit hq hg hP he)

theorem Layout.columnAll {w : List Instruction} {u : List (Op K)} {S : Finset K}
    (f : Layout w u S) {v : OpenPath} (ha : AdmissibleChronological v)
    (hp : PreparedAll (MellinBlocks.play seedRecord w) v)
    (ι : E →+* ℂ) {t a c : K} (ht : away t) (ha' : away a) (hc : away c)
    (hnt : t ∉ S) (hna : a ∉ S) (hnc : c ∉ S) (hta : t ≠ a) (htc : t ≠ c) (hac : a ≠ c) :
    Column hq ι u v t a c := by
  apply f.column_of_walk hq ha ι _ ht ha' hc hnt hna hnc hta htc hac
  rintro y hg ⟨P, hP, he⟩ hy
  exact fullWalk hq hg ha.2 (hy.symm ▸ hp) (begins_all_unit hq hg hP he)

def allowance (w : OpenPath) := 400 * wordComplexity w + 1800

structure Comparison (ι : E →+* ℂ) (w : OpenPath) where
  u : List (Op K)
  a : K
  c : K
  excluded : Finset K
  length : u.length ≤ 2 * allowance w
  small : excluded.card ≤ 12 * allowance w + 3
  columns : ∀ t : K, t ≠ 0 → t ∉ excluded → Column hq ι u w t a c

theorem comparisonAll (ι : E →+* ℂ) {w : OpenPath}
    (ha : AdmissibleChronological w) (hbig : 12 * allowance w + 4 ≤ q) :
    Nonempty (Comparison hq ι w) := by
  classical
  obtain ⟨_, ⟨p, rfl, hn⟩, hp⟩ := prepare_all ha seedRecord
  change p.length ≤ allowance w at hn
  obtain ⟨u, S, f, hu, hs⟩ := layout (K := K) p (by omega)
  obtain ⟨a, c, h₁, h₂, ha', hc', hac⟩ := choose_pair (S := S) (by omega)
  refine ⟨u, a, c, insert 1 (insert a (insert c S)), by omega, ?_, ?_⟩
  · grw [Finset.card_insert_le, Finset.card_insert_le, Finset.card_insert_le]
    omega
  intro t ht he
  simp only [Finset.mem_insert, not_or] at he
  exact f.columnAll hq ha hp ι ⟨ht, he.1⟩ h₁ h₂ he.2.2.2 ha' hc' he.2.1 he.2.2.1 hac

theorem comparison (ι : E →+* ℂ) {w : OpenPath} (_hw : Only w)
    (ha : AdmissibleChronological w) (hbig : 12 * allowance w + 4 ≤ q) :
    Nonempty (Comparison hq ι w) := by
  exact comparisonAll hq ι ha hbig

end Vertex

end

end Paley.Arithmetic.MellinByConference.Curve.Convolution
