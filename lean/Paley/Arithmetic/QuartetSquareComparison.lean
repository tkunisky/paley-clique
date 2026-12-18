/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.QuartetSquareAmplification
public import Paley.Arithmetic.QuartetSquareWitness
public import Paley.Arithmetic.JacobiCubeComparison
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
Prepare the six-direction walk from every seed outside a controlled finite set.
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

open MellinConstituents

namespace QuartetSquare

open MellinBlocks
open AppendixAAdmissible AppendixACofactor AppendixAPermTransport StabilizerStripping

variable {x y : Vertex K ι} {P R : Frame} {m n : ℕ} {w : List (Fin 4)}
variable {r s : MonodromyRecord}
open AppendixAWeil AppendixAWeil.QuadraticVariation
variable {v : StableVertex K ι} {a b c d : ℕ} {g : List DetLetter} {word : OpenPath}
variable (hp : ringChar K % 4 = 1)
open Radial (Typical)
open SquareAxis (Token Script project mark)
open AppendixAPreparation
variable {w' : Script}
open Radial (multiplicity amplification extent)

def Column (ι : E →+* ℂ) (u : List (Op K)) (w : Script) (t a c : K) : Prop :=
  ∃ x y z v : Vertex K ι, x.Seed t a c ∧ Sequence hq x u y ∧ Walk hq hp y w z ∧
    Sequence hq z (backwards u) v ∧ 2 ≤ v.size

theorem column_of_walk {w : List Instruction} {u : List (Op K)} {S : Finset K}
    (f : Layout w u S) {v : Script} (ha : AdmissibleChronological (project v))
    (ι : E →+* ℂ) (hw : ∀ y : Vertex K ι, y.Good → Visible y → y.HasOne →
      y.data = MellinBlocks.play seedRecord w → ∃ z, Walk hq hp y v z)
    {t a c : K} (ht : away t) (ha' : away a) (hc : away c)
    (hnt : t ∉ S) (hna : a ∉ S) (hnc : c ∉ S) (hta : t ≠ a) (htc : t ≠ c) (hac : a ≠ c) :
    Column hq hp ι u v t a c := by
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
  have hv := (witness_seed hq hx hP ⟨ht, hnt⟩ hta htc hac).run hq hy
    (fun t h ↦ hn t (f.roots t h))
  obtain ⟨z, hz⟩ := hw y hg hv.visible ⟨P, hP, ht'.has⟩ he
  have ht'' := hz.triple ht'
  have he' (s : K) (hs : Op.root s ∈ backwards u) : away s ∧ ¬ P s := by
    have hs' := f.roots s (root_backwards.mp hs)
    exact ⟨⟨hr.nz hs', hr.ne hs'⟩, hn _ hs'⟩
  obtain ⟨r, hr', htr⟩ := ht''.run hq he'
  refine ⟨x, y, z, r, hx, hy, hz, hr', le_trans ?_ htr.rank⟩
  rw [mul_one]
  exact_mod_cast SquareAxis.amplification_ge ha

structure Comparison (ι : E →+* ℂ) (w : Script) (N : ℕ) where
  u : List (Op K)
  a : K
  c : K
  excluded : Finset K
  length : u.length ≤ 2 * N
  small : excluded.card ≤ 12 * N + 3
  columns : ∀ t : K, t ≠ 0 → t ∉ excluded → Column hq hp ι u w t a c

theorem comparison (ι : E →+* ℂ) {w : Script} {N : ℕ}
    (ha : AdmissibleChronological (project w))
    (hprep : ∀ r, ∃ s, Route r s N ∧ Checks s w) (hbig : 12 * N + 4 ≤ q) :
    Nonempty (Comparison hq hp ι w N) := by
  classical
  obtain ⟨_, ⟨p, rfl, hn⟩, htest⟩ := hprep seedRecord
  change p.length ≤ N at hn
  obtain ⟨u, S, f, hu, hs⟩ := layout (K := K) p (by omega)
  obtain ⟨a, c, h₁, h₂, ha', hc', hac⟩ := choose_pair (S := S) (by omega)
  refine ⟨u, a, c, insert 1 (insert a (insert c S)), by omega, ?_, ?_⟩
  · grw [Finset.card_insert_le, Finset.card_insert_le, Finset.card_insert_le]
    omega
  intro t ht he
  simp only [Finset.mem_insert, not_or] at he
  apply column_of_walk hq hp f ha ι _ ⟨ht, he.1⟩ h₁ h₂ he.2.2.2 ha' hc' he.2.1 he.2.2.1 hac
  intro y hy hv h₀ he
  exact walk hq hp hy hv ha.2 (he.symm ▸ htest) (initial hq hp hy h₀)

end QuartetSquare

end Vertex

end

end Paley.Arithmetic.MellinByConference.Curve.Convolution
