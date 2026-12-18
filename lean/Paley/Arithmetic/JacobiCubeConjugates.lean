/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.JacobiCubeMean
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
Conjugation permutes simple constituents when the mean absolute difference tends to zero.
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

theorem occurs {l m : List W} (hl : ∀ A ∈ l, SimplePure ι A)
    (hm : ∀ A ∈ m, SimplePure ι A)
    (he : small (K := K) (fun n t ↦ ι (traceList l n t) - ι (traceList m n t)))
    {D : W} (hd : D ∈ l) : ∃ G ∈ m, values D = values G := by
  have hs := hl D hd
  obtain ⟨c, -, hc, ha⟩ := total_positive l hl hs
  by_contra! hn
  have hz := total_zero m D ι (fun G hg ↦ dot_distinct (hm _ hg) hs (Ne.symm (hn G hg)))
  have hh : small (K := K) (fun n t ↦ ι ((traceList l n - traceList m n) t)) := by
    simpa only [Pi.sub_apply, map_sub] using he
  have ht := hh.dot_limit hs
  change Tendsto (fun n ↦ dot ι n (totalTor l n - totalTor m n) (tor D n)) _ _ at ht
  simp only [dot_sub] at ht
  exact (hc hd).ne (tendsto_nhds_unique (hz.of_diff ht) ha)

def Matches (ι : E →+* ℂ) (D G : W) :=
  Sparse (K := K) (fun n t ↦ ι (values D n t) - conj (ι (values G n t)))

theorem dual_list (l : List W) (hl : ∀ A ∈ l, SimplePure ι A) :
    ∃ m : List W, (∀ A ∈ m, SimplePure ι A) ∧
      (∀ A ∈ m, ∃ G ∈ l, Matches ι A G) ∧
      small (K := K) (fun n t ↦ ι (traceList m n t) - conj (ι (traceList l n t))) := by
  induction l with
  | nil => exact ⟨[], by simp, by simp, by simp [small, traceList]⟩
  | cons A l ih =>
    have hs := hl A List.mem_cons_self
    obtain ⟨D, hd, he⟩ := dual hs
    obtain ⟨m, hm, ho, hh⟩ := ih (fun G hg ↦ hl _ (List.mem_cons_of_mem _ hg))
    obtain ⟨B, hb⟩ := uniform_values hd.pure
    obtain ⟨C, hc⟩ := uniform_values hs.pure
    have ht := small.sparse he (B := B + C) (fun n t ↦ (norm_sub_le _ _).trans
      (add_le_add (hb n t) (by rw [Complex.norm_conj]; exact hc n t)))
    refine ⟨D :: m, fun G hg ↦ ?_, fun G hg ↦ ?_, ?_⟩
    · rcases List.mem_cons.mp hg with rfl | hg
      · exact hd
      exact hm G hg
    · rcases List.mem_cons.mp hg with rfl | hg
      · exact ⟨A, List.mem_cons_self, he⟩
      obtain ⟨F, hf, hf'⟩ := ho G hg
      exact ⟨F, List.mem_cons_of_mem _ hf, hf'⟩
    simpa only [traceList, List.map_cons, List.sum_cons, map_add, add_sub_add_comm] using ht.add hh

theorem conjugate_occurs {l m : List W} (hl : ∀ A ∈ l, SimplePure ι A)
    (hm : ∀ A ∈ m, SimplePure ι A)
    (he : small (K := K) (fun n t ↦ ι (traceList l n t) - conj (ι (traceList m n t))))
    {D : W} (hd : D ∈ l) : ∃ G ∈ m, Matches ι D G := by
  obtain ⟨r, hr, ho, hs⟩ := dual_list m hm
  have h : small (K := K) (fun n t ↦ ι (traceList l n t) - ι (traceList r n t)) := by
    simpa only [sub_sub_sub_cancel_right] using he.sub hs
  obtain ⟨A, ha, e⟩ := occurs hl hr h hd
  unfold Matches
  rw [e]
  exact ho _ ha

end Third

end Vertex

end

end Paley.Arithmetic.MellinByConference.Curve.Convolution
