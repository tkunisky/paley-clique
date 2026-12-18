/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.MellinConferenceObstruction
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
public import Paley.Arithmetic.MellinBlocksTrials
public import Paley.Arithmetic.MellinBlocksDetection

/-!
One perturbation of the seed record supplies the tests for every signed gap.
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

open AppendixAWeil AppendixAWeil.QuadraticVariation AppendixAPreparation

variable {x y : Vertex K ι} {w : OpenPath} {a b : ℕ}

theorem common_seed (hw : AdmissibleChronological w) :
    ∃ r k, Perturb (suite (2 * wordComplexity w + 3)) seedRecord r k ∧
      k ≤ 8 * wordComplexity w ∧ Prepared r w := by
  obtain ⟨r, k, h, hk, hp⟩ := avoid _ (trial_spec (validDegrees_of_chronological hw)) seedRecord
  have := length_le_wordComplexity_of_chronological hw
  have := count_trials w
  exact ⟨r, k, h, by omega, hp⟩

theorem data_lead (h : x.Good) (hx : ready hq x) (a b : ℕ) :
    applyOpenPath x.data (lead a b) = (lastBase hq x a b).data := by
  cases b with
  | zero => rfl
  | succ b =>
    cases a with
    | zero => exact (data_twist x).symm
    | succ a =>
      change opMask (opMellin x.data (a + 1 + 1)) true false = (ray hq x (a + 1)).twist.data
      rw [data_twist, data_ray hq hx.1 h.quad]

def translate (inv : Bool) (x : V) := if inv then ji hq x else j hq x

theorem Good.translate (h : x.Good) (inv : Bool) : (Vertex.translate hq inv x).Good := by
  cases inv
  · exact h.j hq
  exact h.ji hq

theorem translate_many (h : x.Good) (inv : Bool) (n : ℕ) :
    ((translate hq inv)^[n] x).Good ∧
    applyOpenPath x.data ((drift inv n).map .det) = ((translate hq inv)^[n] x).data := by
  induction n with
  | zero => exact ⟨h, rfl⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    refine ⟨ih.1.translate hq inv, ?_⟩
    rw [drift, List.map_append, applyOpenPath_append, ih.2]
    generalize hx : (translate hq inv)^[n] x = y at ih ⊢
    cases inv
    · change Arithmetic.step (opMask y.data true false) 0 = (conf hq y.twist).data
      rw [ih.1.twist.quad.data_conf hq, data_twist]
    change opMask (Arithmetic.step y.data 0) true false = (conf hq y).twist.data
    rw [data_twist, ih.1.quad.data_conf hq]

theorem travel_data (h : x.Good) (n : ℕ) (inv rev back : Bool) :
    applyOpenPath x.data ((travel n inv rev back).map .det) =
      (finishMove hq ((translate hq inv)^[n] x) rev back).data := by
  obtain ⟨hy, e⟩ := translate_many hq h inv n
  rw [travel, List.map_append, List.map_append, applyOpenPath_append, applyOpenPath_append, e]
  generalize hh : (translate hq inv)^[n] x = y at hy ⊢
  have h1 : applyOpenPath y.data ((if rev then [.perm permRj] else [] : List DetLetter).map
      .det) = (y.turnOver rev).data := by
    cases rev
    · rfl
    exact (data_rev hq y).symm
  rw [h1]
  have ht : (y.turnOver rev).Good := by
    cases rev
    · exact hy
    exact hy.rev hq
  cases back
  · rfl
  change opMask (Arithmetic.step (y.turnOver rev).data 0) true false =
    (conf hq (y.turnOver rev)).twist.data
  rw [data_twist, ht.quad.data_conf hq]

theorem clear_last (h : x.Good) (hx : ready hq x) (hp : Prepared x.data (.mellin a b :: w)) :
    Clear hq (lastBase hq x a b) (MellinBlocks.span w) := by
  rintro u ⟨i, hi, he⟩ rev back
  obtain ⟨inv, rfl⟩ : ∃ inv, u = (translate hq inv)^[i] (lastBase hq x a b) := by
    rcases he with e | e
    · exact ⟨false, e⟩
    exact ⟨true, e⟩
  have t := hp.here hi inv rev back
  rw [data_lead hq h hx, travel_data hq (start_last hq h hx a b).good] at t
  exact t

theorem prepared_next (h : x.Good) (hx : ready hq x) (hab : 0 < a + b)
    {g : List DetLetter} (hp : Prepared x.data (.mellin a b :: (g.map .det ++ w)))
    (hg : isOutsidePairStabGap g.reverse) (hy : y.Good)
    (hphys : ∀ i ≤ g.length, physical
      (applyOpenPath (insertBoth hq x a b).data ((g.take i).map .det)))
    (he : applyOpenPath (insertBoth hq x a b).data (g.map .det) = y.data) :
    ready hq y := by
  have hc := clear_last hq h hx hp
  rw [span_det] at hc
  rw [last_eq hq h hx] at he hphys
  refine next_ready hq (start_last hq h hx a b) (last_pos hab) hy hg ?_ _ hphys he
  exact fun u hu ↦ hc u (reach_mono hq hu (by omega))

end Vertex

end

end Paley.Arithmetic.MellinByConference.Curve.Convolution
