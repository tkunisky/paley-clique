/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.MellinConferencePredecessors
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
public import Paley.Arithmetic.OrdinaryRecords

/-!
At a first insertion, an unmarked unit defect distinguishes the two exceptional dimensions.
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

local notation "S" => StableVertex K ι
variable {x y z : Vertex K ι} {v : StableVertex K ι} {n m a b : ℕ} {w : OpenPath}

def oready (x : V) := ∃ h : x.Stable, otip hq (⟨x,h⟩ : S)

theorem oready_iff (h : x.Good) : oready hq x ↔ otip hq (⟨x,h.stable⟩ : S) :=
  ⟨fun ⟨_, h'⟩ ↦ h', fun h' ↦ ⟨_, h'⟩⟩

theorem Good.ord_factor (h : x.Good) (hx : ¬oready hq x) :
    ∃ v : S, ∃ n, v.val.Good ∧ otip hq v ∧ 0 < n ∧
      x.data = opOrdinary v.val.data (n + 1) ∧
      ∀ t, away t → (n + 1 : ℤ) ∣ x.defect t := by
  obtain ⟨v, n, hv, he⟩ := (ordinary hq).exists_ray (ordinary_transient hq) (⟨x,h.stable⟩ : S)
  change oray hq v n = _ at he
  have hn : 0 < n := by
    cases n with
    | zero =>
      rw [oray_zero] at he
      exact (hx ⟨h.stable, he ▸ hv⟩).elim
    | succ => exact Nat.succ_pos _
  have e : (oray hq v n).val = x := congrArg Subtype.val he
  rw [← e] at h ⊢
  exact ⟨v, n, (good_oray hq hv n).mp h, hv, hn, data_oray hq hv n, fun _ ht ↦
    ⟨_, defect_oray hq hv n ht⟩⟩

theorem Good.tip_factor (hy : y.Good) (h : ¬tip hq y) :
    ∃ z : V, ∃ n, Start hq z ∧ 0 < n ∧ y.data = z.edge n ∧
      ∀ t, away t → (n + 1 : ℤ) ∣ y.defect t := by
  obtain ⟨z, n, hz, hn, rfl⟩ := predecessor hq h
  have hs : Start hq z := ⟨(good_ray hq hz n).mp hy, hz⟩
  exact ⟨z, n, hs, hn, hs.actual hq n, fun _ ht ↦ ⟨_, defect_ray hq hz n ht.1⟩⟩

theorem Good.mel_factor (hy : y.Good) (h : ¬ready hq y) :
    ∃ z : V, ∃ n b, Start hq z ∧ 0 < n ∧ y.data = (Frame.axis b).put (z.edge n) ∧
      ∀ t, away t → (n + 1 : ℤ) ∣ y.defect t := by
  by_cases ht : tip hq y
  · obtain ⟨z, n, hz, hn, he, hd⟩ := hy.twist.tip_factor hq (fun h' ↦ h ⟨ht, h'⟩)
    refine ⟨z, n, true, hz, hn, ?_, fun t hu ↦ ?_⟩
    · rw [Frame.axis_put, ← he, ite_eq_left rfl, ← data_twist, twist_twist]
    rw [← defect_twist _ hu.1]
    exact hd t hu
  obtain ⟨z, n, hz, hn, he, hd⟩ := hy.tip_factor hq ht
  exact ⟨z, n, false, hz, hn, by simp [Frame.axis_put, he], hd⟩

theorem HasOne.ord (h : x.HasOne) (hx : x.Good) : oready hq x := by
  by_contra hn
  obtain ⟨_, n, -, -, hp, -, hd⟩ := hx.ord_factor hq hn
  obtain ⟨_, hP, t, ht, he⟩ := h
  have u := hd t ⟨hP.nz ht, hP.ne ht⟩
  rw [he] at u
  have := Int.le_of_dvd (by decide : (0 : ℤ) < 1) u
  omega

theorem HasOne.mel (h : x.HasOne) : ready hq x := by
  obtain ⟨_, hP, _, ht, he⟩ := h
  exact first_ready hq (hP.nz ht) he

theorem mixed_last (h : x.Good) (hx : ready hq x)
    (hp : PreparedAll x.data (.mellin a b :: w))
    (hu : reach hq (lastBase hq x a b) (MellinBlocks.span w) y) :
    (opMellin y.data 2).eval r2DivAtomTest ≠ 0 := by
  obtain ⟨i, hi, he⟩ := hu
  obtain ⟨inv, rfl⟩ : ∃ inv, y = (translate hq inv)^[i] (lastBase hq x a b) := by
    rcases he with e|e
    · exact ⟨false, e⟩
    exact ⟨true, e⟩
  have t := hp.mixed hi inv
  rw [data_lead hq h hx, (translate_many hq (start_last hq h hx a b).good inv i).2] at t
  exact t

end Vertex

end

end Paley.Arithmetic.MellinByConference.Curve.Convolution
