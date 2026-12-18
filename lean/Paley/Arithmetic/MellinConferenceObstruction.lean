/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.MellinConferenceStrip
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
public import Paley.Arithmetic.MellinBlocksExclusions

/-!
The only residual obstruction on a realized signed gap is one period-four test.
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

variable {x y : Vertex K ι} {m n : ℕ} {P Q' : MellinBlocks.Frame} {w : List (Fin 4)}

include hq in
theorem Start.factor (hx : Start hq x) (hm : 0 < m) : HasAxis (x.edge m) (m + 1) :=
  ⟨hx.edge_cof hq m, by omega, x.data, hx.cof hq, rfl⟩

def finishMove (x : V) (a b : Bool) : V :=
  if b then ji hq (x.turnOver a) else x.turnOver a

def Clear (x : V) (k : ℕ) : Prop :=
  ∀ u : V, reach hq x k u → ∀ a b,
    ((finishMove hq u a b).edge 1).eval (oscSinTest 0 0) ≠ 0

theorem no_bridge (hx : Start hq x) (hy : Start hq y) (hm : 0 < m) (hn : 0 < n)
    (h : Frame.Bridge P Q' (x.edge m) (y.edge n) w)
    {k : ℕ} (hk : w.length ≤ k) (clear : Clear hq x k) : False := by
  obtain ⟨u, v, a, R, hu, hv, hr, hR, he⟩ := strip hq hm hn hx hy h
  have hz := hu.turnOver hq a
  have hz' := hz.factor hq hm
  have hv' := hv.factor hq hn
  rcases hz'.finite hv' hR he with ⟨hd,-,h0⟩ | hf
  · have em : m = 1 := by omega
    subst m
    exact clear u (reach_mono hq hr hk) a false h0
  have hh := Frame.reflect_flip hz'.out.2.1 hf
  rw [← hz.edge_ji hq, ← hv.edge_ji hq] at hh
  obtain ⟨hd, -, h0⟩ := ((hz.by_ji hq).factor hq hm).reflected_needed
    ((hv.by_ji hq).factor hq hn) hh
  have em : m = 1 := by omega
  subst m
  exact clear u (reach_mono hq hr hk) a true h0

theorem Good.factor_of_not_tip (hy : y.Good) (h : ¬tip hq y) :
    ∃ z : V, ∃ n, Start hq z ∧ 0 < n ∧ y.data = z.edge n := by
  obtain ⟨z, n, hz, hn, rfl⟩ := predecessor hq h
  have hs : Start hq z := ⟨(good_ray hq hz n).mp hy, hz⟩
  exact ⟨z, n, hs, hn, hs.actual hq n⟩

theorem Good.factor_of_not_ready (hy : y.Good) (h : ¬ready hq y) :
    ∃ z : V, ∃ n b, Start hq z ∧ 0 < n ∧ y.data = (Frame.axis b).put (z.edge n) := by
  by_cases ht : tip hq y
  · obtain ⟨z, n, hz, hn, he⟩ := hy.twist.factor_of_not_tip hq (fun h' ↦ h ⟨ht, h'⟩)
    refine ⟨z, n, true, hz, hn, ?_⟩
    rw [Frame.axis_put, ← he, ite_eq_left rfl, ← data_twist, twist_twist]
  obtain ⟨z, n, hz, hn, he⟩ := hy.factor_of_not_tip hq ht
  exact ⟨z, n, false, hz, hn, by simp [Frame.axis_put, he]⟩

theorem next_ready (hx : Start hq x) (hm : 0 < m) (hy : y.Good)
    {g : List DetLetter} (hg : isOutsidePairStabGap g.reverse)
    (clear : Clear hq x g.length) (b : Bool)
    (hphys : ∀ i ≤ g.length,
      physical (applyOpenPath ((Frame.axis b).put (x.edge m)) ((g.take i).map .det)))
    (he : applyOpenPath ((Frame.axis b).put (x.edge m)) (g.map .det) = y.data) : ready hq y := by
  by_contra h
  obtain ⟨z, n, c, hz, hn, he'⟩ := hy.factor_of_not_ready hq h
  have bal : Balanced ((Frame.axis b).put (x.edge m)) :=
    balanced_opTwist (hx.edge_cof hq m).2.1 _ _
  have hb := Frame.from_gap hg b c bal hphys (he.trans he')
  exact no_bridge hq hx hz hm hn hb (Frame.letters_bound g) clear

def lastBase (x : V) (a b : ℕ) := if 0 < b then (ray hq x a).twist else x

def lastDegree (a b : ℕ) := if 0 < b then b else a

theorem last_pos {a b : ℕ} (hab : 0 < a + b) : 0 < lastDegree a b := by
  unfold lastDegree; split <;> omega

theorem start_last (h : x.Good) (hx : ready hq x) (a b : ℕ) :
    Start hq (lastBase hq x a b) := by
  unfold lastBase
  split
  · exact ⟨((good_ray hq hx.1 a).mpr h).twist, tip_twist_ray hq hx.2 a⟩
  exact ⟨h, hx.1⟩

theorem last_eq (h : x.Good) (hx : ready hq x) (a b : ℕ) :
    (insertBoth hq x a b).data =
      (Frame.axis (decide (0 < b))).put ((lastBase hq x a b).edge (lastDegree a b)) := by
  rw [← (start_last hq h hx a b).actual hq, Frame.axis_put]
  cases b
  · simp [insertBoth, lastBase, lastDegree, ray_zero, twist_twist]
  · simp [insertBoth, lastBase, lastDegree, data_twist]

theorem first_tip {t : K} (ht : t ≠ 0) (hx : x.defect t = 1) : tip hq x := by
  by_contra h
  obtain ⟨z, n, hz, hn, rfl⟩ := predecessor hq h
  rw [defect_ray hq hz n ht] at hx
  have e : (n + 1 : ℤ) ∣ 1 := ⟨_, hx.symm⟩
  have := Int.le_of_dvd (by decide : (0 : ℤ) < 1) e
  omega

theorem first_ready {t : K} (ht : t ≠ 0) (hx : x.defect t = 1) : ready hq x :=
  ⟨first_tip hq ht hx, first_tip hq ht ((defect_twist x ht).trans hx)⟩

theorem defect_insertBoth (hx : ready hq x) (a b : ℕ) {t : K} (ht : t ≠ 0) :
    (insertBoth hq x a b).defect t = (b + 1 : ℤ) * ((a + 1 : ℤ) * x.defect t) := by
  rw [insertBoth, defect_twist _ ht, defect_ray hq (tip_twist_ray hq hx.2 a) b ht,
    defect_twist _ ht, defect_ray hq hx.1 a ht]

end Vertex

end

end Paley.Arithmetic.MellinByConference.Curve.Convolution
