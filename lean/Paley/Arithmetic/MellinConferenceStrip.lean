/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.MellinConferenceSlide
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
Removing a reduced word while keeping the realized cofactor at each end.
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

variable {x y z : Vertex K ι} {P Q' : MellinBlocks.Frame} {m n : ℕ} {w : List (Fin 4)}

theorem strip_aux (hm : 0 < m) (hn : 0 < n) (x₀ : V) (budget : ℕ)
    (hx : Start hq x) (hy : Start hq y)
    (h : Frame.Bridge P Q' (x.edge m) (y.edge n) w)
    {k : ℕ} (hk : reach hq x₀ k x) (hc : k + w.length ≤ budget) :
    ∃ u v : V, ∃ R S : MellinBlocks.Frame,
      Start hq u ∧ Start hq v ∧ reach hq x₀ budget u ∧
        Frame.Bridge R S (u.edge m) (v.edge n) [] := by
  suffices ∀ l : ℕ, w.length ≤ l →
      ∃ u v : V, ∃ R S : MellinBlocks.Frame, Start hq u ∧ Start hq v ∧ reach hq x₀ budget u ∧
        Frame.Bridge R S (u.edge m) (v.edge n) [] by exact this _ le_rfl
  intro l hl
  induction l generalizing x y P Q' w k with
  | zero =>
    have e : w = [] := List.length_eq_zero_iff.mp (by omega)
    subst w
    exact ⟨x, y, P, Q', hx, hy, reach_mono hq hk (by omega), h⟩
  | succ l ih =>
    cases w with
    | nil => exact ⟨x, y, P, Q', hx, hy, reach_mono hq hk (by omega), h⟩
    | cons a w =>
      obtain ⟨b, v, he⟩ : ∃ b v, (a :: w).reverse = b :: v := by
        cases h' : (a :: w).reverse with
        | nil => simp at h'
        | cons b v => exact ⟨b, v, rfl⟩
      have hb : (a :: w).getLast? = some b := by rw [← List.head?_reverse, he]; rfl
      have hv := congrArg List.length he
      simp only [List.length_cons, List.length_reverse] at hc hl hv
      rcases h.dilemma (hx.cof hq) (hy.cof hq) (by omega) (by omega) rfl hb with h1 | h2
      · obtain ⟨z, hz, hstart, hstep⟩ := hx.slide hq m h1
        exact ih hstart hy (h.cut h1 (Frame.same_axis _ _) hstep)
          (reach_step hq hk hz) (by omega) (by omega)
      have ht := h.reverse
      rw [he] at ht
      obtain ⟨z, -, hstart, hstep⟩ := hy.slide hq n h2
      exact ih hx hstart (ht.cut h2 (Frame.same_axis _ _) hstep).reverse hk
        (by rw [List.length_reverse]; omega) (by rw [List.length_reverse]; omega)

def turnOver (x : V) (a : Bool) := if a then x.rev else x

theorem Start.turnOver (hx : Start hq x) (a : Bool) : Start hq (x.turnOver a) := by
  cases a
  · exact hx
  exact hx.by_rev hq

theorem Start.edge_turn (hx : Start hq x) (a : Bool) (n : ℕ) :
    (x.turnOver a).edge n = (Frame.spin a).put (x.edge n) := by
  cases a
  · simp [Vertex.turnOver, Frame.spin, Frame.axis_put]
  exact hx.turned hq n

theorem strip (hm : 0 < m) (hn : 0 < n) (hx : Start hq x) (hy : Start hq y)
    (h : Frame.Bridge P Q' (x.edge m) (y.edge n) w) :
    ∃ u v : V, ∃ a : Bool, ∃ R : MellinBlocks.Frame,
      Start hq u ∧ Start hq v ∧ reach hq x w.length u ∧
        R.Normal ∧ R.put ((u.turnOver a).edge m) = v.edge n := by
  obtain ⟨u, v, R, S, hu, hv, hk, hs⟩ :=
    strip_aux hq hm hn x w.length hx hy h (reach_self hq x) (by simp)
  obtain ⟨a, b, T', hT, he⟩ := Frame.normal hs
  exact ⟨u, v.turnOver b, a, T', hu, hv.turnOver hq b, hk, hT,
    by rw [hu.edge_turn hq, hv.edge_turn hq, he]⟩

end Vertex

end

end Paley.Arithmetic.MellinByConference.Curve.Convolution
