/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.JacobiCubeRestart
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
import all Paley.Arithmetic.LegendreSymPower
import all Paley.Arithmetic.MellinConferenceSpectrum

/-!
Maintain readiness and a predecessor at the next nondeterministic insertion.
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

namespace Third

open MellinBlocks
open AppendixAAdmissible AppendixACofactor AppendixAPermTransport StabilizerStripping

variable {x y : Vertex K ι} {P R : Frame} {m n : ℕ} {w : List (Fin 4)}
variable {r s : MonodromyRecord}
local notation "S" => StableVertex K ι
variable {v : StableVertex K ι} {a b c d : ℕ} {g : List DetLetter} {word : OpenPath}
variable (hp : ringChar K % 4 = 1)
open Radial (Typical)
open Radial (Token Script project mark)
open AppendixAPreparation
variable {w' : Script}

structure Next (x : V) (w : OpenPath) : Prop where
  mel : ∀ (g : List DetLetter) (a b : ℕ) (u : OpenPath), w = g.map .det ++ .mellin a b :: u →
    AllReady hq (run hq x g) ∧ Source (run hq x g) false
  ord : ∀ (g : List DetLetter) (d : ℕ) (u : OpenPath), w = g.map .det ++ .ordinary d :: u →
    oready hq (run hq x g) ∧ Source (run hq x g) true

include hp in
theorem initial (h : x.Good) (hs : x.HasOne) : Next hq x word := by
  obtain ⟨R, hR, he⟩ := hs
  have hu (g : List DetLetter) : (run hq x g).HasOne :=
    ⟨R, hR, ((h.run hq g).moves hR 1).mpr he⟩
  constructor
  · intro g _ _ _ _
    obtain ⟨t, ht, hd⟩ := ((h.run hq g).moves hR 1).mpr he
    exact ⟨⟨(hu g).mel hq, first_ready hq hp (hR.nz ht) hd⟩, .inl (.inl (hu g))⟩
  intro g _ _ _
  exact ⟨(hu g).ord hq (h.run hq g).good, .inl (.inl (hu g))⟩

include hp in
theorem after_ord (h : v.val.Good) (hv : otip hq v) (ho : Source v.val true)
    (ha : AdmissibleFrom none [] (OpenLetter.ordinary (n + 1) :: word).reverse)
    (ht : PreparedAll v.val.data [.ordinary (n + 1)]) (hc : Before v.val.data) :
    Next hq (oray hq v n).val word := by
  have hd := (valid_degrees_of_admissibleFrom ha).1 (n + 1)
    (List.mem_reverse.mpr List.mem_cons_self)
  have hi := (good_oray hq hv n).mpr h
  have hs := hi.after_ordinary hq (h.cofactor hq) hd (data_oray hq hv n)
  constructor
  · intro g a b u _
    exact ⟨⟨ord_mel hq h hv (by omega) ho ht g, ord_cub hq hp h hv (by omega) hc g⟩,
      .inl (.inr (hs g false (by simp)))⟩
  rintro g d u rfl
  have hg : (recordNF g).confWord ≠ [] :=
    confWord_ne_nil_of_chronological_full (pre := []) (d₁ := n + 1) (d₂ := d) (post := u)
      ⟨⟨_, List.mem_reverse.mpr List.mem_cons_self, rfl⟩, ha⟩
  exact ⟨ord_ord hq h hv (by omega) ht hg, .inl (.inr (hs g true fun _ ↦ hg))⟩

theorem after_four (h : x.Good) (hx : AllReady hq x) (ho : Source x false)
    (ha : AdmissibleFrom none [] (OpenLetter.mellin (a + c) (b + d) :: word).reverse)
    (ht : 0 < a + b → PreparedAll x.data (.mellin a b :: Radial.trim word))
    (hh : LastTests (applyOpenLetter x.data (.mellin a b)) c d (MellinBlocks.span word)) :
    Next hq (insertFour hq hp x a b c d) word := by
  have hab := (valid_degrees_of_admissibleFrom ha).2 (a + c) (b + d)
    (List.mem_reverse.mpr List.mem_cons_self)
  by_cases hcd : 0 < c + d
  · have hi := h.insertBoth hq hx.1 a b
    have hi' := intermediate hq hp h hx a b
    rw [← Vertex.data_insertBoth hq h hx.1] at hh
    constructor
    · rintro g u v z rfl
      exact ⟨restart_three hq hp hi hi' hcd (Radial.two_mellin ha),
        .inr (history_after hq hp hi hi' hcd g)⟩
    rintro g u v rfl
    exact ⟨cub_ord hq hp hi hi' hcd hh (by rw [span_det]; omega),
      .inr (history_after hq hp hi hi' hcd g)⟩
  have h₀ : 0 < a + b := by omega
  specialize ht h₀
  rw [show c = 0 by omega, show d = 0 by omega, four_two]
  constructor
  · rintro g u v z rfl
    rw [Radial.trim_det] at ht
    exact ⟨restart_two hq hp h hx.1 h₀ ht (Radial.two_mellin ha),
      .inl (.inr (past_insertBoth hq h hx.1 h₀ g false))⟩
  rintro g u v rfl
  rw [Radial.trim_det] at ht
  exact ⟨mel_ord hq h hx.1 h₀ ho ht, .inl (.inr (past_insertBoth hq h hx.1 h₀ g true))⟩

end Third

end Vertex

end

end Paley.Arithmetic.MellinByConference.Curve.Convolution
