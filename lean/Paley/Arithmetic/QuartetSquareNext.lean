/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.QuartetSquareRestart
public import Paley.Arithmetic.JacobiCubeNext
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
Switch to the next block after arbitrary intervening deterministic letters.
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
local notation "S" => StableVertex K ι
variable {v : StableVertex K ι} {a b c d e f : ℕ} {g : List DetLetter} {word : OpenPath}
variable (hp : ringChar K % 4 = 1)
open Radial (Typical)
open SquareAxis (Token Script project mark)
open AppendixAPreparation
variable {w' : Script}

structure Next (x : V) (w : OpenPath) : Prop where
  mel : ∀ (g : List DetLetter) (a b : ℕ) (u : OpenPath), w = g.map .det ++ .mellin a b :: u →
    AllReady hq (run hq x g) ∧ Source (run hq x g) false
  ord : ∀ (g : List DetLetter) (d : ℕ) (u : OpenPath), w = g.map .det ++ .ordinary d :: u →
    oready hq (run hq x g) ∧ Source (run hq x g) true

include hp in
theorem initial (h : x.Good) (hs : x.HasOne) : Next hq x word := by
  have hi := Third.initial (word := word) hq hp h hs
  constructor
  · intro g a b u he
    obtain ⟨ht, ho⟩ := hi.mel g a b u he
    obtain ⟨R, hR, h₁⟩ := hs
    obtain ⟨t, h₀, hd⟩ := ((h.run hq g).moves hR 1).mpr h₁
    exact ⟨⟨ht, first_ready hq (hR.nz h₀) hd⟩, .inl ho⟩
  intro g d u he
  obtain ⟨ht, ho⟩ := hi.ord g d u he
  exact ⟨ht, .inl ho⟩

include hp in
theorem after_ord (h : v.val.Good) (hv : otip hq v) (ho : Source v.val true)
    (ha : AdmissibleFrom none [] (OpenLetter.ordinary (n + 1) :: word).reverse)
    (ht : PreparedAll v.val.data [.ordinary (n + 1)]) (hc : Third.Before v.val.data) :
    Next hq (oray hq v n).val word := by
  have hd := (valid_degrees_of_admissibleFrom ha).1 (n + 1)
    (List.mem_reverse.mpr List.mem_cons_self)
  have hi := (good_oray hq hv n).mpr h
  have hs := hi.after_ordinary hq (h.cofactor hq) hd (data_oray hq hv n)
  constructor
  · intro g a b u _
    exact ⟨⟨⟨ord_mel hq h hv (by omega) ho ht g, Third.ord_cub hq hp h hv (by omega) hc g⟩,
      ord_square hq h hv (by omega) hc g⟩, .inl (.inl (.inr (hs g false (by simp))))⟩
  rintro g d u rfl
  have hg : (recordNF g).confWord ≠ [] :=
    confWord_ne_nil_of_chronological_full (pre := []) (d₁ := n + 1) (d₂ := d) (post := u)
      ⟨⟨_, List.mem_reverse.mpr List.mem_cons_self, rfl⟩, ha⟩
  exact ⟨ord_ord hq h hv (by omega) ht hg, .inl (.inl (.inr (hs g true fun _ ↦ hg)))⟩

theorem after_six (h : x.Good) (hx : AllReady hq x) (hw : Visible x) (ho : Source x false)
    (ha : AdmissibleFrom none [] (OpenLetter.mellin (a+c+e) (b+d+f) :: word).reverse)
    (ht : 0 < a + b → PreparedAll x.data (.mellin a b :: Radial.trim word))
    (hh : Third.LastTests (applyOpenLetter x.data (.mellin a b)) c d (MellinBlocks.span word))
    (hk : LastTests (Third.insertRecord (applyOpenLetter x.data (.mellin a b)) c d) e f
      (MellinBlocks.span word)) :
    Next hq (insertSix hq hp x a b c d e f) word := by
  have hab := (valid_degrees_of_admissibleFrom ha).2 (a+c+e) (b+d+f)
    (List.mem_reverse.mpr List.mem_cons_self)
  by_cases hef : 0 < e + f
  · have hi := Third.four_good hq hp h hx.1 a b c d
    have hi' := intermediate hq hp h hx hw a b c d
    rw [← Third.four_data hq hp h hx.1] at hk
    constructor
    · rintro g u v z rfl
      exact ⟨restart_square hq hp hi hi' hef (Radial.two_mellin ha),
        .inr (history_after hq hi hi' hef g)⟩
    rintro g u v rfl
    exact ⟨square_ord hq hi hi' hef hk (by rw [span_det]; omega),
      .inr (history_after hq hi hi' hef g)⟩
  rw [show e = 0 by omega, show f = 0 by omega, six_four]
  by_cases hcd : 0 < c + d
  · have hi := h.insertBoth hq hx.1.1 a b
    have hi' := Third.intermediate hq hp h hx.1 a b
    rw [← Vertex.data_insertBoth hq h hx.1.1] at hh
    constructor
    · rintro g u v z rfl
      exact ⟨restart_three hq hp hi hi' hcd (Radial.two_mellin ha),
        .inl (.inr (Third.history_after hq hp hi hi' hcd g))⟩
    rintro g u v rfl
    exact ⟨Third.cub_ord hq hp hi hi' hcd hh (by rw [span_det]; omega),
      .inl (.inr (Third.history_after hq hp hi hi' hcd g))⟩
  have h₀ : 0 < a + b := by omega
  specialize ht h₀
  rw [show c = 0 by omega, show d = 0 by omega, Third.four_two]
  constructor
  · rintro g u v z rfl
    rw [Radial.trim_det] at ht
    exact ⟨restart_two hq hp h hx.1.1 h₀ ht (Radial.two_mellin ha),
      .inl (.inl (.inr (past_insertBoth hq h hx.1.1 h₀ g false)))⟩
  rintro g u v rfl
  rw [Radial.trim_det] at ht
  exact ⟨mel_ord hq h hx.1.1 h₀ ho ht, .inl (.inl (.inr (past_insertBoth hq h hx.1.1 h₀ g true)))⟩

end QuartetSquare

end Vertex

end

end Paley.Arithmetic.MellinByConference.Curve.Convolution
