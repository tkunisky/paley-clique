/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.MellinConferenceJourney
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
Build the path of actual constituents for every admissible word.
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

structure BeginsAll (x : V) (w : OpenPath) : Prop where
  mel : ∀ (g : List DetLetter) (a b : ℕ) (u : OpenPath), w = g.map .det ++ .mellin a b :: u →
    ready hq (run hq x g) ∧ (run hq x g).Origin false
  ord : ∀ (g : List DetLetter) (d : ℕ) (u : OpenPath), w = g.map .det ++ .ordinary d :: u →
    oready hq (run hq x g) ∧ (run hq x g).Origin true

theorem begins_all_unit (h : x.Good) {P : K → Prop} (hp : Region P) (he : x.Has P 1) :
    BeginsAll hq x w := by
  have hu (g : List DetLetter) : (run hq x g).HasOne :=
    ⟨P, hp, ((h.run hq g).moves hp 1).mpr he⟩
  exact ⟨fun g _ _ _ _ ↦ ⟨(hu g).mel hq, .inl (hu g)⟩,
    fun g _ _ _ ↦ ⟨(hu g).ord hq (h.run hq g).good, .inl (hu g)⟩⟩

theorem begins_all_mel (h : x.Good) (hx : ready hq x) (ho : x.Origin false)
    (ha : AdmissibleFrom none [] (OpenLetter.mellin a b :: w).reverse)
    (hp : PreparedAll x.data (.mellin a b :: w)) :
    BeginsAll hq (insertBoth hq x a b) w := by
  have hab := (valid_degrees_of_admissibleFrom ha).2 a b (List.mem_reverse.mpr List.mem_cons_self)
  constructor
  · intro g c d u he
    exact ⟨begins_after hq h hx ha hp.signed g c d u he,
      .inr (past_insertBoth hq h hx hab g false)⟩
  rintro g d u rfl
  exact ⟨mel_ord hq h hx hab ho hp, .inr (past_insertBoth hq h hx hab g true)⟩

theorem begins_all_ord (h : v.val.Good) (hv : otip hq v) (ho : v.val.Origin true)
    (ha : AdmissibleFrom none [] (OpenLetter.ordinary (n + 1) :: w).reverse)
    (hp : PreparedAll v.val.data (.ordinary (n + 1) :: w)) :
    BeginsAll hq (oray hq v n).val w := by
  have hd := (valid_degrees_of_admissibleFrom ha).1 (n + 1)
    (List.mem_reverse.mpr List.mem_cons_self)
  have hi := (good_oray hq hv n).mpr h
  have ht := hi.after_ordinary hq (h.cofactor hq) hd (data_oray hq hv n)
  constructor
  · intro g a b u _
    exact ⟨ord_mel hq h hv (by omega) ho hp g, .inr (ht g false (by simp))⟩
  rintro g d u rfl
  have hg : (recordNF g).confWord ≠ [] :=
    confWord_ne_nil_of_chronological_full (pre := []) (d₁ := n + 1) (d₂ := d) (post := u)
      ⟨⟨_, List.mem_reverse.mpr List.mem_cons_self, rfl⟩, ha⟩
  exact ⟨ord_ord hq h hv (by omega) hp hg, .inr (ht g true fun _ ↦ hg)⟩

theorem fullWalk (h : x.Good) (ha : AdmissibleFrom none [] w.reverse)
    (hp : PreparedAll x.data w) (hb : BeginsAll hq x w) : ∃ y, Journey hq x w y := by
  induction w generalizing x with
  | nil => exact ⟨x, .nil h⟩
  | cons l w ih =>
    have ha' : AdmissibleFrom none [] w.reverse :=
      admissibleFrom_append_left (List.reverse_cons ▸ ha :
        AdmissibleFrom none [] (w.reverse ++ [l]))
    cases l with
    | det d =>
      have hm := h.move hq d
      have hp' : PreparedAll (move hq x d).data w := hm.data.symm ▸
        (hp.tail : PreparedAll (applyDetLetter x.data d) w)
      have hb' : BeginsAll hq (move hq x d) w := by
        constructor
        · rintro g a b u rfl
          exact hb.mel (d :: g) a b u rfl
        rintro g n u rfl
        exact hb.ord (d :: g) n u rfl
      obtain ⟨y, hy⟩ := ih hm.good ha' hp' hb'
      exact ⟨_, .det h hy⟩
    | mellin a b =>
      obtain ⟨hx, ho⟩ := hb.mel [] a b w rfl
      have hp' : PreparedAll (insertBoth hq x a b).data w := by
        rw [data_insertBoth hq h hx]
        exact hp.tail
      obtain ⟨y, hy⟩ := ih (h.insertBoth hq hx a b) ha' hp' (begins_all_mel hq h hx ho ha hp)
      exact ⟨_, .both h hx hy⟩
    | ordinary d =>
      cases d with
      | zero =>
        have := (valid_degrees_of_admissibleFrom ha).1 0 (List.mem_reverse.mpr List.mem_cons_self)
        omega
      | succ n =>
        obtain ⟨hx, ho⟩ := hb.ord [] (n + 1) w rfl
        have ht := (oready_iff hq h).mp hx
        have hp' : PreparedAll (oray hq ⟨x,h.stable⟩ n).val.data w := by
          rw [data_oray hq ht]
          exact hp.tail
        obtain ⟨y, hy⟩ := ih ((good_oray hq ht n).mpr h) ha' hp'
          (begins_all_ord hq h ht ho ha hp)
        exact ⟨_, .ord h ht hy⟩

end Vertex

end

end Paley.Arithmetic.MellinByConference.Curve.Convolution
