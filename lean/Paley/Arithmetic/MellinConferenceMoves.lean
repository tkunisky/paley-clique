/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.MellinConferencePrepared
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
Deterministic moves on vertices transport the record and the deficits away from the three marks.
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

variable {x y z : Vertex K ι}

/-- A union of anharmonic orbits disjoint from the three marks. -/
structure Region (P : K → Prop) : Prop where
  nz : ∀ {t}, P t → t ≠ 0
  ne : ∀ {t}, P t → t ≠ 1
  inv : ∀ {t}, P t → P t⁻¹
  sub : ∀ {t}, P t → P (1 - t)

def Has (x : V) (P : K → Prop) (e : ℤ) := ∃ t, P t ∧ x.defect t = e

structure Transport (x y : V) (r : MonodromyRecord) : Prop where
  good : y.Good
  data : y.data = r
  cost : y.off = x.off
  moves : ∀ {P : K → Prop}, Region P → ∀ e, y.Has P e ↔ x.Has P e

variable {r s : MonodromyRecord}

theorem Transport.refl (h : x.Good) : Transport x x x.data :=
  ⟨h, rfl, rfl, fun _ _ ↦ Iff.rfl⟩

theorem Transport.thenDo (h : Transport x y r) (h' : Transport y z s) :
    Transport x z s := ⟨h'.good, h'.data, h'.cost.trans h.cost,
      fun hP e ↦ (h'.moves hP e).trans (h.moves hP e)⟩

theorem Transport.record (h : Transport x y r) (e : r = s) : Transport x y s := e ▸ h

theorem Good.byConf (h : x.Good) : Transport x (Vertex.conf hq x) (Arithmetic.step x.data 0) := by
  refine ⟨h.conf hq, h.quad.data_conf hq, off_conf hq x, ?_⟩
  intro P _ e
  simp only [Has, defect_conf]

theorem Good.byTwist (h : x.Good) : Transport x x.twist (opMask x.data true false) := by
  refine ⟨h.twist, x.data_twist, x.off_twist, ?_⟩
  intro P hp e
  exact exists_congr fun t ↦ and_congr_right fun ht ↦ by rw [defect_twist x (hp.nz ht)]

include hq in
theorem Good.byRev (h : x.Good) : Transport x x.rev (opPerm x.data permRj) := by
  refine ⟨h.rev hq, data_rev hq x, off_rev hq x, ?_⟩
  intro P hp e
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨_, hp.inv ht, by rw [defect, defect, size_rev, fixedAt_rev _ (hp.nz ht)]⟩
  rintro ⟨t, ht, rfl⟩
  exact ⟨_, hp.inv ht, by
    rw [defect, defect, size_rev, fixedAt_rev _ (hp.nz (hp.inv ht)), inv_inv]⟩

include hq in
theorem Good.byMirror (h : x.Good) : Transport x x.mirror (opPerm x.data permRr) := by
  refine ⟨h.mirror hq, h.stable.data_mirror hq, h.stable.off_mirror hq, ?_⟩
  intro P hp e
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨_, hp.sub ht, by rw [defect, defect, h.stable.size_mirror, h.stable.fixed_mirror]⟩
  rintro ⟨t, ht, rfl⟩
  exact ⟨_, hp.sub ht, by
    rw [defect, defect, h.stable.size_mirror, h.stable.fixed_mirror, sub_sub_cancel]⟩

abbrev Perm₃ := Equiv.Perm (Fin 3)

def decode : List Bool → Perm₃
  | [] => 1
  | true :: w => decode w * permRj
  | false :: w => decode w * permRr

theorem exists_code (π : Perm₃) : ∃ w, w.length ≤ 3 ∧ decode w = π := by
  have h : π = 1 ∨ π = permRj ∨ π = permRr ∨ π = permRj * permRr ∨
      π = permRr * permRj ∨ π = permRj * permRr * permRj := by
    revert π; decide
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨[], by decide, rfl⟩
  · exact ⟨[true], by decide, by simp [decode]⟩
  · exact ⟨[false], by decide, by simp [decode]⟩
  · exact ⟨[false, true], by decide, by simp [decode]⟩
  · exact ⟨[true, false], by decide, by simp [decode]⟩
  exact ⟨[true, false, true], by decide, by simp [decode]⟩

def code (π : Perm₃) := (exists_code π).choose

theorem code_spec (π : Perm₃) : (code π).length ≤ 3 ∧ decode (code π) = π :=
  (exists_code π).choose_spec

def rename : V → List Bool → V
  | x, [] => x
  | x, true :: w => rename x.rev w
  | x, false :: w => rename x.mirror w

include hq in
theorem Good.rename (h : x.Good) (w : List Bool) :
    Transport x (x.rename w) (opPerm x.data (decode w)) := by
  induction w generalizing x with
  | nil => rw [decode, opPerm_one]; exact .refl h
  | cons i w ih =>
    cases i
    · refine ((h.byMirror hq).thenDo (ih (h.mirror hq))).record ?_
      rw [h.stable.data_mirror hq, opPerm_opPerm, decode]
    refine ((h.byRev hq).thenDo (ih (h.rev hq))).record ?_
    rw [data_rev hq, opPerm_opPerm, decode]

def toggle (x : V) (a b : Bool) : V :=
  let y := if a then x.twist else x
  if b then y.mirror.twist.mirror else y

include hq in
theorem Good.toggle (h : x.Good) (a b : Bool) :
    Transport x (x.toggle a b) (opMask x.data a b) := by
  let y := if a then x.twist else x
  have hy : Transport x y (opMask x.data a false) := by
    cases a
    · rw [opMask_eq_opMaskF]
      exact (Transport.refl h).record (opMaskF_zero _).symm
    exact h.byTwist
  cases b
  · exact hy
  have hz := hy.good.byMirror hq
  refine (((hy.thenDo hz).thenDo hz.good.byTwist).thenDo
    (hz.good.twist.byMirror hq)).record ?_
  rw [data_twist, hz.data, hy.data]
  simp only [opMask_eq_opMaskF]
  rw [show maskToFin4 true false = actMask permRr (maskToFin4 false true) from by decide,
    opMaskF_opPerm, opPerm_opPerm, show permRr * permRr = 1 from by decide,
    opPerm_one, opMaskF_opMaskF]
  congr 1
  cases a <;> decide

def move (x : V) : DetLetter → V
  | .mask a b => x.toggle a b
  | .perm π => x.rename (code π)
  | .confStep => conf hq x

theorem Good.move (h : x.Good) (d : DetLetter) :
    Transport x (Vertex.move hq x d) (applyDetLetter x.data d) := by
  cases d with
  | mask a b => exact h.toggle hq a b
  | perm π => exact (h.rename hq (code π)).record (congrArg (opPerm x.data) (code_spec π).2)
  | confStep => exact h.byConf hq

def run (x : V) (g : List DetLetter) := g.foldl (move hq) x

theorem Good.run (h : x.Good) (g : List DetLetter) :
    Transport x (Vertex.run hq x g) (applyOpenPath x.data (g.map .det)) := by
  induction g generalizing x with
  | nil => exact .refl h
  | cons d g ih =>
    have hm := h.move hq d
    refine (hm.thenDo (ih hm.good)).record ?_
    rw [hm.data]
    rfl

end Vertex

end

end Paley.Arithmetic.MellinByConference.Curve.Convolution
