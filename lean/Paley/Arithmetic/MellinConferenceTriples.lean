/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.MellinConferenceSchedule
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
Track three rational points in an invariant region throughout a preparation and a signed path.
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

variable {x y : Vertex K ι} {P : K → Prop} {e : ℤ}

/-- There are at least three points in the prescribed region with the same positive deficit. -/
structure Triple (x : V) (P : K → Prop) (e : ℤ) : Prop where
  reg : Region P
  pos : 0 < e
  pts : Three (fun t ↦ P t ∧ x.defect t = e)

theorem Triple.has (h : x.Triple P e) : x.Has P e := by
  obtain ⟨a, _, _, _, _, _, _, ha, _⟩ := h.pts 0
  exact ⟨a, ha⟩

theorem Triple.drop (h : x.Triple P e) {t : K} (he : x.defect t = e) : Drop x.rep t := by
  have := h.pos
  unfold Drop
  unfold defect fixedAt size at he
  omega

theorem Triple.stable (h : x.Triple P e) : x.Stable :=
  h.pts.mono fun _ _ ht ↦ h.drop ht.2

theorem Triple.byDefect (h : x.Triple P e) (he : ∀ t, P t → y.defect t = x.defect t) :
    y.Triple P e :=
  ⟨h.reg, h.pos, h.pts.mono fun t _ ht ↦ ⟨ht.1, (he t ht.1).trans ht.2⟩⟩

theorem Triple.twist (h : x.Triple P e) : x.twist.Triple P e :=
  h.byDefect fun _ ht ↦ defect_twist _ (h.reg.nz ht)

theorem Triple.conf (h : x.Triple P e) : (Vertex.conf hq x).Triple P e :=
  h.byDefect fun t _ ↦ defect_conf hq x t

theorem Triple.rev (h : x.Triple P e) : x.rev.Triple P e := by
  refine ⟨h.reg, h.pos, h.pts.move (·⁻¹) inv_inv (fun _ ↦ away_inv) ?_⟩
  intro a ha hp
  refine ⟨h.reg.inv hp.1, ?_⟩
  rw [defect, size_rev, fixedAt_rev _ (inv_ne_zero ha.1), inv_inv]
  exact hp.2

theorem Triple.mirror (h : x.Triple P e) : x.mirror.Triple P e := by
  refine ⟨h.reg, h.pos, h.pts.move (1 - ·) (sub_sub_cancel 1) (fun _ ↦ away_sub) ?_⟩
  intro a _ hp
  refine ⟨h.reg.sub hp.1, ?_⟩
  rw [defect, h.stable.size_mirror, h.stable.fixed_mirror, sub_sub_cancel]
  exact hp.2

theorem Triple.rename (h : x.Triple P e) (l : List Bool) : (x.rename l).Triple P e := by
  induction l generalizing x with
  | nil => exact h
  | cons i _ ih =>
    cases i
    · exact ih h.mirror
    exact ih h.rev

theorem Triple.move (h : x.Triple P e) (d : DetLetter) : (Vertex.move hq x d).Triple P e := by
  cases d with
  | perm π => exact h.rename (code π)
  | confStep => exact h.conf hq
  | mask a b =>
    cases b <;> cases a
    · exact h
    · exact h.twist
    · exact h.mirror.twist.mirror
    exact h.twist.mirror.twist.mirror

theorem Triple.paint (h : x.Triple P e) {a : K} (ha : ¬ P a) :
    ∃ y : V, x.Paint a y ∧ y.Triple P e := by
  have hn {t : K} (ht : P t) : t ≠ a := by rintro rfl; contradiction
  obtain ⟨y, hy, _⟩ := Vertex.paint x a
    (h.pts.mono fun _ _ ht ↦ ⟨hn ht.1, h.drop ht.2⟩)
  exact ⟨y, hy, h.byDefect fun _ ht ↦ hy.defect (hn ht)⟩

theorem Triple.insertBoth (h : x.Triple P e) (hx : ready hq x) (a b : ℕ) :
    (Vertex.insertBoth hq x a b).Triple P (((a : ℤ) + 1) * (b + 1) * e) := by
  have := h.pos
  refine ⟨h.reg, by positivity, h.pts.mono fun t ht hp ↦ ⟨hp.1, ?_⟩⟩
  rw [defect_insertBoth hq hx a b ht.1, hp.2]
  ring

variable {hq : Fintype.card K % 4 = 1} {w : OpenPath}

theorem Journey.triple (j : Journey hq x w y) (h : x.Triple P e) :
    y.Triple P (openPathDefectFactor w * e) := by
  induction j generalizing e with
  | nil => simpa [openPathDefectFactor]
  | @det x y d w hg _ ih =>
    simpa [openPathDefectFactor, OpenLetter.defectFactor] using ih (h.move hq d)
  | @ord x y n w hg hx _ ih =>
    have he : (oray hq ⟨x,hg.stable⟩ n).val.Triple P ((n + 1 : ℤ) * e) := by
      have := h.pos
      refine ⟨h.reg, by positivity, h.pts.mono fun t ht hp ↦ ⟨hp.1, ?_⟩⟩
      rw [defect_oray hq hx n ht, hp.2]
    have hc := ih he
    simp only [openPathDefectFactor, List.map_cons, List.prod_cons, OpenLetter.defectFactor,
      Nat.cast_mul, Nat.cast_add, Nat.cast_one] at hc ⊢
    convert hc using 1
    ring
  | @both x y a b w hg hx _ ih =>
    have hc := ih (h.insertBoth hq hx a b)
    simp only [openPathDefectFactor, List.map_cons, List.prod_cons, OpenLetter.defectFactor,
      Nat.cast_mul, Nat.cast_add, Nat.cast_one] at hc ⊢
    convert hc using 1
    ring

theorem Seed.triple {a c d : K} (h : x.Seed a c d) (hp : Region P)
    (ha : P a) (hc : P c) (hd : P d) (hac : a ≠ c) (had : a ≠ d) (hcd : c ≠ d) :
    x.Triple P 1 :=
  ⟨hp, by decide, three_pts ⟨hp.nz ha, hp.ne ha⟩ ⟨hp.nz hc, hp.ne hc⟩ ⟨hp.nz hd, hp.ne hd⟩
    hac had hcd ⟨ha, h.unit _ (by simp)⟩ ⟨hc, h.unit _ (by simp)⟩ ⟨hd, h.unit _ (by simp)⟩⟩

variable (hq : Fintype.card K % 4 = 1)

inductive Perform : V → Op K → V → Prop
  | det {x : V} (h : x.Stable) (d : DetLetter) : Perform x (.det d) (move hq x d)
  | root {x y : V} {a : K} (ha : away a) (h : x.Paint a y) : Perform x (.root a) y

inductive Sequence : V → List (Op K) → V → Prop
  | nil (x : V) : Sequence x [] x
  | cons {x y z : V} {d : Op K} {l : List (Op K)}
      (h : Perform hq x d y) (tail : Sequence y l z) : Sequence x (d :: l) z

def Op.adjoint : Op K → Op K
  | .det d => .det d.adj
  | .root t => .root t

def backwards (l : List (Op K)) := (l.map Op.adjoint).reverse

omit [Field K] [Fintype K] [Fact (ringChar K ≠ 2)] in
theorem backwards_length (l : List (Op K)) : (backwards l).length = l.length := by
  simp [backwards]

omit [Field K] [Fintype K] [Fact (ringChar K ≠ 2)] in
theorem root_backwards {l : List (Op K)} {t : K} :
    Op.root t ∈ backwards l ↔ Op.root t ∈ l := by
  simp only [backwards, List.mem_reverse, List.mem_map]
  constructor
  · rintro ⟨d, hd, he⟩
    cases d with
    | det => contradiction
    | root a => cases he; exact hd
  exact fun h ↦ ⟨_, h, rfl⟩

theorem Triple.run (h : x.Triple P e) {l : List (Op K)}
    (hl : ∀ t, Op.root t ∈ l → away t ∧ ¬ P t) :
    ∃ y, Sequence hq x l y ∧ y.Triple P e := by
  induction l generalizing x with
  | nil => exact ⟨_, .nil x, h⟩
  | cons d l ih =>
    have hl' (t : K) (ht : Op.root t ∈ l) := hl t (List.mem_cons_of_mem _ ht)
    cases d with
    | det d =>
      obtain ⟨z, hz, ht⟩ := ih (h.move hq d) hl'
      exact ⟨z, .cons (.det h.stable d) hz, ht⟩
    | root a =>
      obtain ⟨ha, hn⟩ := hl a List.mem_cons_self
      obtain ⟨y, hy, ht⟩ := h.paint hn
      obtain ⟨z, hz, ht'⟩ := ih ht hl'
      exact ⟨z, .cons (.root ha hy) hz, ht'⟩

end Vertex

end

end Paley.Arithmetic.MellinByConference.Curve.Convolution
