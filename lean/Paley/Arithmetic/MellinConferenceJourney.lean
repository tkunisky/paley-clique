/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.MellinConferenceSwitches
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
A single prepared vertex realizes every Mellin insertion of a chronological word.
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

/-- A path of actual arithmetic constituents. Each insertion starts at the required endpoints. -/
inductive Journey : V → OpenPath → V → Prop
  | nil {x : V} (h : x.Good) : Journey x [] x
  | det {x y : V} {d : DetLetter} {w : OpenPath} (h : x.Good)
      (tail : Journey (move hq x d) w y) : Journey x (.det d :: w) y
  | ord {x y : V} {n : ℕ} {w : OpenPath} (h : x.Good)
      (hx : otip hq (⟨x, h.stable⟩ : StableVertex K ι))
      (tail : Journey (oray hq ⟨x,h.stable⟩ n).val w y) : Journey x (.ordinary (n + 1) :: w) y
  | both {x y : V} {a b : ℕ} {w : OpenPath} (h : x.Good) (hx : ready hq x)
      (tail : Journey (insertBoth hq x a b) w y) : Journey x (.mellin a b :: w) y

variable {x y : Vertex K ι} {w : OpenPath}

def Begins (x : V) (w : OpenPath) : Prop :=
  ∀ (g : List DetLetter) (a b : ℕ) (v : OpenPath),
    w = g.map .det ++ .mellin a b :: v → ready hq (run hq x g)

def Only (w : OpenPath) := ∀ s ∈ w, ∀ d : ℕ, s ≠ .ordinary d

theorem begins_of_unit (h : x.Good) {P : K → Prop} (hp : Region P) (he : x.Has P 1) :
    Begins hq x w := by
  intro g _ _ _ _
  obtain ⟨_, ht, hd⟩ := ((h.run hq g).moves hp 1).mpr he
  exact first_ready hq (hp.nz ht) hd

theorem begins_after {a b : ℕ} (h : x.Good) (hx : ready hq x)
    (ha : AdmissibleFrom none [] (OpenLetter.mellin a b :: w).reverse)
    (hp : Prepared x.data (.mellin a b :: w)) :
    Begins hq (insertBoth hq x a b) w := by
  rintro g c d v rfl
  let u : OpenPath := .mellin a b :: (g.map .det ++ [.mellin c d])
  have hu : AdmissibleChronological u := by
    have e : OpenLetter.mellin a b :: (g.map .det ++ .mellin c d :: v) = u ++ v := by
      simp [u]
    rw [e, List.reverse_append] at ha
    exact ⟨⟨_, List.mem_reverse.mpr List.mem_cons_self, rfl⟩, admissibleFrom_append_right ha⟩
  obtain ⟨hab, _, hg⟩ := (admissibleChronological_mellin_gap_mellin a b c d g).mp hu
  have hi := h.insertBoth hq hx a b
  have hr := hi.run hq g
  refine prepared_next hq h hx hab hp hg hr.good ?_ hr.data.symm
  intro i _
  have hj := hi.run hq (g.take i)
  rw [← hj.data]
  exact (hj.good.cofactor hq).2.2.2

theorem walk (h : x.Good) (hw : Only w) (ha : AdmissibleFrom none [] w.reverse)
    (hp : Prepared x.data w) (hb : Begins hq x w) : ∃ y, Journey hq x w y := by
  induction w generalizing x with
  | nil => exact ⟨x, .nil h⟩
  | cons l w ih =>
    have hw' : Only w := fun t ht ↦ hw t (List.mem_cons_of_mem _ ht)
    have ha' : AdmissibleFrom none [] w.reverse :=
      admissibleFrom_append_left (List.reverse_cons ▸ ha :
        AdmissibleFrom none [] (w.reverse ++ [l]))
    cases l with
    | ordinary d => exact (hw _ List.mem_cons_self d rfl).elim
    | det d =>
      have hm := h.move hq d
      have hp' : Prepared (move hq x d).data w := hm.data.symm ▸
        (hp.tail : Prepared (applyDetLetter x.data d) w)
      have hb' : Begins hq (move hq x d) w := by
        rintro g a b v rfl
        exact hb (d :: g) a b v rfl
      obtain ⟨y, hy⟩ := ih hm.good hw' ha' hp' hb'
      exact ⟨_, .det h hy⟩
    | mellin a b =>
      have hx : ready hq x := hb [] a b w rfl
      have hp' : Prepared (insertBoth hq x a b).data w := by
        rw [data_insertBoth hq h hx]
        exact hp.tail
      obtain ⟨y, hy⟩ := ih (h.insertBoth hq hx a b) hw' ha' hp' (begins_after hq h hx ha hp)
      exact ⟨_, .both h hx hy⟩

variable {hq : Fintype.card K % 4 = 1}

theorem Journey.finish (p : Journey hq x w y) : y.Good := by
  induction p with
  | nil h => exact h
  | det _ _ ih | both _ _ _ ih | ord _ _ _ ih => exact ih

theorem Journey.data (p : Journey hq x w y) : y.data = applyOpenPath x.data w := by
  induction p with
  | nil => rfl
  | det h _ ih => rw [ih, (h.move hq _).data]; rfl
  | ord _ hx _ ih => rw [ih, data_oray hq hx]; rfl
  | both h hx _ ih => rw [ih, data_insertBoth hq h hx]; rfl

theorem Journey.chain (p : Journey hq x w y) : OpenCofactorChain x.data w := by
  induction p with
  | nil h => exact h.cofactor hq
  | det h _ ih =>
    rw [(h.move hq _).data] at ih
    exact ⟨h.cofactor hq, by intros; contradiction, ih⟩
  | ord h hx _ ih =>
    rw [data_oray hq hx] at ih
    exact ⟨h.cofactor hq, by intros; contradiction, ih⟩
  | both h hx _ ih =>
    rw [data_insertBoth hq h hx] at ih
    refine ⟨h.cofactor hq, ?_, ih⟩
    rintro a b e _ _
    cases e
    rw [← data_ray hq hx.1 h.quad]
    exact ((good_ray hq hx.1 _).mpr h).cofactor hq

def cost (x : V) : ℤ := x.size + x.off

theorem Good.tt (h : x.Good) : Arithmetic.tt x.data = x.cost := by
  rw [Arithmetic.tt, h.quad.rank, data_extra, cost]

theorem Journey.start (p : Journey hq x w y) : x.Good := by
  cases p with
  | nil h | det h _ | both h _ _ | ord h _ _ => exact h

theorem Journey.bound (p : Journey hq x w y) :
    y.cost ≤ 4 ^ wordComplexity w * x.cost := by
  rw [← p.finish.tt, p.data, ← p.start.tt]
  exact tt_applyOpenPath_le_four_pow p.chain

theorem Journey.carry (p : Journey hq x w y) {P : K → Prop} (hp : Region P)
    {e : ℤ} (he : x.Has P e) : y.Has P (openPathDefectFactor w * e) := by
  induction p generalizing e with
  | nil => simpa [openPathDefectFactor]
  | @det x y d w h _ ih =>
    simpa [openPathDefectFactor, OpenLetter.defectFactor] using
      ih (((h.move hq d).moves hp e).mpr he)
  | @ord x y n w h hx _ ih =>
    obtain ⟨t, ht, rfl⟩ := he
    have hc := ih ⟨t, ht, defect_oray hq hx n ⟨hp.nz ht, hp.ne ht⟩⟩
    simp only [openPathDefectFactor, List.map_cons, List.prod_cons, OpenLetter.defectFactor,
      Nat.cast_mul, Nat.cast_add, Nat.cast_one] at hc ⊢
    convert hc using 1
    ring
  | @both x y a b w h hx _ ih =>
    obtain ⟨t, ht, rfl⟩ := he
    have hc := ih ⟨t, ht, defect_insertBoth hq hx a b (hp.nz ht)⟩
    simp only [openPathDefectFactor, List.map_cons, List.prod_cons, OpenLetter.defectFactor,
      Nat.cast_mul, Nat.cast_add, Nat.cast_one] at hc ⊢
    convert hc using 1
    ring

theorem Journey.rank (p : Journey hq x w y) (hw : AdmissibleChronological w)
    {P : K → Prop} (hp : Region P) (he : x.Has P 1) : 2 ≤ y.size := by
  obtain ⟨t, _, ht⟩ := p.carry hp he
  have := openPathDefectFactor_ge_two_of_chronological hw
  rw [defect, fixedAt, mul_one] at ht
  omega

end Vertex

end

end Paley.Arithmetic.MellinByConference.Curve.Convolution
