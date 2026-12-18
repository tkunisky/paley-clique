/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.QuartetSquareNext
public import Paley.Arithmetic.JacobiCubeWalk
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
Construct a walk in six directions from the record tests and a visible seed.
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

inductive Walk : V → Script → V → Prop
  | nil {x : V} (h : x.Good) : Walk x [] x
  | det {x y : V} {d : DetLetter} {w : Script} (h : x.Good)
      (tail : Walk (move hq x d) w y) : Walk x (.det d :: w) y
  | ord {x y : V} {n : ℕ} {w : Script} (h : x.Good)
      (hx : otip hq (⟨x, h.stable⟩ : StableVertex K ι))
      (tail : Walk (oray hq ⟨x,h.stable⟩ n).val w y) : Walk x (.ordinary (n + 1) :: w) y
  | six {x y : V} {a b c d e f : ℕ} {w : Script} (h : x.Good) (hx : AllReady hq x)
      (hw : Visible x)
      (tail : Walk (insertSix hq hp x a b c d e f) w y) : Walk x (.mellin a b c d e f :: w) y

theorem walk (h : x.Good) (hw : Visible x)
    (ha : AdmissibleFrom none [] (project w').reverse)
    (ht : Checks x.data w') (hn : Next hq x (project w')) :
    ∃ y, Walk hq hp x w' y := by
  induction w' generalizing x with
  | nil => exact ⟨x, .nil h⟩
  | cons l w ih =>
    change AdmissibleFrom none [] (mark l :: project w).reverse at ha
    have ha' : AdmissibleFrom none [] (project w).reverse :=
      admissibleFrom_append_left (List.reverse_cons ▸ ha :
        AdmissibleFrom none [] ((project w).reverse ++ [mark l]))
    cases l with
    | det d =>
      have hm := h.move hq d
      have ht' : Checks (move hq x d).data w := by rw [hm.data]; exact ht
      have hn' : Next hq (move hq x d) (project w) := by
        constructor
        · intro g a b u he
          exact hn.mel (d :: g) a b u (congrArg (OpenLetter.det d :: ·) he)
        intro g n u he
        exact hn.ord (d :: g) n u (congrArg (OpenLetter.det d :: ·) he)
      obtain ⟨y, hy⟩ := ih hm.good (hw.move hq h.stable d) ha' ht' hn'
      exact ⟨_, .det h hy⟩
    | ordinary d =>
      cases d with
      | zero =>
        have := (valid_degrees_of_admissibleFrom ha).1 0
          (List.mem_reverse.mpr List.mem_cons_self)
        omega
      | succ n =>
        obtain ⟨hx, ho⟩ := hn.ord [] (n + 1) (project w) rfl
        have hv := (oready_iff hq h).mp hx
        rw [Checks] at ht
        have ht' : Checks (oray hq ⟨x,h.stable⟩ n).val.data w := by
          rw [data_oray hq hv]; exact ht.2
        obtain ⟨y, hy⟩ := ih ((good_oray hq hv n).mpr h)
          (Visible.oray hq (x := ⟨x,h.stable⟩) hw n) ha' ht'
          (after_ord hq hp h hv ho ha ht.1.1 ht.1.2)
        exact ⟨_, .ord h hv hy⟩
    | mellin a b c d e f =>
      obtain ⟨hx, ho⟩ := hn.mel [] (a+c+e) (b+d+f) (project w) rfl
      rw [Checks] at ht
      have ht' : Checks (insertSix hq hp x a b c d e f).data w := by
        rw [six_data hq hp h hx hw]
        exact ht.2.2.2
      obtain ⟨y, hy⟩ := ih (six_good hq hp h hx hw a b c d e f)
        (hw.six hq hp a b c d e f) ha' ht'
        (after_six hq hp h hx hw ho ha ht.1 ht.2.1 ht.2.2.1)
      exact ⟨_, .six h hx hw hy⟩

variable {hq : Fintype.card K % 4 = 1} {hp : ringChar K % 4 = 1}

theorem Walk.finish (p : Walk hq hp x w' y) : y.Good := by
  induction p with
  | nil h => exact h
  | det _ _ ih | six _ _ _ _ ih | ord _ _ _ ih => exact ih

theorem Walk.start (p : Walk hq hp x w' y) : x.Good := by
  cases p with
  | nil h | det h _ | six h _ _ _ | ord h _ _ => exact h

end QuartetSquare

end Vertex

end

end Paley.Arithmetic.MellinByConference.Curve.Convolution
