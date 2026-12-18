/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.JacobiCubeData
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
Deterministic symmetries of the cubic rays and the record on two axes.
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
local notation "b" => (halfTwist K 2 ι : E)
variable (hq : Fintype.card K % 4 = 1)

open MellinConstituents

namespace Third

open AppendixAAdmissible

variable (hp : ringChar K % 4 = 1)

variable {x : Vertex K ι}

def Across (f : V → V) : Prop := ∀ y, ((step hq y).map f).Perm (step hq (f y))

include hp in
theorem Across.tip_map {f : V → V} (hf : Across hq f) (hx : tip hq x) :
    tip hq (f x) := by
  have h := (hf x).symm
  rw [start hq hp hx, List.map_singleton] at h
  exact ⟨_, List.perm_singleton.mp h⟩

theorem Across.ray_map {f : V → V} (hf : Across hq f) (hx : tip hq x) (n : ℕ) :
    f (ray hq hp x n) = ray hq hp (f x) n := by
  have ht := hf.tip_map hq hp hx
  induction n using Nat.twoStepInduction with
  | zero => rfl
  | one =>
    have h := hf x
    rw [start hq hp hx, start hq hp ht, List.map_singleton] at h
    simpa using h
  | more n ih ih' =>
    have h := (((interior hq hp x n).symm.map f).trans (hf (ray hq hp x (n + 1))))
    rw [ih'] at h
    have g := h.trans (interior hq hp (f x) n)
    simp only [List.map_cons, List.map_nil, ih] at g
    have k := (List.Perm.swap ..).trans (g.trans (List.Perm.swap ..))
    simpa using k

include hp in
theorem tip_j (hx : tip hq x) : tip hq (j hq x) := Across.tip_map hq hp (j_perm hq) hx
include hp in
theorem tip_ji (hx : tip hq x) : tip hq (ji hq x) := Across.tip_map hq hp (ji_perm hq) hx
include hp in
theorem tip_rev (hx : tip hq x) : tip hq x.rev := Across.tip_map hq hp (rev_perm hq) hx

theorem j_ray (hx : tip hq x) (n : ℕ) :
    j hq (ray hq hp x n) = ray hq hp (j hq x) n := Across.ray_map hq hp (j_perm hq) hx n

theorem ji_ray (hx : tip hq x) (n : ℕ) :
    ji hq (ray hq hp x n) = ray hq hp (ji hq x) n := Across.ray_map hq hp (ji_perm hq) hx n

theorem rev_ray (hx : tip hq x) (n : ℕ) :
    (ray hq hp x n).rev = ray hq hp x.rev n := Across.ray_map hq hp (rev_perm hq) hx n

def insertBoth (x : V) (a d : ℕ) := (ray hq hp (ray hq hp x a).twist d).twist

theorem insert_good (h : x.Good) (hx : ready hq x) (a d : ℕ) :
    (insertBoth hq hp x a d).Good :=
  ((good_ray hq hp (tip_twist_ray hq hp hx.1 h hx.2 a) d).mpr
    ((good_ray hq hp hx.1 a).mpr h).twist).twist

def insertRecord (r : MonodromyRecord) (a d : ℕ) :=
  let y := if 0 < a then MellinBlocks.Radial.op r (a+1) else r
  if 0 < d then opMask (MellinBlocks.Radial.op (opMask y true false) (d+1)) true false else y

theorem data_insertBoth (h : x.Good) (hx : ready hq x) (a d : ℕ) :
    (insertBoth hq hp x a d).data = insertRecord x.data a d := by
  have e : (ray hq hp x a).data =
      if 0 < a then MellinBlocks.Radial.op x.data (a + 1) else x.data := by
    cases a with
    | zero => rfl
    | succ a => exact data_ray hq hp hx.1 h.quad _
  cases d with
  | zero => rw [insertBoth, ray_zero, twist_twist, e]; rfl
  | succ d =>
    rw [insertBoth, data_twist, data_ray hq hp (tip_twist_ray hq hp hx.1 h hx.2 a)
      ((good_ray hq hp hx.1 a).mpr h).twist.quad, data_twist, e]
    rfl

end Third

end Vertex

end

end Paley.Arithmetic.MellinByConference.Curve.Convolution
