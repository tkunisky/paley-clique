/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.QuartetSquareCommuting
public import Paley.Arithmetic.JacobiCubeProfileShifts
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
At a moving point, add the two profiles that the conference operation exchanges.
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

open Ordinary

namespace QuartetSquare

variable {t : K}

def minus (x : V) (t : K) := height K ι (oppositeRoots x.rep t)

def depth (t : K) (n : ℕ) (x : V) := plus x t n + minus x t n

def Visible (x : V) := ∃ t : K, away t ∧ 0 < depth t 0 x

theorem depth_nn (x : V) (t : K) (n : ℕ) : 0 ≤ depth t n x :=
  add_nonneg (height_nonneg ..) (height_nonneg ..)

theorem finite_depth (x : V) (t : K) : ∀ᶠ n in atTop, depth t n x = 0 := by
  have hf : MellinBlocks.FiniteRow (height K ι (stalkRoots x t)) :=
    height_zero K (roots_nonzero _) ι
  have h : MellinBlocks.FiniteRow (plus x t) := hf.succ
  have h' : MellinBlocks.FiniteRow (minus x t) := height_zero K (roots_nonzero _) ι
  filter_upwards [h, h'] with n hn hm
  rw [depth, hn, hm, zero_add]

theorem plus_conf (x : V) (t : K) (n : ℕ) :
    plus (conf hq x) t n = minus x t n :=
  height_low (stalkAt (conf hq x).rep t) (stalkAt (twistAt t x.rep) t)
    ((pair hq x).finite t).smaller (fun _ he ↦
      (x.pure.atRoot t).stalk_bound t _ (NecklaceTwistedOrigin.eigen he)) n

theorem minus_conf (x : V) (t : K) (n : ℕ) :
    minus (conf hq x) t n = plus x t n := by
  rw [← plus_conf hq, conf_conf]

theorem depth_conf (x : V) (t : K) (n : ℕ) :
    depth t n (conf hq x) = depth t n x := by
  rw [depth, plus_conf, minus_conf, add_comm, depth]

omit [Fact (ringChar K ≠ 2)] in
theorem sign_height [DecidableEq K] (s : Multiset E) (ht : t ≠ 0) (n : ℕ) :
    height K ι (s.map (chi E t * ·)) n = height K ι s n := by
  cases n <;> simp [height, Multiset.filter_map, sign_norm ht ι]

theorem plus_twist (x : V) (ht : t ≠ 0) (n : ℕ) :
    plus x.twist t n = plus x t n := by
  classical
  have hχ : chi E t ≠ 0 := fun h ↦ by simpa [h] using sign_norm ht ι
  have h : stalkRoots x.twist t = (stalkRoots x t).map (chi E t * ·) := by
    refine roots_scale hχ fun i hi ↦ ?_
    change tr (x.twist.rep.directImage.stalk _) _ =
      _ * tr (x.rep.directImage.stalk _) _
    rw [← rational, ← rational, twist_value,
      values_twist _ hi ((map_ne_zero (algebraMap K _)).mpr ht), chi_base hi Fact.out]
  rw [plus, h, sign_height _ ht]
  rfl

theorem minus_twist (x : V) (ht : t ≠ 0) (n : ℕ) :
    minus x.twist t n = minus x t n := by
  classical
  have h := twistAt_congr x.twist.pure (x.pure.atRoot 0)
    (x.twist_value.trans x.pure.at_zero.1.symm) t
  have hχ : chi E t ≠ 0 := fun h ↦ by simpa [h] using sign_norm ht ι
  have e : oppositeRoots x.twist.rep t = (oppositeRoots x.rep t).map (chi E t * ·) := by
    rw [oppositeRoots, roots_congr h]
    exact roots_scale hχ fun i hi ↦ by simpa only [sub_zero] using x.pure.mask_swap ht hi
  rw [minus, e, sign_height _ ht]
  rfl

theorem plus_j (x : V) (ht : t ≠ 0) (n : ℕ) :
    plus (j hq x) t n = minus x t n := by
  rw [j, plus_conf, minus_twist _ ht]

theorem minus_j (x : V) (ht : t ≠ 0) (n : ℕ) :
    minus (j hq x) t n = plus x t n := by
  rw [j, minus_conf, plus_twist _ ht]

theorem depth_twist (x : V) (ht : t ≠ 0) (n : ℕ) :
    depth t n x.twist = depth t n x := by
  rw [depth, plus_twist _ ht, minus_twist _ ht, depth]

end QuartetSquare

end Vertex

end

end Paley.Arithmetic.MellinByConference.Curve.Convolution
