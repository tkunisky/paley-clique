/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.MellinConferenceRoots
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
public import Paley.Arithmetic.OrdinaryFactors

/-!
The ordinary insertion as the transform of a quadratic character product

The trace has the sign of the sheaf H¹. The ordinary letter of the path
uses its negative. We retain the two singular trace values throughout.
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

def cubicSum (k : Type) [Field k] [Fintype k] [DecidableEq k] (t : k) : E :=
  ∑ x : k, chi E (x * (x - 1) * (x - t))

def legTrace (ι : E →+* ℂ) (n : ℕ) (x : L n) :=
  -((halfTwist K 2 ι : E) ^ n) * cubicSum (L n) x

structure Leg (ι : E →+* ℂ) (D : W) : Prop where
  pure : SimplePure ι D
  rank : rk D = 2
  val : ∀ (n : ℕ), n ≠ 0 → ∀ t, values D n t = legTrace ι n t

omit [Fact (ringChar K ≠ 2)] in
include hq in
theorem translate_cubic {n : ℕ} (hn : n ≠ 0) (t : L n) :
    H (b ^ n) (characterProduct ([1, 2] : List K) n) (t + 1) = legTrace ι n t := by
  unfold H legTrace cubicSum
  congr 1
  symm
  refine Fintype.sum_equiv (Equiv.addRight (1 : L n)) _ _ fun x ↦ ?_
  simp only [characterProduct, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, Equiv.coe_addRight, map_ofNat, map_one, mul_one, add_sub_add_right_eq_sub,
    add_sub_cancel_right, chi_mul, show x + 1 - 2 = x - 1 by ring]
  rw [chi_sub (extension_card hq hn) t x, mul_comm (chi E (x - t))]

include hq in
theorem exists_leg (ι : E →+* ℂ) : ∃ G : LisseOnDenseOpen K 2, Leg ι G := by
  have h₂ : (2 : K) ≠ 0 := Ring.two_ne_zero (Fact.out : ringChar K ≠ 2)
  have h₁ : (1 : K) ≠ 2 := by
    rw [one_add_one_eq_two.symm]
    exact fun h ↦ one_ne_zero (add_left_cancel ((add_zero (1 : K)).trans h)).symm
  obtain ⟨F, hf⟩ := exists_blank (K := K) ι
  let A := twistAt 1 (twistAt 2 F)
  have h : Cut ι A [1, 2] 1 0 := (hf.cut hq 2).cons (by simpa using h₁)
  have ha : Protected A :=
    ⟨1, 2, one_ne_zero, h₂, h₁, h.drop (by simp), h.drop (by simp)⟩
  obtain ⟨B, hb⟩ := ha.pair hq h.pure
  have hz : infRank A.kummerTwist = 0 := by
    change Module.finrank E (atInfinity _).carrier = 0
    exact (roots_card _).symm.trans (Multiset.card_eq_zero.mpr (roots_empty _ h.flip))
  have hi : infRank B.kummerTwist = middleRank A + infRank A := hb.infinity.rank
  have hd := h.count
  have hr := hb.rank
  rw [h.rank] at hr
  change middleRank A + infRank A + 1 = 2 at hd
  refine ⟨MellinByConference.Curve.shift 1 B, ⟨hb.right.simple, hb.right.pure⟩,
    by rw [rk_shift]; omega, ?_⟩
  intro n hn t
  have e := congrFun (hb.forward n hn) (t + 1)
  rw [show values A n = characterProduct [1, 2] n from funext (h.val n hn),
    translate_cubic hq hn, Pi.add_apply, h.flip n hn, mul_zero, add_zero] at e
  rwa [values_shift, map_one, eq_comm]

end Vertex

end

end Paley.Arithmetic.MellinByConference.Curve.Convolution
