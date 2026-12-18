/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.MellinConferenceVertices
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
The Jacobi translation and the two endpoint traces on marked vertices.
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

omit [Fintype K] in
theorem eq_inf [Finite K] {D G : LisseOnDenseOpen K 2} (hd : SimplePure ι D)
    (hg : SimplePure ι G) (he : values D = values G) (n : ℕ) :
    tr (atInfinity D) n = tr (atInfinity G) n :=
  (hd.same hg (by
    refine ⟨0, Eventually.of_forall fun _ ↦ ⟨∅, by simp, ?_⟩⟩
    simp [he])).2 n

theorem eq_mid (hd : SimplePure ι D) (hg : SimplePure ι G) (he : values D = values G)
    (dx : Protected D) (gx : Protected G) {n : ℕ} (hn : n ≠ 0) :
    tr (middle D) n = tr (middle G) n := by
  have e := dx.exists.choose_spec.sum hd.simple hn
  rw [he, eq_inf hd hg he, gx.exists.choose_spec.sum hg.simple hn, neg_inj] at e
  exact e.symm

def near (x : V) (n : ℕ) := tr (stalkAt x.rep 0) n
def far (x : V) (n : ℕ) := tr (atInfinity x.rep) n
def center (x : V) (n : ℕ) := tr (middle x.rep) n

theorem near_val (x : V) (n : ℕ) : x.near n = values x.rep n 0 := by
  simpa only [near, stalkAt, map_zero] using (rational x.rep 0 n).symm

theorem near_twist (x : V) (n : ℕ) :
    x.twist.near n = tr (stalkAt (twistAt 0 x.rep) 0) n := by
  rw [near_val, twist_value, ← x.pure.at_zero.1]
  simpa only [map_zero] using rational (twistAt 0 x.rep) 0 n

theorem far_twist (x : V) (n : ℕ) :
    x.twist.far n = tr (atInfinity x.rep.kummerTwist) n :=
  eq_inf x.twist.pure x.pure.twist x.twist_value n

def conf (x : V) : V :=
  let h := x.marked.protected.pair hq x.pure
  make h.choose_spec.right (x.marked.forward h.choose_spec)

theorem pair (x : V) : Pair ι x.rep (conf hq x).rep := by
  let h := x.marked.protected.pair hq x.pure
  have hp := h.choose_spec
  have he : values (conf hq x).rep = values h.choose :=
    rep_make hp.right (x.marked.forward hp)
  refine ⟨hq, x.pure, (conf hq x).pure, x.marked.protected, ?_, ?_⟩
  · intro n hn
    rw [he]
    exact hp.forward n hn
  intro n hn
  have es : values (conf hq x).rep.kummerTwist = values h.choose.kummerTwist := by
    refine (((conf hq x).pure.twist).same hp.right.twist ?_).1
    refine ⟨1, ?_⟩
    filter_upwards [eventually_gt_atTop 0] with m hm
    refine ⟨{0}, by simp, fun t ht ↦ ?_⟩
    have ht' : t ≠ 0 := by simpa using ht
    rw [values_twist _ hm.ne' ht', values_twist _ hm.ne' ht', he, sub_self]
  rw [he, eq_inf (conf hq x).pure.twist hp.right.twist es]
  exact hp.reverse n hn

theorem conf_conf (x : V) : conf hq (conf hq x) = x := by
  apply ext_torus
  intro n hn t _
  have e := (pair hq (conf hq x)).forward n hn
  rw [(pair hq x).reverse n hn] at e
  exact congrFun (add_right_cancel e).symm t

def j (x : V) := conf hq x.twist
def ji (x : V) := (conf hq x).twist

theorem j_ji (x : V) : j hq (ji hq x) = x := by rw [j, ji, twist_twist, conf_conf]
theorem ji_j (x : V) : ji hq (j hq x) = x := by rw [ji, j, conf_conf, twist_twist]

theorem j_eval (x : V) {n : ℕ} (hn : n ≠ 0) (t : L n) :
    J (b ^ n) (values x.rep n) t =
      values (j hq x).rep n t + b ^ n * x.far n + chi E t * (b ^ n * x.twist.near n) := by
  apply J_of_H
  have h := (pair hq x.twist).forward n hn
  rw [← far_twist, twist_twist, twist_value, ← x.pure.at_zero.1, values_mask _ _ hn, map_zero] at h
  rw [near_val, twist_value, ← x.pure.at_zero.1]
  exact h

theorem far_ji (x : V) {n : ℕ} (hn : n ≠ 0) :
    (ji hq x).far n = b ^ n * (x.center n + x.far n) := by
  rw [ji, far_twist]
  exact (pair hq x).infinity.eqn n hn

theorem near_j (x : V) {n : ℕ} (hn : n ≠ 0) :
    (j hq x).near n = b ^ n * (x.center n + x.near n) := by
  have h := ((pair hq x.twist).finite 0).eqn n hn
  have he : values (twistAt 0 x.twist.rep) = values x.rep := by
    rw [x.twist.pure.at_zero.1, ← twist_value, twist_twist]
  rw [eq_mid (x.twist.pure.atRoot 0) x.pure he (x.twist.marked.mask 0) x.marked.protected hn,
    ← near_twist, twist_twist] at h
  exact h

theorem low_near (x : V) (n : ℕ) :
    low ι (stalkAt x.rep 0) n = b ^ n * (ji hq x).near n := by
  rw [ji, near_twist]
  exact ((pair hq x).flip.finite 0).low_trace n

theorem low_far (x : V) (n : ℕ) :
    low ι (atInfinity x.rep) n = b ^ n * (j hq x).far n := by
  have he := (pair hq x.twist).flip.infinity.low_trace n
  have hl : low ι (atInfinity x.twist.rep.kummerTwist) = low ι (atInfinity x.rep) := by
    apply low_ext
    intro m _
    rw [← far_twist, twist_twist]
    rfl
  rw [hl] at he
  exact he

end Vertex

end

end Paley.Arithmetic.MellinByConference.Curve.Convolution
