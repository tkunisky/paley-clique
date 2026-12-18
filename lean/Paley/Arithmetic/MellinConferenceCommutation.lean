/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.MellinConferenceUniqueness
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
Jacobi translation commutes with signed convolution, including multiplicities.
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

def endSum (l : List V) (n : ℕ) := (l.map fun y ↦ b ^ n * y.far n).sum
def startSum (l : List V) (n : ℕ) := (l.map fun y ↦ b ^ n * y.twist.near n).sum

theorem j_list (l : List V) {n : ℕ} (hn : n ≠ 0) (t : L n) :
    J (b ^ n) (seriesAt l n) t =
      seriesAt (l.map (j hq)) n t + endSum l n + chi E t * startSum l n := by
  induction l with
  | nil => simp [seriesAt, traceList, J, H, endSum, startSum]
  | cons x l ih =>
    have e : J (b ^ n) (seriesAt (x :: l) n) t =
        J (b ^ n) (values x.rep n) t + J (b ^ n) (seriesAt l n) t :=
      congrFun (congrFun (J_list_cons ι x.rep (l.map rep)) n) t
    rw [e, j_eval hq x hn, ih]
    simp only [seriesAt_eq, List.map_cons, List.sum_cons, endSum, startSum]
    ring

theorem eval_c (x : V) {n : ℕ} (hn : n ≠ 0) {t : L n} (ht : t ≠ 0) :
    C (b ^ n) (values x.rep n) t = seriesAt (step hq x) n t + ends ι x.rep n := by
  rw [seriesAt_eq, step_trace hq x hn ht, signed, sub_add_cancel]

theorem j_c (x : V) {n : ℕ} (hn : n ≠ 0) {t : L n} (ht : t ≠ 0) :
    J (b ^ n) (C (b ^ n) (values x.rep n)) t =
      seriesAt ((step hq x).map (j hq)) n t + endSum (step hq x) n +
      chi E t * startSum (step hq x) n + b ^ n * ends ι x.rep n := by
  rw [← j_list hq _ hn, ← J_shift (extension_card hq hn) _ _ _ ht]
  let z := Units.mk0 t ht
  change J _ _ z.val = J _ _ z.val
  rw [J_units, J_units, convolve, convolve]
  exact Finset.sum_congr rfl fun y _ ↦ congrArg (· * _) (eval_c hq x hn y.ne_zero)

def endDiff (x : V) (n : ℕ) :=
  ends ι (j hq x).rep n + (b ^ n) ^ 2 * 2 * (b ^ n * x.far n) -
    b ^ n * ends ι x.rep n - endSum (step hq x) n

def startDiff (x : V) (n : ℕ) :=
  psum (phases K ι) n * (b ^ n * x.twist.near n) - startSum (step hq x) n

theorem difference (x : V) {n : ℕ} (hn : n ≠ 0) {t : L n} (ht : t ≠ 0) :
    seriesAt ((step hq x).map (j hq)) n t - seriesAt (step hq (j hq x)) n t =
      endDiff hq x n + chi E t * startDiff hq x n := by
  have e := J_C (b ^ n) (values x.rep n) ht
  rw [j_c hq x hn ht, shift hq hn _ _ (fun z _ ↦ j_eval hq x hn z) ht,
    eval_c hq (j hq x) hn ht] at e
  unfold endDiff startDiff
  linear_combination e

theorem j_perm (x : V) : ((step hq x).map (j hq)).Perm (step hq (j hq x)) := by
  have ht := Vanish.half K ι
  have he : Vanish ι (endDiff hq x) := by
    have h := ((Vanish.correction (j hq x)).add
      (((ht.mul ht).mul_const 2).mul (Vanish.right x))).sub (ht.mul (Vanish.correction x))
    change Vanish ι (fun n ↦ endDiff hq x n)
    simpa only [endDiff, endSum, sq] using
      h.sub (Vanish.list (step hq x) (fun y n ↦ b ^ n * y.far n) Vanish.right)
  have hs : Vanish ι (startDiff hq x) :=
    ((Vanish.left x.twist).mul_sum (fun _ hu ↦ phases_unit hu)).sub
      (Vanish.list (step hq x) (fun y n ↦ b ^ n * y.twist.near n) (fun y ↦ Vanish.left y.twist))
  exact he.unique hs (fun _ hn _ ht ↦ difference hq x hn ht)

theorem ji_perm (x : V) : ((step hq x).map (ji hq)).Perm (step hq (ji hq x)) := by
  have h := ((j_perm hq (ji hq x)).map (ji hq)).symm
  simpa [j_ji, Function.comp_def, ji_j] using h

theorem boundary_eq (x : V) {n : ℕ} (hn : n ≠ 0) :
    startDiff hq x n = 0 ∧ endDiff hq x n = 0 := by
  apply split_sign (extension_card hq hn)
  intro t ht
  have he := difference hq x hn ht
  rw [seriesAt_eq, seriesAt_eq, ((j_perm hq x).map _).sum_eq, sub_self] at he
  exact (add_comm _ _).trans he.symm

theorem start_trace (x : V) {n : ℕ} (hn : n ≠ 0) :
    ((step hq x).map fun y ↦ y.twist.near n).sum = psum (phases K ι) n * x.twist.near n := by
  have he := sub_eq_zero.mp (boundary_eq hq x hn).1
  apply mul_left_cancel₀ (pow_ne_zero n (Units.ne_zero (halfTwist K 2 ι)))
  rw [mul_left_comm, he]
  simp [startSum, List.sum_map_mul_left]

theorem end_trace (x : V) {n : ℕ} (hn : n ≠ 0) :
    ((step hq x).map fun y ↦ y.far n).sum =
      (b ^ n) ^ 2 * x.far n + (b ^ n) ^ 2 * x.center n +
      (x.near n - b ^ n * (ji hq x).near n) + (j hq (j hq x)).far n := by
  have he := (boundary_eq hq x hn).2
  rw [endDiff, ends, ends, extra, extra, extra, extra, low_near hq,
    low_near hq, low_far hq, low_far hq, ji_j] at he
  simp only [← near.eq_def, ← far.eq_def, near_j hq _ hn, endSum, List.sum_map_mul_left] at he
  apply mul_left_cancel₀ (pow_ne_zero n (Units.ne_zero (halfTwist K 2 ι)))
  linear_combination -he

theorem far_step (x : V) {n : ℕ} (hn : n ≠ 0) :
    ((step hq x).map fun y ↦ y.far n).sum =
      (ji hq (ji hq x)).far n + (j hq (j hq x)).far n := by
  rw [end_trace hq x hn, far_ji hq _ hn, far_ji hq x hn]
  have he := near_j hq (ji hq x) hn
  rw [j_ji] at he
  linear_combination he

theorem center_step (x : V) {n : ℕ} (hn : n ≠ 0) :
    ((step hq x).map fun y ↦ y.center n).sum =
      (ji hq (ji hq x)).center n + (j hq (j hq x)).center n := by
  have he := ((ji_perm hq x).map (fun y ↦ y.far n)).sum_eq
  simp only [List.map_map, Function.comp_def, far_ji hq _ hn, List.sum_map_mul_left,
    List.sum_map_add, far_step hq _ hn, j_ji] at he
  apply mul_left_cancel₀ (pow_ne_zero n (Units.ne_zero (halfTwist K 2 ι)))
  have h := far_ji hq (j hq (j hq x)) hn
  rw [ji_j] at h
  linear_combination he + h

theorem near_twist_ji (x : V) {n : ℕ} (hn : n ≠ 0) :
    (ji hq x).twist.near n = b ^ n * (x.twist.center n + x.twist.near n) := by
  rw [ji, twist_twist, ← near_j hq _ hn, j, twist_twist]

theorem center_twist_step (x : V) {n : ℕ} (hn : n ≠ 0) :
    ((step hq x).map fun y ↦ y.twist.center n).sum =
      psum (phases K ι) n * x.twist.center n := by
  have he := ((ji_perm hq x).map (fun y ↦ y.twist.near n)).sum_eq
  simp only [List.map_map, Function.comp_def, near_twist_ji hq _ hn, List.sum_map_mul_left,
    List.sum_map_add, start_trace hq _ hn] at he
  apply mul_left_cancel₀ (pow_ne_zero n (Units.ne_zero (halfTwist K 2 ι)))
  linear_combination he

end Vertex

end

end Paley.Arithmetic.MellinByConference.Curve.Convolution
