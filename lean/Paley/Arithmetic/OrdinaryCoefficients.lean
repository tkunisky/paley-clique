/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.OrdinarySamples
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
Legendre insertion multiplies the traces on the twice punctured line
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

open MellinConstituents
local notation "S" => StableVertex K ι

open Finset Paley.FreeProb.AmalgamatedCentering
local notation "U₀" n:max => (Finset.erase (Finset.univ.erase (0 : L n)) 1)

open MellinConstituents.Action

def otest (x y : S) := pairing ι y.val.rep x.val.rep

def ocoeff (x y : S) (k n : ℕ) := oavg K n (obasis K k n * otest x y n)

theorem otest_symm (x y : S) : otest x y = otest y x :=
  funext fun _ ↦ funext fun _ ↦ innerValue_symm ι _ _

theorem ocoeff_zero (x y : S) :
    Mean (ocoeff x y 0) (weight x.val * (point x y : ℝ)) := by
  have h : Mean (fun n ↦ dot ι n (tor y.val.rep n) (tor x.val.rep n))
      (weight x.val * (point x y : ℝ)) := by
    by_cases he : y = x
    · subst y
      rw [point_self, Int.cast_one, mul_one]
      exact (dot_self x.val.pure).choose_spec.2
    rw [point_ne he, Int.cast_zero, mul_zero]
    exact dot_distinct y.val.pure x.val.pure fun e ↦ he (Subtype.ext (ext e))
  obtain ⟨M, hm⟩ := uniform_pairing y.val.pure.pure x.val.pure.pure
  have hc : 1 < Q := by exact_mod_cast Finite.one_lt_card
  apply h.of_diff
  refine squeeze_zero_norm' ?_ ((tendsto_const_nhds (x := M)).div_atTop
    (tendsto_pow_atTop_atTop_of_one_lt hc))
  refine Eventually.of_forall fun n ↦ ?_
  simp only [ocoeff, oavg, LinearMap.coe_mk, AddHom.coe_mk, Pi.mul_apply,
    obasis, u_zero, one_mul, otest]
  rw [dot_tor, gram, sum_erase_eq_sub (mem_erase.mpr ⟨one_ne_zero, mem_univ _⟩),
    sum_erase_eq_sub (mem_univ _), sub_div, sub_div, sub_right_comm, sub_self, zero_sub,
    norm_neg, norm_div, Real.norm_of_nonneg (by positivity : 0 ≤ Q ^ n)]
  exact div_le_div_of_nonneg_right (hm n 1) (by positivity)

theorem otest_list (x : S) (s : List S) (n : ℕ) (t : L n) :
    (s.map fun z ↦ otest x z n t).sum =
      innerValue ι ((s.map fun z ↦ values z.val.rep n t).sum) (values x.val.rep n t) := by
  induction s with
  | nil => simp [innerValue]
  | cons z s ih =>
    simp only [List.map_cons, List.sum_cons, innerValue_add, ih]
    rfl

theorem otest_step (x y : S) {n : ℕ} (hn : n ≠ 0) {t : L n} (ht : t ≠ 0) (hu : t ≠ 1) :
    ((ostep hq y).map fun z ↦ otest x z n t).sum =
      -legendreV (L n) t * otest x y n t := by
  rw [otest_list, ostep_trace hq _ hn ht hu, innerValue, map_mul, map_legTrace ι hn, mul_assoc,
    Complex.re_ofReal_mul]
  rfl

theorem ocoeff_list (x : S) (s : List S) (k n : ℕ) :
    oavg K n (obasis K k n * (fun t ↦ (s.map fun z ↦ otest x z n t).sum)) =
      (s.map fun z ↦ ocoeff x z k n).sum := by
  induction s with
  | nil =>
    change oavg K n (obasis K k n * 0) = 0
    rw [mul_zero, map_zero]
  | cons z s ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [show (fun t ↦ otest x z n t + (s.map fun w ↦ otest x w n t).sum) =
      otest x z n + (fun t ↦ (s.map fun w ↦ otest x w n t).sum) from rfl, mul_add, map_add, ih]
    rfl

theorem ocoeff_step (x y : S) (k : ℕ) {n : ℕ} (hn : n ≠ 0) :
    Samples.next (fun i ↦ ocoeff x y i n) k =
      ((ostep hq y).map fun z ↦ ocoeff x z k n).sum := by
  rw [← ocoeff_list]
  have he : oavg K n (obasis K k n *
      (fun t ↦ ((ostep hq y).map fun z ↦ otest x z n t).sum)) =
      oavg K n (obasis K k n * fun t ↦ -legendreV (L n) t * otest x y n t) := by
    simp only [oavg, LinearMap.coe_mk, AddHom.coe_mk]
    apply congrArg (· / Q ^ n)
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    obtain ⟨hu, ht⟩ := mem_erase.mp ht
    rw [Pi.mul_apply, Pi.mul_apply, otest_step hq x y hn (mem_erase.mp ht).1 hu]
  rw [he]
  cases k with
  | zero =>
    rw [Samples.next, ocoeff]
    apply congrArg (oavg K n)
    funext t
    simp only [Pi.mul_apply, obasis, u_one, u_zero, one_mul]
  | succ k =>
    rw [Samples.next, ocoeff, ocoeff, ← map_add]
    apply congrArg (oavg K n)
    funext t
    simp only [Pi.add_apply, Pi.mul_apply, obasis, ← add_mul, u_succ, mul_assoc]

theorem mean_sub {f g : ℕ → ℝ} {a c : ℝ} (ha : Mean f a) (hc : Mean g c) :
    Mean (fun n ↦ f n - g n) (a - c) := by
  simpa only [Mean, Finset.sum_sub_distrib, mul_sub] using
    (show Tendsto _ _ _ from ha).sub (show Tendsto _ _ _ from hc)

theorem mean_list {I : Type*} {u : I → ℕ → ℝ} {v : I → ℤ} {c : ℝ}
    (h : ∀ i, Mean (u i) (c * (v i : ℝ))) (s : List I) :
    Mean (fun n ↦ (s.map fun i ↦ u i n).sum) (c * ((s.map v).sum : ℤ)) := by
  induction s with
  | nil => simpa using mean_zero
  | cons i s ih =>
    simp only [List.map_cons, List.sum_cons, Int.cast_add, mul_add]
    exact mean_add (h i) ih

theorem ocoeff_mean (x y : S) (i : ℕ) :
    Mean (ocoeff x y i) (weight x.val * (ordinary hq).cheb i (point x) y) := by
  induction i using Nat.twoStepInduction generalizing y with
  | zero => exact ocoeff_zero x y
  | one =>
    apply mean_eq (mean_list (ocoeff_zero x) (ostep hq y))
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact (ocoeff_step hq x y 0 hn.ne').symm
  | more i ih ih' =>
    rw [cheb, Pi.sub_apply, Int.cast_sub, mul_sub]
    apply mean_eq (mean_sub (mean_list ih' (ostep hq y)) (ih y))
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [← ocoeff_step hq x y _ hn.ne', Samples.next, add_sub_cancel_right]

theorem obalance : (ordinary hq).Balanced (fun x : S ↦ weight x.val) := by
  intro x y i
  have h := ocoeff_mean hq x y i
  have h' := ocoeff_mean hq y x i
  unfold ocoeff at h h'
  rw [otest_symm x y] at h
  exact tendsto_nhds_unique h h'

end Vertex

end

end Paley.Arithmetic.MellinByConference.Curve.Convolution
