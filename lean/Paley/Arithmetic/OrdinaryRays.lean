/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.OrdinaryCoefficients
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
The graph of the ordinary Legendre action is a union of rays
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

theorem otest_bounded (x : S) :
    ∃ C : ℝ, ∀ n, oavg K n (otest x x n * otest x x n) ≤ C := by
  obtain ⟨M, hm⟩ := uniform_pairing x.val.pure.pure x.val.pure.pure
  refine ⟨max (oavg K 0 (otest x x 0 * otest x x 0)) (M ^ 2), fun n ↦ ?_⟩
  by_cases hn : n = 0
  · subst n; exact le_max_left _ _
  apply le_max_of_le_right
  simp only [oavg, LinearMap.coe_mk, AddHom.coe_mk, Pi.mul_apply]
  have hp : 0 < Q := by exact_mod_cast Nat.card_pos (α := K)
  rw [div_le_iff₀ (pow_pos hp n), ← ext_size hn]
  have he (t : L n) : otest x x n t * otest x x n t ≤ M ^ 2 := by
    rw [← sq, ← sq_abs, ← Real.norm_eq_abs]
    exact pow_le_pow_left₀ (norm_nonneg _) (hm n t) 2
  refine (Finset.sum_le_sum fun t _ ↦ he t).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, mul_comm (M ^ 2)]
  gcongr
  exact card_le_univ _

theorem otest_stack (x : S) :
    ∃ C : ℝ, ∀ᶠ N in atTop, (ordinarySamples K).cesaro.avg N
      (Samples.stack (otest x x) N * Samples.stack (otest x x) N) ≤ C := by
  obtain ⟨C, hc⟩ := otest_bounded x
  refine ⟨C, ?_⟩
  filter_upwards [eventually_gt_atTop 0] with N hN
  change (ordinarySamples K).cesaro.avg N
    (Samples.stack (fun n ↦ otest x x n * otest x x n) N) ≤ C
  rw [Samples.cesaro_avg, inv_mul_le_iff₀ (by positivity)]
  have h := Finset.sum_le_sum (s := range N) fun n _ ↦ hc n
  rw [Finset.sum_const, nsmul_eq_mul, card_range] at h
  exact h

theorem otest_stack_coeff (x : S) (i : ℕ) :
    Tendsto (fun N ↦ (ordinarySamples K).cesaro.avg N
      ((ordinarySamples K).cesaro.basis (Nat.unpair i) N * Samples.stack (otest x x) N)) atTop
      (𝓝 (weight x.val * (ordinary hq).cheb i (point x) x)) := by
  refine (show Tendsto _ _ _ from ocoeff_mean hq x x i).congr fun N ↦ ?_
  change _ = (ordinarySamples K).cesaro.avg N (Samples.stack
    (fun n ↦ obasis K (Nat.pair (Nat.unpair i).1 (Nat.unpair i).2) n * otest x x n) N)
  rw [Nat.pair_unpair, Samples.cesaro_avg]
  rfl

theorem ocut (x : S) :
    ∃ N, ∀ n ≥ N, (ordinary hq).cheb n (point x) x = 0 := by
  obtain ⟨C, hc⟩ := otest_stack x
  obtain ⟨M, hm⟩ := exists_int_gt (C / weight x.val ^ 2)
  apply finite_support (C := M)
  intro n
  have hi : Function.Injective Nat.unpair :=
    Function.LeftInverse.injective (g := fun p : ℕ × ℕ ↦ Nat.pair p.1 p.2) Nat.pair_unpair
  have he := (ordinarySamples K).cesaro.bessel Nat.unpair hi le_rfl
    (Samples.stack (otest x x)) hc (fun i ↦ weight x.val * (ordinary hq).cheb i (point x) x)
    (otest_stack_coeff hq x) (range n)
  simp only [mul_pow, ← Finset.mul_sum] at he
  have hw := weight_pos x.val
  rw [mul_comm] at he
  have ht := ((le_div_iff₀ (by positivity : 0 < weight x.val ^ 2)).mpr he).trans hm.le
  exact_mod_cast ht

theorem ordinary_bessel : (ordinary hq (ι := ι)).Bessel :=
  (obalance hq).bessel (fun x ↦ weight_pos x.val) (ocut hq)

theorem ordinary_transient : (ordinary hq (ι := ι)).Transient :=
  (ordinary_bessel hq).transient

end Vertex

end

end Paley.Arithmetic.MellinByConference.Curve.Convolution
