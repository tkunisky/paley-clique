/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.MellinConferenceProjection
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
import Mathlib.Tactic

/-!
The signed convolution has constant adjusted rank at every level.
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
local notation "b" => (halfTwist K 2 ι : E)

variable {u : Eˣ}

section Closed

omit [Fintype K]
variable [Finite K]
variable {X : Scheme} [X.Over (Spec (.of K))]
local notation "π" => X ↘ pt

def mass (r : ℝ) (F : WeilSheaf K 2 X) (z : X.finitePoints) : ℕ :=
  countHigh (r ^ (π).degreeOver z.val) (rootsOf (F.stalk z))

theorem mass_power (r : ℝ) (hr : 0 ≤ r) (F : WeilSheaf K 2 T) {m : ℕ} (hm : m ≠ 0)
    (x : (L m)ˣ) :
    countHigh (r ^ m) (spectrum F x) = mass r F (place x) := by
  have hd : (π₀).degreeOver (place x).val ∣ m :=
    degreeOver_finitePointOfFieldPoint_dvd (gmPoint K m x)
  have he := countHigh_power _ (pow_nonneg hr ((π₀).degreeOver (place x).val))
    (rootsOf (F.stalk (place x))) (exponent_ne hm x)
  rw [← pow_mul, show (π₀).degreeOver (place x).val * exponent x = m from
    Nat.mul_div_cancel' hd] at he
  exact he

end Closed

theorem mass_input {r s : ℝ} (h : Slope D.directImage s) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (z : (T).finitePoints) :
    mass r (input D) z = if r ≤ s then
      Module.finrank E (D.directImage.stalk ((torusIn K).mapFinitePoints z)).carrier else 0 := by
  have hc := h.pull (torusIn K) z
  let d := (π₀).degreeOver z.val
  have hd : d ≠ 0 := (π₀).degreeOver_ne_zero z.property
  have hp (x : E) (hx : x ∈ rootsOf ((input D).stalk z)) : ‖x‖ = s ^ d :=
    hc x (NecklaceTwistedOrigin.eigen hx)
  by_cases he : r ≤ s
  · rw [ite_eq_left he, mass, countHigh_all _ (fun x hx ↦ (hp x hx).symm ▸
      pow_le_pow_left₀ hr he d), NecklaceTwistedOrigin.roots_card]
    obtain ⟨e⟩ := nonempty_equiv_stalk_upperStar (torusIn K) D.directImage z
      ((torusIn K).mapFinitePoints z) rfl (degreeOver_eq_of_isOpenImmersion (torusIn K) z.val)
    exact e.toLinearEquiv.finrank_eq
  rw [ite_eq_right he, mass]
  refine countHigh_zero _ fun x hx ↦ ?_
  rw [hp x hx]
  exact not_le.mpr (pow_lt_pow_left₀ (not_le.mp he) hs hd)

def index (r : ℝ) (ι : E →+* ℂ) (D : W) (z : (T).finitePoints) : ℤ :=
  mass r (part ι D 1) z - (mass r (part ι D 0) z : ℤ) - mass r (part ι D 2) z -
    2 * mass r (input D) z

def expansion (ι : E →+* ℂ) (D : W) {m : ℕ} (x : (L m)ˣ) (n : ℕ) :=
  psum (spectrum (part ι D 1) x) n - psum (spectrum (part ι D 0) x) n -
    psum (spectrum (part ι D 2) x) n +
    (1 - 3 * ((halfTwist K 2 ι : E) ^ (m * n)) ^ 2) * psum (spectrum (input D) x) n

theorem expansion_eq (ι : E →+* ℂ) (D : W) {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0)
    (x : (L m)ˣ) (y : (L(m * n))ˣ) (he : locus y.val = locus x.val) :
    expansion ι D x n = adjusted ι D (m * n) y.val := by
  simp only [expansion, spectrum_power _ x y he, part_trace D ι (mul_ne_zero hm hn) y,
    input_trace, adjusted]
  ring

theorem projected_expansion (ι : E →+* ℂ) (D : W) {m : ℕ} (hm : m ≠ 0)
    (u : Eˣ) (x : (L m)ˣ) :
    Projected (fun n ↦ ((u : E) ^ m)⁻¹ ^ n * expansion ι D x n)
      (index ‖(u : E)‖ ι D (place x)) := by
  have hb : ‖((halfTwist K 2 ι ^ m : Eˣ) : E)‖ = 1 := by
    rw [Units.val_pow_eq_pow_val, norm_pow, norm_half, one_pow]
  have hf (F : WeilSheaf K 2 T) := projected_sum (u ^ m) (spectrum F x)
  have he := (((hf (part ι D 1)).sub (hf (part ι D 0))).sub (hf (part ι D 2))).add
    (projected_adjustment (u ^ m) _ hb (spectrum (input D) x))
  simp only [Units.val_pow_eq_pow_val, norm_pow, mass_power _ (norm_nonneg _) _ hm] at he
  simp only [expansion, pow_mul, mul_add, mul_sub, index, Int.cast_sub, Int.cast_natCast,
    Int.cast_mul, Int.cast_ofNat]
  rwa [sub_eq_add_neg _ ((2 : E) * _), ← neg_mul]

theorem transfer (ι : E →+* ℂ) {M : Type} [Field M] [Fintype M] [Algebra K M]
    [Fact (ringChar M ≠ 2)] (c : Chart M D) {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0)
    (v : Levels K M (m * n) n) (x : (L m)ˣ) {t : M} (ht : t ≠ 0)
    (hx : locus x.val = under K t) :
    expansion ι D x n =
      adjusted ι c.datum n (algebraMap M (galoisExtension M n) t) := by
  let y := v.e.symm (algebraMap M _ t)
  have he : v.e y = algebraMap M _ t := v.e.apply_symm_apply _
  have hy : y ≠ 0 := by
    intro h
    rw [h, map_zero] at he
    exact ht ((algebraMap M _).injective (he.symm.trans (map_zero _).symm))
  have hy' := (point_under v y t he).trans hx.symm
  have hh : (halfTwist K 2 ι : E) ^ (m * n) = (halfTwist M 2 ι : E) ^ n := by
    rw [extension_half K M ι, ← pow_mul, v.size]
  rw [expansion_eq ι D hm hn x (Units.mk0 y hy) hy', adjusted, adjusted]
  change C _ _ y + _ * values D (m * n) y = _
  rw [C_change v ι _ (values c.datum n) (fun z ↦ (c.values_eq v z).symm) y,
    ← c.values_eq v y, he, hh]

omit [Fact (ringChar K ≠ 2)] in
theorem representative {m : ℕ} (hm : m ≠ 0) (x : (L m)ˣ) :
    ∃ t : L m, t ≠ 0 ∧ locus x.val = under K t := by
  let M := L m
  have hr : Module.finrank K M = m := finrank_galoisExtension K m hm
  obtain ⟨w⟩ := levels K M one_ne_zero (show m = _ from by rw [hr, mul_one])
  obtain ⟨t, ht⟩ := (Algebra.finrank_eq_one_iff_bijective_algebraMap.mp
    (finrank_galoisExtension M 1 one_ne_zero)).2 (w.e x.val)
  refine ⟨t, ?_, point_under w x.val t ht.symm⟩
  intro h
  rw [h, map_zero] at ht
  exact x.ne_zero (w.e.injective (ht.symm.trans (map_zero _).symm))

theorem index_eq (ι : E →+* ℂ) (hd : Slope D.directImage ‖(u : E)‖)
    {m : ℕ} (hm : m ≠ 0) (x y : (L m)ˣ) :
    index ‖(u : E)‖ ι D (place x) = index ‖(u : E)‖ ι D (place y) := by
  let M := L m
  have hr : Module.finrank K M = m := finrank_galoisExtension K m hm
  have : Fact (ringChar M ≠ 2) := ⟨by rw [← Algebra.ringChar_eq K]; exact Fact.out⟩
  obtain ⟨c⟩ := exists_chart M D
  obtain ⟨a, ha, ex⟩ := representative hm x
  obtain ⟨z, hz, ey⟩ := representative hm y
  have hd' : Slope c.datum.directImage ‖((u ^ m : Eˣ) : E)‖ := by
    simpa only [Units.val_pow_eq_pow_val, norm_pow, hr] using c.line hd
  have he := (projected_expansion ι D hm u x).sub (projected_expansion ι D hm u y)
  have hc := he.zero fun i k hk ↦ by
    let n := 2 ^ (i + 1) * k
    have hn : n ≠ 0 := by unfold n; positivity
    obtain ⟨w⟩ := levels K M hn (show m * n = _ from by rw [hr])
    have ht := adjusted_congruent ι hd' i k n hk rfl ha hz
    rw [← transfer ι c hm hn w x ha ex, ← transfer ι c hm hn w y hz ey,
      Units.val_pow_eq_pow_val, mul_sub] at ht
    exact ht
  exact Int.cast_injective (α := E) (sub_eq_zero.mp hc)

end

end Paley.Arithmetic.MellinByConference.Curve.Convolution
