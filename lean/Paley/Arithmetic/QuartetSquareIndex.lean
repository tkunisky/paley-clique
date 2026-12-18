/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.QuartetSquareAdjustment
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
The adjusted 2-adic index is independent of the point.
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

open LegendreSheaf
local notation "wMass" => Convolution.mass
attribute [local instance] parameter_open parameter_qc torus_smooth

def index (r : ℝ) (ι : E →+* ℂ) (D : W) (z : (T).finitePoints) : ℤ :=
  wMass r (part hq ι D 1) z - (wMass r (part hq ι D 0) z : ℤ) - wMass r (part hq ι D 2) z -
    3 * wMass r (input D) z

def expansion (ι : E →+* ℂ) (D : W) {m : ℕ} (x : (L m)ˣ) (n : ℕ) :=
  psum (spectrum (part hq ι D 1) x) n - psum (spectrum (part hq ι D 0) x) n -
    psum (spectrum (part hq ι D 2) x) n -
    3 * ((halfTwist K 2 ι : E) ^ (m * n)) ^ 3 * psum (spectrum (input D) x) n

theorem expansion_eq (ι : E →+* ℂ) (D : W) {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0)
    (x : (L m)ˣ) (y : (L(m * n))ˣ) (he : locus y.val = locus x.val) :
    expansion hq ι D x n = adjusted ι D (m * n) y.val := by
  simp only [expansion, spectrum_power _ x y he, part_trace hq D ι (mul_ne_zero hm hn) y,
    input_trace, adjusted]
  ring

theorem projected_expansion (ι : E →+* ℂ) (D : W) {m : ℕ} (hm : m ≠ 0)
    (u : Eˣ) (x : (L m)ˣ) :
    Projected (fun n ↦ ((u : E) ^ m)⁻¹ ^ n * expansion hq ι D x n)
      (index hq ‖(u : E)‖ ι D (place x)) := by
  have hf (F : WeilSheaf K 2 T) := projected_sum (u ^ m) (spectrum F x)
  have ha := projected_sum (u ^ m * ((halfTwist K 2 ι ^ m) ^ 3)⁻¹) (spectrum (input D) x)
  simp only [Units.val_mul, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val,
    norm_mul, norm_inv, norm_pow, norm_half, one_pow, inv_one, mul_one, mul_inv, inv_inv,
    mul_pow, pow_right_comm ((halfTwist K 2 ι : E) ^ m) 3] at ha
  have he := (((hf (part hq ι D 1)).sub (hf (part hq ι D 0))).sub (hf (part hq ι D 2))).sub
    (ha.scale 3)
  simp only [Units.val_pow_eq_pow_val, norm_pow, mass_power _ (norm_nonneg _) _ hm] at he
  simp only [expansion, pow_mul, mul_sub, index, Int.cast_sub, Int.cast_natCast,
    Int.cast_mul, Int.cast_ofNat]
  convert he using 1
  ext n
  ring

theorem transfer (ι : E →+* ℂ) {M : Type} [Field M] [Fintype M] [Algebra K M]
    [Fact (ringChar M ≠ 2)] (c : Chart M D) {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0)
    (v : Levels K M (m * n) n) (x : (L m)ˣ) {t : M} (ht : t ≠ 0)
    (hx : locus x.val = under K t) :
    expansion hq ι D x n =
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
  rw [expansion_eq hq ι D hm hn x (Units.mk0 y hy) hy', adjusted, adjusted]
  change squareRaw _ _ y - _ * values D (m * n) y = _
  rw [squareRaw, squareRaw,
    square_action_change v ι _ (values c.datum n) (fun z ↦ (c.values_eq v z).symm) y,
    ← c.values_eq v y, he, hh]

theorem index_eq (ι : E →+* ℂ) (hd : Slope D.directImage ‖(u : E)‖)
    {m : ℕ} (hm : m ≠ 0) (x y : (L m)ˣ) :
    index hq ‖(u : E)‖ ι D (place x) = index hq ‖(u : E)‖ ι D (place y) := by
  let M := L m
  have hr : Module.finrank K M = m := finrank_galoisExtension K m hm
  have : Fact (ringChar M ≠ 2) := ⟨by rw [← Algebra.ringChar_eq K]; exact Fact.out⟩
  obtain ⟨c⟩ := exists_chart M D
  obtain ⟨a, ha, ex⟩ := representative hm x
  obtain ⟨z, hz, ey⟩ := representative hm y
  have hd' : Slope c.datum.directImage ‖((u ^ m : Eˣ) : E)‖ := by
    simpa only [Units.val_pow_eq_pow_val, norm_pow, hr] using c.line hd
  have he := (projected_expansion hq ι D hm u x).sub (projected_expansion hq ι D hm u y)
  have hc := he.zero fun i k hk ↦ by
    let n := 2 ^ (i + 1) * k
    have hn : n ≠ 0 := by unfold n; positivity
    obtain ⟨w⟩ := levels K M hn (show m * n = _ from by rw [hr])
    have ht := adjusted_congruent ι hd' i k n hk rfl ha hz
    rw [← transfer hq ι c hm hn w x ha ex, ← transfer hq ι c hm hn w y hz ey,
      Units.val_pow_eq_pow_val, mul_sub] at ht
    exact ht
  exact Int.cast_injective (α := E) (sub_eq_zero.mp hc)

theorem mass_le_at_full (ι : E →+* ℂ) (hd : Slope D.directImage ‖(u : E)‖)
    {m : ℕ} (hm : m ≠ 0) (x y : (L m)ˣ)
    (hx : fullAt D (locus x.val)) (hy : place y ∉ (part hq ι D 2).support) :
    wMass ‖(u : E)‖ (part hq ι D 1) (place y) ≤ wMass ‖(u : E)‖ (part hq ι D 1) (place x) := by
  have he := index_eq hq ι hd hm x y
  have h₀ (z : (T).finitePoints) : wMass ‖(u : E)‖ (part hq ι D 0) z = 0 :=
    mass_absent _ (by rw [support_eq_empty_of_isZero (no_zero hq ι D)]; simp)
  simp only [index, h₀, mass_input hd (norm_nonneg _) (norm_nonneg _), le_refl,
    ite_true, mass_absent ‖(u : E)‖ hy] at he
  have h := rk_le D ((torusIn K).mapFinitePoints (place y))
  rw [← place_locus] at hx
  unfold fullAt at hx
  omega

theorem factor_full (o : Factors ι (part hq ι D 1))
    (hd : SimplePure ι D) (hn : Slope D.directImage ‖(u : E)‖)
    (G : W) (hg : G ∈ o.terms) {s : ℝ} (hs : ‖(u : E)‖ ≤ s) (hG : Slope G.directImage s)
    {a : K} (ha : a ≠ 0) (hx : fullAt D (linePoint a)) :
    fullAt G (linePoint a) := by
  obtain ⟨m, hm, y, hy, hy'⟩ :=
    regular_point D o.terms (o.finite.union (part_two hq hd.pure))
  let x : (L m)ˣ := Units.mk0 (algebraMap K (L m) a)
    ((map_ne_zero_iff _ (algebraMap K _).injective).mpr ha)
  have he : locus x.val = linePoint a := locus_base a m
  have he' := (place_locus x).trans he
  have hl := mass_le_at_full hq ι hn hm x y (he.symm ▸ hx) (fun h ↦ hy (.inr h))
  have hb := countHigh_le (‖(u : E)‖ ^ (π₀).degreeOver (place x).val) (o.bound (place x))
  rw [Convolution.mass, o.equal _ (fun h ↦ hy (.inl h)), projected_combined] at hl
  rw [projected_combined] at hb
  rw [← he']
  exact factor_regular o.good (norm_nonneg _) (fun H hH ↦ by rw [place_locus]; exact hy' H hH)
    (hl.trans hb) G hg hs hG

theorem factor_drop (o : Factors ι (part hq ι D 1))
    (hd : SimplePure ι D) (hn : Slope D.directImage ‖(u : E)‖)
    (G : W) (hg : G ∈ o.terms) {s : ℝ} (hs : ‖(u : E)‖ ≤ s) (hG : Slope G.directImage s)
    {a : K} (ha : a ≠ 0) (hx : Drop G a) : Drop D a := by
  by_contra h
  have hh := factor_full hq o hd hn G hg hs hG ha
    (le_antisymm (rk_le D (linePoint a)) (le_of_not_gt h))
  exact hx.ne hh

end QuartetSquare

end Vertex

end

end Paley.Arithmetic.MellinByConference.Curve.Convolution
