/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.OrdinaryAction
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
public import Paley.Arithmetic.LegendreSatoTateUnconditional
public import Paley.Arithmetic.MellinConstituentSteps
import all Paley.Arithmetic.MellinConstituentTower

/-!
Orthogonal samples for multiplication by the normalized Legendre trace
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

omit [Fact (ringChar K ≠ 2)] [Fintype K] in
theorem ext_size [Finite K] {n : ℕ} (hn : n ≠ 0) : (Fintype.card (L n) : ℝ) = Q ^ n := by
  rw [← Nat.card_eq_fintype_card, nat_card_galoisExtension K n hn, Nat.cast_pow]

omit [Fact (ringChar K ≠ 2)] in
theorem map_legTrace (ι : E →+* ℂ) {n : ℕ} (hn : n ≠ 0) (t : L n) :
    ι (legTrace ι n t) = ↑(-legendreV (L n) t) := by
  have he : Real.sqrt (Fintype.card (L n)) = Real.sqrt q ^ n := by
    apply (pow_left_inj₀ (by positivity) (by positivity) two_ne_zero).mp
    rw [pow_right_comm, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), ext_size hn,
      Nat.card_eq_fintype_card]
  simp only [legTrace, cubicSum, chi, map_mul, map_neg, map_sum, map_intCast, map_pow,
    map_halfTwist, legendreV, he, Complex.ofReal_neg, Complex.ofReal_div,
    Complex.ofReal_sum, Complex.ofReal_intCast, Complex.ofReal_pow]
  rw [inv_pow, div_eq_mul_inv]
  ring

variable (K) in
def oavg (n : ℕ) : (L n → ℝ) →ₗ[ℝ] ℝ where
  toFun f := (∑ t ∈ U₀ n, f t) / Q ^ n
  map_add' := by intros; simp [Finset.sum_add_distrib, add_div]
  map_smul' := by intros; simp [← Finset.mul_sum, mul_div_assoc]

variable (K) in
def obasis (k n : ℕ) (t : L n) : ℝ :=
  chebUHalf k (-legendreV (L n) t)

omit [Fact (ringChar K ≠ 2)] in
theorem oavg_one :
    Tendsto (fun n ↦ oavg K n (obasis K 0 n)) atTop (𝓝 1) := by
  have hc : 1 < Q := by exact_mod_cast Finite.one_lt_card
  have hs := (tendsto_const_nhds (x := (1 : ℝ))).sub
    ((tendsto_const_nhds (x := (2 : ℝ))).div_atTop (tendsto_pow_atTop_atTop_of_one_lt hc))
  rw [sub_zero] at hs
  refine hs.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have he : 1 < Fintype.card (L n) := Fintype.one_lt_card
  simp only [oavg, LinearMap.coe_mk, AddHom.coe_mk, obasis, u_zero, sum_const,
    card_erase_of_mem (mem_erase.mpr ⟨one_ne_zero, mem_univ _⟩), card_erase_of_mem (mem_univ _),
    card_univ, nsmul_eq_mul, mul_one, Nat.cast_sub (show 1 ≤ Fintype.card (L n) - 1 by omega),
    Nat.cast_sub he.le, Nat.cast_one, ext_size hn.ne']
  field_simp
  ring

theorem oavg_limit (k : ℕ) :
    Tendsto (fun n ↦ oavg K n (obasis K k n)) atTop
      (𝓝 (if k = 0 then (1 : ℝ) else 0)) := by
  by_cases hk : k = 0
  · subst k; simpa using (oavg_one (K := K))
  rw [ite_eq_right hk]
  have hc : 1 < Q := by exact_mod_cast Finite.one_lt_card
  refine squeeze_zero_norm' ?_ ((tendsto_const_nhds (x := (k + 1 : ℝ))).div_atTop
    (Real.tendsto_sqrt_atTop.comp (tendsto_pow_atTop_atTop_of_one_lt hc)))
  filter_upwards [eventually_gt_atTop 0] with n hn
  have : Fact (ringChar (L n) ≠ 2) := ⟨by rw [← Algebra.ringChar_eq K (L n)]; exact Fact.out⟩
  have h := LegendreSatoTate.norm_sum_legendreV_le (L n) k (by omega)
  rw [ext_size hn.ne'] at h
  simp only [oavg, LinearMap.coe_mk, AddHom.coe_mk, obasis, chebUHalf, neg_div,
    Polynomial.Chebyshev.U_eval_neg, Int.cast_negOnePow_natCast, ← mul_sum,
    norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
    Real.norm_of_nonneg (by positivity : 0 ≤ Q ^ n), Function.comp_apply]
  refine (div_le_div_of_nonneg_right h (by positivity)).trans ?_
  rw [div_le_div_iff₀ (by positivity) (by positivity), mul_assoc, ← sq,
    Real.sq_sqrt (by positivity)]

omit [Fact (ringChar K ≠ 2)] in
theorem obasis_mul (a c n : ℕ) :
    obasis K a n * obasis K c n =
      ∑ j ∈ range (min a c + 1), obasis K (a + c - 2 * j) n := by
  funext t
  simp only [Pi.mul_apply, obasis, Finset.sum_apply, chebUHalf_mul_eq_sum]

theorem oavg_ortho (a c : ℕ) :
    Tendsto (fun n ↦ oavg K n (obasis K a n * obasis K c n)) atTop
      (𝓝 (if a = c then (1 : ℝ) else 0)) := by
  simp only [obasis_mul, map_sum]
  rw [← Tower.zero_term]
  exact tendsto_finsetSum _ fun j _ ↦ oavg_limit _

/-- Index the ordinary Chebyshev polynomials by pairs to use the common Bessel lemma. -/
def ordinarySamples (K : Type) [Field K] [Fintype K] [Fact (ringChar K ≠ 2)] :
    Samples (fun n ↦ galoisExtension K n) where
  avg := oavg K
  positive _ _ h := div_nonneg (sum_nonneg fun _ _ ↦ h _) (by positivity)
  basis d := obasis K (Nat.pair d.1 d.2)
  ortho i j := by
    simpa only [Nat.pair_eq_pair, ← Prod.ext_iff] using
      oavg_ortho (K := K) (Nat.pair i.1 i.2) (Nat.pair j.1 j.2)

end Vertex

end

end Paley.Arithmetic.MellinByConference.Curve.Convolution
