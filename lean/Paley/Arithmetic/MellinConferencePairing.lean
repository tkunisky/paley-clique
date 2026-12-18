/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.MellinConferenceOutputNorm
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
Self-adjointness of the signed transform and arithmetic orthogonality on the torus.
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

def innerValue (ι : E →+* ℂ) (a c : E) := (ι a * conj (ι c)).re

theorem innerValue_symm (ι : E →+* ℂ) (a c : E) :
    innerValue ι a c = innerValue ι c a := by
  simp only [innerValue, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

theorem innerValue_bound (ι : E →+* ℂ) (a c : E) :
    ‖innerValue ι a c‖ ≤ ‖ι a‖ * ‖ι c‖ := by
  rw [innerValue, Real.norm_eq_abs]
  exact (Complex.abs_re_le_norm _).trans (by rw [norm_mul, Complex.norm_conj])

theorem innerValue_sub (ι : E →+* ℂ) (a c d : E) :
    innerValue ι (a - c) d = innerValue ι a d - innerValue ι c d := by
  simp [innerValue, sub_mul]

theorem innerValue_add (ι : E →+* ℂ) (a c d : E) :
    innerValue ι (a + c) d = innerValue ι a d + innerValue ι c d := by
  simp [innerValue, add_mul]

theorem kernel_swap {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (hq : Fintype.card F % 4 = 1) (x y : Fˣ) :
    MellinByConference.signed E (↑(x * y⁻¹) : F) =
      MellinByConference.signed E (↑(y * x⁻¹) : F) := by
  rw [Units.val_mul, Units.val_mul, Units.val_inv_eq_inv_val, Units.val_inv_eq_inv_val,
    ← div_eq_mul_inv, ← div_eq_mul_inv, ← kernel_eq_signed _ y.ne_zero,
    ← kernel_eq_signed _ x.ne_zero, MellinByConference.kernel, MellinByConference.kernel,
    chi_sub hq]
  congr 1
  exact Finset.sum_congr rfl fun z _ ↦ congrArg (chi E) (mul_right_comm _ _ _)

theorem kernel_real {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (x : F) (ι : E →+* ℂ) :
    conj (ι (MellinByConference.signed E x)) = ι (MellinByConference.signed E x) := by
  simp [MellinByConference.signed, chi]

def dot (ι : E →+* ℂ) (n : ℕ) (F G : (L n)ˣ → E) :=
  (∑ x, innerValue ι (F x) (G x)) / Q ^ n

def tor (D : W) (n : ℕ) (x : (L n)ˣ) := values D n x.val

def act (ι : E →+* ℂ) (D : W) (n : ℕ) (x : (L n)ˣ) :=
  C ((halfTwist K 2 ι : E) ^ n) (values D n) x.val

omit [Fact (ringChar K ≠ 2)] in
theorem dot_add (ι : E →+* ℂ) (n : ℕ) (F G H : (L n)ˣ → E) :
    dot ι n (F + G) H = dot ι n F H + dot ι n G H := by
  simp [dot, innerValue_add, Finset.sum_add_distrib, add_div]

omit [Fact (ringChar K ≠ 2)] in
theorem dot_sub (ι : E →+* ℂ) (n : ℕ) (F G H : (L n)ˣ → E) :
    dot ι n (F - G) H = dot ι n F H - dot ι n G H := by
  simp [dot, innerValue_sub, Finset.sum_sub_distrib, sub_div]

omit [Fact (ringChar K ≠ 2)] in
theorem dot_symm (ι : E →+* ℂ) (n : ℕ) (F G : (L n)ˣ → E) :
    dot ι n F G = dot ι n G F := by
  simp only [dot, innerValue_symm ι (F _) (G _)]

theorem dot_swap (ι : E →+* ℂ) (D G : W) (hq : q % 4 = 1) {n : ℕ} (hn : n ≠ 0) :
    dot ι n (act ι D n) (tor G n) = dot ι n (act ι G n) (tor D n) := by
  rw [dot, dot]
  simp only [act, C_units, tor, innerValue, map_sum, Finset.sum_mul, Complex.re_sum]
  rw [Finset.sum_comm]
  refine congrArg (· / Q ^ n) ?_
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
  rw [kernel_swap (extension_card hq hn) y x]
  rw [← Complex.conj_re (_ * _)]
  simp only [map_mul, map_pow, kernel_real, starRingEnd_self_apply, map_halfTwist, map_inv₀,
    Complex.conj_ofReal]
  refine congrArg Complex.re ?_
  ring

theorem dot_tor (ι : E →+* ℂ) (D G : W) (n : ℕ) :
    dot ι n (tor D n) (tor G n) =
      gram ι D G n - pairing ι D G n 0 / Q ^ n := by
  rw [dot, gram, ← sub_div, ← Finset.sum_erase_eq_sub (Finset.mem_univ (0 : L n)),
    ← units_sum]
  rfl

theorem dot_mean {D G : W} (hd : SimplePure ι D) (hg : SimplePure ι G) {c : ℝ}
    (h : Mean (gram ι D G) c) :
    Mean (fun n ↦ dot ι n (tor D n) (tor G n)) c := by
  obtain ⟨M, hm⟩ := uniform_pairing hd.pure hg.pure
  have hq : 1 < Q := by exact_mod_cast Finite.one_lt_card
  apply h.of_diff
  refine squeeze_zero_norm' ?_ ((tendsto_const_nhds (x := M)).div_atTop
    (tendsto_pow_atTop_atTop_of_one_lt hq))
  refine Eventually.of_forall fun n ↦ ?_
  rw [dot_tor, sub_right_comm, sub_self, zero_sub, norm_neg, norm_div,
    Real.norm_of_nonneg (by positivity : 0 ≤ Q ^ n)]
  exact div_le_div_of_nonneg_right (hm n 0) (by positivity)

theorem dot_distinct {D G : W} (hd : SimplePure ι D) (hg : SimplePure ι G)
    (he : values D ≠ values G) :
    Mean (fun n ↦ dot ι n (tor D n) (tor G n)) 0 :=
  dot_mean hd hg (gram_distinct hd.simple hg.simple hd.pure hg.pure he)

theorem dot_self {D : W} (hd : SimplePure ι D) :
    ∃ c : ℕ, 0 < c ∧ Mean (fun n ↦ dot ι n (tor D n) (tor D n)) c := by
  obtain ⟨n, hn, he⟩ := gram_self hd.simple hd.pure
  exact ⟨n, hn, dot_mean hd hd he⟩

theorem mean_add {f g : ℕ → ℝ} {a b : ℝ} (ha : Mean f a) (hb : Mean g b) :
    Mean (fun n ↦ f n + g n) (a + b) := by
  simpa only [Mean, Finset.sum_add_distrib, mul_add] using
    (show Tendsto _ _ _ from ha).add (show Tendsto _ _ _ from hb)

theorem mean_zero : Mean (fun _ ↦ 0) 0 := by simp [Mean]

theorem mean_eq {f g : ℕ → ℝ} {a : ℝ} (ha : Mean f a) (he : ∀ᶠ n in atTop, f n = g n) :
    Mean g a :=
  ha.of_diff (tendsto_const_nhds.congr' (he.mono fun _ h ↦ (sub_eq_zero.mpr h.symm).symm))

end

end Paley.Arithmetic.MellinByConference.Curve.Convolution
