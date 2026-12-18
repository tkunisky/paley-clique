/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.JacobiCubeDual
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
Mean absolute error detects constituent multiplicities over all extensions.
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

open MellinConstituents

namespace Third

section
omit [Fact (ringChar K ≠ 2)]

/-- Normalized mean absolute value on all the extensions. -/
def small (f : ∀ n, L n → ℂ) :=
  Tendsto (fun n ↦ (∑ x, ‖f n x‖) / Q ^ n) atTop (𝓝 0)

theorem small.add {f g : ∀ n, L n → ℂ} (hf : small f) (hg : small g) :
    small (K := K) (fun n x ↦ f n x + g n x) := by
  have ht := Tendsto.add hf hg
  rw [zero_add] at ht
  refine squeeze_zero (fun n ↦ by positivity) (fun n ↦ ?_) ht
  rw [← add_div, ← Finset.sum_add_distrib]
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun _ _ ↦ norm_add_le _ _) (by positivity)

theorem small.sub {f g : ∀ n, L n → ℂ} (hf : small f) (hg : small g) :
    small (K := K) (fun n x ↦ f n x - g n x) := by
  simp only [sub_eq_add_neg]
  exact hf.add (g := fun n x ↦ -g n x) (by simpa only [small, norm_neg] using hg)

theorem small.sparse {f : ∀ n, L n → ℂ} (h : Sparse (K := K) f)
    {B : ℝ} (hb : ∀ n x, ‖f n x‖ ≤ B) : small f := by
  refine sparse_mean (K := K) ?_ (C := B) (fun n x ↦ by simpa using hb n x)
  obtain ⟨d, hd⟩ := h
  refine ⟨d, ?_⟩
  filter_upwards [hd] with n hn
  obtain ⟨S, hS, he⟩ := hn
  exact ⟨S, hS, fun t ht ↦ by rw [he t ht, norm_zero]⟩

theorem small.uniform {f : ∀ n, L n → ℂ} {a : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 0))
    (he : ∀ᶠ n in atTop, ∀ t, ‖f n t‖ ≤ a n) : small f := by
  refine squeeze_zero' (Eventually.of_forall fun n ↦ by positivity) ?_ ha
  filter_upwards [he, eventually_gt_atTop 0] with n hn hn'
  have hp : 0 < Q := by exact_mod_cast (Nat.card_pos : 0 < Nat.card K)
  rw [div_le_iff₀ (pow_pos hp n), mul_comm, ← Nat.cast_pow,
    ← nat_card_galoisExtension K n hn'.ne', Nat.card_eq_fintype_card, ← Finset.card_univ,
    ← nsmul_eq_mul, ← Finset.sum_const]
  exact Finset.sum_le_sum fun x _ ↦ hn x

end

theorem small.dot_limit {F : ∀ n, L n → E} (h : small (K := K) (fun n x ↦ ι (F n x)))
    (hg : SimplePure ι G) :
    Tendsto (fun n ↦ dot ι n (fun x ↦ F n x.val) (tor G n)) atTop (𝓝 0) := by
  obtain ⟨B, hB⟩ := uniform_values hg.pure
  have he := Tendsto.mul_const B h
  rw [zero_mul] at he
  refine squeeze_zero_norm (fun n ↦ ?_) he
  rw [dot, norm_div, Real.norm_of_nonneg (by positivity : 0 ≤ Q ^ n), div_mul_eq_mul_div]
  refine div_le_div_of_nonneg_right ((norm_sum_le _ _).trans ?_) (by positivity)
  rw [← Finset.add_sum_erase _ (fun x ↦ ‖ι (F n x)‖) (Finset.mem_univ 0), ← units_sum, add_mul]
  have hB' := (norm_nonneg _).trans (hB n 0)
  refine le_add_of_nonneg_of_le (mul_nonneg (norm_nonneg _) hB') ?_
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun x _ ↦ (innerValue_bound _ _ _).trans
    (mul_le_mul_of_nonneg_left (hB n _) (norm_nonneg _))

end Third

end Vertex

end

end Paley.Arithmetic.MellinByConference.Curve.Convolution
