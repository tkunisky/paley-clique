/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.JacobiCubeConjugates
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
A sparse difference and the conference identity extend conjugation to all points.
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

def diff (x y : V) (n : ℕ) := ι ∘ values x.rep n - conj ∘ ι ∘ values y.rep n

def remainder (x y : V) (n : ℕ) :=
  ι (b ^ n * x.twist.far n) - conj (ι (b ^ n * y.twist.far n))

variable {x y : Vertex K ι}

theorem H_diff (x y : V) {n : ℕ} (hn : n ≠ 0) (t : L n) :
    H (ι (b ^ n)) (diff x y n) t =
      diff (conf hq x) (conf hq y) n t + remainder x y n := by
  let ρ' : E →+* ℂ := (starRingEnd ℂ).comp ι
  have he : ρ' (b ^ n) = ι (b ^ n) := by
    simp only [ρ', RingHom.comp_apply, map_pow, map_halfTwist, map_inv₀, Complex.conj_ofReal]
  rw [diff, H_sub, Pi.sub_apply, ← map_H, h_val hq _ hn]
  change _ - H _ (ρ' ∘ values y.rep n) t = _
  rw [← he, ← map_H, h_val hq _ hn, map_add, map_add]
  change _ - (conj _ + conj _) = _
  rw [diff, Pi.sub_apply, Function.comp_apply, Function.comp_apply, Function.comp_apply, remainder]
  ring

theorem small_transform (hm : Matches ι x.rep y.rep) :
    small (K := K) (diff (conf hq x) (conf hq y)) := by
  obtain ⟨d, hd⟩ := hm
  obtain ⟨B, hb⟩ := uniform_values x.pure.pure
  obtain ⟨C, hc⟩ := uniform_values y.pure.pure
  have hn : 0 ≤ B + C := add_nonneg ((norm_nonneg _).trans (hb 0 0))
    ((norm_nonneg _).trans (hc 0 0))
  have hl : Tendsto (remainder x y) atTop (𝓝 0) := by
    have h₁ := Vanish.right x.twist
    have h₂ := Vanish.right y.twist
    unfold Vanish at *
    unfold remainder
    simpa only [Function.comp_def, star_zero, starRingEnd_apply, sub_zero] using
      h₁.sub ((continuous_star.tendsto _).comp h₂)
  refine small.uniform (a := fun n ↦ ‖ι (b ^ n)‖ * (d * (B + C)) + ‖remainder x y n‖) ?_ ?_
  · simpa only [zero_mul, norm_zero, zero_add] using
      ((tends_zero_half ι K).mul_const (d * (B + C))).add hl.norm
  filter_upwards [hd, eventually_gt_atTop 0] with n hs h
  obtain ⟨S, hs, he⟩ := hs
  intro t
  have hu := H_bound (ι (b ^ n)) (diff x y n) S he (M := B + C)
    (fun z ↦ (norm_sub_le _ _).trans (add_le_add (hb n z)
      (by simp only [Function.comp_apply, Complex.norm_conj]; exact hc n z))) t
  rw [H_diff hq x y h.ne'] at hu
  refine (norm_le_norm_sub_add _ (-(remainder x y n))).trans ?_
  rw [sub_neg_eq_add, norm_neg]
  exact add_le_add_left (hu.trans (by gcongr)) _

theorem matches_conf (hm : Matches ι x.rep y.rep) :
    Matches ι (conf hq x).rep (conf hq y).rep := by
  have he := conjugate_occurs (l := [(conf hq x).rep]) (m := [(conf hq y).rep]) (ι := ι)
    (by simp [(conf hq x).pure]) (by simp [(conf hq y).pure])
    (by simpa only [small, diff, traceList, List.map_singleton, List.sum_singleton, Pi.sub_apply,
      Function.comp_apply] using small_transform hq hm) List.mem_cons_self
  simpa using he

include hq in
theorem exact_conjugate (hm : Matches ι x.rep y.rep) :
    ∀ᶠ n in atTop, ∀ t : L n, ι (values x.rep n t) = conj (ι (values y.rep n t)) := by
  obtain ⟨d, hd⟩ := matches_conf hq hm
  obtain ⟨e, he⟩ := hm
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt ((2 * d + 1) * (e + 1))
    (show 1 < Nat.card K from Finite.one_lt_card)
  filter_upwards [hd, he, eventually_ge_atTop m, eventually_gt_atTop 0] with n h₁ h₂ hmn hn
  obtain ⟨U, hu, hu'⟩ := h₁
  obtain ⟨S, hs, hs'⟩ := h₂
  have hb : ι (b ^ n) ^ 2 * Fintype.card (L n) = 1 := by
    simpa using congrArg ι (half_pow_sq (K := K) ι hn.ne')
  have ht : (2 * U.card + 1) * (S.card + 1) < Fintype.card (L n) := by
    rw [← Nat.card_eq_fintype_card, nat_card_galoisExtension K n hn.ne']
    exact lt_of_le_of_lt (by gcongr) (hm.trans_le (Nat.pow_le_pow_right Nat.card_pos hmn))
  have h := uncertainty (extension_card hq hn.ne') hb (diff x y n) S U (remainder x y n) hs'
    (fun z hz ↦ (H_diff hq x y hn.ne' z).trans (by
      rw [show diff (conf hq x) (conf hq y) n z = 0 from hu' z hz, zero_add])) ht
  exact fun t ↦ sub_eq_zero.mp (congrFun h t)

end Third

end Vertex

end

end Paley.Arithmetic.MellinByConference.Curve.Convolution
