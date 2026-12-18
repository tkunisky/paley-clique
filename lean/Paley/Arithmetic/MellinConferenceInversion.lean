/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.MellinConferenceCommutation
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
Inversion exchanges endpoints, reverses Jacobi translation and preserves convolution.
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

theorem inv_marked (x : V) : Marked (invert x.rep) := by
  have h (a : K) (ha : a ≠ 0) (d : Drop x.rep a) : Drop (invert x.rep) a⁻¹ := by
    rw [Drop, rk_invert, lineRank_invert (inv_ne_zero ha), inv_inv]
    exact d
  intro t
  obtain ⟨a, c, ha, hc, hac, hat, hct, da, dc⟩ := x.marked t⁻¹
  exact ⟨_, _, inv_ne_zero ha, inv_ne_zero hc, inv_injective.ne hac,
    fun e ↦ hat (by rw [← e, inv_inv]), fun e ↦ hct (by rw [← e, inv_inv]), h _ ha da, h _ hc dc⟩

def rev (x : V) : V := make x.pure.inv x.inv_marked

theorem rev_val (x : V) (n : ℕ) {t : L n} (ht : t ≠ 0) :
    values x.rev.rep n t = values x.rep n t⁻¹ := by
  rw [rev, rep_make, values_inv _ _ ht]

theorem rev_rev (x : V) : x.rev.rev = x := by
  refine ext_torus fun n _ t ht ↦ ?_
  rw [rev_val _ _ ht, rev_val _ _ (inv_ne_zero ht), inv_inv]

theorem rev_twist (x : V) : x.twist.rev = x.rev.twist := by
  refine ext_torus fun n hn t ht ↦ ?_
  rw [rev_val _ _ ht, twist_value, twist_value, values_twist _ hn (inv_ne_zero ht),
    values_twist _ hn ht, chi_inv ht, rev_val _ _ ht]

theorem near_rev (x : V) (n : ℕ) : x.rev.near n = x.far n := by
  rw [near_val, rev, rep_make, invert_zero]
  rfl

theorem far_rev (x : V) (n : ℕ) : x.rev.far n = x.near n := by
  rw [far, eq_inf x.rev.pure x.pure.inv (rep_make _ _), invert_infty, near_val]

theorem h_val (x : V) {n : ℕ} (hn : n ≠ 0) (t : L n) :
    H (b ^ n) (values x.rep n) t = values (conf hq x).rep n t + b ^ n * x.twist.far n := by
  rw [(pair hq x).forward n hn, Pi.add_apply, far_twist]

theorem j_rev (x : V) : j hq x.rev = (ji hq x).rev := by
  refine ext_torus fun n hn t ht ↦ ?_
  have he := H_swap (extension_card hq hn) (b ^ n) (values x.rep n) (values x.rev.twist.rep n)
    (fun z hz ↦ by rw [twist_value, values_twist _ hn hz, rev_val _ _ hz, chi_inv hz]) ht
  rw [h_val hq _ hn, h_val hq _ hn, twist_twist, far_rev, ← near_val, ← near_val,
    ← rev_twist, near_rev, add_sub_cancel_right, add_right_cancel_iff] at he
  rw [j, ← rev_twist, he, rev_val _ _ ht, ji, twist_value,
    values_twist _ hn (inv_ne_zero ht), chi_inv ht]

theorem ji_rev (x : V) : ji hq x.rev = (j hq x).rev := by
  simpa only [rev_rev] using (congrArg rev (j_rev hq x.rev)).symm

include hq

theorem center_rev (x : V) {n : ℕ} (hn : n ≠ 0) :
    x.rev.center n = x.center n := by
  have he := near_j hq x.rev hn
  rw [j_rev, near_rev, far_ji hq x hn, near_rev, mul_right_inj'
    (pow_ne_zero n (Units.ne_zero _)), add_left_inj] at he
  exact he.symm

theorem c_rev (x : V) {n : ℕ} (hn : n ≠ 0) (t : (L n)ˣ) :
    C (b ^ n) (values x.rev.rep n) t = C (b ^ n) (values x.rep n) (t⁻¹).val := by
  rw [C_units, C_units]
  refine Fintype.sum_equiv (Equiv.inv (L n)ˣ) _ _ fun y ↦ ?_
  simp only [Equiv.inv_apply, rev_val x n y.ne_zero, Units.val_inv_eq_inv_val]
  rw [kernel_swap (extension_card hq hn) t y, inv_inv, mul_comm t⁻¹]

theorem rev_perm (x : V) : ((step hq x).map rev).Perm (step hq x.rev) := by
  refine ((Vanish.correction x.rev).sub (Vanish.correction x)).unique
    (g := fun _ ↦ 0) (by simp [Vanish]) ?_
  intro n hn t ht
  have he := c_rev hq x hn (Units.mk0 t ht)
  rw [eval_c hq _ hn (Units.mk0 t ht).ne_zero,
    eval_c hq _ hn ((Units.mk0 t ht)⁻¹).ne_zero] at he
  have hv : seriesAt ((step hq x).map rev) n t =
      seriesAt (step hq x) n ((Units.mk0 t ht)⁻¹).val := by
    simp only [seriesAt_eq, List.map_map, Function.comp_def, rev_val _ _ ht,
      Units.val_inv_eq_inv_val, Units.val_mk0]
  rw [hv, mul_zero, add_zero]
  exact sub_eq_sub_iff_add_eq_add.mpr (by rw [add_comm (ends ι x.rev.rep n)]; exact he.symm)

theorem near_step (x : V) {n : ℕ} (hn : n ≠ 0) :
    ((step hq x).map fun y ↦ y.near n).sum =
      (j hq (j hq x)).near n + (ji hq (ji hq x)).near n := by
  have he := ((rev_perm hq x).map (fun y ↦ y.far n)).sum_eq
  simpa only [List.map_map, Function.comp_def, far_step hq _ hn, ji_rev, j_rev, far_rev] using he

theorem far_twist_step (x : V) {n : ℕ} (hn : n ≠ 0) :
    ((step hq x).map fun y ↦ y.twist.far n).sum =
      psum (phases K ι) n * x.twist.far n := by
  have he := ((rev_perm hq x).map (fun y ↦ y.twist.near n)).sum_eq
  simpa only [List.map_map, Function.comp_def, start_trace hq _ hn, ← rev_twist, near_rev] using he

end Vertex

end

end Paley.Arithmetic.MellinByConference.Curve.Convolution
