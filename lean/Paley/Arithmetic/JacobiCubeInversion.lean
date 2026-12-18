/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.JacobiCubeTranslation
public import Paley.Arithmetic.MellinConferenceInversion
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
Inversion exchanges the two endpoints and reverses Jacobi translation.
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

include hq

theorem c_rev (x : V) {n : ℕ} (hn : n ≠ 0) (t : (L n)ˣ) :
    cubeAct (b ^ n) (values x.rev.rep n) t = cubeAct (b ^ n) (values x.rep n) (t⁻¹).val := by
  rw [cubeAct_units, cubeAct_units, convolve, convolve]
  refine Fintype.sum_equiv (Equiv.inv (L n)ˣ) _ _ fun y ↦ ?_
  simp only [cubeMultiplier, Equiv.inv_apply, rev_val x n y.ne_zero, Units.val_inv_eq_inv_val]
  rw [Cube.kernel_swap (extension_card hq hn) t y, inv_inv, mul_comm t⁻¹]
  simp only [mul_inv_eq_one, show y = t ↔ t = y from eq_comm]

theorem rev_perm (x : V) : ((step hq x).map rev).Perm (step hq x.rev) := by
  refine ((correction x.rev).sub (correction x)).unique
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
  exact sub_eq_sub_iff_add_eq_add.mpr (by rw [add_comm (cubeEnds ι x.rev.rep n)]; exact he.symm)

theorem near_step (x : V) {n : ℕ} (hn : n ≠ 0) :
    ((step hq x).map fun y ↦ y.near n).sum =
      (j hq (j hq (j hq x))).near n + (ji hq (ji hq (ji hq x))).near n := by
  have he := ((rev_perm hq x).map (fun y ↦ y.far n)).sum_eq
  simpa only [List.map_map, Function.comp_def, far_step hq _ hn, ji_rev, j_rev, far_rev] using he

theorem far_twist_step (x : V) {n : ℕ} (hn : n ≠ 0) :
    ((step hq x).map fun y ↦ y.twist.far n).sum =
      psum (modes hq ι).roots n * x.twist.far n := by
  have he := ((rev_perm hq x).map (fun y ↦ y.twist.near n)).sum_eq
  simpa only [List.map_map, Function.comp_def, start_trace hq _ hn, ← rev_twist, near_rev] using he

end Third

end Vertex

end

end Paley.Arithmetic.MellinByConference.Curve.Convolution
