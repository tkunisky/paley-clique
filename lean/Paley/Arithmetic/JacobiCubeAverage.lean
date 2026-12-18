/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.JacobiCubeOutputNorm
public import Paley.Arithmetic.MellinConferenceReverse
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
Reciprocity for the raw third convolution and the two negligible corrections.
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

namespace Cube

local notation "b" => (halfTwist K 2 ι : E)

theorem kernel_swap {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (hq : Fintype.card F % 4 = 1) (x y : Fˣ) :
    cubeSign E (↑(x * y⁻¹) : F) = cubeSign E (↑(y * x⁻¹) : F) := by
  simpa using (cubeSign_inv (R := E) hq (y * x⁻¹))

theorem kernel_real {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (x : F) (ι : E →+* ℂ) :
    conj (ι (cubeSign E x)) = ι (cubeSign E x) := by
  simp [cubeSign, cubeSum, chi]

def act (ι : E →+* ℂ) (D : W) (n : ℕ) (x : (L n)ˣ) :=
  cubeRaw ((halfTwist K 2 ι : E) ^ n) (values D n) x.val

theorem dot_swap (ι : E →+* ℂ) (D G : W) (hq : q % 4 = 1) {n : ℕ} (hn : n ≠ 0) :
    dot ι n (act ι D n) (tor G n) = dot ι n (act ι G n) (tor D n) := by
  rw [dot, dot]
  simp only [act, cubeRaw_units, convolve, tor, innerValue, map_sum, Finset.sum_mul, Complex.re_sum]
  rw [Finset.sum_comm]
  refine congrArg (· / Q ^ n) ?_
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
  rw [kernel_swap (extension_card hq hn) y x]
  rw [← Complex.conj_re (_ * _)]
  simp only [map_mul, map_pow, map_neg, kernel_real, starRingEnd_self_apply,
    map_halfTwist, map_inv₀,
    Complex.conj_ofReal]
  refine congrArg Complex.re ?_
  ring

theorem dot_ends (hd : SimplePure ι D) (hg : SimplePure ι G) :
    Tendsto (fun n ↦ dot ι n (fun _ ↦ cubeEnds ι D n) (tor G n)) atTop (𝓝 0) := by
  have ht := (psum_decay (endRoots_small hd)).norm
  simp only [endRoots_trace, norm_zero] at ht
  exact dot_small hg ht (fun _ _ _ ↦ le_rfl)

theorem dot_diag (hd : SimplePure ι D) (hg : SimplePure ι G) :
    Tendsto (fun n ↦ dot ι n (fun x ↦ b ^ n * values D n x.val) (tor G n)) atTop (𝓝 0) := by
  obtain ⟨B, hB⟩ := uniform_values hd.pure
  refine dot_small hg (a := fun n ↦ ‖ι (b ^ n)‖ * B) ?_ fun n _ x ↦ ?_
  · simpa only [zero_mul] using (tends_zero_half ι K).mul_const B
  rw [map_mul, norm_mul]
  exact mul_le_mul_of_nonneg_left (hB _ _) (norm_nonneg _)

theorem sparse_top (hd : SimplePure ι D) (hq : q % 4 = 1) (hg : SimplePure ι G) :
    Tendsto (fun n ↦ dot ι n (measured (part hq ι D 2) n) (tor G n)) atTop (𝓝 0) := by
  classical
  let F := part hq ι D 2
  let r (z : (T).finitePoints) := Module.finrank E (F.stalk z).carrier
  have hb : F.support.Finite := part_two hq hd.pure
  have hw : F.HasWeightsAtMost ι 1 := by
    have h := (raw_mixed hq hd.pure 2).hasWeightsAtMost
    norm_num at h
    exact h
  have hq' : 1 < Q := by exact_mod_cast Finite.one_lt_card
  let M := hb.toFinset.sup r
  refine dot_rare (F := measured F) hg hb (fun n _ x hx ↦ no_trace _ x hx)
    (a := M) (r := ρ) (by positivity) (by positivity)
    (Real.rpow_lt_self_of_one_lt hq' (by norm_num)) ?_
  intro n _ x
  by_cases hx : place x ∈ F.support
  · have hs : r (place x) ≤ M := Finset.le_sup (f := r) (hb.mem_toFinset.mpr hx)
    exact (F.norm_map_traceFunction_le hw n (gmPoint K n x)).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hs) (by positivity))
  rw [measured, no_trace _ _ hx, map_zero, norm_zero]
  positivity

theorem act_eq (hq : q % 4 = 1) (D : W) (ι : E →+* ℂ) {n : ℕ} (hn : n ≠ 0) :
    act ι D n = measured (part hq ι D 1) n - measured (part hq ι D 2) n := by
  ext x
  rw [act, Pi.sub_apply, measured, measured, part_trace hq _ _ hn,
    traceFunction_eq_zero_of_isZero _ (no_zero hq ι D), add_zero, add_sub_cancel_right]

theorem factor_mean (hq : q % 4 = 1) (o : Factors ι (part hq ι D 1))
    (hd : SimplePure ι D) (hg : SimplePure ι G) {c : ℝ}
    (hc : Mean (fun n ↦ dot ι n (totalTor o.terms n) (tor G n)) c) :
    Mean (fun n ↦ dot ι n (act ι D n) (tor G n)) c := by
  have he := (sparse_measure o (part_one hq hd.pure).hasWeightsAtMost hg).sub (sparse_top hd hq hg)
  rw [sub_zero] at he
  refine mean_of_error hc he fun n hn ↦ ?_
  rw [act_eq hq _ _ hn, dot_sub, dot_sub]
  ring

theorem Output.mean (o : Output ι D) (hd : SimplePure ι D)
    (hq : q % 4 = 1) (hm : Marked D) (hg : SimplePure ι G) {c : ℝ}
    (hc : Mean (fun n ↦ dot ι n (totalTor o.terms n) (tor G n)) c) :
    Mean (fun n ↦ dot ι n (act ι D n) (tor G n)) c := by
  have he := (dot_ends hd hg).add (dot_diag hd hg)
  rw [add_zero] at he
  refine mean_of_error hc he fun n hn ↦ ?_
  rw [← dot_add, ← dot_add]
  refine congrArg (fun f ↦ dot ι n f (tor G n)) ?_
  funext x
  rw [act, Pi.add_apply, Pi.add_apply, totalTor, ← o.everywhere hq hd hm hn x.val x.ne_zero,
    signedCube, cubeAct]
  ring

end Cube

end

end Paley.Arithmetic.MellinByConference.Curve.Convolution
