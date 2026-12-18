/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.JacobiCubeSignals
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
The scalar law and the fourth moment imply transience at every marked vertex.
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

open Paley.FreeProb.AmalgamatedCentering Finset
local notation "M" i:max => MulChar (L(i + 1)) ℂ

theorem wave_action (x : V) (n : ℕ) :
    Reps x (wave K n) ((left hq).cheb n (Action.point x)) := by
  induction n using Nat.twoStepInduction with
  | zero =>
    have h0 : wave K 0 = 1 := by funext i η; simp [wave, u_zero]
    rw [h0, Action.cheb]
    exact base x
  | one =>
    have h1 : wave K 1 = 1 * root K := by funext i η; simp [wave, u_one, root]
    rw [h1, Action.cheb]
    exact (base x).product (model hq)
  | more n h g =>
    have he : wave K (n + 2) = wave K (n + 1) * root K - wave K n := by
      funext i η
      exact eq_sub_of_add_eq (u_succ _ _)
    rw [he, Action.cheb]
    exact (g.product (model hq)).sub h

theorem paired (hp : ringChar K % 4 = 1) (x y : V) (n : ℕ) :
    Tendsto (fun i ↦ (samples hq hp).cesaro.avg i
      ((samples hq hp).cesaro.basis (Nat.unpair n) i * Samples.stack (test x y) i))
      atTop (𝓝 (Convolution.weight x * (left hq).cheb n (Action.point x) y)) := by
  have e := (wave_action hq x n).coeff y
  refine (show Tendsto _ _ _ from e).congr fun i ↦ ?_
  rw [← Fin.sum_univ_eq_sum_range]
  change _ = (i : ℝ)⁻¹ * ∑ j : Fin i, Tower.mean K j.val
    (wave K (Nat.pair (Nat.unpair n).1 (Nat.unpair n).2) j.val * test x y j.val)
  rw [Nat.pair_unpair]
  rfl

theorem bounded (hp : ringChar K % 4 = 1) (x : V) :
    ∃ C : ℝ, ∀ᶠ n in atTop, (samples hq hp).cesaro.avg n
      (Samples.stack (test x x) n * Samples.stack (test x x) n) ≤ C := by
  have he : ∀ v : V, EnergyBound ι v.rep := by
    intro v
    obtain ⟨a, _, ha, _, _, hd, _⟩ := v.marked.protected
    exact Correlation.bound v.pure (a := Units.mk0 a ha) hd
  exact Convolution.diagonal hq he x

theorem cut (hp : ringChar K % 4 = 1) (x : V) :
    ∃ N, ∀ n ≥ N, (left hq).cheb n (Action.point x) x = 0 := by
  obtain ⟨C, hc⟩ := bounded hq hp x
  obtain ⟨m, hm⟩ := exists_int_gt (C / Convolution.weight x ^ 2)
  apply Action.finite_support (C := m)
  intro n
  have hi : Function.Injective Nat.unpair := by
    intro i j he
    rw [← Nat.pair_unpair i, he, Nat.pair_unpair]
  have he := (samples hq hp).cesaro.bessel Nat.unpair hi le_rfl (Samples.stack (test x x)) hc
    (fun i ↦ Convolution.weight x * (left hq).cheb i (Action.point x) x)
    (paired hq hp x x) (range n)
  simp only [mul_pow, ← mul_sum] at he
  have hw := Convolution.weight_pos x
  rw [mul_comm] at he
  have ht := ((le_div_iff₀ (by positivity : 0 < Convolution.weight x ^ 2)).mpr he).trans hm.le
  exact_mod_cast ht

theorem bessel (hp : ringChar K % 4 = 1) : (left (ι := ι) hq).Bessel :=
  Action.Balanced.bessel (w := Convolution.weight)
    (fun x y n ↦ (wave_action hq x n).balance (wave_action hq y n))
    Convolution.weight_pos (cut hq hp)

theorem transient (hp : ringChar K % 4 = 1) : (left (ι := ι) hq).Transient :=
  (bessel hq hp).transient

end Third

end Vertex

end

end Paley.Arithmetic.MellinByConference.Curve.Convolution
