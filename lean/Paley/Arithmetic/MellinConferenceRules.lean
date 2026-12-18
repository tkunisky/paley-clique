/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.MellinConferenceMultiplier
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
# The Mellin representation of the two generators
A separate quadratic bound for the convolution energy of each input implies the product rule.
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

open MellinConstituents

open Finset Paley.FreeProb.AmalgamatedCentering
local notation "M" i:max => MulChar (L(i + 1)) ℂ
local notation "V" => Vertex K ι

def avg (n : ℕ) (u : ℕ → ℝ) := (n : ℝ)⁻¹ * ∑ i ∈ range n, u i

private theorem avg_list {I : Type*} (s : List I) (u : I → ℕ → ℝ) (n : ℕ) :
    avg n (fun i ↦ (s.map fun z ↦ u z i).sum) = (s.map fun z ↦ avg n (u z)).sum := by
  induction s with
  | nil => simp [avg]
  | cons z s ih =>
    simp only [List.map_cons, List.sum_cons, avg, sum_add_distrib, mul_add] at ih ⊢
    rw [ih]

private theorem avg_step {I : Type*} (s : List I) (u : ℕ → ℕ → ℝ) (v : I → ℕ → ℝ) (a : ℕ)
    (h : Tendsto (fun i ↦ Samples.next (fun k ↦ u k i) a - (s.map fun z ↦ v z i).sum)
      atTop (𝓝 0)) :
    Tendsto (fun n ↦ Samples.next (fun k ↦ avg n (u k)) a -
      (s.map fun z ↦ avg n (v z)).sum) atTop (𝓝 0) := by
  refine h.cesaro.congr fun n ↦ ?_
  rw [← avg_list s v n]
  cases a <;> simp only [Samples.next, avg, sum_sub_distrib, sum_add_distrib, mul_add, mul_sub]

variable (hq : Fintype.card K % 4 = 1)

theorem stack_coeff (x y : V) (a b n : ℕ) :
    (Tower.samples hq).cesaro.avg n ((Tower.samples hq).cesaro.basis (a, b) n *
      Samples.stack (test x y) n) = avg n (coeff hq x y a b) := by
  unfold avg
  rw [← Fin.sum_univ_eq_sum_range]
  rfl

theorem coeff_zero (x y : V) : coeff hq x y 0 0 = fun i ↦ Tower.mean K i (test x y i) := by
  funext i
  have he : Tower.axis hq (0, 0) i = 1 := by
    funext η
    simp [Tower.axis, u_zero]
  rw [coeff, he, one_mul]

def rules : (Tower.samples hq).cesaro.Rules (Vertex.left (ι := ι) hq) (Vertex.right hq) where
  weight := weight
  pos := weight_pos
  test x y := Samples.stack (test x y)
  symm x y := by rw [test_symm x y]
  base x y := by
    simp_rw [stack_coeff, coeff_zero]
    exact test_base x y
  left x y a b := by
    simp_rw [stack_coeff]
    exact avg_step (Vertex.step hq y) (fun k ↦ coeff hq x y k b)
      (fun z ↦ coeff hq x z a b) a (coeff_left hq x y a b)
  right x y a b := by
    simp_rw [stack_coeff]
    exact avg_step (Vertex.rstep hq y) (fun k ↦ coeff hq x y a k)
      (fun z ↦ coeff hq x z a b) b (coeff_right hq x y a b)

theorem commute (f : V → ℤ) :
    (Vertex.left hq).act ((Vertex.right hq).act f) =
      (Vertex.right hq).act ((Vertex.left hq).act f) := (rules hq).commute f

/-- The constant may depend on the input and its base field. -/
def EnergyBound (ι : E →+* ℂ) (D : W) : Prop :=
  ∃ C : ℝ, ∀ n : ℕ, n ≠ 0 → energy ι D n ≤ C * (Q ^ n) ^ 2

theorem diagonal (hb : ∀ x : V, EnergyBound ι x.rep) : (rules (ι := ι) hq).Diagonal := by
  intro x
  obtain ⟨C, hc⟩ := hb x
  have he (i : ℕ) : Tower.mean K i (test x x i * test x x i) ≤ C := by
    rw [test_square]
    have hp : (0 : ℝ) < Q := Nat.cast_pos.mpr Nat.card_pos
    exact (div_le_iff₀ (by positivity)).mpr (hc _ (Nat.succ_ne_zero i))
  refine ⟨C, ?_⟩
  filter_upwards [eventually_gt_atTop 0] with n hn
  change (Tower.samples hq).cesaro.avg n (Samples.stack (fun i ↦ test x x i * test x x i) n) ≤ C
  rw [Samples.cesaro_avg]
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun i _ ↦ he i))
    (by positivity : 0 ≤ (n : ℝ)⁻¹)).trans_eq ?_
  rw [sum_const, card_range, nsmul_eq_mul, inv_mul_cancel_left₀ (by positivity)]

theorem joint_of_energy (hb : ∀ x : V, EnergyBound ι x.rep) :
    (Vertex.left (ι := ι) hq).Joint (Vertex.right hq) :=
  (rules hq).joint_of_diagonal (diagonal hq hb)

end

end Paley.Arithmetic.MellinByConference.Curve.Convolution
