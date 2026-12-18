/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.JacobiCubeEnergy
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
Average over the third marked point, allowing collisions and non-orthogonality of the columns.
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

open MellinBlocks AppendixAAdmissible AppendixAMellinStep AppendixAL2 AppendixAColumnL2
open Paley.FreeProb.Row5PunctureAndRuleCombinatorics
  (vecNorm vecNorm_nonneg vecNorm_neg vecNorm_mulVec_le)
open Paley.FreeProb.AmalgamatedCentering Finset
open scoped Matrix

variable [DecidableEq K]
local notation "δ" => Real.sqrt (q : ℝ)
local notation "A₁" => algebraMap K (L 1)
local notation "M" => Matrix Kˣ Kˣ ℝ
local notation "nK" => (Fintype.card Kˣ : ℝ)
variable {x y z : Vertex K ι} {a c d : K}

def obs (c d : K) (n : ℕ) (t : Kˣ) : ℝ := (q : ℝ)⁻¹ * value t.val c d n

include hq in
theorem obs_trace (c d : K) (n : ℕ) :
    |(∑ t : Kˣ, obs c d n t) - (op K n).trace| ≤ 100 ^ n * 4 := by
  have h := abs_trace_conj_sub_le (gram_basis hq [] c d) (all_bound hq n)
  rw [← sum_npair_prepCol] at h
  simp only [pairing_eq hq, program, Matrix.transpose_one, Matrix.one_mulVec, List.length_nil,
    Nat.cast_zero, mul_zero, zero_add] at h
  exact h

include hq in
theorem obs_rough (c d : K) (n : ℕ) (t : Kˣ) : |obs c d n t| ≤ 100 ^ n := by
  have he := initial_norm t.val c d
  have hf : initial t.val c d ⬝ᵥ initial t.val c d ≤ (q : ℝ) :=
    (Real.sqrt_le_sqrt_iff (by positivity)).mp he
  rw [obs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (q : ℝ)⁻¹)]
  refine (mul_le_mul_of_nonneg_left ((rough hq _ _ _ _).trans
    (mul_le_mul_of_nonneg_left hf (by positivity))) (by positivity)).trans ?_
  rw [mul_comm (100 ^ n), inv_mul_cancel_left₀ (by positivity : (q : ℝ) ≠ 0)]

def bad (c d : K) := Finset.univ.filter fun t : Kˣ ↦ t.val ∈ ({1, c, d} : Finset K)

omit [Fact (ringChar K ≠ 2)] in
theorem bad_card (c d : K) : (bad c d).card ≤ 3 := by
  have he : (bad c d).card ≤ ({1, c, d} : Finset K).card :=
    card_le_card_of_injOn Units.val (fun _ ht ↦ (mem_filter.mp ht).2) Units.val_injective.injOn
  refine he.trans ?_
  grw [Finset.card_insert_le, Finset.card_insert_le]
  simp

include hq in
theorem obs_le (hp : ringChar K % 4 = 1) (h1 : away c) (h2 : away d) (hc : c ≠ d)
    {n : ℕ} (hn : 0 < n) (t : Kˣ) :
    |obs c d n t| ≤
      100 ^ n * (obs c d 2 t + 400040 / δ + if t ∈ bad c d then 10001 else 0) := by
  by_cases ht : t ∈ bad c d
  · rw [ite_eq_left ht]
    refine (obs_rough hq c d n t).trans ?_
    refine le_mul_of_one_le_right (by positivity) ?_
    linarith [(abs_le.mp (obs_rough hq c d 2 t)).1, show 0 ≤ 400040 / δ by positivity]
  rw [ite_eq_right ht, add_zero]
  simp only [bad, mem_filter, mem_univ, true_and, mem_insert, mem_singleton, not_or] at ht
  have he := pair_le hq hp ⟨t.ne_zero, ht.1⟩ h1 h2 ht.2.1 ht.2.2 hc hn
  rw [obs, obs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (q : ℝ)⁻¹)]
  refine (mul_le_mul_of_nonneg_left he (by positivity)).trans ?_
  rw [mul_left_comm, mul_add, show (q : ℝ)⁻¹ * (400040 * δ) = 400040 / δ by
    field_simp; rw [Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) q)]]

include hq in
theorem obs_sum (hp : ringChar K % 4 = 1) (h1 : away c) (h2 : away d) (hc : c ≠ d)
    {n : ℕ} (hn : 0 < n) :
    |(op K n).trace| ≤ 100 ^ n * (nK * (400040 / δ) + 70008) := by
  have he := (Finset.abs_sum_le_sum_abs _ Finset.univ).trans
    (Finset.sum_le_sum (fun t _ ↦ obs_le hq hp h1 h2 hc hn t))
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
    Finset.sum_const, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, nsmul_eq_mul] at he
  have h2' := (abs_le.mp (obs_trace hq c d 2)).2
  have ht := trace_two hq
  have h3 : ((bad c d).card : ℝ) ≤ 3 := by exact_mod_cast bad_card c d
  have h4 : |∑ t : Kˣ, obs c d n t| ≤ 100 ^ n * (nK * (400040 / δ) + 70004) :=
    he.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  have h5 := obs_trace hq c d n
  rw [abs_le] at h4 h5 ⊢
  constructor <;> linarith

end Third

end Vertex

end

end Paley.Arithmetic.MellinByConference.Curve.Convolution
