/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.MellinConferenceDiagonal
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
Average the diagonal bounds and treat the small fields by the operator norm.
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
variable (hq : Fintype.card K % 4 = 1)

open MellinBlocks
open AppendixAAdmissible AppendixACofactor AppendixAPermTransport StabilizerStripping

local notation "δ" => Real.sqrt (q : ℝ)
local notation "A₁" => algebraMap K (L 1)

open AppendixAAdmissible AppendixAMellinStep AppendixAL2 AppendixAColumnL2
open Paley.FreeProb.Row5PunctureAndRuleCombinatorics
  (vecNorm vecNorm_nonneg vecNorm_neg vecNorm_mulVec_le)
open scoped Matrix

variable [DecidableEq K]
local notation "β" => (halfTwist K 2 ι : E)
local notation "M" => Matrix Kˣ Kˣ ℝ
variable {x y : Vertex K ι}

local notation "nK" => (Fintype.card Kˣ : ℝ)

variable {hq : Fintype.card K % 4 = 1} {w : OpenPath}

theorem Comparison.average (d : Comparison hq ι w) :
    |openPathNormTrace K hq w.reverse| ≤
      ((12 * (allowance w : ℝ) + 3) * 2 ^ wordComplexity w / nK +
      40 * 32 ^ (4 * allowance w + wordComplexity w) / δ) +
      2 ^ wordComplexity w * (4 * (allowance w : ℝ) + 4) / nK := by
  let bad := Finset.univ.filter fun t : Kˣ ↦ t.val ∈ d.excluded
  have hb : (bad.card : ℝ) ≤ 12 * (allowance w : ℝ) + 3 := by
    have he : bad.card ≤ d.excluded.card :=
      Finset.card_le_card_of_injOn Units.val (fun t ht ↦ (Finset.mem_filter.mp ht).2)
        Units.val_injective.injOn
    exact_mod_cast he.trans d.small
  have hl : (d.u.length : ℝ) ≤ 2 * (allowance w : ℝ) := by exact_mod_cast d.length
  let f := prepCol (basis d.u d.a d.c)
  have hm := abs_trace_div_le_of_columns (word_norm hq w) (gram_basis hq d.u d.a d.c)
    bad f (fun t ↦ word hq w *ᵥ f t) (le_refl 0) (le_refl 0)
    (show 0 ≤ 40 * 32 ^ (2 * d.u.length + wordComplexity w) / δ by positivity)
    (by simp [f, torusL2, torusL2Sq]) (by simp [f, torusL2, torusL2Sq])
    (fun y hy ↦ (d.columns y.val y.ne_zero
      (fun he ↦ hy (Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩))).diagonal)
  rw [word_trace, mul_zero, mul_zero, add_zero, zero_add] at hm
  refine hm.trans (add_le_add (add_le_add ?_ ?_) ?_)
  · gcongr
  · have := d.length
    gcongr 40 * 32 ^ ?_ / δ <;> first | omega | norm_num
  · gcongr 2 ^ wordComplexity w * (?_ + 4) / nK
    linarith

omit [Fact (ringChar K ≠ 2)] [DecidableEq K] in
theorem sqrt_le_card : δ ≤ (q : ℝ) := by
  have he : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (Fintype.one_lt_card (α := K)).le
  nlinarith [Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) q)]

omit [Fact (ringChar K ≠ 2)] in
theorem sqrt_units : δ ≤ 2 * nK := by
  refine sqrt_le_card.trans ?_
  have ht : (2 : ℝ) ≤ (q : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt (Fintype.one_lt_card (α := K))
  rw [Fintype.card_units, Nat.cast_sub Fintype.one_lt_card.le, Nat.cast_one]
  linarith

def budget (N L' : ℕ) : ℝ :=
  (32 * (N : ℝ) + 14) * 2 ^ L' + 40 * 32 ^ (4 * N + L')

theorem Comparison.estimate (d : Comparison hq ι w) :
    |openPathNormTrace K hq w.reverse| * δ ≤ budget (allowance w) (wordComplexity w) := by
  have hr (a : ℝ) (ha : 0 ≤ a) : a / nK * δ ≤ 2 * a := by
    refine (mul_le_mul_of_nonneg_left sqrt_units (by positivity : 0 ≤ a / nK)).trans ?_
    field_simp
    exact le_rfl
  refine (mul_le_mul_of_nonneg_right d.average (Real.sqrt_nonneg _)).trans ?_
  rw [add_mul, add_mul, div_mul_cancel₀ _ (by positivity : δ ≠ 0)]
  refine (add_le_add (add_le_add (hr _ (by positivity)) (le_refl _))
    (hr _ (by positivity))).trans ?_
  unfold budget
  exact le_of_eq (by ring)

omit [Fact (ringChar K ≠ 2)] in
theorem small_field (hq : Fintype.card K % 4 = 1) {N : ℕ} (hs : q < 12 * N + 4) (w : OpenPath) :
    |openPathNormTrace K hq w.reverse| * δ ≤ budget N (wordComplexity w) := by
  have h := (abs_openPathNormTrace_le hq (abs_torusVertexV_le_two hq)
    (MellinMultConv.norm_mellinSignedSum_le_two hq) w.reverse).trans
      (openPathNormBound_le_two_pow_complexity _)
  rw [wordComplexity_reverse] at h
  have hr : (q : ℝ) < 12 * (N : ℝ) + 4 := by exact_mod_cast hs
  have hd : δ ≤ 32 * (N : ℝ) + 14 := sqrt_le_card.trans (by linarith)
  unfold budget
  rw [mul_comm]
  exact (mul_le_mul hd h (abs_nonneg _) (by positivity)).trans (le_add_of_nonneg_right
    (by positivity))

theorem estimateAll (hq : Fintype.card K % 4 = 1) (ha : AdmissibleChronological w) :
    |openPathNormTrace K hq w.reverse| * δ ≤ budget (allowance w) (wordComplexity w) := by
  obtain hs | hs := lt_or_ge q (12 * allowance w + 4)
  · exact small_field hq hs w
  obtain ⟨ι⟩ := PadicAlgCl.nonempty_ringHom_complex 2
  obtain ⟨h⟩ := comparisonAll hq ι ha hs
  exact h.estimate

theorem estimate (hq : Fintype.card K % 4 = 1) (_hw : Only w) (ha : AdmissibleChronological w) :
    |openPathNormTrace K hq w.reverse| * δ ≤ budget (allowance w) (wordComplexity w) := by
  exact estimateAll hq ha

theorem budget_le (n d : ℕ) :
    budget n d ≤ 41 * 32 ^ (4 * n + d + 1) := by
  have hs : (n : ℝ) + 1 ≤ 32 ^ n := by
    have h : n + 1 ≤ 32 ^ n :=
      (Nat.lt_two_pow_self (n := n)).trans_le (Nat.pow_le_pow_left (by decide) n)
    exact_mod_cast h
  have h₁ : (32 * (n : ℝ) + 14) * 2 ^ d ≤ (32 : ℝ) ^ (4 * n + d + 1) := by
    calc
      (32 * (n : ℝ) + 14) * 2 ^ d ≤ (32 ^ n * 32) * 32 ^ d :=
        mul_le_mul (by linarith) (pow_le_pow_left₀ (by norm_num) (by norm_num) _)
          (by positivity) (by positivity)
      _ = 32 ^ (n + 1 + d) := by rw [pow_add _ (n+1), pow_succ]
      _ ≤ 32 ^ (4 * n + d + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  have h₂ : (32 : ℝ) ^ (4 * n + d) ≤ 32 ^ (4 * n + d + 1) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  unfold budget
  linarith

theorem budget_word (w : OpenPath) :
    budget (allowance w) (wordComplexity w) ≤
      41 * 32 ^ 7201 * (32 ^ 1601) ^ wordComplexity w := by
  refine (budget_le _ _).trans (le_of_eq ?_)
  rw [mul_assoc, ← pow_mul, ← pow_add]
  congr 2
  unfold allowance
  omega

end Vertex

end

end Paley.Arithmetic.MellinByConference.Curve.Convolution
