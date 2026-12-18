/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.JacobiCubeWalkError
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
Average over the common comparison columns for a fixed preparation budget.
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

open MellinConstituents

namespace Third

open MellinBlocks AppendixAAdmissible AppendixAMellinStep AppendixAL2 AppendixAColumnL2
open Radial (Token Script project mark amplification extent)
open Paley.FreeProb.Row5PunctureAndRuleCombinatorics
  (vecNorm vecNorm_nonneg vecNorm_neg vecNorm_mulVec_le)
open scoped Matrix

variable [DecidableEq K]
local notation "δ" => Real.sqrt (q : ℝ)
local notation "M" => Matrix Kˣ Kˣ ℝ
local notation "nK" => (Fintype.card Kˣ : ℝ)
variable {x y z : Vertex K ι} {w : Script}

variable {hq : Fintype.card K % 4 = 1} {hp : ringChar K % 4 = 1}
variable {l : List (Op K)} {t a c : K} {N : ℕ}

theorem program_loss (h : Sequence hq x l y) (v : Kˣ → ℝ) :
    y.loss (program l *ᵥ v) ≤ 100 ^ l.length * x.loss v :=
  (h.loss v).trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by norm_num) (by norm_num) _) (x.loss_pos v).le)

theorem Column.bound (h : Column hq hp ι l w t a c) :
    |Vertex.initial t a c ⬝ᵥ ((program l)ᵀ *ᵥ
      (product hq w *ᵥ (program l *ᵥ Vertex.initial t a c)))| ≤
      40 * 100 ^ (2 * l.length + extent w) * δ := by
  obtain ⟨x, y, z, v, hs, h₁, h₂, h₃, hr⟩ := h
  have he := program_loss h₃ (product hq w *ᵥ (program l *ᵥ x.vector))
  rw [backwards_length, program_adjoint hq] at he
  have hd := he.trans (mul_le_mul_of_nonneg_left
    ((h₂.loss _).trans (mul_le_mul_of_nonneg_left (program_loss h₁ _) (by positivity)))
    (by positivity))
  rw [loss_self, weight_eq, hs.size, hs.cost, hs.initial] at hd
  refine (pairing v hr t a c _).trans ((mul_le_mul_of_nonneg_left hd (by positivity)).trans ?_)
  rw [show 2 * l.length + extent w = l.length + (extent w + l.length) by omega,
    pow_add, pow_add]
  push_cast
  exact le_of_eq (by ring)

theorem Column.diagonal {y : Kˣ} (h : Column hq hp ι l w y.val a c) :
    |npair (prepCol (basis l a c) y) (product hq w *ᵥ prepCol (basis l a c) y)| ≤
      40 * 100 ^ (2 * l.length + extent w) / δ := by
  rw [pairing_eq hq, abs_mul, abs_of_pos (by positivity : 0 < (q : ℝ)⁻¹)]
  refine (mul_le_mul_of_nonneg_left h.bound (by positivity)).trans (le_of_eq ?_)
  have h₂ := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) q)
  field_simp
  rw [h₂]

theorem Comparison.average (d : Comparison hq hp ι w N) :
    |(eval hq w.reverse).trace / nK| ≤
      ((12 * (N : ℝ) + 3) * 100 ^ extent w / nK +
      40 * 100 ^ (4 * N + extent w) / δ) +
      100 ^ extent w * (4 * (N : ℝ) + 4) / nK := by
  let bad := Finset.univ.filter fun t : Kˣ ↦ t.val ∈ d.excluded
  have hb : (bad.card : ℝ) ≤ 12 * (N : ℝ) + 3 := by
    have he : bad.card ≤ d.excluded.card :=
      Finset.card_le_card_of_injOn Units.val (fun t ht ↦ (Finset.mem_filter.mp ht).2)
        Units.val_injective.injOn
    exact_mod_cast he.trans d.small
  have hl : (d.u.length : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast d.length
  let f := prepCol (basis d.u d.a d.c)
  have hm := abs_trace_div_le_of_columns (product_norm hq w) (gram_basis hq d.u d.a d.c)
    bad f (fun t ↦ product hq w *ᵥ f t) (le_refl 0) (le_refl 0)
    (show 0 ≤ 40 * 100 ^ (2 * d.u.length + extent w) / δ by positivity)
    (by simp [f, torusL2, torusL2Sq]) (by simp [f, torusL2, torusL2Sq])
    (fun y hy ↦ (d.columns y.val y.ne_zero
      (fun he ↦ hy (Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩))).diagonal)
  rw [product_trace, mul_zero, mul_zero, add_zero, zero_add] at hm
  refine hm.trans (add_le_add (add_le_add ?_ ?_) ?_)
  · gcongr
  · have := d.length
    gcongr 40 * 100 ^ ?_ / δ <;> first | omega | norm_num
  · gcongr 100 ^ extent w * (?_ + 4) / nK
    linarith

def budget (N L' : ℕ) : ℝ :=
  (32 * (N : ℝ) + 14) * 100 ^ L' + 40 * 100 ^ (4 * N + L')

theorem Comparison.estimate (d : Comparison hq hp ι w N) :
    |(eval hq w.reverse).trace / nK| * δ ≤ budget N (extent w) := by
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

end Third

end Vertex

end

end Paley.Arithmetic.MellinByConference.Curve.Convolution
