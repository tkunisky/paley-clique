/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.MellinConferencePropagation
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
Estimate the pairing of a seed with the result of the word between a preparation and its adjoint.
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

def initial (t a c : K) (s : Kˣ) := signs [t, a, c] s.val

omit [Fact (ringChar K ≠ 2)] in
theorem initial_norm (t a c : K) : vecNorm (initial t a c) ≤ δ := by
  refine uniform_error (Real.sqrt_nonneg _) (fun s ↦ ?_)
  rw [div_self (by positivity)]
  exact abs_signs _ _

theorem Seed.initial {t a c : K} (h : x.Seed t a c) :
    x.vector = Vertex.initial t a c := by
  funext s
  simp only [vector, sample, h.val 1 one_ne_zero, characterProduct,
    Vertex.initial, signs, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    ← map_sub, map_mul, map_one, map_base_chi, Complex.re_ofReal_mul, Complex.one_re]

theorem pairing (v : V) (hv : 2 ≤ v.size) (t a c : K) (g : Kˣ → ℝ) :
    |initial t a c ⬝ᵥ g| ≤ 8 * δ * v.loss g := by
  let f := initial t a c
  have hb : |f ⬝ᵥ v.vector| ≤ 8 * v.weight * δ := terminal v hv t a c
  have hc : |f ⬝ᵥ (g - v.vector)| ≤ δ * vecNorm (g - v.vector) :=
    (Quartet.abs_dotProduct_le_sqrt f _).trans
      (mul_le_mul_of_nonneg_right (initial_norm t a c) (vecNorm_nonneg _))
  rw [dotProduct_sub] at hc
  change |f ⬝ᵥ g| ≤ _
  have ha := abs_add_le (f ⬝ᵥ g - f ⬝ᵥ v.vector) (f ⬝ᵥ v.vector)
  rw [sub_add_cancel] at ha
  refine (ha.trans (add_le_add hc hb)).trans ?_
  unfold loss
  nlinarith [mul_nonneg (Real.sqrt_nonneg (q : ℝ)) (vecNorm_nonneg (g - v.vector))]

variable {hq : Fintype.card K % 4 = 1} {l : List (Op K)} {w : OpenPath} {t a c : K}

theorem Column.bound (h : Column hq ι l w t a c) :
    |initial t a c ⬝ᵥ ((program l)ᵀ *ᵥ (word hq w *ᵥ (program l *ᵥ initial t a c)))| ≤
      40 * 32 ^ (2 * l.length + wordComplexity w) * δ := by
  obtain ⟨x, y, z, v, hs, h₁, h₂, h₃, hr⟩ := h
  have he := h₃.loss (word hq w *ᵥ (program l *ᵥ x.vector))
  rw [backwards_length, program_adjoint hq] at he
  have hd := he.trans (mul_le_mul_of_nonneg_left
    ((h₂.loss _).trans (mul_le_mul_of_nonneg_left (h₁.loss _) (by positivity))) (by positivity))
  rw [loss_self, weight_eq, hs.size, hs.cost, hs.initial] at hd
  refine (pairing v hr t a c _).trans ((mul_le_mul_of_nonneg_left hd (by positivity)).trans ?_)
  rw [show 2 * l.length + wordComplexity w = l.length + (wordComplexity w + l.length) by omega,
    pow_add, pow_add]
  push_cast
  exact le_of_eq (by ring)

def basis (l : List (Op K)) (a c : K) : M :=
  program l * (rootMatrix a * (rootMatrix c * confTorusOp K))

section Basis

omit [Fact (ringChar K ≠ 2)]

variable (hq : Fintype.card K % 4 = 1)
include hq

theorem gram_basis (l : List (Op K)) (a c : K) :
    GramDefect (basis l a c) (2 * l.length + 4) := by
  rw [show (4 : ℝ) = 1 + (1 + 2) by norm_num]
  exact (gram_program hq l).mul ((gram_root_any a).mul
    ((gram_root_any c).mul (gramDefect_confTorusOp hq)))

theorem basis_column (l : List (Op K)) (a c : K) (y : Kˣ) :
    prepCol (basis l a c) y =
      (Real.sqrt (Fintype.card Kˣ : ℝ) * δ⁻¹) • (program l *ᵥ initial y.val a c) := by
  funext i
  rw [prepCol, basis, Matrix.mul_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
    Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j _ ↦ ?_)
  simp only [rootMatrix, Matrix.diagonal_mul, AppendixASheaf.confTorusOp_apply hq,
    initial, signs, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, chi]
  ring

theorem pairing_eq (l : List (Op K)) (a c : K) (y : Kˣ) (A : M) :
    npair (prepCol (basis l a c) y) (A *ᵥ prepCol (basis l a c) y) =
      (q : ℝ)⁻¹ * (initial y.val a c ⬝ᵥ
        ((program l)ᵀ *ᵥ (A *ᵥ (program l *ᵥ initial y.val a c)))) := by
  rw [basis_column hq, Matrix.mulVec_smul]
  unfold npair
  rw [← dotProduct, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    Matrix.dotProduct_mulVec (initial y.val a c), ← Matrix.mulVec_transpose,
    Matrix.transpose_transpose]
  have h₁ := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) (Fintype.card Kˣ))
  have h₂ := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) q)
  field_simp
  rw [h₁, h₂]
  ring

end Basis

theorem Column.diagonal {y : Kˣ} (h : Column hq ι l w y.val a c) :
    |npair (prepCol (basis l a c) y) (word hq w *ᵥ prepCol (basis l a c) y)| ≤
      40 * 32 ^ (2 * l.length + wordComplexity w) / δ := by
  rw [pairing_eq hq, abs_mul, abs_of_pos (by positivity : 0 < (q : ℝ)⁻¹)]
  refine (mul_le_mul_of_nonneg_left h.bound (by positivity)).trans (le_of_eq ?_)
  have h₂ := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) q)
  field_simp
  rw [h₂]

end Vertex

end

end Paley.Arithmetic.MellinByConference.Curve.Convolution
