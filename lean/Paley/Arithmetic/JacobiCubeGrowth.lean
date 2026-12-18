/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.JacobiCubeOperator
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
Exponential weight bounds for the cubic ray and square-root bounds for the two endpoint terms.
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

local notation "δ" => Real.sqrt (q : ℝ)
local notation "A₁" => algebraMap K (L 1)
local notation "M" => Matrix Kˣ Kˣ ℝ
local notation "nK" => (Fintype.card Kˣ : ℝ)
variable {x y z : Vertex K ι} {a c d : K}

theorem weight_step (x : V) :
    ((step hq x).map weight).sum ≤ 70 * x.weight := by
  have eq (l : List (Vertex K ι)) : (l.map weight).sum =
      2 * ((l.map size).sum : ℤ) + (((l.map off).sum : ℤ) : ℝ) := by
    induction l with
    | nil => simp
    | cons y l ih =>
      simp only [List.map_cons, List.sum_cons, ih, Int.cast_add, weight_as y]
      ring
  rw [eq, size_step, off_step]
  push_cast
  linarith [x.weight_as, x.p_le_weight, (j hq x).p_le_weight, (ji hq x).p_le_weight,
    weight_j hq x, weight_ji hq x, (j hq (j hq x)).p_le_weight,
    (ji hq (ji hq x)).p_le_weight, weight_j hq (j hq x), weight_ji hq (ji hq x), x.weight_pos]

theorem weight_neighbor (x : V) (hy : y ∈ step hq x) : y.weight ≤ 70 * x.weight := by
  refine le_trans ?_ (weight_step hq x)
  refine List.single_le_sum ?_ _ (List.mem_map_of_mem (f := weight) hy)
  intro t ht
  obtain ⟨z, _, rfl⟩ := List.mem_map.mp ht
  exact z.weight_pos.le

include hq in
theorem ends_bound (x : V) : ‖ι (cubeEnds ι x.rep 1)‖ ≤ 26 * x.weight / δ := by
  have hb : 0 ≤ δ⁻¹ := by positivity
  have h1 : δ⁻¹ ^ 2 ≤ δ⁻¹ := pow_le_of_le_one hb (inv_le_one_of_one_le₀ (delta_one K))
    (by decide)
  have h2 : δ⁻¹ ^ 3 ≤ δ⁻¹ := pow_le_of_le_one hb (inv_le_one_of_one_le₀ (delta_one K))
    (by decide)
  rw [ends_trace hq, pow_one, map_add, map_add, map_add, map_add, map_add, div_eq_mul_inv]
  refine (norm_add_le _ _).trans (le_trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _))
    ((norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _))) ?_)
  simp only [map_mul, map_pow, norm_mul, norm_pow, half_norm]
  have he : (ji hq (ji hq x)).weight ≤ 9 * x.weight := by
    linarith [weight_ji hq x, weight_ji hq (ji hq x)]
  have hf : (j hq (j hq x)).weight ≤ 9 * x.weight := by
    linarith [weight_j hq x, weight_j hq (j hq x)]
  linarith [mul_le_mul_of_nonneg_left (((ji hq (ji hq x)).norm_near 1).trans he) hb,
    mul_le_mul_of_nonneg_left (((j hq (j hq x)).norm_far_le 1).trans hf) hb,
    mul_le_mul h1 (((ji hq x).norm_near 1).trans (weight_ji hq x)) (norm_nonneg _) hb,
    mul_le_mul h1 (((j hq x).norm_far_le 1).trans (weight_j hq x)) (norm_nonneg _) hb,
    mul_le_mul h2 (x.norm_near 1) (norm_nonneg _) hb,
    mul_le_mul h2 (x.norm_far_le 1) (norm_nonneg _) hb]

end Third

end Vertex

end

end Paley.Arithmetic.MellinByConference.Curve.Convolution
