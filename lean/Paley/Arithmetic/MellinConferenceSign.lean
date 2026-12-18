/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.MellinConferencePointErrors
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
The additive transform carries a minus sign. Its two missing terms are uniformly small.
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

include hq in
theorem map_H (x : V) (t : Kˣ) :
    (ι (H β (values x.rep 1) (A₁ t.val))).re =
      -δ⁻¹ * (chi ℝ t.val * sample ι x.rep 0) + (-confTorusOp K *ᵥ x.vector) t := by
  let f := fun s : L 1 ↦ chi E (A₁ t.val - s) * values x.rep 1 s
  have he : ∑ s, f s = f 0 + ∑ s : Kˣ, f (A₁ s.val) := by
    rw [← base_nonzero, Finset.add_sum_erase _ _ (Finset.mem_univ 0)]
  have hw (s : K) : (ι (f (A₁ s))).re = chi ℝ (t.val - s) * sample ι x.rep s := by
    unfold f
    rw [← map_sub, map_mul, map_base_chi, Complex.re_ofReal_mul]; rfl
  have hz := hw 0
  rw [map_zero, sub_zero] at hz
  change (ι (-β * ∑ s, f s)).re = _
  rw [he, map_mul, map_neg, map_halfTwist, ← Complex.ofReal_inv, ← Complex.ofReal_neg,
    Complex.re_ofReal_mul, map_add, Complex.add_re, hz, map_sum, Complex.re_sum, mul_add]
  congr 1
  rw [Matrix.neg_mulVec, Pi.neg_apply, Matrix.mulVec, dotProduct, ← Finset.sum_neg_distrib,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [hw, AppendixASheaf.confTorusOp_apply hq]
  simp only [vector, chi]
  ring

theorem conf_error (x : V) :
    vecNorm (-confTorusOp K *ᵥ x.vector - (conf hq x).vector) ≤ 2 * x.weight := by
  refine uniform_error (mul_nonneg (by norm_num) x.weight_pos.le) fun t ↦ ?_
  have he := congrFun ((pair hq x).forward 1 one_ne_zero) (A₁ t.val)
  rw [pow_one, Pi.add_apply] at he
  have hf := map_H hq x t
  rw [he, map_add, Complex.add_re, map_mul, map_halfTwist, ← Complex.ofReal_inv,
    Complex.re_ofReal_mul] at hf
  have hs : |sample ι x.rep 0| ≤ x.weight := (abs_sample x.pure _).trans x.rank_le_weight
  have ht : |(ι (tr (atInfinity x.rep.kummerTwist) 1)).re| ≤ x.weight := by
    refine (Complex.abs_re_le_norm _).trans ((norm_far x.pure.twist _).trans ?_)
    rw [rk_twist]
    exact x.rank_le_weight
  have eq : (-confTorusOp K *ᵥ x.vector) t - (conf hq x).vector t =
      δ⁻¹ * ((ι (tr (atInfinity x.rep.kummerTwist) 1)).re +
        chi ℝ t.val * sample ι x.rep 0) := by
    unfold vector sample at *
    linarith
  rw [Pi.sub_apply, eq, abs_mul, abs_of_nonneg (by positivity : 0 ≤ δ⁻¹), div_eq_inv_mul]
  refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans ?_) (by positivity)
  rw [two_mul, abs_mul]
  exact add_le_add ht ((mul_le_of_le_one_left (abs_nonneg _) (abs_chi _)).trans hs)

/-- The change of sign on conference letters is recorded separately at the word level. -/
def detMatrix (K : Type) [Field K] [Fintype K] [DecidableEq K] : DetLetter → Matrix Kˣ Kˣ ℝ
  | .confStep => -confTorusOp K
  | .mask a b => maskMat K a b
  | .perm π => permTorusMat K π

omit [Fact (ringChar K ≠ 2)] in
theorem gram_neg {A : M} {c : ℝ} (h : GramDefect A c) : GramDefect (-A) c := by
  refine ⟨⟨zero_le_one, fun v ↦ ?_⟩, ?_⟩
  · rw [Matrix.neg_mulVec, neg_dotProduct, dotProduct_neg, neg_neg]
    exact h.1.2 v
  obtain ⟨D, hd, ht⟩ := h.2
  exact ⟨D, by rw [Matrix.transpose_neg, neg_mul_neg, hd], ht⟩

omit [Fact (ringChar K ≠ 2)] in
include hq in
theorem gram_det (d : DetLetter) : GramDefect (detMatrix K d) 2 := by
  cases d with
  | confStep => exact gram_neg (gramDefect_confTorusOp hq)
  | mask a b => exact (gramDefect_maskMat a b).mono (by norm_num)
  | perm π => exact gramDefect_permTorusMat π

theorem loss_general {A : M} (ha : Quartet.matOpNormLe A 1)
    (he : vecNorm (A *ᵥ x.vector - y.vector) ≤ 2 * x.weight)
    (hw : y.weight ≤ 3 * x.weight) (v : Kˣ → ℝ) :
    y.loss (A *ᵥ v) ≤ 32 * x.loss v := by
  have ht := loss_step ha x v y.vector
  unfold loss
  linarith [vecNorm_nonneg (v - x.vector), x.weight_pos]

theorem Stable.loss_det (h : x.Stable) (d : DetLetter) (v : Kˣ → ℝ) :
    (move hq x d).loss (detMatrix K d *ᵥ v) ≤ 32 * x.loss v := by
  refine loss_general (gram_det hq d).1 ?_ ?_ v
  · cases d with
    | mask a b => exact h.toggle_error hq a b
    | perm π => exact h.perm_error hq π
    | confStep => exact conf_error hq x
  cases d with
  | confStep => exact weight_conf hq _
  | mask a b => rw [move, h.weight_toggle hq]; linarith [x.weight_pos]
  | perm π => rw [move, (h.rename hq _).2]; linarith [x.weight_pos]

end Vertex

end

end Paley.Arithmetic.MellinByConference.Curve.Convolution
