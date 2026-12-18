/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.MellinConferenceErrors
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
Each diagonal or permutation comparison can lose at most one point on the torus.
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

def rootMatrix (a : K) : M := Matrix.diagonal fun t ↦ chi ℝ (t.val - a)

omit [Fact (ringChar K ≠ 2)] in
theorem gram_root (a : K) (ha : a ≠ 0) : GramDefect (rootMatrix a) 1 := by
  let f (t : Kˣ) := chi ℝ (t.val - a)
  refine ⟨Quartet.matOpNormLe_diagonal zero_le_one (fun _ ↦ abs_chi _),
    Matrix.diagonal (fun t ↦ 1 - f t ^ 2), ?_, ?_⟩
  · change Matrix.diagonal f * (Matrix.diagonal f)ᵀ = _
    rw [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one,
      Matrix.diagonal_sub]
    congr 1
    funext t
    ring
  have hf {t : Kˣ} (ht : t ≠ Units.mk0 a ha) : 1 - f t ^ 2 = 0 := by
    have ht' : t.val ≠ a := fun e ↦ ht (Units.ext e)
    unfold f
    rw [chi_sq (sub_ne_zero.mpr ht'), sub_self]
  have hs : 1 - f (Units.mk0 a ha) ^ 2 = 1 := by simp [f]
  have hd (t : Kˣ) : 0 ≤ 1 - f t ^ 2 := by
    by_cases ht : t = Units.mk0 a ha
    · rw [ht, hs]; exact zero_le_one
    exact (hf ht).symm.le
  refine (TraceDefect.diagonal hd).mono ?_
  rw [Finset.sum_eq_single (Units.mk0 a ha) (fun t _ ht ↦ hf ht) (by simp), hs]

theorem Paint.error {a : K} (h : x.Paint a y) (ha : away a) :
    vecNorm (rootMatrix a *ᵥ x.vector - y.vector) ≤ x.weight := by
  refine point_error x.weight_pos.le (Units.mk0 a ha.1) ?_ ?_
  · intro t ht
    have hh : t.val ≠ a := fun e ↦ ht (Units.ext e)
    rw [Pi.sub_apply, rootMatrix, Matrix.mulVec_diagonal, vector, vector]
    unfold sample
    rw [show values y.rep = _ from h]
    exact sub_eq_zero.mpr (sample_twist a t.val hh).symm
  rw [Pi.sub_apply, rootMatrix, Matrix.mulVec_diagonal, Units.val_mk0, sub_self, chi_zero,
    zero_mul, zero_sub, abs_neg]
  refine (abs_sample y.pure _).trans ?_
  have hs := congrArg (fun z : ℤ ↦ (z : ℝ)) h.size
  simpa only [Vertex.size, Int.cast_natCast] using hs.le.trans x.size_le_weight

omit [DecidableEq K] in
theorem Stable.sample_mirror (h : x.Stable) (t : K) :
    sample ι x.mirror.rep t = sample ι x.rep (1 - t) := by
  rw [sample, sample, h.val_mirror, map_sub, map_one]

theorem Stable.toggle_sample (h : x.Stable) (a b : Bool) {t : Kˣ} (ht : t ≠ 1) :
    (x.toggle a b).vector t = maskVal K a b t * x.vector t := by
  let y := if a then x.twist else x
  have he : sample ι y.rep t.val =
      (if a then (quadraticChar K t.val : ℝ) else 1) * x.vector t := by
    cases a
    · simp [y, vector]
    exact sample_zero_mask x t.ne_zero
  have hy : y.Stable := by
    cases a
    · exact h
    exact h.twist
  cases b
  · simp only [maskVal, Bool.false_eq_true, ite_false, mul_one]
    exact he
  have ht' : 1 - t.val ≠ 0 := sub_ne_zero.mpr fun e ↦ ht (Units.ext e.symm)
  change sample ι y.mirror.twist.mirror.rep t.val = _
  rw [hy.mirror.twist.sample_mirror, sample_zero_mask _ ht', hy.sample_mirror,
    sub_sub_cancel, he, maskVal, ite_eq_left rfl]
  rw [chi, mul_left_comm, mul_assoc]

include hq in
theorem Stable.toggle_error (h : x.Stable) (a b : Bool) :
    vecNorm (maskMat K a b *ᵥ x.vector - (x.toggle a b).vector) ≤ 2 * x.weight := by
  refine point_error (mul_nonneg (by norm_num) x.weight_pos.le) 1 ?_ ?_
  · intro t ht
    rw [Pi.sub_apply, maskMat, Matrix.mulVec_diagonal, h.toggle_sample a b ht, sub_self]
  rw [Pi.sub_apply, maskMat, Matrix.mulVec_diagonal]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, two_mul]
  refine add_le_add ((mul_le_of_le_one_left (abs_nonneg _) (abs_maskVal_le_one _ _ _)).trans
    (x.abs_vector _)) ?_
  rw [← h.weight_toggle hq a b]
  exact abs_vector _ _

open AppendixAS3

omit [DecidableEq K] in
theorem Stable.rename_sample (h : x.Stable) (l : List Bool) {t : K} (ht : away t) :
    ∃ s, away s ∧ Spectral.pgl2Act (Quartet.permPGL (decode l)) (some s) = some t ∧
      sample ι (x.rename l).rep t = sample ι x.rep s := by
  classical
  induction l generalizing x with
  | nil => exact ⟨_, ht, pgl2Act_permPGL_one _, rfl⟩
  | cons a l ih =>
    cases a
    · obtain ⟨s, hs, he, hv⟩ := ih h.mirror
      refine ⟨_, away_sub hs, ?_, hv.trans (h.sample_mirror _)⟩
      rw [decode, pgl2Act_permPGL_mul, pgl2Act_permPGL_permRr, sub_sub_cancel, he]
    obtain ⟨s, hs, he, hv⟩ := ih h.rev
    refine ⟨_, away_inv hs, ?_, hv.trans ?_⟩
    · rw [decode, pgl2Act_permPGL_mul, pgl2Act_permPGL_permRj (inv_ne_zero hs.1), inv_inv, he]
    rw [sample, sample, rev_val _ _ ((map_ne_zero (A₁)).mpr hs.1), map_inv₀]

omit [Fact (ringChar K ≠ 2)] in
theorem perm_hit (π : Perm₃) (f : Kˣ → ℝ) {s t : Kˣ}
    (he : Spectral.pgl2Act (Quartet.permPGL π) (some s.val) = some t.val) :
    (permTorusMat K π *ᵥ f) t = f s := by
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single s]
  · simp [permTorusMat, he]
  · intro u _ hu
    have hn : Spectral.pgl2Act (Quartet.permPGL π) (some u.val) ≠ some t.val := by
      intro h
      have e := ((pgl2Act_permPGL_inv_iff π _ _).mpr h).symm.trans
        ((pgl2Act_permPGL_inv_iff π _ _).mpr he)
      exact hu (Units.ext (Option.some.inj e))
    simp [permTorusMat, hn]
  simp

include hq in
theorem Stable.perm_error (h : x.Stable) (π : Perm₃) :
    vecNorm (permTorusMat K π *ᵥ x.vector - (x.rename (code π)).vector) ≤ 2 * x.weight := by
  refine point_error (mul_nonneg (by norm_num) x.weight_pos.le) 1 ?_ ?_
  · intro t ht
    have ht' : away t.val := ⟨t.ne_zero, fun e ↦ ht (Units.ext e)⟩
    obtain ⟨s, hs, he, hv⟩ := h.rename_sample (code π) ht'
    rw [(code_spec π).2] at he
    rw [Pi.sub_apply, perm_hit π _ (s := Units.mk0 s hs.1) he, vector, vector, hv,
      Units.val_mk0, sub_self]
  rw [Pi.sub_apply, two_mul]
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · by_cases he : ∃ s : Kˣ, Spectral.pgl2Act (Quartet.permPGL π) (some s.val) =
        some (1 : Kˣ).val
    · obtain ⟨s, hs⟩ := he
      rw [perm_hit π _ hs]
      exact x.abs_vector _
    push Not at he
    have hz : (permTorusMat K π *ᵥ x.vector) 1 = 0 := by
      rw [Matrix.mulVec, dotProduct]
      exact Finset.sum_eq_zero fun s _ ↦ by simp only [permTorusMat_apply, ite_eq_right (he s),
        zero_mul]
    rw [hz, abs_zero]
    exact x.weight_pos.le
  rw [← (h.rename hq (code π)).2]
  exact abs_vector _ _

end Vertex

end

end Paley.Arithmetic.MellinByConference.Curve.Convolution
