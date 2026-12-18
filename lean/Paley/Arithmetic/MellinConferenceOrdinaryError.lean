/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.MellinConferenceSign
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
public import Paley.Arithmetic.MellinConferenceFullWalk

/-!
The signed ordinary matrix agrees with the Legendre ray away from one point.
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

open Polynomial.Chebyshev

local notation "S" => StableVertex K ι
variable {s : StableVertex K ι}

def uleg (n : ℕ) (t : Kˣ) : ℝ := (U ℝ n).eval (-(torusVertexV K t / 2))

variable (K) in
def ordMatrix (d : ℕ) : M := Matrix.diagonal (uleg (d - 1))

omit [Fact (ringChar K ≠ 2)] in
theorem ordinary_sign (d : ℕ) : ordMatrix K d = ordinaryOp K d ∨
    ordMatrix K d = -ordinaryOp K d := by
  rcases Int.even_or_odd ((d - 1 : ℕ) : ℤ) with hd|hd
  · left
    simp [ordMatrix, ordinaryOp, uleg, U_eval_neg, Int.negOnePow_even _ hd]
  right
  rw [ordinaryOp, Matrix.diagonal_neg]
  simp [ordMatrix, uleg, U_eval_neg, Int.negOnePow_odd _ hd]

include hq in
theorem abs_uleg (n : ℕ) (t : Kˣ) : |uleg n t| ≤ n + 1 := by
  rw [uleg, U_eval_neg, AppendixASheaf.torusVertexV_eq_legendreV hq]
  rcases Int.even_or_odd (n : ℤ) with h|h
  · simpa [Int.negOnePow_even _ h] using AppendixAS3.abs_chebyshev_torus_le n t
  simpa [Int.negOnePow_odd _ h] using AppendixAS3.abs_chebyshev_torus_le n t

include hq in
theorem map_legendre (ι : E →+* ℂ) (t : Kˣ) :
    ι (legTrace ι 1 (A₁ t.val)) = ((-torusVertexV K t : ℝ) : ℂ) := by
  have he : ι (cubicSum (L 1) (A₁ t.val)) =
      (↑(∑ s : K, chi ℝ (s * (s - 1) * (s - t.val))) : ℂ) := by
    rw [cubicSum, map_sum, Complex.ofReal_sum]
    symm
    refine Fintype.sum_equiv (degreeOneEquiv K).toEquiv _ _ fun s ↦ ?_
    change (chi ℝ (s * (s - 1) * (s - t.val)) : ℂ) =
      ι (chi E (A₁ s * (A₁ s - 1) * (A₁ s - A₁ t.val)))
    rw [← map_base_chi ι, map_mul, map_mul, map_sub, map_sub, map_one]
  rw [legTrace, pow_one, map_mul, he, map_neg, map_halfTwist,
    AppendixASheaf.torusVertexV_eq_legendreV hq, legendreV]
  rw [Complex.ofReal_neg, Complex.ofReal_div, div_eq_mul_inv]
  unfold chi
  ring

theorem oray_vector (hs : otip hq s) {t : Kˣ} (ht : t ≠ 1) (n : ℕ) :
    (oray hq s n).val.vector t = uleg n t * s.val.vector t := by
  have h1 : A₁ t.val ≠ 1 := fun h ↦ ht (Units.ext ((A₁).injective (h.trans (map_one _).symm)))
  have ha (u : S) := ostep_trace hq u one_ne_zero ((map_ne_zero (A₁)).mpr t.ne_zero) h1
  induction n using Nat.twoStepInduction with
  | zero => simp [oray_zero, uleg]
  | one =>
    have he := ha s
    rw [ostart hq hs, List.map_singleton, List.sum_singleton] at he
    simp only [vector, sample, he, map_mul, map_legendre hq, Complex.re_ofReal_mul, uleg,
      Nat.cast_one, U_one, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X]
    ring
  | more n h h' =>
    have he := ha (oray hq s (n + 1))
    rw [((oinside hq s n).map _).sum_eq, List.map_cons, List.map_singleton,
      List.sum_cons, List.sum_singleton] at he
    have hm := congrArg (fun z ↦ (ι z).re) he
    rw [map_add, Complex.add_re, map_mul, map_legendre hq, Complex.re_ofReal_mul] at hm
    change (oray hq s (n + 2)).val.vector t + (oray hq s n).val.vector t =
      -torusVertexV K t * (oray hq s (n + 1)).val.vector t at hm
    rw [h,h'] at hm
    rw [eq_sub_of_add_eq hm]
    simp only [uleg, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, U_add_two,
      Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X]
    ring

omit [DecidableEq K] in
theorem weight_oray (hs : otip hq s) (n : ℕ) :
    (oray hq s n).val.weight = (n + 1 : ℝ) * s.val.weight := by
  rw [weight_as, weight_as, size_oray hq hs, off_oray hq hs]
  push_cast
  ring

theorem ordinary_error (hs : otip hq s) (n : ℕ) :
    vecNorm (ordMatrix K (n + 1) *ᵥ s.val.vector - (oray hq s n).val.vector) ≤
      2 * ((n + 1 : ℝ) * s.val.weight) := by
  have hp := s.val.weight_pos
  refine point_error (by positivity) 1 ?_ ?_
  · intro t ht
    rw [Pi.sub_apply, ordMatrix, Matrix.mulVec_diagonal, oray_vector hq hs ht,
      Nat.add_sub_cancel, sub_self]
  rw [Pi.sub_apply, ordMatrix, Matrix.mulVec_diagonal, Nat.add_sub_cancel, two_mul]
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul]
    exact mul_le_mul (abs_uleg hq n _) (s.val.abs_vector _) (abs_nonneg _) (by positivity)
  rw [← weight_oray hq hs]
  exact abs_vector _ _

theorem loss_ordinary (hs : otip hq s) (n : ℕ) (v : Kˣ → ℝ) :
    (oray hq s n).val.loss (ordMatrix K (n + 1) *ᵥ v) ≤
      32 ^ (n + 1) * s.val.loss v := by
  have hn : Quartet.matOpNormLe (ordMatrix K (n + 1)) (n + 1) := by
    rw [ordMatrix, Nat.add_sub_cancel]
    exact Quartet.matOpNormLe_diagonal (by positivity) (abs_uleg hq n)
  have hc : 3 * ((n : ℝ) + 1) ≤ 32 ^ (n + 1) := by
    clear hn
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [pow_succ, Nat.cast_succ]
      linarith [Nat.cast_nonneg (α := ℝ) n]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hc (s.val.loss_pos v).le)
  rw [loss, weight_oray hq hs]
  have he := (loss_step hn s.val v (oray hq s n).val.vector).trans
    (add_le_add_right (ordinary_error hq hs n) _)
  refine (add_le_add_left he _).trans ?_
  unfold loss
  have := mul_nonneg (show (0 : ℝ) ≤ n + 1 by positivity) (vecNorm_nonneg (v - s.val.vector))
  linarith

end Vertex

end

end Paley.Arithmetic.MellinByConference.Curve.Convolution
