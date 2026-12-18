/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.PairChartCoordinates

import all Paley.Spectral.ProjectiveChart
import Mathlib.Tactic

/-!
The argument of a multiplicative kernel is a projective cross ratio.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Higher.ProductPairs

open Paley.FreeProb Paley.Quartet Paley.Spectral Paley.Tree
open CliqueFrameArithmeticBridge Row12TwoCopyOperatorBridge Row12FromOpenWordBridge
open Row12AndRows911BulkMomentsPush FiveFaceCliqueBridge
open Paley.Arithmetic Row5SineDiagonalization ChartToOpenPathComparison
open Filter Topology Matrix Finset
open SignedLines
open scoped BigOperators
open Row12IndependentMarkBridge
open scoped Matrix MatrixGroups

noncomputable section

variable {K : Type} [Field K]

def wedge (x y : Option K) := optionRep x 0 * optionRep y 1 - optionRep x 1 * optionRep y 0

def ratio (i j z x : Option K) := wedge j x * wedge i z / (wedge i x * wedge j z)

theorem wedge_transform (G : GL (Fin 2) K) (x y : Option K) :
    let g := Matrix.ProjGenLinGroup.mk G
    (switchScale G x : K) * (switchScale G y : K) * wedge (pgl2Act g x) (pgl2Act g y) =
      (G.val.det : K) * wedge x y := by
  have h := switchScale_spec G x
  have k := switchScale_spec G y
  dsimp only [wedge]
  rw [show ∀ a b c d e f : K, a * b * (c * d - e * f) =
    (a * c) * (b * d) - (a * e) * (b * f) from by intros; ring]
  have h₀ := congrFun h 0
  have h₁ := congrFun h 1
  have k₀ := congrFun k 0
  have k₁ := congrFun k 1
  simp only [Pi.smul_apply, smul_eq_mul] at h₀ h₁ k₀ k₁
  rw [h₀, h₁, k₀, k₁, Matrix.det_fin_two]
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  ring

theorem ratio_transform (g : PGL(Fin 2, K)) (i j z x : Option K) :
    ratio (pgl2Act g i) (pgl2Act g j) (pgl2Act g z) (pgl2Act g x) = ratio i j z x := by
  obtain ⟨G,rfl⟩ := Matrix.ProjGenLinGroup.mk_surjective g
  let s := fun x => (switchScale G x : K)
  have he (a b c d : Option K) :
      (s a * s b * s c * s d) *
        (wedge (pgl2Act (Matrix.ProjGenLinGroup.mk G) a)
          (pgl2Act (Matrix.ProjGenLinGroup.mk G) b) *
        wedge (pgl2Act (Matrix.ProjGenLinGroup.mk G) c)
          (pgl2Act (Matrix.ProjGenLinGroup.mk G) d)) =
        G.val.det^2 * (wedge a b * wedge c d) := by
    rw [show ∀ e f u v m n : K, e*f*u*v * (m*n) =
      (e*f*m) * (u*v*n) from by intros; ring]
    unfold s
    rw [wedge_transform, wedge_transform]
    ring
  have hs : s j * s x * s i * s z ≠ 0 := by unfold s; simp
  have hd : G.val.det ≠ 0 := Matrix.GeneralLinearGroup.det_ne_zero G
  rw [ratio, ratio, ← mul_div_mul_left _ _ hs, he,
    show s j * s x * s i * s z = s i * s x * s j * s z by ring, he,
    mul_div_mul_left _ _ (pow_ne_zero 2 hd)]

theorem ratio_point [DecidableEq K] {S : Finset (Option K)} {T : Option K × Option K × Option K}
    (ht : T ∈ orderedTriples S) (x y : Kˣ) :
    ratio T.1 T.2.1 (SignedLines.point ht x) (SignedLines.point ht y) = (y * x⁻¹).val := by
  rw [← ratio_transform (chartMap ht), (chartMap_spec ht).1, (chartMap_spec ht).2.1,
    point_forward, point_forward]
  simp [ratio, wedge, optionRep, div_eq_mul_inv]

end

end Paley.Higher.ProductPairs
