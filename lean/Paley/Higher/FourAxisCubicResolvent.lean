/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.FourAxisResolvent
import all Paley.FreeProb.Rows7To12FromOpenWordCascade
import all Paley.Arithmetic.Toolkit.AdmissiblePaths
import all Paley.Tree.FreeProductRealization
import all Paley.Tree.FreeProductProjection
import all Paley.Tree.CliqueStateFaces
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric

import Mathlib.Tactic

/-!
The three-moment scalar resolvent estimate for the cubic mean.
The spectral remainder has the sign of the pencil applied to the squared mean minus four.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Higher.FourAxis

open Paley.Arithmetic AppendixAAdmissible AppendixAL2
open MellinByConference.Curve.Convolution.Vertex
open MellinBlocks.Radial (Token Script project extent)
open Paley.FreeProb Row5PunctureAndRuleCombinatorics Row5DetAndAltOpenPaths Row5SineDiagonalization
open AmalgamatedCentering Row10AndRow7OpenWordBridge ChartToOpenPathComparison
open Rows6And8And10ChartBridge QuartetFreeMoments
open Rows9And11And12OutlierSectorBridge CliqueFrameArithmeticBridge
open Paley.Tree Paley.Quartet Filter Topology Matrix
open scoped RealInnerProductSpace Matrix

noncomputable section

variable (ho : Rate)
local notation "A" => cubicMean ho
local notation "P" => oldProjection ho
local notation "H" => linePencil ho true
variable {t : ℝ}

theorem cubic_action (t : ℝ) (v : Space ho) : H t v = v - t • A v := rfl

theorem cubic_energy (x : Space ho) : ⟪A (P x), A (P x)⟫ = 1 / 2 * ⟪P x, P x⟫ := by
  rw [cubicMean_symm, ← mul_apply_eq_comp, ← sq, cubic_two]

theorem cubic_adjacent (x : Space ho) : ⟪A (P x), A (A (P x))⟫ = 0 := by
  rw [cubicMean_symm, ← mul_apply_eq_comp, ← mul_apply_eq_comp, ← sq, ← pow_succ, cubic_three]

theorem cubic_comm (t : ℝ) (v : Space ho) : H t (A v) = A (H t v) := by
  rw [cubic_action, cubic_action, map_sub, map_smul]

theorem cubic_odd (ht : |t| < 1 / 2) {x u : Space ho} (h : H t u = A (P x)) :
    (1 - 4 * t^2) * ⟪A (P x),u⟫ ≤ 1 / 2 * ⟪P x,P x⟫ := by
  have hs := linePencil_sign ho true ht u
  rw [h] at hs
  change ⟪A (P x), (A^2 - (4:ℝ) • (1 : Op ho)) u⟫ ≤ 0 at hs
  rw [sq, _root_.sub_apply, mul_apply_eq_comp, _root_.smul_apply, one_apply_eq_self,
    inner_sub_right, real_inner_smul_right] at hs
  have e : A (P x) + t • A (A (P x)) = u - t^2 • A (A u) := by
    rw [← h, cubic_action, map_sub, map_smul, smul_sub, smul_smul, sq]
    abel
  have hu := congrArg (fun v => ⟪A (P x),v⟫) e
  rw [inner_add_right, inner_sub_right, real_inner_smul_right, real_inner_smul_right,
    cubic_adjacent, cubic_energy] at hu
  linarith only [hu, mul_le_mul_of_nonneg_left hs (sq_nonneg t)]

theorem cubic_inverse (ht : |t| < 1 / 2) {x r : Space ho} (h : H t r = P x) :
    (1 - 4 * t^2) * ⟪P x,r⟫ ≤ (1 - 7 / 2 * t^2) * ⟪P x,P x⟫ := by
  have hs := cubic_odd ho ht (x := x) (u := A r) (by rw [cubic_comm, h])
  have hr : r = P x + t • A r := by rw [← h, cubic_action, sub_add_cancel]
  have e : ⟪P x,r⟫ = ⟪P x,P x⟫ + t^2 * ⟪A (P x), A r⟫ := by
    conv_lhs =>
      rw [hr, inner_add_right, real_inner_smul_right, ← cubicMean_symm, hr, inner_add_right,
        real_inner_smul_right, cubicMean_symm ho (P x) (P x), cubic_one]
    ring
  rw [e]
  linarith only [mul_le_mul_of_nonneg_left hs (sq_nonneg t)]

end

end Paley.Higher.FourAxis
