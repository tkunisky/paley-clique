/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.FourAxisProductWeights
import all Paley.FreeProb.Rows7To12FromOpenWordCascade
import all Paley.Arithmetic.Toolkit.AdmissiblePaths
import all Paley.Tree.FreeProductRealization
import all Paley.Tree.FreeProductProjection
import all Paley.Tree.CliqueStateFaces
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric

import Mathlib.Tactic

/-!
Interpolate in the seminorm given by an endpoint factor times an old pencil.
The old projection of the samples is exact.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Higher.FourAxis.ProductRule

open Paley.Arithmetic AppendixAAdmissible AppendixAL2
open MellinByConference.Curve.Convolution.Vertex
open MellinBlocks.Radial (Token Script project extent)
open Paley.FreeProb Row5PunctureAndRuleCombinatorics Row5DetAndAltOpenPaths Row5SineDiagonalization
open AmalgamatedCentering Row10AndRow7OpenWordBridge ChartToOpenPathComparison
open Rows6And8And10ChartBridge QuartetFreeMoments
open Rows9And11And12OutlierSectorBridge CliqueFrameArithmeticBridge
open Paley.Tree Paley.Quartet Filter Topology Matrix
open scoped RealInnerProductSpace Matrix
open Cholesky Row13Tree Finset
open Polynomial hiding degree
open scoped Kronecker Matrix.Norms.Elementwise

noncomputable section

namespace Rule

variable {n : ℕ} (r : Rule n) (ho : Rate)

local notation "P" => oldProjection ho
local notation "Y" => r.operator ho
local notation "S" => signedMean ho
local notation "J" => aeval (r.operator ho)
local notation "V" => Space ho

def expand (k : Fin n) (x : V) : V :=
  ∑ i ∈ univ.erase k, J (r.edged k i) (r.sample ho i x)

theorem expand_exact {k i : Fin n} (hi : i ≠ k) (x : V) :
    r.sample ho i (r.expand ho k x) = r.sample ho i x := by
  rw [expand, map_sum, sum_eq_single_of_mem i (mem_erase.mpr ⟨hi, mem_univ _⟩)]
  · rw [recover r ho _ _ (r.degree_bound hi i) (r.sample_fixed ho i x),
      edge_at_node r hi, ite_eq_left rfl, one_smul]
  intro j hj he
  rw [recover r ho _ _ (r.degree_bound (mem_erase.mp hj).1 i) (r.sample_fixed ho j x),
    edge_at_node r hi, ite_eq_right he, zero_smul]

theorem cross {k i : Fin n} {b : ℝ} (hb : b * r.z k = 1) (hi : i ≠ k)
    (t : ℝ) (x y : V) :
    ⟪x, energy r ho b t (J (r.edged k i) (r.sample ho i y))⟫ =
      r.w i * (1 - b * r.z i) *
        ⟪r.sample ho i x,linePencil ho false t (r.sample ho i y)⟫ := by
  have he : P (linePencil ho false t (r.sample ho i y)) =
      linePencil ho false t (r.sample ho i y) := by
    rw [apply_eq (old_comm ho t), sample_fixed]
  have hp : SymOp (J (r.basis i)) := functional_symmetric r ho _
  rw [energy_edged r ho hb hi, real_inner_smul_right, ← hp, mul_comm (r.w i), mul_assoc,
    ← real_inner_smul_left _ _ (r.w i), sample_scaled, (oldProjection_proj ho).symm, he]

theorem interpolated {k : Fin n} {b : ℝ} (hb : b * r.z k = 1) (t : ℝ) (x y : V) :
    ⟪x,energy r ho b t (r.expand ho k y)⟫ =
      ∑ i, r.w i * (1 - b * r.z i) *
        ⟪r.sample ho i x,linePencil ho false t (r.sample ho i y)⟫ := by
  rw [expand, map_sum, inner_sum]
  conv_rhs => rw [← add_sum_erase _ _ (mem_univ k)]
  rw [hb, sub_self, mul_zero, zero_mul, zero_add]
  exact sum_congr rfl fun _ hi => r.cross ho hb (mem_erase.mp hi).1 t x y

theorem endpoint_scalar {k : Fin n} {b t : ℝ} (hb : b * r.z k = 1)
    (h : |b| * r.radius ≤ 1) (ht : |t| ≤ 1 / 2) (x : V) :
    (∑ i, r.w i * (1 - b * r.z i) *
        ⟪r.sample ho i x,linePencil ho false t (r.sample ho i x)⟫) ≤
      ⟪x,energy r ho b t x⟫ := by
  let v := r.expand ho k x
  have hz : ⟪x - v,energy r ho b t v⟫ = 0 := by
    rw [show v = _ from rfl, interpolated r ho hb, sum_eq_zero]
    intro i _
    by_cases hi : i = k
    · simp [hi, hb]
    rw [map_sub, expand_exact r ho hi, sub_self, inner_zero_left, mul_zero]
  have hl := energy_positive r ho h ht (x - v)
  rw [map_sub, inner_sub_right, hz, sub_zero, inner_sub_left, ← energy_symm r ho b t v,
    real_inner_comm x (energy r ho b t v)] at hl
  rw [← interpolated r ho hb]
  exact sub_nonneg.mp hl

end Rule

end

end Paley.Higher.FourAxis.ProductRule
