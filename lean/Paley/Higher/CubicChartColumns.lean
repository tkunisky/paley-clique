/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.CubicProjectivePoints

import Mathlib.Tactic

/-!
The two projective vectors in a cubic chart word

The vector at each end of the middle edge is the conference operator applied
to the clique indicator with three points removed, times an anchor mask.
Both signs from the projective switch cancel at that edge.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Higher.SignedLines

open Paley.FreeProb Paley.Quartet Paley.Spectral Paley.Tree
open CliqueFrameArithmeticBridge Row12TwoCopyOperatorBridge Row12FromOpenWordBridge
open Row12AndRows911BulkMomentsPush FiveFaceCliqueBridge
open Paley.Arithmetic Row5SineDiagonalization ChartToOpenPathComparison
open Filter Topology Matrix Finset
open scoped BigOperators

noncomputable section

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
variable {S : Finset (Option K)} {T : Option K × Option K × Option K}

open Row12IndependentMarkBridge Row12SpectralTailAndAnchorBridge AppendixAAdmissible

local notation "C" => projConfR K
local notation "U" => projU K

variable (hq : Fintype.card K % 4 = 1)
variable (hc : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → projConfR K x y = 1)
variable (ht : T ∈ orderedTriples S)

def outsideColumn (S : Finset (Option K)) (T : Option K × Option K × Option K)
    (i : Fin 3) (z : Option K) :=
  anchorMask T i z * (U *ᵥ cliqueVec (rest S T)) z

def endpoint (S : Finset (Option K)) (T : Option K × Option K × Option K) :=
  confTorusOp K *ᵥ ((localEmb K)ᵀ *ᵥ cliqueChartVec S T)

theorem endpoint_eq (S : Finset (Option K)) (T : Option K × Option K × Option K) (x : Kˣ) :
    endpoint S T x = chartLevel S *
      ∑ y ∈ chartSupp S T, confTorusOp K x (localToUnit y) := by
  rw [endpoint, mulVec_mulVec, mulVec, dotProduct, sum_mul_cliqueChartVec]
  congr 1
  refine sum_congr rfl fun y _ => ?_
  simp [Matrix.mul_apply, localEmb]

theorem image_clique (S : Finset (Option K)) (z : Option K) :
    (U *ᵥ cliqueVec S) z = (1 / Real.sqrt S.card) * ∑ t ∈ S, U z t := by
  rw [mulVec, dotProduct, ← sum_subset (subset_univ S) (fun y _ hy => by simp [cliqueVec,hy])]
  rw [Finset.mul_sum]
  exact sum_congr rfl fun y hy => by rw [cliqueVec, ite_eq_left hy, mul_comm]

include hq hc ht in
theorem endpoint_switch (hn : 4 ≤ S.card) (x : Kˣ) :
    endpoint S T x = C T.1 (point ht x) * (U *ᵥ cliqueVec (rest S T)) (point ht x) := by
  have h0 := (anchors_mem ht).1.1
  rw [endpoint_eq, image_clique, card_rest ht, one_div, mul_left_comm (C T.1 _),
    Finset.mul_sum _ _ (C T.1 _)]
  apply congrArg (chartLevel S * ·)
  refine sum_chartSupp_eq hq hc ht hn _ _ fun y hy => ?_
  rw [torus_conf hq hc ht, point_local]
  rw [hc _ h0 _ (mem_rest.mp hy).1 (Ne.symm (mem_rest.mp hy).2.1), mul_one]

def torusColumn (S : Finset (Option K)) (T : Option K × Option K × Option K) (i : Fin 3) :=
  evalDet K (pairMask i) *ᵥ endpoint S T

include hq hc ht in
theorem torusColumn_eq (hn : 4 ≤ S.card) (i : Fin 3) (x : Kˣ) :
    torusColumn S T i x = C T.1 (point ht x) * outsideColumn S T i (point ht x) := by
  rw [torusColumn, torus_mask hq hc ht, mulVec_diagonal, endpoint_switch hq hc ht hn,
    outsideColumn, mul_left_comm]

include hq hc ht in
theorem local_pair (i j : Fin 3) :
    cliqueChartVec S T ⬝ᵥ localRestrict (evalDet K (pairWord i j)) *ᵥ cliqueChartVec S T =
      torusColumn S T i ⬝ᵥ confTorusOp K *ᵥ torusColumn S T j := by
  have hsym : (confTorusOp K)ᵀ = confTorusOp K := by
    ext x y
    exact congrArg (fun A => A (some (x : K)) (some (y : K))) (projU_isSymm hq).eq
  have hmask : (evalDet K (pairMask i))ᵀ = evalDet K (pairMask i) := by
    rw [torus_mask hq hc ht]; simp
  have he : evalDet K [.confStep] = confTorusOp K := by
    simp [evalDet, evalDetLetter]
  rw [localRestrict, pairWord]
  simp only [evalDet_append, he, ← mulVec_mulVec]
  rw [dotProduct_mulVec, ← mulVec_transpose, dotProduct_mulVec, ← mulVec_transpose,
    hsym, dotProduct_mulVec, ← mulVec_transpose, hmask]
  rfl

include hq hc ht in
theorem middle_edge (hn : 4 ≤ S.card) (i j : Fin 3) (x y : Kˣ) :
    torusColumn S T i x * (confTorusOp K x y * torusColumn S T j y) =
      outsideColumn S T i (point ht x) *
        (U (point ht x) (point ht y) * outsideColumn S T j (point ht y)) := by
  rw [torusColumn_eq hq hc ht hn, torusColumn_eq hq hc ht hn, torus_conf hq hc ht]
  have ex := projConfR_sq_eq_one_of_ne hq (Ne.symm (point_ne ht x).1)
  have ey := projConfR_sq_eq_one_of_ne hq (Ne.symm (point_ne ht y).1)
  generalize C T.1 (point ht x) = a at *
  generalize C T.1 (point ht y) = b at *
  linear_combination
    (b^2 * outsideColumn S T i (point ht x) * U (point ht x) (point ht y) *
      outsideColumn S T j (point ht y)) * ex +
    (outsideColumn S T i (point ht x) * U (point ht x) (point ht y) *
      outsideColumn S T j (point ht y)) * ey

include hq hc ht in
theorem pair_projective (hn : 4 ≤ S.card) (i j : Fin 3) :
    cliqueChartVec S T ⬝ᵥ localRestrict (evalDet K (pairWord i j)) *ᵥ cliqueChartVec S T =
      outsideColumn S T i ⬝ᵥ U *ᵥ outsideColumn S T j := by
  have h0 (a : Fin 3) : outsideColumn S T a T.1 = 0 := by
    rw [outsideColumn, (anchor_zero hq T a).1, zero_mul]
  have h1 (a : Fin 3) : outsideColumn S T a T.2.1 = 0 := by
    rw [outsideColumn, (anchor_zero hq T a).2.1, zero_mul]
  rw [local_pair hq hc ht]
  simp only [dotProduct, mulVec, Finset.mul_sum, middle_edge hq hc ht hn]
  rw [← point_sum ht (fun z => ∑ t, outsideColumn S T i z * (U z t * outsideColumn S T j t))
    (by simp [h0]) (by simp [h1])]
  exact sum_congr rfl fun x _ => point_sum ht
    (fun t => outsideColumn S T i (point ht x) * (U (point ht x) t * outsideColumn S T j t))
    (by simp [h0]) (by simp [h1])

def sixEdges (v : Fin 3 → Option K → ℝ) :=
  ∑ i, ∑ j, if i = j then 0 else v i ⬝ᵥ U *ᵥ v j

def projectiveCubic (S : Finset (Option K)) :=
  𝔼 T ∈ orderedTriples S, sixEdges (outsideColumn S T)

theorem symmetric_pair {p : ℕ} [Fact p.Prime] (hp : p % 4 = 1) (g : List DetLetter)
    (v : localSet (ZMod p) → ℝ) :
    v ⬝ᵥ symmetricDet g p *ᵥ v = v ⬝ᵥ localRestrict (evalDet (ZMod p) g) *ᵥ v := by
  rw [symmetricDet, ← localDet_transpose hp, smul_mulVec, add_mulVec, dotProduct_smul,
    dotProduct_add, dotProduct_transpose_mulVec, smul_eq_mul, localDet]
  ring

theorem cubic_projective {p : ℕ} [Fact p.Prime] (hp : p % 4 = 1)
    {S : Finset (Option (ZMod p))} (hS : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → projConfR (ZMod p) x y = 1)
    (hn : 4 ≤ S.card) :
    state S (fieldCubic p) = projectiveCubic S := by
  rw [state_eq, projectiveCubic]
  refine expect_congr rfl fun t ht => ?_
  simp only [fieldCubic, Matrix.sum_mulVec, dotProduct_sum, sixEdges]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  split
  · rw [zero_mulVec, dotProduct_zero]
  · rw [symmetric_pair hp, pair_projective (card_zmod_mod_four p hp) hS ht hn]

end

end Paley.Higher.SignedLines
