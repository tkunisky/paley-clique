/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.QuarticChartLink
public import Paley.Higher.CubicCommonMark
import Mathlib.Tactic

/-!
The middle mask and the two projective columns
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Higher.ResidualTree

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

open TwoCopiesRowLimitBridge Row12DistinctTripleRepair

local notation "n" => (S.card : ℝ)
local notation "yq" => ((1 : ℝ) / Real.sqrt (Fintype.card K : ℝ))

open SignedLines

open PairCert.Row15 Rows7To12ModelComparisonsPush

open Rows9And11And12OutlierSectorBridge

include hq hc ht in
theorem local_quartic (i d j : Fin 3) :
    cliqueChartVec S T ⬝ᵥ localRestrict (evalDet K (quarticWord i d j)) *ᵥ cliqueChartVec S T =
      (confTorusOp K *ᵥ torusColumn S T i) ⬝ᵥ
        (evalDet K (pairMask d) *ᵥ confTorusOp K *ᵥ torusColumn S T j) := by
  have hsym : (confTorusOp K)ᵀ = confTorusOp K := by
    ext x y
    exact congrArg (fun A => A (some (x : K)) (some (y : K))) (projU_isSymm hq).eq
  have hmask : (evalDet K (pairMask i))ᵀ = evalDet K (pairMask i) := by
    rw [torus_mask hq hc ht]; simp
  have he : evalDet K [.confStep] = confTorusOp K := by
    simp [SignedLines.evalDet, evalDetLetter]
  rw [localRestrict, quarticWord]
  simp only [evalDet_append, he, ← mulVec_mulVec]
  rw [dotProduct_mulVec, ← mulVec_transpose, dotProduct_mulVec, ← mulVec_transpose,
    hsym, dotProduct_mulVec, ← mulVec_transpose, hmask,
    dotProduct_mulVec, ← mulVec_transpose, hsym]
  rfl

include hq hc ht in
theorem torus_second (hn : 4 ≤ S.card) (i : Fin 3) (x : Kˣ) :
    (confTorusOp K *ᵥ torusColumn S T i) x =
      C T.1 (point ht x) * (U *ᵥ outsideColumn S T i) (point ht x) := by
  have h0 : outsideColumn S T i T.1 = 0 := by
    rw [outsideColumn, (anchor_zero hq T i).1, zero_mul]
  have h1 : outsideColumn S T i T.2.1 = 0 := by
    rw [outsideColumn, (anchor_zero hq T i).2.1, zero_mul]
  simp only [mulVec, dotProduct]
  rw [← point_sum ht (fun z => U (point ht x) z * outsideColumn S T i z)
    (by simp [h0]) (by simp [h1]), Finset.mul_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [torusColumn_eq hq hc ht hn, torus_conf hq hc ht]
  have e := projConfR_sq_eq_one_of_ne hq (Ne.symm (point_ne ht y).1)
  linear_combination
    (C T.1 (point ht x) * U (point ht x) (point ht y) * outsideColumn S T i (point ht y)) * e

def middle (mask x y : Option K → ℝ) :=
  (U *ᵥ x) ⬝ᵥ (mask * (U *ᵥ y))

include hq hc ht in
theorem quartic_projective (hn : 4 ≤ S.card) (i d j : Fin 3) :
    cliqueChartVec S T ⬝ᵥ localRestrict (evalDet K (quarticWord i d j)) *ᵥ cliqueChartVec S T =
      middle (anchorMask T d) (outsideColumn S T i) (outsideColumn S T j) := by
  rw [local_quartic hq hc ht, torus_mask hq hc ht, middle, dotProduct, dotProduct]
  rw [← point_sum ht (fun z => (U *ᵥ outsideColumn S T i) z *
    ((anchorMask T d * (U *ᵥ outsideColumn S T j)) z))
    (by simp [(anchor_zero hq T d).1]) (by simp [(anchor_zero hq T d).2.1])]
  refine sum_congr rfl fun x _ => ?_
  rw [mulVec_diagonal, torus_second hq hc ht hn, torus_second hq hc ht hn, Pi.mul_apply]
  have e := projConfR_sq_eq_one_of_ne hq (Ne.symm (point_ne ht x).1)
  linear_combination
    (anchorMask T d (point ht x) * (U *ᵥ outsideColumn S T i) (point ht x) *
      (U *ᵥ outsideColumn S T j) (point ht x)) * e

def altEdges (v : Fin 3 → Option K → ℝ) :=
  1/3 * ∑ i, v i ⬝ᵥ U *ᵥ v i

def fourEdges (d : Fin 3 → Fin 3 → Fin 3) (m v : Fin 3 → Option K → ℝ) :=
  1/6 * ∑ i, ∑ j, if i = j then 0 else middle (m (d i j)) (v i) (v j)

theorem alt_projective {p : ℕ} [Fact p.Prime] (hp : p % 4 = 1)
    {S : Finset (Option (ZMod p))} (hS : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → projConfR (ZMod p) x y = 1)
    (hn : 4 ≤ S.card) :
    state S (fieldAlt p) = 𝔼 t ∈ orderedTriples S, altEdges (outsideColumn S t) := by
  rw [state_eq]
  refine expect_congr rfl fun t ht => ?_
  simp only [fieldAlt, smul_mulVec, Matrix.sum_mulVec, dotProduct_smul, smul_eq_mul,
    dotProduct_sum, altEdges, symmetric_pair hp, pair_projective (card_zmod_mod_four p hp) hS ht hn]

theorem four_projective {p : ℕ} [Fact p.Prime] (hp : p % 4 = 1)
    {S : Finset (Option (ZMod p))} (hS : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → projConfR (ZMod p) x y = 1)
    (hn : 4 ≤ S.card) (d : Fin 3 → Fin 3 → Fin 3) :
    state S (field4 d p) =
      𝔼 t ∈ orderedTriples S, fourEdges d (anchorMask t) (outsideColumn S t) := by
  rw [state_eq]
  refine expect_congr rfl fun t ht => ?_
  simp only [field4, smul_mulVec, Matrix.sum_mulVec, dotProduct_smul, smul_eq_mul,
    dotProduct_sum, fourEdges]
  congr 1
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  split
  · rw [zero_mulVec, dotProduct_zero]
  · rw [symmetric_pair hp, quartic_projective (card_zmod_mod_four p hp) hS ht hn]

end

end Paley.Higher.ResidualTree
