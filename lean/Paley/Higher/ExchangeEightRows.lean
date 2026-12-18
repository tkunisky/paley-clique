/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.ExchangeCenteredVertex
public import Paley.Higher.ExchangeLostMarks
public import Paley.Higher.QuarticDual
import Mathlib.Tactic

/-!
The vectors charged to the eight auxiliary coordinates
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Higher.ExchangeTree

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

local notation "yq" => ((1 : ℝ) / Real.sqrt (Fintype.card K : ℝ))

open SignedLines

open PairCert.Row17 Rows7To12ModelComparisonsPush

open Rows9And11And12OutlierSectorBridge

open WideCert.Row17

open ResidualTree
open Row5FiniteFieldChart

variable {i j k : Option K}
variable (hi : i ∈ S) (hj : j ∈ S) (hk : k ∈ S)

def project (S : Finset (Option K)) (i j : Option K) (a : Fin 5) :=
  hold S i j ((1/2 : ℝ) • (columns S i a + columns S j a))

def exteriorTail (S : Finset (Option K)) (i j z : Option K) :=
  if z ∈ S then 0 else C i z * bias S z * residual S i j z

def remainder (S : Finset (Option K)) (i j : Option K) :=
  hold S i j ((1/2 : ℝ) • exteriorTail S i j)

def targets (S : Finset (Option K)) (i j : Option K) :=
  let y := project S i j
  ![bMean S i j, y 2, y 0, y 1, y 2, y 3, y 4, remainder S i j]

include hq hc in
theorem tail_split (i j : Option K) :
    avgSign S i * image S i j =
      cliqueCp S • meanColumn S i + TwoCopies.scale S • bMean S i j + exteriorTail S i j := by
  funext z
  by_cases hz : z ∈ S
  · have he := inside_image hq hc i j hz
    have hn : 0 < (S.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr ⟨z,hz⟩)
    simp only [Pi.mul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, avgSign, hz, ↓reduceIte,
      one_mul, meanColumn, residualSign, extW_eq_zero_on_clique hq hc hz, mul_zero, add_zero,
      bMean, exteriorTail, cliqueVec]
    field_simp
    linear_combination he
  simp only [Pi.mul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, avgSign, hz, ↓reduceIte,
    meanColumn, residualSign, bMean, exteriorTail, cliqueVec, image_split, extW, Pi.sub_apply]
  ring

include hq hc hi hj in
theorem read_project (hn : 3 ≤ S.card) (p : PairExpr) (a : Fin 5) :
    pairImage S i j p ⬝ᵥ project S i j a =
      (pairImage S i j p ⬝ᵥ columns S i a + pairImage S i j p ⬝ᵥ columns S j a) / 2 := by
  rw [project, read_hold hq hc hi hj hn, dotProduct_smul, smul_eq_mul, dotProduct_add]
  ring

include hq hc hi hj in
theorem read_eta (hn : 3 ≤ S.card) (p : PairExpr) :
    pairImage S i j p ⬝ᵥ project S i j 2 = pairImage S i j p ⬝ᵥ residualSign S i := by
  rw [project, read_hold hq hc hi hj hn]
  change pairImage S i j p ⬝ᵥ ((1/2 : ℝ) • (residualSign S i + residualSign S j)) = _
  rw [← hold_eta hq hc hi, read_hold hq hc hi hj hn]

theorem at_base (S : Finset (Option K)) (i j : Option K) (p : PairExpr) :
    observed S i j 0 p = pairImage S i j p ⬝ᵥ cliqueVec S := dotProduct_comm _ _

include hq hc hi hj in
theorem at_weight (hn : 3 ≤ S.card) (p : PairExpr) :
    observed S i j 1 p = pairImage S i j p ⬝ᵥ bMean S i j +
      offsetD S * (pairImage S i j p ⬝ᵥ cliqueVec S) := by
  change conditionalD c17 S i j ⬝ᵥ pairImage S i j p = _
  rw [dotProduct_comm, conditional_picked hq hc hi hj hn]

include hq hc hi hj in
theorem first_formula (hn : 3 ≤ S.card) (p : PairExpr) :
    readAt (observed S i j) (first c17 p) =
      pairImage S i j p ⬝ᵥ residualSign S i + defect S i j p +
        (cliqueCp S - c17) * (pairImage S i j p ⬝ᵥ cliqueVec S) := by
  rw [first, map_sub, map_sub, map_smul, map_smul, read_term, read_term, read_term,
    smul_eq_mul, smul_eq_mul, once_formula hq hc hi hj hn, adjoint_base hq hc hi hj hn,
    at_base, meanColumn, dotProduct_add, dotProduct_smul, smul_eq_mul]
  ring

include hq hc hi hj in
theorem last_formula (hn : 3 ≤ S.card) (p : PairExpr) :
    let v := pairImage S i j p
    readAt (observed S i j) (last c17 p) =
      v ⬝ᵥ project S i j 4 + v ⬝ᵥ remainder S i j +
        (2 * cliqueCp S - c17/2) * defect S i j p +
        (cliqueCp S - c17)/2 * (v ⬝ᵥ meanColumn S i) +
        (TwoCopies.scale S - c17)/2 * (v ⬝ᵥ bMean S i j) -
        c17/2 * offsetD S * (v ⬝ᵥ cliqueVec S) := by
  dsimp only
  have h := twice_formula hq hc hi hj hn p
  dsimp only at h
  rw [tail_split hq hc] at h
  have g := once_formula hq hc hi hj hn p
  have f := once_formula hq hc hi hj hn (.cross .adj p)
  dsimp only at g f
  rw [adjoint_step hq hc hi hj hn, meanColumn, dotProduct_add, dotProduct_smul,
    smul_eq_mul, adjoint_eta hq hc hi hj hn,
    ← at_base S i j (.cross .adj p), adjoint_base hq hc hi hj hn] at f
  simp only [last, map_sub, map_add, map_smul, read_term, smul_eq_mul,
    at_base, adjoint_base hq hc hi hj hn, at_weight hq hc hi hj hn, read_project hq hc hi hj hn,
    remainder, read_hold hq hc hi hj hn, dotProduct_smul,
    show ∀ u, columns S u 4 = ResidualTree.back S u from fun u => rfl]
  simp only [meanColumn, mulVec_add, mulVec_smul, dotProduct_add, dotProduct_smul,
    smul_eq_mul] at g h ⊢
  linear_combination h / 2 - f - c17 / 2 * g

end

end Paley.Higher.ExchangeTree
