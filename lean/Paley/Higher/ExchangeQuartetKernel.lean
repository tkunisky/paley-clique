/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.ExchangeUnsignedCubic

import Mathlib.Tactic

/-!
Expanding the two kernels on the entire projective line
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

variable (hij : i ≠ j)
local notation "bS" => cliqueVec S
local notation "ws" => (U *ᵥ cliqueVec S)

def traceMat (i j : Option K) := U * raw i j * U

def symMat (i j : Option K) : Matrix (Option K) (Option K) ℝ :=
  Matrix.of fun z x => (C i z + C j z) / 2 * C z x * traceMat i j z x

include hq in
theorem trace_entry (i j z x : Option K) :
    traceMat i j z x = yq * quartetV K i j z x := by
  rw [traceMat, Matrix.mul_apply, quartetV, Finset.mul_sum, Finset.mul_sum]
  refine sum_congr rfl fun u _ => ?_
  rw [raw, Matrix.mul_diagonal, projU, Matrix.smul_apply, Matrix.smul_apply,
    smul_eq_mul, smul_eq_mul, projConfR_symm hq u x]
  ring

include hq in
theorem trace_bound (i j : Option K) (v : Option K → ℝ) :
    (traceMat i j *ᵥ v) ⬝ᵥ (traceMat i j *ᵥ v) ≤ v ⬝ᵥ v := by
  rw [traceMat, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_projU_mulVec hq]
  exact (raw_norm hq _ _ _).trans_eq (dotProduct_projU_mulVec hq v v)

include hq in
theorem rough_dot (i j : Option K) (v : Option K → ℝ) :
    (U *ᵥ v) ⬝ᵥ rough S i j = ws ⬝ᵥ raw i j *ᵥ traceMat i j *ᵥ v := by
  have hr : (raw i j)ᵀ = raw i j := diagonal_transpose _
  rw [rough, dotProduct_mulVec _ (raw i j), ← mulVec_transpose, hr,
    conf_swap hq, dotProduct_comm, dotProduct_mulVec _ (raw i j), ← mulVec_transpose, hr,
    dotProduct_comm, traceMat, ← mulVec_mulVec, ← mulVec_mulVec]

include hq hij in
theorem qsign {z : Option K} (h : z ≠ i) (g : z ≠ j) :
    qPair i j z * C i z = (C i z + C j z) / 2 := by
  linear_combination
    (C i z / 2) * signs_away hq hij h g +
      (C j z / 2) * projConfR_sq_eq_one_of_ne hq h.symm

include hq hc hi hj hij in
theorem sym_entry (z : Option K) {x : Option K} (hx : x ∈ S) :
    ws z * (symMat i j z x * qPair i j x) =
      ws z * pairSigned i j z x +
        cliqueCp S / 2 * lost S i j z * (traceMat i j z x * qPair i j x) := by
  by_cases he : qPair i j x = 0
  · simp [pairSigned, he]
  have hix : i ≠ x := by
    rintro rfl
    simp [qPair, projConfR_diag hq] at he
  have hjx : j ≠ x := by
    rintro rfl
    simp [qPair, projConfR_diag hq] at he
  rw [symMat, pairSigned, of_apply, of_apply]
  by_cases h : z = i
  · subst z
    simp only [projU_cliqueVec_on_clique hq hc hi, lost, Pi.sub_apply, pairProj,
      mulVec_diagonal, show qPair i j i = 0 by simp [qPair, projConfR_diag hq],
      projConfR_diag hq, hc i hi x hx hix, hc j hj i hi hij.symm]
    ring
  by_cases g : z = j
  · subst z
    simp only [projU_cliqueVec_on_clique hq hc hj, lost, Pi.sub_apply, pairProj,
      mulVec_diagonal, show qPair i j j = 0 by simp [qPair, projConfR_diag hq],
      projConfR_diag hq, hc j hj x hx hjx, hc i hi j hj hij]
    ring
  rw [hc i hi x hx hix, ← qsign hq hij h g, lost_away hc hi hj hij h g,
    trace_entry hq, projU, Matrix.smul_apply, smul_eq_mul]
  ring

include hq hc hi hj hij in
theorem sym_dot {v : Option K → ℝ} (h : ∀ z ∉ S, v z = 0) :
    ws ⬝ᵥ symMat i j *ᵥ pairProj i j *ᵥ v = ws ⬝ᵥ pairSigned i j *ᵥ v +
      cliqueCp S / 2 * (lost S i j ⬝ᵥ traceMat i j *ᵥ pairProj i j *ᵥ v) := by
  simp only [dotProduct, Finset.mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun z _ => ?_
  have ea (A : Matrix (Option K) (Option K) ℝ) (u : Option K → ℝ) :
      (A *ᵥ u) z = A z ⬝ᵥ u := rfl
  rw [ea (symMat i j), ea (pairSigned i j), ea (traceMat i j)]
  simp only [dotProduct, pairProj, mulVec_diagonal, Finset.mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  by_cases hx : x ∈ S
  · linear_combination (v x) * sym_entry hq hc hi hj hij z hx
  simp [h x hx]

end

end Paley.Higher.ExchangeTree
