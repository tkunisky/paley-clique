/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.ExchangeFourProjections

import Mathlib.Tactic

/-!
The entries fixed by the signed residual and its conditional mean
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

local notation "n" => (S.card : ℝ)
local notation "bS" => cliqueVec S
local notation "ws" => (U *ᵥ cliqueVec S)

theorem Aex_symm (S : Finset (Option K)) (a d : Fin 5) :
    Aex S a d = Aex S d a := expect_congr rfl fun _ _ => along_comm _ _ _

theorem Dex_symm (S : Finset (Option K)) (a d : Fin 5) :
    Dex S a d = Dex S d a := along_comm _ _ _

theorem Tex_symm (S : Finset (Option K)) (a d : Fin 5) :
    Tex S a d = Tex S d a := sum_congr rfl fun _ _ =>
  expect_congr rfl fun _ _ => mul_right_comm _ _ _

theorem Lex_symm (S : Finset (Option K)) (a d : Fin 5) :
    Lex S a d = Lex S d a := along_comm _ _ _

theorem Eex_symm (S : Finset (Option K)) (a d : Fin 5) :
    Eex S a d = Eex S d a := expect_congr rfl fun _ _ =>
  expect_congr rfl fun _ _ => along_comm _ _ _

theorem Tex_zero (S : Finset (Option K)) (a : Fin 5) : Tex S 0 a = 0 := by
  refine sum_eq_zero fun z hz => expect_eq_zero fun i _ => ?_
  change C i z * bias S z * cliqueVec S z * _ = 0
  simp [cliqueVec, mem_compl.mp hz]

theorem Lex_zero (S : Finset (Option K)) (a : Fin 5) : Lex S 0 a = 0 := by
  refine sum_eq_zero fun z hz => ?_
  have h : twistColumn S 0 z = 0 := by
    change (𝔼 i ∈ S, C i z * cliqueVec S z) = 0
    simp [cliqueVec, mem_compl.mp hz]
  exact mul_eq_zero_of_left h _

theorem w_out {z : Option K} (hz : z ∉ S) : ws z = extW S z := by
  simp [extW, cliqueVec, hz]

theorem eta_out (i : Option K) {z : Option K} (hz : z ∉ S) :
    C i z * bias S z * columns S i 1 z = columns S i 2 z := by
  change C i z * bias S z * ws z = residualSign S i z
  rw [w_out hz]
  rfl

theorem Tex_one (S : Finset (Option K)) (a : Fin 5) : Tex S 1 a = Aex S 2 a := by
  simp only [Tex, Aex, of_apply, along, expect_sum_comm]
  refine sum_congr rfl fun z hz => expect_congr rfl fun i _ => ?_
  rw [eta_out i (mem_compl.mp hz)]

include hq in
theorem Tex_two (S : Finset (Option K)) (a : Fin 5) : Tex S 2 a = Dex S 2 a := by
  simp only [Tex, Dex, of_apply, along, avg_fourth]
  refine sum_congr rfl fun z hz => ?_
  rw [avgColumn, mul_expect]
  refine expect_congr rfl fun i hi => ?_
  change C i z * bias S z * residualSign S i z * _ = _
  unfold residualSign
  have h := projConfR_sq_eq_one_of_ne hq (ne_of_mem_of_not_mem hi (mem_compl.mp hz))
  linear_combination (bias S z ^ 2 * extW S z * columns S i a z) * h

theorem Lex_one (S : Finset (Option K)) (a : Fin 5) : Lex S 1 a = Aex S 2 a := by
  simp only [Lex, Aex, of_apply, along, expect_sum_comm]
  refine sum_congr rfl fun z hz => ?_
  have hb : twistColumn S 1 z = bias S z * extW S z := by
    change (𝔼 i ∈ S, C i z * (U *ᵥ cliqueVec S) z) = _
    rw [← expect_mul, w_out (mem_compl.mp hz)]
    rfl
  rw [hb, twistColumn, mul_expect]
  refine expect_congr rfl fun i _ => ?_
  change _ = residualSign S i z * _
  unfold residualSign
  ring

include hq in
theorem Lex_two (hs : S.Nonempty) (a : Fin 5) : Lex S 2 a = Aex S 2 a := by
  rw [← Lex_one]
  refine sum_congr rfl fun z hz => ?_
  have he : twistColumn S 2 z = twistColumn S 1 z := by
    change (𝔼 i ∈ S, C i z * residualSign S i z) = 𝔼 i ∈ S, C i z * ws z
    rw [← expect_mul S _ (ws z), w_out (mem_compl.mp hz)]
    change _ = bias S z * extW S z
    conv_rhs => rw [← expect_const hs (bias S z * extW S z)]
    refine expect_congr rfl fun i hi => ?_
    unfold residualSign
    linear_combination (bias S z * extW S z) *
      projConfR_sq_eq_one_of_ne hq (ne_of_mem_of_not_mem hi (mem_compl.mp hz))
  exact congrArg (· * twistColumn S a z) he

def border (A D : Matrix (Fin 5) (Fin 5) ℝ) (x y z : ℝ) :=
  !![0, 0, 0, 0, 0;
     0, A 2 1, A 2 2, A 2 3, A 2 4;
     0, A 2 2, D 2 2, D 2 3, D 2 4;
     0, A 2 3, D 2 3, x, y;
     0, A 2 4, D 2 4, y, z]

private theorem from_rows {M A D : Matrix (Fin 5) (Fin 5) ℝ}
    (hm : ∀ a d, M a d = M d a) (hz : ∀ a, M 0 a = 0)
    (ho : ∀ a, M 1 a = A 2 a) (ht : ∀ a, M 2 a = D 2 a) :
    M = border A D (M 3 3) (M 3 4) (M 4 4) := by
  have h0 (a) : M a 0 = 0 := (hm a 0).trans (hz _)
  have h1 (a) : M a 1 = A 2 a := (hm a 1).trans (ho _)
  have h2 (a) : M a 2 = D 2 a := (hm a 2).trans (ht _)
  ext a d
  fin_cases a <;> fin_cases d <;>
    first | exact hz _ | exact h0 _ | exact ho _ | exact h1 _ | exact ht _ |
      exact h2 _ | rfl | exact hm _ _

include hq in
theorem Tex_eq (S : Finset (Option K)) :
    Tex S = border (Aex S) (Dex S) (Tex S 3 3) (Tex S 3 4) (Tex S 4 4) :=
  from_rows (Tex_symm S) (Tex_zero S) (Tex_one S) (Tex_two hq S)

include hq in
theorem Lex_eq (hs : S.Nonempty) :
    Lex S = border (Aex S) (Aex S) (Lex S 3 3) (Lex S 3 4) (Lex S 4 4) :=
  from_rows (Lex_symm S) (Lex_zero S) (Lex_one S) (Lex_two hq hs)

end

end Paley.Higher.ExchangeTree
