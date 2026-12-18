/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.ExchangeEnlargedGram

import Mathlib.Tactic

/-!
The two five-by-five Gram matrices before restricting to the exterior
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

def initial (b H r h z t j l : ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  !![1, b, 0, H, b^2+H;
     b, 1, H, 0, r;
     0, H, h, z, t;
     H, 0, z, h, j;
     b^2+H, r, t, j, l]

private theorem initial_eq {M : Matrix (Fin 5) (Fin 5) ℝ} {b H r h z t j l : ℝ}
    (hm : ∀ a d, M a d = M d a)
    (h00 : M 0 0 = 1) (h10 : M 1 0 = b) (h11 : M 1 1 = 1)
    (h20 : M 2 0 = 0) (h21 : M 2 1 = H) (h22 : M 2 2 = h)
    (h30 : M 3 0 = H) (h31 : M 3 1 = 0) (h32 : M 3 2 = z)
    (h33 : M 3 3 = h) (h40 : M 4 0 = b ^ 2 + H) (h41 : M 4 1 = r)
    (h42 : M 4 2 = t) (h43 : M 4 3 = j) (h44 : M 4 4 = l) :
    M = initial b H r h z t j l := by
  ext a d
  fin_cases a <;> fin_cases d
  · exact h00
  · exact (hm 0 1).trans h10
  · exact (hm 0 2).trans h20
  · exact (hm 0 3).trans h30
  · exact (hm 0 4).trans h40
  · exact h10
  · exact h11
  · exact (hm 1 2).trans h21
  · exact (hm 1 3).trans h31
  · exact (hm 1 4).trans h41
  · exact h20
  · exact h21
  · exact h22
  · exact (hm 2 3).trans h32
  · exact (hm 2 4).trans h42
  · exact h30
  · exact h31
  · exact h32
  · exact h33
  · exact (hm 3 4).trans h43
  · exact h40
  · exact h41
  · exact h42
  · exact h43
  · exact h44

def Jm (S : Finset (Option K)) :=
  fourMean S (fun a _ => a) - cliqueCp S * altMean S

def Vfull (S : Finset (Option K)) :=
  Matrix.of fun a d => avgColumn S a ⬝ᵥ avgColumn S d

def H₆ (S : Finset (Option K)) := Vfull S 2 2

include hq hc in
theorem gram_full (hs : S.Nonempty) :
    gram S = initial (cliqueCp S) (fourthBias S) (altMean S) (fourthBias S) (Z S)
      (cliqueCp S * fourthBias S + Z S) (Jm S) (fourMean S third) := by
  have hU (v u : Option K → ℝ) :
      (U *ᵥ v) ⬝ᵥ u = v ⬝ᵥ U *ᵥ u := by rw [dotProduct_comm, conf_swap hq]
  apply initial_eq
  · exact fun _ _ => expect_congr rfl fun _ _ => dotProduct_comm _ _
  · exact (expect_const hs _).trans (dotProduct_cliqueVec_self hs)
  · exact (expect_const hs _).trans ((hU _ _).trans (base_adj hq hc hs))
  · exact (expect_const hs _).trans
      ((dotProduct_projU_mulVec hq _ _).trans (dotProduct_cliqueVec_self hs))
  · exact expect_eq_zero fun _ _ => residual_orthogonal hq hc _
  · exact residual_adj hq hc
  · exact (expect_congr rfl fun _ hi => residual_norm hq hc hi).trans (expect_const hs _)
  · exact (expect_congr rfl fun i _ => hU (residualSign S i) bS).trans (residual_adj hq hc)
  · exact expect_eq_zero fun i _ => (dotProduct_projU_mulVec hq _ _).trans
      (residual_orthogonal hq hc i)
  · exact expect_congr rfl fun _ _ => dotProduct_comm _ _
  · exact (expect_congr rfl fun i _ => (dotProduct_projU_mulVec hq _ _).trans
      (residual_norm hq hc (a := i) ‹i ∈ S›)).trans (expect_const hs _)
  · exact back_base hq hc hs
  · exact back_adj hq hc hs
  · exact back_residual hq hc hs
  · exact back_residual_adj hq hc hs
  · exact back_self hq S

theorem Vfull_start (hs : S.Nonempty) (a d : Fin 5) (hd : d ≤ 1) :
    Vfull S a d = gram S a d := by
  have h₀ (i : Option K) : columns S i 0 = bS := rfl
  have h₁ (i : Option K) : columns S i 1 = ws := rfl
  rcases (show d = 0 ∨ d = 1 by omega) with rfl | rfl
  · simp only [Vfull, ResidualTree.gram, avgGram, of_apply, dotProduct, avgColumn, h₀,
      expect_const hs, expect_sum_comm, ← expect_mul]
  · simp only [Vfull, ResidualTree.gram, avgGram, of_apply, dotProduct, avgColumn, h₁,
      expect_const hs, expect_sum_comm, ← expect_mul]

include hq hc in
theorem avg_full (hs : S.Nonempty) :
    Vfull S = initial (cliqueCp S) (fourthBias S) (altMean S) (H₆ S) (Vfull S 3 2)
      (Vfull S 4 2) (Vfull S 4 3) (Vfull S 4 4) := by
  have h (a d : Fin 5) (hd : d ≤ 1) := (Vfull_start hs a d hd).trans
    (congrArg (fun M => M a d) (gram_full hq hc hs))
  apply initial_eq
  · exact fun _ _ => dotProduct_comm _ _
  all_goals first | exact h _ _ (by decide) | rfl |
    (change avgColumn S 3 ⬝ᵥ avgColumn S 3 = avgColumn S 2 ⬝ᵥ avgColumn S 2
     rw [avg_fourth_U, dotProduct_projU_mulVec hq])

include hq hc in
theorem Aex_eq (hs : S.Nonempty) :
    Aex S = gram S - inGram (cliqueCp S) (TwoCopies.scale S) (fourthBias S) (M₂ S) := by
  ext a d
  simp only [ResidualTree.gram, avgGram, Matrix.sub_apply, of_apply, along_split S,
    expect_add_distrib, along_column hq hc hs, add_sub_cancel_left]
  rfl

include hq hc in
theorem Dex_eq (hs : S.Nonempty) :
    Dex S = Vfull S - inGram (cliqueCp S) (TwoCopies.scale S) (fourthBias S) (M₁ S) := by
  ext a d
  simp only [Vfull, Matrix.sub_apply, of_apply, along_split S, along_avg hq hc hs,
    add_sub_cancel_left]
  rfl

end

end Paley.Higher.ExchangeTree
