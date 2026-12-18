/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.ExchangeGramPositivity

import Mathlib.Tactic

/-!
All four exterior Gram forms with independent sampling and padded marks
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

def Aex (S : Finset (Option K)) :=
  Matrix.of fun a d => 𝔼 i ∈ S, along Sᶜ (columns S i a) (columns S i d)

def Dex (S : Finset (Option K)) :=
  Matrix.of fun a d => along Sᶜ (avgColumn S a) (avgColumn S d)

def Tex (S : Finset (Option K)) :=
  Matrix.of fun a d => ∑ z ∈ Sᶜ, 𝔼 i ∈ S,
    C i z * bias S z * columns S i a z * columns S i d z

def twistColumn (S : Finset (Option K)) (a : Fin 5) (z : Option K) :=
  𝔼 i ∈ S, C i z * columns S i a z

def Lex (S : Finset (Option K)) :=
  Matrix.of fun a d => along Sᶜ (twistColumn S a) (twistColumn S d)

def Eex (S : Finset (Option K)) := pairGram S Sᶜ (project S)

def test (S : Finset (Option K)) (x y : ℝ) (i j : Option K) (a : Fin 5) (z : Option K) :=
  projected (fun t => C t z) (fun t => columns S t a z) x y i j

include hq in
theorem test_gram (hs : S.Nonempty) {x y : ℝ} (hx : x ^ 2 = 1) (hy : y ^ 2 = 1) :
    pairGram S Sᶜ (test S x y) =
      Aex S + y • Dex S + x • Tex S + (x * y) • Lex S := by
  ext a d
  simp only [pairGram, test, along, Aex, Dex, Tex, Lex, avgColumn, bias, twistColumn,
    Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, of_apply, expect_sum_comm, Finset.mul_sum,
    ← sum_add_distrib]
  exact sum_congr rfl fun z hz => row_projection hs _ _ _
    (fun _ hi => projConfR_sq_eq_one_of_ne hq (ne_of_mem_of_not_mem hi (mem_compl.mp hz))) hx hy

include hq in
theorem positive_test (hs : S.Nonempty) {x y : ℝ} (hx : x ^ 2 = 1) (hy : y ^ 2 = 1) :
    Positive (Aex S + y • Dex S + x • Tex S + (x * y) • Lex S) := by
  rw [← test_gram hq hs hx hy]
  exact pos_pairGram _ _ _

theorem positive_D (S : Finset (Option K)) : Positive (Dex S) := pos_gram _ _

theorem positive_L (S : Finset (Option K)) : Positive (Lex S) := pos_gram _ _

include hq in
theorem positive_plus (hs : S.Nonempty) : Positive (Aex S + Dex S - Tex S - Lex S) := by
  simpa only [neg_one_smul, one_smul, mul_one, sub_eq_add_neg] using
    positive_test hq hs (x := -1) (y := 1) (by norm_num) (by norm_num)

include hq in
theorem positive_minus (hs : S.Nonempty) : Positive (Aex S - Dex S + Tex S - Lex S) := by
  simpa only [neg_one_smul, one_smul, one_mul, sub_eq_add_neg] using
    positive_test hq hs (x := 1) (y := -1) (by norm_num) (by norm_num)

include hq in
theorem positive_odd (hs : S.Nonempty) : Positive (Aex S - Dex S - Tex S + Lex S) := by
  simpa only [neg_one_smul, one_smul, neg_mul_neg, one_mul, sub_eq_add_neg] using
    positive_test hq hs (x := -1) (y := -1) (by norm_num) (by norm_num)

include hq in
theorem positive_AD (hs : S.Nonempty) : Positive (Aex S - Dex S) := by
  have h := ((positive_minus hq hs).add (positive_odd hq hs)).smul
    (show 0 ≤ (1/2 : ℝ) by norm_num)
  convert h using 1
  module

include hq in
theorem positive_AL (hs : S.Nonempty) : Positive (Aex S - Lex S) := by
  have h := ((positive_minus hq hs).add (positive_plus hq hs)).smul
    (show 0 ≤ (1/2 : ℝ) by norm_num)
  convert h using 1
  module

include hq in
theorem Eex_eq (hs : S.Nonempty) :
    Eex S = (1/4 : ℝ) • (Aex S + Dex S + Tex S + Lex S) := by
  have h := test_gram hq hs (x := 1) (y := 1) (by norm_num) (by norm_num)
  simp only [one_mul, one_smul] at h
  rw [← h]
  ext a d
  simp only [Eex, pairGram, along, Matrix.smul_apply, smul_eq_mul, of_apply,
    mul_expect, Finset.mul_sum]
  refine expect_congr rfl fun i _ => expect_congr rfl fun j _ => sum_congr rfl fun z hz => ?_
  simp only [project, hold, Pi.mul_apply, Pi.smul_apply, smul_eq_mul, Pi.add_apply, test,
    projected, keep, signPair, mem_compl.mp hz, ↓reduceIte]
  ring

end

end Paley.Higher.ExchangeTree
