/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.QuarticSampling

import Mathlib.Tactic

/-!
Reindexing all six pairs by their common mark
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

local notation "yq" => ((1 : ℝ) / Real.sqrt (Fintype.card K : ℝ))

open SignedLines

open PairCert.Row15 Rows7To12ModelComparisonsPush

open Rows9And11And12OutlierSectorBridge

omit [Field K] [Fintype K] [DecidableEq K] in
theorem six_means (S : Finset (Option K)) (f : Option K → Option K → Option K → ℝ) :
    (𝔼 x ∈ S, 𝔼 y ∈ S, 𝔼 z ∈ S,
      1/6 * ((f x y z + f y x z + f z x y) + (f x z y + f y z x + f z y x))) =
      𝔼 x ∈ S, 𝔼 y ∈ S, 𝔼 z ∈ S, f x y z := by
  have h := three_means S f
  have g := three_means S (fun x y z => f x z y)
  have e (x : Option K) : (𝔼 y ∈ S, 𝔼 z ∈ S, f x z y) = 𝔼 z ∈ S, 𝔼 y ∈ S, f x z y :=
    expect_comm _ _ _
  simp only [← mul_expect, expect_add_distrib, e] at h g ⊢
  linarith

def repeated (S : Finset (Option K)) (i j : Option K) :=
  twoSign S i j ⬝ᵥ U *ᵥ twoSign S i j

def nearValue (S : Finset (Option K)) (i j k : Option K) :=
  middle (signPair S i j) (twoSign S i j) (twoSign S i k)

def endValue (S : Finset (Option K)) (i j k : Option K) :=
  middle (signPair S j k) (twoSign S i j) (twoSign S i k)

theorem repeated_mean (hs : S.Nonempty) :
    altMean S = 𝔼 i ∈ S, 𝔼 j ∈ S, repeated S i j := by
  have he (x y z : Option K) :
      altEdges (fullColumn S (x,y,z)) =
        1/3 * (repeated S y z + repeated S x z + repeated S x y) := by
    rw [altEdges, Fin.sum_univ_three]
    rfl
  rw [altMean, ← marks_eq_expect S (fun x y z => altEdges (fullColumn S (x,y,z)))]
  simp only [he, ← mul_expect, expect_add_distrib, expect_const hs]
  ring

theorem near_mean (S : Finset (Option K)) :
    fourMean S (fun i _ => i) = 𝔼 i ∈ S, 𝔼 j ∈ S, 𝔼 k ∈ S, nearValue S i j k := by
  rw [fourMean, ← marks_eq_expect S (fun x y z =>
    fourEdges (fun i _ => i) (filled S (x,y,z)) (fullColumn S (x,y,z))),
    ← six_means S (nearValue S)]
  refine expect_congr rfl fun x _ => expect_congr rfl fun y _ => expect_congr rfl fun z _ => ?_
  have ha : fullColumn S (x,y,z) 0 = twoSign S y z := rfl
  have hb : fullColumn S (x,y,z) 1 = twoSign S x z := rfl
  have hd : fullColumn S (x,y,z) 2 = twoSign S x y := rfl
  have fa : filled S (x,y,z) 0 = signPair S y z := rfl
  have fb : filled S (x,y,z) 1 = signPair S x z := rfl
  have fd : filled S (x,y,z) 2 = signPair S x y := rfl
  simp (config := { decide := true }) only [fourEdges, Fin.sum_univ_three,
    ha, hb, hd, fa, fb, fd, nearValue, ite_true, ite_false, zero_add, add_zero]
  rw [twoSign_swap S y x, twoSign_swap S z x, twoSign_swap S z y,
    signPair_swap S y x, signPair_swap S z x, signPair_swap S z y]
  ring

theorem end_mean (S : Finset (Option K)) :
    fourMean S third = 𝔼 i ∈ S, 𝔼 j ∈ S, 𝔼 k ∈ S, endValue S i j k := by
  rw [fourMean, ← marks_eq_expect S (fun x y z =>
    fourEdges third (filled S (x,y,z)) (fullColumn S (x,y,z))),
    ← six_means S (endValue S)]
  refine expect_congr rfl fun x _ => expect_congr rfl fun y _ => expect_congr rfl fun z _ => ?_
  have ha : fullColumn S (x,y,z) 0 = twoSign S y z := rfl
  have hb : fullColumn S (x,y,z) 1 = twoSign S x z := rfl
  have hd : fullColumn S (x,y,z) 2 = twoSign S x y := rfl
  have fa : filled S (x,y,z) 0 = signPair S y z := rfl
  have fb : filled S (x,y,z) 1 = signPair S x z := rfl
  have fd : filled S (x,y,z) 2 = signPair S x y := rfl
  simp (config := { decide := true }) only [fourEdges, Fin.sum_univ_three,
    show third 0 1 = 2 from rfl, show third 1 0 = 2 from rfl, show third 0 2 = 1 from rfl,
    show third 2 0 = 1 from rfl, show third 1 2 = 0 from rfl, show third 2 1 = 0 from rfl,
    ha, hb, hd, fa, fb, fd, endValue, ite_true, ite_false, zero_add, add_zero]
  rw [twoSign_swap S y x, twoSign_swap S z x, twoSign_swap S z y,
    signPair_swap S y x, signPair_swap S z x, signPair_swap S z y]
  ring

end

end Paley.Higher.ResidualTree
