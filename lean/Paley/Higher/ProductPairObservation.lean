/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.ProductPairTriple
public import Paley.Higher.ExchangeTripleEmbedding

import Mathlib.Tactic

/-!
Chart states of all four probes as averages over ordered triples.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Higher.ProductPairs

open Paley.FreeProb Paley.Quartet Paley.Spectral Paley.Tree
open CliqueFrameArithmeticBridge Row12TwoCopyOperatorBridge Row12FromOpenWordBridge
open Row12AndRows911BulkMomentsPush FiveFaceCliqueBridge
open Paley.Arithmetic Row5SineDiagonalization ChartToOpenPathComparison
open Filter Topology Matrix Finset
open SignedLines
open scoped BigOperators
open Paley.Arithmetic AppendixAAdmissible AppendixAL2 AppendixAMellinStep
open MellinByConference MellinByConference.Curve.Convolution
open MellinByConference.Curve.Convolution.Vertex
open Row5RuleAndCenterClosing
open scoped Matrix
open AmalgamatedCentering Row10AndRow7OpenWordBridge Row5PunctureAndRuleCombinatorics
open FourAxis (Combo times promote runCombo)
open Row5SineSpaceModel Rows7To12FromOpenWordCascadePush Rows9And11And12OutlierSectorBridge
open Rows7To12ModelComparisonsPush
open TwoCopiesRowLimitBridge Row12DistinctTripleRepair
open ResidualTree Paley.Tree.Cholesky

noncomputable section

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
variable {S : Finset (Option K)} {T : Option K × Option K × Option K}

open Row12IndependentMarkBridge Row12SpectralTailAndAnchorBridge AppendixAAdmissible

local notation "C" => projConfR K
local notation "U" => projU K

variable (hq : Fintype.card K % 4 = 1)
variable (hc : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → projConfR K x y = 1)
variable (ht : T ∈ orderedTriples S)

open Row5DetAndAltOpenPaths Row5FiniteFieldChart

variable {i j : Option K} (hi : i ∈ S) (hj : j ∈ S)

def pairImage (S : Finset (Option K)) (i j : Option K) (p : PairWord) :=
  p.proj i j *ᵥ cliqueVec S

include hq hc hi hj in
theorem pairImage_bound (hn : 3 ≤ S.card) (p : PairWord) :
    Real.sqrt (pairImage S i j p ⬝ᵥ pairImage S i j p) ≤ p.bound := by
  have h := (p.on_pair hq hc hi hj hn).1.2 (cliqueVec S)
  rw [dotProduct_cliqueVec_self ⟨i,hi⟩, mul_one] at h
  exact (Real.sqrt_le_sqrt h).trans_eq (Real.sqrt_sq p.bound_nonneg)

include hq hc hi hj in
theorem pairImage_project (hn : 3 ≤ S.card) (p : PairWord) (v : Option K → ℝ) :
    pairImage S i j p ⬝ᵥ (pairProj i j *ᵥ v) = pairImage S i j p ⬝ᵥ v := by
  have he : (pairProj i j)ᵀ = pairProj i j := diagonal_transpose _
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, he, pairImage, Matrix.mulVec_mulVec,
    (p.on_pair hq hc hi hj hn).2.1]

def exactMean (c : ℝ) (S : Finset (Option K)) (p : PairWord) (a : PairInput) :=
  𝔼 t ∈ orderedTriples S, a.cut c S t ⬝ᵥ (p.proj t.1 t.2.1 *ᵥ cliqueVec (rest S t))

def restoredMean (c : ℝ) (S : Finset (Option K)) (p : PairWord) (a : PairInput) :=
  𝔼 t ∈ S ×ˢ S ×ˢ S, a.full c S t ⬝ᵥ pairImage S t.1 t.2.1 p

theorem test_state {l : ℕ} [Fact l.Prime] (hp : l % 4 = 1)
    {A : Finset (Option (ZMod l))} (hA : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → projConfR (ZMod l) x y = 1)
    (hn : 4 ≤ A.card) (c : ℝ) (p : PairWord) (a : PairInput) :
    state A (testInput c a p l) = exactMean c A p a := by
  have hq := card_zmod_mod_four l hp
  rw [testInput, mixed_state p hp A (a.equivariant hq c) (PairInput.unit.equivariant hq c),
    exactMean]
  refine expect_congr rfl fun t ht => ?_
  rw [tripleEmb_dot hq hA ht]
  exact congrArg₂ (· ⬝ᵥ ·) (a.embed hq hA ht hn c)
    (congrArg (p.proj t.1 t.2.1 *ᵥ ·) (PairInput.unit.embed hq hA ht hn c))

open SignedLines.PairInput (unit)

def squareMean (S : Finset (Option K)) (p : PairWord) :=
  𝔼 t ∈ orderedTriples S, ExchangeTree.cutSquare S t ⬝ᵥ (p.proj t.1 t.2.1 *ᵥ cliqueVec (rest S t))

open ExchangeTree (cutSquare triple_step)

theorem square_state (c : ℝ) {l : ℕ} [Fact l.Prime] (hp : l % 4 = 1)
    {A : Finset (Option (ZMod l))} (hA : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → projConfR (ZMod l) x y = 1)
    (hn : 4 ≤ A.card) (p : PairWord) :
    state A (basic c 3 p l) = squareMean A p := by
  have hq := card_zmod_mod_four _ hp
  have ha : SignedLines.Equivariant (ZMod l) (squareStep l) := by
    intro σ
    change _ * (localX (ZMod l) * localX (ZMod l)) = localX _ * localX _ * _
    rw [← Matrix.mul_assoc, equivariant_x hq, Matrix.mul_assoc, equivariant_x hq,
      Matrix.mul_assoc]
  change state A (p.mixed squareStep (PairInput.unit.fam c) l) = _
  rw [mixed_state p hp A ha (PairInput.unit.equivariant hq c), squareMean]
  refine expect_congr rfl fun t ht => ?_
  rw [tripleEmb_dot hq hA ht]
  refine congrArg₂ (· ⬝ᵥ ·) ?_ (congrArg (p.proj t.1 t.2.1 *ᵥ ·)
    (PairInput.unit.embed hq hA ht hn c))
  change tripleEmb ht *ᵥ ((localX _ * localX _) *ᵥ _) = _
  rw [← mulVec_mulVec, triple_step hq hA ht, tripleEmb_adjacency hq hA ht hn]
  rfl

end

end Paley.Higher.ProductPairs
