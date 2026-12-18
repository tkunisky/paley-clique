/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.ExchangeFourInputs

import Mathlib.Tactic

/-!
Two applications of the compressed conference operator in projective coordinates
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

include hq ht in
theorem triple_supported {z : Option K} (h : inTriple T z) :
    qPair T.1 T.2.1 z = 1 := by
  obtain ⟨hz, h₁, _⟩ := h
  rw [qPair, ite_eq_left]
  refine ⟨(anchors_mem ht).2.1,?_⟩
  rw [projConfR_symm hq T.2.1, h₁, projConfR_symm hq z, projConfR_sq_of_ne hq hz.symm]

include hq hc in
theorem triple_range (w : Option K → ℝ) :
    tripleEmb ht *ᵥ ((tripleEmb ht)ᵀ *ᵥ w) = selectTriple T w := by
  funext z
  by_cases hz : inTriple T z
  · rw [selectTriple, ite_eq_left hz]
    obtain ⟨x,rfl⟩ := (inTriple_iff hq hc ht z).mp hz
    rw [tripleEmb_apply]
    simp only [mulVec, dotProduct, transpose_apply, tripleEmb_entry, ite_mul, zero_mul,
      sum_ite_eq, mem_univ, ↓reduceIte, ← mul_assoc,
      projConfR_sq_of_ne hq (Ne.symm (chartInv_ne_anchors ht x).1), one_mul]
  rw [tripleEmb_zero hq hc ht hz, selectTriple, ite_eq_right hz]

include hq hc in
theorem triple_project (v : localSet K → ℝ) :
    pairProj T.1 T.2.1 *ᵥ (tripleEmb ht *ᵥ v) = tripleEmb ht *ᵥ v := by
  funext z
  rw [pairProj, mulVec_diagonal]
  by_cases hz : inTriple T z
  · rw [triple_supported hq ht hz, one_mul]
  rw [tripleEmb_zero hq hc ht hz, mul_zero]

include hq hc in
theorem triple_step (v : localSet K → ℝ) :
    tripleEmb ht *ᵥ (localX K *ᵥ v) =
      selectTriple T (U *ᵥ (tripleEmb ht *ᵥ v)) := by
  have e : (tripleEmb ht)ᵀ * pairAdj T.1 T.2.1 * tripleEmb ht = localX K :=
    tripleEmb_kernel hq hc ht .adj
  rw [← e, ← mulVec_mulVec, ← mulVec_mulVec, triple_range hq hc ht, pairAdj, ← mulVec_mulVec,
    ← mulVec_mulVec, triple_project hq hc ht]
  funext z
  simp only [selectTriple, pairProj, mulVec_diagonal]
  split
  · next hz => rw [triple_supported hq ht hz, one_mul]
  · rfl

def cutSquare (S : Finset (Option K)) (T : Option K × Option K × Option K) :=
  selectTriple T (U *ᵥ cutX S T)

def squareMean (S : Finset (Option K)) (p : PairExpr) :=
  𝔼 t ∈ orderedTriples S, cutSquare S t ⬝ᵥ (p.proj t.1 t.2.1 *ᵥ cliqueVec (rest S t))

theorem square_state {l : ℕ} [Fact l.Prime] (hp : l % 4 = 1)
    {A : Finset (Option (ZMod l))} (hA : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → projConfR (ZMod l) x y = 1)
    (hn : 4 ≤ A.card) (p : PairExpr) :
    state A (basic 3 p l) = squareMean A p := by
  have hq := card_zmod_mod_four _ hp
  have ha : SignedLines.Equivariant (ZMod l) (squareStep l) := by
    intro σ
    change _ * (localX (ZMod l) * localX (ZMod l)) = localX _ * localX _ * _
    rw [← Matrix.mul_assoc, equivariant_x hq, Matrix.mul_assoc, equivariant_x hq,
      Matrix.mul_assoc]
  change state A (p.mixed squareStep (PairInput.unit.fam c17) l) = _
  rw [mixed_state p hp A ha (PairInput.unit.equivariant hq c17), squareMean]
  refine expect_congr rfl fun t ht => ?_
  rw [tripleEmb_dot hq hA ht]
  refine congrArg₂ (· ⬝ᵥ ·) ?_ (congrArg (p.proj t.1 t.2.1 *ᵥ ·)
    (PairInput.unit.embed hq hA ht hn c17))
  change tripleEmb ht *ᵥ ((localX _ * localX _) *ᵥ _) = _
  rw [← mulVec_mulVec, triple_step hq hA ht, tripleEmb_adjacency hq hA ht hn]
  rfl

end

end Paley.Higher.ExchangeTree
