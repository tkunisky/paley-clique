/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.ProductPairWords

import Mathlib.Tactic

/-!
Bounds, support and adjoints in the projective pair chart.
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

namespace PairWord

include hq hc ht in
theorem norm_proj (a : PairWord) : matOpNormLe (a.proj T.1 T.2.1) a.bound := by
  rw [← a.transport hq hc ht]
  exact PairExpr.norm_embed (pairEmb_isometry hq ht) (a.norm_square hq)

include hq in
theorem norm_combo (a : PairWord) : matOpNormLe (runCombo K hq a.combo) a.bound := by
  rw [← a.lift hq, torusExt]
  have h : ((sqEmb K)ᵀ)ᵀ * (sqEmb K)ᵀ = 1 := by
    rw [transpose_transpose, sqEmb_mul_transpose]
  simpa only [transpose_transpose] using PairExpr.norm_embed h (a.norm_square hq)

include hq hc ht in
theorem supported (a : PairWord) :
    pairProj T.1 T.2.1 * a.proj T.1 T.2.1 = a.proj T.1 T.2.1 ∧
    a.proj T.1 T.2.1 * pairProj T.1 T.2.1 = a.proj T.1 T.2.1 := by
  rw [← a.transport hq hc ht, ← pairEmb_range hq hc ht]
  constructor
  · simp only [← Matrix.mul_assoc, Matrix.mul_assoc (pairEmb ht) (pairEmb ht)ᵀ (pairEmb ht),
      pairEmb_isometry hq ht, Matrix.mul_one]
  · simp only [Matrix.mul_assoc, ← Matrix.mul_assoc (pairEmb ht)ᵀ (pairEmb ht) (pairEmb ht)ᵀ,
      pairEmb_isometry hq ht, Matrix.one_mul]

theorem proj_self (p : PairWord) (i : Option K) : p.proj i i = 0 := by
  have hp : pairProj i i = 0 := by ext; simp [pairProj, diagonal_apply, qPair]
  have h : cubePair i i = 0 := by rw [cubePair, hp, Matrix.zero_mul, Matrix.zero_mul]
  have g : squarePair i i = 0 := by rw [squarePair, hp, Matrix.zero_mul, Matrix.zero_mul]
  unfold proj
  induction p <;> simp_all only [eval, PairExpr.proj_self, Matrix.zero_mul, smul_zero, add_zero]

variable {i j : Option K} (hi : i ∈ S) (hj : j ∈ S)

include hq hc hi hj in
theorem on_pair (hn : 3 ≤ S.card) (p : PairWord) :
    matOpNormLe (p.proj i j) p.bound ∧
      pairProj i j * p.proj i j = p.proj i j ∧ p.proj i j * pairProj i j = p.proj i j := by
  by_cases hij : i = j
  · subst j
    rw [proj_self, Matrix.mul_zero, Matrix.zero_mul]
    refine ⟨⟨p.bound_nonneg,fun v => ?_⟩,rfl,rfl⟩
    rw [Matrix.zero_mulVec, zero_dotProduct]
    exact mul_nonneg (sq_nonneg _) (Quartet.dotProduct_self_nonneg v)
  obtain ⟨k,hk⟩ := choose_third hi hj hn hij
  exact ⟨p.norm_proj hq hc hk, p.supported hq hc hk⟩

def rev : PairWord → PairWord
  | .basic p => .basic p.rev
  | .cube => .cube
  | .centered => .centered
  | .scale r p => .scale r p.rev
  | .add p q => .add p.rev q.rev
  | .mul p q => .mul q.rev p.rev

def cross (p q : PairWord) := p.rev.mul q

include hq in
theorem adj_proj (i j : Option K) (p : PairWord) :
    p.rev.proj i j = (p.proj i j)ᵀ := by
  unfold proj
  induction p with
  | basic p => exact p.adj_proj hq i j
  | cube => exact (cubePair_symm i j).symm
  | centered => exact (squarePair_symm i j).symm
  | scale r p h => rw [rev, eval, eval, h, transpose_smul]
  | add p q h g => rw [rev, eval, eval, h, g, transpose_add]
  | mul p q h g => rw [rev, eval, eval, h, g, transpose_mul]

include hq in
theorem cross_dot (i j : Option K) (p q : PairWord) (u v : Option K → ℝ) :
    u ⬝ᵥ ((p.cross q).proj i j *ᵥ v) = (p.proj i j *ᵥ u) ⬝ᵥ (q.proj i j *ᵥ v) := by
  change u ⬝ᵥ ((p.rev.proj i j * q.proj i j) *ᵥ v) = _
  rw [adj_proj hq, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
    transpose_transpose]

end PairWord

end

end Paley.Higher.ProductPairs
