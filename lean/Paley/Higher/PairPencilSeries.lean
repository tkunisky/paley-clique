/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.PairWaves

import Mathlib.Tactic

/-!
# The signed pencil on a complete line

Rotate each line to the reference pair. The matrix comparison holds at every
cosine, so the two opposing walks may now be substituted for that variable.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Higher.PairCert

open Paley.FreeProb Rows7To12ModelComparisonsPush
open Paley.Tree Paley.Tree.Cholesky SignedLines Finset
open scoped RealInnerProductSpace

noncomputable section

variable (ho : Rows6To23.OpenWordCancellationStmt)

open Paley.Arithmetic.AppendixAAdmissible

variable {d : ℕ}

def offLine (a : Axis) : Op ho := 1 - axisQ ho a

theorem offLine_eq (a : Axis) :
    offLine ho a = reindex ho (frame a) (lineAway ho) := by
  rw [offLine, axisQ, lineStart, reindex, mul_sub, sub_mul, mul_one, act_cancel,
    sub_sub_cancel, reindex]

theorem offLine_symm (a : Axis) : SymOp (offLine ho a) := by
  rw [offLine_eq]
  exact reindex_symm ho _ (lineAway_proj ho).symm

theorem offLine_commutes {a : Axis} {i : Color} (h : Along a i) :
    Commute (offLine ho a) (step ho i) :=
  (Commute.one_left _).sub_left (axisQ_commutes ho h)

theorem pencil_eval {A B T : Square 5} (ht : T.PosDef) (hs : (chain A B T).PosDef)
    (a : Axis) (x : Vec ho 5) :
    0 ≤ evalForm ho A 1 x - evalForm ho B (lineMean ho a) x -
      evalForm ho T (offLine ho a) x := by
  let y : Column 5 (Space ho) := WithLp.toLp 2 (fun i => act ho (detPathAdj (frame a)) (x i))
  have he : diagAct 1 y = y := by ext i; rfl
  have eq (M : Square 5) (L : Op ho) :
      evalForm ho M (reindex ho (frame a) L) x =
        ⟪y, matrixLift M (diagAct L y)⟫ := by
    rw [← evalForm_inner]
    simp only [evalForm, reindex_inner, y]
  have hu : reindex ho (frame a) 1 = 1 := by rw [reindex, mul_one, act_cancel]
  rw [lineMean, offLine_eq, eq, eq, ← hu, eq, he]
  exact sub_nonneg.mpr (pointwise ho ht hs y)

variable {ho}

def chord (a : Axis) (A B T : Square 5) : LinearMap.BilinForm ℝ (Vec ho 5) :=
  pairing A 1 - pairing B (lineMean ho a) - pairing T (offLine ho a)

theorem chord_apply (a : Axis) (A B T : Square 5) (x y : Vec ho 5) :
    chord a A B T x y = pairing A 1 x y - pairing B (lineMean ho a) x y -
      pairing T (offLine ho a) x y := rfl

theorem chord_symm (a : Axis) {A B T : Square 5}
    (h : A.IsSymm ∧ B.IsSymm ∧ T.IsSymm) (x y : Vec ho 5) :
    chord a A B T x y = chord a A B T y x := by
  have h1 : SymOp (1 : Op ho) := fun _ _ => rfl
  rw [chord_apply, chord_apply a A B T y, pairing_symm h.1 h1 x y,
    pairing_symm h.2.1 (lineMean_symm ho a) x y, pairing_symm h.2.2 (offLine_symm ho a) x y]

theorem chord_step {a : Axis} {i : Color} (h : Along a i) (A B T : Square 5) (x y : Vec ho 5) :
    chord a A B T (stepVec i x) (stepVec i y) = chord a A B T x y := by
  rw [chord_apply, chord_apply a A B T x, pairing_stepVec _ (Commute.one_left _),
    pairing_stepVec _ (lineMean_commutes ho h), pairing_stepVec _ (offLine_commutes ho h)]

variable (ho)

def lineSeries (a : Axis) (A : Fin (d + 1) → Square 5) (L : Op ho) (x : Vec ho 5) :=
  series ho (first a) (second a) A L x

theorem pencil_series (A B T : Fin (d + 1) → Square 5)
    (hsym : ∀ k, (A k).IsSymm ∧ (B k).IsSymm ∧ (T k).IsSymm)
    (hp : ∀ s ∈ Set.Icc (-1 : ℝ) 1, (chebEval d T s).PosDef ∧
      (chain (chebEval d A s) (chebEval d B s) (chebEval d T s)).PosDef)
    (a : Axis) (x : Vec ho 5) :
    0 ≤ lineSeries ho a A 1 x - lineSeries ho a B (lineMean ho a) x -
      lineSeries ho a T (offLine ho a) x := by
  let F := fun k => chord (ho := ho) a (A k) (B k) (T k)
  have h (θ : ℝ) (y : Vec ho 5) :
      0 ≤ ∑ k : Fin (d + 1), SignedLines.phase k θ * F k y y := by
    simp only [F, chord_apply, mul_sub, sum_sub_distrib]
    rw [eval_cheb, eval_cheb, eval_cheb]
    obtain ⟨ht,hs⟩ := hp (Real.cos θ) ⟨Real.neg_one_le_cos θ, Real.cos_le_one θ⟩
    exact pencil_eval ho ht hs a y
  have hi := (along_iff a (first a)).mpr (.inl rfl)
  have hj := (along_iff a (second a)).mpr (.inr rfl)
  have e := oscillate F (fun k => chord_symm a (hsym k)) h _ _
    (fun _ => chord_step hi _ _ _) (fun _ => chord_step hj _ _ _) x
  simp only [F, chord_apply, sum_add_distrib, sum_sub_distrib] at e
  simp only [lineSeries, series_eq, sum_add_distrib]
  linarith only [e]

end

end Paley.Higher.PairCert
