/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.ProductRationalLedger

import Mathlib.Tactic

/-!
Read the univariate pencil at a fixed value of the cubic multiplier.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Higher.FourAxis.ProductRule

open Matrix Finset Paley.Tree Paley.Tree.Cholesky
open WideCert (Matches lift_matches realMat poly Spec chain)
open WideCert.Spec (real_leading real_coupling real_charge)

noncomputable section

def account (q : ℤ) (D : ℕ → Table) (k : ℕ) : PairCert.Mat ℚ 12 :=
  of fun i j => (D k i j : ℚ) / q

abbrev Allocation (m : ℕ) (M : ℕ → PairCert.Mat ℚ 12) (s : ℝ) :=
  chebEval (m + 1) (fun k => realMat (M k)) s

theorem account_eval (m : ℕ) (q : ℤ) (D : ℕ → Table) (s : ℝ) :
    poly 12 (m + 1) q D s = Allocation m (account q D) s := by
  unfold poly Allocation
  congr 1
  funext k
  ext i j
  simp [realMat, account, scaled]

def lineAt (w g : Spec ℚ) (m : ℕ) (z : ℚ) (k : ℕ) : PairCert.Mat ℚ 12 :=
  w.leading m k - z • g.coupling m k

theorem real_line (w g : Spec ℚ) (m : ℕ) (z : ℚ) (k : ℕ) :
    realMat (lineAt w g m z k) = w.real.leading m k - (z : ℝ) • g.real.coupling m k := by
  rw [real_leading, real_coupling]
  ext i j
  simp [realMat, lineAt]

theorem line_poly {w g : Spec ℚ} {m : ℕ} {z : ℚ} {q : ℤ} {A : ℕ → Table}
    (h : ∀ k : Fin (m + 2), Matches q (lineAt w g m z k) (A k)) (s : ℝ) :
    poly 12 (m + 1) q A s =
      chebEval (m + 1) (fun k => w.real.leading m k) s +
        (z : ℝ) • (-chebEval (m + 1) (fun k => g.real.coupling m k) s) := by
  have eq (k : Fin (m + 2)) := (lift_matches (h k)).2.symm
  simp only [poly, chebEval, eq, real_line, smul_sub, sum_sub_distrib, smul_neg,
    ← sub_eq_add_neg, Finset.smul_sum]
  simp only [smul_comm (z : ℝ)]

abbrev MatchNode (w g : Spec ℚ) (m : ℕ) (i : Fin 4) (q : ℤ) (A B : ℕ → Table) :=
  ∀ k : Fin (m + 2), Matches q (lineAt w g m (loc ℚ i) k) (A k) ∧
    Matches q (w.coupling m k) (B k)

abbrev NodeCheck (w g : Spec ℝ) (m : ℕ) (i : Fin 4) (M : ℕ → PairCert.Mat ℚ 12) :=
  ∀ s ∈ Set.Icc (-1 : ℝ) 1, (Allocation m M s).PosDef ∧
    (chain (chebEval (m + 1) (fun k => w.leading m k) s +
      loc ℝ i • (-chebEval (m + 1) (fun k => g.coupling m k) s))
        (chebEval (m + 1) (fun k => w.coupling m k) s) (Allocation m M s)).PosDef

theorem node_check {w g : Spec ℚ} {m : ℕ} {i : Fin 4} {q : ℤ} {A B T : ℕ → Table}
    (h : MatchNode w g m i q A B)
    (ht : ∀ s ∈ Set.Icc (-1 : ℝ) 1, (poly 12 (m + 1) q T s).PosDef)
    (hc : ∀ s ∈ Set.Icc (-1 : ℝ) 1,
      (chain (poly 12 (m + 1) q A s) (poly 12 (m + 1) q B s) (poly 12 (m + 1) q T s)).PosDef) :
    NodeCheck w.real g.real m i (account q T) := by
  intro s hs
  have hi := hc s hs
  rw [line_poly (fun k => (h k).1), real_loc, account_eval m q T] at hi
  rw [← account_eval]
  refine ⟨ht s hs, ?_⟩
  rw [account_eval m q T]
  simp only [real_coupling, fun k => (lift_matches (h k).2).2] at hi ⊢
  exact hi

end

end Paley.Higher.FourAxis.ProductRule
