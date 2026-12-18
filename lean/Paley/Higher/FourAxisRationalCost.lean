/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.FourAxisSignedCost
public import Paley.Higher.WideRationalPencil

import Mathlib.Tactic

/-!
Removing the fee affects only the constant coefficient at the first input.
The endpoint tests are obtained by adding scalar multiples of the coupling.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Higher.FourAxis

open Matrix Finset Paley.Tree Paley.Tree.Cholesky
open WideCert (Matches lift_matches realMat poly Spec chain)
open WideCert.Spec (real_leading real_coupling real_charge)

noncomputable section

def changeAt (w : Spec ℚ) (m : ℕ) (p z : ℚ) (k : ℕ) : PairCert.Mat ℚ 12 :=
  w.leading m k - Matrix.of (fun i j => if k = 0 ∧ i = 0 ∧ j = 0 then p else 0) +
    z • w.coupling m k

theorem real_change (w : Spec ℚ) (m : ℕ) (p z : ℚ) (k : ℕ) :
    realMat (changeAt w m p z k) =
      w.real.leading m k - (if k = 0 then fee p else 0) + (z : ℝ) • w.real.coupling m k := by
  rw [real_leading, real_coupling]
  ext i j
  by_cases hk : k = 0 <;>
    simp [changeAt, realMat, fee, hk, apply_ite (Rat.cast : ℚ → ℝ)]

theorem fee_symm (p : ℝ) : (fee p).IsSymm := by
  apply Matrix.IsSymm.ext
  intro i j
  simp [fee, and_comm]

theorem changed_symm {w : Spec ℚ} {m k : ℕ} {p : ℚ}
    (h : (realMat (changeAt w m p 0 k)).IsSymm) : (w.real.leading m k).IsSymm := by
  rw [real_change, Rat.cast_zero, zero_smul, add_zero] at h
  have hh : (if k = 0 then fee p else 0).IsSymm := by
    split
    · exact fee_symm _
    exact Matrix.isSymm_zero
  simpa only [sub_add_cancel] using h.add hh

theorem change_poly {w : Spec ℚ} {m : ℕ} {p z : ℚ} {q : ℤ} {A : ℕ → Table}
    (h : ∀ k : Fin (m + 2), Matches q (changeAt w m p z k) (A k)) (s : ℝ) :
    poly 12 (m+1) q A s =
      chebEval (m+1) (fun k => w.real.leading m k) s - fee p +
      (z : ℝ) • chebEval (m+1) (fun k => w.real.coupling m k) s := by
  have eq (k : Fin (m+2)) := (lift_matches (h k)).2.symm
  simp only [poly, chebEval, eq, real_change, smul_add, smul_sub, sum_add_distrib,
    sum_sub_distrib, smul_ite, smul_zero, Fin.val_eq_zero_iff, sum_ite_eq', mem_univ,
    ite_true, Fin.val_zero, chebHalf, one_smul, Finset.smul_sum]
  simp only [smul_comm (z : ℝ)]

end

end Paley.Higher.FourAxis
