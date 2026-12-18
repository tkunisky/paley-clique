/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.PairSignedComparison

import Mathlib.Tactic

/-!
# Exact matching of the rational pencil to the operator coefficients

Check the entries before scalar extension. The matrix certificates are attached
through their original integer tables and the same denominators.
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

open Matrix

def realMat {n : ℕ} (A : Mat ℚ n) : Square n := A.map (Rat.cast : ℚ → ℝ)

theorem real_slab (C : Mat ℚ 3) (M : Mat ℚ 2) (e f g u : ℚ) :
    realMat (slab C M e f g u) = slab (realMat C) (realMat M) (e : ℝ) f g u := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [realMat, slab]

theorem real_side (m : ℕ) (c : ℚ) (C : ℕ → Mat ℚ 3) (M : Mat ℚ 2)
    (f g : ℕ → ℚ) (γ : ℚ) (k : ℕ) :
    realMat (side m c C M f g γ k) =
      side m (c : ℝ) (fun k => realMat (C k)) (realMat M)
        (fun j => (f j : ℝ)) (fun j => (g j : ℝ)) γ k := by
  rw [side, real_slab, side]
  have h {n : ℕ} : realMat (0 : Mat ℚ n) = 0 := by ext; simp [realMat]
  simp only [apply_ite realMat, h, timesShift, extra, cut, delta, Rat.cast_sum, Rat.cast_add,
    Rat.cast_mul, Rat.cast_ofNat, apply_ite (Rat.cast : ℚ → ℝ), Rat.cast_zero]

namespace Spec

def real (p : Spec ℚ) : Spec ℝ :=
  ⟨p.c, p.γ, p.ρ, p.a, p.b, p.d, fun k => realMat (p.D k),
    fun k => realMat (p.T k), realMat p.U,
    fun k => p.f k, fun k => p.g k, fun k => p.l k, fun k => p.r k⟩

theorem real_leading (p : Spec ℚ) (m k : ℕ) :
    p.real.leading m k = realMat (p.leading m k) := by
  have e : realMat p.mass = p.real.mass := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [mass, realMat, real]
  have hh (i : ℕ) : realMat (p.D i + p.T i) = p.real.D i + p.real.T i := by
    ext; simp [realMat, real]
  rw [leading, leading, real_side, e, Rat.cast_zero]
  simp_rw [hh]
  rfl

theorem real_coupling (p : Spec ℚ) (m k : ℕ) :
    p.real.coupling m k = realMat (p.coupling m k) := by
  have hn (A : Mat ℚ 5) : realMat (-A) = -realMat A := by ext; simp [realMat]
  have hz : realMat (0 : Mat ℚ 2) = 0 := by ext; simp [realMat]
  have hh (i : ℕ) : realMat (constant p.U i) = constant p.real.U i := by
    unfold constant
    split <;> ext <;> simp [realMat, real]
  rw [coupling, coupling, hn, real_side, hz]
  simp_rw [hh]
  rfl

theorem real_charge (p : Spec ℚ) (m k : ℕ) :
    p.real.charge m k = realMat (p.charge m k) := by
  have h : realMat (p.ρ • (1 : Mat ℚ 2)) = p.real.ρ • (1 : Square 2) := by
    ext i j
    simp [realMat, real, Matrix.one_apply, apply_ite (Rat.cast : ℚ → ℝ)]
  rw [charge, charge, real_side, h]
  simp only [Pi.zero_apply, Rat.cast_zero]
  rfl

end Spec

abbrev Matches (q : ℤ) (A : Mat ℚ 5) (X : Table) :=
  ∀ i j : Fin 5, A i j = (X i j : ℚ) / q ∧ X i j = X j i

theorem lift_matches {q : ℤ} {A : Mat ℚ 5} {X : Table} (h : Matches q A X) :
    (realMat A).IsSymm ∧ realMat A = scaled 5 X q := by
  constructor
  · refine Matrix.IsSymm.ext fun i j => ?_
    simp only [realMat, Matrix.map_apply, (h i j).1, (h j i).1, (h i j).2]
  · ext i j
    simp only [realMat, Matrix.map_apply, (h i j).1, Rat.cast_div, Rat.cast_intCast,
      scaled, Matrix.of_apply]

theorem Spec.verify {p : Spec ℚ} {m : ℕ} {q : ℤ} {A B T : ℕ → Table}
    (h : 0 < m ∧ 0 < p.a ∧ 0 < p.a * p.d - p.b ^ 2 ∧ 0 ≤ p.ρ)
    (he : ∀ k : Fin (m + 2), Matches q (p.leading m k) (A k) ∧
      Matches q (p.coupling m k) (B k) ∧ Matches q (p.charge m k) (T k))
    (ht : ∀ s ∈ Set.Icc (-1 : ℝ) 1, (poly 5 (m + 1) q T s).PosDef)
    (hc : ∀ s ∈ Set.Icc (-1 : ℝ) 1,
      (chain (poly 5 (m + 1) q A s) (poly 5 (m + 1) q B s) (poly 5 (m + 1) q T s)).PosDef) :
    p.real.Valid m := by
  refine ⟨h.1, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · change 0 < (p.a : ℝ)
    exact_mod_cast h.2.1
  · change 0 < (p.a : ℝ) * p.d - (p.b : ℝ) ^ 2
    exact_mod_cast h.2.2.1
  · change 0 ≤ (p.ρ : ℝ)
    exact_mod_cast h.2.2.2
  · intro k
    rw [real_leading, real_coupling, real_charge]
    exact ⟨(lift_matches (he k).1).1, (lift_matches (he k).2.1).1, (lift_matches (he k).2.2).1⟩
  · intro s hs
    simp only [real_leading, real_coupling, real_charge,
      fun k => (lift_matches (he k).1).2, fun k => (lift_matches (he k).2.1).2,
      fun k => (lift_matches (he k).2.2).2]
    exact ⟨ht s hs, hc s hs⟩

end

end Paley.Higher.PairCert
