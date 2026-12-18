/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.WideSignedComparison

import Mathlib.Tactic

/-!
Rational verification of the twelve-coordinate pencil
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Higher.WideCert

open Paley.FreeProb Rows7To12ModelComparisonsPush
open Paley.Tree Paley.Tree.Cholesky SignedLines Finset
open scoped RealInnerProductSpace

noncomputable section

variable (ho : Rows6To23.OpenWordCancellationStmt)

open PairCert (Vec Mat mode mode_zero mode_one scalar sideValue affine
  offLine combo_op cut delta timesShift)

open Matrix

def realMat {n : ℕ} (A : Mat ℚ n) : Square n := A.map (Rat.cast : ℚ → ℝ)

private theorem append_cast {n m : ℕ} (f : Fin n → ℚ) (g : Fin m → ℚ) (i : Fin (n + m)) :
    ((Fin.append f g i : ℚ) : ℝ) = Fin.append (fun j => (f j : ℝ)) (fun j => (g j : ℝ)) i := by
  induction i using Fin.addCases <;> simp

theorem real_blocks (C : Mat ℚ 4) (M : Mat ℚ 8) :
    realMat (blocks C M) = blocks (realMat C) (realMat M) := by
  ext i j
  change Fin (4 + 8) at i
  induction i using Fin.addCases <;>
    simp only [blocks, realMat, Matrix.map_apply, of_apply, Fin.append_left, Fin.append_right,
      append_cast, Rat.cast_zero] <;> rfl

theorem real_slab (C : Mat ℚ 4) (M : Mat ℚ 8) (f : Fin 4 → ℚ) (g : Fin 8 → ℚ) :
    realMat (slab C M f g) = slab (realMat C) (realMat M)
      (fun i => (f i : ℝ)) (fun j => (g j : ℝ)) := by
  ext i j
  have h : ((blocks C M i j : ℚ) : ℝ) = blocks (realMat C) (realMat M) i j :=
    congrArg (fun m => m i j) (real_blocks C M)
  simp only [slab, realMat, Matrix.map_apply, of_apply, Rat.cast_add, apply_ite (Rat.cast : ℚ → ℝ),
    Rat.cast_zero, append_cast, h]

theorem real_direction (m : ℕ) (c γ u v : ℚ) (F : Fin 7 → ℕ → ℚ) (k : ℕ) :
    (fun i => ((direction m c γ u v F k i : ℚ) : ℝ)) =
      direction m (c : ℝ) γ u v (fun a i => (F a i : ℝ)) k := by
  funext i
  fin_cases i <;> simp [direction, twice, shift, timesShift, cut, delta,
    apply_ite (Rat.cast : ℚ → ℝ)]

theorem real_side (m : ℕ) (c : ℚ) (C : ℕ → Mat ℚ 4) (M : Mat ℚ 8)
    (F : Fin 7 → ℕ → ℚ) (γ u v : ℚ) (k : ℕ) :
    realMat (side m c C M F γ u v k) =
      side m (c : ℝ) (fun k => realMat (C k)) (realMat M)
        (fun i j => (F i j : ℝ)) γ u v k := by
  rw [side, real_slab, side, real_direction]
  have h {n : ℕ} : realMat (0 : Mat ℚ n) = 0 := by ext; simp [realMat]
  simp only [apply_ite realMat, h, cut, apply_ite (Rat.cast : ℚ → ℝ), Rat.cast_zero]

namespace Spec

def real (p : Spec ℚ) : Spec ℝ :=
  ⟨p.c, p.γ, p.u, p.v, p.ρ, fun k => realMat (p.D k), fun k => realMat (p.T k),
    realMat p.U, realMat p.M, fun i k => p.f i k, fun i k => p.l i k⟩

theorem real_leading (p : Spec ℚ) (m k : ℕ) :
    p.real.leading m k = realMat (p.leading m k) := by
  have hh (i : ℕ) : realMat (p.D i + p.T i) = p.real.D i + p.real.T i := by
    ext; simp [realMat, real]
  rw [leading, leading, real_side, Rat.cast_zero]
  simp_rw [hh]
  rfl

theorem real_coupling (p : Spec ℚ) (m k : ℕ) :
    p.real.coupling m k = realMat (p.coupling m k) := by
  have hn (A : Mat ℚ 12) : realMat (-A) = -realMat A := by ext; simp [realMat]
  have hz : realMat (0 : Mat ℚ 8) = 0 := by ext; simp [realMat]
  have hh (i : ℕ) : realMat (constant p.U i) = constant p.real.U i := by
    unfold constant
    split <;> ext <;> simp [realMat, real]
  rw [coupling, coupling, hn, real_side, hz]
  simp_rw [hh]
  rfl

theorem real_charge (p : Spec ℚ) (m k : ℕ) :
    p.real.charge m k = realMat (p.charge m k) := by
  have h : realMat (p.ρ • (1 : Mat ℚ 8)) = p.real.ρ • (1 : Square 8) := by
    ext i j
    simp [realMat, real, Matrix.one_apply, apply_ite (Rat.cast : ℚ → ℝ)]
  rw [charge, charge, real_side, h]
  simp only [Pi.zero_apply, Rat.cast_zero]
  rfl

end Spec

abbrev Matches (q : ℤ) (A : Mat ℚ 12) (X : Table) :=
  ∀ i j : Fin 12, A i j = (X i j : ℚ) / q ∧ X i j = X j i

theorem lift_matches {q : ℤ} {A : Mat ℚ 12} {X : Table} (h : Matches q A X) :
    (realMat A).IsSymm ∧ realMat A = scaled 12 X q := by
  constructor
  · refine Matrix.IsSymm.ext fun i j => ?_
    simp only [realMat, Matrix.map_apply, (h i j).1, (h j i).1, (h i j).2]
  · ext i j
    simp only [realMat, Matrix.map_apply, (h i j).1, Rat.cast_div, Rat.cast_intCast,
      scaled, Matrix.of_apply]

theorem Spec.verify {p : Spec ℚ} {m : ℕ} {q : ℤ} {A B T : ℕ → Table}
    (h : 0 < m ∧ 0 ≤ p.ρ) (hm : (realMat p.M).PosDef)
    (he : ∀ k : Fin (m + 2), Matches q (p.leading m k) (A k) ∧
      Matches q (p.coupling m k) (B k) ∧ Matches q (p.charge m k) (T k))
    (ht : ∀ s ∈ Set.Icc (-1 : ℝ) 1, (poly 12 (m + 1) q T s).PosDef)
    (hc : ∀ s ∈ Set.Icc (-1 : ℝ) 1,
      (chain (poly 12 (m + 1) q A s) (poly 12 (m + 1) q B s) (poly 12 (m + 1) q T s)).PosDef) :
    p.real.Valid m := by
  refine ⟨h.1, hm, ?_, ?_, ?_⟩
  · change 0 ≤ (p.ρ : ℝ)
    exact_mod_cast h.2
  · intro k
    rw [real_leading, real_coupling, real_charge]
    exact ⟨(lift_matches (he k).1).1, (lift_matches (he k).2.1).1, (lift_matches (he k).2.2).1⟩
  · intro s hs
    simp only [real_leading, real_coupling, real_charge,
      fun k => (lift_matches (he k).1).2, fun k => (lift_matches (he k).2.1).2,
      fun k => (lift_matches (he k).2.2).2]
    exact ⟨ht s hs, hc s hs⟩

end

end Paley.Higher.WideCert
