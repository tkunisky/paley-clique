/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.Row14TreeCoefficients
public import Paley.Higher.Row13DeterministicPencil
import Mathlib.Tactic

/-!
# Combining the deterministic and signed tests

At each labeling, the pair comparison pays exactly the line charge from the
cell. The pair penalty and the signed coupling remain on the left.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Higher.AnchorTree

open Paley.FreeProb Rows7To12ModelComparisonsPush
open Paley.Tree Paley.Tree.Cholesky SignedLines
open Row13Tree (embed)
open scoped RealInnerProductSpace

noncomputable section

variable (ho : Rows6To23.OpenWordCancellationStmt)

open PairCert.Row14 Finset

def dualEntry (i j : Color) (L : Op ho) (x y : Space ho) (k : Fin 5) :=
  (⟪x,L (travel ho (zig i j k) y)⟫ + ⟪x,L (travel ho (zig j i k) y)⟫) / 2

theorem axisCost_eq (σ : Label) (x y : Space ho) (a b : Fin 3) :
    6 * axisCost ho (entry a b) x y σ =
      ∑ k, tollAt k a b * dualEntry ho (σ 0) (σ 1) (axisQ ho (axis σ)) x y k := by
  rw [axisCost, lineCharges, mass_cons, mass_flat, mass_range, mul_add, mul_sum]
  conv_rhs => rw [Fin.sum_univ_succ]
  congr 1
  · have ht := charge_toll a b 0
    change charge (entry a b) 7 = tollAt 0 a b / 6 at ht
    simp only [atEntry, ht, line_entry, List.map_nil, dualEntry, Fin.val_zero,
      show ∀ i j, zig i j 0 = [] from fun _ _ => rfl]
    ring
  · apply sum_congr rfl
    intro r _
    have ht := charge_toll a b r.succ
    rw [Fin.val_succ, show 7 + (r.val + 1) = 8 + r.val from by omega] at ht
    simp only [Nat.succ_ne_zero, ite_false] at ht
    simp only [mass_cons, mass_nil, add_zero, atEntry, line_entry, ht, dualEntry,
      Fin.val_succ, zig_map]
    ring

theorem mode_axis (σ : Label) (k : ℕ) :
    PairCert.mode ho (axis σ) k = PairCert.wave ho (σ 0) (σ 1) k := by
  have h : ∀ i j : Color, i ≠ j →
      first (pairAxis i j) = i ∧ second (pairAxis i j) = j ∨
      first (pairAxis i j) = j ∧ second (pairAxis i j) = i := by decide +kernel
  unfold PairCert.mode PairCert.wave axis
  rcases h (σ 0) (σ 1) (σ.injective.ne (by decide)) with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · rw [h₁, h₂]
  · rw [h₁, h₂, add_comm]

theorem series_double (σ : Label) (D : ℕ → Square 3) (L : Op ho) (x : TripleVec ho) :
    PairCert.weighted ho 5 (axis σ) D L x =
      ∑ a, ∑ b, ∑ k : Fin 5, D k a b * dualEntry ho (σ 0) (σ 1) L (x a) (x b) k := by
  simp only [PairCert.weighted, evalForm, mode_axis, PairCert.wave, mul_apply_eq_comp,
    _root_.smul_apply, _root_.add_apply, map_smul, map_add, real_inner_smul_right, inner_add_right]
  rw [sum_triple]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun k _ => ?_
  unfold dualEntry
  ring

theorem axisForm_eq (x : TripleVec ho) (σ : Label) :
    6 * axisForm ho x σ =
      PairCert.weighted ho 5 (axis σ) spec.T (axisQ ho (axis σ)) x := by
  simp only [axisForm, mul_sum, axisCost_eq, series_double, tollAt]

def axisDrift (x : TripleVec ho) (σ : Label) := PairCert.weighted ho 5 (axis σ) spec.D 1 x

def signedCost (x : TripleVec ho) (a : Axis) :=
  evalForm ho spec.U (lineMean ho a) x + PairCert.price ho spec.c a (spec.test 5) x

theorem line_comparison (x : TripleVec ho) (σ : Label) :
    signedCost ho x (axis σ) ≤ axisDrift ho x σ + 6 * axisForm ho x σ := by
  rw [axisForm_eq]
  have h := PairCert.Spec.compare ho valid (axis σ) x
  have hg : spec.γ = 0 := by
    change ((shiftG : ℚ) : ℝ) = 0
    norm_num [shiftG]
  rw [hg, mul_zero, zero_mul, add_zero] at h
  exact h

end

end Paley.Higher.AnchorTree
