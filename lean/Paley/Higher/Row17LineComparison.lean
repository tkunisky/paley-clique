/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.Row17TreeCoefficients
public import Paley.Higher.Row15Drift
import Mathlib.Tactic

/-!
# Combining the deterministic and signed tests

At each labeling, the pair comparison pays exactly the line charge from the
cell. The pair penalty and the signed coupling remain on the left.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Higher.ExchangeTree

open Paley.FreeProb Rows7To12ModelComparisonsPush
open Paley.Tree Paley.Tree.Cholesky SignedLines
open Row13Tree (embed)
open scoped RealInnerProductSpace

noncomputable section

variable (ho : Rows6To23.OpenWordCancellationStmt)

open PairCert.Row17 Finset WideCert.Row17

export ResidualTree (dualEntry mode_axis walk_break)

theorem axisCost_eq (σ : Label) (x y : Space ho) (a b : Fin 4) :
    6 * axisCost ho (entry a b) x y σ =
      ∑ k, tollAt k a b * dualEntry ho (σ 0) (σ 1) (axisQ ho (axis σ)) x y k := by
  rw [axisCost, lineCharges, mass_cons, mass_flat, mass_range, mul_add, mul_sum]
  conv_rhs => rw [Fin.sum_univ_succ]
  congr 1
  · have ht := charge_toll a b 0
    change charge (entry a b) 12 = tollAt 0 a b / 6 at ht
    simp only [atEntry, ht, line_entry, List.map_nil, dualEntry, Fin.val_zero,
      show ∀ i j, zig i j 0 = [] from fun _ _ => rfl]
    ring
  · apply sum_congr rfl
    intro r _
    have ht := charge_toll a b r.succ
    rw [Fin.val_succ, show 12 + (r.val + 1) = 13 + r.val from by omega] at ht
    simp only [Nat.succ_ne_zero, ite_false] at ht
    simp only [mass_cons, mass_nil, add_zero, atEntry, line_entry, ht, dualEntry,
      Fin.val_succ, zig_map]
    ring

theorem series_double (σ : Label) (D : ℕ → Square 4) (L : Op ho) (x : FourVec ho) :
    WideCert.weighted ho 7 (axis σ) D L x =
      ∑ a, ∑ b, ∑ k : Fin 7, D k a b * dualEntry ho (σ 0) (σ 1) L (x a) (x b) k := by
  simp only [WideCert.weighted, evalForm, mode_axis, PairCert.wave, mul_apply_eq_comp,
    _root_.smul_apply, _root_.add_apply, map_smul, map_add, real_inner_smul_right, inner_add_right]
  rw [sum_triple]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun k _ => ?_
  unfold dualEntry
  ring

theorem axisForm_eq (x : FourVec ho) (σ : Label) :
    6 * axisForm ho x σ =
      WideCert.weighted ho 7 (axis σ) spec.T (axisQ ho (axis σ)) x := by
  simp only [axisForm, mul_sum, axisCost_eq, series_double, tollAt]

def axisDrift (x : FourVec ho) (σ : Label) := WideCert.weighted ho 7 (axis σ) spec.D 1 x

def signedCost (x : FourVec ho) (a : Axis) :=
  evalForm ho spec.U (lineMean ho a) x + spec.price ho 7 a x +
    WideCert.adjustment ho a c17 γ17 σ₀ σ₁ x (lineMean ho a (x 0))

theorem line_comparison (x : FourVec ho) (σ : Label) :
    signedCost ho x (axis σ) ≤ axisDrift ho x σ + 6 * axisForm ho x σ := by
  rw [axisForm_eq]
  exact WideCert.Spec.compare ho valid (axis σ) x

end

end Paley.Higher.ExchangeTree
