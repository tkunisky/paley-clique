/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.RadialCurvature
import all Paley.Arithmetic.LocalMonodromyCones
import all Paley.Arithmetic.MonodromyDescent
import all Paley.Arithmetic.StabilizerStripping
import all Paley.Arithmetic.Toolkit.AdmissiblePaths
import Mathlib.Tactic

/-!
One endpoint is always free of the period-four oscillation. It suffices to control both.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Arithmetic.MellinBlocks.Radial

open MonodromyRecord Finset

noncomputable section

open AppendixAAdmissible AppendixACofactor AppendixAPermTransport StabilizerStripping
open AppendixAUnified AppendixAPreparation
open AppendixAWeil AppendixAWeil.QuadraticVariation

variable {r s : MonodromyRecord}
variable {d b : ℕ} {M : ℤ} {z y : Test}

def OneSide (b : ℕ) (z : Test) : Prop :=
  ∃ (f : Test) (i : Fin 3), Tail b f ∧ i ≠ 1 ∧ ∀ n, z (.block i 0 n) = f (.block i 0 n)

theorem oneSide (h : OscillatoryOrAffineTail b y) : OneSide b y := by
  rcases h with ⟨ht, -⟩ | ⟨f, i, c, a, t, k, r, ht, he, -⟩
  · exact ⟨_, 0, ht, by decide, fun _ ↦ rfl⟩
  obtain ⟨j, hj, hi⟩ : ∃ j : Fin 3, j ≠ 1 ∧ j ≠ i := by
    clear he; revert i; decide
  refine ⟨f, j, ht, hj, fun n ↦ ?_⟩
  rw [he]
  simp [oscSinTest, oscCosTest, hi]

theorem OneSide.balance (h : OneSide b y) : OneSide b (balancedTest y) := by
  obtain ⟨f, i, ht, hi, he⟩ := h
  refine ⟨_, i, (ht.add (((tail_rank 0).sub (tail_rank 1)).mul (y (.block 1 0 0)))).add
    (((tail_rank 0).sub (tail_rank 2)).mul (y (.block 2 0 0))), hi, ?_⟩
  intro n
  unfold balancedTest
  rw [he]

def weights (z : Test) (w : ℤ) := (weightBlock w).eval z

theorem left_weight (z : Test) (n : ℕ) :
    weights z (-((n : ℤ) + 1)) = z (.block 0 0 n) := by
  rw [weights, ← Nat.cast_succ, weightBlock_neg_nat]
  rfl

theorem right_weight (z : Test) (n : ℕ) :
    weights z (n + 1) = z (.block 2 0 n) := by
  rw [weights, ← Nat.cast_succ, weightBlock_nat]
  rfl

theorem grid_dvd (hd : 1 ≤ d) (hs : OneSide b z) (ho : z (.block 2 0 0) = 0)
    (h : ∀ w, M ∣ curve (fun t ↦ (grid d t).eval z) w) : ∀ w, M ∣ weights z w := by
  have hg (w) : M ∣ swept d (curve (weights z)) w := by
    rw [curve_swept]
    simpa only [curve, grid, Arithmetic.eval_series, swept, weights] using h w
  apply flat_dvd _ (by rfl) (by exact ho)
  obtain ⟨f, i, ht, hi, he⟩ := hs
  rcases (show i = 0 ∨ i = 2 by omega) with rfl | rfl
  · apply swept_up (a := -(b : ℤ) - 3) hd hg
    intro w hw
    let n := (-w - 3).toNat
    rw [curve, show w + 2 = -((n : ℤ) + 1) by omega, left_weight,
      show w + 1 = -(↑(n + 1) + 1 : ℤ) by omega, left_weight,
      show w = -(↑(n + 2) + 1 : ℤ) by omega, left_weight, he, he, he]
    have e := ht 0 0 n (by omega)
    simp only [Flat] at e
    linear_combination e
  apply swept_down (a := (b : ℤ) + 1) hd hg
  intro w hw
  let n := (w - 1).toNat
  rw [curve, show w + 2 = ↑(n + 2) + (1 : ℤ) by omega, right_weight,
    show w + 1 = ↑(n + 1) + (1 : ℤ) by omega, right_weight,
    show w = ↑n + 1 by omega, right_weight, he, he, he]
  exact sub_eq_zero.mpr (ht 2 0 n (by omega))

end

end Paley.Arithmetic.MellinBlocks.Radial
