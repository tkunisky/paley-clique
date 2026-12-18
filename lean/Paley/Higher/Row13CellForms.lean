/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.Row13MatrixForms

import Mathlib.Tactic

/-!
# The distance part of the Row 13 matrices

Evaluate the doubled matrices on two Hilbert vectors at each of the
specified words. The three distance forms sum to the deterministic
polynomial minus the charges on the six signed lines.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Higher.SignedLines

open Paley.FreeProb Rows7To12ModelComparisonsPush
open Paley.Tree
open scoped RealInnerProductSpace

noncomputable section

variable (ho : Rows6To23.OpenWordCancellationStmt)

open Cholesky Row13Tree Finset

abbrev Inputs := Fin 2 → Space ho

def coord (j : ℕ) : Fin 2 := ⟨j % 2, by omega⟩

def entry (a b : Fin 2) (c : ℕ) : ℝ := (mixNum c a b : ℝ) / row13Den

theorem entry_zero (a b : Fin 2) : entry a b 0 = 0 := by
  simp [entry, mixNum]

def marked (k : ℕ) (σ : Label) (x : Space ho) (w : Walk) : Space ho :=
  proj ho (site k σ) (travel ho (w.map σ) x)

theorem marked_inner (k : ℕ) (σ : Label) (x y : Space ho) (u v : Walk) :
    ⟪marked ho k σ x u, marked ho k σ y v⟫ = inFrame ho k σ x y u v := by
  rw [marked, marked, ← (proj_ortho ho _).symm, (proj_ortho ho _).idem]
  rfl

def packet (k : ℕ) (σ : Label) (x : Inputs ho) (w : ℕ → Walk) (i : ℕ) :=
  marked ho k σ (x (coord i)) (w (i / 2))

theorem packet_pair (k : ℕ) (σ : Label) (x : Inputs ho) (w : ℕ → Walk)
    (i : ℕ) (a : Fin 2) :
    packet ho k σ x w (2 * i + a) = marked ho k σ (x a) (w i) := by
  have ha : coord (2 * i + a) = a := Fin.ext (by unfold coord; dsimp; omega)
  rw [packet, ha, show (2 * i + a.val) / 2 = i from by omega]

theorem mix_pair (f : Words) (i j : ℕ) (a b : Fin 2) :
    (mix f (2 * i + a) (2 * j + b) : ℝ) / row13Den = entry a b (f i j) := by
  rw [mix, show (2 * i + a.val) / 2 = i from by omega, show (2 * j + b.val) / 2 = j from by omega,
    show (2 * i + a.val) % 2 = a.val from by omega,
    show (2 * j + b.val) % 2 = b.val from by omega]
  rfl

theorem mix_form (k n : ℕ) (σ : Label) (x : Inputs ho) (w : ℕ → Walk) (f : Words) :
    qform (n * 2) (mix f) (packet ho k σ x w) =
      ∑ a, ∑ b, ∑ i : Fin n, ∑ j : Fin n, entry a b (f i j) *
        inFrame ho k σ (x a) (x b) (w i) (w j) := by
  rw [qform_pair]
  simp only [mix_pair, packet_pair, marked_inner]

def localForm (k : ℕ) (x : Inputs ho) (σ : Label) :=
  ∑ a, ∑ b, localCost ho support (x a) (x b) (entry a b) k σ

def axisForm (x : Inputs ho) (σ : Label) :=
  ∑ a, ∑ b, axisCost ho (entry a b) (x a) (x b) σ

def fullForm (x : Inputs ho) := ∑ a, ∑ b, walkCost ho support (x a) (x b) (entry a b)

def atNodes (k : ℕ) (σ : Label) (x : Inputs ho) := packet ho k σ x (cell k)
def atLine (σ : Label) (x : Inputs ho) := packet ho 2 σ x axisWord

theorem diag_form {k : ℕ} (h : k = 3 ∨ k = 4) (x : Inputs ho) (σ : Label) :
    qform ((1 + 28 * k) * 2) (mix (diag k)) (atNodes ho k σ x) = localForm ho k x σ := by
  rw [atNodes, mix_form, localForm]
  exact sum_congr rfl fun a _ => sum_congr rfl fun b _ =>
    diag_cost ho h _ _ _ (entry_zero a b) _

theorem sum_triple {ι κ ν : Type*} [Fintype ι] [Fintype κ] [Fintype ν]
    (f : ι → κ → ν → ℝ) :
    ∑ i, ∑ j, ∑ t, f i j t = ∑ j, ∑ t, ∑ i, f i j t := by
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

theorem signed_form (x : Inputs ho) :
    (∑ σ, qform 170 (mix axisCode) (atLine ho σ x)) =
      ∑ σ, (localForm ho 2 x σ - axisForm ho x σ) := by
  simp only [atLine, show 170 = 85 * 2 from rfl, mix_form, localForm, axisForm,
    ← sum_sub_distrib]
  rw [sum_triple, sum_triple (ι := Label)]
  exact sum_congr rfl fun a _ => sum_congr rfl fun b _ =>
    axis_cost ho _ _ _ (entry_zero a b)

theorem local_balance (x : Inputs ho) :
    ∑ σ, (localForm ho 4 x σ + 4 * localForm ho 3 x σ + 6 * localForm ho 2 x σ) =
      24 * fullForm ho x := by
  simp only [localForm, fullForm, mul_sum, ← sum_add_distrib]
  rw [sum_triple]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => support_cost ho _ _ _

theorem distance_balance (x : Inputs ho) :
    (∑ σ, qform 226 (mix (diag 4)) (atNodes ho 4 σ x)) +
      4 * (∑ σ, qform 170 (mix (diag 3)) (atNodes ho 3 σ x)) +
      6 * (∑ σ, qform 170 (mix axisCode) (atLine ho σ x)) =
      24 * fullForm ho x - 6 * ∑ σ, axisForm ho x σ := by
  have h := local_balance ho x
  simp only [sum_add_distrib, ← mul_sum] at h
  rw [signed_form, sum_sub_distrib]
  have hr (σ : Label) : qform 226 (mix (diag 4)) (atNodes ho 4 σ x) = localForm ho 4 x σ :=
    diag_form ho (.inr rfl) _ _
  have hb (σ : Label) : qform 170 (mix (diag 3)) (atNodes ho 3 σ x) = localForm ho 3 x σ :=
    diag_form ho (.inl rfl) _ _
  simp_rw [hr, hb]
  rw [← h]
  ring

end

end Paley.Higher.SignedLines
