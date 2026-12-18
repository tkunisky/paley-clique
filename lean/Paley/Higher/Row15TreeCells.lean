/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.Row15TreeHistory
public import Paley.Higher.Row15TreeForms
import Mathlib.Tactic

/-!
# Combining the three tree cells

The sums over all labelings retain the same relative weights as for two inputs.
The resulting distance form is the full polynomial minus six line charges.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Higher.ResidualTree

open Paley.FreeProb Rows7To12ModelComparisonsPush
open Paley.Tree Paley.Tree.Cholesky SignedLines
open Row13Tree (embed)
open scoped RealInnerProductSpace

noncomputable section

variable (ho : Rows6To23.OpenWordCancellationStmt)

open Finset

abbrev TripleVec := Fin 3 → Space ho

def coord (j : ℕ) : Fin 3 := ⟨j % 3, by omega⟩

def entry (a b : Fin 3) (c : ℕ) : ℝ := (power c a b : ℝ) / treeDen

theorem entry_zero (a b : Fin 3) : entry a b 0 = 0 := by
  have h : ∀ i j : Fin 3, power 0 i j = 0 := by decide +kernel
  rw [entry, h a b, Int.cast_zero, zero_div]

def packet (k : ℕ) (σ : Label) (x : TripleVec ho) (w : ℕ → Walk) (i : ℕ) :=
  marked ho k σ (x (coord i)) (w (i / 3))

theorem packet_pair (k : ℕ) (σ : Label) (x : TripleVec ho) (w : ℕ → Walk)
    (i : ℕ) (a : Fin 3) :
    packet ho k σ x w (3 * i + a) = marked ho k σ (x a) (w i) := by
  have ha : coord (3 * i + a) = a := Fin.ext (by unfold coord; dsimp; omega)
  rw [packet, ha, show (3 * i + a.val) / 3 = i from by omega]

theorem mix_pair (f : Row13Tree.Words) (i j : ℕ) (a b : Fin 3) :
    (mix f (3 * i + a) (3 * j + b) : ℝ) / treeDen = entry a b (f i j) := by
  rw [mix, show (3 * i + a.val) / 3 = i from by omega, show (3 * j + b.val) / 3 = j from by omega,
    show (3 * i + a.val) % 3 = a.val from by omega,
    show (3 * j + b.val) % 3 = b.val from by omega]
  rfl

theorem mix_form (k n : ℕ) (σ : Label) (x : TripleVec ho) (w : ℕ → Walk) (f : Row13Tree.Words) :
    qform (n * 3) (mix f) (packet ho k σ x w) =
      ∑ a, ∑ b, ∑ i : Fin n, ∑ j : Fin n, entry a b (f i j) *
        inFrame ho k σ (x a) (x b) (w i) (w j) := by
  rw [qform_pair]
  simp only [mix_pair, packet_pair, marked_inner]

def localForm (k : ℕ) (x : TripleVec ho) (σ : Label) :=
  ∑ a, ∑ b, localCost ho moves (x a) (x b) (entry a b) k σ

def axisForm (x : TripleVec ho) (σ : Label) :=
  ∑ a, ∑ b, axisCost ho (entry a b) (x a) (x b) σ

def fullForm (x : TripleVec ho) := ∑ a, ∑ b, walkCost ho moves (x a) (x b) (entry a b)

def atNodes (k : ℕ) (σ : Label) (x : TripleVec ho) := packet ho k σ x (cell k)
def atLine (σ : Label) (x : TripleVec ho) := packet ho 2 σ x axisWord

theorem diag_form {k : ℕ} (h : k = 3 ∨ k = 4) (x : TripleVec ho) (σ : Label) :
    qform ((1 + 46 * k) * 3) (mix (diag k)) (atNodes ho k σ x) = localForm ho k x σ := by
  rw [atNodes, mix_form, localForm]
  exact sum_congr rfl fun a _ => sum_congr rfl fun b _ =>
    diag_cost ho h _ _ _ (entry_zero a b) _

theorem signed_form (x : TripleVec ho) :
    (∑ σ, qform 417 (mix axisCode) (atLine ho σ x)) =
      ∑ σ, (localForm ho 2 x σ - axisForm ho x σ) := by
  simp only [atLine, show 417 = 139 * 3 from rfl, mix_form, localForm, axisForm,
    ← sum_sub_distrib]
  rw [sum_triple, sum_triple (ι := Label)]
  exact sum_congr rfl fun a _ => sum_congr rfl fun b _ =>
    axis_cost ho _ _ _ (entry_zero a b)

theorem local_balance (x : TripleVec ho) :
    ∑ σ, (localForm ho 4 x σ + 4 * localForm ho 3 x σ + 6 * localForm ho 2 x σ) =
      24 * fullForm ho x := by
  simp only [localForm, fullForm, mul_sum, ← sum_add_distrib]
  rw [sum_triple]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => moves_cost ho _ _ _

theorem distance_balance (x : TripleVec ho) :
    (∑ σ, qform 555 (mix (diag 4)) (atNodes ho 4 σ x)) +
      4 * (∑ σ, qform 417 (mix (diag 3)) (atNodes ho 3 σ x)) +
      6 * (∑ σ, qform 417 (mix axisCode) (atLine ho σ x)) =
      24 * fullForm ho x - 6 * ∑ σ, axisForm ho x σ := by
  have h := local_balance ho x
  simp only [sum_add_distrib, ← mul_sum] at h
  rw [signed_form, sum_sub_distrib]
  have hr (σ : Label) : qform 555 (mix (diag 4)) (atNodes ho 4 σ x) = localForm ho 4 x σ :=
    diag_form ho (.inr rfl) _ _
  have hb (σ : Label) : qform 417 (mix (diag 3)) (atNodes ho 3 σ x) = localForm ho 3 x σ :=
    diag_form ho (.inl rfl) _ _
  simp_rw [hr, hb]
  rw [← h]
  ring

end

end Paley.Higher.ResidualTree
