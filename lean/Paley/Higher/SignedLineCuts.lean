/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.SignedLineColors

import Mathlib.Tactic

/-!
# Splitting a reduced walk at the leading position

A cut is admissible when its left half points outward and its right half
does not enter the incoming branch. Moving a cut once transfers the missing
incoming term to the next outward sum, by the step exchange identity.
The sum over cuts therefore gives the original matrix element.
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

section Lists

variable {α β : Type*}

def mass (l : List α) (f : α → ℝ) : ℝ := (l.map f).sum

@[simp] theorem mass_nil (f : α → ℝ) : mass [] f = 0 := rfl

@[simp] theorem mass_cons (a : α) (l : List α) (f : α → ℝ) :
    mass (a :: l) f = f a + mass l f := rfl

theorem mass_append (l r : List α) (f : α → ℝ) :
    mass (l ++ r) f = mass l f + mass r f := by simp [mass]

theorem mass_map (l : List α) (g : α → β) (f : β → ℝ) :
    mass (l.map g) f = mass l (fun i => f (g i)) := by simp [mass, Function.comp_def]

theorem mass_flat (l : List α) (g : α → List β) (f : β → ℝ) :
    mass (l.flatMap g) f = mass l (fun i => mass (g i) f) := by
  induction l <;> simp_all [mass_append]

theorem mass_filter (l : List α) (g : α → Bool) (f : α → ℝ) :
    mass (l.filter g) f = mass l (fun i => if g i then f i else 0) := by
  induction l with
  | nil => rfl
  | cons i l ih => cases e : g i <;> simp [e, ih]

theorem mass_congr {l : List α} {f g : α → ℝ} (h : ∀ i ∈ l, f i = g i) :
    mass l f = mass l g := congrArg List.sum (List.map_congr_left h)

theorem mass_perm {l r : List α} (h : l.Perm r) (f : α → ℝ) :
    mass l f = mass r f := (h.map _).sum_eq

theorem mass_fin (n : ℕ) (f : Fin n → ℝ) : mass (List.finRange n) f = ∑ i, f i := by
  rw [mass, ← List.sum_toFinset _ (List.nodup_finRange n)]
  congr 1
  ext; simp

theorem mass_range (n : ℕ) (f : ℕ → ℝ) : mass (List.range n) f = ∑ i : Fin n, f i := by
  rw [mass, ← List.sum_toFinset _ (List.nodup_range), List.toFinset_range,
    Finset.sum_range]

theorem mass_add (l : List α) (f g : α → ℝ) :
    mass l (fun i => f i + g i) = mass l f + mass l g := List.sum_map_add

theorem mass_scale (l : List α) (c : ℝ) (f : α → ℝ) :
    mass l (fun i => c * f i) = c * mass l f := List.sum_map_mul_left _ _ _

theorem mass_sum [Fintype β] (l : List α) (f : β → α → ℝ) :
    mass l (fun i => ∑ j, f j i) = ∑ j, mass l (f j) := by
  induction l <;> simp_all [Finset.sum_add_distrib]

theorem mass_comm (l : List α) (r : List β) (f : α → β → ℝ) :
    mass l (fun i => mass r (f i)) = mass r (fun j => mass l (fun i => f i j)) := by
  induction l <;> simp_all [mass]

end Lists

abbrev Walk := List Color
abbrev Cut := Walk × Walk

def cuts (u : Walk) : Walk → List Cut
  | [] => [(u, [])]
  | i :: v => (u, i :: v) :: cuts (i :: u) v

def forward (p : Position) : Walk → Bool
  | [] => true
  | i :: _ => decide (Outward p i)

def incoming (p : Position) : Walk → Bool
  | [] => false
  | i :: _ => decide (p = .inr i)

def keep (p : Position) (t : Cut) := forward p t.1 && !(incoming p t.2)

def bend (p : Position) (x y : Space ho) (u v : Walk) : ℝ :=
  ⟪proj ho p (travel ho u x), travel ho v y⟫

def outwardSum (x y : Space ho) (u v : Walk) : ℝ :=
  ∑ p, if forward p u then bend ho p x y u v else 0

theorem outward_nil (x y : Space ho) (v : Walk) :
    outwardSum ho x y [] v = ⟪x, travel ho v y⟫ := by
  simp only [outwardSum, forward, ite_true, bend, travel_nil, one_apply_eq_self,
    ← sum_inner, ← _root_.sum_apply, proj_total]

theorem outward_cons (x y : Space ho) (i : Color) (u v : Walk) :
    outwardSum ho x y (i :: u) v = bend ho (.inr i) x y u (i :: v) := by
  have hh (a b : Space ho) :
      ⟪outwardQ ho i a, b⟫ = ∑ p, if Outward p i then ⟪proj ho p a, b⟫ else 0 := by
    rw [outwardQ, _root_.sum_apply, sum_inner]
    apply Finset.sum_congr rfl
    intro p _
    split <;> simp
  simp only [outwardSum, forward, decide_eq_true_eq, bend, travel_cons, mul_apply_eq_comp]
  rw [← hh, (proj_ortho ho _).symm, ← mul_apply_eq_comp (proj ho _) _, step_branch,
    mul_apply_eq_comp, ← step_symm]
  have h : SymOp (outwardQ ho i) := by
    intro a b
    rw [hh, real_inner_comm _ a, hh]
    apply Finset.sum_congr rfl
    intro p _
    rw [(proj_ortho ho p).symm, real_inner_comm _ a]
  rw [h]

theorem split_cut (x y : Space ho) (u : Walk) (i : Color) (v : Walk)
    (hi : u.head? ≠ some i) :
    outwardSum ho x y u (i :: v) =
      (∑ p, if keep p (u, i :: v) then bend ho p x y u (i :: v) else 0) +
        outwardSum ho x y (i :: u) v := by
  have hf : forward (.inr i) u = true := by
    cases u with
    | nil => rfl
    | cons j u => simpa [forward, Outward] using hi
  rw [outward_cons, outwardSum]
  have he : bend ho (.inr i) x y u (i :: v) =
      ∑ p, if p = .inr i then bend ho p x y u (i :: v) else 0 := by simp
  rw [he]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p _
  by_cases hp : p = .inr i
  · subst p; simp [keep, incoming, hf]
  · simp [keep, incoming, hp]

theorem sum_cuts_aux (x y : Space ho) (u v : Walk) (hv : Arithmetic.ReducedWord v)
    (h : ∀ i, v.head? = some i → u.head? ≠ some i) :
    outwardSum ho x y u v =
      ∑ p, mass ((cuts u v).filter (keep p)) (fun t => bend ho p x y t.1 t.2) := by
  induction v generalizing u with
  | nil => simp [cuts, mass_filter, keep, incoming, outwardSum]
  | cons i v ih =>
    rw [split_cut ho x y u i v (h i rfl), ih (i :: u) hv.2, cuts]
    · simp only [mass_filter, mass_cons, Finset.sum_add_distrib]
    · rintro j hj e
      exact hv.1 (hj.trans e.symm)

theorem sum_cuts (x y : Space ho) (w : Walk) (hw : Arithmetic.ReducedWord w) :
    ⟪x, travel ho w y⟫ =
      ∑ p, mass ((cuts [] w).filter (keep p)) (fun t => bend ho p x y t.1 t.2) := by
  rw [← outward_nil, sum_cuts_aux ho x y _ _ hw (by simp)]

end

end Paley.Higher.SignedLines
