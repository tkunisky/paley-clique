/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.SignedLineCuts

import Mathlib.Tactic

/-!
# Relabeling local path tests

A coefficient code goes with each word. Splitting a word preserves its code.
We use this for the distance blocks and the all-distinct cubic term.
The identity here applies to any finite list invariant under color permutations.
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

abbrev Item := ℕ × Walk
abbrev Entry := ℕ × Cut

def shade (σ : Label) (t : Item) : Item := (t.1, t.2.map σ)

def paint (σ : Label) (t : Cut) : Cut := (t.1.map σ, t.2.map σ)

def IdentityUnderLabels (l : List Item) : Prop :=
  ∀ (σ : Label) (f : Item → ℝ), mass l (fun t => f (shade σ t)) = mass l f

def localList (l : List Item) (k : ℕ) : List Entry :=
  l.flatMap fun t =>
    ((cuts [] t.2).filter (keep (site k 1))).map fun c => (t.1, c)

theorem forward_permute (k : ℕ) (σ : Label) (w : Walk) :
    forward (site k σ) (w.map σ) = forward (site k 1) w := by
  cases w with
  | nil => rfl
  | cons i w =>
    by_cases h : k = 2
    · simp [h, site, forward, Outward, Tracks, axis_along,
        show Along (axis 1) i ↔ i = 0 ∨ i = 1 from
        axis_along 1 i]
    by_cases g : k = 3
    · simp [g, site, forward, Outward]
    · simp [h, g, site, forward, Outward, Tracks]

theorem incoming_permute (k : ℕ) (σ : Label) (w : Walk) :
    incoming (site k σ) (w.map σ) = incoming (site k 1) w := by
  cases w with
  | nil => rfl
  | cons i w =>
    by_cases h : k = 2
    · simp [h, site, incoming]
    by_cases g : k = 3
    · simp [g, site, incoming]
    · simp [h, g, site, incoming]

theorem cuts_permute (σ : Label) (u v : Walk) :
    cuts (u.map σ) (v.map σ) = (cuts u v).map (paint σ) := by
  induction v generalizing u with
  | nil => rfl
  | cons i v ih => rw [List.map_cons, cuts, cuts, List.map_cons, ← ih]; rfl

theorem local_permute (l : List Item) (h : IdentityUnderLabels l) (k : ℕ) (σ : Label)
    (f : ℕ → Cut → ℝ) :
    mass l (fun t => mass ((cuts [] t.2).filter (keep (site k σ))) (f t.1)) =
      mass (localList l k) (fun t => f t.1 (paint σ t.2)) := by
  rw [← h σ, localList, mass_flat]
  apply mass_congr
  intro t _
  have hu : cuts [] (t.2.map σ) = (cuts [] t.2).map (paint σ) := cuts_permute σ [] t.2
  simp only [shade]
  rw [hu, mass_filter, mass_map, mass_map, mass_filter]
  apply mass_congr
  intro c _
  simp only [keep, paint, forward_permute, incoming_permute]
  rfl

def inFrame (k : ℕ) (σ : Label) (x y : Space ho) (u v : Walk) :=
  bend ho (site k σ) x y (u.map σ) (v.map σ)

def atEntry (x y : Space ho) (a : ℕ → ℝ) (k : ℕ) (σ : Label) (t : Entry) :=
  a t.1 * inFrame ho k σ x y t.2.1 t.2.2

def localCost (l : List Item) (x y : Space ho) (a : ℕ → ℝ) (k : ℕ) (σ : Label) :=
  mass (localList l k) (atEntry ho x y a k σ)

def walkCost (l : List Item) (x y : Space ho) (a : ℕ → ℝ) :=
  mass l (fun t => a t.1 * ⟪x, travel ho t.2 y⟫)

theorem walkCost_local {l : List Item} (h : IdentityUnderLabels l)
    (hr : ∀ t ∈ l, Arithmetic.ReducedWord t.2) (x y : Space ho) (a : ℕ → ℝ) :
    ∑ σ : Label, (localCost ho l x y a 4 σ + 4 * localCost ho l x y a 3 σ +
      6 * localCost ho l x y a 2 σ) = 24 * walkCost ho l x y a := by
  let f (p : Position) := mass l fun t =>
    mass ((cuts [] t.2).filter (keep p)) fun c => a t.1 * bend ho p x y c.1 c.2
  have hf (k : ℕ) (σ : Label) : f (site k σ) = localCost ho l x y a k σ :=
    local_permute l h k σ (fun n c => a n * bend ho (site k σ) x y c.1 c.2)
  simp_rw [← hf]
  rw [sum_positions]
  congr 1
  unfold f walkCost
  rw [← mass_sum]
  apply mass_congr
  intro t ht
  rw [sum_cuts ho x y _ (hr t ht), Finset.mul_sum]
  exact Finset.sum_congr rfl fun p _ => mass_scale _ _ _

/-- Consecutive steps along the line starting with the first color. -/
def zig (i j : Color) (m : ℕ) : Walk :=
  (List.range m).map fun t => if t % 2 = 0 then i else j

theorem zig_map (i j : Color) (m : ℕ) (σ : Label) :
    (zig i j m).map σ = zig (σ i) (σ j) m := by
  simp [zig, List.map_map, Function.comp_def, apply_ite σ]

def fromPair (i j : Color) : List Item :=
  if i = j then [] else
    ((List.range 7).map fun k => (k + 3, zig i j (k + 2))) ++
      ((List.finRange 4).flatMap fun q =>
        if i = q ∨ j = q then [] else [(10, [i,j,q])])

def support : List Item :=
  (1, []) :: (List.finRange 4).flatMap fun i =>
    (2, [i]) :: (List.finRange 4).flatMap fun j => fromPair i j

theorem mass_fromPair (σ : Label) (f : Item → ℝ) (i j : Color) :
    mass (fromPair i j) (fun t => f (shade σ t)) = mass (fromPair (σ i) (σ j)) f := by
  by_cases h : i = j
  · simp [fromPair, h]
  simp only [fromPair, h, σ.injective.eq_iff, ite_false, mass_append, mass_map, mass_flat,
    mass_fin]
  congr 1
  · refine Fintype.sum_equiv σ _ _ fun q => ?_
    by_cases e : i = q ∨ j = q
    · simp [e]
    · simp [e, shade]

theorem support_invariant : IdentityUnderLabels support := by
  intro σ f
  rw [support, mass_cons, mass_cons, mass_flat, mass_flat, mass_fin, mass_fin]
  congr 1
  refine Fintype.sum_equiv σ _ _ fun i => ?_
  rw [mass_cons, mass_cons, mass_flat, mass_flat, mass_fin, mass_fin]
  congr 1
  exact Fintype.sum_equiv σ _ _ (fun j => mass_fromPair σ f i j)

private def checkWalk : Walk → Bool
  | [] => true
  | i :: v => decide (v.head? ≠ some i) && checkWalk v

private theorem checkWalk_ok (w : Walk) : checkWalk w = true ↔ Arithmetic.ReducedWord w := by
  induction w with
  | nil => exact iff_of_true rfl trivial
  | cons i w ih => simp only [checkWalk, Bool.and_eq_true, decide_eq_true_eq, ih,
      Arithmetic.ReducedWord]

theorem support_reduced : ∀ t ∈ support, Arithmetic.ReducedWord t.2 := by
  have h : support.all (fun t => checkWalk t.2) = true := by decide +kernel
  simpa only [List.all_eq_true, checkWalk_ok] using h

theorem support_cost (x y : Space ho) (a : ℕ → ℝ) :
    ∑ σ : Label, (localCost ho support x y a 4 σ + 4 * localCost ho support x y a 3 σ +
      6 * localCost ho support x y a 2 σ) = 24 * walkCost ho support x y a :=
  walkCost_local ho support_invariant support_reduced x y a

end

end Paley.Higher.SignedLines
