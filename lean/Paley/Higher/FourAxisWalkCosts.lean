/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.FourAxisPositions
public import Paley.Higher.Row15TreeHistory

import Mathlib.Tactic

/-!
Cut a reduced walk at each possible position and sum over labels.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Higher.FourAxis

open Paley.FreeProb Paley.Tree Paley.Tree.Cholesky
open scoped RealInnerProductSpace
open SignedLines (Color Axis Marks maskLetters rot frame edge edges edge_nf edges_nf frame_gap
  frames_separate frame_cover pull Along axis_stabilizer edge_stabilizer frame_mask Tracks Position
  Outward first second pairAxis along_iff along_pair first_ne axis_ext Label relabel relabel_along
  relabel_pair relabel_mul onLines axis axis_along axis_mul axis_surjective labels_card
  label_sum scalar_sum sum_branch sum_axis site sum_positions)
open SignedLines (mass mass_nil mass_cons mass_append mass_map mass_flat mass_filter mass_congr
  mass_perm mass_fin mass_range mass_add mass_scale mass_sum mass_comm Walk Cut cuts forward
  incoming keep Item Entry shade paint IdentityUnderLabels localList local_permute zig zig_map
  fromPair sum_triple)

noncomputable section

variable (ho : Rate)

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

def marked (k : ℕ) (σ : Label) (x : Space ho) (w : Walk) : Space ho :=
  proj ho (site k σ) (travel ho (w.map σ) x)

theorem marked_inner (k : ℕ) (σ : Label) (x y : Space ho) (u v : Walk) :
    ⟪marked ho k σ x u, marked ho k σ y v⟫ = inFrame ho k σ x y u v := by
  rw [marked, marked, ← (proj_ortho ho _).symm, (proj_ortho ho _).idem]
  rfl

end

end Paley.Higher.FourAxis
