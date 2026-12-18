/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.Row15TreeCells

import Mathlib.Tactic

/-!
# Propagation over ordered branches with three inputs

Only the covariance at each position is preserved during propagation.
A sum over all orders bounds the separator uniformly along every generation.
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

variable {ho : Rows6To23.OpenWordCancellationStmt}

open Finset

def readPacket (w : ℕ → Walk) (x : TripleVec ho) (z : Sample ho) (i : ℕ) :=
  reading (x (coord i)) (w (i / 3)) z

def readBranch (x : TripleVec ho) (z : Sample ho) := readPacket (cell 3) x z

def readPair (a b : Fin 3) (x y : Space ho) (z : Sample ho) :=
  ∑ i : Fin 139, ∑ j : Fin 139, entry a b (diag 3 i j) *
    ⟪reading x (cell 3 i) z, reading y (cell 3 j) z⟫

theorem pair_cuts (a b : Fin 3) (x y : Space ho) (z : Sample ho) :
    readPair a b x y z =
      mass moves (fun t => mass (cuts [] t.2) (fun c =>
        covariance 3 (fun p => if keep p c then entry a b t.1 else 0)
          (travel ho c.1 x) (travel ho c.2 y) z)) := by
  let F (n : ℕ) (c : Cut) := entry a b n *
    ⟪z.test (travel ho c.1 x), z.test (travel ho c.2 y)⟫
  have h := local_permute moves moves_invariant 3 z.label F
  rw [← mass_perm branch_paths, diagList, squareList] at h
  refine Eq.trans ?_ (h.symm.trans ?_)
  · simp only [readPair, mass_flat, mass_range, show 1 + 46 * 3 = 139 from rfl]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    by_cases hz : diag 3 i j = 0
    · simp [hz, entry_zero]
    · simp [hz, F, paint, reading]
  · apply mass_congr
    intro t _
    rw [mass_filter]
    apply mass_congr
    intro c _
    rw [covariance]
    split
    · rfl
    · simp

theorem fixed_pair (a b : Fin 3) (x y : Space ho) : Fixed (readPair a b x y) := by
  rw [show readPair a b x y = _ from funext (pair_cuts a b x y)]
  apply Fixed.list
  intro t
  apply Fixed.list
  intro c
  apply fixed_cov

theorem read_pair (x : TripleVec ho) (z : Sample ho) (i : ℕ) (a : Fin 3) :
    readBranch x z (3 * i + a) = reading (x a) (cell 3 i) z := by
  have ha : coord (3 * i + a) = a := Fin.ext (by unfold coord; dsimp; omega)
  rw [readBranch, readPacket, ha, show (3 * i + a.val) / 3 = i from by omega]

def branchDistance (x : TripleVec ho) (z : Sample ho) :=
  qform 417 (mix (diag 3)) (readBranch x z)

theorem fixed_distance (x : TripleVec ho) : Fixed (branchDistance x) := by
  have he : branchDistance x = fun z => ∑ a, ∑ b, readPair a b (x a) (x b) z := by
    funext z
    rw [branchDistance, qform_pair 139]
    simp only [mix_pair, read_pair, readPair]
  rw [he]
  exact Fixed.sum fun _ => Fixed.sum fun _ => fixed_pair _ _ _ _

theorem distance_unchanged (x : TripleVec ho) {l : Samples ho} (hl : Covers 3 l) :
    average l (branchDistance x) =
      4 * ∑ σ, qform 417 (mix (diag 3)) (atNodes ho 3 σ x) := by
  rw [fixed_distance x l hl, average_initial]
  rfl

def coreWord (i : ℕ) := colors (core i)

def separator (x : TripleVec ho) (z : Sample ho) :=
  qform 138 sepNum (readPacket coreWord x z)

def beforeTest (x : TripleVec ho) (σ : Label) (i : Fin 138) :=
  travel ho ((coreWord (i / 3)).map σ) (x (coord i))

def majorant (x : TripleVec ho) (z : Sample ho) :=
  ∑ σ, ∑ i : Fin 138, ∑ j : Fin 138,
    pairMajor ((sepNum i j : ℝ) / treeDen) (beforeTest x σ i) (beforeTest x σ j) z

theorem fixed_majorant (x : TripleVec ho) : Fixed (majorant x) :=
  Fixed.sum fun _ => Fixed.sum fun _ => Fixed.sum fun _ => fixed_major _ _ _

theorem separator_le (x : TripleVec ho) (z : Sample ho) :
    separator x z ≤ majorant x z := by
  rw [majorant]
  have hp (c : ℝ) (u v : Space ho) : 0 ≤ pairMajor c u v z := by
    rw [pairMajor, covariance, covariance, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
    positivity
  refine le_trans ?_ (single_le_sum (f := fun σ => ∑ i : Fin 138, ∑ j : Fin 138,
    pairMajor ((sepNum i j : ℝ) / treeDen) (beforeTest x σ i) (beforeTest x σ j) z)
    (fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => hp _ _ _) (mem_univ z.label))
  simp only [separator, qform, sum_range]
  exact sum_le_sum fun i _ => sum_le_sum fun j _ =>
    pairMajor_bound _ (beforeTest x z.label i) (beforeTest x z.label j) z

theorem separator_bounded (x : TripleVec ho) {l : Samples ho} (hl : Covers 3 l) :
    average l (separator x) ≤ average (initial ho 3) (majorant x) :=
  (average_mono l (separator_le x)).trans_eq (fixed_majorant x l hl)

theorem no_growth (x : TripleVec ho) (r : ℝ)
    (h : ∀ l : Samples ho, Covers 3 l →
      average l (separator x) + r ≤ average (propagate l) (separator x)) : r ≤ 0 := by
  let S : Set ℝ := {a | ∃ l : Samples ho, Covers 3 l ∧ average l (separator x) = a}
  have hs : S.Nonempty := ⟨_, _, initial_covers ho 3, rfl⟩
  have hb : BddAbove S := by
    refine ⟨average (initial ho 3) (majorant x), ?_⟩
    rintro _ ⟨l, hl, rfl⟩
    exact separator_bounded x hl
  have hu : sSup S ≤ sSup S - r := by
    apply csSup_le hs
    rintro _ ⟨l, hl, rfl⟩
    exact le_sub_iff_add_le.mpr ((h l hl).trans (le_csSup hb
      ⟨_, propagate_covers hl, rfl⟩))
  linarith

end

end Paley.Higher.ResidualTree
