/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.FourAxisLetters
import all Paley.Arithmetic.Row5MellinCommutationCollapse
import all Paley.Arithmetic.Toolkit.AdmissiblePaths
import all Paley.FreeProb.Rows7To12FromOpenWordCascade
import Mathlib.Tactic

/-!
The reduction either stops at a deterministic path or an admissible word, or branches.
Every branch has smaller cost, and the sum of weights is unchanged.
The proof follows the two-axis reduction in Rows7To12FromOpenWordCascadePush.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Higher.FourAxis

open Paley.Arithmetic AppendixAAdmissible AppendixAL2 AppendixAMellinStep
open MellinByConference.Curve.Convolution MellinBlocks
open MellinByConference.Curve.Convolution.Vertex
open SquareAxis (Token Script project extent)
open Paley.FreeProb Row5PureCovariantMarginalClosure
open Row5MellinCommutationCollapsePush Row5CycleWitnessAndBalancedCovClosure
open Row5PunctureAndRuleCombinatorics Row5DetRuleAndCenterComplete
open Row5RuleAndCenterClosing Row5DetAndAltOpenPaths Row5SineDiagonalization
open AmalgamatedCentering NonRetainedDetSheafPush TwistedNonRetainedClosing
open Finset Polynomial.Chebyshev
open scoped Matrix

noncomputable section

private theorem debt_bound (g : List DetLetter) {k : ℕ} (h : g.length ≤ k) :
    debt g ≤ 48 * 3 ^ k := by
  have hk : (g.length : ℝ) ^ 2 ≤ 3 ^ k := by
    exact_mod_cast (nat_sq_le_three_pow _).trans (Nat.pow_le_pow_right (by decide) h)
  unfold debt
  linarith [one_le_pow₀ (n := k) (by norm_num : (1 : ℝ) ≤ 3)]

theorem split_gap (x y : Script) {g : List DetLetter} {o : Bool}
    (hg : retained o g) {p q : Sextet} (hp : fits o p) (hq : fits o q) :
    Splits (x ++ atom o p :: (ds g ++ atom o q :: y)) := by
  obtain ⟨r, f, hr, hd, he, hf, hh⟩ := slide hg hq
  refine ⟨fuseSix p r, fun s => x ++ atom o s :: (ds f ++ y), ?_, ?_, ?_⟩
  · intro i hi
    obtain ⟨ha, hb⟩ := degree_six_le hi
    have ht : fits o i := fun t => by have := hp t; have := hr t; omega
    simp only [size_add, size_cons, size_ds, atom_cost hp, atom_cost ht, atom_cost hq]
    omega
  · simp only [wt_add, wt_cons, wt_ds, atom_dim hp, atom_dim hq, one_mul]
    have H (i : Sextet) (hi : i ∈ fuseSix p r) : tokenWeight (atom o i) = dimSix i := by
      refine atom_dim fun t => ?_
      have := (degree_six_le hi).2
      have := hp t
      have := hr t
      omega
    rw [← mul_sum, ← sum_mul, sum_congr rfl H, conserve_six, hd, mul_assoc]
  · intro F _ _ _ h
    have hn : Quartet.matOpNormLe (QuartetSquare.matrix h (atom o p)) (dimSix p) := by
      simpa only [QuartetSquare.eval, Matrix.mul_one, weight, List.map_cons, List.map_nil,
        List.prod_cons, List.prod_nil, mul_one, atom_dim hp] using
        eval_bound h [atom o p]
    have step := ((((hh F h).mul_left hn).mul_right
      (eval_bound h y)).mul_left (eval_bound h x))
    rw [← Matrix.mul_assoc (QuartetSquare.matrix h (atom o p)) (QuartetSquare.matrix h (atom o r)),
      fuse hp hr, Finset.sum_mul, Finset.sum_mul, Finset.mul_sum] at step
    simp only [eval_append, QuartetSquare.eval, Matrix.mul_assoc] at step ⊢
    refine step.mono ?_
    rw [wt_add, wt_cons, wt_add, wt_cons, wt_ds, atom_dim hp, atom_dim hq, one_mul]
    have hx := wt_nonneg x
    have hy := wt_nonneg y
    have hp0 : 0 ≤ dimSix p := by unfold dimSix dim dimPair; positivity
    have hq0 : 0 ≤ dimSix q := by unfold dimSix dim dimPair; positivity
    rw [show weight x * (dimSix p * (debt g * dimSix q) * weight y) =
      debt g * (weight x * (dimSix p * (dimSix q * weight y))) by unfold weight; ring]
    apply mul_le_mul_of_nonneg_right (debt_bound g _) (by positivity)
    simp only [size_add, size_cons, size_ds]
    omega

private theorem erase_identity (x y : Script) (s : Token)
    (hs : (∃ n ≤ 1, s = .ordinary n) ∨ s = .mellin 0 0 0 0 0 0) :
    Splits (x ++ s :: y) := by
  have h : 0 < cost s ∧ tokenWeight s = 1 := by
    rcases hs with ⟨n, hn, rfl⟩ | rfl
    · simp [cost, tokenWeight, max_eq_right hn]
    · norm_num [cost, tokenWeight]
  refine ⟨{(((0,0), (0,0)), (0,0))}, fun _ => x ++ y, ?_, ?_, ?_⟩
  · intros
    simp only [size_add, size_cons]
    omega
  · simp only [sum_singleton, wt_add, wt_cons, h.2, one_mul]
  · intro F _ _ _ hq
    have he : QuartetSquare.matrix hq s = 1 := by
      rcases hs with ⟨n, hn, rfl⟩ | rfl
      · simp [QuartetSquare.matrix, ordinaryOp, Nat.sub_eq_zero_of_le hn, Matrix.diagonal_one]
      · exact six_zero hq
    rw [sum_singleton, eval_append, eval_append, QuartetSquare.eval, he, Matrix.one_mul]
    exact (Near.of_eq rfl).mono (mul_nonneg (by positivity) (wt_nonneg _))

private def History (w y : Script) (t : Option Bool) (g : List DetLetter) : Prop :=
  (∃ x : Script, w = x ++ y) ∧
    ∀ o : Bool, t = some o → ∃ (x : Script) (p : Sextet), fits o p ∧
      w = x ++ atom o p :: (ds g ++ y)

private theorem no_split (w : Script) (hn : ¬ Splits w) (y : Script)
    (t : Option Bool) (g : List DetLetter) (hh : History w y t g) :
    AdmissibleFrom t g (project y) := by
  induction y generalizing t g with
  | nil => trivial
  | cons s y ih =>
    obtain ⟨⟨x, hx⟩, hp⟩ := hh
    change AdmissibleFrom t g (SquareAxis.mark s :: project y)
    have tail : w = (x ++ [s]) ++ y := by simpa using hx
    have keep (o : Bool) (q : Sextet) (hq : fits o q) (hs : s = atom o q) :
        (t = some o → ¬ retained o g) ∧ AdmissibleFrom (some o) [] (project y) := by
      subst s
      constructor
      · intro ht hg
        obtain ⟨u, p, hf, he⟩ := hp o ht
        exact hn (he.symm ▸ split_gap u y hg hf hq)
      · refine ih _ _ ⟨⟨_, tail⟩, ?_⟩
        rintro b hb
        cases hb
        exact ⟨x, q, hq, hx⟩
    cases s with
    | det l =>
      refine ih t (g ++ [l]) ⟨⟨_, tail⟩, ?_⟩
      intro o ho
      obtain ⟨z, p, hf, he⟩ := hp o ho
      exact ⟨z, p, hf, by simpa [ds] using he⟩
    | ordinary n =>
      have hn' : 2 ≤ n := by
        by_contra! he
        exact hn (hx.symm ▸ erase_identity x y _ (.inl ⟨n, by omega, rfl⟩))
      have hk := keep true (((n - 1, 0), (0,0)), (0,0)) (fun _ => rfl)
        (by simp [atom, Nat.sub_add_cancel
        (show 1 ≤ n by omega)])
      exact ⟨hn', hk.1, hk.2⟩
    | mellin a b c d e f =>
      have hk := keep false (((a, b), (c,d)), (e,f)) (by simp [fits]) rfl
      refine ⟨?_, hk.1, hk.2⟩
      by_contra! he
      have ha : a = 0 := by omega
      have hb : b = 0 := by omega
      have hc : c = 0 := by omega
      have hd : d = 0 := by omega
      have he' : e = 0 := by omega
      have hf : f = 0 := by omega
      subst a b c d e f
      exact hn (hx.symm ▸ erase_identity x y _ (.inr rfl))

theorem classify (w : Script) :
    (∃ g, w = ds g) ∨ SquareAxis.Valid w ∨ Splits w := by
  by_cases hs : Splits w
  · exact .inr (.inr hs)
  by_cases hi : HasOpenInsertion (project w)
  · exact .inr (.inl ⟨hi, no_split w hs w none [] ⟨⟨[], rfl⟩, by simp⟩⟩)
  left
  clear hs
  induction w with
  | nil => exact ⟨[], rfl⟩
  | cons s w ih =>
    change ¬ HasOpenInsertion (SquareAxis.mark s :: project w) at hi
    obtain ⟨g, rfl⟩ := ih fun ⟨u, hu, he⟩ => hi ⟨u, List.mem_cons_of_mem _ hu, he⟩
    cases s with
    | det l => exact ⟨l :: g, rfl⟩
    | _ => exact False.elim (hi ⟨_, List.mem_cons_self, rfl⟩)

end

end Paley.Higher.FourAxis
