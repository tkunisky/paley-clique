/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.FourAxisRationalCost

import Mathlib.Tactic

/-!
From the integer polynomial tests to the hypotheses of the comparison.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Higher.FourAxis

open Matrix Finset Paley.Tree Paley.Tree.Cholesky
open WideCert (Matches lift_matches realMat poly Spec chain)
open WideCert.Spec (real_leading real_coupling real_charge)

noncomputable section

theorem verify {w : Spec ℚ} {m : ℕ} {q q₀ q₁ : ℤ} {A B T D E : ℕ → Table}
    {p r l : ℚ} (hs : ScalarTest (p : ℝ) r l)
    (h : 0 < m ∧ 0 ≤ w.ρ) (hm : (realMat w.M).PosDef)
    (he : ∀ k : Fin (m + 2), Matches q (changeAt w m p 0 k) (A k) ∧
      Matches q (w.coupling m k) (B k) ∧ Matches q (w.charge m k) (T k))
    (hd : ∀ k : Fin (m + 2), Matches q₀ (changeAt w m r (-2) k) (D k))
    (hf : ∀ k : Fin (m + 2), Matches q₁ (changeAt w m r 2 k) (E k))
    (ht : ∀ s ∈ Set.Icc (-1 : ℝ) 1, (poly 12 (m + 1) q T s).PosDef)
    (hc : ∀ s ∈ Set.Icc (-1 : ℝ) 1,
      (chain (poly 12 (m + 1) q A s) (poly 12 (m + 1) q B s) (poly 12 (m + 1) q T s)).PosDef)
    (h₀ : ∀ s ∈ Set.Icc (-1 : ℝ) 1, (poly 12 (m + 1) q₀ D s).PosDef)
    (h₁ : ∀ s ∈ Set.Icc (-1 : ℝ) 1, (poly 12 (m + 1) q₁ E s).PosDef) :
    Feasible w.real m p r l := by
  refine ⟨h.1, hm, ?_, ?_, ?_⟩
  · change 0 ≤ (w.ρ : ℝ)
    exact_mod_cast h.2
  · intro k
    rw [real_coupling, real_charge]
    exact ⟨changed_symm (lift_matches (he k).1).1, (lift_matches (he k).2.1).1,
      (lift_matches (he k).2.2).1⟩
  · intro s hu
    have ha := hc s hu
    have hm := h₀ s hu
    have hp := h₁ s hu
    rw [change_poly (fun k => (he k).1), Rat.cast_zero, zero_smul, add_zero] at ha
    rw [change_poly hd, Rat.cast_neg, Rat.cast_ofNat, neg_smul, ← sub_eq_add_neg] at hm
    rw [change_poly hf, Rat.cast_ofNat] at hp
    refine ⟨hs, ?_, ?_, hm, hp⟩
    · simp only [real_charge, fun k => (lift_matches (he k).2.2).2]
      exact ht s hu
    · simp only [real_coupling, real_charge, fun k => (lift_matches (he k).2.1).2,
        fun k => (lift_matches (he k).2.2).2]
      exact ha

end

end Paley.Higher.FourAxis
