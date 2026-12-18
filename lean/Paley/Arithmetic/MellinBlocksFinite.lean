/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.MellinBlocksGaps
import Mathlib.Tactic

/-!
Reduction of the empty conference word to a sign change or a change of central mark.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Arithmetic.MellinBlocks

open MonodromyRecord Finset

noncomputable section

open AppendixAAdmissible AppendixACofactor AppendixAPermTransport StabilizerStripping

namespace Frame

def spin (b : Bool) : Frame := if b then swap else axis false

theorem spin_same (b : Bool) (P : Frame) : ((spin b).thenDo P).same P := by
  cases b
  · exact same_axis _ _
  exact same_swap _

theorem spin_twice (b : Bool) (r : MonodromyRecord) :
    (spin b).put ((spin b).put r) = r := by
  cases b
  · simp [spin, axis_put]
  change swap.put (swap.put r) = r
  unfold put
  rw [opTwist_opTwist]
  refine Eq.trans (opTwist_congr _ ?_ ?_) (opTwist_one r)
  · ext i
    fin_cases i <;> rfl
  exact fun _ ↦ rfl

theorem normal_perm (σ : Equiv.Perm (Fin 3)) :
    ∃ u v, let τ := ((spin u).perm.trans σ).trans (spin v).perm.symm
           τ = 1 ∨ τ = Equiv.swap 0 1 := by
  have h : ∃ v, (σ.trans (spin v).perm.symm) 1 ≠ 2 := by
    by_cases h1 : σ 1 = 2
    · refine ⟨true, ?_⟩
      rw [Equiv.trans_apply, h1]
      decide
    exact ⟨false, h1⟩
  obtain ⟨v, hv⟩ := h
  let ρ := σ.trans (spin v).perm.symm
  change ρ 1 ≠ 2 at hv
  have h' : ρ 1 = 1 ∨ ρ 1 = 0 := by omega
  rcases h' with h1 | h1
  · rcases perm_fix_one h1 with e | e
    · exact ⟨false, v, Or.inl e⟩
    refine ⟨true, v, Or.inl ?_⟩
    change swap02.trans ρ = 1
    rw [e]
    ext i
    fin_cases i <;> rfl
  have H : (ρ.trans (Equiv.swap 0 1)) 1 = 1 := by
    rw [Equiv.trans_apply, h1, Equiv.swap_apply_left]
  rcases perm_fix_one H with e | e
  · refine ⟨false, v, Or.inr ?_⟩
    change ρ = Equiv.swap 0 1
    exact (show ρ = (ρ.trans (Equiv.swap 0 1)).trans (Equiv.swap 0 1) by
      ext; simp).trans (by rw [e]; rfl)
  refine ⟨true, v, Or.inr ?_⟩
  change swap02.trans ρ = Equiv.swap 0 1
  apply Equiv.ext
  intro i
  apply (Equiv.swap (0 : Fin 3) 1).injective
  change (ρ.trans (Equiv.swap 0 1)) (swap02 i) = _
  rw [e]
  fin_cases i <;> rfl

def Normal (P : Frame) : Prop := (P.perm = 1 ∧ P.bits 1 = true) ∨ P.perm = Equiv.swap 0 1

theorem normal {P Q : Frame} {r s : MonodromyRecord} (h : Bridge P Q r s []) :
    ∃ u v, ∃ R : Frame, R.Normal ∧ R.put ((spin u).put r) = (spin v).put s := by
  obtain ⟨u, v, huv⟩ := normal_perm (P.perm.trans Q.perm.symm)
  let F := (spin u).thenDo P
  let G := (spin v).thenDo Q
  let H := F.thenDo G.inv
  refine ⟨u, v, H, ?_, ?_⟩
  · change H.perm = 1 ∨ H.perm = Equiv.swap 0 1 at huv
    rcases huv with he | he
    · refine Or.inl ⟨he, ?_⟩
      have ee : G.perm.symm (F.perm 1) = 1 := DFunLike.congr_fun he 1
      have eg : F.perm 1 = G.perm 1 := G.perm.symm_apply_eq.mp ee
      have hh := h.out.change (spin_same u P) (spin_same v Q)
      by_contra! hn
      apply hh
      refine ⟨⟨eg, ?_⟩, by simp⟩
      change ¬(F.bits 1 ^^ G.bits (G.perm.symm (F.perm 1))) = true at hn
      rw [ee] at hn
      change sector (F.bits 1) = sector (G.bits 1)
      cases hf : F.bits 1 <;> cases hg : G.bits 1 <;> simp_all only [Bool.false_xor,
        Bool.xor_false, not_true_eq_false]
    exact Or.inr he
  have g : F.put ((spin u).put r) = G.put ((spin v).put s) := by
    simp only [F, G, put_then, spin_twice]
    exact h.eqn
  rw [show H = F.thenDo G.inv by rfl, put_then, g, inv_put]

def reflection (a b : Bool) : Frame :=
  ⟨Equiv.swap 0 1, orientFlip b a, evenFlip_orientFlip ..⟩

theorem reflect_flip {r s : MonodromyRecord} (hr : Balanced r)
    (h : (reflection false false).put r = s) :
    (reflection true true).put (opMask (step r 0) true false) =
      opMask (step s 0) true false := by
  subst s
  have hs : step ((reflection false false).put r) 0 =
      (reflection false false).put (step r 0) :=
    step_opTwist _ _ (by intro i; revert i; decide) (hr _)
  rw [hs, opMask_eq_opTwist, opMask_eq_opTwist, put, put, opTwist_opTwist, opTwist_opTwist]
  exact opTwist_congr _ rfl (by intro i; revert i; decide)

theorem reflect_inverse (r : MonodromyRecord) (a b : Bool) :
    (reflection b a).put ((reflection a b).put r) = r := by
  rw [put, put, opTwist_opTwist]
  refine Eq.trans (opTwist_congr _ ?_ ?_) (opTwist_one r)
  · exact Equiv.self_trans_symm _
  intro i; revert a b i; decide

theorem Normal.cases {P : Frame} (h : P.Normal) (r : MonodromyRecord) :
    (∃ b, P.put r = opMask r b true) ∨
      (∃ a b, P.put r = (reflection a b).put r) := by
  have hf := eq_orientFlip_of_evenFlip P.even
  rcases h with ⟨h1, h2⟩ | h
  · left
    refine ⟨P.bits 0, ?_⟩
    rw [h2] at hf
    rw [put, opMask_eq_opTwist, h1]
    exact opTwist_congr _ rfl (congrFun hf)
  right
  exact ⟨P.bits 0, P.bits 1, opTwist_congr _ h (congrFun hf)⟩

end Frame

end

end Paley.Arithmetic.MellinBlocks
