/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.MellinBlocksFrames
import Mathlib.Tactic

/-!
The chronological gap condition and its behavior under stripping from either end.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Arithmetic.MellinBlocks

open MonodromyRecord Finset

noncomputable section

open AppendixAAdmissible AppendixACofactor AppendixAPermTransport StabilizerStripping

namespace Frame

variable {P Q U V : Frame} {r s t : MonodromyRecord} {w : List (Fin 4)} {a : Fin 4}

theorem same.fixes_iff (h : P.same Q) (a : Fin 4) : P.fixes a ↔ Q.fixes a := by
  rw [fixes, fixes, h.1, h.2]

theorem apart.reverse (h : P.apart Q w) : Q.apart P w.reverse := by
  rintro ⟨hq, hw⟩
  apply h
  exact ⟨⟨hq.1.symm, hq.2.symm⟩, fun b hb ↦
    (hq.fixes_iff b).mp (hw b (List.mem_reverse.mpr hb))⟩

theorem apart.change (h : P.apart Q w) (hp : U.same P) (hq : V.same Q) :
    U.apart V w := by
  rintro ⟨⟨h1,h2⟩, hw⟩
  apply h
  exact ⟨⟨hp.1.symm.trans (h1.trans hq.1), hp.2.symm.trans (h2.trans hq.2)⟩,
    fun b hb ↦ (hp.fixes_iff b).mp (hw b hb)⟩

theorem apart.tail (h : P.apart Q (a :: w)) (hp : P.fixes a) : P.apart Q w := by
  rintro ⟨hq, hw⟩
  exact h ⟨hq, by simpa only [List.forall_mem_cons] using And.intro hp hw⟩

theorem chain_append {u : List (Fin 4)} (h : PhysicalChain r u)
    (k : PhysicalChain (runWord r u) w) : PhysicalChain r (u ++ w) := by
  induction u generalizing r with
  | nil => exact k
  | cons b u ih => exact ⟨h.1, ih h.2 k⟩

theorem chain_reverse (h : PhysicalChain r w) : PhysicalChain (runWord r w) w.reverse := by
  induction w generalizing r with
  | nil => exact h
  | cons b w ih =>
    rw [List.reverse_cons, runWord]
    apply chain_append (ih h.2)
    rw [runWord_reverse_involution]
    have hp : physical (step r b) := by
      cases w with
      | nil => exact h.2
      | cons => exact h.2.1
    exact ⟨hp, by rw [conferenceStep_involutive]; exact h.1⟩

structure Bridge (P Q : Frame) (r s : MonodromyRecord) (w : List (Fin 4)) : Prop where
  red : ReducedWord w
  out : P.apart Q w
  legal : PhysicalChain (P.put r) w
  eqn : runWord (P.put r) w = Q.put s

theorem Bridge.reverse (h : Bridge P Q r s w) : Bridge Q P s r w.reverse :=
  ⟨ReducedWord.reverse h.red, h.out.reverse, h.eqn ▸ chain_reverse h.legal,
    ((runWord_eq_iff_eq_runWord_reverse ..).mp h.eqn).symm⟩

theorem Bridge.cut (h : Bridge P Q r s (a :: w)) (ha : P.fixes a)
    (hu : U.same P) (he : step (P.put r) a = U.put t) : Bridge U Q t s w := by
  refine ⟨h.red.2, (h.out.tail ha).change hu ⟨rfl,rfl⟩, ?_, ?_⟩
  · rw [← he]
    exact h.legal.2
  rw [← he]
  exact h.eqn

theorem Bridge.dilemma {d e : ℕ} (hr : Cofactor r) (hs : Cofactor s)
    (hd : 2 ≤ d) (he : 2 ≤ e)
    (h : Bridge P Q (opMellin r d) (opMellin s e) w) {b : Fin 4}
    (ha : w.head? = some a) (hb : w.getLast? = some b) : P.fixes a ∨ Q.fixes b := by
  by_contra! hf
  have ht := (Q.gain hs he hf.2).le
  rw [← h.eqn] at ht
  exact reversal_gain_contradiction h.red h.legal ha hb (P.gain hr hd hf.1) ht

def source (g : List DetLetter) : Frame := ⟨gapPerm g, gapFlip g, evenFlip_gapFlip g⟩
def letters (g : List DetLetter) := (recordNF g).confWord.map (gapConj g)

theorem letters_bound (g : List DetLetter) : (letters g).length ≤ g.length := by
  have h : ∀ l, (detNormalFormOfLetter l).confWord.length ≤ 1 := by
    intro l; cases l <;> simp [detNormalFormOfLetter]
  rw [letters, List.length_map]
  induction g with
  | nil => exact le_rfl
  | cons l g ih =>
    rw [recordNF_cons, detNormalFormMul, List.length_cons]
    refine (reduceWord_length_le _).trans ?_
    rw [List.length_append, List.length_map]
    have := h l.adj
    omega

theorem outside {g : List DetLetter} (hg : isOutsidePairStabGap g.reverse) (b : Bool) :
    (source g).apart (axis b) (letters g) := by
  rintro ⟨⟨hp, hs⟩, hw⟩
  apply hg
  apply (inPairStabGap_detPathAdj_iff g.reverse).mp
  rw [detPathAdj, List.map_reverse, List.reverse_reverse]
  change (recordNF g).perm 2 = 2 ∧
    ((recordNF g).mask = 0 ∨ (recordNF g).mask = 2) ∧ _
  refine ⟨?_, ?_, ?_⟩
  · change gapPerm g 1 = 1 at hp
    have u := congrArg lmToRef hp
    simp only [gapPerm, permToLM, Equiv.trans_apply, Equiv.apply_symm_apply] at u
    change (recordNF g).perm.symm 2 = 2 at u
    exact ((recordNF g).perm.symm_apply_eq.mp u).symm
  · change sector (kleinFlip (recordNF g).mask 1) = 0 at hs
    exact (show ∀ m, sector (kleinFlip m 1) = 0 → m = 0 ∨ m = 2 by decide) _ hs
  have hh : ∀ a ∈ (recordNF g).confWord, oddSign a 1 = 0 :=
    fun a ha ↦ (oddSign_gapConj_eq_sector_iff g a).mp (hw (gapConj g a) (List.mem_map_of_mem ha))
  change stripStabilizer 1 0 (recordNF g).confWord = []
  generalize (recordNF g).confWord = v at hh ⊢
  induction v with
  | nil => rfl
  | cons a v ih =>
    rw [stripStabilizer, letterSign, ite_eq_left (hh a (List.mem_cons_self ..))]
    exact ih fun b hb ↦ hh b (List.mem_cons_of_mem a hb)

theorem from_gap {g : List DetLetter} (hg : isOutsidePairStabGap g.reverse) (b c : Bool)
    (hr : Balanced ((axis b).put r))
    (hphys : ∀ k ≤ g.length, physical (applyOpenPath ((axis b).put r) ((g.take k).map .det)))
    (he : applyOpenPath ((axis b).put r) (g.map .det) = (axis c).put s) :
    Bridge ((axis b).thenDo (source g)) (axis c) r s (letters g) := by
  refine ⟨reducedWord_map_injective (recordNF_reduced g) (gapConj_injective g),
    (outside hg c).change (same_axis _ _) ⟨rfl,rfl⟩, ?_, ?_⟩
  · rw [put_then]
    exact (physicalChain_normalForm_full hr hphys).2
  rw [put_then, ← he]
  exact (applyOpenPath_gap_eq_runWord_twist hr g).symm

end Frame

end

end Paley.Arithmetic.MellinBlocks
