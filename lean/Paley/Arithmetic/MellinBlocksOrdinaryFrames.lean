/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.MellinBlocksMixedTests
public import Paley.Arithmetic.MellinBlocksGaps
import Mathlib.Tactic

/-!
Moving masks and permutations past both kinds of insertion.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Arithmetic.MellinBlocks

open MonodromyRecord Finset

noncomputable section

open AppendixAAdmissible AppendixACofactor AppendixAPermTransport StabilizerStripping
open AppendixAUnified AppendixAPreparation
open AppendixAWeil AppendixAWeil.QuadraticVariation

namespace Frame

variable {r s : MonodromyRecord} {d e : ℕ}

theorem cof (P : Frame) (h : Cofactor r) : Cofactor (P.put r) :=
  cofactor_opTwist h P.perm P.even

def beforeOrd (P : Frame) (d : ℕ) : Frame :=
  ⟨P.perm, fun i ↦ P.bits i ^^ (ordFlip d i ^^ ordFlip d (P.perm i)),
    evenFlip_ordTwist P.even d P.perm⟩

theorem put_ord (P : Frame) (r : MonodromyRecord) (d : ℕ) :
    P.put (opOrdinary r d) = opOrdinary ((P.beforeOrd d).put r) d :=
  (opOrdinary_opTwist r d P.perm (φ := P.bits) (ψ := (P.beforeOrd d).bits) fun _ ↦ rfl).symm

theorem gain_ord (P : Frame) (hr : Cofactor r) (hd : 2 ≤ d) (a : Fin 4) :
    0 ≤ transportGain (P.put (opOrdinary r d)) a := by
  rw [put_ord]
  have h := (P.beforeOrd d).cof hr
  exact ordinary_first_gain_nonneg h.1 h.2.1 h.2.2.2 hd a

theorem singleton (P : Frame) (r : MonodromyRecord) :
    (P.put r).eval centralTrivialSingleton =
      r.eval (point (P.perm.symm 1) (sector (P.bits (P.perm.symm 1))) 0) := by
  rw [put, eval_opTwist]
  congr 1
  funext x
  cases x with
  | defect => rfl
  | block i c n =>
    have h : ∀ j b k, centralTrivialSingleton (.block j b k) =
        if j = 1 ∧ b = 0 ∧ k = 0 then 1 else 0 := by
      intro j b k
      fin_cases j <;> fin_cases b <;> cases k <;> rfl
    have hf : fl (P.bits i) c = 0 ↔ c = sector (P.bits i) :=
      (show ∀ b c, fl b c = 0 ↔ c = sector b by decide) _ _
    simp only [twistAtom_block, h, point, ← P.perm.eq_symm_apply, hf, eq_comm (a := n)]
    by_cases hi : i = P.perm.symm 1 <;> simp [hi]

theorem put_mel (P : Frame) (hr : Cofactor r) (e : ℕ) :
    ∃ u f, Cofactor u ∧ P.put (opMellin r e) =
      orient (opMellin u e) P.place (P.bits 1) f := by
  let σ := P.perm.trans (Equiv.swap 1 P.place)
  have h1 : σ 1 = 1 := Equiv.swap_apply_right ..
  have hσ : σ.trans (Equiv.swap 1 P.place) = P.perm := by
    ext i
    simp only [σ, Equiv.trans_apply, Equiv.swap_apply_self]
  have hs : σ.symm 1 = 1 := by rw [Equiv.symm_apply_eq, h1]
  have hφ : (fun i => P.bits (σ.symm i)) = orientFlip (P.bits 1) (P.bits (σ.symm 0)) := by
    simpa only [hs] using eq_orientFlip_of_evenFlip (evenFlip_comp P.even σ.symm)
  refine ⟨opTwist r σ (fun _ ↦ false), P.bits (σ.symm 0),
    cofactor_opTwist hr σ evenFlip_false, ?_⟩
  rw [← opMellin_opTwist_of_fix_one hr.2.1 e h1, orient_eq_opTwist, ← hφ,
    opTwist_opTwist, hσ, put]
  simp only [Equiv.symm_apply_apply, Bool.false_xor]

theorem relabel (P : Frame) :
    ∃ h : List DetLetter, (∀ r, applyOpenPath r (h.map .det) = P.put r) ∧
      ∀ g, (recordNF (g ++ h)).confWord = (recordNF g).confWord := by
  obtain ⟨π, hπ⟩ := perm_exists P.perm
  refine ⟨[.mask (P.bits 0) (P.bits 1), .perm π], ?_, ?_⟩
  · intro r
    change opPerm (opMask r _ _) π = P.put r
    rw [opPerm_eq_opTwist, hπ, opMask_eq_opTwist, ← eq_orientFlip_of_evenFlip P.even,
      opTwist_opTwist, put]
    simp only [Bool.xor_false]
    rfl
  intro g
  induction g with
  | nil => rfl
  | cons l g ih =>
    simp only [List.cons_append, recordNF_cons, detNormalFormMul, ih]

/-- A path with physical intermediate records and no consecutive cancellations. -/
structure Segment (r s : MonodromyRecord) (w : List (Fin 4)) : Prop where
  red : ReducedWord w
  legal : PhysicalChain r w
  eqn : runWord r w = s

variable {w : List (Fin 4)} {g : List DetLetter}

theorem Segment.reverse (h : Segment r s w) : Segment s r w.reverse :=
  ⟨ReducedWord.reverse h.red, h.eqn ▸ chain_reverse h.legal,
    ((runWord_eq_iff_eq_runWord_reverse ..).mp h.eqn).symm⟩

theorem Segment.tail {a : Fin 4} {t : MonodromyRecord} (h : Segment r s (a :: w))
    (ht : step r a = t) : Segment t s w := by
  subst t
  exact ⟨h.red.2, h.legal.2, h.eqn⟩

theorem segment_gap (hr : Balanced r)
    (hphys : ∀ k ≤ g.length, physical (applyOpenPath r ((g.take k).map .det)))
    (he : applyOpenPath r (g.map .det) = s) :
    Segment ((source g).put r) s (letters g) :=
  ⟨reducedWord_map_injective (recordNF_reduced g) (gapConj_injective g),
    (physicalChain_normalForm_full hr hphys).2,
    (applyOpenPath_gap_eq_runWord_twist hr g).symm.trans he⟩

theorem letters_ne (hg : (recordNF g).confWord ≠ []) : letters g ≠ [] := by
  simpa only [letters, ne_eq, List.map_eq_nil_iff] using hg

theorem Segment.ordinary {P : Frame} (hr : Cofactor r) (hd : 2 ≤ d)
    (h : Segment (P.put (opOrdinary r d)) s w)
    (req : Bool) (hne : req = true → w ≠ []) : PrecededByOrdinary s req := by
  rw [put_ord] at h
  exact ⟨_, _, _, (P.beforeOrd d).cof hr, hd, hne, h.red, h.legal, h.eqn⟩

theorem Segment.mellin {P : Frame} (hr : Cofactor r) (he : 2 ≤ e)
    (h : Segment (P.put (opMellin r e)) s w)
    (hf : ∀ a, w.head? = some a → ¬P.fixes a) : PrecededByMellin s := by
  obtain ⟨u, f, hu, hu'⟩ := P.put_mel hr e
  rw [hu'] at h
  exact ⟨u, e, P.place, P.bits 1, f, w, hu, he, hf, h.red, h.legal, h.eqn⟩

theorem Segment.oo {P : Frame} (hr : Cofactor r) (hd : 2 ≤ d)
    (hs : Cofactor s) (he : 2 ≤ e) (hb : Balanced (opOrdinary r d))
    (hg : ∀ a, transportGain (opOrdinary r d) a ≠ 0)
    (h : Segment (P.put (opOrdinary r d)) (opOrdinary s e) w) (hne : w ≠ []) :
    False := by
  cases w with
  | nil => exact hne rfl
  | cons a w =>
    have hp : 0 < transportGain (P.put (opOrdinary r d)) a := by
      refine lt_of_le_of_ne (P.gain_ord hr hd a) ?_
      obtain ⟨b, -, -, hb'⟩ := P.step_put hb a
      rw [hb']
      exact (hg b).symm
    rw [put_ord] at h hp
    exact ordinary_to_ordinary_reversal_impossible hs he h.red h.legal rfl hp h.eqn

end Frame

end

end Paley.Arithmetic.MellinBlocks
