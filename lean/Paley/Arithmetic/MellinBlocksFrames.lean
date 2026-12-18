/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.MellinBlocksWeights
public import Paley.Arithmetic.Toolkit.PermTransport
import Mathlib.Tactic

/-!
Changing the marked coordinates at the ends of a conference word.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Arithmetic.MellinBlocks

open MonodromyRecord Finset

noncomputable section

open AppendixAAdmissible AppendixACofactor AppendixAPermTransport StabilizerStripping

structure Frame where
  perm : Equiv.Perm (Fin 3)
  bits : Fin 3 → Bool
  even : EvenFlip bits

namespace Frame

def put (P : Frame) (r : MonodromyRecord) := opTwist r P.perm P.bits
def place (P : Frame) := P.perm 1
def sign (P : Frame) := sector (P.bits 1)
def fixes (P : Frame) (a : Fin 4) := oddSign a P.place = P.sign

def same (P Q : Frame) := P.place = Q.place ∧ P.sign = Q.sign
def apart (P Q : Frame) (w : List (Fin 4)) :=
  ¬(P.same Q ∧ ∀ a ∈ w, P.fixes a)

def axis (b : Bool) : Frame := ⟨1, orientFlip false b, evenFlip_orientFlip ..⟩
def swap : Frame := ⟨swap02, fun _ ↦ false, evenFlip_false⟩

def thenDo (P Q : Frame) : Frame :=
  ⟨P.perm.trans Q.perm, fun i ↦ P.bits i ^^ Q.bits (P.perm i),
    evenFlip_xor P.even (evenFlip_comp Q.even P.perm)⟩

def inv (P : Frame) : Frame :=
  ⟨P.perm.symm, fun i ↦ P.bits (P.perm.symm i), evenFlip_comp P.even _⟩

theorem put_then (P Q : Frame) (r : MonodromyRecord) :
    (P.thenDo Q).put r = Q.put (P.put r) := (opTwist_opTwist ..).symm

theorem inv_put (P : Frame) (r : MonodromyRecord) : P.inv.put (P.put r) = r := by
  rw [put, put, opTwist_opTwist]
  refine Eq.trans (opTwist_congr _ ?_ ?_) (opTwist_one r)
  · exact Equiv.self_trans_symm _
  intro i
  simp [inv]

theorem axis_put (b : Bool) (r : MonodromyRecord) :
    (axis b).put r = if b then opMask r true false else r := by
  cases b
  · have h : (axis false).bits = fun _ ↦ false := by funext i; revert i; decide
    rw [put, h]
    exact opTwist_one r
  exact (opMask_eq_opTwist ..).symm

theorem swap_put (r : MonodromyRecord) : swap.put r = opPerm r permRj := by
  rw [opPerm_eq_opTwist, permToLM_permRj]
  rfl

theorem same_axis (P : Frame) (b : Bool) : ((axis b).thenDo P).same P := by
  refine ⟨rfl, ?_⟩
  change sector (false ^^ P.bits 1) = _
  rw [Bool.false_xor]
  rfl

theorem same_swap (P : Frame) : (swap.thenDo P).same P := by
  refine ⟨?_, ?_⟩
  · change P.perm (swap02 1) = _
    rw [swap02_one]
    rfl
  change sector (false ^^ P.bits (swap02 1)) = _
  rw [swap02_one, Bool.false_xor]
  rfl

theorem perm_exists (σ : Equiv.Perm (Fin 3)) : ∃ π, permToLM π = σ := by
  refine ⟨(lmToRef.symm.trans σ).trans lmToRef, ?_⟩
  ext
  simp [permToLM]

theorem signs (P : Frame) (a : Fin 4) :
    ∃ b : Fin 4, ∀ i, oddSign a (P.perm i) = fl (P.bits i) (oddSign b i) := by
  obtain ⟨π, hπ⟩ := perm_exists P.perm
  have hu : ∃ m, P.bits = kleinFlip m := by
    refine ⟨maskToFin4 (P.bits 0) (P.bits 1), ?_⟩
    refine (eq_orientFlip_of_evenFlip P.even).trans ?_
    exact (show ∀ u v : Bool, orientFlip v u = kleinFlip (maskToFin4 u v) by
      intro u v; funext i; revert u v i; decide) _ _
  obtain ⟨m, hm⟩ := hu
  refine ⟨xorFin4 m (actConf π⁻¹ a), fun i ↦ ?_⟩
  rw [← hπ, hm, ← oddSign_xorFin4, ← oddSign_actConf π (actConf π⁻¹ a) i,
    actConf_actConf_inv]

theorem step_put (P : Frame) {r : MonodromyRecord} (hr : Balanced r) (a : Fin 4) :
    ∃ b, step (P.put r) a = P.put (step r b) ∧
      (P.fixes a ↔ oddSign b 1 = 0) ∧ transportGain (P.put r) a = transportGain r b := by
  obtain ⟨b, hb⟩ := P.signs a
  have h : step (P.put r) a = P.put (step r b) := step_opTwist _ _ hb (hr _)
  refine ⟨b, h, ?_, ?_⟩
  · rw [fixes, place, sign, hb, sector_eq_fl, fl_inj]
  have he := congrArg (fun s ↦ rk s 0) h
  simp only [put, rk_step, rk_opTwist, add_right_inj] at he
  exact he

theorem gain {r : MonodromyRecord} (P : Frame) (hr : Cofactor r) {d : ℕ} (hd : 2 ≤ d)
    {a : Fin 4} (h : ¬P.fixes a) : 0 < transportGain (P.put (opMellin r d)) a := by
  obtain ⟨b, -, h1, h2⟩ := P.step_put (balanced_mellin _ hr.2.1 d) a
  rw [h2]
  apply mellin_first_gain_pos hr hd
  exact ((show ∀ b, oddSign b 1 = 0 ∨ oddSign b 1 = 1 by decide) b).resolve_left
    (mt h1.mpr h)

end Frame

end

end Paley.Arithmetic.MellinBlocks
