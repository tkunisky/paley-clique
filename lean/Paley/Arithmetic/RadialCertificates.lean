/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.RadialGains
import all Paley.Arithmetic.LocalMonodromyCones
import all Paley.Arithmetic.MonodromyDescent
import Mathlib.Tactic

/-!
Checking the small pairs of axes and the prior cubic insertion in the old mixed switch.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Arithmetic.MellinBlocks.Radial

open MonodromyRecord Finset

noncomputable section

structure Witness where
  v : Weights
  s : Weights
  out : OutputWeights

def rotated (i : Fin 3) (c f : Bool) (y : Test) : Test :=
  fun x ↦ (orient (unit x) i c f).eval y

theorem rotated_tail {b : ℕ} {y : Test} (h : Tail b y) (i : Fin 3) (c f : Bool) :
    Tail b (rotated i c f y) := h.transport i c f

theorem eval_rotated (r : MonodromyRecord) (i : Fin 3) (c f : Bool) (y : Test) :
    r.eval (rotated i c f y) = (orient r i c f).eval y := rfl

def checkSmall (d : ℕ) (i : Fin 3) (c f : Bool) (w : Witness) :=
  decide (0 < w.v.strict + w.s.strict) &&
  verify (w.out.cut + 3 * 2) w.v (pull 2 (rotated i c f w.out.test)) &&
  verify (w.out.cut + shift d) w.s (fun x ↦ (mellinRay d x).eval (fun z ↦ (-1) * w.out.test z))

theorem small_sound {r s : MonodromyRecord} {d : ℕ} {i : Fin 3} {c f : Bool}
    (hr : Cofactor r) (hs : Cofactor s) {w : Witness}
    (h : checkSmall d i c f w = true) : orient (op r 2) i c f ≠ opMellin s d := by
  simp only [checkSmall, Bool.and_eq_true, decide_eq_true_eq] at h
  intro e
  have a := sound hr (tail (rotated_tail w.out.tail i c f) 2) h.1.2
  rw [← eval_op, eval_rotated, e] at a
  have ht : Tail w.out.cut (fun z ↦ (-1) * w.out.test z) := by
    simpa only [neg_one_mul, mul_neg_one] using w.out.tail.mul (-1)
  have b := sound hs (ht.mellin d) h.2
  have he : (opMellin s d).eval (fun z ↦ (-1) * w.out.test z) =
      - (opMellin s d).eval w.out.test := by
    simpa only [zero_mul, add_zero, neg_one_mul] using
      (opMellin s d).linear w.out.test extra (-1) 0
  change (w.s.strict : ℤ) ≤ (opMellin s d).eval _ at b
  rw [he] at b
  omega

def checkPrior (side : Bool) (w : List (Fin 4)) (d : ℕ) (i : Fin 3) (c f : Bool)
    (z : Witness) :=
  let p := Plan.guard 1 (walk false (switchPlan side) w.reverse 0)
  let u := z.out
  let l := if side then z.v else z.s
  let t := if side then z.s else z.v
  decide (0 < l.strict + t.strict) &&
    verify (p.bound u.cut + 3 * d) l (pull d (rotated i c f (p.fast l u.test))) &&
    verifyBranch (.guard 0 (switchPlan (!side))) t u

def predecessor (side : Bool) (w : List (Fin 4)) (d : ℕ) (i : Fin 3) (c f : Bool)
    (r : MonodromyRecord) :=
  let p := Plan.guard 1 (walk false (switchPlan side) w.reverse 0)
  p.output (orient (op r d) i c f)

theorem prior_sound {r s : MonodromyRecord} {d : ℕ} {i : Fin 3} {c f side : Bool}
    {w : List (Fin 4)} (hr : Cofactor r) (hs : Cofactor s)
    (hp : (Plan.guard 1 (walk false (switchPlan side) w.reverse 0)).valid (orient (op r d) i c f))
    {z : Witness} (h : checkPrior side w d i c f z = true) :
    predecessor side w d i c f r + (switchPlan (!side)).output s ≠ 0 := by
  let p := Plan.guard 1 (walk false (switchPlan side) w.reverse 0)
  let l := if side then z.v else z.s
  let t := if side then z.s else z.v
  simp only [checkPrior, Arithmetic.fast_eq, Bool.and_eq_true, decide_eq_true_eq] at h
  have a := sound hr (tail (rotated_tail (p.tail l z.out.tail) i c f) d) h.1.2
  rw [← eval_op, eval_rotated] at a
  have b := a.trans (p.pull_le l _ hp z.out.test)
  have ht : Input (.guard 0 (switchPlan (!side))) s := by
    refine ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2, ?_⟩
    cases side <;> trivial
  have e := verifyBranch_sound h.2 ht
  intro eq
  have he := congrArg (fun x : MonodromyRecord ↦ x.eval z.out.test) eq
  change (l.strict : ℤ) ≤ (predecessor side w d i c f r).eval z.out.test at b
  change (t.strict : ℤ) ≤ ((switchPlan (!side)).output s).eval z.out.test at e
  have hz : 0 < l.strict + t.strict := h.1.1
  simp only [eval_add, eval_zero] at he
  omega

structure Prior where
  side : Bool
  word : List (Fin 4)
  dim : ℕ
  place : Fin 3
  flip : Bool
  axis : Bool
  deriving DecidableEq

def priorList (v : Bool) (w : List (Fin 4)) : List Prior :=
  [0,1,2].flatMap fun i ↦ [false,true].flatMap fun c ↦
    if w.getLast?.any (fun a ↦ oddSign a i == sector c) then [] else
      [2,3].flatMap fun d ↦ [false,true].map fun f ↦ ⟨v,w,d,i,c,f⟩

def allPrior : List Prior :=
  [true,false].flatMap fun v ↦ (alive v).flatMap (priorList v)

def checkRow (p : Prior × Witness) :=
  checkPrior p.1.side p.1.word p.1.dim p.1.place p.1.flip p.1.axis p.2

def covered (p : Prior) := ∃ z, checkRow (p,z) = true

theorem checked {l : List (Prior × Witness)} (h : l.all checkRow = true)
    {p : Prior} (hp : p ∈ l.map Prod.fst) : covered p := by
  obtain ⟨⟨q,z⟩,h',e⟩ := List.mem_map.mp hp
  subst p
  exact ⟨z, List.all_eq_true.mp h _ h'⟩

end

end Paley.Arithmetic.MellinBlocks.Radial
