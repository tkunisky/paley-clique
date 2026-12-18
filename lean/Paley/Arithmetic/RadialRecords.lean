/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.MellinBlocksWeights
import all Paley.Arithmetic.LocalMonodromyCones

import Mathlib.Tactic

/-!
The record of a cubic ray has endpoint shifts three apart from the center in degree one.
A central block retains its reduced length, with the sector determined by parity.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Arithmetic.MellinBlocks.Radial

open MonodromyRecord Finset

noncomputable section

def grid (d : ℕ) (w : ℤ) :=
  series (fun j => weightBlock (w + 6 * j - 3 * ((d : ℤ) - 1))) d

def body (d : ℕ) : Atom → MonodromyRecord
  | .defect => (d : ℤ) • unit .defect
  | .block i c n =>
    if i = 1 then
      let a := if d % 2 = 0 then flipSector c else c
      (d : ℤ) • shorten 1 a ((if c = 0 then n else n + 1) + if a = 0 then 1 else 0)
    else if c = 0 then grid d (if i = 0 then -((n : ℤ) + 1) else n + 1)
    else (d : ℤ) • unit (.block i c n)

def raw (d : ℕ) (x : Atom) := body d x + parabolic (evenSign 0) x • grid d 0

def ray (d : ℕ) (x : Atom) :=
  let r := raw d x
  r + (rk r 0 - rk r 1) • unit (.block 1 0 0)

def op (r : MonodromyRecord) (d : ℕ) := r.bind (ray d)

def pull (d : ℕ) (y : Test) : Test := fun x ↦ (ray d x).eval y

theorem eval_op (r : MonodromyRecord) (d : ℕ) (y : Test) :
    (op r d).eval y = r.eval (pull d y) := rfl

private theorem endpoint_grid (d : ℕ) (w : ℤ) :
    rk (grid d w) 2 - rk (grid d w) 0 = d * w := by
  let g := fun j : ℕ => weightBlock (w + 6 * j - 3 * ((d : ℤ) - 1))
  have aux (n : ℕ) :
      rk (series g n) 2 - rk (series g n) 0 = (n : ℤ) * (w + 3 * (n - (d : ℤ))) := by
    induction n with
    | zero => simp [series, rk]
    | succ n ih =>
      have h := endpoint_weight (w + 6 * n - 3 * ((d : ℤ) - 1))
      change rk (g n) 2 - rk (g n) 0 = _ at h
      rw [series]
      change rk (series g n) 2 + rk (g n) 2 - (rk (series g n) 0 + rk (g n) 0) = _
      rw [add_sub_add_comm, ih, h]
      push_cast
      ring
  simpa [grid, g] using aux d

theorem body_center (d : ℕ) (c : Fin 3) (k : ℕ) :
    rk ((d : ℤ) • shorten 1 c k) 2 - rk ((d : ℤ) • shorten 1 c k) 0 = 0 := by
  cases k <;> simp [rk, shorten, rankTest]

theorem difference (d : ℕ) (x : Atom) :
    rk (ray d x) 2 - rk (ray d x) 0 =
      (d : ℤ) * (rankTest 2 x - rankTest 0 x) := by
  have h : rk (body d x) 2 - rk (body d x) 0 =
      (d : ℤ) * (rankTest 2 x - rankTest 0 x) := by
    cases x with
    | defect => simp [body, rk, rankTest]
    | block i c n =>
      fin_cases i <;> by_cases hc : c = 0 <;>
        simp [body, endpoint_grid, body_center, rankTest, hc] <;>
        simp [rk, rankTest]; ring
  have e := endpoint_grid d 0
  unfold rk at e h ⊢
  simp only [ray, raw, eval_add, eval_scale, eval_unit]
  rw [show rankTest 2 (.block 1 0 0) = 0 from rfl,
    show rankTest 0 (.block 1 0 0) = 0 from rfl]
  simp only [mul_zero, add_zero, add_sub_add_comm, h, ← mul_sub, e]

theorem balanced (r : MonodromyRecord) (hr : Balanced r) (d : ℕ) :
    Balanced (op r d) := by
  intro i
  fin_cases i
  · rfl
  · change r.eval (fun x => rk (ray d x) 1) = r.eval (fun x => rk (ray d x) 0)
    congr 1
    funext x
    simp [ray, rk, rankTest]
  · have h := r.linear (fun x => rk (ray d x) 2) (fun x => rk (ray d x) 0) 1 (-1)
    simp only [one_mul, neg_one_mul, ← sub_eq_add_neg, difference] at h
    have e := r.linear (rankTest 2) (rankTest 0) d (-(d : ℤ))
    simp only [mul_sub, neg_mul, ← sub_eq_add_neg] at h e
    rw [e, show r.eval (rankTest 2) = r.eval (rankTest 0) from hr 2, sub_self] at h
    exact sub_eq_zero.mp h.symm

end

end Paley.Arithmetic.MellinBlocks.Radial
