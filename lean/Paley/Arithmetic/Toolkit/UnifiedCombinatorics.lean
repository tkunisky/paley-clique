/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.Toolkit.Preparation
public import Paley.Arithmetic.Toolkit.PermTransport

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Appendix C: one preparation, arbitrary gaps and the stabilizing-prefix Mellin transport

This module joins the simultaneous preparation of `AppendixAPreparation` to the arbitrary-gap
predecessor certificates of `AppendixAPermTransport`, and settles at record level the stabilizing
prefix after a Mellin predecessor (`paper.tex`, proof of `lem:descent`, used again in
"Separating the remaining coincidences", ).

## What the paper does with a stabilizing prefix

The proof of `lem:descent` strips a leading letter `T_a` with `a_i = c`: "In standard coordinates
this is `T` or its `d₀` conjugate, hence transports the axis and the cofactor." So the stripping
happens at the level of the Mellin insertion, before the switch is examined: `T_a M_d(U)` is again
a Mellin output, now on the transported cofactor `T U` (up to `d₀`).

## The record-level identity

`opMaskF_step_opMellin`: for every balanced record `u`, every `e` and both stabilizing letters
`a ∈ {0, 2}` (`oddSign a 1 = 0`),
`d₀ T_a M_e u = M_e d₀ T_a u`, with `d₀ = opMaskF · 2`. The proof is atomwise for `T₀`
(`comm_atom`, ten atom families, all `e`): `d₀ T₀` shifts every Mellin weight up by one
(`progression_eval_phi`), exchanges the two tensor sectors at the centre
(`tensor_eval_phi_zero`, `tensor_eval_phi_one`), and the remaining singletons cancel up to the
discrepancy `-e (rank₀ - rank₁)`, which vanishes on balanced records. The case `T₂` follows from
the pair-chart inversion `0 ↔ ∞` (`opMaskF_step_two_opMellin`). In an oriented Mellin frame a
stabilizing letter moves the frame to the same centre with the endpoint flip reversed
(`step_orient_opMellin_stab`), and a whole stabilizing prefix acts by `stabTransport`
(`runWord_orient_opMellin_stab`).

## The sharp record-level boundary

The transport is exact, but the transported cofactor `d₀ T_a u` need not be physical:
`stabCof_not_physical_example` exhibits a cofactor `u` with `M₂ u` and `T₂ M₂ u` physical and
`d₀ T₂ u` failing `physTest 3`. Since `M_e` is injective on balanced records in every range
tested numerically (exact rational rank, indices below `5`, `e = 2, 3, 4`), the transported
cofactor is forced, so the strict cofactor form of `htrans` fails here, as
`AppendixAPermTransport` observed. The paper's step needs the geometric fact that the
transported cofactor is the record of a geometrically simple sheaf (a middle convolution of the
simple cofactor), hence physical. At record level this is the condition
`StabCofactor`, which reduces to the nonnegativity and physical inequalities of the transported
cofactor (`stabCofactor_of_nonnegative_physical`) and holds automatically under the old head
condition (`stabCofactor_of_head`).

## Main results

* `precededByMellin_of_chain_stab`: a Mellin predecessor certificate after any gap, with masks,
 permutations and a stabilizing prefix, under `StabCofactor`.
* `mixed_switch_after_ordinary_prepared`, `mixed_switch_after_mellin_prepared`: the mixed switch
 `opOrdinary v d = opMellin s e` is impossible after an ordinary or Mellin predecessor and any
 gap, with the `(2, 2)` case discharged by one simultaneous preparation
 (`h22_of_simultaneouslyPrepared`).
* `mixed_switch_exclusion_along_word`: the same at every insertion of a chronologically admissible
 word with a fully prepared start and a cofactor chain; such starts exist
 (`exists_prepared_cofactor`).
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Arithmetic.AppendixAUnified

open Paley.Arithmetic MonodromyRecord StabilizerStripping AppendixACofactor AppendixAAdmissible
open AppendixAPermTransport

/-! ## The stabilizing conference step commutes with Mellin insertions -/

section Commutation

/-- The three distinguished singletons of `d₀ T₀`. -/
abbrev t0 : Atom := .block 0 1 0
abbrev t1 : Atom := .block 1 0 0
abbrev t2 : Atom := .block 2 0 0

/-- The mask `d₀` as an atom map: flip the sectors at the endpoints `0` and `∞`. -/
abbrev tw : Atom → Atom := twistAtom 1 (kleinFlip 2)

/-- The atomwise action of `d₀ T₀`. -/
def phi (z : Atom) : MonodromyRecord := opMaskF (conferenceRay 0 z) 2

theorem eval_phi (z : Atom) (y : Test) :
    (phi z).eval y = (move (oddSign 0) z).eval (fun x => y (tw x)) +
      ∑ i : Fin 3, (heads i (oddSign 0 i) z + parabolic (oddSign 0) z -
        heads i (flipSector (oddSign 0 i)) z) * y (tw (.block i (oddSign 0 i) 0)) := by
  rw [phi, opMaskF, eval_opTwist, eval_conferenceRay]

theorem shorten_tw (i c : Fin 3) (n : ℕ) (y : Test) :
    (shorten i c n).eval (fun z => y (tw z)) = (shorten i (fl (kleinFlip 2 i) c) n).eval y :=
  shorten_twistAtom 1 (kleinFlip 2) i c n y

theorem phi_defect (y : Test) :
    (phi .defect).eval y = y .defect + y t0 + y t1 + y t2 := by
  rw [eval_phi]
  simp [Fin.sum_univ_three, move, heads, parabolic, rankTest, extra, oddSign, twistAtom,
    kleinFlip, fl, flipSector]
  ring

theorem phi_b00 (n : ℕ) (y : Test) :
    (phi (.block 0 0 n)).eval y =
      (shorten 0 0 n).eval y + ((n : ℤ) + 1) * y t0 + n * y t1 + n * y t2 := by
  rw [eval_phi]
  simp [Fin.sum_univ_three, move, heads, parabolic, rankTest, extra, oddSign, twistAtom,
    kleinFlip, fl, flipSector, shorten_tw]
  ring

theorem phi_b01 (n : ℕ) (y : Test) :
    (phi (.block 0 1 n)).eval y =
      y (.block 0 1 (n + 1)) + n * y t0 + ((n : ℤ) + 1) * y t1 + ((n : ℤ) + 1) * y t2 := by
  rw [eval_phi]
  simp [Fin.sum_univ_three, move, heads, parabolic, rankTest, extra, oddSign, twistAtom,
    kleinFlip, fl, flipSector]
  ring

theorem phi_b02 (n : ℕ) (y : Test) :
    (phi (.block 0 2 n)).eval y =
      y (.block 0 2 n) + ((n : ℤ) + 1) * (y t0 + y t1 + y t2) := by
  rw [eval_phi]
  simp [Fin.sum_univ_three, move, heads, parabolic, rankTest, extra, oddSign, twistAtom,
    kleinFlip, fl, flipSector]
  ring

theorem phi_b10 (n : ℕ) (y : Test) :
    (phi (.block 1 0 n)).eval y = (shorten 1 1 n).eval y - y t0 - y t2 := by
  rw [eval_phi]
  simp [Fin.sum_univ_three, move, heads, parabolic, rankTest, extra, oddSign, twistAtom,
    kleinFlip, fl, flipSector, shorten_tw]
  ring

theorem phi_b11 (n : ℕ) (y : Test) :
    (phi (.block 1 1 n)).eval y = y (.block 1 0 (n + 1)) - y t1 := by
  rw [eval_phi]
  simp [Fin.sum_univ_three, move, heads, parabolic, rankTest, extra, oddSign, twistAtom,
    kleinFlip, fl, flipSector]
  ring

theorem phi_b12 (n : ℕ) (y : Test) :
    (phi (.block 1 2 n)).eval y = y (.block 1 2 n) := by
  rw [eval_phi]
  simp [Fin.sum_univ_three, move, heads, parabolic, rankTest, extra, oddSign, twistAtom,
    kleinFlip, fl, flipSector]

theorem phi_b20 (n : ℕ) (y : Test) :
    (phi (.block 2 0 n)).eval y = y (.block 2 0 (n + 1)) - y t2 := by
  rw [eval_phi]
  simp [Fin.sum_univ_three, move, heads, parabolic, rankTest, extra, oddSign, twistAtom,
    kleinFlip, fl, flipSector]
  ring

theorem phi_b21 (n : ℕ) (y : Test) :
    (phi (.block 2 1 n)).eval y = (shorten 2 1 n).eval y - y t0 - y t1 := by
  rw [eval_phi]
  simp [Fin.sum_univ_three, move, heads, parabolic, rankTest, extra, oddSign, twistAtom,
    kleinFlip, fl, flipSector, shorten_tw]
  ring

theorem phi_b22 (n : ℕ) (y : Test) :
    (phi (.block 2 2 n)).eval y = y (.block 2 2 n) := by
  rw [eval_phi]
  simp [Fin.sum_univ_three, move, heads, parabolic, rankTest, extra, oddSign, twistAtom,
    kleinFlip, fl, flipSector]

/-! ### Mellin rays on single atoms -/

theorem progression_rank_one (d : ℕ) (w : ℤ) : (progression d w).eval (rankTest 1) = 0 :=
  rk_progression_one d w

theorem tensor_rank_ne {i j : Fin 3} (h : i ≠ j) (c : Fin 3) (k d off : ℕ) :
    (tensor i c k d off).eval (rankTest j) = 0 := by
  rw [tensor, series_eval]
  refine Finset.sum_eq_zero fun _ _ => ?_
  simp [rankTest, h]

theorem tensor_zero (i c : Fin 3) (d off : ℕ) : tensor i c 0 d off = 0 := by
  simp [tensor, series]

private theorem sum_tensor_ranks (A off m : ℕ) :
    ∑ j ∈ Finset.range m, (((A + 2 * j + off : ℕ) : ℤ) + 1) = m * ((A : ℤ) + m + off) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

/-- Rank of a Clebsch-Gordan tensor block at its own mark. -/
theorem tensor_rank_self (i c : Fin 3) (k d off : ℕ) :
    (tensor i c k d off).eval (rankTest i) = k * d + off * min k d := by
  rw [tensor, series_eval]
  simp only [eval_unit, rankTest, ite_true]
  rw [sum_tensor_ranks]
  rcases le_total k d with hkd | hkd
  · rw [min_eq_left hkd, Nat.sub_eq_zero_of_le hkd, Nat.cast_add, Nat.cast_sub hkd]
    push_cast; ring
  · rw [min_eq_right hkd, Nat.sub_eq_zero_of_le hkd, Nat.cast_add, Nat.cast_sub hkd]
    push_cast; ring

/-- The rank at mark `0` of a progression. -/
abbrev R (e : ℕ) (w : ℤ) : ℤ := (progression e w).eval (rankTest 0)

/-- The sector of the input tensor at mark `1` after a Mellin insertion of dimension `e`,
for a trivial (`c = 0`) or quadratic (`c = 1`) input block. -/
def tsec (e : ℕ) (c : Fin 3) : Fin 3 := if e % 2 = 0 then flipSector c else c

/-- The offset of a tensor block in sector `s`. -/
def toff (s : Fin 3) : ℕ := if s = 0 then 1 else 0

theorem mel_defect (e : ℕ) (y : Test) :
    (mellinRay e .defect).eval y = e * y .defect + (progression e 0).eval y + R e 0 * y t1 := by
  simp [mellinRay, rawMellin, mellinLocal, rk, parabolic, heads, rankTest, extra,
    progression_rank_one]

theorem mel_b00 (e n : ℕ) (y : Test) :
    (mellinRay e (.block 0 0 n)).eval y = (progression e (-((n : ℤ) + 1))).eval y +
      n * (progression e 0).eval y + (R e (-((n : ℤ) + 1)) + n * R e 0) * y t1 := by
  simp [mellinRay, rawMellin, mellinLocal, rk, parabolic, evenSign, heads, rankTest, extra,
    progression_rank_one]

theorem mel_b0 (e n : ℕ) {c : Fin 3} (hc : c ≠ 0) (y : Test) :
    (mellinRay e (.block 0 c n)).eval y = e * y (.block 0 c n) +
      ((n : ℤ) + 1) * (progression e 0).eval y + (e * ((n : ℤ) + 1) + ((n : ℤ) + 1) * R e 0) *
        y t1 := by
  simp [mellinRay, rawMellin, mellinLocal, rk, parabolic, evenSign, heads, rankTest, extra,
    progression_rank_one, hc]

theorem mel_b20 (e n : ℕ) (y : Test) :
    (mellinRay e (.block 2 0 n)).eval y = (progression e ((n : ℤ) + 1)).eval y -
      (progression e 0).eval y + (R e ((n : ℤ) + 1) - R e 0) * y t1 := by
  simp [mellinRay, rawMellin, mellinLocal, rk, parabolic, evenSign, heads, rankTest, extra,
    progression_rank_one]
  ring

theorem mel_b2 (e n : ℕ) {c : Fin 3} (hc : c ≠ 0) (y : Test) :
    (mellinRay e (.block 2 c n)).eval y = e * y (.block 2 c n) := by
  simp [mellinRay, rawMellin, mellinLocal, rk, parabolic, evenSign, heads, rankTest, extra,
    progression_rank_one, hc]

theorem mel_b10 (e n : ℕ) (y : Test) :
    (mellinRay e (.block 1 0 n)).eval y =
      (tensor 1 (tsec e 0) n e (toff (tsec e 0))).eval y - (progression e 0).eval y +
        (-R e 0 - (tensor 1 (tsec e 0) n e (toff (tsec e 0))).eval (rankTest 1)) * y t1 := by
  unfold tsec toff
  simp [mellinRay, rawMellin, mellinLocal, rk, parabolic, evenSign, heads, rankTest, extra,
    progression_rank_one, tensor_rank_ne]
  ring

theorem mel_b1 (e n : ℕ) {c : Fin 3} (hc : c ≠ 0) (y : Test) :
    (mellinRay e (.block 1 c n)).eval y =
      (tensor 1 (tsec e c) (n + 1) e (toff (tsec e c))).eval y -
        (tensor 1 (tsec e c) (n + 1) e (toff (tsec e c))).eval (rankTest 1) * y t1 := by
  unfold tsec toff
  simp [mellinRay, rawMellin, mellinLocal, rk, parabolic, evenSign, heads, rankTest, extra,
    progression_rank_one, tensor_rank_ne, hc]
  ring

/-! ### `d₀ T₀` shifts every Mellin weight by one -/

theorem weightBlock_neg_nat (n : ℕ) : weightBlock (-(n : ℤ)) = shorten 0 0 n := by
  cases n with
  | zero => rfl
  | succ n =>
    have h : -((n + 1 : ℕ) : ℤ) < 0 := by omega
    simp only [weightBlock, h, ↓reduceIte]
    congr 1

theorem weightBlock_nat (n : ℕ) : weightBlock (n : ℤ) = shorten 2 0 n := by
  have h : ¬ ((n : ℤ) < 0) := by omega
  simp only [weightBlock, h, ↓reduceIte]
  rfl

theorem weightBlock_eval_phi (w : ℤ) (y : Test) :
    (weightBlock w).eval (fun z => (phi z).eval y) =
      (weightBlock (w + 1)).eval y + (weightBlock w).eval (rankTest 0) * (y t0 + y t2) +
        (weightBlock (w + 1)).eval (rankTest 0) * y t1 - y t2 := by
  rcases Int.eq_nat_or_neg w with ⟨n, rfl | rfl⟩
  · rw [show (n : ℤ) + 1 = ((n + 1 : ℕ) : ℤ) by push_cast; ring, weightBlock_nat,
      weightBlock_nat]
    cases n with
    | zero => simp [shorten, rankTest]
    | succ n =>
      simp only [shorten, eval_unit, phi_b20, rankTest]
      simp
  · cases n with
    | zero => simp [weightBlock, shorten, rankTest]
    | succ n =>
      rw [show -((n + 1 : ℕ) : ℤ) + 1 = -(n : ℤ) by push_cast; ring, weightBlock_neg_nat,
        weightBlock_neg_nat]
      simp only [shorten, eval_unit, phi_b00]
      cases n with
      | zero => simp [rankTest]
      | succ n => simp [rankTest]; ring

/-- **Weight shift:** `d₀ T₀` moves every weight of a progression up by one, up to singletons. -/
theorem progression_eval_phi (e : ℕ) (w : ℤ) (y : Test) :
    (progression e w).eval (fun z => (phi z).eval y) =
      (progression e (w + 1)).eval y + R e w * (y t0 + y t2) + R e (w + 1) * y t1 -
        e * y t2 := by
  have hv : ∀ j : ℕ, w + 1 + 4 * (j : ℤ) - 2 * ((e : ℤ) - 1) =
      (w + 4 * (j : ℤ) - 2 * ((e : ℤ) - 1)) + 1 := fun j => by ring
  simp only [R, progression, series_eval, hv]
  rw [Finset.sum_congr rfl fun j _ => weightBlock_eval_phi _ y]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul]

/-! ### `d₀ T₀` on the tensor blocks at mark `1` -/

theorem tensor_eval_phi_zero (k d : ℕ) (y : Test) :
    (tensor 1 0 k d 1).eval (fun z => (phi z).eval y) =
      (tensor 1 1 k d 0).eval y - min k d * (y t0 + y t2) := by
  simp only [tensor, series_eval, eval_unit, phi_b10, shorten, add_zero, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  ring

theorem tensor_eval_phi_one (k d : ℕ) (y : Test) :
    (tensor 1 1 k d 0).eval (fun z => (phi z).eval y) =
      (tensor 1 0 k d 1).eval y - min k d * y t1 := by
  simp only [tensor, series_eval, eval_unit, phi_b11, add_zero, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-! ### Values of `d₀ T₀` and of a Mellin ray at the distinguished singletons -/

theorem phi_t0 (y : Test) : (phi t0).eval y = y (.block 0 1 1) + y t1 + y t2 := by
  rw [phi_b01]; push_cast; ring

theorem phi_t1 (y : Test) : (phi t1).eval y = -y t0 - y t2 := by
  rw [phi_b10]; simp [shorten]

theorem phi_t2 (y : Test) : (phi t2).eval y = y (.block 2 0 1) - y t2 := phi_b20 0 y

theorem mel_t0 (e : ℕ) (y : Test) :
    (mellinRay e t0).eval y = e * y t0 + (progression e 0).eval y + (e + R e 0) * y t1 := by
  rw [mel_b0 e 0 (by decide)]; push_cast; ring

theorem mel_t1 (e : ℕ) (y : Test) :
    (mellinRay e t1).eval y = -(progression e 0).eval y - R e 0 * y t1 := by
  rw [mel_b10]; simp [tensor_zero]; ring

theorem mel_t2 (e : ℕ) (y : Test) :
    (mellinRay e t2).eval y =
      (progression e 1).eval y - (progression e 0).eval y + (R e 1 - R e 0) * y t1 := by
  rw [mel_b20]; push_cast; ring

/-- The atomwise discrepancy of the commutation: `-e (rank₀ - rank₁)` times the three
distinguished singletons. -/
def discr (e : ℕ) (x : Atom) (y : Test) : ℤ :=
  e * (rankTest 0 x - rankTest 1 x) * (y t0 + y t1 + y t2)

theorem comm_defect (e : ℕ) (y : Test) :
    (mellinRay e .defect).eval (fun z => (phi z).eval y) =
      (phi .defect).eval (fun z => (mellinRay e z).eval y) - discr e .defect y := by
  rw [mel_defect, phi_defect, progression_eval_phi, phi_defect, phi_t1, mel_defect, mel_t0,
    mel_t1, mel_t2]
  simp [discr, rankTest]
  ring

theorem tensor_eval_phi_two (k d : ℕ) (y : Test) :
    (tensor 1 2 k d 0).eval (fun z => (phi z).eval y) = (tensor 1 2 k d 0).eval y := by
  simp only [tensor, series_eval, eval_unit, phi_b12]

theorem tsec_even {e : ℕ} (he : e % 2 = 0) : tsec e 0 = 1 ∧ tsec e 1 = 0 := by
  simp [tsec, he, flipSector]

theorem tsec_odd {e : ℕ} (he : e % 2 = 1) : tsec e 0 = 0 ∧ tsec e 1 = 1 := by
  simp [tsec, he]

theorem toff_zero : toff 0 = 1 := rfl

theorem toff_one : toff 1 = 0 := rfl

theorem toff_two : toff 2 = 0 := rfl

theorem tsec_two (e : ℕ) : tsec e 2 = 2 := by
  unfold tsec flipSector; split_ifs <;> rfl

/-! ### Mellin rays on shortened blocks -/

theorem shorten00_mel (e n : ℕ) (y : Test) :
    (shorten 0 0 n).eval (fun z => (mellinRay e z).eval y) =
      (progression e (-(n : ℤ))).eval y + ((n : ℤ) - 1) * (progression e 0).eval y +
        (R e (-(n : ℤ)) + ((n : ℤ) - 1) * R e 0) * y t1 := by
  cases n with
  | zero => simp [shorten]
  | succ n =>
    simp only [shorten, eval_unit, mel_b00]
    push_cast
    ring_nf

theorem shorten11_mel (e n : ℕ) (y : Test) :
    (shorten 1 1 n).eval (fun z => (mellinRay e z).eval y) =
      (tensor 1 (tsec e 1) n e (toff (tsec e 1))).eval y -
        (tensor 1 (tsec e 1) n e (toff (tsec e 1))).eval (rankTest 1) * y t1 := by
  cases n with
  | zero => simp [shorten, tensor_zero]
  | succ n => simp only [shorten, eval_unit, mel_b1 e n (c := 1) (by decide)]

theorem shorten21_mel (e n : ℕ) (y : Test) :
    (shorten 2 1 n).eval (fun z => (mellinRay e z).eval y) = e * (shorten 2 1 n).eval y := by
  cases n with
  | zero => simp [shorten]
  | succ n => simp only [shorten, eval_unit, mel_b2 e n (c := 1) (by decide)]

/-! ### The atomwise commutation, family by family -/

theorem comm_b00 (e n : ℕ) (y : Test) :
    (mellinRay e (.block 0 0 n)).eval (fun z => (phi z).eval y) =
      (phi (.block 0 0 n)).eval (fun z => (mellinRay e z).eval y) - discr e (.block 0 0 n) y := by
  rw [mel_b00, progression_eval_phi, progression_eval_phi, phi_t1, phi_b00, shorten00_mel,
    mel_t0, mel_t1, mel_t2, show -((n : ℤ) + 1) + 1 = -(n : ℤ) by ring, zero_add]
  simp only [discr, rankTest, ↓reduceIte]
  simp
  ring

theorem comm_b01 (e n : ℕ) (y : Test) :
    (mellinRay e (.block 0 1 n)).eval (fun z => (phi z).eval y) =
      (phi (.block 0 1 n)).eval (fun z => (mellinRay e z).eval y) - discr e (.block 0 1 n) y := by
  rw [mel_b0 e n (by decide), progression_eval_phi, phi_t1, phi_b01, phi_b01,
    mel_b0 e (n + 1) (by decide), mel_t0, mel_t1, mel_t2, zero_add]
  simp only [discr, rankTest, ↓reduceIte]
  simp
  ring

theorem comm_b02 (e n : ℕ) (y : Test) :
    (mellinRay e (.block 0 2 n)).eval (fun z => (phi z).eval y) =
      (phi (.block 0 2 n)).eval (fun z => (mellinRay e z).eval y) - discr e (.block 0 2 n) y := by
  rw [mel_b0 e n (by decide), progression_eval_phi, phi_t1, phi_b02, phi_b02,
    mel_b0 e n (by decide), mel_t0, mel_t1, mel_t2, zero_add]
  simp only [discr, rankTest, ↓reduceIte]
  simp
  ring

theorem comm_b10 (e n : ℕ) (y : Test) :
    (mellinRay e (.block 1 0 n)).eval (fun z => (phi z).eval y) =
      (phi (.block 1 0 n)).eval (fun z => (mellinRay e z).eval y) - discr e (.block 1 0 n) y := by
  rw [mel_b10, progression_eval_phi, phi_t1, phi_b10, shorten11_mel, mel_t0, mel_t2, zero_add]
  simp only [discr, rankTest, ↓reduceIte]
  rcases Nat.mod_two_eq_zero_or_one e with he | he
  · obtain ⟨h0, h1⟩ := tsec_even he
    rw [h0, h1, toff_zero, toff_one, tensor_eval_phi_one, tensor_rank_self, tensor_rank_self]
    simp
    ring
  · obtain ⟨h0, h1⟩ := tsec_odd he
    rw [h0, h1, toff_zero, toff_one, tensor_eval_phi_zero, tensor_rank_self, tensor_rank_self]
    simp
    ring

theorem comm_b11 (e n : ℕ) (y : Test) :
    (mellinRay e (.block 1 1 n)).eval (fun z => (phi z).eval y) =
      (phi (.block 1 1 n)).eval (fun z => (mellinRay e z).eval y) - discr e (.block 1 1 n) y := by
  rw [mel_b1 e n (c := 1) (by decide), phi_t1, phi_b11, mel_b10, mel_t1]
  simp only [discr, rankTest, ↓reduceIte]
  rcases Nat.mod_two_eq_zero_or_one e with he | he
  · obtain ⟨h0, h1⟩ := tsec_even he
    rw [h0, h1, toff_zero, toff_one, tensor_eval_phi_zero, tensor_rank_self, tensor_rank_self]
    simp
    ring
  · obtain ⟨h0, h1⟩ := tsec_odd he
    rw [h0, h1, toff_zero, toff_one, tensor_eval_phi_one, tensor_rank_self, tensor_rank_self]
    simp
    ring

theorem comm_b12 (e n : ℕ) (y : Test) :
    (mellinRay e (.block 1 2 n)).eval (fun z => (phi z).eval y) =
      (phi (.block 1 2 n)).eval (fun z => (mellinRay e z).eval y) - discr e (.block 1 2 n) y := by
  rw [mel_b1 e n (c := 2) (by decide), phi_t1, phi_b12, mel_b1 e n (c := 2) (by decide),
    tsec_two, toff_two, tensor_eval_phi_two, tensor_rank_self]
  simp only [discr, rankTest, ↓reduceIte]
  simp
  ring

theorem comm_b20 (e n : ℕ) (y : Test) :
    (mellinRay e (.block 2 0 n)).eval (fun z => (phi z).eval y) =
      (phi (.block 2 0 n)).eval (fun z => (mellinRay e z).eval y) - discr e (.block 2 0 n) y := by
  rw [mel_b20, progression_eval_phi, progression_eval_phi, phi_t1, phi_b20, mel_b20, mel_t2,
    zero_add]
  simp only [discr, rankTest]
  push_cast
  ring

theorem comm_b21 (e n : ℕ) (y : Test) :
    (mellinRay e (.block 2 1 n)).eval (fun z => (phi z).eval y) =
      (phi (.block 2 1 n)).eval (fun z => (mellinRay e z).eval y) - discr e (.block 2 1 n) y := by
  rw [mel_b2 e n (c := 1) (by decide), phi_b21, phi_b21, shorten21_mel, mel_t0, mel_t1]
  simp only [discr, rankTest]
  simp
  ring

theorem comm_b22 (e n : ℕ) (y : Test) :
    (mellinRay e (.block 2 2 n)).eval (fun z => (phi z).eval y) =
      (phi (.block 2 2 n)).eval (fun z => (mellinRay e z).eval y) - discr e (.block 2 2 n) y := by
  rw [mel_b2 e n (c := 2) (by decide), phi_b22, phi_b22, mel_b2 e n (c := 2) (by decide)]
  simp [discr, rankTest]

/-- **Atomwise commutation of `d₀ T₀` with a Mellin ray**, up to the discrepancy `discr`, which
is proportional to the rank difference between marks `0` and `1`. -/
theorem comm_atom (e : ℕ) (x : Atom) (y : Test) :
    (mellinRay e x).eval (fun z => (phi z).eval y) =
      (phi x).eval (fun z => (mellinRay e z).eval y) - discr e x y := by
  cases x with
  | defect => exact comm_defect e y
  | block m c n =>
    fin_cases m <;> fin_cases c
    · exact comm_b00 e n y
    · exact comm_b01 e n y
    · exact comm_b02 e n y
    · exact comm_b10 e n y
    · exact comm_b11 e n y
    · exact comm_b12 e n y
    · exact comm_b20 e n y
    · exact comm_b21 e n y
    · exact comm_b22 e n y

theorem eval_discr_of_balanced {r : MonodromyRecord} (br : Balanced r) (e : ℕ) (y : Test) :
    r.eval (fun x => discr e x y) = 0 := by
  have h := r.linear (rankTest 0) (rankTest 1) (e * (y t0 + y t1 + y t2))
    (-(e * (y t0 + y t1 + y t2)))
  have hfun : (fun x => discr e x y) = fun x => e * (y t0 + y t1 + y t2) * rankTest 0 x +
      -(e * (y t0 + y t1 + y t2)) * rankTest 1 x := by
    funext x; simp only [discr]; ring
  rw [hfun, h]
  change _ * rk r 0 + _ * rk r 1 = 0
  rw [br 1]
  ring

/-- **The stabilizing conference step `T₀` commutes with every Mellin insertion up to the mask
`d₀`** (record level, balanced inputs): `d₀ T₀ M_e = M_e d₀ T₀`. This is the record form of the
geometric statement that `T` transports the Mellin axis and the cofactor (`paper.tex`, proof of
`lem:descent`, ). -/
theorem opMaskF_step_zero_opMellin {r : MonodromyRecord} (br : Balanced r) (e : ℕ) :
    opMaskF (step (opMellin r e) 0) 2 = opMellin (opMaskF (step r 0) 2) e := by
  apply MonodromyRecord.ext
  funext y
  change r.eval (fun x => (mellinRay e x).eval (fun z => (phi z).eval y)) =
    r.eval (fun x => (phi x).eval (fun z => (mellinRay e z).eval y))
  simp only [comm_atom]
  have h := r.linear (fun x => (phi x).eval (fun z => (mellinRay e z).eval y))
    (fun x => discr e x y) 1 (-1)
  simp only [one_mul, neg_one_mul, ← sub_eq_add_neg] at h
  rw [h, eval_discr_of_balanced br, sub_zero]

/-! ### The second stabilizing letter, by the pair-chart inversion -/

/-- The pair-chart inversion `0 ↔ ∞` as a record operator. -/
abbrev swapR (r : MonodromyRecord) : MonodromyRecord := opTwist r swap02 (fun _ => false)

theorem swapR_swapR (r : MonodromyRecord) : swapR (swapR r) = r := by
  rw [swapR, swapR, opTwist_opTwist]
  refine (opTwist_congr r (Equiv.ext fun i => ?_) fun _ => rfl).trans (opTwist_one r)
  fin_cases i <;> rfl

theorem opMaskF_swapR (r : MonodromyRecord) :
    opMaskF (swapR r) 2 = swapR (opMaskF r 2) := by
  rw [swapR, swapR, opMaskF, opMaskF, opTwist_opTwist, opTwist_opTwist]
  refine opTwist_congr r (Equiv.ext fun _ => rfl) fun m => ?_
  fin_cases m <;> rfl

theorem step_swapR_two {r : MonodromyRecord} (br : Balanced r) :
    step (swapR r) 2 = swapR (step r 0) :=
  step_opTwist swap02 (fun _ => false) (a := 0) (a' := 2) (fun i => by fin_cases i <;> rfl)
    (by rw [swap02_symm, swap02_zero]; exact br 2)

theorem opMellin_swapR {r : MonodromyRecord} (br : Balanced r) (d : ℕ) :
    opMellin (swapR r) d = swapR (opMellin r d) :=
  opMellin_swap br d

theorem balanced_opMaskF {r : MonodromyRecord} (br : Balanced r) (m : Fin 4) :
    Balanced (opMaskF r m) :=
  balanced_opTwist br 1 _

/-- **The stabilizing conference step `T₂` commutes with every Mellin insertion up to `d₀`.** -/
theorem opMaskF_step_two_opMellin {r : MonodromyRecord} (br : Balanced r) (e : ℕ) :
    opMaskF (step (opMellin r e) 2) 2 = opMellin (opMaskF (step r 2) 2) e := by
  have br' : Balanced (swapR r) := balanced_opTwist br _ _
  have hr : r = swapR (swapR r) := (swapR_swapR r).symm
  rw [hr, opMellin_swapR br', step_swapR_two (balanced_mellin _ br' e), opMaskF_swapR,
    opMaskF_step_zero_opMellin br', ← opMellin_swapR (r := opMaskF (step (swapR r) 0) 2)
      (balanced_opMaskF (show Balanced (step (swapR r) 0) from balanced_conference br' 0) 2),
    ← opMaskF_swapR, ← step_swapR_two br']

/-- **Stabilizing letters commute with Mellin insertions up to `d₀`:** for every conference
letter `a` that fixes the sign at the Mellin centre (`oddSign a 1 = 0`, that is `a = 0, 2`),
`d₀ T_a M_e = M_e d₀ T_a` on balanced records. -/
theorem opMaskF_step_opMellin {r : MonodromyRecord} (br : Balanced r) (e : ℕ) {a : Fin 4}
    (ha : oddSign a 1 = 0) :
    opMaskF (step (opMellin r e) a) 2 = opMellin (opMaskF (step r a) 2) e := by
  have : a = 0 ∨ a = 2 := by revert a; decide
  rcases this with rfl | rfl
  · exact opMaskF_step_zero_opMellin br e
  · exact opMaskF_step_two_opMellin br e

/-- The same commutation, solved for the step: `T_a M_e u = d₀ M_e (d₀ T_a u)`. -/
theorem step_opMellin_of_stab {r : MonodromyRecord} (br : Balanced r) (e : ℕ) {a : Fin 4}
    (ha : oddSign a 1 = 0) :
    step (opMellin r e) a = opMaskF (opMellin (opMaskF (step r a) 2) e) 2 := by
  rw [← opMaskF_step_opMellin br e ha, opMaskF_involutive]

end Commutation

/-! ## Stabilizer transport in an oriented Mellin frame -/

section StabilizerTransport

/-- The conference letter with a given odd sign pattern. -/
def letterOfPattern (p : Fin 3 → Fin 3) : Fin 4 :=
  if p 0 = 1 then (if p 1 = 1 then 3 else 2) else (if p 1 = 1 then 1 else 0)

/-- The standard-frame letter corresponding to the letter `a'` read in the oriented frame
`orient · i c f`. -/
def pullLetter (i : Fin 3) (c f : Bool) (a' : Fin 4) : Fin 4 :=
  letterOfPattern fun k => fl (orientFlip c f k) (oddSign a' (exchange i k))

theorem oddSign_pullLetter (i : Fin 3) (c f : Bool) (a' : Fin 4) (k : Fin 3) :
    oddSign a' (exchange i k) = fl (orientFlip c f k) (oddSign (pullLetter i c f a') k) := by
  revert i c f a' k; decide

theorem pullLetter_stab (i : Fin 3) (c f : Bool) (a' : Fin 4) (h : oddSign a' i = sector c) :
    oddSign (pullLetter i c f a') 1 = 0 := by
  revert h; revert i c f a'; decide

theorem swap_one_eq_exchange (i k : Fin 3) : Equiv.swap 1 i k = exchange i k := by
  fin_cases i <;> fin_cases k <;> rfl

theorem orientFlip_xor_kleinFlip (c f : Bool) (m : Fin 3) :
    (kleinFlip 2 m ^^ orientFlip c f m) = orientFlip c (!f) m := by
  revert c f m; decide

/-- **One stabilizing letter in an oriented Mellin frame:** a letter `a'` fixing the sign of the
transported centre (`oddSign a' i = sector c`) carries the oriented Mellin output on `u` to the
oriented Mellin output on the transported cofactor `d₀ T_a u`, with the endpoint flip reversed. -/
theorem step_orient_opMellin_stab {u : MonodromyRecord} (bu : Balanced u) (e : ℕ) (i : Fin 3)
    (c f : Bool) {a' : Fin 4} (ha' : oddSign a' i = sector c) :
    step (orient (opMellin u e) i c f) a' =
      orient (opMellin (opMaskF (step u (pullLetter i c f a')) 2) e) i c (!f) := by
  have bM := balanced_mellin u bu e
  have hs : ∀ k, oddSign a' (Equiv.swap 1 i k) =
      fl (orientFlip c f k) (oddSign (pullLetter i c f a') k) := fun k => by
    rw [swap_one_eq_exchange]
    exact oddSign_pullLetter i c f a' k
  rw [orient_eq_opTwist, AppendixAPermTransport.step_opTwist _ _ hs (bM _),
    step_opMellin_of_stab bu e (pullLetter_stab i c f a' ha'), opMaskF, opTwist_opTwist,
    orient_eq_opTwist]
  exact opTwist_congr _ (Equiv.ext fun _ => rfl) fun m => orientFlip_xor_kleinFlip c f m

/-- The cofactor and endpoint flip after transporting an oriented Mellin output along a word of
stabilizing letters. -/
def stabTransport (i : Fin 3) (c : Bool) : MonodromyRecord → Bool → List (Fin 4) →
    MonodromyRecord × Bool
  | u, f, [] => (u, f)
  | u, f, a' :: p => stabTransport i c (opMaskF (step u (pullLetter i c f a')) 2) (!f) p

theorem balanced_stabTransport {u : MonodromyRecord} (bu : Balanced u) (i : Fin 3) (c f : Bool)
    (p : List (Fin 4)) : Balanced (stabTransport i c u f p).1 := by
  induction p generalizing u f with
  | nil => exact bu
  | cons a p ih => exact ih (balanced_opMaskF (balanced_conference bu _) 2) _

theorem extra_stabTransport (u : MonodromyRecord) (i : Fin 3) (c f : Bool)
    (p : List (Fin 4)) : (stabTransport i c u f p).1.eval extra = u.eval extra := by
  induction p generalizing u f with
  | nil => rfl
  | cons a p ih =>
    change (stabTransport i c _ _ p).1.eval extra = _
    rw [ih, opMaskF, extra_opTwist]
    change u.eval (fun x => (conferenceRay _ x).eval extra) = _
    congr 1
    funext x
    cases x with
    | defect => simp [conferenceRay, move, extra]
    | block m c' n =>
      simp only [conferenceRay, eval_add, eval_scale, eval_unit, extra, mul_zero, add_zero]
      cases n <;> simp only [move] <;> split_ifs <;> rfl

/-- **Stabilizer transport of an oriented Mellin output (the paper's `lem:descent` stripping, at
record level):** a word of stabilizing letters carries `orient (M_e u) i c f` to
`orient (M_e u') i c f'`, where `(u', f') = stabTransport i c u f p`. -/
theorem runWord_orient_opMellin_stab {u : MonodromyRecord} (bu : Balanced u) (e : ℕ)
    (i : Fin 3) (c f : Bool) {p : List (Fin 4)} (hp : ∀ a ∈ p, oddSign a i = sector c) :
    runWord (orient (opMellin u e) i c f) p =
      orient (opMellin (stabTransport i c u f p).1 e) i c (stabTransport i c u f p).2 := by
  induction p generalizing u f with
  | nil => rfl
  | cons a p ih =>
    change runWord (step (orient (opMellin u e) i c f) a) p = _
    rw [step_orient_opMellin_stab bu e i c f (hp a List.mem_cons_self)]
    exact ih (balanced_opMaskF (balanced_conference bu _) 2) _ fun b hb =>
      hp b (List.mem_cons_of_mem a hb)

/-- **Mellin predecessor after stripping a stabilizing prefix.** If the cofactor transported
along the stabilizer prefix is again a cofactor (in the geometric setting, the transported
cofactor is the record of a middle convolution of a geometrically simple object, hence
physical), the output of any reduced physical word carries a normalized Mellin predecessor
certificate. -/
theorem precededByMellin_of_stabTransport {u : MonodromyRecord} {e : ℕ} {i : Fin 3}
    {c f : Bool} {w : List (Fin 4)} (bu : Balanced u) (he : 2 ≤ e) (hred : ReducedWord w)
    (hchain : PhysicalChain (orient (opMellin u e) i c f) w)
    (hcof : Cofactor (stabTransport i c u f (stabilizerPrefix i (sector c) w)).1) :
    PrecededByMellin (runWord (orient (opMellin u e) i c f) w) :=
  precededByMellin_of_stabilizer_transport hcof he hred hchain
    (runWord_orient_opMellin_stab bu e i c f (stabilizerPrefix_mem i (sector c) w))

end StabilizerTransport

/-! ## The Mellin predecessor for arbitrary gaps, with explicit transported data -/

section ExplicitMellin

/-- The single-axis Mellin input of a Mellin insertion `E_{a,b}` on the record `r`. -/
def mellinIn (r : MonodromyRecord) (a b : ℕ) : MonodromyRecord :=
  if 0 < b then opMaskF (if 0 < a then opMellin r (a + 1) else r) 2 else r

/-- The dimension of the last active axis of `E_{a,b}`. -/
def mellinDeg (a b : ℕ) : ℕ := if 0 < b then b + 1 else a + 1

theorem mellin_output_explicit {r : MonodromyRecord} {a b : ℕ} {rest : OpenPath}
    (hchain : OpenCofactorChain r (.mellin a b :: rest)) (hab : 0 < a + b) :
    Cofactor (mellinIn r a b) ∧ 2 ≤ mellinDeg a b ∧
      applyOpenLetter r (.mellin a b) =
        opMaskF (opMellin (mellinIn r a b) (mellinDeg a b)) (mellinOutputMask b) := by
  by_cases hb : 0 < b
  · have hr₁ : Cofactor (if 0 < a then opMellin r (a + 1) else r) := by
      by_cases ha : 0 < a
      · simpa [ha] using hchain.2.1 a b rfl ha hb
      · simpa [ha] using hchain.1
    refine ⟨by simpa [mellinIn, hb] using cofactor_opMaskF hr₁ 2,
      by simp [mellinDeg, hb]; omega, ?_⟩
    simp only [applyOpenLetter, hb, ↓reduceIte, mellinOutputMask, mellinIn, mellinDeg]
    rw [opMask_eq_opMaskF, opMask_eq_opMaskF]
    rfl
  · have ha : 0 < a := by omega
    refine ⟨by simpa [mellinIn, hb] using hchain.1, by simp [mellinDeg, hb]; omega, ?_⟩
    simp only [applyOpenLetter, ha, hb, ↓reduceIte, mellinOutputMask, opMaskF_zero, mellinIn,
      mellinDeg]

/-- The mark permutation fixing `1` that carries the Mellin input to the transported frame. -/
def gapRho (g : List DetLetter) : Equiv.Perm (Fin 3) :=
  (gapPerm g).trans (Equiv.swap 1 (gapPerm g 1))

/-- The combined sector flips of the Mellin output mask and the gap. -/
def gapPhi (b : ℕ) (g : List DetLetter) (m : Fin 3) : Bool :=
  kleinFlip (mellinOutputMask b) m ^^ gapFlip g m

/-- The transported Mellin cofactor after a Mellin insertion `E_{a,b}` and a gap `g`. -/
def mellinCof (r : MonodromyRecord) (a b : ℕ) (g : List DetLetter) : MonodromyRecord :=
  opTwist (mellinIn r a b) (gapRho g) (fun _ => false)

/-- The transported endpoint flip after a Mellin insertion `E_{a,b}` and a gap `g`. -/
def mellinFlip (b : ℕ) (g : List DetLetter) : Bool := gapPhi b g ((gapRho g).symm 0)

/-- The conjugated reduced word of a gap. -/
def gapWord (g : List DetLetter) : List (Fin 4) := (recordNF g).confWord.map (gapConj g)

theorem gapRho_one (g : List DetLetter) : gapRho g 1 = 1 := by
  rw [gapRho, Equiv.trans_apply, Equiv.swap_apply_right]

/-- **Explicit Mellin gap transport** (`mellin_gap_transport_full` with its witnesses named). -/
theorem mellin_gap_transport_explicit {r : MonodromyRecord} {a b : ℕ} {g : List DetLetter}
    {rest : OpenPath} (hchain : OpenCofactorChain r (.mellin a b :: (g.map .det ++ rest)))
    (hab : 0 < a + b) :
    Cofactor (mellinCof r a b g) ∧ 2 ≤ mellinDeg a b ∧
      PhysicalChain (orient (opMellin (mellinCof r a b g) (mellinDeg a b)) (gapPerm g 1)
        (gapFlip g 1) (mellinFlip b g)) (gapWord g) ∧
      runWord (orient (opMellin (mellinCof r a b g) (mellinDeg a b)) (gapPerm g 1)
        (gapFlip g 1) (mellinFlip b g)) (gapWord g) =
        applyOpenPath r (.mellin a b :: g.map .det) := by
  obtain ⟨hu, he, hout⟩ := mellin_output_explicit hchain hab
  have hX : Cofactor (applyOpenLetter r (.mellin a b)) :=
    cofactor_start_of_openCofactorChain hchain.2.2
  have hcof := cofactor_gap_of_chain hchain.2.2
  obtain ⟨-, hphys⟩ := physicalChain_normalForm_full hX.2.1 fun k hk => (hcof k hk).2.2.2
  have hrun := applyOpenPath_gap_eq_runWord_twist hX.2.1 g
  have hρ1 := gapRho_one g
  have hσ : (gapRho g).trans (Equiv.swap 1 (gapPerm g 1)) = gapPerm g := by
    ext m
    simp only [gapRho, Equiv.trans_apply, Equiv.swap_apply_self]
  have hρs1 : (gapRho g).symm 1 = 1 := by rw [Equiv.symm_apply_eq, hρ1]
  have hΦeven : EvenFlip (gapPhi b g) :=
    evenFlip_xor (evenFlip_kleinFlip _) (evenFlip_gapFlip g)
  have hΦ' : (fun k => gapPhi b g ((gapRho g).symm k)) =
      orientFlip (gapPhi b g ((gapRho g).symm 1)) (gapPhi b g ((gapRho g).symm 0)) :=
    eq_orientFlip_of_evenFlip (evenFlip_comp hΦeven _)
  have hΦ1 : gapPhi b g ((gapRho g).symm 1) = gapFlip g 1 := by
    simp only [hρs1, gapPhi, kleinFlip_mellinOutputMask_one, Bool.false_xor]
  have hstart : opTwist (applyOpenLetter r (.mellin a b)) (gapPerm g) (gapFlip g) =
      orient (opMellin (mellinCof r a b g) (mellinDeg a b)) (gapPerm g 1)
        (gapPhi b g ((gapRho g).symm 1)) (gapPhi b g ((gapRho g).symm 0)) := by
    rw [hout, opMaskF, opTwist_opTwist, mellinCof,
      ← opMellin_opTwist_of_fix_one hu.2.1 _ hρ1, orient_eq_opTwist, ← hΦ', opTwist_opTwist]
    refine opTwist_congr _ (by rw [hσ]; exact Equiv.ext fun _ => rfl) fun m => ?_
    simp only [Equiv.symm_apply_apply, Bool.false_xor, gapPhi]
    rfl
  rw [hΦ1] at hstart
  refine ⟨cofactor_opTwist hu _ evenFlip_false, he, ?_, ?_⟩
  · rw [mellinFlip, ← hstart]; exact hphys
  · rw [mellinFlip, ← hstart]; exact hrun.symm

/-- The stabilizing prefix of the transported gap word. -/
def gapStabPrefix (g : List DetLetter) : List (Fin 4) :=
  stabilizerPrefix (gapPerm g 1) (sector (gapFlip g 1)) (gapWord g)

/-- The cofactor transported along the stabilizing prefix of the gap after a Mellin insertion. -/
def stabCof (r : MonodromyRecord) (a b : ℕ) (g : List DetLetter) : MonodromyRecord :=
  (stabTransport (gapPerm g 1) (gapFlip g 1) (mellinCof r a b g) (mellinFlip b g)
    (gapStabPrefix g)).1

/-- **The stabilizer cofactor condition** of the paper's stripping step :
the Mellin cofactor, carried along the stabilizing prefix of the gap, is again a cofactor.
Geometrically it is the record of the middle convolution of a geometrically simple object by the
stripped letters, hence physical; at the level of records it is an extra condition
(`stabCof_not_physical_example`). -/
def StabCofactor (r : MonodromyRecord) (a b : ℕ) (g : List DetLetter) : Prop :=
  Cofactor (stabCof r a b g)

/-- **Intrinsic Mellin predecessor for every gap, with stabilizing prefixes:** after a Mellin
insertion and any deterministic gap inside an `OpenCofactorChain`, the record after the gap
carries a normalized Mellin predecessor certificate as soon as the stabilizer cofactor condition
holds. No head condition is assumed. -/
theorem precededByMellin_of_chain_stab {r : MonodromyRecord} {a b : ℕ} {g : List DetLetter}
    {rest : OpenPath} (hchain : OpenCofactorChain r (.mellin a b :: (g.map .det ++ rest)))
    (hab : 0 < a + b) (hstab : StabCofactor r a b g) :
    PrecededByMellin (applyOpenPath r (.mellin a b :: g.map .det)) := by
  obtain ⟨hu, he, hphys, hrun⟩ := mellin_gap_transport_explicit hchain hab
  rw [← hrun]
  exact precededByMellin_of_stabTransport hu.2.1 he
    (reducedWord_map_injective (recordNF_reduced g) (gapConj_injective g)) hphys hstab

/-- Under the head condition the stabilizing prefix is empty. -/
theorem gapStabPrefix_eq_nil {g : List DetLetter} (hhead : MellinHeadConditionFull g) :
    gapStabPrefix g = [] := by
  unfold gapStabPrefix gapWord
  cases hW : (recordNF g).confWord with
  | nil => rfl
  | cons a₀ W =>
    have h : ¬ oddSign (gapConj g a₀) (gapPerm g 1) = sector (gapFlip g 1) := by
      rw [oddSign_gapConj_eq_sector_iff]
      exact hhead a₀ (by rw [hW]; rfl)
    simp only [List.map_cons, stabilizerPrefix, letterSign, h, ↓reduceIte]

/-- **The stabilizer cofactor condition holds automatically under the head condition**, so
`precededByMellin_of_chain_stab` contains `precededByMellin_of_chain_full`. -/
theorem stabCofactor_of_head {r : MonodromyRecord} {a b : ℕ} {g : List DetLetter}
    {rest : OpenPath} (hchain : OpenCofactorChain r (.mellin a b :: (g.map .det ++ rest)))
    (hab : 0 < a + b) (hhead : MellinHeadConditionFull g) : StabCofactor r a b g := by
  unfold StabCofactor stabCof
  rw [gapStabPrefix_eq_nil hhead]
  exact (mellin_gap_transport_explicit hchain hab).1

/-- **The exact record-level content of the stabilizer cofactor condition:** balance and positive
extra defect are automatic, so only nonnegativity and the physical inequalities of the transported
cofactor remain. -/
theorem stabCofactor_of_nonnegative_physical {r : MonodromyRecord} {a b : ℕ}
    {g : List DetLetter} {rest : OpenPath}
    (hchain : OpenCofactorChain r (.mellin a b :: (g.map .det ++ rest))) (hab : 0 < a + b)
    (hn : (stabCof r a b g).Nonnegative) (hp : physical (stabCof r a b g)) :
    StabCofactor r a b g := by
  have hu := (mellin_gap_transport_explicit hchain hab).1
  refine ⟨hn, balanced_stabTransport hu.2.1 _ _ _ _, ?_, hp⟩
  unfold stabCof
  rw [extra_stabTransport]
  exact hu.2.2.1

end ExplicitMellin

/-! ## One preparation for a whole word, and mixed-switch exclusion for every gap -/

section Unified

/-- Simultaneous preparation passes to prefixes. -/
theorem simultaneouslyPrepared_append {r₀ : MonodromyRecord} {X Y : OpenPath}
    (h : AppendixAPreparation.SimultaneouslyPrepared r₀ (X ++ Y)) :
    AppendixAPreparation.SimultaneouslyPrepared r₀ X := by
  intro j hj
  have hj' : j ≤ (X ++ Y).length := by simp; omega
  have htake : (X ++ Y).take j = X.take j := List.take_append_of_le_length hj
  rw [← htake]
  exact h j hj'

/-- **The `(2, 2)` hypothesis from one preparation:** at any prefix of a simultaneously prepared
word, whichever side of the switch follows the path, one of the two `(2, 2)` tests is nonzero. -/
theorem h22_of_simultaneouslyPrepared {r₀ : MonodromyRecord} {X : OpenPath}
    (hprep : AppendixAPreparation.SimultaneouslyPrepared r₀ X) {v s : MonodromyRecord} {d e : ℕ}
    (hside : v = applyOpenPath r₀ X ∨ s = applyOpenPath r₀ X) :
    d = 2 → e = 2 →
      v.eval centralTrivialSingleton ≠ 0 ∨ (opMellin s 2).eval r2DivAtomTest ≠ 0 := by
  intro _ _
  have hp := hprep X.length le_rfl
  rw [List.take_length] at hp
  rcases hside with rfl | rfl
  · left
    have h := hp.1
    rwa [PreparedForPath, eval_pullbackOpenPath] at h
  · right
    have h := hp.2
    rwa [PreparedForPath, eval_pullbackOpenPath, eval_mellinPullback] at h

/-- **Mixed-switch exclusion after an ordinary predecessor and any gap, from one preparation.**
The `(2, 2)` case is discharged by the simultaneous preparation and the `(3, 2)` case by the
intrinsic ordinary predecessor of the chain; the gap may contain masks, mark permutations and
conference steps. -/
theorem mixed_switch_after_ordinary_prepared {r₀ : MonodromyRecord}
    {pre post : OpenPath} {d₁ : ℕ} {g : List DetLetter} {ins : OpenLetter}
    (hadm : AdmissibleChronological (pre ++ .ordinary d₁ :: (g.map .det ++ ins :: post)))
    (hchain : OpenCofactorChain r₀ (pre ++ .ordinary d₁ :: (g.map .det ++ ins :: post)))
    (hprep : AppendixAPreparation.SimultaneouslyPrepared r₀ (pre ++ .ordinary d₁ :: g.map .det))
    {v s : MonodromyRecord} {d e : ℕ} (hv : Cofactor v) (hs : Cofactor s) (hd : 2 ≤ d)
    (he : 2 ≤ e) (heq : opOrdinary v d = opMellin s e)
    (hside : (v = applyOpenPath r₀ (pre ++ .ordinary d₁ :: g.map .det) ∧
        ∃ d₂, ins = .ordinary d₂) ∨
      s = applyOpenPath r₀ (pre ++ .ordinary d₁ :: g.map .det)) :
    False :=
  mixed_switch_impossible_after_ordinary_full hadm hchain hv hs hd he heq
    (h22_of_simultaneouslyPrepared hprep (hside.imp (fun h => h.1) id)) hside

/-- **Mixed-switch exclusion after a Mellin predecessor and any gap, stabilizing prefixes
included.** Compared with `mixed_switch_impossible_after_mellin_full`, the head condition is
replaced by the stabilizer cofactor condition `StabCofactor`, which it implies
(`stabCofactor_of_head`). -/
theorem mixed_switch_after_mellin_stab {r₀ : MonodromyRecord}
    {pre post : OpenPath} {a b : ℕ} {g : List DetLetter}
    (hadm : AdmissibleChronological (pre ++ .mellin a b :: (g.map .det ++ post)))
    (hchain : OpenCofactorChain r₀ (pre ++ .mellin a b :: (g.map .det ++ post)))
    (hstab : StabCofactor (applyOpenPath r₀ pre) a b g)
    {v s : MonodromyRecord} {d e : ℕ} (hv : Cofactor v) (hs : Cofactor s) (hd : 2 ≤ d)
    (he : 2 ≤ e) (heq : opOrdinary v d = opMellin s e)
    (h22 : d = 2 → e = 2 →
      v.eval centralTrivialSingleton ≠ 0 ∨ (opMellin s 2).eval r2DivAtomTest ≠ 0)
    (hside : v = applyOpenPath r₀ (pre ++ .mellin a b :: g.map .det) ∨
      s = applyOpenPath r₀ (pre ++ .mellin a b :: g.map .det)) :
    False := by
  have hab : 0 < a + b := pos_of_chronological_mellin hadm
  have hpre := openCofactorChain_append hchain
  have hX : applyOpenPath r₀ (pre ++ .mellin a b :: g.map .det) =
      applyOpenPath (applyOpenPath r₀ pre) (.mellin a b :: g.map .det) :=
    applyOpenPath_append _ _ _
  have hmel := precededByMellin_of_chain_stab hpre hab hstab
  rw [← hX] at hmel
  refine mixed_switch_impossible_of_prior_or_two_two hv hs hd he heq h22 fun _ _ => ?_
  rcases hside with h | h
  · exact Or.inl (Or.inr (h ▸ hmel))
  · exact Or.inr (Or.inr (h ▸ hmel))

/-- The Mellin exclusion with the `(2, 2)` case discharged by one preparation. -/
theorem mixed_switch_after_mellin_prepared {r₀ : MonodromyRecord}
    {pre post : OpenPath} {a b : ℕ} {g : List DetLetter}
    (hadm : AdmissibleChronological (pre ++ .mellin a b :: (g.map .det ++ post)))
    (hchain : OpenCofactorChain r₀ (pre ++ .mellin a b :: (g.map .det ++ post)))
    (hprep : AppendixAPreparation.SimultaneouslyPrepared r₀ (pre ++ .mellin a b :: g.map .det))
    (hstab : StabCofactor (applyOpenPath r₀ pre) a b g)
    {v s : MonodromyRecord} {d e : ℕ} (hv : Cofactor v) (hs : Cofactor s) (hd : 2 ≤ d)
    (he : 2 ≤ e) (heq : opOrdinary v d = opMellin s e)
    (hside : v = applyOpenPath r₀ (pre ++ .mellin a b :: g.map .det) ∨
      s = applyOpenPath r₀ (pre ++ .mellin a b :: g.map .det)) :
    False :=
  mixed_switch_after_mellin_stab hadm hchain hstab hv hs hd he heq
    (h22_of_simultaneouslyPrepared hprep hside) hside

/-- **Unified mixed-switch exclusion along a whole chronological word.** Let `u` be a
chronologically admissible word, `r₀` a start that is fully prepared for `u` (such starts exist,
`exists_prepared_cofactor`) and carries a cofactor chain along `u`. Then at every insertion that
follows an earlier insertion and an arbitrary deterministic gap (masks, mark permutations and
conference steps), the coincidence `opOrdinary v d = opMellin s e`, `d, e ≥ 2`, with the actual
side on the path, is impossible: after an ordinary predecessor always, and after a Mellin
predecessor whenever the stabilizer cofactor condition holds (in particular whenever the gap
word starts with a non-stabilizing letter). -/
theorem mixed_switch_exclusion_along_word {r₀ : MonodromyRecord} {u : OpenPath}
    (hadm : AdmissibleChronological u) (hchain : OpenCofactorChain r₀ u)
    (hprep : AppendixAPreparation.FullyPrepared r₀ u) :
    (∀ (pre post : OpenPath) (d₁ : ℕ) (g : List DetLetter) (ins : OpenLetter),
      u = pre ++ .ordinary d₁ :: (g.map .det ++ ins :: post) →
      ∀ (v s : MonodromyRecord) (d e : ℕ), Cofactor v → Cofactor s → 2 ≤ d → 2 ≤ e →
        opOrdinary v d = opMellin s e →
        ((v = applyOpenPath r₀ (pre ++ .ordinary d₁ :: g.map .det) ∧
            ∃ d₂, ins = .ordinary d₂) ∨
          s = applyOpenPath r₀ (pre ++ .ordinary d₁ :: g.map .det)) → False) ∧
    (∀ (pre post : OpenPath) (a b : ℕ) (g : List DetLetter),
      u = pre ++ .mellin a b :: (g.map .det ++ post) →
      StabCofactor (applyOpenPath r₀ pre) a b g →
      ∀ (v s : MonodromyRecord) (d e : ℕ), Cofactor v → Cofactor s → 2 ≤ d → 2 ≤ e →
        opOrdinary v d = opMellin s e →
        (v = applyOpenPath r₀ (pre ++ .mellin a b :: g.map .det) ∨
          s = applyOpenPath r₀ (pre ++ .mellin a b :: g.map .det)) → False) := by
  refine ⟨fun pre post d₁ g ins hu v s d e hv hs hd he heq hside => ?_,
    fun pre post a b g hu hstab v s d e hv hs hd he heq hside => ?_⟩
  · subst hu
    have hsplit : pre ++ OpenLetter.ordinary d₁ :: (g.map .det ++ ins :: post) =
        (pre ++ OpenLetter.ordinary d₁ :: g.map .det) ++ ins :: post := by simp
    have hp := simultaneouslyPrepared_append (hsplit ▸ hprep.1)
    exact mixed_switch_after_ordinary_prepared hadm hchain hp hv hs hd he heq hside
  · subst hu
    have hsplit : pre ++ OpenLetter.mellin a b :: (g.map .det ++ post) =
        (pre ++ OpenLetter.mellin a b :: g.map .det) ++ post := by simp
    have hp := simultaneouslyPrepared_append (hsplit ▸ hprep.1)
    exact mixed_switch_after_mellin_prepared hadm hchain hp hstab hv hs hd he heq hside

/-- Every chronologically admissible word has a fully prepared cofactor start
(`AppendixAPreparation.exists_fullyPrepared`). -/
theorem exists_prepared_cofactor {u : OpenPath} (hadm : AdmissibleChronological u) :
    ∃ r₀ : MonodromyRecord, Cofactor r₀ ∧ AppendixAPreparation.FullyPrepared r₀ u :=
  AppendixAPreparation.exists_fullyPrepared
    (AppendixAPreparation.validDegrees_of_chronological hadm)

end Unified

/-! ## Sharpness: the transported cofactor need not be physical -/

section Sharpness

/-- The cofactor `∂ + [0,1,0] + [0,1,1] + [1,0,0] + [1,0,1] + [2,0,0] + [2,0,1]` of the
counterexample in `AppendixAPermTransport` (atoms `[mark, sector, index]`). -/
def cexU : MonodromyRecord :=
  unit .defect + (unit (.block 0 1 0) + (unit (.block 0 1 1) + (unit (.block 1 0 0) +
    (unit (.block 1 0 1) + (unit (.block 2 0 0) + (unit (.block 2 0 1) + 0))))))

theorem physical_of_lt_ten {r : MonodromyRecord} (h : ∀ j < 10, 0 ≤ r.eval (physTest j)) :
    physical r := by
  intro j
  by_cases hj : j < 10
  · exact h j hj
  · rw [show physTest j = fun _ => 0 from funext fun x => physTest_eq_zero_of_ge_ten
      (by omega) x]
    have := r.linear extra extra 0 0
    simp only [zero_mul, add_zero] at this
    rw [this]

theorem cofactor_cexU : Cofactor cexU := by
  refine ⟨.cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons _ (.cons _ .zero)))))), ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> decide
  · decide
  · exact physical_of_lt_ten fun j hj => by interval_cases j <;> decide

theorem balanced_cexU : Balanced cexU := cofactor_cexU.2.1

/-- **The stabilizer transport of the Mellin axis is exact, but it can leave the physical cone.**
For the cofactor `cexU`, `e = 2` and the stabilizing letter `T₂` of the standard Mellin frame,
both `M₂ cexU` and `T₂ M₂ cexU` are physical and `T₂ M₂ cexU = d₀ M₂ (d₀ T₂ cexU)`, but the
transported cofactor `d₀ T₂ cexU` fails the parabolic test `physTest 3`. So the stabilizer
cofactor condition `StabCofactor` is not a consequence of the record-level chain: in the paper it
comes from the geometric fact that the transported cofactor is a geometrically simple sheaf. -/
theorem stabCof_not_physical_example :
    Cofactor cexU ∧ physical (opMellin cexU 2) ∧ physical (step (opMellin cexU 2) 2) ∧
      step (opMellin cexU 2) 2 = opMaskF (opMellin (opMaskF (step cexU 2) 2) 2) 2 ∧
      (opMaskF (step cexU 2) 2).eval (physTest 3) = -1 ∧
      ¬ physical (opMaskF (step cexU 2) 2) := by
  have h3 : (opMaskF (step cexU 2) 2).eval (physTest 3) = -1 := by decide
  refine ⟨cofactor_cexU, physical_of_lt_ten fun j hj => by interval_cases j <;> decide,
    physical_of_lt_ten fun j hj => by interval_cases j <;> decide,
    step_opMellin_of_stab balanced_cexU 2 (by decide), h3, fun h => ?_⟩
  have := h 3
  rw [h3] at this
  exact absurd this (by decide)

end Sharpness

end Paley.Arithmetic.AppendixAUnified
