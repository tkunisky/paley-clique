/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.Toolkit.AdmissiblePaths
public import Paley.Arithmetic.Toolkit.CofactorTransport
public import Paley.Arithmetic.StabilizerStripping
public import Paley.Arithmetic.LocalMonodromyCones

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Appendix C: mark permutations in gaps, and the Mellin stabilizer transport

This module extends the intrinsic `(3, 2)` predecessor data of Appendix C (`paper.tex`,
"Separating the remaining coincidences", ) from permutation-free gaps to arbitrary
deterministic gaps, with Klein masks, mark permutations and conference steps.

## Twists

Masks, mark permutations and orientations are all *twists* `opTwist r σ φ`: move the marks by
`σ` and flip the sectors at the source marks in `φ` (`opPerm_eq_opTwist`, `opMask_eq_opTwist`,
`orient_eq_opTwist`). The conference rays use the rank test at mark `0`, so a twist commutes
with a conference step only up to the rank defect `rk r (σ⁻¹ 0) - rk r 0`
(`conferenceRay_twistAtom`), which vanishes on balanced records (`step_opTwist`). In particular
`step_opPerm_of_balanced`: `step (opPerm r π) (actConf π a) = opPerm (step r a) π` for every
balanced `r`. Twists with an even number of flips preserve physicality and the cofactor
conditions on balanced records (`physical_opTwist`, `cofactor_opTwist`,
`opPerm_preserves_cofactor`).

## Orientation of the normal form

The record action composes the letters of a chronological word covariantly, while
`detNormalForm` multiplies them as operators, so a permutation letter `π` acts on records as the
normal-form element `π⁻¹`. The correct normal form of the record action is therefore
`recordNF g = detNormalForm (g.map DetLetter.adj)`, and
`applyOpenPath_gap_eq_normalForm_full` reads, for balanced `r` and every gap `g`,
`applyOpenPath r (g.map .det) = opPerm (opMaskF (runWord r W) m) π⁻¹` with `(W, m, π) = recordNF g`.
The naive orientation with `detNormalForm g` fails (`naiveGapAction_counterexample`). The gap
condition of a chronological word is exactly the nonemptiness of the `recordNF` word
(`isOutsideMaskPermGap_reverse_iff`), so no information is lost.

Every prefix record of the reduced `recordNF` word is a twist of a record on the path
(`physical_take_recordNF`), which gives the physical chains (`physicalChain_normalForm_full`).

## Insertions and twists

Ordinary insertions do *not* commute with mark permutations in general
(`opOrdinary_opPerm_counterexample`, a balanced record with `d = 2` and `R_j`): an even insertion
flips the sectors at `∞`. They commute with twists up to a Klein mask (`opOrdinary_opTwist`,
`opOrdinary_opPerm`), and exactly when `d` is odd or `∞` is fixed
(`opOrdinary_opPerm_of_odd_or_fix`). Mellin insertions commute with the pair-chart inversion
`R_j` on balanced records (`opMellin_swap`, `opMellin_opPerm_Rj`), hence with every permutation
fixing mark `1`.

## Predecessors and the mixed switch

From an `OpenCofactorChain` these give, for arbitrary gaps, the ordinary predecessor
certificate (`precededByOrdinary_of_chain_full`), the transported Mellin data
(`mellin_gap_transport_full`), and the Mellin predecessor certificate under the head condition
`MellinHeadConditionFull` (`precededByMellin_of_chain_full`) or under a stabilizer transport
of the transported data (`precededByMellin_of_chain_full_of_transport`). The mixed switch
`opOrdinary v d = opMellin s e` is then excluded after any ordinary predecessor and gap
(`mixed_switch_impossible_after_ordinary_full`), and after any Mellin predecessor and gap under the
head condition (`mixed_switch_impossible_after_mellin_full`), given the `(2, 2)` preparation.

## What is not covered

The stabilizer transport `htrans` of `precededByMellin_of_gap_stabilizer_transport` is not
derived here, and in its cofactor form it is not a consequence of the chain. Numerically (exact
rational linear algebra in a model of these operators, block lengths below `6`): for the cofactor
`u = ∂ + [0,1,0] + [0,1,1] + [1,0,0] + [1,0,1] + [2,0,0] + [2,0,1]` (atoms `[mark, sector,
index]`), `e = 2` and the stabilizing letter `T_2` of the axis `(1, sector 0)`, both
`opMellin u 2` and `step (opMellin u 2) 2` are physical, and
`step (opMellin u 2) 2 = opMask (opMellin u' 2) true false` for the unique
`u' = ∂ + [0,1,0] + [1,1,0] + [2,0,0]`, which is not physical (`physTest 3` gives `-1`); the
unmasked alternative is not in the image of `opMellin · 2`. So after a stabilizing prefix the
Mellin predecessor must come from another argument than `PrecededByMellin` with a cofactor.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Arithmetic.AppendixAPermTransport

open Paley.Arithmetic MonodromyRecord StabilizerStripping AppendixACofactor AppendixAAdmissible

/-! ## Twisted atom maps -/

section Twist

/-- Flip a sector when the bit is set. -/
def fl (b : Bool) (c : Fin 3) : Fin 3 := if b then flipSector c else c

theorem fl_fl (b b' : Bool) (c : Fin 3) : fl b (fl b' c) = fl (b' ^^ b) c := by
  revert b b' c; decide

theorem fl_inj (b : Bool) (c c' : Fin 3) : fl b c = fl b c' ↔ c = c' := by
  revert b c c'; decide

theorem fl_eq_two (b : Bool) (c : Fin 3) : fl b c = 2 ↔ c = 2 := by
  revert b c; decide

theorem flipSector_fl (b : Bool) (c : Fin 3) : flipSector (fl b c) = fl b (flipSector c) := by
  revert b c; decide

theorem fl_false (c : Fin 3) : fl false c = c := rfl

/-- A mark permutation `σ` combined with sector flips `φ` at the source marks. -/
def twistAtom (σ : Equiv.Perm (Fin 3)) (φ : Fin 3 → Bool) : Atom → Atom
  | .defect => .defect
  | .block m c n => .block (σ m) (fl (φ m) c) n

/-- The record action of a twisted atom map. -/
def opTwist (r : MonodromyRecord) (σ : Equiv.Perm (Fin 3)) (φ : Fin 3 → Bool) :
    MonodromyRecord :=
  r.bind fun x => unit (twistAtom σ φ x)

theorem eval_opTwist (r : MonodromyRecord) (σ : Equiv.Perm (Fin 3)) (φ : Fin 3 → Bool)
    (y : Test) : (opTwist r σ φ).eval y = r.eval (fun x => y (twistAtom σ φ x)) := rfl

theorem twistAtom_block (σ : Equiv.Perm (Fin 3)) (φ : Fin 3 → Bool) (m c : Fin 3) (n : ℕ) :
    twistAtom σ φ (.block m c n) = .block (σ m) (fl (φ m) c) n := rfl

theorem twistAtom_twistAtom (σ τ : Equiv.Perm (Fin 3)) (φ ψ : Fin 3 → Bool) (x : Atom) :
    twistAtom τ ψ (twistAtom σ φ x) = twistAtom (σ.trans τ) (fun m => φ m ^^ ψ (σ m)) x := by
  cases x with
  | defect => rfl
  | block m c n => simp only [twistAtom, fl_fl, Equiv.trans_apply]

theorem opTwist_opTwist (r : MonodromyRecord) (σ τ : Equiv.Perm (Fin 3))
    (φ ψ : Fin 3 → Bool) :
    opTwist (opTwist r σ φ) τ ψ = opTwist r (σ.trans τ) (fun m => φ m ^^ ψ (σ m)) := by
  apply MonodromyRecord.ext
  funext y
  simp only [eval_opTwist, twistAtom_twistAtom]

theorem twistAtom_one (x : Atom) : twistAtom 1 (fun _ => false) x = x := by
  cases x <;> rfl

theorem opTwist_one (r : MonodromyRecord) : opTwist r 1 (fun _ => false) = r := by
  apply MonodromyRecord.ext
  funext y
  simp only [eval_opTwist, twistAtom_one]

theorem opTwist_congr (r : MonodromyRecord) {σ τ : Equiv.Perm (Fin 3)} {φ ψ : Fin 3 → Bool}
    (h₁ : σ = τ) (h₂ : ∀ m, φ m = ψ m) : opTwist r σ φ = opTwist r τ ψ := by
  subst h₁
  rw [show φ = ψ from funext h₂]

theorem rankTest_twistAtom (σ : Equiv.Perm (Fin 3)) (φ : Fin 3 → Bool) (i : Fin 3) (x : Atom) :
    rankTest i (twistAtom σ φ x) = rankTest (σ.symm i) x := by
  cases x with
  | defect => rfl
  | block m c n =>
    simp only [twistAtom, rankTest, ← Equiv.eq_symm_apply]

theorem extra_twistAtom (σ : Equiv.Perm (Fin 3)) (φ : Fin 3 → Bool) (x : Atom) :
    extra (twistAtom σ φ x) = extra x := by
  cases x <;> rfl

theorem rk_opTwist (r : MonodromyRecord) (σ : Equiv.Perm (Fin 3)) (φ : Fin 3 → Bool)
    (i : Fin 3) : rk (opTwist r σ φ) i = rk r (σ.symm i) := by
  simp only [rk, eval_opTwist, rankTest_twistAtom]

theorem extra_opTwist (r : MonodromyRecord) (σ : Equiv.Perm (Fin 3)) (φ : Fin 3 → Bool) :
    (opTwist r σ φ).eval extra = r.eval extra := by
  simp only [eval_opTwist, extra_twistAtom]

theorem balanced_opTwist {r : MonodromyRecord} (br : Balanced r) (σ : Equiv.Perm (Fin 3))
    (φ : Fin 3 → Bool) : Balanced (opTwist r σ φ) := by
  intro i
  rw [rk_opTwist, rk_opTwist, br, br (σ.symm 0)]

theorem heads_twistAtom (σ : Equiv.Perm (Fin 3)) (φ : Fin 3 → Bool) (i c : Fin 3) (x : Atom) :
    heads (σ i) (fl (φ i) c) (twistAtom σ φ x) = heads i c x := by
  cases x with
  | defect => rfl
  | block m c₀ n =>
    by_cases hm : m = i
    · subst hm
      simp only [twistAtom, heads, true_and, fl_inj]
    · have hσ : σ m ≠ σ i := σ.injective.ne hm
      simp only [twistAtom, heads, hσ, hm, false_and, ↓reduceIte]

private theorem heads_sum_block (s : Fin 3 → Fin 3) (k c : Fin 3) (n : ℕ) :
    heads 0 (s 0) (.block k c n) + heads 1 (s 1) (.block k c n) + heads 2 (s 2) (.block k c n) =
      if c = s k then 1 else 0 := by
  fin_cases k <;> simp [heads]

/-- Parabolic tests transform under a twist up to the rank test at mark `0`. -/
theorem parabolic_twistAtom (σ : Equiv.Perm (Fin 3)) (φ : Fin 3 → Bool) {s s' : Fin 3 → Fin 3}
    (hs : ∀ i, s' (σ i) = fl (φ i) (s i)) (x : Atom) :
    parabolic s' (twistAtom σ φ x) =
      parabolic s x + (rankTest 0 (twistAtom σ φ x) - rankTest 0 x) := by
  cases x with
  | defect => simp [parabolic, twistAtom, rankTest, extra, heads]
  | block m c n =>
    simp only [parabolic, twistAtom, heads_sum_block, hs, fl_inj, extra]
    ring

theorem move_twistAtom (σ : Equiv.Perm (Fin 3)) (φ : Fin 3 → Bool) {s s' : Fin 3 → Fin 3}
    (hs : ∀ i, s' (σ i) = fl (φ i) (s i)) (x : Atom) (y : Test) :
    (move s' (twistAtom σ φ x)).eval y = (move s x).eval (fun z => y (twistAtom σ φ z)) := by
  cases x with
  | defect => rfl
  | block m c n =>
    simp only [twistAtom, move, hs, fl_inj, fl_eq_two]
    split_ifs
    · rfl
    · cases n <;> simp [shorten, flipSector_fl]
    · simp [flipSector_fl]

theorem eval_conferenceRay (a : Fin 4) (x : Atom) (y : Test) :
    (conferenceRay a x).eval y = (move (oddSign a) x).eval y +
      ∑ i : Fin 3, (heads i (oddSign a i) x + parabolic (oddSign a) x -
        heads i (flipSector (oddSign a i)) x) * y (.block i (oddSign a i) 0) := by
  simp only [conferenceRay, eval_add, eval_scale, eval_unit, Fin.sum_univ_three]
  ring

/-- **Atomwise twist equivariance of the conference rays**, up to the rank defect at mark `0`. -/
theorem conferenceRay_twistAtom (σ : Equiv.Perm (Fin 3)) (φ : Fin 3 → Bool) {a a' : Fin 4}
    (hs : ∀ i, oddSign a' (σ i) = fl (φ i) (oddSign a i)) (x : Atom) (y : Test) :
    (conferenceRay a' (twistAtom σ φ x)).eval y =
      (conferenceRay a x).eval (fun z => y (twistAtom σ φ z)) +
        (rankTest 0 (twistAtom σ φ x) - rankTest 0 x) *
          ∑ i : Fin 3, y (.block (σ i) (fl (φ i) (oddSign a i)) 0) := by
  rw [eval_conferenceRay, eval_conferenceRay, move_twistAtom σ φ hs, ← Equiv.sum_comp σ]
  simp only [hs, flipSector_fl, heads_twistAtom, parabolic_twistAtom σ φ hs, twistAtom_block,
    Finset.mul_sum, add_assoc, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- **Record-level twist equivariance of a conference step:** a twist commutes with the
conference step, conjugating the letter, whenever the twist preserves the rank at mark `0`
(for instance on balanced records). -/
theorem step_opTwist {r : MonodromyRecord} (σ : Equiv.Perm (Fin 3)) (φ : Fin 3 → Bool)
    {a a' : Fin 4} (hs : ∀ i, oddSign a' (σ i) = fl (φ i) (oddSign a i))
    (hr : rk r (σ.symm 0) = rk r 0) :
    step (opTwist r σ φ) a' = opTwist (step r a) σ φ := by
  apply MonodromyRecord.ext
  funext y
  set K : ℤ := ∑ i : Fin 3, y (.block (σ i) (fl (φ i) (oddSign a i)) 0)
  change r.eval (fun x => (conferenceRay a' (twistAtom σ φ x)).eval y) =
    r.eval (fun x => (conferenceRay a x).eval (fun z => y (twistAtom σ φ z)))
  have hlin := r.linear (fun x => (conferenceRay a x).eval (fun z => y (twistAtom σ φ z)))
    (fun x => rankTest 0 (twistAtom σ φ x) - rankTest 0 x) 1 K
  have hdiff := r.linear (rankTest (σ.symm 0)) (rankTest 0) 1 (-1)
  simp only [one_mul, rankTest_twistAtom] at hlin hdiff
  have h0 : r.eval (fun x => rankTest (σ.symm 0) x - rankTest 0 x) = 0 := by
    rw [show (fun x => rankTest (σ.symm 0) x - rankTest 0 x) =
      fun x => rankTest (σ.symm 0) x + -1 * rankTest 0 x from funext fun x => by ring, hdiff]
    change rk r (σ.symm 0) + -1 * rk r 0 = 0
    rw [hr]; ring
  rw [h0, mul_zero, add_zero] at hlin
  rw [← hlin]
  congr 1
  funext x
  rw [conferenceRay_twistAtom σ φ hs, rankTest_twistAtom]
  ring

end Twist

/-! ## Masks, permutations and orientations as twists -/

section Instances

/-- Sector flips of an orientation `orient · i c f`, indexed by the source mark. -/
def orientFlip (c f : Bool) (m : Fin 3) : Bool :=
  if m = 0 then f else if m = 1 then c else f ^^ c

/-- Sector flips of the Klein mask with `Fin 4` index `m` (`0 = 1`, `1 = d₁`, `2 = d₀`,
`3 = d₀ d₁`): the nontrivial masks flip every mark except mark `m - 1`. -/
def kleinFlip (m : Fin 4) (i : Fin 3) : Bool :=
  decide (m ≠ 0 ∧ i.val + 1 ≠ m.val)

/-- The Klein mask with `Fin 4` index `m`, as a record operator. -/
def opMaskF (r : MonodromyRecord) (m : Fin 4) : MonodromyRecord :=
  opTwist r 1 (kleinFlip m)

/-- Flip vectors with an even number of flips: these are the twists that preserve the
parabolic and physical tests. -/
def EvenFlip (φ : Fin 3 → Bool) : Prop :=
  (φ 0 ^^ φ 1 ^^ φ 2) = false

theorem orient_eq_opTwist (r : MonodromyRecord) (i : Fin 3) (c f : Bool) :
    orient r i c f = opTwist r (Equiv.swap 1 i) (orientFlip c f) := by
  apply MonodromyRecord.ext
  funext y
  simp only [orient, opTransport, MonodromyRecord.bind, eval_opTwist]
  congr 1
  funext x
  cases x with
  | defect => rfl
  | block m s n =>
    simp only [eval_unit, twistAtom_block, fl, orientFlip, exchange, Equiv.swap_apply_def]
    fin_cases i <;> fin_cases m <;> simp

theorem opMask_eq_opTwist (r : MonodromyRecord) (b₀ b₁ : Bool) :
    opMask r b₀ b₁ = opTwist r 1 (orientFlip b₁ b₀) := by
  rw [opMask, orient_eq_opTwist, Equiv.swap_self]
  rfl

theorem opMask_eq_opMaskF (r : MonodromyRecord) (b₀ b₁ : Bool) :
    opMask r b₀ b₁ = opMaskF r (maskToFin4 b₀ b₁) := by
  rw [opMask_eq_opTwist, opMaskF]
  refine opTwist_congr r rfl fun i => ?_
  revert b₀ b₁ i; decide

theorem opPerm_eq_opTwist (r : MonodromyRecord) (π : Equiv.Perm (Fin 3)) :
    opPerm r π = opTwist r (permToLM π) (fun _ => false) := by
  apply MonodromyRecord.ext
  funext y
  simp only [opPerm, MonodromyRecord.bind, eval_opTwist]
  congr 1
  funext x
  cases x <;> rfl

theorem evenFlip_false : EvenFlip (fun _ => false) := rfl

theorem evenFlip_kleinFlip (m : Fin 4) : EvenFlip (kleinFlip m) := by
  fin_cases m <;> rfl

theorem evenFlip_orientFlip (c f : Bool) : EvenFlip (orientFlip c f) := by
  cases c <;> cases f <;> rfl

theorem evenFlip_xor {φ ψ : Fin 3 → Bool} (hφ : EvenFlip φ) (hψ : EvenFlip ψ) :
    EvenFlip (fun m => φ m ^^ ψ m) := by
  unfold EvenFlip at *
  dsimp only
  revert hφ hψ
  generalize φ 0 = a₀
  generalize φ 1 = a₁
  generalize φ 2 = a₂
  generalize ψ 0 = b₀
  generalize ψ 1 = b₁
  generalize ψ 2 = b₂
  revert a₀ a₁ a₂ b₀ b₁ b₂
  decide

private theorem evenFlip_comp_aux (x₀ x₁ x₂ : Fin 3) (h01 : x₀ ≠ x₁) (h02 : x₀ ≠ x₂)
    (h12 : x₁ ≠ x₂) (b₀ b₁ b₂ : Bool) :
    let sel : Fin 3 → Bool | 0 => b₀ | 1 => b₁ | 2 => b₂
    (sel x₀ ^^ sel x₁ ^^ sel x₂) = (b₀ ^^ b₁ ^^ b₂) := by
  revert x₀ x₁ x₂ h01 h02 h12 b₀ b₁ b₂
  decide

theorem evenFlip_comp {φ : Fin 3 → Bool} (hφ : EvenFlip φ) (σ : Equiv.Perm (Fin 3)) :
    EvenFlip (fun m => φ (σ m)) := by
  have h := evenFlip_comp_aux (σ 0) (σ 1) (σ 2) (σ.injective.ne (by decide))
    (σ.injective.ne (by decide)) (σ.injective.ne (by decide)) (φ 0) (φ 1) (φ 2)
  have hsel : ∀ k : Fin 3, (match k with | 0 => φ 0 | 1 => φ 1 | 2 => φ 2) = φ k := by
    intro k; fin_cases k <;> rfl
  simp only [hsel] at h
  unfold EvenFlip at *
  rw [h, hφ]

/-! ### Letter conjugation under masks and permutations -/

theorem oddSign_xorFin4 (m a : Fin 4) (i : Fin 3) :
    oddSign a i = fl (kleinFlip m i) (oddSign (xorFin4 m a) i) := by
  revert m a i; decide

private theorem oddSign_actConf_aux (x₀ x₁ x₂ : Fin 3) (h01 : x₀ ≠ x₁) (h02 : x₀ ≠ x₂)
    (h12 : x₁ ≠ x₂) (a : Fin 4) (i : Fin 3) :
    let ac : Fin 4 → Fin 4
      | ⟨0, _⟩ => ⟨2 - x₂.val, by omega⟩
      | ⟨1, _⟩ => ⟨2 - x₁.val, by omega⟩
      | ⟨2, _⟩ => ⟨2 - x₀.val, by omega⟩
      | ⟨3, _⟩ => 3
    let sel : Fin 3 → Fin 3 | 0 => x₀ | 1 => x₁ | 2 => x₂
    oddSign (ac a) (sel i) = oddSign a i := by
  revert x₀ x₁ x₂ h01 h02 h12 a i
  decide

/-- Conjugating a conference letter by a mark permutation moves its sign vector along the
permutation. -/
theorem oddSign_actConf (π : Equiv.Perm (Fin 3)) (a : Fin 4) (i : Fin 3) :
    oddSign (actConf π a) (permToLM π i) = oddSign a i := by
  have h := oddSign_actConf_aux (permToLM π 0) (permToLM π 1) (permToLM π 2)
    ((permToLM π).injective.ne (by decide)) ((permToLM π).injective.ne (by decide))
    ((permToLM π).injective.ne (by decide)) a i
  fin_cases a <;> fin_cases i <;> exact h

private theorem kleinFlip_actMask_aux (x₀ x₁ x₂ : Fin 3) (h01 : x₀ ≠ x₁) (h02 : x₀ ≠ x₂)
    (h12 : x₁ ≠ x₂) (m : Fin 4) (i : Fin 3) :
    let am : Fin 4 → Fin 4
      | ⟨0, _⟩ => 0
      | ⟨1, _⟩ => ⟨x₀.val + 1, by omega⟩
      | ⟨2, _⟩ => ⟨x₁.val + 1, by omega⟩
      | ⟨3, _⟩ => ⟨x₂.val + 1, by omega⟩
    let sel : Fin 3 → Fin 3 | 0 => x₀ | 1 => x₁ | 2 => x₂
    kleinFlip (am m) (sel i) = kleinFlip m i := by
  revert x₀ x₁ x₂ h01 h02 h12 m i
  decide

theorem kleinFlip_actMask (π : Equiv.Perm (Fin 3)) (m : Fin 4) (i : Fin 3) :
    kleinFlip (actMask π m) (permToLM π i) = kleinFlip m i := by
  have h := kleinFlip_actMask_aux (permToLM π 0) (permToLM π 1) (permToLM π 2)
    ((permToLM π).injective.ne (by decide)) ((permToLM π).injective.ne (by decide))
    ((permToLM π).injective.ne (by decide)) m i
  fin_cases m <;> fin_cases i <;> exact h

theorem kleinFlip_xorFin4 (m m' : Fin 4) (i : Fin 3) :
    (kleinFlip m i ^^ kleinFlip m' i) = kleinFlip (xorFin4 m m') i := by
  revert m m' i; decide

theorem actConf_actConf_inv (π : Equiv.Perm (Fin 3)) (a : Fin 4) :
    actConf π (actConf π⁻¹ a) = a := by
  rw [← actConf_mul, mul_inv_cancel, actConf_one]

theorem actMask_actMask_inv (π : Equiv.Perm (Fin 3)) (m : Fin 4) :
    actMask π (actMask π⁻¹ m) = m := by
  rw [← actMask_mul, mul_inv_cancel, actMask_one]

/-! ### Composition rules -/

theorem opMaskF_zero (r : MonodromyRecord) : opMaskF r 0 = r :=
  (opTwist_congr r rfl fun i => by fin_cases i <;> rfl).trans (opTwist_one r)

theorem opMaskF_opMaskF (r : MonodromyRecord) (m m' : Fin 4) :
    opMaskF (opMaskF r m) m' = opMaskF r (xorFin4 m m') := by
  rw [opMaskF, opMaskF, opTwist_opTwist, opMaskF]
  exact opTwist_congr _ (Equiv.ext fun _ => rfl) fun i => kleinFlip_xorFin4 m m' i

theorem opMaskF_involutive (r : MonodromyRecord) (m : Fin 4) :
    opMaskF (opMaskF r m) m = r := by
  rw [opMaskF_opMaskF, xorFin4_self, opMaskF_zero]

theorem opPerm_opPerm (r : MonodromyRecord) (π ρ : Equiv.Perm (Fin 3)) :
    opPerm (opPerm r π) ρ = opPerm r (ρ * π) := by
  rw [opPerm_eq_opTwist, opPerm_eq_opTwist, opTwist_opTwist, opPerm_eq_opTwist]
  exact opTwist_congr _ (Equiv.ext fun i => by simp [permToLM_mul, Equiv.Perm.mul_apply])
    fun _ => rfl

theorem opPerm_one (r : MonodromyRecord) : opPerm r 1 = r := by
  rw [opPerm_eq_opTwist, permToLM_one]
  exact opTwist_one r

theorem opPerm_opPerm_inv (r : MonodromyRecord) (π : Equiv.Perm (Fin 3)) :
    opPerm (opPerm r π) π⁻¹ = r := by
  rw [opPerm_opPerm, inv_mul_cancel, opPerm_one]

/-- A mask after a permutation is a permutation after the transported mask. -/
theorem opMaskF_opPerm (r : MonodromyRecord) (π : Equiv.Perm (Fin 3)) (m : Fin 4) :
    opMaskF (opPerm r π) (actMask π m) = opPerm (opMaskF r m) π := by
  rw [opPerm_eq_opTwist, opPerm_eq_opTwist, opMaskF, opMaskF, opTwist_opTwist, opTwist_opTwist]
  refine opTwist_congr _ (Equiv.ext fun _ => rfl) fun i => ?_
  simp only [Bool.false_xor, Bool.xor_false, kleinFlip_actMask]

/-! ### Record-level equivariance of conference steps -/

/-- Mask equivariance of the conference step (no balance needed). -/
theorem step_opMaskF (r : MonodromyRecord) (m a : Fin 4) :
    step (opMaskF r m) a = opMaskF (step r (xorFin4 m a)) m :=
  step_opTwist 1 (kleinFlip m) (fun i => oddSign_xorFin4 m a i) rfl

/-- **Permutation equivariance of the conference step on balanced records:**
`R_π T_a R_π⁻¹ = T_{π · a}` at the level of monodromy records. The rank test at mark `0` in the
conference rays is moved to mark `π⁻¹ 0`, which is harmless exactly because the ranks at the
three marks agree. -/
theorem step_opPerm_of_balanced {r : MonodromyRecord} (br : Balanced r)
    (π : Equiv.Perm (Fin 3)) (a : Fin 4) :
    step (opPerm r π) (actConf π a) = opPerm (step r a) π := by
  rw [opPerm_eq_opTwist, opPerm_eq_opTwist]
  exact step_opTwist _ _ (fun i => oddSign_actConf π a i) (br _)

theorem step_opPerm_of_balanced' {r : MonodromyRecord} (br : Balanced r)
    (π : Equiv.Perm (Fin 3)) (a : Fin 4) :
    step (opPerm r π) a = opPerm (step r (actConf π⁻¹ a)) π := by
  rw [← step_opPerm_of_balanced br π, actConf_actConf_inv]

theorem runWord_opMaskF (r : MonodromyRecord) (m : Fin 4) (W : List (Fin 4)) :
    runWord (opMaskF r m) W = opMaskF (runWord r (W.map (xorFin4 m))) m := by
  induction W generalizing r with
  | nil => rfl
  | cons a W ih =>
    rw [runWord, step_opMaskF, ih, List.map_cons, runWord]

theorem balanced_runWord' {r : MonodromyRecord} (br : Balanced r) (W : List (Fin 4)) :
    Balanced (runWord r W) := by
  induction W generalizing r with
  | nil => exact br
  | cons a W ih => exact ih (balanced_conference br a)

theorem runWord_opPerm {r : MonodromyRecord} (br : Balanced r) (π : Equiv.Perm (Fin 3))
    (W : List (Fin 4)) :
    runWord (opPerm r π) W = opPerm (runWord r (W.map (actConf π⁻¹))) π := by
  induction W generalizing r with
  | nil => rfl
  | cons a W ih =>
    rw [List.map_cons]
    change runWord (step (opPerm r π) a) W =
      opPerm (runWord (step r (actConf π⁻¹ a)) (W.map (actConf π⁻¹))) π
    rw [step_opPerm_of_balanced' br]
    exact ih (balanced_conference br _)

/-- General twist transport of a conference run. -/
theorem runWord_opTwist {r : MonodromyRecord} (br : Balanced r) (σ : Equiv.Perm (Fin 3))
    (φ : Fin 3 → Bool) (κ : Fin 4 → Fin 4)
    (hκ : ∀ a i, oddSign (κ a) (σ i) = fl (φ i) (oddSign a i)) (W : List (Fin 4)) :
    runWord (opTwist r σ φ) (W.map κ) = opTwist (runWord r W) σ φ := by
  induction W generalizing r with
  | nil => rfl
  | cons a W ih =>
    rw [List.map_cons]
    change runWord (step (opTwist r σ φ) (κ a)) (W.map κ) = opTwist (runWord (step r a) W) σ φ
    rw [step_opTwist σ φ (hκ a) (br _)]
    exact ih (balanced_conference br a)

/-! ### Twists preserve the cofactor conditions -/

theorem opTwist_unit_add (x : Atom) (r : MonodromyRecord) (σ : Equiv.Perm (Fin 3))
    (φ : Fin 3 → Bool) :
    opTwist (unit x + r) σ φ = unit (twistAtom σ φ x) + opTwist r σ φ := rfl

theorem nonnegative_opTwist {r : MonodromyRecord} (hr : r.Nonnegative)
    (σ : Equiv.Perm (Fin 3)) (φ : Fin 3 → Bool) : (opTwist r σ φ).Nonnegative := by
  induction hr with
  | zero => exact .zero
  | cons x _ ih =>
    rw [opTwist_unit_add]
    exact .cons _ ih

/-- The physical singleton test at mark `i` and sector `c`. -/
def singleTest (i c : Fin 3) : Test
  | .block m s 0 => if m = i ∧ s = c then 1 else 0
  | _ => 0

theorem physTest_eq_singleTest (i c : Fin 3) (hc : c ≠ 2) :
    physTest (4 + 2 * i.val + c.val) = singleTest i c := by
  have hlt : ¬ 4 + 2 * i.val + c.val < 4 := by omega
  funext x
  rw [physTest, dite_eq_right hlt]
  cases x with
  | defect => rfl
  | block m s n =>
    cases n with
    | succ n => rfl
    | zero =>
      simp only [singleTest]
      congr 1
      apply propext
      fin_cases i <;> fin_cases c <;> fin_cases m <;> fin_cases s <;> simp_all

theorem physTest_eq_zero_of_ge_ten {j : ℕ} (hj : 10 ≤ j) (x : Atom) : physTest j x = 0 := by
  rw [physTest, dite_eq_right (by omega : ¬ j < 4)]
  cases x with
  | defect => rfl
  | block m s n =>
    cases n with
    | succ => rfl
    | zero =>
      simp only [ite_eq_right_iff]
      intro ⟨hs, heq⟩
      have hs2 : s.val < 2 := by fin_cases s <;> simp_all
      omega

theorem singleTest_twistAtom (σ : Equiv.Perm (Fin 3)) (φ : Fin 3 → Bool) (i c : Fin 3)
    (x : Atom) :
    singleTest i c (twistAtom σ φ x) = singleTest (σ.symm i) (fl (φ (σ.symm i)) c) x := by
  cases x with
  | defect => rfl
  | block m s n =>
    cases n with
    | succ n => rfl
    | zero =>
      simp only [twistAtom, singleTest]
      by_cases hm : m = σ.symm i
      · subst hm
        simp only [Equiv.apply_symm_apply, true_and]
        congr 1
        apply propext
        rw [← fl_inj (φ (σ.symm i)), fl_fl, Bool.xor_self, fl_false]
      · have hσ : σ m ≠ i := fun h => hm (by rw [← h, Equiv.symm_apply_apply])
        simp only [hσ, hm, false_and, ↓reduceIte]

private theorem evenSign_twist_aux (x₀ x₁ x₂ : Fin 3) (h01 : x₀ ≠ x₁) (h02 : x₀ ≠ x₂)
    (h12 : x₁ ≠ x₂) (b₀ b₁ b₂ : Bool) (hb : (b₀ ^^ b₁ ^^ b₂) = false) (j : Fin 4) :
    let sel : Fin 3 → Fin 3 | 0 => x₀ | 1 => x₁ | 2 => x₂
    let bs : Fin 3 → Bool | 0 => b₀ | 1 => b₁ | 2 => b₂
    ∃ j' : Fin 4, ∀ m : Fin 3, evenSign j (sel m) = fl (bs m) (evenSign j' m) := by
  revert x₀ x₁ x₂ h01 h02 h12 b₀ b₁ b₂ hb j
  decide

theorem evenSign_twist (σ : Equiv.Perm (Fin 3)) {φ : Fin 3 → Bool} (hφ : EvenFlip φ)
    (j : Fin 4) : ∃ j' : Fin 4, ∀ m : Fin 3, evenSign j (σ m) = fl (φ m) (evenSign j' m) := by
  obtain ⟨j', hj'⟩ := evenSign_twist_aux (σ 0) (σ 1) (σ 2) (σ.injective.ne (by decide))
    (σ.injective.ne (by decide)) (σ.injective.ne (by decide)) (φ 0) (φ 1) (φ 2) hφ j
  refine ⟨j', fun m => ?_⟩
  fin_cases m
  exacts [hj' 0, hj' 1, hj' 2]

/-- **Twists by even flips preserve physicality on balanced records.** -/
theorem physical_opTwist {r : MonodromyRecord} (br : Balanced r) (hr : physical r)
    (σ : Equiv.Perm (Fin 3)) {φ : Fin 3 → Bool} (hφ : EvenFlip φ) :
    physical (opTwist r σ φ) := by
  intro j
  rw [eval_opTwist]
  by_cases hj4 : j < 4
  · obtain ⟨j', hj'⟩ := evenSign_twist σ hφ ⟨j, hj4⟩
    have hfun : (fun x => physTest j (twistAtom σ φ x)) =
        fun x => 1 * physTest j'.val x + 1 * (rankTest (σ.symm 0) x - rankTest 0 x) := by
      funext x
      rw [physTest, dite_eq_left hj4, parabolic_twistAtom σ φ hj', rankTest_twistAtom, physTest,
        dite_eq_left j'.isLt]
      ring
    rw [hfun, r.linear]
    have h0 : r.eval (fun x => rankTest (σ.symm 0) x - rankTest 0 x) = 0 := by
      have := r.linear (rankTest (σ.symm 0)) (rankTest 0) 1 (-1)
      simp only [one_mul, neg_one_mul, ← sub_eq_add_neg] at this
      rw [this]
      change rk r (σ.symm 0) - rk r 0 = 0
      rw [br]; ring
    rw [h0]
    linarith [hr j'.val]
  · by_cases hj10 : j < 10
    · set i : Fin 3 := ⟨(j - 4) / 2, by omega⟩
      set c : Fin 3 := ⟨(j - 4) % 2, by omega⟩
      have hc : c ≠ 2 := by
        intro h; have := congrArg Fin.val h; simp [c] at this; omega
      have hj : j = 4 + 2 * i.val + c.val := by simp [i, c]; omega
      have hc' : fl (φ (σ.symm i)) c ≠ 2 := fun h => hc ((fl_eq_two _ _).mp h)
      rw [hj, physTest_eq_singleTest i c hc]
      simp only [singleTest_twistAtom]
      rw [← physTest_eq_singleTest _ _ hc']
      exact hr _
    · rw [show (fun x => physTest j (twistAtom σ φ x)) = fun _ => 0 from
        funext fun x => physTest_eq_zero_of_ge_ten (by omega) _]
      have := r.linear extra extra 0 0
      simp only [zero_mul, add_zero] at this
      rw [this]

theorem cofactor_opTwist {r : MonodromyRecord} (hr : Cofactor r) (σ : Equiv.Perm (Fin 3))
    {φ : Fin 3 → Bool} (hφ : EvenFlip φ) : Cofactor (opTwist r σ φ) :=
  ⟨nonnegative_opTwist hr.1 σ φ, balanced_opTwist hr.2.1 σ φ,
    by rw [extra_opTwist]; exact hr.2.2.1, physical_opTwist hr.2.1 hr.2.2.2 σ hφ⟩

theorem opPerm_preserves_balanced {r : MonodromyRecord} (br : Balanced r)
    (π : Equiv.Perm (Fin 3)) : Balanced (opPerm r π) :=
  balanced_opPerm br π

theorem opPerm_preserves_physical {r : MonodromyRecord} (br : Balanced r) (hr : physical r)
    (π : Equiv.Perm (Fin 3)) : physical (opPerm r π) := by
  rw [opPerm_eq_opTwist]
  exact physical_opTwist br hr _ evenFlip_false

theorem opPerm_preserves_cofactor {r : MonodromyRecord} (hr : Cofactor r)
    (π : Equiv.Perm (Fin 3)) : Cofactor (opPerm r π) := by
  rw [opPerm_eq_opTwist]
  exact cofactor_opTwist hr _ evenFlip_false

theorem physical_opMaskF {r : MonodromyRecord} (br : Balanced r) (hr : physical r)
    (m : Fin 4) : physical (opMaskF r m) :=
  physical_opTwist br hr 1 (evenFlip_kleinFlip m)

theorem cofactor_opMaskF {r : MonodromyRecord} (hr : Cofactor r) (m : Fin 4) :
    Cofactor (opMaskF r m) :=
  cofactor_opTwist hr 1 (evenFlip_kleinFlip m)

end Instances

/-! ## The action of an arbitrary deterministic gap -/

section GapNormalForm

/-- Normal form of a deterministic gap in the orientation of the record action: the normal form
of the gap with every mark permutation inverted. The record action `opPerm · π` composes
covariantly along a chronological word, while `detNormalForm` multiplies letters as operators,
so a permutation letter `π` acts on records as the group element `π⁻¹`. -/
def recordNF (g : List DetLetter) : DetNormalForm :=
  detNormalForm (g.map DetLetter.adj)

theorem recordNF_nil : recordNF [] = detNormalFormOne := rfl

theorem recordNF_cons (l : DetLetter) (g : List DetLetter) :
    recordNF (l :: g) = detNormalFormMul (detNormalFormOfLetter l.adj) (recordNF g) := rfl

theorem recordNF_reduced (g : List DetLetter) : ReducedWord (recordNF g).confWord :=
  detNormalForm_reduced _

/-- The gap predicate of a chronological word is read off the record normal form. -/
theorem detPathAdj_map_adj (g : List DetLetter) :
    detPathAdj (g.map DetLetter.adj) = g.reverse := by
  simp [detPathAdj, List.map_map, Function.comp_def, DetLetter.adj_involutive]

theorem isOutsideMaskPermGap_reverse_iff (g : List DetLetter) :
    isOutsideMaskPermGap g.reverse ↔ (recordNF g).confWord ≠ [] := by
  rw [← detPathAdj_map_adj, isOutsideMaskPermGap_detPathAdj_iff]
  rfl

theorem runWord_singleton_append (r : MonodromyRecord) (a : Fin 4) (W : List (Fin 4)) :
    runWord r ([a] ++ W) = runWord (step r a) W := rfl

/-- **Exact record action of an arbitrary deterministic gap** (`hrun` with mark permutations):
on a balanced record, a gap acts as the run of the reduced conference word of its record normal
form, followed by the normal-form mask and the inverse of the normal-form permutation. -/
theorem applyOpenPath_gap_eq_normalForm_full {r : MonodromyRecord} (br : Balanced r)
    (g : List DetLetter) :
    applyOpenPath r (g.map .det) =
      opPerm (opMaskF (runWord r (recordNF g).confWord) (recordNF g).mask)
        (recordNF g).perm⁻¹ := by
  induction g generalizing r with
  | nil =>
    change r = opPerm (opMaskF r 0) 1⁻¹
    rw [inv_one, opPerm_one, opMaskF_zero]
  | cons l g ih =>
    rw [List.map_cons, applyOpenPath, recordNF_cons]
    cases l with
    | confStep =>
      change applyOpenPath (step r 0) (g.map .det) = _
      rw [ih (r := step r 0) (balanced_conference br 0)]
      simp only [detNormalFormMul, detNormalFormOfLetter, DetLetter.adj, runWord_reduceWord,
        actConf_one, xorFin4_zero_left, List.map_id', actMask_one, one_mul,
        runWord_singleton_append]
    | mask b₀ b₁ =>
      change applyOpenPath (opMask r b₀ b₁) (g.map .det) = _
      rw [opMask_eq_opMaskF, ih (r := opMaskF r _) (balanced_opTwist br _ _), runWord_opMaskF,
        opMaskF_opMaskF]
      simp only [detNormalFormMul, detNormalFormOfLetter, DetLetter.adj, runWord_reduceWord,
        actConf_one, List.nil_append, actMask_one, one_mul]
    | perm π =>
      change applyOpenPath (opPerm r π) (g.map .det) = _
      rw [ih (balanced_opPerm br π), runWord_opPerm br]
      have hm := opMaskF_opPerm (runWord r ((recordNF g).confWord.map (actConf π⁻¹))) π
        (actMask π⁻¹ (recordNF g).mask)
      rw [actMask_actMask_inv] at hm
      rw [hm, opPerm_opPerm]
      simp only [detNormalFormMul, detNormalFormOfLetter, DetLetter.adj, runWord_reduceWord,
        List.nil_append, xorFin4_zero_left, mul_inv_rev, inv_inv]

/-- Mark permutation of the twist realizing a gap. -/
def gapPerm (g : List DetLetter) : Equiv.Perm (Fin 3) :=
  permToLM (recordNF g).perm⁻¹

/-- Sector flips of the twist realizing a gap. -/
def gapFlip (g : List DetLetter) : Fin 3 → Bool :=
  kleinFlip (recordNF g).mask

/-- Conjugation of conference letters by the twist realizing a gap. -/
def gapConj (g : List DetLetter) (a : Fin 4) : Fin 4 :=
  actConf (recordNF g).perm⁻¹ (xorFin4 (recordNF g).mask a)

theorem evenFlip_gapFlip (g : List DetLetter) : EvenFlip (gapFlip g) :=
  evenFlip_kleinFlip _

theorem oddSign_xorFin4' (m a : Fin 4) (i : Fin 3) :
    oddSign (xorFin4 m a) i = fl (kleinFlip m i) (oddSign a i) := by
  revert m a i; decide

theorem oddSign_gapConj (g : List DetLetter) (a : Fin 4) (i : Fin 3) :
    oddSign (gapConj g a) (gapPerm g i) = fl (gapFlip g i) (oddSign a i) := by
  rw [gapConj, gapPerm, oddSign_actConf, oddSign_xorFin4']
  rfl

theorem gapConj_injective (g : List DetLetter) : Function.Injective (gapConj g) := by
  intro a b h
  have h2 := congrArg (actConf (recordNF g).perm) h
  simp only [gapConj, ← actConf_mul, mul_inv_cancel, actConf_one] at h2
  have h3 := congrArg (xorFin4 (recordNF g).mask) h2
  rwa [← xorFin4_assoc, ← xorFin4_assoc, xorFin4_self, xorFin4_zero_left,
    xorFin4_zero_left] at h3

/-- The gap action as a single twist after the normal-form run. -/
theorem applyOpenPath_gap_eq_twist {r : MonodromyRecord} (br : Balanced r)
    (g : List DetLetter) :
    applyOpenPath r (g.map .det) =
      opTwist (runWord r (recordNF g).confWord) (gapPerm g) (gapFlip g) := by
  rw [applyOpenPath_gap_eq_normalForm_full br, opPerm_eq_opTwist, opMaskF, opTwist_opTwist]
  exact opTwist_congr _ (Equiv.ext fun _ => rfl) fun i => Bool.xor_false _

/-- **Gap transport to the start:** on a balanced record, a gap acts as the run of the conjugated
reduced normal-form word from the twisted starting record. -/
theorem applyOpenPath_gap_eq_runWord_twist {r : MonodromyRecord} (br : Balanced r)
    (g : List DetLetter) :
    applyOpenPath r (g.map .det) =
      runWord (opTwist r (gapPerm g) (gapFlip g)) ((recordNF g).confWord.map (gapConj g)) := by
  rw [applyOpenPath_gap_eq_twist br, runWord_opTwist br _ _ _ (oddSign_gapConj g)]

/-! ### Every prefix of the reduced word is a twisted record on the path -/

/-- Prefix records of a reduced word are prefix records of the unreduced word. -/
theorem runWord_take_reduceWord (x : MonodromyRecord) (w : List (Fin 4)) :
    ∀ k ≤ (reduceWord w).length, ∃ k' ≤ w.length,
      runWord x ((reduceWord w).take k) = runWord x (w.take k') := by
  induction w generalizing x with
  | nil => intro k _; exact ⟨0, le_rfl, by simp [reduceWord, runWord]⟩
  | cons a w ih =>
    intro k hk
    rw [reduceWord] at hk ⊢
    have hcons : ∀ k ≤ (reduceWord w).length + 1, ∃ k' ≤ (a :: w).length,
        runWord x ((a :: reduceWord w).take k) = runWord x ((a :: w).take k') := by
      intro k hk
      cases k with
      | zero => exact ⟨0, Nat.zero_le _, rfl⟩
      | succ k =>
        obtain ⟨k', hk', h⟩ := ih (step x a) k (by omega)
        exact ⟨k' + 1, by simp; omega, by simpa [runWord] using h⟩
    cases hw : reduceWord w with
    | nil =>
      simp only [hw, reduceStep] at hk ⊢
      exact hcons k (by simp [hw] at hk ⊢; omega) |>.imp fun k' ⟨h1, h2⟩ => ⟨h1, by
        simpa [hw] using h2⟩
    | cons b rest =>
      simp only [hw, reduceStep] at hk ⊢
      split_ifs at hk ⊢ with hab
      · subst hab
        obtain ⟨k', hk', h⟩ := hcons (k + 2) (by simp [hw] at hk ⊢; omega)
        refine ⟨k', hk', ?_⟩
        rw [← h, hw]
        simp [runWord, conferenceStep_involutive]
      · simpa [hw] using hcons k (by simp [hw] at hk ⊢; omega)

theorem runWord_map_xorFin4 (r : MonodromyRecord) (m : Fin 4) (W : List (Fin 4)) :
    runWord r (W.map (xorFin4 m)) = opMaskF (runWord (opMaskF r m) W) m := by
  rw [runWord_opMaskF, opMaskF_involutive]

theorem runWord_map_actConf_inv {r : MonodromyRecord} (br : Balanced r)
    (π : Equiv.Perm (Fin 3)) (W : List (Fin 4)) :
    runWord r (W.map (actConf π⁻¹)) = opPerm (runWord (opPerm r π) W) π⁻¹ := by
  rw [runWord_opPerm br, opPerm_opPerm_inv]

/-- Every prefix record of the reduced record normal-form word of a gap is physical, as soon as
every record along the gap is physical. -/
theorem physical_take_recordNF (g : List DetLetter) :
    ∀ r : MonodromyRecord, Balanced r →
      (∀ k ≤ g.length, physical (applyOpenPath r ((g.take k).map .det))) →
      ∀ k ≤ (recordNF g).confWord.length,
        physical (runWord r ((recordNF g).confWord.take k)) := by
  induction g with
  | nil =>
    intro r _ hphys k _
    have h0 := hphys 0 (Nat.zero_le _)
    simpa [recordNF, detNormalForm, detNormalFormOne, runWord, applyOpenPath] using h0
  | cons l g ih =>
    intro r br hphys k hk
    have hshift : ∀ k ≤ g.length,
        physical (applyOpenPath (applyOpenLetter r (.det l)) ((g.take k).map .det)) :=
      fun k hk => hphys (k + 1) (by simp; omega)
    rw [recordNF_cons] at hk ⊢
    simp only [detNormalFormMul] at hk ⊢
    obtain ⟨k', hk', hrun⟩ := runWord_take_reduceWord r _ k hk
    rw [hrun]
    cases l with
    | confStep =>
      have hW : ((recordNF g).confWord.map fun a => xorFin4 (detNormalFormOfLetter
          DetLetter.confStep.adj).mask (actConf (detNormalFormOfLetter
            DetLetter.confStep.adj).perm a)) = (recordNF g).confWord := by
        simp [detNormalFormOfLetter, DetLetter.adj, actConf_one, xorFin4_zero_left]
      change physical (runWord r (([0] ++ _).take k'))
      rw [hW]
      cases k' with
      | zero => exact hphys 0 (Nat.zero_le _)
      | succ j =>
        simp only [List.singleton_append, List.take_succ_cons]
        simp only [detNormalFormOfLetter, DetLetter.adj, List.length_append, List.length_map,
          List.length_cons, List.length_nil] at hk'
        exact ih (step r 0) (balanced_conference br 0) hshift j (by omega)
    | mask b₀ b₁ =>
      change physical (runWord r (([] ++ _).take k'))
      simp only [List.nil_append, detNormalFormOfLetter, DetLetter.adj, actConf_one]
      simp only [List.length_append, detNormalFormOfLetter, DetLetter.adj, List.length_nil,
        List.length_map, zero_add] at hk'
      rw [← List.map_take, runWord_map_xorFin4]
      have hb : Balanced (opMaskF r (maskToFin4 b₀ b₁)) := balanced_opTwist br _ _
      refine physical_opMaskF (balanced_runWord' hb _) ?_ _
      refine ih _ hb (fun k hk => ?_) k' hk'
      have := hshift k hk
      rwa [show applyOpenLetter r (.det (.mask b₀ b₁)) = opMaskF r (maskToFin4 b₀ b₁) from
        opMask_eq_opMaskF r b₀ b₁] at this
    | perm π =>
      change physical (runWord r (([] ++ _).take k'))
      simp only [List.nil_append, detNormalFormOfLetter, DetLetter.adj, xorFin4_zero_left]
      simp only [List.length_append, detNormalFormOfLetter, DetLetter.adj, List.length_nil,
        List.length_map, zero_add] at hk'
      rw [← List.map_take, runWord_map_actConf_inv br]
      have hb : Balanced (opPerm r π) := balanced_opPerm br π
      exact opPerm_preserves_physical (balanced_runWord' hb _)
        (ih _ hb hshift k' hk') _

theorem physicalChain_of_take {x : MonodromyRecord} {W : List (Fin 4)}
    (h : ∀ k ≤ W.length, physical (runWord x (W.take k))) : PhysicalChain x W := by
  induction W generalizing x with
  | nil => exact h 0 le_rfl
  | cons a W ih =>
    refine ⟨h 0 (Nat.zero_le _), ih fun k hk => ?_⟩
    simpa [runWord] using h (k + 1) (by simp; omega)

/-- **Intrinsic physical chain (`hchain`) for an arbitrary gap:** if every record along a gap
from a balanced record is physical, the reduced record normal-form word is a physical chain from
the starting record, and its conjugate is a physical chain from the twisted starting record. -/
theorem physicalChain_normalForm_full {r : MonodromyRecord} (br : Balanced r)
    {g : List DetLetter}
    (hphys : ∀ k ≤ g.length, physical (applyOpenPath r ((g.take k).map .det))) :
    PhysicalChain r (recordNF g).confWord ∧
      PhysicalChain (opTwist r (gapPerm g) (gapFlip g))
        ((recordNF g).confWord.map (gapConj g)) := by
  have hpre := physical_take_recordNF g r br hphys
  refine ⟨physicalChain_of_take hpre, physicalChain_of_take fun k hk => ?_⟩
  rw [← List.map_take, runWord_opTwist br _ _ _ (oddSign_gapConj g)]
  rw [List.length_map] at hk
  exact physical_opTwist (balanced_runWord' br _) (hpre k hk) _ (evenFlip_gapFlip g)

theorem reducedWord_map_injective {W : List (Fin 4)} (hW : ReducedWord W) {f : Fin 4 → Fin 4}
    (hf : Function.Injective f) : ReducedWord (W.map f) := by
  induction W with
  | nil => trivial
  | cons a W ih =>
    refine ⟨?_, ih hW.2⟩
    intro h
    cases W with
    | nil => cases h
    | cons b W =>
      simp only [List.map_cons, List.head?_cons, Option.some.injEq] at h
      exact hW.1 (by rw [hf h]; rfl)

end GapNormalForm

/-! ## Ordinary insertions and twists -/

section OrdinaryTwist

/-- The sector flip at mark `∞` carried by an even ordinary insertion. -/
def ordFlip (d : ℕ) (m : Fin 3) : Bool := decide (m = 2 ∧ d % 2 = 0)

theorem series_eval (f : ℕ → MonodromyRecord) (n : ℕ) (y : Test) :
    (series f n).eval y = ∑ j ∈ Finset.range n, (f j).eval y := by
  induction n with
  | zero => simp [series]
  | succ n ih => rw [series, eval_add, ih, Finset.sum_range_succ]

theorem tensor_twistAtom (σ : Equiv.Perm (Fin 3)) (φ : Fin 3 → Bool) (i c : Fin 3)
    (k d off : ℕ) (y : Test) :
    (tensor i c k d off).eval (fun z => y (twistAtom σ φ z)) =
      (tensor (σ i) (fl (φ i) c) k d off).eval y := by
  simp only [tensor, series_eval, eval_unit, twistAtom_block]

theorem ite_flipSector (P : Prop) [Decidable P] (c : Fin 3) :
    (if P then flipSector c else c) = fl (decide P) c := by
  by_cases h : P <;> simp [h, fl]

theorem ordinaryRay_twistAtom (d : ℕ) (σ : Equiv.Perm (Fin 3)) {φ ψ : Fin 3 → Bool}
    (hψ : ∀ m, ψ m = (φ m ^^ (ordFlip d m ^^ ordFlip d (σ m)))) (x : Atom) (y : Test) :
    (ordinaryRay d (twistAtom σ ψ x)).eval y =
      (ordinaryRay d x).eval (fun z => y (twistAtom σ φ z)) := by
  cases x with
  | defect => simp [ordinaryRay, twistAtom]
  | block m c n =>
    simp only [twistAtom_block, ordinaryRay, tensor_twistAtom, ite_flipSector]
    congr 2
    rw [fl_fl, fl_fl, hψ]
    congr 1
    simp only [ordFlip]
    generalize φ m = b
    generalize decide (σ m = 2 ∧ d % 2 = 0) = b'
    generalize decide (m = 2 ∧ d % 2 = 0) = b''
    revert b b' b''
    decide

/-- **Ordinary insertions commute with twists** up to the sector flips at mark `∞` carried by
even insertions. -/
theorem opOrdinary_opTwist (r : MonodromyRecord) (d : ℕ) (σ : Equiv.Perm (Fin 3))
    {φ ψ : Fin 3 → Bool} (hψ : ∀ m, ψ m = (φ m ^^ (ordFlip d m ^^ ordFlip d (σ m)))) :
    opOrdinary (opTwist r σ ψ) d = opTwist (opOrdinary r d) σ φ := by
  apply MonodromyRecord.ext
  funext y
  change r.eval (fun x => (ordinaryRay d (twistAtom σ ψ x)).eval y) =
    r.eval (fun x => (ordinaryRay d x).eval (fun z => y (twistAtom σ φ z)))
  congr 1
  funext x
  exact ordinaryRay_twistAtom d σ hψ x y

/-- Parity of the number of flips. -/
def flipParity (φ : Fin 3 → Bool) : Bool := φ 0 ^^ φ 1 ^^ φ 2

theorem flipParity_comp (φ : Fin 3 → Bool) (σ : Equiv.Perm (Fin 3)) :
    flipParity (fun m => φ (σ m)) = flipParity φ := by
  have h := evenFlip_comp_aux (σ 0) (σ 1) (σ 2) (σ.injective.ne (by decide))
    (σ.injective.ne (by decide)) (σ.injective.ne (by decide)) (φ 0) (φ 1) (φ 2)
  have hsel : ∀ k : Fin 3, (match k with | 0 => φ 0 | 1 => φ 1 | 2 => φ 2) = φ k := by
    intro k; fin_cases k <;> rfl
  simp only [hsel] at h
  exact h

theorem flipParity_xor (φ ψ : Fin 3 → Bool) :
    flipParity (fun m => φ m ^^ ψ m) = (flipParity φ ^^ flipParity ψ) := by
  simp only [flipParity]
  generalize φ 0 = a₀
  generalize φ 1 = a₁
  generalize φ 2 = a₂
  generalize ψ 0 = b₀
  generalize ψ 1 = b₁
  generalize ψ 2 = b₂
  revert a₀ a₁ a₂ b₀ b₁ b₂
  decide

theorem evenFlip_ordTwist {φ : Fin 3 → Bool} (hφ : EvenFlip φ) (d : ℕ)
    (σ : Equiv.Perm (Fin 3)) :
    EvenFlip (fun m => φ m ^^ (ordFlip d m ^^ ordFlip d (σ m))) := by
  have h1 := flipParity_xor φ (fun m => ordFlip d m ^^ ordFlip d (σ m))
  have h2 := flipParity_xor (ordFlip d) (fun m => ordFlip d (σ m))
  have h3 := flipParity_comp (ordFlip d) σ
  change flipParity (fun m => φ m ^^ (ordFlip d m ^^ ordFlip d (σ m))) = false
  rw [h1, h2, h3, Bool.xor_self, Bool.xor_false]
  exact hφ

/-- **Ordinary insertions and mark permutations:** a permutation passes through an ordinary
insertion at the cost of the sector flips at `∞` and at its preimage, a Klein mask. -/
theorem opOrdinary_opPerm (r : MonodromyRecord) (d : ℕ) (π : Equiv.Perm (Fin 3)) :
    opOrdinary (opPerm r π) d =
      opTwist (opOrdinary r d) (permToLM π) (fun m => ordFlip d m ^^ ordFlip d (permToLM π m)) := by
  rw [opPerm_eq_opTwist]
  exact opOrdinary_opTwist r d _ fun m => by simp

/-- The plain commutation `opOrdinary (opPerm r π) d = opPerm (opOrdinary r d) π` holds when the
insertion is odd or the permutation fixes `∞`; see `opOrdinary_opPerm_counterexample` for the
general failure. No balance hypothesis is needed. -/
theorem opOrdinary_opPerm_of_odd_or_fix (r : MonodromyRecord) (d : ℕ) (π : Equiv.Perm (Fin 3))
    (h : d % 2 = 1 ∨ permToLM π 2 = 2) :
    opOrdinary (opPerm r π) d = opPerm (opOrdinary r d) π := by
  rw [opOrdinary_opPerm, opPerm_eq_opTwist (opOrdinary r d)]
  refine opTwist_congr _ rfl fun m => ?_
  simp only [ordFlip]
  rcases h with h | h
  · simp [h]
  · have hm : permToLM π m = 2 ↔ m = 2 := by
      constructor
      · intro hm; exact (permToLM π).injective (hm.trans h.symm)
      · rintro rfl; exact h
    by_cases hm2 : m = 2
    · simp [hm2, h]
    · simp [hm2, hm]

end OrdinaryTwist

/-! ## Mellin insertions and the pair-chart inversion -/

section MellinSwap

/-- The `LocalMonodromy` form of the pair-chart inversion `R_j`, exchanging `0` and `∞`. -/
def swap02 : Equiv.Perm (Fin 3) := Equiv.swap 0 2

theorem swap02_zero : swap02 0 = 2 := Equiv.swap_apply_left 0 2

theorem swap02_two : swap02 2 = 0 := Equiv.swap_apply_right 0 2

theorem swap02_one : swap02 1 = 1 := Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)

theorem swap02_symm : swap02.symm = swap02 := Equiv.symm_swap 0 2

theorem permToLM_permRj : permToLM permRj = swap02 := by
  ext i; fin_cases i <;> rfl

/-- The permutations of the marks fixing mark `1`. -/
theorem perm_fix_one {ρ : Equiv.Perm (Fin 3)} (h : ρ 1 = 1) : ρ = 1 ∨ ρ = swap02 := by
  have h0 : ρ 0 ≠ 1 := fun h0 => absurd (ρ.injective (h0.trans h.symm)) (by decide)
  have h2 : ρ 2 ≠ 1 := fun h2 => absurd (ρ.injective (h2.trans h.symm)) (by decide)
  have h02 : ρ 0 ≠ ρ 2 := ρ.injective.ne (by decide)
  have hv : ∀ k : Fin 3, k ≠ 1 → k = 0 ∨ k = 2 := by decide
  rcases hv _ h0 with h0' | h0'
  · left
    have h2' : ρ 2 = 2 := by
      rcases hv _ h2 with h2' | h2'
      · exact absurd (h0'.trans h2'.symm) h02
      · exact h2'
    ext i; fin_cases i <;> simp [h0', h, h2']
  · right
    have h2' : ρ 2 = 0 := by
      rcases hv _ h2 with h2' | h2'
      · exact h2'
      · exact absurd (h0'.trans h2'.symm) h02
    ext i; fin_cases i <;> simp [h0', h, h2', swap02_zero, swap02_one, swap02_two]

/-- The inversion as a twist without sector flips. -/
abbrev twj : Atom → Atom := twistAtom swap02 (fun _ => false)

theorem shorten_twistAtom (σ : Equiv.Perm (Fin 3)) (φ : Fin 3 → Bool) (i c : Fin 3) (n : ℕ)
    (y : Test) :
    (shorten i c n).eval (fun z => y (twistAtom σ φ z)) =
      (shorten (σ i) (fl (φ i) c) n).eval y := by
  cases n <;> rfl

theorem weightBlock_swap (v : ℤ) (y : Test) :
    (weightBlock (-v)).eval (fun z => y (twj z)) = (weightBlock v).eval y := by
  unfold weightBlock
  rcases lt_trichotomy v 0 with h | h | h
  · have h' : ¬ -v < 0 := by omega
    simp only [h', h, ↓reduceIte]
    rw [shorten_twistAtom, Int.natAbs_neg, swap02_two]
    rfl
  · subst h
    simp [shorten]
  · have h' : -v < 0 := by omega
    have h'' : ¬ v < 0 := by omega
    simp only [h', h'', ↓reduceIte]
    rw [shorten_twistAtom, Int.natAbs_neg, swap02_zero]
    rfl

theorem progression_swap (d : ℕ) (w : ℤ) (y : Test) :
    (progression d (-w)).eval (fun z => y (twj z)) = (progression d w).eval y := by
  unfold progression
  rw [series_eval, series_eval, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' : j < d := Finset.mem_range.mp hj
  have hcast : ((d - 1 - j : ℕ) : ℤ) = (d : ℤ) - 1 - j := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; simp
  rw [hcast, show -w + 4 * ((d : ℤ) - 1 - j) - 2 * ((d : ℤ) - 1) =
    -(w + 4 * (j : ℤ) - 2 * ((d : ℤ) - 1)) by ring, weightBlock_swap]

theorem rk_progression_one (d : ℕ) (w : ℤ) : rk (progression d w) 1 = 0 := by
  unfold rk progression
  rw [series_eval]
  refine Finset.sum_eq_zero fun j _ => ?_
  unfold weightBlock
  split_ifs <;>
  · cases h : Int.natAbs _ <;> simp [shorten, rankTest]

theorem mellinLocal_swap (d : ℕ) (x : Atom) (y : Test) :
    (mellinLocal d (twj x)).eval y = (mellinLocal d x).eval (fun z => y (twj z)) := by
  cases x with
  | defect => rfl
  | block i c n =>
    fin_cases i
    · change (mellinLocal d (.block 2 c n)).eval y = (mellinLocal d (.block 0 c n)).eval _
      by_cases hc : c = 0
      · subst hc
        simp only [mellinLocal, show (2 : Fin 3) ≠ 1 by decide, show (0 : Fin 3) ≠ 1 by decide,
          ↓reduceIte, show (2 : Fin 3) ≠ 0 by decide]
        exact (progression_swap d _ y).symm
      · simp only [mellinLocal, show (2 : Fin 3) ≠ 1 by decide, show (0 : Fin 3) ≠ 1 by decide,
          ↓reduceIte, hc, eval_scale, eval_unit]
        rfl
    · change (mellinLocal d (.block 1 c n)).eval y = (mellinLocal d (.block 1 c n)).eval _
      simp only [mellinLocal, ↓reduceIte, tensor_twistAtom, swap02_one]
      rfl
    · change (mellinLocal d (.block 0 c n)).eval y = (mellinLocal d (.block 2 c n)).eval _
      by_cases hc : c = 0
      · subst hc
        simp only [mellinLocal, show (2 : Fin 3) ≠ 1 by decide, show (0 : Fin 3) ≠ 1 by decide,
          ↓reduceIte, show (2 : Fin 3) ≠ 0 by decide]
        rw [← progression_swap d (-((n : ℤ) + 1)) y, neg_neg]
      · simp only [mellinLocal, show (2 : Fin 3) ≠ 1 by decide, show (0 : Fin 3) ≠ 1 by decide,
          ↓reduceIte, hc, eval_scale, eval_unit]
        rfl

theorem eval_rawMellin (d : ℕ) (x : Atom) (y : Test) :
    (rawMellin d x).eval y =
      (mellinLocal d x).eval y + parabolic (evenSign 0) x * (progression d 0).eval y := by
  simp only [rawMellin, eval_add, eval_scale]

theorem parabolic_evenSign_zero_swap (x : Atom) :
    parabolic (evenSign 0) (twj x) =
      parabolic (evenSign 0) x + (rankTest 2 x - rankTest 0 x) := by
  rw [parabolic_twistAtom swap02 (fun _ => false) (s := evenSign 0) (fun i => by
    fin_cases i <;> rfl), rankTest_twistAtom, swap02_symm, swap02_zero]

theorem rawMellin_swap (d : ℕ) (x : Atom) (y : Test) :
    (rawMellin d (twj x)).eval y =
      (rawMellin d x).eval (fun z => y (twj z)) +
        (rankTest 2 x - rankTest 0 x) * (progression d 0).eval y := by
  have hp := progression_swap d 0 y
  rw [neg_zero] at hp
  rw [eval_rawMellin, eval_rawMellin, mellinLocal_swap, parabolic_evenSign_zero_swap, hp]
  ring

private theorem eval_lin3 (r : MonodromyRecord) (f g h : Test) (a b c : ℤ) :
    r.eval (fun x => a * f x + b * g x + c * h x) =
      a * r.eval f + b * r.eval g + c * r.eval h := by
  induction r using MonodromyRecord.induction with
  | hz => simp
  | hu => rfl
  | ha _ _ h₁ h₂ => simp only [eval_add, h₁, h₂]; ring
  | hs _ _ h₁ => simp only [eval_scale, h₁]; ring

private theorem eval_sub_rank {r : MonodromyRecord} (br : Balanced r) :
    r.eval (fun x => rankTest 2 x - rankTest 0 x) = 0 := by
  have := r.linear (rankTest 2) (rankTest 0) 1 (-1)
  simp only [one_mul, neg_one_mul, ← sub_eq_add_neg] at this
  rw [this]
  change rk r 2 - rk r 0 = 0
  rw [br 2, sub_self]

/-- **Mellin insertions commute with the pair-chart inversion on balanced records.** -/
theorem opMellin_swap {r : MonodromyRecord} (br : Balanced r) (d : ℕ) :
    opMellin (opTwist r swap02 (fun _ => false)) d =
      opTwist (opMellin r d) swap02 (fun _ => false) := by
  apply MonodromyRecord.ext
  funext y
  have hR : rk (progression d 0) 2 = rk (progression d 0) 0 := by
    have hp := progression_swap d 0 (rankTest 0)
    rw [neg_zero] at hp
    simp only [rankTest_twistAtom, swap02_symm, swap02_zero] at hp
    exact hp
  have hR1 := rk_progression_one d 0
  have hrk : ∀ (x : Atom) (j : Fin 3),
      rk (rawMellin d (twj x)) j = (rawMellin d x).eval (rankTest (swap02.symm j)) +
        (rankTest 2 x - rankTest 0 x) * rk (progression d 0) j := by
    intro x j
    unfold rk
    rw [rawMellin_swap]
    simp only [rankTest_twistAtom]
  have htw : y (twj (.block 1 0 0)) = y (.block 1 0 0) := by
    simp only [twj, twistAtom_block, swap02_one, fl_false]
  have key : ∀ x : Atom, (mellinRay d (twj x)).eval y =
      1 * (mellinRay d x).eval (fun z => y (twj z)) +
        ((progression d 0).eval y + rk (progression d 0) 0 * y (.block 1 0 0)) *
          (rankTest 2 x - rankTest 0 x) +
        y (.block 1 0 0) * (rk (mellinRay d x) 2 - rk (mellinRay d x) 0) := by
    intro x
    have h0 := hrk x 0
    have h1 := hrk x 1
    rw [swap02_symm, swap02_zero] at h0
    rw [swap02_symm, swap02_one, hR1] at h1
    have hm2 : rk (mellinRay d x) 2 = rk (rawMellin d x) 2 := by
      simp [mellinRay, rk, rankTest]
    have hm0 : rk (mellinRay d x) 0 = rk (rawMellin d x) 0 := by
      simp [mellinRay, rk, rankTest]
    rw [hm2, hm0]
    simp only [mellinRay, eval_add, eval_scale, eval_unit]
    rw [rawMellin_swap, h0, h1, htw]
    unfold rk
    ring
  change r.eval (fun x => (mellinRay d (twj x)).eval y) =
    r.eval (fun x => (mellinRay d x).eval (fun z => y (twj z)))
  simp only [key]
  rw [eval_lin3, eval_sub_rank br]
  have hbal := balanced_mellin r br d 2
  change r.eval (fun x => rk (mellinRay d x) 2) = r.eval (fun x => rk (mellinRay d x) 0) at hbal
  have hD : r.eval (fun x => rk (mellinRay d x) 2 - rk (mellinRay d x) 0) = 0 := by
    have := r.linear (fun x => rk (mellinRay d x) 2) (fun x => rk (mellinRay d x) 0) 1 (-1)
    simp only [one_mul, neg_one_mul, ← sub_eq_add_neg] at this
    rw [this, hbal, sub_self]
  rw [hD]
  ring

/-- Mellin insertions commute with every twist by a permutation fixing mark `1`. -/
theorem opMellin_opTwist_of_fix_one {r : MonodromyRecord} (br : Balanced r) (d : ℕ)
    {ρ : Equiv.Perm (Fin 3)} (hρ : ρ 1 = 1) :
    opTwist (opMellin r d) ρ (fun _ => false) = opMellin (opTwist r ρ (fun _ => false)) d := by
  rcases perm_fix_one hρ with rfl | rfl
  · rw [opTwist_one, opTwist_one]
  · exact (opMellin_swap br d).symm

/-- The pair-chart inversion `R_j` commutes with Mellin insertions on balanced records. -/
theorem opMellin_opPerm_Rj {r : MonodromyRecord} (br : Balanced r) (d : ℕ) :
    opMellin (opPerm r permRj) d = opPerm (opMellin r d) permRj := by
  rw [opPerm_eq_opTwist, opPerm_eq_opTwist, permToLM_permRj]
  exact opMellin_swap br d

end MellinSwap

/-! ## Intrinsic predecessor certificates for arbitrary gaps -/

section Predecessors

theorem openCofactorChain_append {r : MonodromyRecord} {w₁ w₂ : OpenPath}
    (h : OpenCofactorChain r (w₁ ++ w₂)) : OpenCofactorChain (applyOpenPath r w₁) w₂ := by
  induction w₁ generalizing r with
  | nil => exact h
  | cons s w₁ ih => exact ih h.2.2

/-- Every record along a deterministic gap of an `OpenCofactorChain` is a cofactor. -/
theorem cofactor_gap_of_chain {x : MonodromyRecord} {g : List DetLetter} {rest : OpenPath}
    (h : OpenCofactorChain x (g.map .det ++ rest)) :
    ∀ k ≤ g.length, Cofactor (applyOpenPath x ((g.take k).map .det)) := by
  intro k hk
  have hc := cofactor_applyOpenPath_of_openCofactorChain (openCofactorChain_take h k)
  rwa [List.take_append_of_le_length (by simpa using hk), ← List.map_take] at hc

/-- **Intrinsic ordinary predecessor for an arbitrary gap** (`hchain`, `hrun` discharged with
mark permutations): for an ordinary insertion `R_d` followed by any deterministic gap `g` inside
an `OpenCofactorChain`, the record after the gap carries an ordinary predecessor certificate.
The trailing twist of the gap is absorbed into the predecessor's cofactor, at the cost of the
`∞`-flips of `opOrdinary_opTwist`. -/
theorem precededByOrdinary_of_chain_full {r : MonodromyRecord} {d : ℕ} {g : List DetLetter}
    {rest : OpenPath} (hchain : OpenCofactorChain r (.ordinary d :: (g.map .det ++ rest)))
    (hd : 2 ≤ d) (requireGap : Bool)
    (hgap : requireGap = true → (recordNF g).confWord ≠ []) :
    PrecededByOrdinary (applyOpenPath r (.ordinary d :: g.map .det)) requireGap := by
  have hX : Cofactor (opOrdinary r d) := cofactor_start_of_openCofactorChain hchain.2.2
  have hcof := cofactor_gap_of_chain hchain.2.2
  have hord : opOrdinary (opTwist r (gapPerm g)
      (fun m => gapFlip g m ^^ (ordFlip d m ^^ ordFlip d (gapPerm g m)))) d =
        opTwist (opOrdinary r d) (gapPerm g) (gapFlip g) :=
    opOrdinary_opTwist r d _ fun _ => rfl
  have hrun := applyOpenPath_gap_eq_runWord_twist hX.2.1 g
  obtain ⟨-, hphys⟩ := physicalChain_normalForm_full hX.2.1 fun k hk => (hcof k hk).2.2.2
  refine ⟨opTwist r (gapPerm g)
      (fun m => gapFlip g m ^^ (ordFlip d m ^^ ordFlip d (gapPerm g m))), d,
    (recordNF g).confWord.map (gapConj g),
    cofactor_opTwist hchain.1 (gapPerm g)
      (evenFlip_ordTwist (evenFlip_gapFlip g) d (gapPerm g)), hd,
    fun h => by simpa using hgap h,
    reducedWord_map_injective (recordNF_reduced g) (gapConj_injective g), ?_, ?_⟩
  · rw [hord]; exact hphys
  · rw [hord]; exact hrun.symm

/-- The mask conjugating the output of a Mellin insertion `E_{a,b}` back to a pure Mellin
action: `d₀` if the second axis is active, and the identity otherwise. -/
def mellinOutputMask (b : ℕ) : Fin 4 := if 0 < b then 2 else 0

theorem kleinFlip_mellinOutputMask_one (b : ℕ) : kleinFlip (mellinOutputMask b) 1 = false := by
  unfold mellinOutputMask; split_ifs <;> rfl

/-- The output of a Mellin insertion is a masked single-axis Mellin action on a cofactor. -/
theorem mellin_output_eq {r : MonodromyRecord} {a b : ℕ} {rest : OpenPath}
    (hchain : OpenCofactorChain r (.mellin a b :: rest)) (hab : 0 < a + b) :
    ∃ u e, Cofactor u ∧ 2 ≤ e ∧
      applyOpenLetter r (.mellin a b) = opMaskF (opMellin u e) (mellinOutputMask b) := by
  by_cases hb : 0 < b
  · have hr₁ : Cofactor (if 0 < a then opMellin r (a + 1) else r) := by
      by_cases ha : 0 < a
      · simpa [ha] using hchain.2.1 a b rfl ha hb
      · simpa [ha] using hchain.1
    refine ⟨opMaskF (if 0 < a then opMellin r (a + 1) else r) 2, b + 1,
      cofactor_opMaskF hr₁ 2, by omega, ?_⟩
    simp only [applyOpenLetter, hb, ↓reduceIte, mellinOutputMask]
    rw [opMask_eq_opMaskF, opMask_eq_opMaskF]
    rfl
  · have ha : 0 < a := by omega
    refine ⟨r, a + 1, hchain.1, by omega, ?_⟩
    simp only [applyOpenLetter, ha, hb, ↓reduceIte, mellinOutputMask, opMaskF_zero]

theorem eq_orientFlip_of_evenFlip {ψ : Fin 3 → Bool} (h : EvenFlip ψ) :
    ψ = orientFlip (ψ 1) (ψ 0) := by
  funext k
  fin_cases k
  · rfl
  · rfl
  · change ψ 2 = (ψ 0 ^^ ψ 1)
    unfold EvenFlip at h
    revert h
    generalize ψ 0 = x₀
    generalize ψ 1 = x₁
    generalize ψ 2 = x₂
    revert x₀ x₁ x₂
    decide

theorem sector_eq_fl (c : Bool) : sector c = fl c 0 := by cases c <;> rfl

/-- A conjugated letter stabilizes the transported Mellin axis `(gapPerm g 1, gapFlip g 1)`
exactly when the original letter stabilizes the Mellin axis `(1, sector 0)`. -/
theorem oddSign_gapConj_eq_sector_iff (g : List DetLetter) (a : Fin 4) :
    oddSign (gapConj g a) (gapPerm g 1) = sector (gapFlip g 1) ↔ oddSign a 1 = 0 := by
  rw [oddSign_gapConj, sector_eq_fl, fl_inj]

/-- **Mellin gap transport for an arbitrary gap:** after a Mellin insertion and any deterministic
gap `g` inside an `OpenCofactorChain`, the record is the run of the conjugated reduced word from
an oriented Mellin output on a cofactor, with the transported axis `(gapPerm g 1, gapFlip g 1)`,
and this run is a physical chain. The leading letters stabilizing the transported axis are the
conjugates of the letters stabilizing `(1, sector 0)` (`oddSign_gapConj_eq_sector_iff`). -/
theorem mellin_gap_transport_full {r : MonodromyRecord} {a b : ℕ} {g : List DetLetter}
    {rest : OpenPath} (hchain : OpenCofactorChain r (.mellin a b :: (g.map .det ++ rest)))
    (hab : 0 < a + b) :
    ∃ (u : MonodromyRecord) (e : ℕ) (f : Bool), Cofactor u ∧ 2 ≤ e ∧
      PhysicalChain (orient (opMellin u e) (gapPerm g 1) (gapFlip g 1) f)
        ((recordNF g).confWord.map (gapConj g)) ∧
      runWord (orient (opMellin u e) (gapPerm g 1) (gapFlip g 1) f)
        ((recordNF g).confWord.map (gapConj g)) =
        applyOpenPath r (.mellin a b :: g.map .det) := by
  obtain ⟨u, e, hu, he, hout⟩ := mellin_output_eq hchain hab
  have hX : Cofactor (applyOpenLetter r (.mellin a b)) :=
    cofactor_start_of_openCofactorChain hchain.2.2
  have hcof := cofactor_gap_of_chain hchain.2.2
  obtain ⟨-, hphys⟩ := physicalChain_normalForm_full hX.2.1 fun k hk => (hcof k hk).2.2.2
  have hrun := applyOpenPath_gap_eq_runWord_twist hX.2.1 g
  obtain ⟨σ, hσdef⟩ : ∃ σ, σ = gapPerm g := ⟨_, rfl⟩
  obtain ⟨φ, hφdef⟩ : ∃ φ, φ = gapFlip g := ⟨_, rfl⟩
  obtain ⟨Φ, hΦdef⟩ : ∃ Φ : Fin 3 → Bool, Φ = fun m => kleinFlip (mellinOutputMask b) m ^^ φ m :=
    ⟨_, rfl⟩
  obtain ⟨ρ, hρdef⟩ : ∃ ρ : Equiv.Perm (Fin 3), ρ = σ.trans (Equiv.swap 1 (σ 1)) := ⟨_, rfl⟩
  have hρ1 : ρ 1 = 1 := by
    rw [hρdef, Equiv.trans_apply, Equiv.swap_apply_right]
  have hσ : ρ.trans (Equiv.swap 1 (σ 1)) = σ := by
    ext m
    simp only [hρdef, Equiv.trans_apply, Equiv.swap_apply_self]
  have hρs1 : ρ.symm 1 = 1 := by rw [Equiv.symm_apply_eq, hρ1]
  have hΦeven : EvenFlip Φ := by
    rw [hΦdef, hφdef]
    exact evenFlip_xor (evenFlip_kleinFlip _) (evenFlip_gapFlip g)
  have hΦ'even : EvenFlip fun k => Φ (ρ.symm k) := evenFlip_comp hΦeven ρ.symm
  have hΦ' : (fun k => Φ (ρ.symm k)) = orientFlip (Φ (ρ.symm 1)) (Φ (ρ.symm 0)) :=
    eq_orientFlip_of_evenFlip hΦ'even
  have hΦ1 : Φ (ρ.symm 1) = gapFlip g 1 := by
    simp only [hρs1, hΦdef, hφdef, kleinFlip_mellinOutputMask_one, Bool.false_xor]
  have hstart : opTwist (applyOpenLetter r (.mellin a b)) σ φ =
      orient (opMellin (opTwist u ρ (fun _ => false)) e) (σ 1) (Φ (ρ.symm 1))
        (Φ (ρ.symm 0)) := by
    rw [hout, opMaskF, opTwist_opTwist, ← opMellin_opTwist_of_fix_one hu.2.1 e hρ1,
      orient_eq_opTwist, ← hΦ', opTwist_opTwist]
    refine opTwist_congr _ (by rw [hσ]; exact Equiv.ext fun _ => rfl) fun m => ?_
    simp only [Equiv.symm_apply_apply, Bool.false_xor, hΦdef]
    rfl
  refine ⟨opTwist u ρ (fun _ => false), e, Φ (ρ.symm 0), cofactor_opTwist hu ρ evenFlip_false,
    he, ?_, ?_⟩
  · rw [← hσdef, ← hΦ1, ← hstart, hσdef, hφdef]
    exact hphys
  · rw [← hσdef, ← hΦ1, ← hstart, hσdef, hφdef]
    exact hrun.symm

/-- Head condition for a Mellin predecessor followed by a gap `g`: the reduced record normal-form
word of the gap is empty or starts with a letter that does not stabilize the Mellin axis
`(1, sector 0)`. By `oddSign_gapConj_eq_sector_iff` this is the head condition of
`PrecededByMellin` for the transported data of `mellin_gap_transport_full`. -/
def MellinHeadConditionFull (g : List DetLetter) : Prop :=
  ∀ a, (recordNF g).confWord.head? = some a → oddSign a 1 ≠ 0

/-- **Intrinsic Mellin predecessor for an arbitrary gap** (`hchain`, `hrun` discharged with mark
permutations, and `htrans` trivial under the head condition). -/
theorem precededByMellin_of_chain_full {r : MonodromyRecord} {a b : ℕ} {g : List DetLetter}
    {rest : OpenPath} (hchain : OpenCofactorChain r (.mellin a b :: (g.map .det ++ rest)))
    (hab : 0 < a + b) (hhead : MellinHeadConditionFull g) :
    PrecededByMellin (applyOpenPath r (.mellin a b :: g.map .det)) := by
  obtain ⟨u, e, f, hu, he, hphys, hrun⟩ := mellin_gap_transport_full hchain hab
  refine ⟨u, e, gapPerm g 1, gapFlip g 1, f, _, hu, he, ?_,
    reducedWord_map_injective (recordNF_reduced g) (gapConj_injective g), hphys, hrun⟩
  intro a' ha'
  rw [List.head?_map] at ha'
  cases hW : (recordNF g).confWord.head? with
  | none => rw [hW] at ha'; cases ha'
  | some a₀ =>
    rw [hW, Option.map_some, Option.some.injEq] at ha'
    subst ha'
    rw [Ne, oddSign_gapConj_eq_sector_iff]
    exact hhead a₀ hW

/-- **Mellin predecessor through a stabilizer transport, for an arbitrary gap:** the general
form of `precededByMellin_of_gap_stabilizer_transport`, where the stabilizer transport `htrans`
is asked of the transported data of `mellin_gap_transport_full`. -/
theorem precededByMellin_of_chain_full_of_transport {r : MonodromyRecord} {a b : ℕ}
    {g : List DetLetter} {rest : OpenPath}
    (hchain : OpenCofactorChain r (.mellin a b :: (g.map .det ++ rest))) (hab : 0 < a + b)
    (htrans : ∀ (u : MonodromyRecord) (e : ℕ) (f : Bool), Cofactor u → 2 ≤ e →
      ∃ (u' : MonodromyRecord) (f' : Bool), Cofactor u' ∧
        runWord (orient (opMellin u e) (gapPerm g 1) (gapFlip g 1) f)
          (stabilizerPrefix (gapPerm g 1) (sector (gapFlip g 1))
            ((recordNF g).confWord.map (gapConj g))) =
          orient (opMellin u' e) (gapPerm g 1) (gapFlip g 1) f') :
    PrecededByMellin (applyOpenPath r (.mellin a b :: g.map .det)) := by
  obtain ⟨u, e, f, hu, he, hphys, hrun⟩ := mellin_gap_transport_full hchain hab
  obtain ⟨u', f', hu', htr⟩ := htrans u e f hu he
  rw [← hrun]
  exact precededByMellin_of_stabilizer_transport hu' he
    (reducedWord_map_injective (recordNF_reduced g) (gapConj_injective g)) hphys htr

end Predecessors

/-! ## Mixed-switch exclusion for arbitrary gaps -/

section MixedSwitch

private theorem reverse_split (pre post : OpenPath) (x : OpenLetter) :
    (pre ++ x :: post).reverse = post.reverse ++ [x] ++ pre.reverse := by
  simp

theorem two_le_of_chronological {pre post : OpenPath} {d : ℕ}
    (hadm : AdmissibleChronological (pre ++ .ordinary d :: post)) : 2 ≤ d := by
  rw [AdmissibleChronological, reverse_split] at hadm
  have h := admissibleOpenPath_subpath hadm ⟨.ordinary d, by simp, rfl⟩
  have h2 : AdmissibleFrom none [] [OpenLetter.ordinary d] := h.2
  simp only [AdmissibleFrom] at h2
  exact h2.1

theorem pos_of_chronological_mellin {pre post : OpenPath} {a b : ℕ}
    (hadm : AdmissibleChronological (pre ++ .mellin a b :: post)) : 0 < a + b := by
  rw [AdmissibleChronological, reverse_split] at hadm
  have h := admissibleOpenPath_subpath hadm ⟨.mellin a b, by simp, rfl⟩
  have h2 : AdmissibleFrom none [] [OpenLetter.mellin a b] := h.2
  simp only [AdmissibleFrom] at h2
  exact h2.1

/-- Like-insertion gap condition for an arbitrary gap: in a chronological word, two ordinary
insertions separated by a gap `g` have a nonempty reduced record normal-form word. -/
theorem confWord_ne_nil_of_chronological_full {pre post : OpenPath} {d₁ d₂ : ℕ}
    {g : List DetLetter}
    (hadm : AdmissibleChronological
      (pre ++ .ordinary d₁ :: (g.map .det ++ .ordinary d₂ :: post))) :
    (recordNF g).confWord ≠ [] := by
  set mid : OpenPath := .ordinary d₁ :: (g.map .det ++ [.ordinary d₂])
  have hL : pre ++ .ordinary d₁ :: (g.map .det ++ .ordinary d₂ :: post) = pre ++ mid ++ post := by
    simp [mid]
  rw [hL, AdmissibleChronological, List.reverse_append, List.reverse_append,
    ← List.append_assoc] at hadm
  have hmid := admissibleOpenPath_subpath hadm ⟨.ordinary d₁, by simp [mid], rfl⟩
  have hchr : AdmissibleChronological mid := hmid
  rw [admissibleChronological_ordinary_gap_ordinary] at hchr
  exact (isOutsideMaskPermGap_reverse_iff g).mp hchr.2.2

/-- **Mixed-switch exclusion after an ordinary predecessor and an arbitrary gap.** In a
chronologically admissible word with a cofactor chain, at the insertion that follows an ordinary
insertion `R_{d₁}` and any deterministic gap `g` (masks, permutations and conference steps), the
coincidence `opOrdinary v d = opMellin s e` is impossible for all `d, e ≥ 2` whenever the
record after the gap is on the active side, given the `(2, 2)` preparation `h22`. -/
theorem mixed_switch_impossible_after_ordinary_full {r₀ : MonodromyRecord}
    {pre post : OpenPath} {d₁ : ℕ} {g : List DetLetter} {ins : OpenLetter}
    (hadm : AdmissibleChronological (pre ++ .ordinary d₁ :: (g.map .det ++ ins :: post)))
    (hchain : OpenCofactorChain r₀ (pre ++ .ordinary d₁ :: (g.map .det ++ ins :: post)))
    {v s : MonodromyRecord} {d e : ℕ} (hv : Cofactor v) (hs : Cofactor s) (hd : 2 ≤ d)
    (he : 2 ≤ e) (heq : opOrdinary v d = opMellin s e)
    (h22 : d = 2 → e = 2 →
      v.eval centralTrivialSingleton ≠ 0 ∨ (opMellin s 2).eval r2DivAtomTest ≠ 0)
    (hside : (v = applyOpenPath r₀ (pre ++ .ordinary d₁ :: g.map .det) ∧
        ∃ d₂, ins = .ordinary d₂) ∨
      s = applyOpenPath r₀ (pre ++ .ordinary d₁ :: g.map .det)) :
    False := by
  have hd₁ : 2 ≤ d₁ := two_le_of_chronological hadm
  have hpre := openCofactorChain_append hchain
  have hX : applyOpenPath r₀ (pre ++ .ordinary d₁ :: g.map .det) =
      applyOpenPath (applyOpenPath r₀ pre) (.ordinary d₁ :: g.map .det) :=
    applyOpenPath_append _ _ _
  refine mixed_switch_impossible_of_prior_or_two_two hv hs hd he heq h22 fun _ _ => ?_
  rcases hside with ⟨hvX, d₂, rfl⟩ | hsX
  · have hgap := confWord_ne_nil_of_chronological_full hadm
    refine Or.inl (Or.inl ?_)
    rw [hvX, hX]
    exact precededByOrdinary_of_chain_full hpre hd₁ true fun _ => hgap
  · refine Or.inr (Or.inl ?_)
    rw [hsX, hX]
    exact precededByOrdinary_of_chain_full hpre hd₁ false fun h => by cases h

/-- **Mixed-switch exclusion after a Mellin predecessor and an arbitrary gap,** under the head
condition `MellinHeadConditionFull g`, on either side of the switch. -/
theorem mixed_switch_impossible_after_mellin_full {r₀ : MonodromyRecord}
    {pre post : OpenPath} {a b : ℕ} {g : List DetLetter}
    (hadm : AdmissibleChronological (pre ++ .mellin a b :: (g.map .det ++ post)))
    (hchain : OpenCofactorChain r₀ (pre ++ .mellin a b :: (g.map .det ++ post)))
    (hhead : MellinHeadConditionFull g)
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
  have hmel := precededByMellin_of_chain_full hpre hab hhead
  rw [← hX] at hmel
  refine mixed_switch_impossible_of_prior_or_two_two hv hs hd he heq h22 fun _ _ => ?_
  rcases hside with h | h
  · exact Or.inl (Or.inr (h ▸ hmel))
  · exact Or.inr (Or.inr (h ▸ hmel))

end MixedSwitch

/-! ## Two orientations that fail -/

section Counterexamples

/-- One trivial singleton at each mark: a balanced record. -/
def tripleSingleton : MonodromyRecord :=
  unit (.block 0 0 0) + unit (.block 1 0 0) + unit (.block 2 0 0)

theorem balanced_tripleSingleton : Balanced tripleSingleton := by
  intro i; fin_cases i <;> rfl

/-- **The plain commutation of ordinary insertions and mark permutations fails**, even on
balanced records: an even insertion flips the sectors at `∞`, and `R_j` moves `∞`. -/
theorem opOrdinary_opPerm_counterexample :
    opOrdinary (opPerm tripleSingleton permRj) 2 ≠
      opPerm (opOrdinary tripleSingleton 2) permRj := by
  intro h
  have h' := congrArg (fun r : MonodromyRecord => r.eval (heads 0 1)) h
  revert h'
  decide

/-- The naive orientation, reading the record action off `detNormalForm g` itself. -/
def naiveGapAction (r : MonodromyRecord) (g : List DetLetter) : MonodromyRecord :=
  opPerm (opMaskF (runWord r (detNormalForm g).confWord) (detNormalForm g).mask)
    (detNormalForm g).perm⁻¹

/-- **The naive orientation fails** for a conference step followed by a three-cycle, already on
the balanced pure defect: the record action of a permutation letter `π` is the normal-form element
`π⁻¹`, which is what `recordNF` accounts for. -/
theorem naiveGapAction_counterexample :
    applyOpenPath (unit .defect) ([DetLetter.confStep, .perm permRjr].map .det) ≠
      naiveGapAction (unit .defect) [.confStep, .perm permRjr] := by
  intro h
  have h' := congrArg (fun r : MonodromyRecord => r.eval (heads 0 1)) h
  revert h'
  decide

end Counterexamples

end Paley.Arithmetic.AppendixAPermTransport
