/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.Toolkit.WeilSheafMonodromyRecord
public import Paley.Arithmetic.SmallPairCones
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

/-!
# Exceptional conference orbits and coherent column presentations

The defect counts multiplicities, so two units of defect need not mean two distinct points.
We track rank on the conference orbit. Masks and permutations normalize this action.
The final section keeps the sheaf at each vertex of a written word.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

noncomputable section

namespace Paley.Arithmetic.AppendixAWeil

open MonodromyRecord StabilizerStripping AppendixACofactor AppendixAAdmissible
open AppendixAPermTransport AppendixAUnified

variable {r : MonodromyRecord} {d : ℕ}

/-- The rank-one column with fixed lines at zero and one and quadratic sign at infinity. -/
def onePointKummer : MonodromyRecord :=
  unit .defect + (unit (.block 0 0 0) + (unit (.block 1 0 0) + (unit (.block 2 1 0) + 0)))

theorem onePointKummerCollapse_example :
    Cofactor onePointKummer ∧ rk onePointKummer 0 = 1 ∧ onePointKummer.eval extra = 1 ∧
    head onePointKummer 0 0 = 1 ∧ head onePointKummer 1 0 = 1 ∧
    head onePointKummer 2 1 = 1 ∧ ∀ i, rk (step onePointKummer 0) i = 0 := by
  refine ⟨⟨.cons _ (.cons _ (.cons _ (.cons _ .zero))), ?_, by decide, ?_⟩,
    by decide, by decide, by decide, by decide, by decide, ?_⟩
  · intro i; fin_cases i <;> decide
  · exact physical_of_lt_ten fun j hj => by interval_cases j <;> decide
  · intro i; fin_cases i <;> decide

theorem defect_step_zero : step (unit .defect) 0 = onePointKummer := by
  ext y
  change y .defect + 1 * y (.block 0 0 0) + 1 * y (.block 1 0 0) +
    1 * y (.block 2 1 0) = y .defect + (y (.block 0 0 0) +
      (y (.block 1 0 0) + (y (.block 2 1 0) + 0)))
  linarith

/-- A rank-two predecessor exists, so a local rank cutoff cannot protect a whole path. -/
theorem rank_two_predecessor :
    rk (step onePointKummer 1) 0 = 2 ∧ step (step onePointKummer 1) 1 = onePointKummer ∧
      step onePointKummer 0 = unit .defect := by
  refine ⟨by decide, conferenceStep_involutive _ _, ?_⟩
  rw [← defect_step_zero, conferenceStep_involutive]

/-- The rank-two predecessor is itself physical. Its two long blocks are at one
and infinity. Even a physical rank-two start can therefore collapse in two steps. -/
theorem rank_two_predecessor_cofactor : Cofactor (step onePointKummer 1) := by
  let u := unit .defect + (unit (.block 0 0 0) + (unit (.block 0 0 0) +
    (unit (.block 1 1 1) + (unit (.block 2 0 1) + 0))))
  have e : step onePointKummer 1 = u := by
    ext y
    simp [step, opConference, MonodromyRecord.bind, onePointKummer, conferenceRay,
      move, oddSign, flipSector, parabolic, heads, rankTest, extra, shorten, u]
    ring
  rw [e]
  refine ⟨.cons _ (.cons _ (.cons _ (.cons _ (.cons _ .zero)))), ?_, by decide, ?_⟩
  · intro i; fin_cases i <;> decide
  · exact physical_of_lt_ten fun j hj => by interval_cases j <;> decide

private theorem zero_blocks (h : r.Nonnegative) (hz : ∀ i, rk r i = 0) :
    r = r.eval extra • unit .defect := by
  induction h with
  | zero => ext y; simp
  | @cons x u hu ih =>
    cases x with
    | defect =>
      have z : ∀ i, rk u i = 0 := by simpa [rk, rankTest] using hz
      ext y
      have e := congrArg (fun v : MonodromyRecord => v.eval y) (ih z)
      change u.eval y = u.eval extra * y .defect at e
      simp only [eval_add, eval_unit, extra, eval_scale, e]
      ring
    | block i c n =>
      have p : 0 ≤ u.eval (rankTest i) := by
        apply eval_nonneg hu
        rintro (_ | ⟨m, s, k⟩)
        · exact le_rfl
        · simp only [rankTest]; split <;> omega
      have e := hz i
      simp [rk, rankTest] at e
      omega

/-- A single reflection collapses exactly the corresponding multiple of the
one-point column. At defect one this determines the whole input record. -/
theorem collapse_iff_onePoint (b : Balanced r) (a : Fin 4) (h : (step r a).Nonnegative) :
    rk (step r a) 0 = 0 ↔ r = r.eval extra • step (unit .defect) a := by
  constructor
  · intro hz
    have e := zero_blocks h fun i => (balanced_conference b a i).trans hz
    rw [extra_step] at e
    have t := congrArg (fun u => step u a) e
    rw [conferenceStep_involutive] at t
    exact t
  intro e
  have t := congrArg (fun u => step u a) e
  change step r a = r.eval extra • step (step (unit .defect) a) a at t
  rw [conferenceStep_involutive] at t
  rw [t]
  simp [rk, rankTest]

/-- Within the nonnegative orbit the entire collapse locus is the orbit of pure defect.
Reversing a conference word gives an explicit parametrization, including higher ranks. -/
theorem collapse_iff_defect_orbit (b : Balanced r)
    (h : ∀ w, (runWord r w).Nonnegative) :
    (∃ w, rk (runWord r w) 0 = 0) ↔
      ∃ w, r = runWord (r.eval extra • unit .defect) w := by
  constructor
  · rintro ⟨w, hw⟩
    have e := zero_blocks (h w) fun i => (balanced_runWord' b w i).trans hw
    rw [extra_runWord] at e
    exact ⟨w.reverse, (runWord_eq_iff_eq_runWord_reverse _ _ w).mp e⟩
  · rintro ⟨w, hw⟩
    refine ⟨w.reverse, ?_⟩
    conv_lhs => arg 1; arg 1; rw [hw]
    rw [runWord_reverse_involution]
    simp [rk, rankTest]

private theorem mask_rank (u : MonodromyRecord) (m : Fin 4) (i : Fin 3) :
    rk (opMaskF u m) i = rk u i := rk_opTwist _ 1 _ _

private theorem head_bound (h : Cofactor r) (i c : Fin 3) : head r i c ≤ rk r i := by
  suffices ∀ f g : Test, (∀ x, f x ≤ g x) → r.eval f ≤ r.eval g by
    apply this
    rintro (_ | ⟨m, c, n⟩)
    · exact le_rfl
    · simp only [heads, rankTest]; split_ifs <;> omega
  intro f g fg
  have hn := h.1
  clear h
  induction hn with
  | zero => exact le_rfl
  | cons x _ ih => exact add_le_add (fg x) ih

private theorem mellin_two (h : Cofactor r) (hd : 2 ≤ d) :
    2 ≤ rk (opMellin r d) 0 := by
  have hh := head_bound h 1 0
  rw [h.2.1] at hh
  have p : 1 ≤ D' r := by unfold D' tt; have := h.2.2.1; omega
  have q : 4 ≤ (d : ℤ) ^ 2 - (d % 2 : ℕ) := by
    by_cases e : d = 2
    · subst d; decide
    nlinarith only [show (3 : ℤ) ≤ d by omega, show ((d % 2 : ℕ) : ℤ) ≤ 1 by omega]
  have := mul_le_mul q p (by decide) (by omega)
  linarith only [this, mellin_rank_lower h.1 h.2.1 h.2.2.2 d]

/-- Physicality and nonnegativity throughout the deterministic orbit. -/
def OrbitCofactor (u : MonodromyRecord) : Prop := ∀ w, Cofactor (runWord u w)

theorem OrbitCofactor.step (h : OrbitCofactor r) (a : Fin 4) :
    OrbitCofactor (Paley.Arithmetic.step r a) := by
  intro w
  change Cofactor (runWord r (a :: w))
  rw [← runWord_reduceWord]
  exact h _

theorem OrbitCofactor.mask (h : OrbitCofactor r) (m : Fin 4) :
    OrbitCofactor (opMaskF r m) := by
  intro w
  rw [runWord_opMaskF]
  exact cofactor_opMaskF (h _) m

theorem OrbitCofactor.perm (h : OrbitCofactor r) (π : Equiv.Perm (Fin 3)) :
    OrbitCofactor (opPerm r π) := by
  intro w
  rw [runWord_opPerm (show Balanced r from (h []).2.1)]
  exact opPerm_preserves_cofactor (h _) π

private theorem rising {a : Fin 4} {w : List (Fin 4)} (h : OrbitCofactor r)
    (g : 0 ≤ transportGain r a) (red : ReducedWord (a :: w)) :
    rk r 0 ≤ rk (runWord r (a :: w)) 0 := by
  induction w generalizing a r with
  | nil => rw [runWord, runWord, rk_step]; omega
  | cons b w ih =>
    have ne : a ≠ b := by
      rintro rfl
      exact red.1 rfl
    have hg := g.trans (transport_gain_monotone (h []).2.2.2 ne)
    exact le_trans (by rw [rk_step]; omega) (ih (h.step a) hg red.2)

/-- Exact conference-orbit rank floor on the physical domain. -/
structure NonCollapseRecord (u : MonodromyRecord) (n : ℤ := 1) : Prop where
  orbit : OrbitCofactor u
  lower : ∀ w, n ≤ rk (runWord u w) 0

variable {n : ℤ}

theorem NonCollapseRecord.rank (h : NonCollapseRecord r n) (i : Fin 3) : n ≤ rk r i := by
  have b : Balanced r := (h.orbit []).2.1
  simpa only [runWord] using (h.lower []).trans_eq (balanced_runWord' b [] i).symm

theorem NonCollapseRecord.conference (h : NonCollapseRecord r n) (a : Fin 4) :
    NonCollapseRecord (step r a) n := by
  refine ⟨h.orbit.step a, fun w => ?_⟩
  change n ≤ rk (runWord r (a :: w)) 0
  rw [← runWord_reduceWord]
  exact h.lower _

theorem NonCollapseRecord.mask (h : NonCollapseRecord r n) (m : Fin 4) :
    NonCollapseRecord (opMaskF r m) n := by
  refine ⟨h.orbit.mask m, fun w => ?_⟩
  rw [runWord_opMaskF, mask_rank]
  exact h.lower _

theorem NonCollapseRecord.perm (h : NonCollapseRecord r n) (π : Equiv.Perm (Fin 3)) :
    NonCollapseRecord (opPerm r π) n := by
  refine ⟨h.orbit.perm π, fun w => ?_⟩
  rw [runWord_opPerm (show Balanced r from (h.orbit []).2.1), rk_opPerm, (h.orbit _).2.1]
  exact h.lower _

theorem NonCollapseRecord.of_minimum (h : OrbitCofactor r) (p : n ≤ rk r 0)
    (g : ∀ a, 0 ≤ transportGain r a) : NonCollapseRecord r n := by
  refine ⟨h, fun w => ?_⟩
  rw [← runWord_reduceWord]
  have red := reduceWord_reduced w
  generalize reduceWord w = v at red ⊢
  cases v with
  | nil => exact p
  | cons a v => exact p.trans (rising h (g a) red)

/-- A prepared rank-one column with at least two units of extra defect starts at
a rank minimum. More generally the same argument works when the defect covers twice
the rank. -/
theorem NonCollapseRecord.of_large_defect (h : OrbitCofactor r) (p : 1 ≤ rk r 0)
    (e : 2 * rk r 0 ≤ r.eval extra) : NonCollapseRecord r 1 := by
  have c : Cofactor r := h []
  apply of_minimum h p
  intro a
  rw [transportGain_eq, tt]
  have b (i : Fin 3) := (head_bound c i (oddSign a i)).trans_eq (c.2.1 i)
  linarith only [e, b 0, b 1, b 2]

theorem nonCollapseRecord_iff (h : OrbitCofactor r) :
    NonCollapseRecord r 1 ↔ ¬ ∃ w, r = runWord (r.eval extra • unit .defect) w := by
  rw [← collapse_iff_defect_orbit (show Balanced r from (h []).2.1) (fun w => (h w).1)]
  constructor
  · rintro p ⟨w, hw⟩
    have := p.lower w
    omega
  intro p
  refine ⟨h, fun w => ?_⟩
  have ne : rk (runWord r w) 0 ≠ 0 := fun e => p ⟨w, e⟩
  have nn : 0 ≤ rk (runWord r w) 0 := by
    apply eval_nonneg (h w).1
    rintro (_ | ⟨m, c, k⟩)
    · exact le_rfl
    · simp only [rankTest]; split <;> omega
  omega

theorem NonCollapseRecord.ordinary (h : NonCollapseRecord r 1) (hd : 2 ≤ d)
    (out : OrbitCofactor (opOrdinary r d)) : NonCollapseRecord (opOrdinary r d) 2 := by
  have c : Cofactor r := h.orbit []
  apply of_minimum out
  · rw [rk_ordinary]
    exact (show (2 : ℤ) ≤ d by omega).trans (le_mul_of_one_le_right (by omega) (h.rank 0))
  exact ordinary_first_gain_nonneg c.1 c.2.1 c.2.2.2 hd

private theorem mellin_floor (hd : 2 ≤ d) (w : List (Fin 4)) (h : OrbitCofactor r)
    (out : OrbitCofactor (opMellin r d)) : 2 ≤ rk (runWord (opMellin r d) w) 0 := by
  induction w using WellFounded.induction (measure List.length).wf generalizing r with
  | h w ih =>
    rw [← runWord_reduceWord]
    have red := reduceWord_reduced w
    have len := reduceWord_length_le w
    generalize reduceWord w = v at red len ⊢
    cases v with
    | nil => exact mellin_two (h []) hd
    | cons a v =>
      by_cases ha : oddSign a 1 = 0
      · rw [runWord, step_opMellin_of_stab (show Balanced r from (h []).2.1) d ha,
          runWord_opMaskF, mask_rank]
        have ho := (out.step a).mask 2
        rw [opMaskF_step_opMellin (show Balanced r from (h []).2.1) d ha] at ho
        exact ih (v.map (xorFin4 2)) (by
          change (v.map (xorFin4 2)).length < w.length
          rw [List.length_map]
          simp only [List.length_cons] at len
          omega)
          ((h.step a).mask 2) ho
      have hb : oddSign a 1 = 1 := by revert ha; fin_cases a <;> decide
      exact (mellin_two (h []) hd).trans
        (rising out (mellin_first_gain_pos (h []) hd a hb).le red)

theorem OrbitCofactor.mellin (h : OrbitCofactor r) (hd : 2 ≤ d)
    (out : OrbitCofactor (opMellin r d)) : NonCollapseRecord (opMellin r d) 2 :=
  ⟨out, fun w => mellin_floor hd w h out⟩


/-- A single formal move with the insertion degree restriction. -/
inductive RecordMove : MonodromyRecord → MonodromyRecord → Prop
  | perm (u π) : RecordMove u (opPerm u π)
  | mask (u m) : RecordMove u (opMaskF u m)
  | conf (u a) : RecordMove u (step u a)
  | ordinary (u d) (hd : 2 ≤ d) : RecordMove u (opOrdinary u d)
  | mellin (u d) (hd : 2 ≤ d) : RecordMove u (opMellin u d)

/-- The common domain of the formal operations. This asks for physical block data,
without a rank bound. For a given geometric word one only needs the individual
orbit hypotheses in the preceding lemmas. -/
def PhysicalDomain (u : MonodromyRecord) : Prop :=
  ∀ v, Relation.ReflTransGen RecordMove u v → Cofactor v

theorem PhysicalDomain.next {v : MonodromyRecord} (h : PhysicalDomain r)
    (s : RecordMove r v) : PhysicalDomain v := fun _ p => h _ (.head s p)

theorem PhysicalDomain.orbit (h : PhysicalDomain r) : OrbitCofactor r := by
  intro w
  induction w generalizing r with
  | nil => exact h _ .refl
  | cons a w ih => exact ih (h.next (.conf r a))

/-- Exclude the pure-defect orbit on the common physical domain. -/
structure NonExceptional (u : MonodromyRecord) (n : ℤ := 1) : Prop where
  domain : PhysicalDomain u
  safe : NonCollapseRecord u n

theorem NonExceptional.positive (h : NonExceptional r n) (i : Fin 3) :
    n ≤ rk r i ∧ 1 ≤ r.eval extra :=
  ⟨h.safe.rank i, (h.domain _ .refl).2.2.1⟩

theorem NonExceptional.weaken (h : NonExceptional r 2) : NonExceptional r 1 :=
  ⟨h.domain, h.safe.orbit, fun w => le_trans (by decide : (1 : ℤ) ≤ 2) (h.safe.lower w)⟩

theorem NonExceptional.perm (h : NonExceptional r n) (π : Equiv.Perm (Fin 3)) :
    NonExceptional (opPerm r π) n := ⟨h.domain.next (.perm r π), h.safe.perm π⟩

theorem NonExceptional.mask (h : NonExceptional r n) (m : Fin 4) :
    NonExceptional (opMaskF r m) n := ⟨h.domain.next (.mask r m), h.safe.mask m⟩

theorem NonExceptional.conference (h : NonExceptional r n) (a : Fin 4) :
    NonExceptional (step r a) n := ⟨h.domain.next (.conf r a), h.safe.conference a⟩

theorem NonExceptional.ordinary (h : NonExceptional r 1) (hd : 2 ≤ d) :
    NonExceptional (opOrdinary r d) 2 :=
  let p := h.domain.next (.ordinary r d hd)
  ⟨p, h.safe.ordinary hd p.orbit⟩

theorem NonExceptional.mellin (h : NonExceptional r 1) (hd : 2 ≤ d) :
    NonExceptional (opMellin r d) 2 :=
  let p := h.domain.next (.mellin r d hd)
  ⟨p, h.safe.orbit.mellin hd p.orbit⟩

theorem NonExceptional.det (h : NonExceptional r n) (l : DetLetter) :
    NonExceptional (applyDetLetter r l) n := by
  cases l with
  | mask b c => rw [applyDetLetter, opMask_eq_opMaskF]; exact h.mask _
  | perm π => exact h.perm π
  | confStep => exact h.conference 0

theorem NonExceptional.axes (h : NonExceptional r 1) {a b : ℕ} (hab : 0 < a + b) :
    NonExceptional (applyOpenLetter r (.mellin a b)) 2 := by
  rw [applyOpenLetter]
  dsimp only
  split
  · rw [opMask_eq_opMaskF, opMask_eq_opMaskF]
    have p : NonExceptional (if 0 < a then opMellin r (a + 1) else r) 1 := by
      split
      · exact (h.mellin (by omega)).weaken
      · exact h
    exact ((p.mask _).mellin (by omega)).mask _
  · rw [ite_eq_left (by omega)]
    exact h.mellin (by omega)

/-- The rank floor increases at the first insertion and persists through the final gap. -/
theorem NonExceptional.path (h : NonExceptional r 1) (w : OpenPath)
    (ho : ∀ d, OpenLetter.ordinary d ∈ w → 2 ≤ d)
    (hm : ∀ a b, OpenLetter.mellin a b ∈ w → 0 < a + b) :
    NonExceptional (applyOpenPath r w) 1 ∧
      (HasOpenInsertion w → NonExceptional (applyOpenPath r w) 2) := by
  suffices ∀ k : ℤ, (k = 1 ∨ k = 2) → NonExceptional r k →
      NonExceptional (applyOpenPath r w) k ∧
        (HasOpenInsertion w → NonExceptional (applyOpenPath r w) 2) from this 1 (.inl rfl) h
  clear h
  induction w generalizing r with
  | nil => exact fun _ _ p => ⟨p, by simp [HasOpenInsertion]⟩
  | cons l w ih =>
    intro k hk p
    have aux {u : MonodromyRecord} (q : NonExceptional u 2) :
        NonExceptional (applyOpenPath u w) k ∧
          (HasOpenInsertion (l :: w) → NonExceptional (applyOpenPath u w) 2) := by
      have t := (ih (r := u) (fun d hd => ho d (.tail _ hd))
        (fun a b hab => hm a b (.tail _ hab)) 2 (.inr rfl) q).1
      refine ⟨?_, fun _ => t⟩
      rcases hk with rfl | rfl <;> first | exact t.weaken | exact t
    have p1 : NonExceptional r 1 := by
      rcases hk with rfl | rfl <;> first | exact p | exact p.weaken
    cases l with
    | det x =>
      have t := ih (fun d hd => ho d (.tail _ hd)) (fun a b hab => hm a b (.tail _ hab))
        k hk (p.det x)
      simpa [applyOpenPath, applyOpenLetter, HasOpenInsertion, OpenLetter.isInsertion] using t
    | ordinary d => exact aux (p1.ordinary (ho d (.head _)))
    | mellin a b => exact aux (p1.axes (hm a b (.head _)))

theorem NonExceptional.admissible (h : NonExceptional r 1) {w : OpenPath}
    (hw : AdmissibleOpenPath w) : NonExceptional (applyOpenPath r w) 2 :=
  let deg := valid_degrees_of_admissibleFrom hw.2
  (h.path w deg.1 deg.2).2 hw.1


/-- Prefixes are read chronologically, including prefixes without insertions. -/
theorem NonExceptional.prefix (h : NonExceptional r 1) {x z : OpenPath}
    (hw : AdmissibleChronological (x ++ z)) :
    NonExceptional (applyOpenPath r x) 1 ∧
      (HasOpenInsertion x → NonExceptional (applyOpenPath r x) 2) := by
  have deg := valid_degrees_of_admissibleFrom hw.2
  exact h.path x (fun d hd => deg.1 d (List.mem_reverse.mpr (List.mem_append_left _ hd)))
    (fun a b hab => deg.2 a b (List.mem_reverse.mpr (List.mem_append_left _ hab)))

section Witnesses

open AlgebraicGeometry CategoryTheory WeilSheaf Matrix
open scoped ProEtale
open MellinModTwoEuler TameCurveBound NecklaceMC NecklaceLocalFourier
open NecklaceSealing NecklaceTwistedOrigin AppendixASheaf AppendixAGeomChain
open AppendixAColumnL2 AppendixAL2 AppendixAMellinStep Paley.FreeProb

local notation "baseIncl " k:max => puncturedAffineLineIncl k (LegendreSheaf.punctures k)
local notation "E" => PadicAlgCl 2

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] [Fact (ringChar K ≠ 2)]
  {ι : E →+* ℂ} {hq : Fintype.card K % 4 = 1} {S : Finset K} {P : Family K}

/-- Family membership supplies the physical domain for a deterministic gap. -/
theorem Family.orbit (p : P.mem r) : OrbitCofactor r := by
  intro w
  induction w generalizing r with
  | nil => exact (P.present p).cofactor
  | cons a w ih => exact ih (P.conference p a)

/-- A single presentation on a common punctured line. -/
structure Frame (S : Finset K) where
  F : WeilSheaf K 2 (puncturedAffineLine K S)
  u : MonodromyRecord
  data : SheafRecordData F u

variable {x y : Frame S}

def Frame.Masked (x y : Frame S) (m : Fin 4) : Prop :=
  ∃ t : SheafRecordData (twist x.data.marks x.F m) y.u,
    y.F = twist x.data.marks x.F m ∧ ∀ i, Matched x.data t i i (kleinFlip m i)

theorem Frame.Masked.record {m : Fin 4} (h : x.Masked y m) : y.u = opMaskF x.u m := by
  obtain ⟨t, _, hl⟩ := h
  exact mask_record x.data m t hl

/-- The permutation, twist or Fourier comparison uses the two displayed presentations. -/
inductive Frame.Det (x y : Frame S) : DetLetter → Prop
  | mask (b c) (h : x.Masked y (maskToFin4 b c)) : Det x y (.mask b c)
  | perm (π : Equiv.Perm (Fin 3))
      (e : (upperStar (baseIncl K)).obj ((directImage (puncturedAffineLineIncl K S)).obj y.F) ≅
        AppendixAS3.openPermSheaf π
          ((upperStar (baseIncl K)).obj ((directImage (puncturedAffineLineIncl K S)).obj x.F)))
      (hf : TameEuler x.F) (hg : TameEuler y.F)
      (hl : ∀ i, Matched x.data y.data i (permToLM π i) false) : Det x y (.perm π)
  | confStep (h : KatzLocal x.data y.data) : Det x y .confStep

theorem Frame.Det.record {l : DetLetter} (h : x.Det y l) : y.u = applyDetLetter x.u l := by
  cases h with
  | mask b c hm =>
    rw [applyDetLetter, opMask_eq_opMaskF]
    exact hm.record
  | perm π e hf hg hl => exact moving_perm_record x.data π y.data e hf hg hl
  | confStep hc => exact hc.record

/-- A zero index leaves the entire presentation unchanged. -/
def Frame.Axis (P : Family K) (ι : E →+* ℂ) (x y : Frame S) (k : ℕ) : Prop :=
  if 0 < k then GoodTwists ι x.F y.F k ∧ MellinComparison x.u y.u (k + 1) ∧ P.mem y.u
  else y = x

theorem Frame.Axis.active {k : ℕ} (h : Axis P ι x y k) (hk : 0 < k) :
    y.u = opMellin x.u (k + 1) ∧ P.Axis x.u k := by
  rw [Axis, ite_eq_left hk] at h
  exact ⟨mellin_record x.data y.data h.2.1,
    S, x.F, y.F, y.u, ι, x.data, y.data, h.1, h.2⟩

/-- The same intermediate frame feeds the second axis, including both chart changes. -/
def Frame.Operation (P : Family K) (ι : E →+* ℂ) (x y : Frame S) : OpenLetter → Prop
  | .det l => x.Det y l
  | .ordinary d =>
    ∃ k, d = k + 1 ∧ 0 < k ∧ y.F = ordinary x.data.marks k x.F ∧ P.mem y.u ∧
      ∀ i c n, y.u.eval (sample i c n) = x.u.eval (cgTest d (sample i c n))
  | .mellin a b =>
    0 < a + b ∧ ∃ t : Frame S, Axis P ι x t a ∧
      if 0 < b then ∃ v w : Frame S, t.Masked v 2 ∧ Axis P ι v w b ∧ w.Masked y 2
      else y = t

theorem Frame.Operation.spec {l : OpenLetter} (h : Operation P ι x y l) :
    y.u = applyOpenLetter x.u l ∧ P.Insert x.u l := by
  cases l <;> rw [Operation] at h
  case det l => exact ⟨h.record, trivial⟩
  case ordinary d =>
    obtain ⟨k, rfl, _, e, p, hc⟩ := h
    have t := y.data
    rw [e] at t
    exact ⟨ordinary_record x.data k t hc, k, S, x.F, x.data, y.u, rfl, t, p, hc⟩
  case mellin a b =>
    obtain ⟨_, t, ht, h₂⟩ := h
    have et : t.u = if 0 < a then opMellin x.u (a + 1) else x.u := by
      split
      · exact (ht.active ‹_›).1
      · rw [Axis, ite_eq_right ‹_›] at ht
        rw [ht]
    have ha := fun hp => (ht.active hp).2
    rw [applyOpenLetter, Family.Insert]
    dsimp only
    split
    next hb =>
      rw [ite_eq_left hb] at h₂
      obtain ⟨v, w, hv, hw, hy⟩ := h₂
      obtain ⟨ew, pw⟩ := hw.active hb
      rw [opMask_eq_opMaskF, opMask_eq_opMaskF, hy.record, ew, hv.record, et]
      rw [hv.record, et] at pw
      exact ⟨rfl, ha, fun _ => by rw [mellinIn, ite_eq_left hb]; exact pw⟩
    next hb =>
      rw [ite_eq_right hb] at h₂
      exact ⟨h₂ ▸ et, ha, fun hp => (hb hp).elim⟩

/-- The input vector is propagated exactly. Its discrepancy from this sheaf's trace
is measured in units of the inverse square root of the field size. -/
structure WitnessState (K : Type) [Field K] [Fintype K] [DecidableEq K]
    [Fact (ringChar K ≠ 2)] (ι : E →+* ℂ) (hq : Fintype.card K % 4 = 1) (S : Finset K)
    extends Frame S where
  safe : NonCollapseRecord u 1
  f : Kˣ → ℝ
  a : ℝ
  error : torusL2 (f - movingTrace ι F) ≤ a / Real.sqrt (Fintype.card K)

variable {s t v : WitnessState K ι hq S} {l : OpenLetter} {w : OpenPath}

/-- Both comparisons refer to the exact same endpoints. -/
structure WitnessStep (P : Family K) (s : WitnessState K ι hq S) (l : OpenLetter)
    (t : WitnessState K ι hq S) : Prop where
  geometry : Frame.Operation P ι s.toFrame t.toFrame l
  vector : t.f = evalOpenLetter K hq l *ᵥ s.f
  loss : ∃ e : ℝ, t.a = e + openLetterNormBound l * s.a ∧
    torusL2 (movingTrace ι t.F - evalOpenLetter K hq l *ᵥ movingTrace ι s.F) ≤
      e / Real.sqrt (Fintype.card K)

/-- Only the actual insertion outputs need family membership. In particular a witness
does not need a physicality hypothesis about hypothetical future insertions. -/
theorem Frame.Operation.safe (g : Operation P ι s.toFrame y l) : NonCollapseRecord y.u 1 := by
  rw [g.spec.1]
  have weak {u : MonodromyRecord} (h : NonCollapseRecord u 2) : NonCollapseRecord u 1 :=
    ⟨h.orbit, fun w => le_trans (by decide : (1 : ℤ) ≤ 2) (h.lower w)⟩
  cases l with
  | det l =>
    cases l with
    | mask b c =>
      rw [applyOpenLetter, applyDetLetter, opMask_eq_opMaskF]
      exact s.safe.mask _
    | perm π => exact s.safe.perm π
    | confStep => exact s.safe.conference 0
  | ordinary d =>
    have e := g.spec.1
    obtain ⟨k, rfl, hk, _, p, _⟩ := g
    rw [e] at p
    exact weak (s.safe.ordinary (by omega) (Family.orbit p))
  | mellin a b =>
    have ins := g.spec.2
    rw [Family.Insert] at ins
    have h : NonCollapseRecord (if 0 < a then opMellin s.u (a + 1) else s.u) 1 := by
      split
      · exact weak (s.safe.orbit.mellin (by omega) (Family.orbit (P.axis_mem (ins.1 ‹_›))))
      · exact s.safe
    rw [applyOpenLetter]
    dsimp only
    split
    next hb =>
      have p := P.axis_mem (ins.2 hb)
      rw [mellinIn, ite_eq_left hb] at p
      rw [opMask_eq_opMaskF, opMask_eq_opMaskF]
      exact weak (((h.mask 2).orbit.mellin (by omega) (Family.orbit p)).mask 2)
    exact h

/-- Given the local comparison, construct the next state, including its global error. -/
theorem WitnessStep.advance (g : Frame.Operation P ι s.toFrame y l) (e : ℝ)
    (he : torusL2 (movingTrace ι y.F - evalOpenLetter K hq l *ᵥ movingTrace ι s.F) ≤
      e / Real.sqrt (Fintype.card K)) :
    ∃ t : WitnessState K ι hq S, t.toFrame = y ∧ WitnessStep P s l t ∧
      t.a = e + openLetterNormBound l * s.a := by
  have hl := matOpNormLe_evalOpenPath_uncond hq [l]
  simp only [evalOpenPath, Matrix.mul_one, openPathNormBound, List.map_singleton,
    List.prod_singleton] at hl
  refine ⟨⟨y, g.safe, evalOpenLetter K hq l *ᵥ s.f, e + openLetterNormBound l * s.a, ?_⟩,
    rfl, ⟨g, rfl, e, rfl, he⟩, rfl⟩
  rw [torusL2_sub_comm, add_div, mul_div_assoc]
  have hs := s.error
  rw [torusL2_sub_comm] at hs
  exact (torusL2_step_sub_le hl (movingTrace ι s.F) (movingTrace ι y.F) s.f).trans
    (add_le_add he (mul_le_mul_of_nonneg_left hs (openLetterNormBound_nonneg l)))

/-- Written order. The intermediate state is shared by the two constructors. -/
inductive WitnessRun (P : Family K) (s : WitnessState K ι hq S) :
    OpenPath → WitnessState K ι hq S → Prop
  | nil : WitnessRun P s [] s
  | cons {l : OpenLetter} {w : OpenPath} {t v : WitnessState K ι hq S} :
      WitnessRun P s w t → WitnessStep P t l v → WitnessRun P s (l :: w) v

theorem WitnessRun.record (h : WitnessRun P s w t) : t.u = applyOpenPath s.u w.reverse := by
  induction h with
  | nil => rfl
  | cons _ g ih =>
    rw [List.reverse_cons, applyOpenPath_append, ← ih]
    exact g.geometry.spec.1

theorem WitnessRun.trace (h : WitnessRun P s w t) :
    TraceRun K ι hq s.u (movingTrace ι s.F) s.a w (movingTrace ι t.F) t.a := by
  induction h with
  | nil => exact .nil
  | @cons l w t v p g ih =>
    obtain ⟨e, ea, he⟩ := g.loss
    rw [ea]
    exact .cons l v.F (by rw [← (p.cons g).record]; exact v.data) ih he

theorem WitnessRun.lifts (h : WitnessRun P s w t) : Lifts P s.u w.reverse := by
  induction h with
  | nil => intro x z l e; simp at e
  | @cons l w t v p g ih =>
    intro x z a e hx ready
    rw [List.reverse_cons] at e
    induction z using List.reverseRecOn with
    | nil =>
      have ex := List.append_inj_left' e (by simp)
      subst x
      have el := List.append_cancel_left e
      simp only [List.cons.injEq, and_true] at el
      subst a
      rw [← p.record]
      exact g.geometry.spec.2
    | append_singleton z b _ =>
      rw [← List.cons_append, ← List.append_assoc] at e
      exact ih x z a (List.append_inj_left' e (by simp)) hx ready


theorem WitnessRun.append {u : OpenPath} (past : WitnessRun P s w t)
    (future : WitnessRun P t u v) : WitnessRun P s (u ++ w) v := by
  induction future with
  | nil => exact past
  | cons _ g ih => exact ih.cons g

/-- Only ask for the next geometric comparison on a state reached along this word. -/
theorem WitnessRun.of_local
    (localStep : ∀ (pre tail : OpenPath) (l : OpenLetter), w = pre ++ l :: tail →
      ∀ t, WitnessRun P s tail t → ∃ (y : Frame S) (e : ℝ),
        Frame.Operation P ι t.toFrame y l ∧
        torusL2 (movingTrace ι y.F - evalOpenLetter K hq l *ᵥ movingTrace ι t.F) ≤
          e / Real.sqrt (Fintype.card K)) :
    ∃ t, WitnessRun P s w t := by
  induction w with
  | nil => exact ⟨s, .nil⟩
  | cons l w ih =>
    obtain ⟨t, p⟩ := ih fun pre tail a e => localStep (l :: pre) tail a (by rw [e]; rfl)
    obtain ⟨y, e, g, he⟩ := localStep [] w l rfl t p
    obtain ⟨v, _, hv, _⟩ := WitnessStep.advance g e he
    exact ⟨v, p.cons hv⟩

/-- Endpoint obligations for one good column. All size and purity assumptions refer to
the very sheaves used in the run. -/
structure WitnessColumn (ι : E →+* ℂ) (hq : Fintype.card K % 4 = 1)
    (w : OpenPath) (R : ℝ) (v : Kˣ → ℝ) where
  S : Finset K
  P : Family K
  start : WitnessState K ι hq S
  finish : WitnessState K ι hq S
  run : WitnessRun P start w finish
  prepared : AppendixAPreparation.FullyPrepared start.u w.reverse
  member : P.mem start.u
  input : start.f = v
  initial : start.F.IsGeometricallyIrreducible
  criterion : (¬ MixedSwitch start.u w.reverse) → finish.F.IsGeometricallyIrreducible
  pureF : start.F.IsPunctuallyPureOfWeight ι 0
  pureG : finish.F.IsPunctuallyPureOfWeight ι 0
  dual : defect (finish.F.dual finish.data.lisse) = defect finish.F
  product : TameEuler (start.F.tensorObj finish.F start.data.lisse)
  productDual : TameEuler (start.F.tensorObj (finish.F.dual finish.data.lisse) start.data.lisse)
  size : ((S.card - 1 : ℕ) : ℝ) * (genericRank start.F * (genericRank finish.F : ℝ)) ≤ R
  first : start.a ≤ R
  last : finish.a ≤ R

theorem WitnessColumn.column {R : ℝ} {f : Kˣ → ℝ} (c : WitnessColumn ι hq w R f) :
    Column ι c.start.u w.reverse c.start.F c.finish.F := by
  refine ⟨c.start.data, ?_, c.initial, ?_, c.criterion, c.pureF, c.pureG,
    c.dual, c.product, c.productDual⟩
  · rw [← c.run.record]
    exact c.finish.data
  · rw [← c.start.data.extra_eq]
    exact (c.start.safe.orbit []).2.2.1

/-- Assemble the existing uniform interface without selecting any new presentation. -/
def columnsOfWitnesses (ι : E →+* ℂ) (hq : Fintype.card K % 4 = 1) (w : OpenPath)
    (R : ℝ) (Q : Matrix Kˣ Kˣ ℝ) (gram : GramDefect Q R) (bad : Finset Kˣ)
    (few : (bad.card : ℝ) ≤ R)
    (c : ∀ y ∉ bad, WitnessColumn ι hq w R (prepCol Q y)) : Columns K hq w R where
  Q := Q
  gram := gram
  bad := bad
  few := few
  ι := ι
  f y := if h : y ∉ bad then movingTrace ι (c y h).start.F else 0
  g y := if h : y ∉ bad then movingTrace ι (c y h).finish.F else 0
  model := by
    intro y hy
    rw [dite_eq_left hy, dite_eq_left hy]
    let a := c y hy
    refine ⟨a.P, a.start.u, a.S, a.start.F, a.finish.F, a.prepared, a.member,
      a.run.lifts, a.column, rfl, rfl, a.size, a.start.a, a.finish.a, a.first, a.last,
      ?_, a.run.trace⟩
    have he := a.start.error
    rw [a.input] at he
    exact he

end Witnesses

end Paley.Arithmetic.AppendixAWeil
