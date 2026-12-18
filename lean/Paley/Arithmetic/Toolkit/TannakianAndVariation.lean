/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.Toolkit.GeometricRealization
import all Paley.Arithmetic.Toolkit.GeometricRealization
public import Paley.Arithmetic.Toolkit.ExceptionalKummerInvariant
public import Paley.Arithmetic.Toolkit.TameEulerCurve
public import Paley.Arithmetic.Toolkit.MiddleConvInvolution
public import Paley.Arithmetic.Toolkit.SL2IrredUniqueness
public import Paley.Arithmetic.Toolkit.GoursatKolchinRibet
import all Paley.Arithmetic.Toolkit.MultiStepDilatedChains
import all Paley.Arithmetic.Toolkit.DilatedLegendreChains
import all Paley.Arithmetic.Toolkit.TameFourierLisseness
import all Paley.Arithmetic.Toolkit.SheafPairingAndChains
import all Paley.Arithmetic.Toolkit.MovingBettiControl
import all Paley.Arithmetic.Toolkit.WeilSheafMonodromyRecord
import all Paley.Arithmetic.NecklaceKatzInertia
import all Paley.Arithmetic.NecklaceKatzSealing
import all Paley.Arithmetic.NecklaceMiddleConvStep
import all Paley.Arithmetic.MellinModTwoEuler
import all Paley.Arithmetic.MonodromyDescent
import all Paley.Arithmetic.LocalMonodromyCones

/-!
# Simultaneous variation and comparison on a punctured line

The defect and two quadratic sectors suffice to detect the preparation tests.
The Jacobi directions are grouped by chart and sign, in order of increasing length.
The seed has three finite roots, and the positive rank floor persists under perturbation.

The comparison theorems separate geometric monodromy from the scalar normalization
of Frobenius. For an ordinary letter the normalization removes the entire trace error.
The pairing uses a reduction of quadratic trace sums on the initial column and a
regular expansion on the terminal column.

The last implications are conditional. UniformComparisons still requires a bounded
preparation and local sheaf comparisons, including the inertia and factor comparisons.
No realization of the whole path or terminal simplicity is assumed.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

noncomputable section

namespace Paley.Arithmetic.AppendixAWeil

open MonodromyRecord StabilizerStripping AppendixACofactor AppendixAAdmissible
open AppendixAUnified AppendixAPreparation

namespace QuadraticVariation

/-- A mask variation can only see the two quadratic sectors. -/
def Invisible (y : Test) : Prop :=
  balancedTest y .defect = 0 ∧
    ∀ i c n, c ≠ 2 → balancedTest y (.block i c n) = 0

private def Extends (d : ℕ) (y z : Test) : Prop :=
  z .defect = d * y .defect ∧
    ∀ i c n, c ≠ 2 → z (.block i c n) = d * y (.block i c n)

variable {y z : Test} {d b : ℕ}

private theorem Extends.invisible (h : Extends d y z) (hd : 1 ≤ d)
    (hz : ∀ r, Balanced r → r.eval z = 0) : Invisible y := by
  have hh (x : Atom) (hx : z x = d * y x) : balancedTest y x = 0 := by
    apply mul_left_cancel₀ (show (d : ℤ) ≠ 0 by omega)
    rw [mul_zero]
    have he : balancedTest z x = 0 :=
      (eval_balancedTest (unit x) z).trans (hz _ (balanced_balanceRecord _))
    unfold balancedTest at *
    rw [hx, h.2 1 0 0 (by decide), h.2 2 0 0 (by decide)] at he
    linear_combination he
  exact ⟨hh _ h.1, fun i c n hc => hh _ (h.2 i c n hc)⟩

private theorem Invisible.full (h : Invisible y) (he : Extends d y z)
    (h2 : ∀ i n, z (.block i 2 n) = ((n : ℤ) + 1) * d * y (.block i 1 0)) :
    ∀ r, Balanced r → r.eval z = 0 := by
  have e (x : Atom) (hx : z x = d * y x) (hy : balancedTest y x = 0) :
      balancedTest z x = 0 := by
    unfold balancedTest at *
    rw [hx, he.2 1 0 0 (by decide), he.2 2 0 0 (by decide)]
    linear_combination (d : ℤ) * hy
  have eq : balancedTest z = fun _ => 0 := by
    funext x
    cases x with
    | defect => exact e _ he.1 h.1
    | block i c n =>
      by_cases hc : c = 2
      · subst c
        have hy := h.2 i 1 0 (by decide)
        unfold balancedTest at *
        rw [h2, he.2 1 0 0 (by decide), he.2 2 0 0 (by decide)]
        fin_cases i <;> simp [rankTest] at hy ⊢ <;>
          linear_combination ((n : ℤ) + 1) * d * hy
      exact e _ (he.2 i c n hc) (h.2 i c n hc)
  intro r hr
  rw [← eval_balancedTest_of_balanced hr, eq]
  simpa using r.linear extra extra 0 0

private def fill (d : ℕ) (y : Test) (a : Fin 3 → ℤ) : Test
  | .defect => d * y .defect
  | .block i c n => if c = 2 then ((n : ℤ) + 1) * a i else d * y (.block i c n)

private theorem extends_fill (d : ℕ) (y : Test) (a : Fin 3 → ℤ) :
    Extends d y (fill d y a) :=
  ⟨rfl, fun _ _ _ hc => ite_eq_right hc⟩

private theorem tail_fill (hy : Tail b y) (d : ℕ) (a : Fin 3 → ℤ) :
    Tail b (fill d y a) := by
  intro i c n hn
  have ht := hy i c n hn
  by_cases hc : c = 2
  · simp [Flat, fill, hc]
    ring
  simp only [Flat, fill, ite_eq_right hc, ← mul_sub] at ht ⊢
  rw [ht]

private theorem Extends.tensor (h : Extends d y z) (i c : Fin 3) (hc : c ≠ 2)
    (k e o : ℕ) : (tensor i c k e o).eval z = d * (tensor i c k e o).eval y := by
  simp only [MonodromyRecord.eval_unit, Paley.Arithmetic.tensor, series_eval, Finset.mul_sum,
    h.2 i c _ hc]

private theorem tensor_fill (i : Fin 3) (k d : ℕ) (y : Test) (a : Fin 3 → ℤ) :
    (tensor i 2 k d 0).eval (fill d y a) = k * (d : ℤ) * a i := by
  have e := tensor_rank_self i 2 k d 0
  simp only [Nat.cast_zero, zero_mul, add_zero] at e
  rw [← e, tensor, series_eval, series_eval, Finset.sum_mul]
  simp [fill, rankTest]

private theorem flip_ne {c : Fin 3} (hc : c ≠ 2) : flipSector c ≠ 2 := by
  fin_cases c <;> first | decide | contradiction

private theorem invisible_ordinary (hd : 1 ≤ d) (hy : Tail b y)
    (h : Invisible (ordinaryPullback d y)) : Invisible y := by
  let a := fun i => ordinaryPullback d y (.block i 1 0)
  have he := extends_fill d y a
  apply he.invisible hd
  apply (ordinaryPullback_eq_zero_on_balanced_iff hd (tail_fill hy d a)).mp
  apply h.full (z := ordinaryPullback d (fill d y a)) (d := d)
  · constructor
    · simp only [ordinaryPullback, ordinaryRay, eval_scale, eval_unit, he.1]
    intro i c n hc
    apply he.tensor
    split
    · exact flip_ne hc
    exact hc
  intro i n
  rw [ordinaryPullback, ordinaryRay, show (if i = 2 ∧ d % 2 = 0 then flipSector 2 else 2)
    = 2 by split <;> rfl, tensor_fill, Nat.cast_add, Nat.cast_one]

private theorem Extends.progression (h : Extends d y z) (w : ℤ) :
    (progression d w).eval z = d * (progression d w).eval y := by
  rw [Paley.Arithmetic.progression, series_eval, series_eval, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  have e (i : Fin 3) (n : ℕ) : (shorten i 0 n).eval z = d * (shorten i 0 n).eval y := by
    cases n
    · simp [shorten]
    exact h.2 _ _ _ (by decide)
  unfold weightBlock
  split <;> apply e

private theorem Extends.mellin (h : Extends d y z) :
    Extends d (mellinPullback d y) (mellinPullback d z) := by
  have he (x : Atom) (hl : (mellinLocal d x).eval z = d * (mellinLocal d x).eval y) :
      mellinPullback d z x = d * mellinPullback d y x := by
    simp only [mellinPullback, mellinRay, rawMellin, eval_add, eval_scale, eval_unit, hl,
      h.progression, h.2 1 0 0 (by decide)]
    ring
  constructor
  · apply he
    simp only [mellinLocal, eval_scale, eval_unit, h.1]
  intro i c n hc
  apply he
  rw [mellinLocal]
  split
  · apply h.tensor
    split
    · exact flip_ne hc
    exact hc
  split
  · apply h.progression
  simp only [eval_scale, eval_unit, h.2 i c n hc]

private theorem invisible_mellin (hd : 1 ≤ d) (hy : Tail b y)
    (h : Invisible (mellinPullback d y)) : Invisible y := by
  let a := fun i : Fin 3 => if i = 1 then mellinPullback d y (.block 1 1 0) +
    d * y (.block 1 0 0) else d * y (.block i 1 0)
  have he := extends_fill d y a
  apply he.invisible hd
  apply (mellinPullback_eq_zero_on_balanced_iff hd (tail_fill hy d a)).mp
  apply h.full he.mellin
  intro i n
  by_cases hi : i = 1
  · subst i
    have eq : mellinPullback d (fill d y a) (.block 1 2 n) =
        (tensor 1 2 (n + 1) d 0).eval (fill d y a) -
          ((n : ℤ) + 1) * d * (fill d y a) (.block 1 0 0) := by
      simp [mellinPullback, mellinRay, rawMellin, rk, mellinLocal, parabolic, rankTest,
        evenSign, extra, heads, flipSector, tensor_rank_ne, tensor_rank_self]
      ring
    rw [eq, tensor_fill, he.2 1 0 0 (by decide)]
    simp only [a, ite_true, Nat.cast_add, Nat.cast_one]
    ring
  simp only [mellinPullback, mellinRay, rawMellin, mellinLocal, hi, ↓reduceIte,
    rk, eval_add, eval_unit, eval_scale, he.2 1 0 0 (by decide), he.progression]
  fin_cases i <;> first | contradiction |
    (simp [parabolic, rankTest, extra, heads, evenSign, fill, a]; ring)

private theorem Extends.det (h : Extends 1 y z) (l : DetLetter) :
    Extends 1 (pullbackDetLetter y l) (pullbackDetLetter z l) := by
  cases l with
  | perm π => exact ⟨h.1, fun _ _ _ hc => h.2 _ _ _ hc⟩
  | mask p q =>
    refine ⟨h.1, fun i c n hc => ?_⟩
    change z (.block _ _ n) = 1 * y (.block _ _ n)
    rw [← Nat.cast_one (R := ℤ)]
    apply h.2
    split_ifs <;> first | exact flip_ne hc | exact hc
  | confStep =>
    have hm (i c : Fin 3) (n : ℕ) (hc : c ≠ 2) :
        (move (oddSign 0) (.block i c n)).eval z =
          (move (oddSign 0) (.block i c n)).eval y := by
      have he (k) := h.2 i _ k (flip_ne hc)
      simp only [move, hc, ↓reduceIte]
      split <;> cases n <;> simp [shorten, he]
    have he (i : Fin 3) := h.2 i (oddSign 0 i) 0 (by unfold oddSign; split <;> decide)
    constructor
    · simp [pullbackDetLetter, conferenceStepPullback, conferenceRay, move, h.1, he]
    intro i c n hc
    simp [pullbackDetLetter, conferenceStepPullback, conferenceRay, hm _ _ _ hc, he]

private theorem undo (r : MonodromyRecord) (l : DetLetter) :
    applyDetLetter (applyDetLetter r l.adj) l = r := by
  cases l with
  | mask p q =>
    simp only [DetLetter.adj, applyDetLetter, opMask_eq_opMaskF, opMaskF_involutive]
  | perm π => exact opPerm_inv_cancel r π
  | confStep => exact conferenceStep_involutive r 0

private theorem invisible_det (l : DetLetter) (h : Invisible (pullbackDetLetter y l)) :
    Invisible y := by
  let t := pullbackDetLetter y l
  let a := fun i => t (.block i 1 0)
  have he := extends_fill 1 t a
  have hz := h.full he (by intro i n; simp [fill, a, t])
  have eq : pullbackDetLetter t l.adj = y := by
    funext x
    change (unit x).eval (pullbackOpenLetter (pullbackOpenLetter y (.det l)) (.det l.adj)) = _
    rw [eval_pullbackOpenLetter, eval_pullbackOpenLetter, applyOpenLetter, applyOpenLetter, undo]
    rfl
  have hh := he.det l.adj
  rw [eq] at hh
  apply hh.invisible le_rfl
  intro r hr
  rw [show pullbackDetLetter (fill 1 t a) l.adj =
    pullbackOpenLetter (fill 1 t a) (.det l.adj) from rfl, eval_pullbackOpenLetter]
  exact hz _ (balanced_applyOpenLetter hr _)

private theorem invisible_second (k : ℕ) (hy : Tail b y)
    (h : Invisible (maskPullback true false
      (mellinPullback (k + 1) (maskPullback true false y)))) : Invisible y :=
  invisible_det (.mask true false) (invisible_mellin (Nat.succ_pos k)
    (tail_orientPullback hy 1 false true) (invisible_det (.mask true false) h))

theorem invisible_path {w : OpenPath} (hw : ValidDegrees w) (hy : Tail b y)
    (h : Invisible (pullbackOpenPath w y)) : Invisible y := by
  induction w with
  | nil => exact h
  | cons l w ih =>
    apply ih (hw.of_sublist (List.sublist_cons_self _ _))
    have ht := tail_pullbackOpenPath hy w
    rw [pullbackOpenPath] at h
    cases l with
    | det l => exact invisible_det l h
    | ordinary d =>
      exact invisible_ordinary (le_trans (by decide : 1 ≤ 2) (hw.1 d List.mem_cons_self)) ht h
    | mellin a k =>
      simp only [pullbackOpenLetter] at h
      by_cases ha : 0 < a <;> by_cases hk : 0 < k <;> simp only [ha, hk, ↓reduceIte] at h
      · exact invisible_second k ht (invisible_mellin (Nat.succ_pos a)
          (tail_orientPullback (tail_mellinPullback (tail_orientPullback ht 1 false true)
            (k + 1)) 1 false true) h)
      · exact invisible_mellin (Nat.succ_pos a) ht h
      · exact invisible_second k ht h
      exact h

theorem visible_tests {w : OpenPath} (hw : ValidDegrees w)
    (hy : y ∈ preparationTests w) :
    ¬ Invisible y ∧ Tail (2 + 2 * wordComplexity w) y := by
  rcases List.mem_append.mp hy with hy | hy
  · obtain ⟨j, _, hj⟩ := List.mem_flatMap.mp hy
    have hn := wordComplexity_take_add_drop_le w j
    simp only [twoTwoTests, List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl
    · refine ⟨fun h => ?_, (tail_pullbackOpenPath tail_centralTrivialSingleton _).mono (by omega)⟩
      have he := (invisible_path (hw.take j) tail_centralTrivialSingleton h).2 0 0 0 (by decide)
      exact (by decide : balancedTest centralTrivialSingleton (.block 0 0 0) ≠ 0) he
    refine ⟨fun h => ?_, (tail_pullbackOpenPath tail_mellinRay_two_r2DivAtomTest _).mono
      (by omega)⟩
    have he := (invisible_path (hw.take j) tail_mellinRay_two_r2DivAtomTest h).1
    simp [balancedTest, rankTest, mellinRay_two_defect_r2DivAtomTest] at he
  obtain ⟨j, _, hj⟩ := List.mem_flatMap.mp hy
  unfold firstGainTestsAt at hj
  split at hj
  · rename_i d hd
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hj
    have hm := hw.1 d (List.mem_of_getElem? hd)
    have ht := tail_ordinaryPullback (tail_parabolic (b := 0) (oddSign a)) d
    refine ⟨fun h => ?_, (tail_pullbackOpenPath ht _).mono ?_⟩
    · have he := (invisible_ordinary (by omega : 1 ≤ d) (tail_parabolic (b := 0) _)
        (invisible_path (hw.take j) ht h)).1
      exact (by simp [balancedTest, rankTest, parabolic, extra, heads] :
        balancedTest (parabolic (oddSign a)) .defect ≠ 0) he
    have he := wordComplexity_append (w.take j) (w.drop j)
    rw [List.take_append_drop, List.drop_eq_getElem_cons (by
      by_contra! hh
      rw [List.getElem?_eq_none hh] at hd
      contradiction), wordComplexity_cons, (List.getElem?_eq_some_iff.mp hd).choose_spec,
      OpenLetter.complexity] at he
    omega
  cases hj

def act (g : List DetLetter) (r : MonodromyRecord) : MonodromyRecord :=
  applyOpenPath r (g.map .det)

theorem act_append (g h : List DetLetter) (r : MonodromyRecord) :
    act (g ++ h) r = act h (act g r) := by
  rw [act, List.map_append, applyOpenPath_append]
  rfl

theorem act_inverse (g : List DetLetter) (r : MonodromyRecord) :
    act g (act (detPathAdj g) r) = r := by
  induction g generalizing r with
  | nil => rfl
  | cons l g ih =>
    rw [detPathAdj_cons, act_append]
    change act g (applyDetLetter (applyDetLetter _ l.adj) l) = _
    rw [undo, ih]

/-- A conjugate of a fresh mask. The floor only totalizes the formula on signed inputs. -/
def direction (g : List DetLetter) : MaskDirection where
  ray := act g (unit .defect)
  rankBefore r := max 1 (rk (act (detPathAdj g) r) 0).toNat
  positive _ := Nat.zero_lt_one.trans_le (le_max_left _ _)

def jacobi : ℕ → List DetLetter
  | 0 => []
  | n + 1 => jacobi n ++ [.mask true false, .confStep]

private def pair (n : ℕ) : MonodromyRecord :=
  unit .defect + unit (.block 0 0 n) + (↑n + 1 : ℤ) • unit (.block 1 0 0) +
    unit (.block 2 1 n)

theorem jacobi_pos (n : ℕ) (y : Test) :
    (act (jacobi (n + 1)) (unit .defect)).eval y =
      y .defect + y (.block 0 0 n) + (↑n + 1) * y (.block 1 0 0) + y (.block 2 1 n) := by
  suffices act (jacobi (n + 1)) (unit .defect) = pair n by rw [this]; rfl
  induction n with
  | zero =>
    ext z
    change (conferenceRay 0 .defect).eval z = _
    simp [pair, conferenceRay, move, parabolic, rankTest, extra, heads, oddSign]
  | succ n ih =>
    rw [jacobi, act_append, ih]
    ext z
    change (step (opMask (pair n) true false) 0).eval z = _
    simp [pair, opMask, orient, opTransport, MonodromyRecord.bind, step, opConference,
      conferenceRay, move, shorten, exchange, parabolic, rankTest, extra, heads, oddSign,
      flipSector]
    ring

def rotate (i : Fin 3) : Equiv.Perm (Fin 3) :=
  lmToRef.symm.trans ((Equiv.swap 0 i).trans lmToRef)

private theorem rotate_zero (i : Fin 3) : permToLM (rotate i) 0 = i := by
  simp [rotate, permToLM]

def suffix (i : Fin 3) (m : Fin 4) (t : Bool) : List DetLetter :=
  [.perm (rotate i), .mask (maskBits m).1 (maskBits m).2] ++
    if t then [.confStep] else []

/-- The powers run in increasing order inside each of 24 groups. -/
def directions (b : ℕ) : List MaskDirection :=
  [direction []] ++ [false, true].flatMap fun t =>
    (List.finRange 3).flatMap fun i => (List.finRange 4).flatMap fun m =>
      (List.range (b + 2)).map fun n => direction (jacobi (n + 1) ++ suffix i m t)

private theorem mem_directions {n b : ℕ} (hn : n ≤ b + 1) (t : Bool) (i : Fin 3) (m : Fin 4) :
    direction (jacobi (n + 1) ++ suffix i m t) ∈ directions b := by
  refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨t, by cases t <;> simp, ?_⟩)
  exact List.mem_flatMap.mpr ⟨i, List.mem_finRange _, List.mem_flatMap.mpr
    ⟨m, List.mem_finRange _, List.mem_map.mpr ⟨n, List.mem_range.mpr (by omega), rfl⟩⟩⟩

private theorem signs (i j k : Fin 3) (hj : j ≠ i) (hk : k ≠ i)
    (a b : ℤ) (v w : Fin 4 → ℤ)
    (hv : ∀ m l, maskFlip m j = maskFlip l j → v m = v l)
    (hw : ∀ m l, maskFlip m k = maskFlip l k → w m = w l)
    (h : ∀ m, (if maskFlip m i then b else a) + v m + w m = 0) :
    a = b := by
  have e (s : Fin 3) (hs : s ≠ i) (f : Fin 4 → ℤ)
      (hf : ∀ m l, maskFlip m s = maskFlip l s → f m = f l) :
      ∑ m : Fin 4, (if maskFlip m i then -f m else f m) = 0 := by
    fin_cases i <;> fin_cases s <;> first | contradiction |
      (rw [Fin.sum_univ_four]; norm_num [maskFlip, maskBits]
       first | linarith [hf 0 1 (by decide), hf 2 3 (by decide)]
             | linarith [hf 0 2 (by decide), hf 1 3 (by decide)]
             | linarith [hf 0 3 (by decide), hf 1 2 (by decide)])
  have ep := e j hj v hv
  have eq := e k hk w hw
  rw [Fin.sum_univ_four] at ep eq
  have h₀ := h 0
  have h₁ := h 1
  have h₂ := h 2
  have h₃ := h 3
  fin_cases i <;> norm_num [maskFlip, maskBits] at ep eq h₀ h₁ h₂ h₃ <;> omega

private theorem isolate (y : Test) (n : ℕ) (i : Fin 3)
    (h : ∀ m, (direction (jacobi (n + 1) ++ suffix i m false)).ray.eval y = 0) :
    y (.block i 0 n) = y (.block i 1 n) := by
  let p := permToLM (rotate i)
  have e : p 0 = i := rotate_zero i
  have ne (j : Fin 3) (hj : j ≠ 0) : p j ≠ i :=
    fun he => hj (p.injective (he.trans e.symm))
  let f (j c : Fin 3) (k : ℕ) (m : Fin 4) := y (maskAtom m (.block (p j) c k))
  apply signs i (p 1) (p 2) (ne _ (by decide)) (ne _ (by decide)) _ _
    (fun m => y .defect + ((n : ℤ) + 1) * f 1 0 0 m) (f 2 1 n)
  · intro m l hm
    simp only [f, maskAtom_block, hm]
  · intro m l hm
    simp only [f, maskAtom_block, hm]
  intro m
  have he := h m
  change (act _ (unit .defect)).eval y = 0 at he
  rw [act_append] at he
  change (opMaskF (opPerm _ (rotate i)) m).eval y = 0 at he
  rw [eval_opMaskF, ← eval_permPullback, jacobi_pos] at he
  change y .defect + f 0 0 n m + ((n : ℤ) + 1) * f 1 0 0 m + f 2 1 n m = 0 at he
  have hx : f 0 0 n m = if maskFlip m i then y (.block i 1 n) else y (.block i 0 n) := by
    simp only [f, maskAtom_block, e]
    split <;> rfl
  rw [← hx]
  linarith

private theorem extend_signs {b : ℕ} {y : Test} (ht : Tail b y)
    (h : ∀ i n, n ≤ b + 1 → y (.block i 0 n) = y (.block i 1 n)) (i : Fin 3) (n : ℕ) :
    y (.block i 0 n) = y (.block i 1 n) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n ≤ b + 1
    · exact h i n hn
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
    have h₀ := ht i 0 k (by omega)
    have h₁ := ht i 1 k (by omega)
    simp only [Flat] at h₀ h₁
    rw [ih k (by omega), ih (k + 1) (by omega)] at h₀
    omega

private theorem recurrence {y : Test} (hs : ∀ i n, y (.block i 0 n) = y (.block i 1 n))
    (ht : ∀ i n, conferenceStepPullback 0 y (.block i 0 n) =
      conferenceStepPullback 0 y (.block i 1 n))
    (he : y (.block 0 0 0) + y (.block 1 0 0) + y (.block 2 0 0) = 0)
    (i : Fin 3) (n : ℕ) : y (.block i 0 n) = ((n : ℤ) + 1) * y (.block i 0 0) := by
  have eq (k : ℕ) : y (.block i 0 (k + 1)) =
      (shorten i 0 k).eval y + 2 * y (.block i 0 0) := by
    have e := ht i k
    have hs' : (shorten i 1 k).eval y = (shorten i 0 k).eval y := by
      cases k
      · rfl
      exact (hs i _).symm
    fin_cases i <;>
      simp [conferenceStepPullback, conferenceRay, move, flipSector, oddSign, parabolic,
        rankTest, extra, heads, ← hs] at hs' e ⊢ <;> linarith
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simp
    | succ n =>
      rw [eq]
      cases n with
      | zero => simp [shorten]
      | succ k =>
        rw [shorten, eval_unit, ih k (by omega)]
        push_cast
        ring

theorem detects_tail {b : ℕ} {y : Test} (ht : Tail b y) (hv : ¬ Invisible y) :
    ∃ g ∈ directions (b + 1), g.ray.eval y ≠ 0 := by
  by_contra! hall
  have hd : y .defect = 0 := hall (direction []) (by simp [directions])
  have hs := extend_signs ht (fun i n hn => isolate y n i
    fun m => hall _ (mem_directions (by omega) false i m))
  have ht' := extend_signs (ht.conference 0) (fun i n hn => isolate
    (conferenceStepPullback 0 y) n i fun m => by
      have he := hall _ (mem_directions hn true i m)
      change (act _ (unit .defect)).eval y = 0 at he
      rw [act_append] at he
      rw [direction, act_append]
      exact he)
  have he : y (.block 0 0 0) + y (.block 1 0 0) + y (.block 2 0 0) = 0 := by
    have hx := hall _ (mem_directions (n := 0) (by omega) false 0 0)
    change (act _ (unit .defect)).eval y = 0 at hx
    rw [act_append] at hx
    change (opMaskF (opPerm _ (rotate 0)) 0).eval y = 0 at hx
    have h0 : rotate 0 = 1 := by ext; simp [rotate]
    rw [opMaskF_zero, h0, AppendixAPermTransport.opPerm_one, jacobi_pos, hd, ← hs] at hx
    simpa using hx
  apply hv
  refine ⟨by simp [balancedTest, rankTest, hd], fun i c n hc => ?_⟩
  have hn : y (.block i c n) = ((n : ℤ) + 1) * y (.block i 0 0) := by
    rw [← recurrence hs ht' he]
    fin_cases c <;> first | rfl | exact (hs i n).symm | contradiction
  unfold balancedTest
  rw [hn]
  fin_cases i
  · simp [rankTest]
    linear_combination ((n : ℤ) + 1) * he
  · simp [rankTest]
    ring
  · simp [rankTest]
    ring

/-- A single list for every prefix and every test. -/
theorem detects_preparation {w : OpenPath} (hw : AdmissibleOpenPath w) :
    Detects (directions (2 + 2 * wordComplexity w + 1)) (preparationTests w.reverse) := by
  intro y hy
  obtain ⟨hv, ht⟩ := visible_tests
    (validDegrees_of_chronological ((admissibleChronological_reverse_iff w).mpr hw)) hy
  rw [wordComplexity_reverse] at ht
  exact detects_tail ht hv

section Safety

variable {r s : MonodromyRecord} {a : Fin 4}

private theorem fills (h : physical r) (a : Fin 4) (i : Fin 3) :
    0 ≤ fillCount r a i := by
  have ex : ∀ (b : Fin 4) (j : Fin 3), ∃ m : Fin 4, ∀ k,
      evenSign m k = if k = j then flipSector (oddSign b k) else oddSign b k := by decide
  obtain ⟨m, hm⟩ := ex a i
  have he : 0 ≤ r.eval (parabolic (evenSign m)) := by
    simpa only [physTest, dite_eq_left m.isLt] using h m.val
  rw [eval_parabolic, hm, hm, hm] at he
  rw [fillCount, transportGain_eq]
  fin_cases i <;> simp at he ⊢ <;> omega

private theorem positive_step (h : Cofactor r) (a : Fin 4) : (step r a).Nonnegative := by
  let u := r.bind (move (oddSign a))
  have hu : u.Nonnegative := by
    unfold u
    have hn := h.1
    clear h u
    induction hn with
    | zero => exact .zero
    | cons x _ ih =>
      apply nonnegative_add (r := move (oddSign a) x) _ ih
      cases x with
      | defect => exact nonnegative_unit _
      | block i c n =>
        cases n <;> simp only [move] <;> split_ifs <;> first | exact nonnegative_unit _ |
          exact .zero
  let f := fun i => (fillCount r a i).toNat
  let v := fun i => natMul (f i) (unit (.block i (oddSign a i) 0))
  have hv (i) : (v i).Nonnegative := nonnegative_natMul (nonnegative_unit _) _
  have he : step r a = u + v 0 + v 1 + v 2 := by
    ext y
    rw [step_eval]
    simp only [v, f, eval_add, eval_natMul, eval_unit, Int.toNat_of_nonneg (fills h.2.2.2 a _)]
    rfl
  rw [he]
  exact nonnegative_add (nonnegative_add (nonnegative_add hu (hv 0)) (hv 1)) (hv 2)

private theorem rising_step (h : Cofactor r) (hg : 0 ≤ transportGain r a) :
    Cofactor (step r a) := by
  have hn := positive_step h a
  refine ⟨hn, balanced_conference h.2.1 _, by rw [extra_step]; exact h.2.2.1, ?_⟩
  intro j
  unfold physTest
  split
  next hj =>
    let m : Fin 4 := ⟨j, hj⟩
    have ex : ∀ b m : Fin 4,
        (∃ i, ∀ k, evenSign m k = if k = i then flipSector (oddSign b k) else oddSign b k) ∨
          ∀ k, evenSign m k = flipSector (oddSign b k) := by decide
    change 0 ≤ (step r a).eval (parabolic (evenSign m))
    rw [eval_parabolic]
    rcases ex a m with ⟨i, hi⟩ | hi
    · have hr := reverse_fill r a i
      have hs := single_nonneg h.2.2.2 a i
      rw [fillCount, transportGain_eq] at hr
      rw [hi, hi, hi]
      fin_cases i <;> simp at hr hs ⊢ <;> omega
    rw [hi, hi, hi, (step_heads r a 0).2, (step_heads r a 1).2, (step_heads r a 2).2]
    have he : tt (step r a) = tt r + transportGain r a := by unfold transportGain; omega
    linarith [single_nonneg h.2.2.2 a 0, single_nonneg h.2.2.2 a 1,
      single_nonneg h.2.2.2 a 2, transportGain_eq r a]
  apply eval_nonneg hn
  rintro (_ | ⟨i, c, n⟩)
  · exact le_rfl
  cases n <;> simp
  split <;> omega

/-- The pure defect is safe to use as an additive direction even though its rank is zero. -/
theorem orbit_defect : OrbitCofactor (unit .defect) := by
  have aux (r : MonodromyRecord) (h : Cofactor r) (a : Fin 4) (g : 0 ≤ transportGain r a)
      (w : List (Fin 4)) (hr : ReducedWord (a :: w)) : Cofactor (runWord r (a :: w)) := by
    induction w generalizing r a with
    | nil => exact rising_step h g
    | cons b w ih =>
      exact ih _ (rising_step h g) b
        (g.trans (transport_gain_monotone h.2.2.2 (by rintro rfl; exact hr.1 rfl))) hr.2
  intro w
  rw [← runWord_reduceWord]
  have hr := reduceWord_reduced w
  generalize reduceWord w = l at hr ⊢
  cases l with
  | nil => exact cofactor_defect
  | cons a l => exact aux _ cofactor_defect a (by rw [transportGain_eq]; exact zero_le_one) l hr

private theorem act_orbit (g : List DetLetter) (h : OrbitCofactor r) :
    OrbitCofactor (act g r) := by
  induction g generalizing r with
  | nil => exact h
  | cons l g ih =>
    apply ih (r := applyDetLetter r l)
    cases l with
    | perm π => exact h.perm π
    | mask p q =>
      rw [applyDetLetter, AppendixAPermTransport.opMask_eq_opMaskF]
      exact h.mask _
    | confStep => exact h.step _

theorem act_safe (g : List DetLetter) (h : NonCollapseRecord r 1) :
    NonCollapseRecord (act g r) 1 := by
  induction g generalizing r with
  | nil => exact h
  | cons l g ih =>
    apply ih (r := applyDetLetter r l)
    cases l with
    | perm π => exact h.perm π
    | mask p q =>
      rw [applyDetLetter, AppendixAPermTransport.opMask_eq_opMaskF]
      exact h.mask _
    | confStep => exact h.conference _

private theorem run_add (w : List (Fin 4)) (r s : MonodromyRecord) (n : ℕ) :
    runWord (r + natMul n s) w = runWord r w + natMul n (runWord s w) := by
  induction w generalizing r s with
  | nil => rfl
  | cons a w ih =>
    have he : step (r + natMul n s) a = step r a + natMul n (step s a) := by
      ext y
      simp [step, opConference, MonodromyRecord.bind, eval_natMul]
    rw [runWord, he, ih]
    rfl

theorem safe_add (h : NonCollapseRecord r 1) (p : OrbitCofactor s) (n : ℕ) :
    NonCollapseRecord (r + natMul n s) 1 := by
  constructor
  · intro w
    rw [run_add]
    exact cofactor_add_natMul (h.orbit _) (p _) _
  intro w
  rw [run_add, rk, eval_add, eval_natMul]
  apply le_add_of_le_of_nonneg (h.lower w)
  refine mul_nonneg (by positivity) (eval_nonneg (p w).1 ?_)
  rintro (_ | ⟨i, c, n⟩)
  · exact le_rfl
  simp [rankTest]
  split <;> omega

/-- The moving Kummer column with two additional simple zeros away from the marks. -/
def seedRecord := onePointKummer + natMul 2 (unit .defect)

theorem seed_safe : NonCollapseRecord seedRecord 1 := by
  apply NonCollapseRecord.of_large_defect _ (by decide) (by decide)
  intro w
  rw [seedRecord, run_add, ← defect_step_zero]
  exact cofactor_add_natMul (orbit_defect.step 0 w) (orbit_defect w) _

theorem rank_before (g : List DetLetter) (h : NonCollapseRecord r 1) :
    ((direction g).rankBefore r : ℤ) = rk (act (detPathAdj g) r) 0 := by
  have := (act_safe (detPathAdj g) h).rank 0
  simp only [direction]
  omega

private theorem rays {b : ℕ} : ∀ g ∈ directions b, OrbitCofactor g.ray := by
  intro g hg
  rcases List.mem_append.mp hg with hg | hg
  · rw [List.mem_singleton.mp hg]
    exact orbit_defect
  obtain ⟨_, _, hg⟩ := List.mem_flatMap.mp hg
  obtain ⟨_, _, hg⟩ := List.mem_flatMap.mp hg
  obtain ⟨_, _, hg⟩ := List.mem_flatMap.mp hg
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp hg
  exact act_orbit _ orbit_defect

theorem perturb_safe {b n : ℕ} (p : Perturb (directions b) seedRecord s n) :
    NonCollapseRecord s 1 := by
  have aux {gs r s n} (t : Perturb gs r s n) (h : NonCollapseRecord r 1)
      (hp : ∀ g ∈ gs, OrbitCofactor g.ray) : NonCollapseRecord s 1 := by
    induction t with
    | nil => exact h
    | @cons gs r s m g k _ ih =>
      have e : natMul k (g.change r) = natMul (k * (2 * g.rankBefore r)) g.ray := by
        ext y
        simp [MaskDirection.change, eval_natMul, mul_assoc]
      apply ih _ (fun f hf => hp f (List.mem_cons_of_mem g hf))
      rw [e]
      exact safe_add h (hp g List.mem_cons_self) _
  apply aux p seed_safe
  exact rays

theorem perturb_extra {b n : ℕ} (p : Perturb (directions b) seedRecord s n) :
    3 ≤ s.eval extra := by
  have aux {gs r s n} (t : Perturb gs r s n) (h : 3 ≤ r.eval extra)
      (hp : ∀ g ∈ gs, OrbitCofactor g.ray) : 3 ≤ s.eval extra := by
    induction t with
    | nil => exact h
    | @cons gs r s m g k _ ih =>
      apply ih _ (fun f hf => hp f (List.mem_cons_of_mem g hf))
      rw [eval_add, MaskDirection.change, eval_natMul, eval_natMul]
      apply le_add_of_le_of_nonneg h
      have h0 : 0 ≤ g.ray.eval extra := eval_nonneg ((hp g List.mem_cons_self) []).1
        (by rintro (_ | ⟨i, c, n⟩) <;> simp [extra])
      positivity
  exact aux p (by decide) rays

end Safety

end QuadraticVariation

open AlgebraicGeometry CategoryTheory WeilSheaf FiniteField Matrix
open TameCurveBound LegendreSheaf LegendreSymPower QuadraticGauss
open AppendixASheaf AppendixAGeomChain AppendixAColumnL2 AppendixAL2 AppendixATameFourier
open NecklaceMC NecklaceLocalFourier NecklaceSealing MellinModTwoEuler
open scoped ProEtale

local notation "E" => PadicAlgCl 2

variable {K : Type} [Field K] [Fintype K] [Fact (ringChar K ≠ 2)]
  {ι : E →+* ℂ} {S : Finset K} {F G : WeilSheaf K 2 (puncturedAffineLine K S)}

section Pairing

attribute [local instance] extensionFintype extensionDecidableEq

local notation "L" n:max => galoisExtension K n
local notation "U" => puncturedAffineLine K S

/-- After replacing each quadratic character by its square, the expansion
is constant on the open, separately in every extension degree. -/
@[no_expose] def UniformReduction (F : WeilSheaf K 2 (puncturedAffineLine K S)) : Prop :=
  Paired F

omit [Fintype K] [Fact (ringChar K ≠ 2)] in
private theorem has_reduction [Finite K] {f : NecklaceSealing.Family K} (h : Expansion f) :
    ∃ g, Reduction f g := by
  induction h with
  | basic P => exact ⟨_, .basic P⟩
  | sub _ _ ih ik => exact ⟨_, ih.choose_spec.sub ik.choose_spec⟩
  | scale ha _ ih => exact ⟨_, ih.choose_spec.scale ha⟩
  | congr _ e ih => exact ⟨_, ih.choose_spec.congr e (fun _ _ _ => rfl)⟩

theorem UniformReduction.seed [DecidableEq K] {Z : Finset K} (hz : Z ⊆ S) (y : Kˣ) :
    UniformReduction (seedSheaf S Z hz y) := by
  apply Paired.mask
  have h : Uniform (insert (y : K) S) (NecklaceSealing.shift (y : K)) :=
    ⟨_, fun _ => 1, reduction_shift _, fun _ _ _ hx =>
      sign_square _ (sub_ne_zero.mpr (hx _ (Finset.mem_insert_self _ _)))⟩
  exact ⟨_, h, fun _ hn x => traceFunction_shiftKummerOnPunctured_extension _ _ _ _ _ hn x⟩

theorem UniformReduction.mask (u : UniformReduction F) {Z : Finset K} (hz : Z ⊆ S) :
    UniformReduction (maskTwistOnPunctured S Z hz F) :=
  Paired.mask u Z hz

theorem UniformReduction.middle (u : UniformReduction F) {ψ : AddChar K E}
    {hF : F.IsLisse} {hG : G.IsLisse} {P : LisseOnDenseOpen K 2}
    (hp : (puncturedDatum S F hF).IsFourierPartner ψ P)
    (ho : (QuadraticKummer.gmOpen K : Set _) ⊆ Set.range P.j.base)
    (hi : P.kummerTwist.IsFourierPartner ψ⁻¹ (puncturedDatum S G hG)) :
    UniformReduction G :=
  Paired.middle u hp ho hi

theorem UniformReduction.dual (u : UniformReduction F) (hf : F.IsLisse)
    (w : F.IsPunctuallyPureOfWeight ι 0) : UniformReduction (F.dual hf) := by
  obtain ⟨σ, hσ⟩ := conjugating_aut ι
  obtain ⟨f, ⟨g, a, h, ha⟩, he⟩ := u
  refine ⟨_, ⟨_, fun n => σ (a n), map_reduction h σ,
    fun n hn x hx => congrArg σ (ha n hn x hx)⟩, fun n hn y => ?_⟩
  rw [← he n hn y]
  exact (hσ _ _ (map_traceFunction_dual hf w n y)).symm

private theorem sum_reduction (u : MovingExpansion G) :
    ∃ f g : NecklaceSealing.Family K, Reduction f g ∧
      (∀ n, n ≠ 0 → ∀ y, G.traceFunction n y =
        f n (puncturedAffineLinePointsEquiv K S (L n) y).val) ∧
      (∀ n, n ≠ 0 → ∀ x, ¬Good S x → f n x = 0 ∧ g n x = 0) := by
  obtain ⟨f, hf, he⟩ := u
  obtain ⟨g, hg⟩ := has_reduction hf
  have mask (T : Finset K) :
      Reduction (fun n x => mult T n x ^ 2) (fun n x => mult T n x ^ 2) := by
    classical
    induction T using Finset.induction_on with
    | empty => exact Reduction.one.congr (by intros; simp [mult]) (by intros; simp [mult])
    | @insert a s ha ih =>
      refine ((reduction_off a).mul ih).congr ?_ ?_ <;> intro n _ x <;>
        rw [mult, mult, Finset.prod_insert ha, mul_pow] <;> split
      all_goals
        first
        | subst x; simp [NecklaceSealing.shift, NecklaceSealing.sign_zero]
        | rename_i hx
          rw [show NecklaceSealing.shift a n x ^ 2 = 1 from
            sign_square _ (sub_ne_zero.mpr hx)]
  refine ⟨_, _, (mask S).mul hg, fun n hn y => ?_, fun n _ x hx => ?_⟩
  · rw [he n hn, mult_good (puncturedAffineLinePointsEquiv K S (L n) y).property, one_mul]
  rw [mult_bad hx]
  simp

/-- A tensor formula on an arbitrary rationally punctured line.
Only the first expansion needs a constant reduction. -/
theorem UniformReduction.euler_tensor (u : UniformReduction F) (hf : F.IsLisse)
    (v : MovingExpansion G) {z : K} (hz : z ∉ S) :
    compactlySupportedEulerChar (F.tensorObj G hf) =
      compactlySupportedEulerChar G * genericRank F := by
  obtain ⟨f, ⟨g, a, h, ha⟩, he⟩ := u
  obtain ⟨l, k, r, hl, hk⟩ := sum_reduction v
  let D := (puncturedDatum S F hf).directImage
  let b := fun n => D.affineLineTraceFunction n (algebraMap K (L n) z)
  have hb (n : ℕ) : Good S (algebraMap K (L n) z) :=
    fun x hx e => hz ((algebraMap K (L n)).injective e ▸ hx)
  have hp : Vanishes fun n => b n - a n := by
    refine (vanish_point h z).congr fun n hn => ?_
    let e := puncturedAffineLinePointsEquiv K S (L n)
    let y := e.symm ⟨_, hb n⟩
    have hy := (direct_trace hf n y).trans (he n hn y)
    rw [show puncturedAffineLinePointsEquiv K _ _ y = _ from e.apply_symm_apply _] at hy
    exact congrArg₂ (· - ·) hy.symm (ha n hn _ (hb n))
  have hv : Vanishes fun n => altTrace G n - ∑ x, k n x := by
    refine r.sum.congr fun n hn => ?_
    rw [alt_sum hn _ (hl n hn) (fun x hx => (hk n hn x hx).1)]
  have ht : Vanishes fun n => altTrace (F.tensorObj G hf) n - (∑ x, k n x) * a n := by
    refine (r.mul h).sum.congr fun n hn => ?_
    rw [alt_sum hn (fun x => l n x * f n x)
      (fun y => by rw [traceFunction_tensorObj, hl n hn, he n hn])
      (fun x hx => by rw [(hk n hn x hx).1, zero_mul]), Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : Good S x
    · rw [ha n hn x hx]
    rw [(hk n hn x hx).2, zero_mul, zero_mul]
  obtain ⟨p, hser, _, heq⟩ := id hv
  have hv' := (ht.sub (hv.mul (rational_series D z))).sub
    (hp.mul ((geometric_series G).sub hser))
  obtain ⟨s, hs, hs₀, hsn⟩ := hv'
  have eq := ((geometric_series (F.tensorObj G hf)).sub
    (mul_series (geometric_series G) (rational_series D z))).eq_zero hs
      (fun n hn => by simp only [hsn n hn, heq n hn, b]; ring)
  have h₀ : b 0 = (genericRank F : E) := by
    let e := puncturedAffineLinePointsEquiv K S (L 0)
    let y := e.symm ⟨_, hb 0⟩
    have hy := direct_trace hf 0 y
    rw [show puncturedAffineLinePointsEquiv K _ _ y = _ from e.apply_symm_apply _,
      traceFunction_eq_trace, Nat.zero_div, pow_zero, LinearMap.trace_one] at hy
    have : IrreducibleSpace (U ↘ Spec (.of K)).geometricFiber :=
      (puncturedDatum S F hf).irreducibleSpace_geometricFiber
    exact hy.trans (congrArg Nat.cast
      (ProEtale.IsAdicLisseSheaf.finrank_geometricStalkFunctor_eq hf _ _))
  change altTrace (F.tensorObj G hf) 0 - altTrace G 0 * b 0 = s 0 at eq
  rw [hs₀, sub_eq_zero, h₀, altTrace_zero, altTrace_zero] at eq
  exact_mod_cast eq

end Pairing

section Pairs

theorem UniformReduction.tame_tensor (u : UniformReduction F) (hf : F.IsLisse)
    (v : MovingExpansion G) (t : TameEuler G) {z : K} (hz : z ∉ S) :
    TameEuler (F.tensorObj G hf) := by
  rw [TameEuler, u.euler_tensor hf v hz, product_rank]
  rw [TameEuler] at t
  rw [t, Nat.cast_mul]
  ring

theorem UniformReduction.tame_tensor_dual (u : UniformReduction F) (hf : F.IsLisse)
    (wf : F.IsPunctuallyPureOfWeight ι 0) (hg : G.IsLisse)
    (wg : G.IsPunctuallyPureOfWeight ι 0) (v : MovingExpansion G) (t : TameEuler G)
    {z : K} (hz : z ∉ S) : TameEuler (F.tensorObj (G.dual hg) hf) := by
  obtain ⟨σ, hσ⟩ := conjugating_aut ι
  have he : compactlySupportedEulerChar (F.tensorObj (G.dual hg) hf) =
      compactlySupportedEulerChar ((F.dual hf).tensorObj G hf.dual) := by
    refine TameRH.eulerChar_galois_congr _ _ σ fun n _ x => hσ _ _ ?_
    rw [traceFunction_tensorObj, traceFunction_tensorObj, map_mul, map_mul, map_mul,
      map_traceFunction_dual hf wf, map_traceFunction_dual hg wg]
    simp only [starRingEnd_apply, star_star]
  have hd : genericRank (G.dual hg) = genericRank G := finrankStalk_dual hg _
  have hc : genericRank (F.dual hf) = genericRank F := finrankStalk_dual hf _
  have ht := (u.dual hf wf).tame_tensor hf.dual v t hz
  rw [TameEuler, product_rank, hc] at ht
  rw [TameEuler, product_rank, hd, he]
  exact ht

/-- The two direct-image stalks are fixed vectors and invariant forms for one
generator. An invariant form annihilates the image of the generator minus one. -/
def CyclicStalks [DecidableEq K] (G : WeilSheaf K 2 (puncturedAffineLine K S))
    (h : G.IsLisse) : Prop :=
  ∀ x ∈ S \ punctures K, ∃ T : Module.End E (G.stalk (basePoint S)).carrier,
    fixedRank G x = Module.finrank E (LinearMap.ker (T - 1)) ∧
    fixedRank (G.dual h) x = Module.finrank E (LinearMap.ker (T - 1).dualMap)

theorem CyclicStalks.defect_dual [DecidableEq K] {h : G.IsLisse} (p : CyclicStalks G h) :
    defect (G.dual h) = defect G := by
  have hd : genericRank (G.dual h) = genericRank G := finrankStalk_dual h _
  unfold defect
  rw [hd]
  refine Finset.sum_congr rfl fun x hx => ?_
  obtain ⟨T, ht, hu⟩ := p x hx
  have he := (T - 1).dualMap.finrank_range_add_finrank_ker
  rw [LinearMap.finrank_range_dualMap_eq_finrank_range, Subspace.dual_finrank_eq] at he
  rw [ht, hu]
  have := (T - 1).finrank_range_add_finrank_ker
  omega

theorem pairData_of_reduction [DecidableEq K] (hf : F.IsGeometricallyIrreducible)
    (hd : 0 < defect F) (wf : F.IsPunctuallyPureOfWeight ι 0)
    (wg : G.IsPunctuallyPureOfWeight ι 0) (u : UniformReduction F) (v : MovingExpansion G)
    (t : TameEuler G) {hg : G.IsLisse} (p : CyclicStalks G hg) {z : K} (hz : z ∉ S) :
    PairData ι F G :=
  ⟨hf, hd, wf, wg, fun _ => p.defect_dual, u.tame_tensor hf.1 v t hz,
    fun h => u.tame_tensor_dual hf.1 wf h wg v t hz⟩

end Pairs

section Normalization

open AppendixAS3

variable [DecidableEq K]

def signedHalf (K : Type) [Field K] [Fintype K] (ι : E →+* ℂ) (k : ℕ) : Eˣ :=
  (-MellinMultConv.halfTwist K 2 ι) ^ k

/-- The geometric tensor is unchanged. Frobenius must absorb both the
Legendre trace sign and the weight of the symmetric power. -/
def normalizedOrdinary (ι : E →+* ℂ) (hs : punctures K ⊆ S) (k : ℕ)
    (F : WeilSheaf K 2 (puncturedAffineLine K S)) :=
  (ordinary hs k F).constantTwist (signedHalf K ι k)

omit [DecidableEq K] [Fact (ringChar K ≠ 2)] in
private theorem signedHalf_norm (k : ℕ) :
    ‖ι (signedHalf K ι k : E)‖ = (Nat.card K : ℝ) ^ (-(k : ℝ) / 2) := by
  rw [signedHalf, Units.val_pow_eq_pow_val, Units.val_neg, map_pow, map_neg,
    norm_pow, norm_neg, ← norm_pow, ← map_pow, ← Units.val_pow_eq_pow_val]
  exact AppendixAL2.norm_map_halfTwist_pow ι k

omit [DecidableEq K] in
private theorem pure_restrictTensor {R : Finset K} (hs : R ⊆ S)
    {A : WeilSheaf K 2 (puncturedAffineLine K R)} {w : ℝ}
    (ha : A.IsLisse) (wa : A.IsPunctuallyPureOfWeight ι w)
    (wf : F.IsPunctuallyPureOfWeight ι 0) :
    (restrictTensor hs A ha F).IsPunctuallyPureOfWeight ι w := by
  have h := IsPunctuallyPureOfWeight.tensorObj
    (ha.upperStar (TameEulerChar.punctureInclusion hs))
    (wa.upperStar (TameEulerChar.punctureInclusion hs)) wf
  rw [add_zero] at h
  exact h

omit [DecidableEq K] in
private theorem raw_pure (hs : punctures K ⊆ S) (k : ℕ)
    (wf : F.IsPunctuallyPureOfWeight ι 0) :
    (ordinary hs k F).IsPunctuallyPureOfWeight ι k :=
  pure_restrictTensor hs (isLisse_legendreSymPower K 2 k)
    (isPunctuallyPureOfWeight_legendreSymPower K 2 ι k) wf

omit [DecidableEq K] in
theorem normalizedOrdinary_pure (hs : punctures K ⊆ S) (k : ℕ)
    (wf : F.IsPunctuallyPureOfWeight ι 0) :
    (normalizedOrdinary ι hs k F).IsPunctuallyPureOfWeight ι 0 :=
  (raw_pure hs k wf).constantTwist_zero (signedHalf_norm k)

omit [Fintype K] [Fact (ringChar K ≠ 2)] [DecidableEq K] in
private theorem restrict_point [Finite K] (hs : punctures K ⊆ S) (x : K) (hx : x ∉ S) :
    (TameEulerChar.punctureInclusion hs).mapFieldPoints _
      (puncturedAffineLinePoint K S x hx) =
        puncturedAffineLinePoint K (punctures K) x (fun h => hx (hs h)) := by
  let i := TameEulerChar.punctureInclusion hs
  let z := puncturedAffineLinePoint K S x hx
  let j := puncturedAffineLineIncl K (punctures K)
  have he : j.mapFieldPoints (galoisExtension K 1) (i.mapFieldPoints _ z) =
      (puncturedAffineLineIncl K S).mapFieldPoints _ z :=
    Subtype.ext ((Category.assoc z.val i j).trans
      (congrArg (z.val ≫ ·) (TameEulerChar.punctureInclusion_comp hs)))
  apply (puncturedAffineLinePointsEquiv K _ (galoisExtension K 1)).injective
  apply Subtype.ext
  change AffineSpace.fieldPointsEquiv K _ (j.mapFieldPoints _ (i.mapFieldPoints _ z)) =
    AffineSpace.fieldPointsEquiv K _ (j.mapFieldPoints _
      (puncturedAffineLinePoint K (punctures K) x _))
  rw [he]
  exact (fieldPointsEquiv_puncturedAffineLinePoint K S x hx).trans
    (fieldPointsEquiv_puncturedAffineLinePoint K (punctures K) x _).symm

theorem normalizedOrdinary_trace (hq : Fintype.card K % 4 = 1) (hs : punctures K ⊆ S)
    (k : ℕ) : movingTrace ι (normalizedOrdinary ι hs k F) =
      evalOpenLetter K hq (.ordinary (k + 1)) *ᵥ movingTrace ι F := by
  funext x
  rw [evalOpenLetter, ordinaryOp, mulVec_diagonal]
  simp only [movingTrace, h_raw]
  by_cases hx : (x : K) ∈ S
  · simp [hx]
  have hx' : (x : K) ∉ punctures K := fun h => hx (hs h)
  simp only [dite_eq_left hx, one_mul, Nat.add_sub_cancel]
  rw [normalizedOrdinary, ordinary, restrictTensor, traceFunction_constantTwist,
    pow_one, traceFunction_tensorObj, traceFunction_upperStar, restrict_point,
    map_mul, map_mul, ← legendreBasePoint_eq hx',
    map_traceFunction_legendreSymPower_signed ι k (x : K),
    signedHalf, Units.val_pow_eq_pow_val, Units.val_neg, map_pow, map_neg,
    MellinMultConv.map_halfTwist, ← torusVertexV_eq_legendreV hq]
  have hpos : 0 < (Real.sqrt (Fintype.card K)) ^ k := by
    have : (0 : ℝ) < Fintype.card K := by exact_mod_cast Fintype.card_pos
    positivity
  have e : (Real.sqrt (Fintype.card K)) ^ k = (Fintype.card K : ℝ) ^ ((k : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    congr 1
    ring
  rw [← Complex.ofReal_inv, ← Complex.ofReal_neg, ← Complex.ofReal_pow,
    Complex.re_ofReal_mul, Complex.re_mul_ofReal, ← e, neg_pow, inv_pow]
  have hi : (-1 : ℝ) ^ k * (-1) ^ k = 1 := by rw [← mul_pow]; simp
  field_simp
  linear_combination
    (ι (F.traceFunction 1 (puncturedAffineLinePoint K S x hx))).re *
      (Polynomial.eval (torusVertexV K x / 2) (Polynomial.Chebyshev.U ℝ k)) * hi

end Normalization

section GeometricTwist

open Scheme Scheme.FiniteEtale ProEtale WeilGroup NecklaceTwistedOrigin

attribute [local instance] puncturedRegular puncturedConnected

private theorem profile_transfer {V : ModuleCat.{1} E} {H : Type*} [Group H]
    {ρ σ : Representation E H V} {I : Subgroup H} {i : Fin 3} {u : MonodromyRecord}
    {r p : ℕ} {A : LocalOperator} (h : JordanProfile ρ I i u r p A)
    (he : ∀ x : I, σ x = ρ x) : JordanProfile σ I i u r p A := by
  obtain ⟨g, m, hm, e, f, rest⟩ := h
  refine ⟨g, m, hm, ?_⟩
  rw [he]
  exact ⟨e, fun x => by rw [he]; exact f x, rest⟩

private theorem inertia_constantTwist {i : Fin 3} {hf : F.IsLisse}
    {u : MonodromyRecord} {A : LocalOperator} (h : InertiaAt F hf i u A) (b : Eˣ) :
    InertiaAt (F.constantTwist b) hf i u A := by
  obtain ⟨hx, s, H, g, t, a, c, f, p, B, hp⟩ := h
  refine ⟨hx, s, H, g, t, a, c, f, p, B, profile_transfer hp ?_⟩
  intro x
  let q := puncturedAffineLine K S ↘ Spec (.of K)
  have : IsCurve q :=
    { krullDim_le_one := by
        exact_mod_cast topologicalKrullDim_le_of_smoothOfRelativeDimension q 1 }
  have : ConnectedSpace (puncturedAffineLine K S) :=
    GeometricallyConnected.connectedSpace_of_subsingleton q
  let M := universalLisseMonodromy 2 q.geometricFiber K
  let y : (ofFundamentalGroup q s H).geometric := ⟨x.val, x.property.2⟩
  exact (fundamentalRep_geometric M B.weilMonodromyData (F.constantTwist b)
    hf y).trans (fundamentalRep_geometric M B.weilMonodromyData F hf y).symm

private theorem marked_congr (e : F.obj.carrier ≅ G.obj.carrier) (i : Fin 3) :
    markedRank F i = markedRank G i := by
  let j := puncturedAffineLineIncl K S
  unfold markedRank
  split
  · let f := j ≫ chart K
    let g := Scheme.Hom.geometricFiberMap f (comp_over f (Spec (.of K)))
    have h : ((directImage f).obj F).obj.carrier ≅ ((directImage f).obj G).obj.carrier :=
      (ProEtale.adicLowerStar 2 g).mapIso e
    exact rank_of_geometric_iso (infinity K) h
  let g := Scheme.Hom.geometricFiberMap j (comp_over j (Spec (.of K)))
  have h : ((directImage j).obj F).obj.carrier ≅ ((directImage j).obj G).obj.carrier :=
    (ProEtale.adicLowerStar 2 g).mapIso e
  rw [fixedRank, fixedRank, point_rank, point_rank]
  exact rank_of_geometric_iso (linePoint _) h

private theorem marked_constantTwist (hs : punctures K ⊆ S) (b : Eˣ)
    (m : Fin 4) (i : Fin 3) :
    markedRank (twist hs (F.constantTwist b) m) i = markedRank (twist hs F m) i := by
  apply marked_congr
  unfold twist
  split <;> exact Iso.refl _

theorem SheafRecordData.constantTwist [DecidableEq K] {u : MonodromyRecord}
    (h : SheafRecordData F u) (b : Eˣ) : SheafRecordData (F.constantTwist b) u := by
  have he : defect F = defect (F.constantTwist b) := defect_congr (Iso.refl _)
  refine ⟨h.marks, h.lisse, h.blocks, ?_, h.extra_eq.trans he, ?_⟩
  · intro i
    obtain ⟨A, hp⟩ := h.inertia i
    exact ⟨A, inertia_constantTwist hp b⟩
  intro m i
  rw [marked_constantTwist]
  exact h.fixed m i

end GeometricTwist

section Tuples

open MiddleConvolution Module

variable {V : Type*} [AddCommGroup V] [Module E V] [FiniteDimensional E V]
  {m : ℕ} (A : Fin (m + 2) → V ≃ₗ[E] V)

private theorem active_of_extra (h : 1 < MiddleConvolution.extra A) :
    1 < finrank E V ∨ TwoActive A := by
  classical
  have z (i : Fin m) (hi : A i.succ.succ = 1) :
      finrank E (LinearMap.range (d A i.succ.succ)) = 0 := by
    have he : d A i.succ.succ = 0 := by ext; simp [d, hi]
    simp [he]
  by_cases ht : TwoActive A
  · exact .inr ht
  left
  unfold MiddleConvolution.extra at h
  by_cases hi : ∃ i : Fin m, A i.succ.succ ≠ 1
  · obtain ⟨i, hi⟩ := hi
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)] at h
    · exact h.trans_le (Submodule.finrank_le _)
    intro j _ hj
    exact z j (by
      by_contra hn
      exact ht ⟨j.succ.succ, i.succ.succ, by simpa using hj, hn, hi⟩)
  rw [Finset.sum_eq_zero (fun i _ => z i (not_exists.mp hi i |> not_not.mp))] at h
  omega

local notation "nz" => (neg_ne_zero.mpr one_ne_zero : (-1 : E) ≠ 0)
local notation "D" => middle A (-1) nz

/-- An actual tuple comparison needs no separate star conditions, inverse,
rank formula or irreducibility proof for the middle tuple. -/
theorem conference_transition [DecidableEq K] [DecidableEq E]
    {P : Family K} {r v : MonodromyRecord} {x : OpenPath} {L : Finset E}
    (simple : SimpleTuple A) (big : 1 < (applyOpenPath r x).eval Paley.Arithmetic.extra)
    (hl : ∀ t ∈ L, t ≠ 1 ∧ t ≠ -1)
    (a : Encodes A (applyOpenPath r x) 0 L) (b : Encodes D v 0 (L.image Neg.neg))
    (t : SheafRecordData G v)
    (reflect : SimpleTuple D → G.IsGeometricallyIrreducible) :
    Transition P r x F (.det .confStep) S G ∧
    ∃ e : MC D (-1) ≃ₗ[E] V, ∀ i y, e (middle D (-1) nz i y) = A i (e y) := by
  have hn : (-1 : E) ≠ 1 := by norm_num
  rw [a.defect] at big
  obtain ⟨hs, hc⟩ := conditions A simple (active_of_extra A (by omega))
  have h := conference_match A hn hs hc hl a b
  refine ⟨.det _ _ ?_ (reflect (middle_simple A (-1) nz hs simple)),
    sign_inverse A hn hs hc⟩
  change SheafRecordData G (opConference (applyOpenPath r x) 0).1
  rw [h]
  exact t

end Tuples

section Axes

open ProductCriterion Representation

attribute [local instance] Joint.grp Joint.normal

/-- Normal copies of the factors give actual retractions, also when the joint
group has a residual factor. -/
def projectedJoint {I H : Type} [Group H] (p : I → H →* SL2 E) (N : I → Subgroup H)
    (L : AxisLifts p N) (X : Object E H) (D : I → Object E (SL2 E))
    (hd : ∀ i, (D i).rep.IsIrreducible) : Joint := by
  letI : ∀ i, (N i).Normal := L.normal
  let e (i : I) := MulEquiv.ofBijective ((p i).comp (N i).subtype) (L.bijective i)
  refine Joint.ofProjections N (fun i => (e i).symm.toMonoidHom.comp (p i))
    (fun i h => (e i).symm_apply_apply h) X (axisObject p D) ?_ ?_
  · exact fun i => irreducible_pullback (D i).rep (hd i)
      ((p i).comp (N i).subtype) (L.bijective i).2
  intro i j hij k x
  change (D j).rep (p j k) x = x
  rw [MonoidHom.mem_ker.mp (L.off i j hij k.property), map_one]
  rfl

/-- One loop per ordered pair suffices. Its first component is scalar
and its second component is noncentral. -/
theorem independent_axes {I : Type} [Finite I] (H : Subgroup (I → SL2 E))
    (hp : ∀ i, Function.Surjective (coord H i))
    (sep : ∀ i j, i ≠ j → ∃ g : H, g.val i ∈ Z2 E ∧ g.val j ∉ Z2 E) :
    AxisLifts (coord H) (axisKernel (coord H)) := by
  apply sl2_axisLifts H hp
  rintro i j hij ⟨e, he⟩
  obtain ⟨g, hi, hj⟩ := sep i j hij
  have h : QuotientGroup.mk' (Z2 E) (g.val i) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr hi
  apply hj
  apply (QuotientGroup.eq_one_iff _).mp
  change QuotientGroup.mk' (Z2 E) (g.val j) = 1
  rw [← he, h, map_one]

def axisRestriction {J : Joint} (i : J.axis) (e : SL2 E ≃* J.H i)
    (D : Object E J.group) : Object E (SL2 E) where
  space := D.space
  rep := (D.rep.comp (J.H i).subtype).comp e.toMonoidHom

/-- It suffices to exclude a factor of the specified algebraic type.
The restriction of an abstract representation need not be exponential. -/
structure FactorTest (J : Joint) (r : MonodromyRecord) (x : OpenPath) (l : OpenLetter) where
  axis : ∀ i, SL2 E ≃* J.H i
  identify : ∀ i (D : Object E J.group), ¬ Fixed (J.H i) D.rep →
    IsIrreducible (D.rep.comp (J.H i).subtype) →
    (multiplicity (J.H i) D.rep J.X.rep).IsIrreducible →
    Fixed (J.H i) (multiplicity (J.H i) D.rep J.X.rep) →
    J.X.rep.Equiv (D.rep.tprod (multiplicity (J.H i) D.rep J.X.rep)) →
    let A := axisRestriction (J := J) i (axis i) D
    (∃ T, Compatible A.rep T) ∧
      ∃ M : Object E (SL2 E), M.rep.IsIrreducible ∧ (∃ T, Compatible M.rep T) ∧
        Module.finrank E A.space = Module.finrank E M.space ∧
        (A.rep.Equiv M.rep → ¬ Ready r x l)

theorem FactorTest.exclude {J : Joint} {r : MonodromyRecord} {x : OpenPath} {l : OpenLetter}
    (p : FactorTest J r x l) (s : J.Splits) : ¬ Ready r x l := by
  obtain ⟨i, D, hn, hd, hm, hf, ⟨e⟩⟩ := s
  obtain ⟨ha, M, hi, hM, hdim, ex⟩ := p.identify i D hn hd hm hf e
  have hir := irreducible_pullback _ hd (p.axis i).toMonoidHom (p.axis i).surjective
  obtain ⟨f⟩ := sl2_dimensionUnique E (axisRestriction (J := J) i (p.axis i) D)
    M ha hM hir hi hdim
  exact ex f

end Axes

section Insertions

attribute [local instance] Joint.grp Joint.normal

variable [DecidableEq K] {J : Joint} {x : OpenPath} {r : MonodromyRecord}
  {s t : Frame S} {P : Family K} {k : ℕ}

theorem Frame.Masked.simple {m : Fin 4} (h : s.Masked t m)
    (hf : s.F.IsGeometricallyIrreducible) : t.F.IsGeometricallyIrreducible := by
  obtain ⟨_, e, _⟩ := h
  rw [e]
  exact twist_geom s.data.marks hf m

theorem mask_transition {b c : Bool} (h : s.Masked t (maskToFin4 b c))
    (e : s.u = applyOpenPath r x) (hf : s.F.IsGeometricallyIrreducible) :
    Transition P r x s.F (.det (.mask b c)) S t.F := by
  refine .det _ _ ?_ (h.simple hf)
  rw [applyOpenLetter, applyDetLetter, AppendixAPermTransport.opMask_eq_opMaskF, ← e, ← h.record]
  exact t.data

theorem tensor_transition (c : Charts K) (h : SheafRecordData F (applyOpenPath r x))
    (hd : 0 < defect F) (D : TensorInertia h k) (i : J.axis) (hi : J.X.rep.IsIrreducible)
    (span : StalkSpan (ProductCriterion.product J.B J.X [i]) (ordinary_lisse h.marks h.lisse k))
    (f : FactorTest J r x (.ordinary (k + 1))) (u : MovingExpansion (ordinary h.marks k F))
    (tame : TameEuler (ordinary h.marks k F)) :
    Transition c.family r x F (.ordinary (k + 1)) S (ordinary h.marks k F) := by
  refine .tensor k h D J i hi span (fun hg => ⟨S, _, D.realize, hg, ?_, u, tame⟩) f.exclude
  rw [← D.realize.extra_eq, extra_ordinary, h.extra_eq]
  positivity

/-- For Mellin convolution, the simple object lives in the torus category.
The comparison here concerns its middle summand on the open. -/
structure AxisData (ι : E →+* ℂ) (J : Joint) (s t : Frame S) (k : ℕ) :
    Prop where
  good : GoodTwists ι s.F t.F k
  rules : TorusRules s.u t.u (k + 1)
  reflect : J.SimpleProducts → t.F.IsGeometricallyIrreducible
  expansion : MovingExpansion t.F
  tame : TameEuler t.F

variable {c : Charts K}

theorem AxisData.compare (c : Charts K) (p : AxisData ι J s t k) (hd : 0 < s.u.eval extra) :
    AxisComparison c.family J s.u k := by
  refine ⟨S, s.F, t.F, t.u, ι, s.data, t.data, p.good, p.rules, p.reflect,
    fun hg => ⟨S, _, t.data, hg, ?_, p.expansion, p.tame⟩⟩
  rw [← t.data.extra_eq, p.rules.moving]
  positivity

/-- Both active comparisons must use the same joint group. Axis one is
computed between two changes of chart by the same mask. -/
theorem mellin_transition {a b : ℕ} {y : Frame S}
    (e : s.u = applyOpenPath r x) (hd : 0 < s.u.eval extra)
    (hf : s.F.IsGeometricallyIrreducible) (hi : J.X.rep.IsIrreducible)
    (f : FactorTest J r x (.mellin a b))
    (left : if 0 < a then AxisData ι J s t a else t = s)
    (right : if 0 < b then ∃ v w : Frame S,
      t.Masked v 2 ∧ AxisData ι J v w b ∧ w.Masked y 2 else y = t) :
    Transition c.family r x s.F (.mellin a b) S y.F := by
  have hl : 0 < a → AxisComparison c.family J s.u a := fun ha =>
    (show AxisData ι J s t a by rwa [ite_eq_left ha] at left).compare c hd
  have ht : t.u = if 0 < a then opMellin s.u (a + 1) else s.u := by
    split
    next h =>
      rw [ite_eq_left h] at left
      exact left.rules.record s.data t.data
    next h =>
      rw [ite_eq_right h] at left
      rw [left]
  have hp : J.SimpleProducts → t.F.IsGeometricallyIrreducible := by
    split at left
    · exact left.reflect
    rw [left]
    exact fun _ => hf
  by_cases hb : 0 < b
  · rw [ite_eq_left hb] at right
    obtain ⟨v, w, hv, hw, hy⟩ := right
    have hv' : v.u = mellinIn s.u a b := by
      rw [mellinIn, ite_eq_left hb, hv.record, ht]
    have hd' : 0 < v.u.eval extra := by
      rw [hv', mellinIn, ite_eq_left hb, AppendixAPermTransport.opMaskF,
        AppendixAPermTransport.extra_opTwist]
      split
      · rw [extra_mellin]; positivity
      exact hd
    refine .mellin a b y.F ?_ J hi ?_ f.exclude (fun p => hy.simple (hw.reflect p))
    · rw [← e, applyOpenLetter]
      dsimp only
      rw [ite_eq_left hb, AppendixAPermTransport.opMask_eq_opMaskF,
        AppendixAPermTransport.opMask_eq_opMaskF, ← ht]
      have he := y.data
      rw [hy.record, hw.rules.record v.data w.data, hv.record] at he
      exact he
    rw [← e, CompareInsertion, ← hv']
    exact ⟨hl, fun _ => hw.compare c hd'⟩
  rw [ite_eq_right hb] at right
  subst y
  refine .mellin a b t.F ?_ J hi ?_ f.exclude hp
  · rw [← e, applyOpenLetter]
    dsimp only
    rw [ite_eq_right hb, ← ht]
    exact t.data
  rw [← e, CompareInsertion]
  exact ⟨hl, fun h => (hb h).elim⟩

end Insertions

section Iteration

open QuadraticVariation

variable [DecidableEq K] {P : Family K} {x w : OpenPath} {r : MonodromyRecord}
  {hq : Fintype.card K % 4 = 1} {R : ℝ} {raw : Bool} {l : OpenLetter}

local notation "q" => (Fintype.card K : ℝ)
local notation "W" => WeilSheaf K 2 (puncturedAffineLine K S)

/-- Data needed again at the next letter. -/
structure Stage (ι : E →+* ℂ) (F : W) (r : MonodromyRecord) : Prop where
  data : SheafRecordData F r
  simple : F.IsGeometricallyIrreducible
  pure : F.IsPunctuallyPureOfWeight ι 0
  expansion : MovingExpansion F
  tame : TameEuler F

/-- In raw mode, the sheaf in the trace comparison must be the one in
the original transition. Otherwise a geometrically constant twist is allowed. -/
structure LetterStep (raw : Bool) (P : Family K) (ι : E →+* ℂ)
    (hq : Fintype.card K % 4 = 1) (r : MonodromyRecord) (x : OpenPath)
    (F : W) (l : OpenLetter) (G : W) (d : ℝ) : Prop where
  geometry : ∃ A : W, Transition P r x F l S A ∧ (raw = true → G = A) ∧
    (G = A ∨ ∃ b, G = A.constantTwist b)
  pure : G.IsPunctuallyPureOfWeight ι 0
  expansion : MovingExpansion G
  tame : TameEuler G
  error : torusL2 (movingTrace ι G - evalOpenLetter K hq l *ᵥ movingTrace ι F) ≤
    d / Real.sqrt q

theorem LetterStep.tensor {k : ℕ} (hs : punctures K ⊆ S)
    (p : Transition P r x F (.ordinary (k + 1)) S (ordinary hs k F))
    (wf : F.IsPunctuallyPureOfWeight ι 0) (u : MovingExpansion (ordinary hs k F))
    (t : TameEuler (ordinary hs k F)) :
    LetterStep false P ι hq r x F (.ordinary (k + 1)) (normalizedOrdinary ι hs k F) 0 := by
  refine ⟨⟨_, p, by simp, .inr ⟨_, rfl⟩⟩, normalizedOrdinary_pure hs k wf,
    u.constantTwist _, (tameEuler_constantTwist _).mpr t, ?_⟩
  rw [normalizedOrdinary_trace hq, sub_self]
  simp [torusL2, torusL2Sq]

theorem LetterStep.advance {d : ℝ} (p : LetterStep raw P ι hq r x F l G d)
    (h : Ready r x l) : P.Insert (applyOpenPath r x) l ∧
    Stage ι G (applyOpenLetter (applyOpenPath r x) l) ∧
    (raw = true → Transition P r x F l S G) := by
  obtain ⟨A, t, e, a⟩ := p.geometry
  obtain ⟨ins, hg, data⟩ := t.advance h
  refine ⟨ins, ?_, fun hr => (e hr).symm ▸ t⟩
  rcases a with rfl | ⟨b, rfl⟩
  · exact ⟨data, hg, p.pure, p.expansion, p.tame⟩
  exact ⟨data.constantTwist b, hg, p.pure, p.expansion, p.tame⟩

private theorem valid_factor (h : ValidDegrees [l]) :
    1 ≤ l.complexity ∧ 1 ≤ l.defectFactor := by
  cases l with
  | det => exact ⟨le_rfl, le_rfl⟩
  | ordinary d =>
    have := h.1 d List.mem_cons_self
    simp only [OpenLetter.complexity, OpenLetter.defectFactor]
    omega
  | mellin a b =>
    have := h.2 a b List.mem_cons_self
    simp only [OpenLetter.complexity, OpenLetter.defectFactor]
    exact ⟨by split_ifs <;> omega, Nat.mul_pos (by omega) (by omega)⟩

private theorem safe_next (h : NonCollapseRecord r 1) (v : ValidDegrees [l])
    (p : P.Insert r l) : NonCollapseRecord (applyOpenLetter r l) 1 := by
  have weak {u : MonodromyRecord} (b : NonCollapseRecord u 2) : NonCollapseRecord u 1 :=
    ⟨b.orbit, fun w => le_trans (by decide : (1 : ℤ) ≤ 2) (b.lower w)⟩
  cases l with
  | det d => exact act_safe [d] h
  | ordinary d =>
    obtain ⟨k, _, _, a, _, rfl, t, m, hc⟩ := p
    rw [ordinary_record a k t hc] at m
    exact weak (h.ordinary (v.1 _ List.mem_cons_self) (Family.orbit m))
  | mellin a b =>
    rw [Family.Insert] at p
    have ha : NonCollapseRecord (if 0 < a then opMellin r (a + 1) else r) 1 := by
      split
      · exact weak (h.orbit.mellin (by omega) (Family.orbit (P.axis_mem (p.1 ‹_›))))
      exact h
    rw [applyOpenLetter]
    dsimp only
    split
    next hb =>
      have m := P.axis_mem (p.2 hb)
      rw [mellinIn, ite_eq_left hb] at m
      rw [AppendixAPermTransport.opMask_eq_opMaskF, AppendixAPermTransport.opMask_eq_opMaskF]
      exact weak (((ha.mask 2).orbit.mellin (by omega) (Family.orbit m)).mask 2)
    exact ha

private theorem loss_step {b d : ℝ} (hr : 1 ≤ R) (hb : b ≤ 4 ^ wordComplexity w * R)
    (hd : d ≤ R) (h : 1 ≤ l.complexity) :
    d + openLetterNormBound l * b ≤ 4 ^ wordComplexity (l :: w) * R := by
  have hn : openLetterNormBound l ≤ 2 ^ l.complexity := by
    simpa [openPathNormBound, wordComplexity] using openPathNormBound_le_two_pow_complexity [l]
  have h₂ : (2 : ℝ) ≤ 2 ^ l.complexity := le_self_pow₀ (by norm_num) (by omega)
  have ht : 1 + (2 : ℝ) ^ l.complexity ≤ 4 ^ l.complexity := by
    rw [show (4 : ℝ) = 2 * 2 by norm_num, mul_pow]
    nlinarith
  have hR : 0 ≤ R := by linarith
  have h₀ : R ≤ 4 ^ wordComplexity w * R :=
    le_mul_of_one_le_left hR (one_le_pow₀ (by norm_num))
  rw [wordComplexity_cons, pow_add, mul_assoc]
  exact (add_le_add (hd.trans h₀) (mul_le_mul_of_nonneg_left hb
    (openLetterNormBound_nonneg _))).trans (by
      rw [← one_add_mul]
      exact mul_le_mul_of_nonneg_right ((add_le_add_right hn _).trans ht) (by positivity))

/-- The invariant can restrict the comparisons to sheaves arising in the
construction. In particular it need not cover all sheaves with the same record. -/
structure Comparisons (raw : Bool) (P : Family K) (ι : E →+* ℂ)
    (hq : Fintype.card K % 4 = 1) (r : MonodromyRecord) (w : OpenPath)
    (R : ℝ) (F : W) where
  invariant : OpenPath → W → Prop
  start : invariant [] F
  member : P.mem r
  next : ∀ (v z : OpenPath) (l : OpenLetter), w.reverse = v.reverse ++ l :: z →
    ∀ A : W, invariant v A → Stage ι A (applyOpenPath r v.reverse) →
    P.Run r v.reverse → Ready r v.reverse l → NonCollapseRecord (applyOpenPath r v.reverse) 1 →
    3 ≤ (applyOpenPath r v.reverse).eval extra →
    ∃ (B : W) (d : ℝ), d ≤ R ∧ invariant (l :: v) B ∧ LetterStep raw P ι hq r v.reverse A l B d
  stalks : ∀ G : W, invariant w G → ∀ h : G.IsLisse, CyclicStalks G h

theorem Comparisons.run (p : Comparisons raw P ι hq r w R F)
    (hr : 1 ≤ R) (hw : AdmissibleOpenPath w) (prep : FullyPrepared r w.reverse)
    (init : Stage ι F r) (safe : NonCollapseRecord r 1) (big : 3 ≤ r.eval extra)
    {a : ℝ} (ha : a ≤ R) (v z : OpenPath) (eq : w.reverse = v.reverse ++ z) :
    ∃ (G : W) (b : ℝ), p.invariant v G ∧ b ≤ 4 ^ wordComplexity v * R ∧ P.Run r v.reverse ∧
      Stage ι G (applyOpenPath r v.reverse) ∧ NonCollapseRecord (applyOpenPath r v.reverse) 1 ∧
      3 ≤ (applyOpenPath r v.reverse).eval extra ∧
      TraceRun K ι hq r (movingTrace ι F) a v (movingTrace ι G) b ∧
      (raw = true → Follow P ι hq r F a v S G b) := by
  induction v generalizing z with
  | nil =>
    exact ⟨F, a, p.start, by simpa [wordComplexity_nil] using ha, p.member, init, safe, big, .nil,
      fun _ => .start p.member⟩
  | cons l v ih =>
    rw [List.reverse_cons, List.append_assoc, List.singleton_append] at eq
    obtain ⟨A, b, hA, hb, run, stage, hs, hd, tr, past⟩ := ih _ eq
    have hc := (admissibleChronological_reverse_iff w).mpr hw
    have hp := prep.1
    rw [eq] at hc hp
    have ready := ready_of_prefix hc
      (simultaneouslyPrepared_append (X := v.reverse) (Y := l :: z) hp) run
    obtain ⟨B, d, he, hB, step⟩ := p.next v z l eq A hA stage run ready hs hd
    obtain ⟨ins, hG, rawStep⟩ := step.advance ready
    have hv : ValidDegrees [l] := (validDegrees_of_chronological hc).of_sublist
      ((List.sublist_append_left [l] z).trans (List.sublist_append_right _ _))
    have hl := valid_factor hv
    have e : applyOpenPath r (l :: v).reverse =
        applyOpenLetter (applyOpenPath r v.reverse) l := by
      rw [List.reverse_cons, applyOpenPath_append]; rfl
    have hg : Stage ι B (applyOpenPath r (l :: v).reverse) := e.symm ▸ hG
    refine ⟨B, _, hB, loss_step hr hb he hl.1, by rw [List.reverse_cons]; exact run.snoc ins,
      hg, e.symm ▸ safe_next hs hv ins, ?_, .cons l B hg.data tr step.error,
      fun h => .step l B (past h) (fun _ _ => rawStep h) step.error⟩
    rw [e, extra_applyOpenLetter]
    exact hd.trans (le_mul_of_one_le_left (by omega) (by exact_mod_cast hl.2))

end Iteration

section Endpoints

open QuadraticVariation AppendixAMellinStep Paley.FreeProb

variable [DecidableEq K] {w : OpenPath} {r : MonodromyRecord} {raw : Bool}
  {hq : Fintype.card K % 4 = 1} {R : ℝ} {a : ℝ}

local notation "q" => (Fintype.card K : ℝ)

/-- A preparation for all good columns with the same matrix. The supplied
comparisons concern one letter at a time, only after the tests have passed. -/
def LocalModels (raw : Bool) (hq : Fintype.card K % 4 = 1) (w : OpenPath)
    (R : ℝ) (r : MonodromyRecord) : Prop :=
  ∃ (Q : Matrix Kˣ Kˣ ℝ) (bad : Finset Kˣ) (ι : E →+* ℂ), (bad.card : ℝ) ≤ R ∧
    (tt r : ℝ) ≤ R ∧ ∀ y ∉ bad,
      ∃ (S : Finset K) (F : WeilSheaf K 2 (puncturedAffineLine K S)) (a d : ℝ),
        Stage ι F r ∧ UniformReduction F ∧ (S.card : ℝ) ≤ R ∧ a ≤ R ∧ d ≤ R ∧
        Prepare ι hq y Q d (a / Real.sqrt q) (movingTrace ι F) ∧
        (FullyPrepared r w.reverse → ∃ P, Nonempty (Comparisons raw P ι hq r w R F))

private theorem finish_column {P : Family K} (p : Comparisons raw P ι hq r w R F)
    (hw : AdmissibleOpenPath w) (prep : FullyPrepared r w.reverse)
    (hr : 1 ≤ R) (hq' : R < q) (hs : (S.card : ℝ) ≤ R) (ha : a ≤ R)
    (init : Stage ι F r) (u : UniformReduction F)
    (safe : NonCollapseRecord r 1) (big : 3 ≤ r.eval extra) :
    ∃ (G : WeilSheaf K 2 (puncturedAffineLine K S)) (b : ℝ), PairData ι F G ∧
      b ≤ 4 ^ wordComplexity w * R ∧ Column ι r w.reverse F G ∧ P.Run r w.reverse ∧
      TraceRun K ι hq r (movingTrace ι F) a w (movingTrace ι G) b ∧
      (raw = true → Follow P ι hq r F a w S G b) := by
  obtain ⟨G, b, hg, hb, run, g, _, _, tr, path⟩ :=
    p.run hr hw prep init safe big ha w [] (by simp)
  obtain ⟨z, hz⟩ : ∃ z, z ∉ S := by
    by_contra! h
    rw [Finset.eq_univ_of_forall h, Finset.card_univ] at hs
    exact (not_le.mpr hq') hs
  have hd : 0 < defect F := by rw [← init.data.extra_eq]; omega
  have e := pairData_of_reduction init.simple hd init.pure g.pure u g.expansion
    g.tame (p.stalks G hg g.data.lisse) hz
  exact ⟨G, b, e, hb, ⟨init.data, g.data, init.simple, hd, fun _ => g.simple,
    init.pure, g.pure, e.dual _, e.product, e.productDual _⟩, run, tr, path⟩

theorem LocalModels.candidate (p : LocalModels true hq w R r) (hw : AdmissibleOpenPath w)
    (hr : 1 ≤ R) (hq' : R < q) (safe : NonCollapseRecord r 1) (big : 3 ≤ r.eval extra) :
    Candidate hq w (4 ^ wordComplexity w * R) r := by
  have hR : R ≤ 4 ^ wordComplexity w * R :=
    le_mul_of_one_le_left (by linarith) (one_le_pow₀ (by norm_num))
  obtain ⟨Q, bad, ι, few, size, start⟩ := p
  refine ⟨Q, bad, ι, few.trans hR, size.trans hR, fun y hy => ?_⟩
  obtain ⟨S, F, a, d, s, u, hs, ha, hd, h, hp⟩ := start y hy
  refine ⟨S, F, a, d, s.data, hs.trans hR, ha.trans hR, hd.trans hR, h, fun prep => ?_⟩
  obtain ⟨P, ⟨t⟩⟩ := hp prep
  obtain ⟨G, b, e, hb, _, _, _, path⟩ :=
    finish_column t hw prep hr hq' hs ha s u safe big
  exact ⟨P, G, b, e, hb, path rfl⟩

theorem LocalModels.endpoints (p : LocalModels raw hq w R r) (hw : AdmissibleOpenPath w)
    (hr : 1 ≤ R) (hq' : R < (Fintype.card Kˣ : ℝ))
    (safe : NonCollapseRecord r 1) (big : 3 ≤ r.eval extra) (prep : FullyPrepared r w.reverse) :
    EndpointModels hq w (4 ^ wordComplexity w * R ^ 3) := by
  have hq'' := hq'
  rw [card_units_real hq] at hq''
  have hR : R ≤ 4 ^ wordComplexity w * R := le_mul_of_one_le_left
    (by linarith) (one_le_pow₀ (by norm_num))
  have hB : 4 ^ wordComplexity w * R ≤ 4 ^ wordComplexity w * R ^ 3 :=
    mul_le_mul_of_nonneg_left (le_self_pow₀ hr (by decide)) (by positivity)
  obtain ⟨Q, bad, ι, few, size, start⟩ := p
  obtain ⟨x, hx⟩ : ∃ x, x ∉ bad := by
    by_contra! h
    rw [Finset.eq_univ_of_forall h, Finset.card_univ] at few
    exact (not_le.mpr hq') few
  obtain ⟨_, _, _, _, _, _, _, _, hd, first, _⟩ := start x hx
  refine ⟨Q, bad, first.bounds.1.mono (hd.trans (hR.trans hB)), few.trans (hR.trans hB),
    fun y hy => ?_⟩
  obtain ⟨S, F, a, d, s, u, hs, ha, _, h, hp⟩ := start y hy
  obtain ⟨P, ⟨t⟩⟩ := hp prep
  obtain ⟨G, b, _, hb, c, run, tr, _⟩ :=
    finish_column t hw prep hr (by linarith) hs ha s u safe big
  refine ⟨S, F, G, ι, c.endpoints ((admissibleChronological_reverse_iff w).mpr hw) prep run,
    size_bound run c hs size, ?_, ?_⟩
  · exact h.bounds.2.trans (div_le_div_of_nonneg_right (ha.trans (hR.trans hB)) (by positivity))
  exact (tr.error h.bounds.2).trans (div_le_div_of_nonneg_right (hb.trans hB) (by positivity))

end Endpoints

section Uniform

open QuadraticVariation AppendixAMellinStep Paley.FreeProb

def variations (w : OpenPath) := directions (2 + 2 * wordComplexity w + 1)

theorem prepared_variation {w : OpenPath} (hw : AdmissibleOpenPath w) :
    ∃ v n, Perturb (variations w) seedRecord v n ∧ 2 + 2 * n ≤ 12 * wordComplexity w + 6 ∧
      NonCollapseRecord v 1 ∧ 3 ≤ v.eval extra ∧ FullyPrepared v w.reverse := by
  obtain ⟨v, n, p, size, h⟩ := prepared_of_directions hw (detects_preparation hw) seedRecord
  exact ⟨v, n, p, size, perturb_safe p, perturb_extra p, h⟩

/-- The original sufficient condition with the starting record and every
direction fixed. Only local realizations of the perturbed columns remain. -/
theorem geometricInputs_of_raw_comparisons (B : ℝ) (hb : 2 ≤ B)
    (p : ∀ w : OpenPath, AdmissibleOpenPath w →
      ∀ (K : Type) [Field K] [Fintype K] [DecidableEq K] [Fact (ringChar K ≠ 2)]
        (hq : Fintype.card K % 4 = 1), 3 < ringChar K →
        B ^ wordComplexity w < (Fintype.card Kˣ : ℝ) →
        ∀ v n, Perturb (variations w) seedRecord v n → 2 + 2 * n ≤ 12 * wordComplexity w + 6 →
          LocalModels true hq w (B ^ wordComplexity w) v) : GeometricInputs := by
  apply geometricInputs_of_directions (4 * B) (by linarith)
  intro w hw K _ _ _ _ hq hc h
  refine ⟨seedRecord, variations w, detects_preparation hw, fun v n step hn => ?_⟩
  rw [mul_pow] at h ⊢
  have hr : 1 ≤ B ^ wordComplexity w := one_le_pow₀ (by linarith)
  have ht : B ^ wordComplexity w < (Fintype.card Kˣ : ℝ) :=
    lt_of_le_of_lt (le_mul_of_one_le_left (by linarith) (one_le_pow₀ (by norm_num))) h
  apply (p w hw K hq hc ht v n step hn).candidate hw hr _ (perturb_safe step)
    (perturb_extra step)
  rw [card_units_real hq] at ht
  linarith

/-- The normalized version needs realizations only for prepared choices. -/
def UniformComparisons (B : ℝ) : Prop :=
  ∀ w : OpenPath, AdmissibleOpenPath w →
    ∀ (K : Type) [Field K] [Fintype K] [DecidableEq K] [Fact (ringChar K ≠ 2)]
      (hq : Fintype.card K % 4 = 1), 3 < ringChar K →
      B ^ wordComplexity w < (Fintype.card Kˣ : ℝ) →
      ∀ v n, Perturb (variations w) seedRecord v n → 2 + 2 * n ≤ 12 * wordComplexity w + 6 →
        FullyPrepared v w.reverse → LocalModels false hq w (B ^ wordComplexity w) v

theorem UniformComparisons.geometricInputs {B : ℝ} (p : UniformComparisons B) (hb : 2 ≤ B) :
    GeometricInputs := by
  have hb' : 1 ≤ B := by linarith
  have hc := one_le_pow₀ hb' (n := 3)
  refine ⟨4 * B ^ 3, by linarith, ?_⟩
  intro w hw K _ _ _ _ hq hchar h
  have hl : 1 ≤ wordComplexity w := by
    apply le_trans _ (length_le_wordComplexity_of_admissible hw)
    obtain ⟨x, hx, _⟩ := hw.1
    exact List.length_pos_of_mem hx
  rw [mul_pow, ← pow_mul, mul_comm 3, pow_mul] at h ⊢
  have hr := one_le_pow₀ hb' (n := wordComplexity w)
  have hh : B ^ wordComplexity w < (Fintype.card Kˣ : ℝ) := by
    rw [card_units_real hq]
    have h4 : (4 : ℝ) ≤ 4 ^ wordComplexity w := le_self_pow₀ (by norm_num) (by omega)
    have hr' : B ^ wordComplexity w ≤ (B ^ wordComplexity w) ^ 3 :=
      le_self_pow₀ hr (by decide)
    nlinarith
  obtain ⟨v, n, t, size, safe, big, prep⟩ := prepared_variation hw
  exact (p w hw K hq hchar hh v n t size prep).endpoints hw hr hh safe big prep

theorem UniformComparisons.openWord {B : ℝ} (p : UniformComparisons B) (hb : 2 ≤ B) :
    Rows6To23.OpenWordCancellationStmt :=
  openWord_of_geometricInputs (p.geometricInputs hb)

end Uniform

section StartingColumn

open QuadraticVariation UnipotentCG

variable [DecidableEq K] {hq : Fintype.card K % 4 = 1}

def seedEigen (i : Fin 3) : E := if i = 2 then -1 else 1

/-- The rank-one comparison consists of three scalar inertia actions and
the fixed spaces of the middle extensions. -/
structure SeedBoundary (hs : punctures K ⊆ S) (hf : F.IsLisse) where
  operator : Fin 3 → LocalOperator
  boundary : ∀ i, BoundaryOperator hs hf i (operator i)
  basis : ∀ i, (operator i).space ≃ₗ[E] (Unit → V E 1)
  scalar : ∀ i x a, basis i ((operator i).action x) a = seedEigen i • T E 1 (basis i x a)
  exponent : ∀ i, (operator i).exponent = 2

omit [DecidableEq K] in
private theorem seed_sample {hs : punctures K ⊆ S} {hf : F.IsLisse}
    (p : SeedBoundary hs hf) (i c : Fin 3) (n : ℕ) :
    seedRecord.eval (sample i c n) = (p.operator i).nullity c n := by
  have he : ∀ _a : Unit, seedEigen i ^ (p.operator i).exponent = 1 := by
    intro
    rw [p.exponent]
    unfold seedEigen
    split <;> norm_num
  rw [split_samples i _ (fun _ : Unit => 0) (fun _ => seedEigen i) (p.basis i) (p.scalar i)
    (by rw [p.exponent]; decide) he]
  have hn : (-1 : E) ≠ 1 := by norm_num
  fin_cases i <;> simp [seedRecord, onePointKummer, eval_natMul, sample, truncation,
    seedEigen, UnipotentCG.sector, hn]

theorem SeedBoundary.record {hs : punctures K ⊆ S} {hf : F.IsLisse}
    (p : SeedBoundary hs hf) (hr : genericRank F = 1) (hd : defect F = 3) :
    SheafRecordData F seedRecord := by
  have hn : seedRecord.Nonnegative := (seed_safe.orbit []).1
  refine ⟨hs, hf, hn, fun i => ⟨_, (p.boundary i).1.inertia hn ?_ (seed_sample p i)⟩,
    by rw [hd]; decide, ?_⟩
  · rw [hr]
    fin_cases i <;> decide
  intro m i
  rw [head, head_sample, seed_sample p, (p.boundary i).2]

/-- Every one of the three finite roots costs one, even on an open
with many more deleted points. -/
theorem seed_defect {Z : Finset K} (hz : Z ⊆ S) (y : Kˣ)
    (hy : (y : K) ∉ S) (hc : Z.card = 2) (hm : punctures K ⊆ S)
    (ho : Disjoint Z (punctures K)) : defect (seedSheaf S Z hz y) = 3 := by
  obtain ⟨ψ, hψ⟩ := AddChar.exists_ne_one_of_isAlgClosed K E (by
    rw [ringChar.eq_zero]
    exact (CharP.char_is_prime K (ringChar K)).ne_zero.symm)
  let R := insert (y : K) S
  have h : Z ⊆ R := hz.trans (Finset.subset_insert _ _)
  have m : (y : K) ∈ R := Finset.mem_insert_self _ _
  have hyt : (y : K) ∉ Z := fun e => hy (hz e)
  have hn : Z.Nonempty := Finset.card_pos.mp (by omega)
  have p₀ : Prefix ψ S le_rfl (fun _ => Z) y hy (fun _ => ⟨hn, hz⟩) 0
      le_rfl (shiftKummerOnPunctured K 2 R y m) := .start
  obtain ⟨P, hp⟩ := exists_first_fourierPartner hψ h m hyt
  obtain ⟨Q, hu, hq, _⟩ := exists_forward p₀ hψ h hp
  have he (a : K) : fixedRank (seedSheaf S Z hz y) a =
      if a ∈ insert (y : K) Z then 0 else 1 := first_finite hψ h hn m hyt hq hu a
  have hr : genericRank (seedSheaf S Z hz y) = 1 :=
    (finrank_stalk_maskTwistOnPunctured R Z h _ _).trans
      (finrank_stalk_shiftKummerOnPunctured K 2 R y m _)
  have sub : insert (y : K) Z ⊆ R \ punctures K := by
    intro a ha
    rcases Finset.mem_insert.mp ha with rfl | h'
    · exact Finset.mem_sdiff.mpr ⟨m, fun e => hy (hm e)⟩
    exact Finset.mem_sdiff.mpr ⟨h h', Finset.disjoint_left.mp ho h'⟩
  unfold defect
  rw [hr, ← Finset.sum_subset sub (fun x _ hx => by rw [he, ite_eq_right hx]; simp)]
  rw [Finset.sum_congr rfl (g := fun _ => (1 : ℤ)) (fun x hx => by
    rw [he, ite_eq_left hx]; simp)]
  simp [Finset.card_insert_of_notMem hyt, hc]

theorem seed_column (ι : E →+* ℂ) (hq : Fintype.card K % 4 = 1)
    {Z : Finset K} (hz : Z ⊆ S) (y : Kˣ)
    (hy : (y : K) ∉ S) (hc : Z.card = 2) (hm : punctures K ⊆ S)
    (ho : Disjoint Z (punctures K))
    (p : SeedBoundary (hm.trans (Finset.subset_insert _ _)) (seed_stage ι hq hz y).1.geom.1) :
    Stage ι (seedSheaf S Z hz y) seedRecord ∧ UniformReduction (seedSheaf S Z hz y) ∧
    Prepare ι hq y (seedMatrix S Z) (S.card + 2) (1 / Fintype.card K)
      (movingTrace ι (seedSheaf S Z hz y)) := by
  obtain ⟨h, t, u⟩ := seed_stage ι hq hz y
  have hd := seed_defect hz y hy hc hm ho
  exact ⟨⟨p.record (h.rank _) hd, h.geom, h.pure, u, t⟩, .seed hz y, .seed hz⟩

end StartingColumn

section FreshRoots

open QuadraticVariation

namespace QuadraticVariation

theorem act_add (g : List DetLetter) (r s : MonodromyRecord) (n : ℕ) :
    act g (r + natMul n s) = act g r + natMul n (act g s) := by
  induction g generalizing r s with
  | nil => rfl
  | cons l g ih =>
    have he : applyDetLetter (r + natMul n s) l =
        applyDetLetter r l + natMul n (applyDetLetter s l) := by
      ext y
      cases l <;> simp [applyDetLetter, opMask, orient, opTransport, opPerm, step,
        opConference, MonodromyRecord.bind, eval_natMul]
    change act g (applyDetLetter _ l) = _
    rw [he, ih]
    rfl

theorem change_chart (g : List DetLetter) (r : MonodromyRecord) (t : ℕ) :
    act g (act (detPathAdj g) r + natMul (2 * t * (direction g).rankBefore r)
      (unit .defect)) = r + natMul t ((direction g).change r) := by
  rw [act_add, act_inverse]
  ext z
  simp [MaskDirection.change, eval_natMul, direction]
  ring

end QuadraticVariation

variable [DecidableEq K] {y : K} {Z : Finset K}
  {A : WeilSheaf K 2 (puncturedAffineLine K (insert y S))}

/-- A fresh mask removes the full invariant space at each new root.
The input can already be singular anywhere else on the boundary. -/
theorem fresh_defect (hy : y ∉ S) (hz : Z ⊆ S) (hn : Z.Nonempty)
    (ho : Disjoint Z (punctures K))
    (hf : A.IsLisse) (full : ∀ z ∈ Z, fixedRank A z = genericRank A) :
    defect (maskTwistOnPunctured _ Z (hz.trans (Finset.subset_insert y S)) A) =
      defect A + (Z.card : ℤ) * genericRank A := by
  obtain ⟨ψ, hψ⟩ := AddChar.exists_ne_one_of_isAlgClosed K E (by
    rw [ringChar.eq_zero]
    exact (CharP.char_is_prime K (ringChar K)).ne_zero.symm)
  let B := maskTwistOnPunctured _ Z (hz.trans (Finset.subset_insert y S)) A
  have hr : genericRank B = genericRank A := finrank_stalk_maskTwistOnPunctured _ _ _ _ _
  have sub : Z ⊆ insert y S \ punctures K := fun _ h =>
    Finset.mem_sdiff.mpr ⟨Finset.mem_insert_of_mem (hz h), Finset.disjoint_left.mp ho h⟩
  have he : ∀ z ∈ Z, fixedRank B z = 0 := by
    intro z h
    have hh : fixedRank A z + fixedRank B z ≤ genericRank A := by
      rw [fixedRank, fixedRank, point_rank, point_rank]
      exact (NecklaceKatzInertia.mask_compare hψ hy hz h hf (basePoint _)).1
    rw [full z h] at hh
    omega
  have hout (z : K) (h : z ∉ Z) : fixedRank B z = fixedRank A z := by
    exact outside_mask (hz.trans (Finset.subset_insert y S)) hn hf h
  change defect B = _
  rw [← sub_eq_iff_eq_add', defect, defect, hr, ← Finset.sum_sub_distrib]
  rw [← Finset.sum_subset sub (fun z _ h => by rw [hout z h, sub_self])]
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_congr rfl fun z hz => ?_
  rw [he z hz, full z hz]
  simp

theorem fresh_record {r v : MonodromyRecord} (g : List DetLetter) (t : ℕ)
    (safe : NonCollapseRecord r 1) (hy : y ∉ S) (hz : Z ⊆ S) (hn : Z.Nonempty)
    (ho : Disjoint Z (punctures K)) (hc : Z.card = 2 * t)
    (h : SheafRecordData A (act (detPathAdj g) r))
    (full : ∀ z ∈ Z, fixedRank A z = genericRank A)
    (b : SheafRecordData (maskTwistOnPunctured _ Z (hz.trans (Finset.subset_insert y S)) A) v)
    (p : ∀ i, Matched h b i i false) :
    act g v = r + natMul t ((direction g).change r) := by
  rw [← change_chart]
  apply congrArg (act g)
  apply samples_ext
  · rw [b.extra_eq, fresh_defect hy hz hn ho h.lisse full, eval_add, eval_natMul,
      eval_unit, h.extra_eq, hc]
    simp only [Nat.cast_mul, rank_before g safe, h.rank, extra, mul_one]
  intro i c n
  rw [eval_add, eval_natMul, eval_unit]
  have hp := (p i).samples c n
  change v.eval (sample i c n) = _ at hp
  rw [hp]
  simp [sample, truncation]

end FreshRoots

section Transport

open AppendixAS3

attribute [local instance] extensionFintype extensionDecidableEq
local notation "L" n:max => galoisExtension K n

theorem UniformReduction.expansion (p : UniformReduction F) : MovingExpansion F :=
  Paired.regular p

theorem UniformReduction.constantTwist (p : UniformReduction F) (b : Eˣ) :
    UniformReduction (F.constantTwist b) :=
  Paired.twist p b

/-- Restriction and change of chart on arbitrary opens, including all
the extra roots of the preparation. The square fixes the pullback convention. -/
theorem UniformReduction.pull {T : Finset K} (p : UniformReduction F)
    (hs : punctures K ⊆ S) (ht : punctures K ⊆ T) (π : Equiv.Perm (Fin 3))
    (e : puncturedAffineLine K T ⟶ puncturedAffineLine K S)
    [e.IsOver (Spec (.of K))]
    (ce : e ≫ TameEulerChar.punctureInclusion hs =
      TameEulerChar.punctureInclusion ht ≫ (mobiusPerm K π).asIso.hom) :
    UniformReduction ((upperStar e).obj F) := by
  let i := TameEulerChar.punctureInclusion ht
  let φ := (mobiusPerm K π).asIso.hom
  have hc (n : ℕ) (z : (puncturedAffineLine K T ↘ Spec (.of K)).fieldPoints (L n)) :
      baseCoord (L n) (φ.mapFieldPoints _ (i.mapFieldPoints _ z)) =
        (puncturedAffineLinePointsEquiv K _ _ (e.mapFieldPoints _ z)).val := by
    rw [← coord_incl (TameEulerChar.punctureInclusion_comp hs)]
    exact congrArg (baseCoord (L n)) (Subtype.ext (by
      simp only [Scheme.Hom.mapFieldPoints_coe, Category.assoc, ce, φ, i]))
  obtain ⟨f, ⟨g, c, h, hconst⟩, hf⟩ := p
  obtain ⟨f', g', h', he⟩ := pulls_perm π f g h
  have hv (n : ℕ) (z : (puncturedAffineLine K T ↘ Spec (.of K)).fieldPoints (L n)) :=
    he n (i.mapFieldPoints _ z)
  have ci : i ≫ puncturedAffineLineIncl K (punctures K) = puncturedAffineLineIncl K T :=
    TameEulerChar.punctureInclusion_comp ht
  simp_rw [coord_incl ci, show (mobiusPerm K π).asIso.hom = φ from rfl, hc] at hv
  refine ⟨_, ⟨_, c, h', fun n hn x hx => ?_⟩, fun n hn z => ?_⟩
  · let z := (puncturedAffineLinePointsEquiv K T (L n)).symm ⟨x, hx⟩
    have ha := (hv n z).2
    rw [show puncturedAffineLinePointsEquiv K _ _ z = _ from Equiv.apply_symm_apply _ _] at ha
    exact ha.trans (hconst n hn _ (puncturedAffineLinePointsEquiv K _ _ _).property)
  rw [traceFunction_upperStar, hf n hn, (hv n z).1]

end Transport

section MaskSteps

variable [DecidableEq K] {hq : Fintype.card K % 4 = 1} {Z : Finset K}

omit [Fact (ringChar K ≠ 2)] in
/-- A diagonal mask loses at most one coordinate per root. -/
theorem fresh_gram (Z : Finset K) :
    GramDefect (Matrix.diagonal (seedSign Z Z)) Z.card := by
  let d := fun x => 1 - seedSign Z Z x ^ 2
  have hd (x : Kˣ) : 0 ≤ d x := by
    unfold d
    rw [← sq_abs]
    exact sub_nonneg.mpr (by nlinarith [seed_abs Z Z x, abs_nonneg (seedSign Z Z x)])
  refine ⟨Quartet.matOpNormLe_diagonal zero_le_one (seed_abs Z Z),
    Matrix.diagonal d, ?_, (TraceDefect.diagonal hd).mono ?_⟩
  · rw [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one,
      Matrix.diagonal_sub]
    congr 1
    funext x
    simp [d, pow_two]
  let T := Finset.univ.filter fun x : Kˣ => (x : K) ∈ Z
  have ht : T.card ≤ Z.card :=
    Finset.card_le_card_of_injOn (fun x => (x : K))
      (fun _ hx => (Finset.mem_filter.mp hx).2) (fun _ _ _ _ e => Units.ext e)
  have hv (x : Kˣ) (hx : (x : K) ∉ Z) : d x = 0 := by
    unfold d seedSign
    rw [ite_eq_right hx, mask, ← Finset.prod_pow]
    have h (z) (hz : z ∈ Z) : (quadraticChar K ((x : K) - z) : ℝ) ^ 2 = 1 := by
      have hne : (x : K) ≠ z := fun e => hx (e.symm ▸ hz)
      exact_mod_cast quadraticChar_sq_one (sub_ne_zero.mpr hne)
    rw [Finset.prod_eq_one h, sub_self]
  calc
    _ = ∑ x ∈ T, d x :=
      (Finset.sum_subset (Finset.subset_univ T)
        (fun x hx h => hv x fun e => h (Finset.mem_filter.mpr ⟨hx, e⟩))).symm
    _ ≤ ∑ _x ∈ T, (1 : ℝ) := Finset.sum_le_sum fun _ _ => sub_le_self _ (sq_nonneg _)
    _ ≤ Z.card := by simpa using (Nat.cast_le.mpr ht : (T.card : ℝ) ≤ Z.card)

theorem Prepare.mask {Q : Matrix Kˣ Kˣ ℝ} {d a : ℝ} {y : Kˣ}
    (h : Prepare ι hq y Q d a (movingTrace ι F)) (hz : Z ⊆ S) :
    Prepare ι hq y (Matrix.diagonal (seedSign Z Z) * Q) (Z.card + d) a
      (movingTrace ι (maskTwistOnPunctured S Z hz F)) := by
  have he : movingTrace ι (maskTwistOnPunctured S Z hz F) =
      Matrix.diagonal (seedSign Z Z) *ᵥ movingTrace ι F := by
    funext x
    rw [mulVec_diagonal]
    by_cases hx : (x : K) ∈ S
    · simp [movingTrace, h_raw, hx]
    have hn : (x : K) ∉ Z := fun e => hx (hz e)
    simp only [movingTrace, h_raw, dite_eq_left hx, one_mul, seedSign, ite_eq_right hn,
      map_traceFunction_maskTwistOnPunctured, Complex.re_ofReal_mul]
  simpa only [zero_add] using Prepare.step (b := 0)
    (maskTwistOnPunctured S Z hz F) h (fresh_gram Z)
    (by rw [he, sub_self]; simp [torusL2, torusL2Sq])

theorem LetterStep.mask {raw : Bool} {P : Family K} {r : MonodromyRecord}
    {x : OpenPath} {s t : Frame S} {b c : Bool}
    (u : Stage ι s.F s.u) (h : s.Masked t (maskToFin4 b c)) (e : s.u = applyOpenPath r x) :
    LetterStep raw P ι hq r x s.F (.det (.mask b c)) t.F 0 := by
  refine ⟨⟨_, mask_transition h e u.simple, fun _ => rfl, .inl rfl⟩, ?_, ?_, ?_, ?_⟩
  · rw [h.choose_spec.1, twist]
    split
    · exact u.pure
    exact isPunctuallyPureOfWeight_maskTwistOnPunctured _ _ _ u.pure
  · rw [h.choose_spec.1, twist]
    split
    · exact u.expansion
    exact u.expansion.mask _
  · rw [h.choose_spec.1, twist]
    split
    · exact u.tame
    exact (mask_of_expansion u.expansion _).2.mpr u.tame
  have he : movingTrace ι t.F =
      evalOpenLetter K hq (.det (.mask b c)) *ᵥ movingTrace ι s.F := by
    rw [h.choose_spec.1, evalOpenLetter, evalDetLetter, maskMat]
    funext z
    rw [mulVec_diagonal, twist]
    split
    next hz =>
      have hbc : b = false ∧ c = false := by
        have : ∀ i j, maskToFin4 i j = 0 → i = false ∧ j = false := by decide
        exact this b c hz
      simp [maskVal, hbc.1, hbc.2]
    by_cases hz : (z : K) ∈ S
    · simp [movingTrace, h_raw, hz]
    simp only [movingTrace, h_raw, dite_eq_left hz, one_mul, map_traceFunction_maskTwistOnPunctured,
      Complex.re_ofReal_mul, roots, fin4ToMask_maskToFin4]
    rw [show Paley.Arithmetic.mask (maskSet b c) (z : K) = maskVal K b c z from
      prod_maskSet_eq_maskVal hq b c z]
  rw [he, sub_self]
  simp [torusL2, torusL2Sq]

end MaskSteps


section FourierStep

open QuadraticKummer FourierGeom

theorem Stage.profile [DecidableEq K] {r : MonodromyRecord} (s : Stage ι F r) :
    MovingProfile ι F (genericRank F) := by
  have : IrreducibleSpace (puncturedAffineLine K S ↘ Spec (.of K)).geometricFiber :=
    (puncturedDatum S F s.data.lisse).irreducibleSpace_geometricFiber
  exact ⟨s.simple, s.pure, fun _ =>
    ProEtale.IsAdicLisseSheaf.finrank_geometricStalkFunctor_eq s.data.lisse _ _, s.tame⟩

variable [DecidableEq K] {ψ : AddChar K E} {D : LisseOnDenseOpen K 2}
  {r v : MonodromyRecord}

/-- The empty mask is the convention of the conference trace estimate.
The input and output ranks may be arbitrary. -/
theorem fourier_stage (s : Stage ι F r) (t : SheafRecordData G v) (hψ : ψ ≠ 1)
    (hp : (maskedDatum S ∅ (Finset.empty_subset _) F s.simple.1).IsFourierPartner ψ D)
    (ho : (gmOpen K : Set _) ⊆ Set.range D.j.base)
    (hi : D.kummerTwist.IsFourierPartner ψ⁻¹ (puncturedDatum S G t.lisse)) :
    Stage ι (movingOutput ι hψ G) v := by
  let h : (∅ : Finset K) ⊆ S := Finset.empty_subset _
  let A := maskTwistOnPunctured S ∅ h F
  let L := isLisse_maskTwistOnPunctured S ∅ h s.simple.1
  let X := puncturedDatum S A L
  let Y := puncturedDatum S G t.lisse
  have hp' : X.IsFourierPartner ψ D := hp
  have ha : A.IsGeometricallyIrreducible :=
    isGeometricallyIrreducible_maskTwistOnPunctured S ∅ h s.simple
  have wa := isPunctuallyPureOfWeight_maskTwistOnPunctured S ∅ h s.pure
  have hg := (isGeometricallyIrreducible_middleConvolution (D := X) («E» := Y)
    hψ ha ⟨D, hp', hi⟩).1
  obtain ⟨u, he⟩ := mask_of_expansion s.expansion h
  have eg : TameEuler G := NecklaceSealing.propagate_euler (F := A) (G := G)
    (hF := L) (hG := t.lisse) u hψ hp' hi ho (basePoint S) (he.mpr s.tame)
  have ex : MovingExpansion G := RegularExpansion.of_direct (F := G) t.lisse
    ((RegularExpansion.direct (F := A) u L).middle hp' hi ho)
  have w := AppendixAColumnL2.normalized_pure (D := X) ι hψ ha wa hp' hi
  have wt := w.constantTwist (b := phaseUnit ι hψ) (c := 0) (by
    rw [norm_map_phaseUnit, Real.logb_one, mul_zero])
  rw [add_zero] at wt
  refine ⟨(t.constantTwist _).constantTwist _, hg, wt,
    (ex.constantTwist _).constantTwist _, ?_⟩
  rw [movingOutput, tameEuler_constantTwist, tameEuler_constantTwist]
  exact eg

variable {B : Finset K} {P : Family K} {x : OpenPath} {hq : Fintype.card K % 4 = 1}
  {A C : WeilSheaf K 2 (puncturedAffineLine K (insert 0 B))}

/-- A chart or tuple computation supplies the output record. The
two Fourier partners then give the trace, purity, Euler and simplicity claims. -/
theorem LetterStep.conference {raw : Bool} (s : Stage ι A (applyOpenPath r x))
    (t : SheafRecordData C (step (applyOpenPath r x) 0)) (hψ : ψ ≠ 1)
    (hp : (maskedDatum _ ∅ (Finset.empty_subset _) A s.simple.1).IsFourierPartner ψ D)
    (ho : (gmOpen K : Set _) ⊆ Set.range D.j.base)
    (hi : D.kummerTwist.IsFourierPartner ψ⁻¹ (puncturedDatum _ C t.lisse))
    {R : ℕ} (hr : genericRank A ≤ R) (hc : correctionRank D ≤ 2 * R) :
    LetterStep raw P ι hq r x A (.det .confStep) (movingOutput ι hψ C)
      (movingStepError K B.card R (genericRank (movingOutput ι hψ C)) *
        Real.sqrt (Fintype.card K)) := by
  have g := fourier_stage s t hψ hp ho hi
  let m : MovingStep ι hψ B (genericRank A) (genericRank (movingOutput ι hψ C)) R :=
    ⟨A, s.profile, D, C, t.lisse, hp, ho, hi, hr, hc, g.profile⟩
  refine ⟨⟨_, .det .confStep _ g.data g.simple, fun _ => rfl, .inl rfl⟩, g.pure,
    g.expansion, g.tame, ?_⟩
  have hpos : 0 < (Fintype.card K : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [mul_div_cancel_right₀ _ (Real.sqrt_pos.mpr hpos).ne']
  exact m.error hq

open MiddleConvolution in
/-- Dettweiler–Reiter on the actual tuple, followed by the two Fourier partners.
The output presentation is read independently of the input presentation. -/
theorem LetterStep.of_tuple {raw : Bool} [DecidableEq E] {m : ℕ}
    {V : Type*} [AddCommGroup V] [Module E V] [FiniteDimensional E V]
    (T : Fin (m + 2) → V ≃ₗ[E] V) {L : Finset E}
    (simple : SimpleTuple T) (big : 1 < (applyOpenPath r x).eval Paley.Arithmetic.extra)
    (hl : ∀ t ∈ L, t ≠ 1 ∧ t ≠ -1)
    (a : Encodes T (applyOpenPath r x) 0 L)
    (b : Encodes (middle T (-1) (neg_ne_zero.mpr one_ne_zero)) v 0 (L.image Neg.neg))
    (s : Stage ι A (applyOpenPath r x)) (t : SheafRecordData C v) (hψ : ψ ≠ 1)
    (hp : (maskedDatum _ ∅ (Finset.empty_subset _) A s.simple.1).IsFourierPartner ψ D)
    (ho : (gmOpen K : Set _) ⊆ Set.range D.j.base)
    (hi : D.kummerTwist.IsFourierPartner ψ⁻¹ (puncturedDatum _ C t.lisse))
    {R : ℕ} (hr : genericRank A ≤ R) (hc : correctionRank D ≤ 2 * R) :
    LetterStep raw P ι hq r x A (.det .confStep) (movingOutput ι hψ C)
      (movingStepError K B.card R (genericRank (movingOutput ι hψ C)) *
        Real.sqrt (Fintype.card K)) := by
  have hg := fourier_stage s t hψ hp ho hi
  obtain ⟨tr, _⟩ := conference_transition (P := P) (F := A) T simple big hl a b t
    (fun _ => hg.simple)
  cases tr with
  | det _ _ data _ => exact LetterStep.conference s data hψ hp ho hi hr hc

end FourierStep


section Permutation

open AppendixAS3

attribute [local instance] extensionFintype extensionDecidableEq
local notation "L" n:max => galoisExtension K n
local notation "U" => (puncturedAffineLine K S)

variable [DecidableEq K] {hq : Fintype.card K % 4 = 1}

/-- On a stable open the zero extension really does commute with the permutation.
The convention for the matrix requires the inverse permutation on the open. -/
theorem permutation_trace (hq : Fintype.card K % 4 = 1) (hs : punctures K ⊆ S)
    (π : Equiv.Perm (Fin 3)) (e : U ⟶ U) [e.IsOver (Spec (.of K))]
    (ce : e ≫ TameEulerChar.punctureInclusion hs =
      TameEulerChar.punctureInclusion hs ≫ (mobiusPerm K π⁻¹).asIso.hom)
    (stable : ∀ x y : K, Spectral.pgl2Act (Quartet.permPGL π) (some y) = some x →
      (x ∈ S ↔ y ∈ S)) :
    movingTrace ι ((upperStar e).obj F) = permTorusMat K π *ᵥ movingTrace ι F := by
  let i := TameEulerChar.punctureInclusion hs
  have ci := TameEulerChar.punctureInclusion_comp hs
  have h1 : (1 : K) ∈ S := hs (by simp [punctures])
  funext x
  by_cases hx : (x : K) = 1
  · have h := gap_one hq (v := movingTrace ι F) (by simp [movingTrace, h_raw, h1])
      (g := [.perm π]) (by simp [IsMaskPermWord])
    rw [show x = 1 from Units.ext hx]
    simpa [evalOpenPath, evalOpenLetter, evalDetLetter, movingTrace, h_raw, h1] using h.symm
  have hx' := not_mem_punctures_of_ne_one hx
  obtain ⟨y, hy, he⟩ := exists_pgl2Act_some π⁻¹ hx'
  have hxy := (pgl2Act_permPGL_inv_iff π _ _).mp he
  rw [mulVec, dotProduct, Finset.sum_eq_single (torusUnit hy) (fun z _ hz => ?_) (by simp),
    permTorusMat_apply, torusUnit_val, ite_eq_left hxy, one_mul]
  · by_cases h : (x : K) ∈ S
    · simp [movingTrace, h_raw, h, (stable _ _ hxy).mp h, torusUnit_val]
    have hy' := mt (stable _ _ hxy).mpr h
    let z := puncturedAffineLinePoint K S x h
    have ht : e.mapFieldPoints (L 1) z = puncturedAffineLinePoint K S y hy' := by
      have hc : baseCoord (L 1) ((mobiusPerm K π⁻¹).asIso.hom.mapFieldPoints _
          (i.mapFieldPoints _ z)) =
          (puncturedAffineLinePointsEquiv K S _ (e.mapFieldPoints _ z)).val := by
        rw [← coord_incl ci]
        exact congrArg (baseCoord (L 1)) (Subtype.ext (by
          simp only [Scheme.Hom.mapFieldPoints_coe, Category.assoc, ce, i]))
      apply (puncturedAffineLinePointsEquiv K _ _).injective
      apply Subtype.ext
      rw [← hc, show i.mapFieldPoints _ z = puncturedAffineLinePoint K (punctures K) x hx'
        from restrict_point hs _ h, mobiusPerm_mapFieldPoints π⁻¹ _ hx' _ hy he,
        baseCoord_puncturedAffineLinePoint]
      exact (fieldPointsEquiv_puncturedAffineLinePoint _ _ _ _).symm
    rw [movingTrace, movingTrace, h_raw, h_raw, dite_eq_left h,
      dite_eq_left (show (torusUnit hy : K) ∉ S from hy'), traceFunction_upperStar]
    exact congrArg (fun v => (1 * ι (F.traceFunction 1 v)).re) ht
  have hn : Spectral.pgl2Act (Quartet.permPGL π) (some (z : K)) ≠ some (x : K) :=
    fun e => hz (Units.ext (Option.some_inj.mp
      ((Spectral.pgl2Act_bijective _).injective (e.trans hxy.symm))))
  simp [permTorusMat_apply, hn]

theorem LetterStep.perm {raw : Bool} {P : Family K} {r : MonodromyRecord}
    {x : OpenPath} {s t : Frame S} {π : Equiv.Perm (Fin 3)}
    (u : Stage ι s.F s.u) (h : s.Det t (.perm π)) (eq : s.u = applyOpenPath r x)
    (e : U ≅ U) [e.hom.IsOver (Spec (.of K))] (ef : t.F = (upperStar e.hom).obj s.F)
    (ce : e.hom ≫ TameEulerChar.punctureInclusion s.data.marks =
      TameEulerChar.punctureInclusion s.data.marks ≫ (mobiusPerm K π⁻¹).asIso.hom)
    (stable : ∀ x y : K, Spectral.pgl2Act (Quartet.permPGL π) (some y) = some x →
      (x ∈ S ↔ y ∈ S)) (ex : MovingExpansion t.F) :
    LetterStep raw P ι hq r x s.F (.det (.perm π)) t.F 0 := by
  have hg : t.F.IsGeometricallyIrreducible := by
    rw [ef]
    exact isGeometricallyIrreducible_upperStar_of_inv e.hom e.inv e.hom_inv_id
      e.inv_hom_id u.simple
  have data := t.data
  rw [h.record, eq] at data
  refine ⟨⟨_, .det _ _ data hg, fun _ => rfl, .inl rfl⟩, ?_, ex, ?_, ?_⟩
  · rw [ef]
    exact u.pure.upperStar _
  · cases h with
    | perm _ _ _ ht _ => exact ht
  rw [ef, permutation_trace hq s.data.marks π e.hom ce stable, evalOpenLetter, evalDetLetter,
    sub_self]
  simp [torusL2, torusL2Sq]

end Permutation

end Paley.Arithmetic.AppendixAWeil
