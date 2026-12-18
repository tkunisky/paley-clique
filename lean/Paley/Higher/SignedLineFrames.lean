/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.SignedLineTails
import all Paley.FreeProb.Rows7To12UnconditionalComparison
import all Paley.FreeProb.Rows7To12ModelComparisons
import all Paley.Arithmetic.Toolkit.AdmissiblePaths
import Mathlib.Tactic

/-!
# The six two-color lines

The same reindexing that averages the three mark choices in the signed test
gives the six lines, after including the other coset of the even masks.
Only a walk entirely along one of them can take its first letter back to
that line. The test below applies to the full tracial representation.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.Higher.SignedLines

open Paley.FreeProb Rows7To12ModelComparisonsPush Rows7To12UnconditionalComparisonPush
open Rows7To12FromOpenWordCascadePush
open Paley.Arithmetic hiding Tail
open AppendixAAdmissible Row5PunctureAndRuleCombinatorics Row5DetAndAltOpenPaths
open AmalgamatedCentering Paley.Tree
open scoped RealInnerProductSpace

noncomputable section

variable (ho : Rows6To23.OpenWordCancellationStmt)

open ChartToOpenPathComparison StabilizerStripping AppendixACofactor

abbrev Color := Fin 4
abbrev Axis := Fin 6
abbrev Marks := Equiv.Perm (Fin 3)

def maskLetters : Color → List DetLetter :=
  ![[], [.mask false true], [.mask true false], [.mask true true]]

def rot : Fin 3 → Marks := ![1, markRot₂, markRot₃]

def frame (a : Axis) : List DetLetter :=
  [.perm (rot ⟨a.val / 2, by omega⟩)⁻¹] ++ maskLetters (if a.val % 2 = 0 then 0 else 1)

def edge (i : Color) : List DetLetter := maskLetters i ++ [.confStep] ++ maskLetters i

def edges : List Color → List DetLetter
  | [] => []
  | i :: w => edge i ++ edges w

def act (f : List DetLetter) : Op ho := path ho (dets f)

def step (i : Color) : Op ho := act ho (edge i)

def travel (w : List Color) : Op ho := act ho (edges w)

theorem act_normal {f g : List DetLetter} (h : detNormalForm f = detNormalForm g) :
    act ho f = act ho g := det_eq ho h

theorem act_one : act ho [] = 1 := path_id ho

theorem act_append (f g : List DetLetter) :
    act ho (f ++ g) = act ho f * act ho g := by
  rw [act, dets, List.map_append, path_append]
  rfl

theorem act_adjoint (f : List DetLetter) (x y : Space ho) :
    ⟪act ho f x, y⟫ = ⟪x, act ho (detPathAdj f) y⟫ := by
  rw [act, path_dual, dets, OpenPath.adj_map_det]
  rfl

theorem act_cancel (f : List DetLetter) :
    act ho f * act ho (detPathAdj f) = 1 := by
  rw [← act_append, ← act_one ho]
  exact act_normal ho (detNormalForm_append_detPathAdj f)

theorem act_back (f : List DetLetter) :
    act ho (detPathAdj f) * act ho f = 1 := by
  simpa only [detPathAdj_involutive] using act_cancel ho (detPathAdj f)

theorem act_inner (f : List DetLetter) (x y : Space ho) :
    ⟪act ho f x, act ho f y⟫ = ⟪x, y⟫ := by
  rw [act_adjoint, ← mul_apply_eq_comp, act_back, one_apply_eq_self]

theorem act_inverse (f : List DetLetter) (x : Space ho) :
    act ho (detPathAdj f) (act ho f x) = x := by
  rw [← mul_apply_eq_comp, act_back, one_apply_eq_self]

theorem act_forward (f : List DetLetter) (x : Space ho) :
    act ho f (act ho (detPathAdj f) x) = x := by
  rw [← mul_apply_eq_comp, act_cancel, one_apply_eq_self]

theorem travel_nil : travel ho [] = 1 := act_one ho

theorem travel_cons (i : Color) (w : List Color) :
    travel ho (i :: w) = step ho i * travel ho w := act_append ho _ _

theorem step_sq (i : Color) : step ho i * step ho i = 1 := S_sq ho i

theorem step_twice (i : Color) (x : Space ho) : step ho i (step ho i x) = x := by
  rw [← mul_apply_eq_comp, step_sq, one_apply_eq_self]

theorem step_symm (i : Color) : SymOp (step ho i) := S_symm ho i

theorem step_inner (i : Color) (x y : Space ho) :
    ⟪step ho i x, step ho i y⟫ = ⟪x,y⟫ := act_inner ho _ _ _

theorem edge_nf (i : Color) : detNormalForm (edge i) = ⟨[i], 0, 1⟩ := step_nf i

theorem edges_nf {w : List Color} (hw : Arithmetic.ReducedWord w) :
    detNormalForm (edges w) = ⟨w, 0, 1⟩ := by
  have h (u : List Color) : edges u = steps u := by
    induction u with
    | nil => rfl
    | cons i v ih => rw [edges, steps, ih]; rfl
  rw [h]
  exact walk_nf hw

theorem frame_gap (a : Axis) : inMaskPermGap (frame a) := by
  fin_cases a <;> rfl

theorem frames_separate (a b : Axis) :
    (let u := detNormalForm (detPathAdj (frame a) ++ frame b)
     u.perm 2 = 2 ∧ (u.mask = 0 ∨ u.mask = 2)) ↔ a = b := by
  revert a b
  decide +kernel

/-- Every element of the finite group determines one of the six lines. -/
theorem frame_cover (g : List DetLetter) (hg : inMaskPermGap g) :
    ∃ a, inPairStabGap (detPathAdj (frame a) ++ g) := by
  have h : ∀ (m : Color) (π : Marks), ∃ a : Axis,
      let u := detNormalFormMul (detNormalForm (detPathAdj (frame a))) ⟨[], m, π⟩
      u.perm 2 = 2 ∧ (u.mask = 0 ∨ u.mask = 2) := by decide +kernel
  obtain ⟨a, ha⟩ := h (detNormalForm g).mask (detNormalForm g).perm
  refine ⟨a, ?_⟩
  have e : detNormalForm g = ⟨[], (detNormalForm g).mask, (detNormalForm g).perm⟩ := by
    rw [← show (detNormalForm g).confWord = [] from hg]
  rw [inPairStabGap, detNormalForm_append, e]
  refine ⟨ha.1, ha.2, ?_⟩
  have h₀ := (inMaskPermGap_detPathAdj_iff _).mpr (frame_gap a)
  simp only [detNormalFormMul, show (detNormalForm (detPathAdj (frame a))).confWord = [] from h₀,
    List.map_nil, List.append_nil]
  rfl

def pull (a : Axis) (i : Color) : Color :=
  let f := detNormalForm (detPathAdj (frame a))
  xorFin4 f.mask (actConf f.perm i)

def Along (a : Axis) (i : Color) : Prop := letterSign (pull a i) 1 = 0

instance (a : Axis) (i : Color) : Decidable (Along a i) :=
  inferInstanceAs (Decidable (letterSign (pull a i) 1 = 0))

theorem axis_stabilizer (a b : Axis) {w : List Color} (hw : Arithmetic.ReducedWord w) :
    inPairStabGap (detPathAdj (frame a) ++ edges w ++ frame b) ↔
      a = b ∧ ∀ i ∈ w, Along a i := by
  let f := detNormalForm (detPathAdj (frame a))
  let g := detNormalForm (frame b)
  have hf : f.confWord = [] := (inMaskPermGap_detPathAdj_iff _).mpr (frame_gap a)
  have hg : g.confWord = [] := frame_gap b
  have eq : detNormalForm (edges w ++ frame b) = ⟨w, g.mask, g.perm⟩ := by
    rw [detNormalForm_append, edges_nf hw]
    change detNormalFormMul _ g = _
    simp only [detNormalFormMul, hg, List.map_nil, List.append_nil, reduceWord_eq_of_reduced hw,
      actMask_one, xorFin4_zero_left, one_mul]
  have hp : Function.Injective (pull a) :=
    (xorFin4_injective f.mask).comp (actConf_injective f.perm)
  have e : reduceWord (f.confWord ++ w.map (pull a)) = w.map (pull a) := by
    rw [hf, List.nil_append, ← reduceWord_map_bijective _ hp, reduceWord_eq_of_reduced hw]
  have hm := frames_separate a b
  rw [detNormalForm_append] at hm
  rw [inPairStabGap, List.append_assoc, detNormalForm_append, eq, ← and_assoc]
  apply and_congr hm
  change stripStabilizer 1 0 (reduceWord (f.confWord ++ w.map (pull a))) = [] ↔ _
  rw [e, stripStabilizer_eq_nil_iff]
  simp only [List.forall_mem_map, Along]

theorem edge_stabilizer {a : Axis} {i : Color} (hi : Along a i) :
    inPairStabGap (detPathAdj (frame a) ++ edge i ++ frame a) := by
  simpa only [edges, List.append_nil] using
    (axis_stabilizer a a (w := [i]) ⟨by simp, trivial⟩).mpr ⟨rfl, by simpa using hi⟩

theorem frame_mask {m : Color} {π : Marks} :
    detNormalForm (maskLetters m ++ [.perm π]) = ⟨[], m, π⟩ := by
  have hm : detNormalForm (maskLetters m) = ⟨[], m, 1⟩ := by fin_cases m <;> rfl
  rw [detNormalForm_append, hm]
  have hp : detNormalForm [.perm π] = ⟨[], 0, π⟩ := by
    change detNormalFormMul ⟨[], 0, π⟩ detNormalFormOne = _
    exact detNormalFormMul_one_right _ trivial
  rw [hp]
  simp [detNormalFormMul, actMask_one, xorFin4_zero_right, reduceWord]

theorem act_decompose (f : List DetLetter) :
    ∃ (w : List Color) (g : List DetLetter), inMaskPermGap g ∧
      act ho f = travel ho w * act ho g := by
  let u := detNormalForm f
  refine ⟨u.confWord, maskLetters u.mask ++ [.perm u.perm], ?_, ?_⟩
  · rw [inMaskPermGap, frame_mask]
  · rw [travel, ← act_append]
    apply act_normal
    rw [detNormalForm_append, edges_nf (detNormalForm_reduced f), frame_mask]
    simp only [detNormalFormMul, List.map_nil, List.append_nil,
      reduceWord_eq_of_reduced (detNormalForm_reduced f), actMask_one, xorFin4_zero_left, one_mul]
    rfl

end

end Paley.Higher.SignedLines
