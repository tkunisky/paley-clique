/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Arithmetic.Toolkit.SheafPairingAndChains
public import Paley.Arithmetic.Row5TwoUCollapse

/-!
# Ordinary insertions in Appendix C

On the full torus, deleting the diagonal letters leaves a partial permutation.
Its support controls both fixed points and the trace against a conference step.
For two different degrees with trivial total permutation, the two factors in the
sheaf pairing are the masked full circuit and the unmasked first permutation.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

noncomputable section

namespace Paley.Arithmetic.AppendixAOrdinary

open Matrix AppendixAAdmissible AppendixAS3 AppendixASheaf AppendixAL2 AppendixAColumnL2
open AppendixATameFourier MellinOnlyPathClassification Row5TwoUCollapse
open Paley.FreeProb.Row5FromMellinOnlyOpenWord

/-- Letters allowed between conference steps. -/
def IsOrdinaryGap (w : OpenPath) : Prop :=
  ∀ l ∈ w, match l with
    | .ordinary _ | .det (.mask _ _) | .det (.perm _) => True
    | _ => False

/-- Product of the mark permutations in matrix order. -/
def netPerm (w : OpenPath) : Equiv.Perm (Fin 3) :=
  (w.map fun l => match l with
    | .det (.perm π) => π
    | _ => 1).prod

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
variable (hq : Fintype.card K % 4 = 1)

local notation "q" => (Fintype.card K : ℝ)
local notation "N" => (Fintype.card Kˣ : ℝ)
local notation "M" => evalOpenPath K hq

private theorem gap_det {g : List DetLetter} (h : IsMaskPermWord g) :
    IsOrdinaryGap (g.map .det) := by
  intro l hl
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hl
  have := h a ha
  cases a <;> simp_all

private theorem gap_append {u v : OpenPath} (hu : IsOrdinaryGap u) (hv : IsOrdinaryGap v) :
    IsOrdinaryGap (u ++ v) :=
  fun l hl => (List.mem_append.mp hl).elim (hu l) (hv l)

private theorem bound_append (u v : OpenPath) :
    openPathNormBound (u ++ v) = openPathNormBound u * openPathNormBound v := by
  simp [openPathNormBound]

private theorem row (w : OpenPath) (hw : IsOrdinaryGap w) (x : Kˣ) :
    ∑ y, |M w x y| ≤ openPathNormBound w := by
  induction w generalizing x with
  | nil => simpa [openPathNormBound] using (rowBound_one (K := K) x)
  | cons a w ih =>
    have ha := hw a List.mem_cons_self
    have hb : ∑ y, |evalOpenLetter K hq a x y| ≤ openLetterNormBound a := by
      cases a with
      | mellin => contradiction
      | det l =>
        cases l with
        | confStep => contradiction
        | mask b c => exact rowBound_maskMat b c x
        | perm π => exact rowBound_permTorusMat π x
      | ordinary d =>
        have hh : |torusVertexV K x / 2| ≤ 1 := by
          rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          linarith [abs_torusVertexV_le_two hq x]
        have hu := abs_chebyshev_U_eval_le (d - 1) hh
        rw [show d - 1 + 1 = max d 1 by omega] at hu
        simpa [evalOpenLetter, ordinaryOp, diagonal_apply, apply_ite abs,
          openLetterNormBound] using hu
    have ht : IsOrdinaryGap w := fun l hl => hw l (List.mem_cons_of_mem _ hl)
    let A := evalOpenLetter K hq a
    calc
      _ ≤ ∑ y, ∑ z, |A x z| * |M w z y| := by
        refine Finset.sum_le_sum fun y _ => ?_
        rw [evalOpenPath, Matrix.mul_apply]
        simpa only [abs_mul] using Finset.abs_sum_le_sum_abs
          (fun z => A x z * M w z y) Finset.univ
      _ = ∑ z, |A x z| * ∑ y, |M w z y| := by
        rw [Finset.sum_comm]
        simp_rw [Finset.mul_sum]
      _ ≤ ∑ z, |A x z| * openPathNormBound w :=
        Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (ih ht z) (abs_nonneg _)
      _ ≤ _ := by
        rw [← Finset.sum_mul]
        exact (mul_le_mul_of_nonneg_right hb (openPathNormBound_le w).1).trans_eq
          (by simp [openPathNormBound])

private theorem support (w : OpenPath) (hw : IsOrdinaryGap w) (x y : Kˣ)
    (h : M w x y ≠ 0) :
    Spectral.pgl2Act (Quartet.permPGL (netPerm w)) (some (y : K)) = some (x : K) := by
  induction w generalizing x with
  | nil =>
    simp [Matrix.one_apply] at h
    simp [netPerm, pgl2Act_permPGL_one, h]
  | cons a w ih =>
    have ha := hw a List.mem_cons_self
    have ht : IsOrdinaryGap w := fun l hl => hw l (List.mem_cons_of_mem _ hl)
    rw [evalOpenPath, Matrix.mul_apply] at h
    obtain ⟨z, -, hz⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    obtain ⟨hz₁, hz₂⟩ := mul_ne_zero_iff.mp hz
    rw [show netPerm (a :: w) = netPerm [a] * netPerm w by simp [netPerm],
      pgl2Act_permPGL_mul, ih ht z hz₂]
    cases a with
    | mellin => contradiction
    | ordinary d =>
      have e : x = z := by
        by_contra hn
        exact hz₁ (by simp [evalOpenLetter, ordinaryOp, diagonal_apply_ne _ hn])
      simp [netPerm, pgl2Act_permPGL_one, e]
    | det l =>
      cases l with
      | confStep => contradiction
      | mask b c =>
        have e : x = z := by
          by_contra hn
          exact hz₁ (by simp [evalOpenLetter, evalDetLetter, maskMat, diagonal_apply_ne _ hn])
        simp [netPerm, pgl2Act_permPGL_one, e]
      | perm π =>
        simpa [evalOpenLetter, evalDetLetter, permTorusMat_apply, netPerm] using hz₁

private theorem entry (w : OpenPath) (hw : IsOrdinaryGap w) (x y : Kˣ) :
    |M w x y| ≤ openPathNormBound w :=
  (Finset.single_le_sum (fun z _ => abs_nonneg (M w x z)) (Finset.mem_univ y)).trans
    (row hq w hw x)

/-- Only the two possible fixed points can contribute, even at the puncture. -/
theorem abs_openPathNormTrace_ordinary_maskPerm_netPerm_ne_one_le
    {w : OpenPath} (hw : IsOrdinaryGap w) (hp : netPerm w ≠ 1) :
    |openPathNormTrace K hq w| ≤ 2 * openPathNormBound w / N := by
  rw [openPathNormTrace, abs_div, abs_of_nonneg (by positivity : 0 ≤ N), Matrix.trace]
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ x : Kˣ, permTorusMat K (netPerm w) x x * openPathNormBound w := by
      refine Finset.sum_le_sum fun x _ => ?_
      rw [diag_apply, permTorusMat_apply]
      split
      · simpa using entry hq w hw x x
      · next hn => simp [not_ne_iff.mp (mt (support hq w hw x x) hn)]
    _ ≤ _ := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (sum_permTorusMat_diag_le _ hp) (openPathNormBound_le w).1

/-- Arbitrary ordinary insertions and exactly one conference step. -/
theorem abs_openPathNormTrace_one_conf_le {u v : OpenPath}
    (hu : IsOrdinaryGap u) (hv : IsOrdinaryGap v) :
    |openPathNormTrace K hq (u ++ [.det .confStep] ++ v)| ≤
      openPathNormBound (u ++ [.det .confStep] ++ v) / Real.sqrt q := by
  rw [openPathNormTrace_append_comm, ← List.append_assoc, openPathNormTrace,
    evalOpenPath_append, abs_div, abs_of_nonneg (by positivity : 0 ≤ N)]
  have he : M [.det .confStep] = confTorusOp K := by
    simp [evalOpenPath, evalOpenLetter, evalDetLetter]
  rw [he, Matrix.trace, div_le_iff₀ (by positivity : 0 < N)]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _x : Kˣ, openPathNormBound (v ++ u) * (Real.sqrt q)⁻¹ := by
      refine Finset.sum_le_sum fun x _ => ?_
      rw [diag_apply, Matrix.mul_apply]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine le_trans ?_ (mul_le_mul_of_nonneg_right (row hq _ (gap_append hv hu) x)
        (by positivity : 0 ≤ (Real.sqrt q)⁻¹))
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun y _ => ?_
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (Row5ResidualSingleMellin.abs_confTorusOp_le hq y x)
        (abs_nonneg _)
    _ = _ := by
      simp [openPathNormBound, openLetterNormBound, div_eq_mul_inv]
      ring

/-- The conference diagonal vanishes on the entire torus. -/
theorem openPathNormTrace_one_conf_eq_zero {u v : OpenPath}
    (hu : IsOrdinaryGap u) (hv : IsOrdinaryGap v) (hp : netPerm (v ++ u) = 1) :
    openPathNormTrace K hq (u ++ [.det .confStep] ++ v) = 0 := by
  rw [openPathNormTrace_append_comm, ← List.append_assoc, openPathNormTrace,
    evalOpenPath_append, Matrix.trace]
  suffices (∑ x, (M (v ++ u) * M [.det .confStep]) x x) = 0 by rw [show
      (∑ x, diag (M (v ++ u) * M [.det .confStep]) x) = 0 from this, zero_div]
  refine Finset.sum_eq_zero fun x _ => ?_
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun y _ => ?_
  by_cases h : M (v ++ u) x y = 0
  · rw [h, zero_mul]
  have e := support hq _ (gap_append hv hu) x y h
  rw [hp, pgl2Act_permPGL_one, Option.some_inj] at e
  rw [Units.ext e]
  simp [evalOpenPath, evalOpenLetter, evalDetLetter, confTorusOp_apply_self hq]

/-- Two ordinary letters separated by arbitrary deterministic words. -/
def twoOrdinary (s t : ℕ) (g h : List DetLetter) : OpenPath :=
  [.ordinary (s + 1)] ++ g.map .det ++ [.ordinary (t + 1)] ++ h.map .det

variable {s t : ℕ} {g h : List DetLetter}

private theorem two_gap (hg : IsMaskPermWord g) (hh : IsMaskPermWord h) :
    IsOrdinaryGap (twoOrdinary s t g h) := by
  apply gap_append _ (gap_det hh)
  apply gap_append
  · exact gap_append (by simp [IsOrdinaryGap]) (gap_det hg)
  · simp [IsOrdinaryGap]

private theorem two_bound :
    openPathNormBound (twoOrdinary s t g h) = (s + 1 : ℝ) * (t + 1) := by
  rw [twoOrdinary, bound_append, bound_append, bound_append, openPathNormBound_map_det,
    openPathNormBound_map_det]
  simp [openPathNormBound, openLetterNormBound]

/-- This includes equal degrees. -/
theorem abs_openPathNormTrace_two_ordinary_perm_ne_one_le (s t : ℕ)
    (hg : IsMaskPermWord g) (hh : IsMaskPermWord h)
    (hp : netPerm (g.map .det ++ h.map .det) ≠ 1) :
    |openPathNormTrace K hq (twoOrdinary s t g h)| ≤ 2 * ((s + 1 : ℝ) * (t + 1)) / N := by
  rw [← two_bound (g := g) (h := h)]
  exact abs_openPathNormTrace_ordinary_maskPerm_netPerm_ne_one_le hq (two_gap hg hh)
    (by simpa [twoOrdinary, netPerm] using hp)

private def vertex (K : Type) [Field K] [Fintype K] [DecidableEq K] (s : ℕ) (x : Kˣ) :=
  (Polynomial.Chebyshev.U ℝ (s : ℤ)).eval (torusVertexV K x / 2)

private theorem ordinary_diag (s : ℕ) :
    ordinaryOp K (s + 1) = diagonal (vertex K s) := by
  simp [ordinaryOp, vertex]

private theorem pairing (hne : s ≠ t) (hg : IsMaskPermWord g) (hh : IsMaskPermWord h) :
    |npair (M (g.map .det) *ᵥ (ordinaryOp K (s + 1) *ᵥ yInd K))
      (M (h.map .det) *ᵥ (ordinaryOp K (t + 1) *ᵥ yInd K))| ≤
      (s + 1 : ℝ) * (t + 1) * Real.sqrt q / N := by
  let : Fact (ringChar K ≠ 2) := ⟨Paley.Basic.ringChar_ne_two_of_card_mod_four hq⟩
  obtain ⟨ι⟩ := PadicAlgCl.nonempty_ringHom_complex 2
  have H := abs_npair_realTrace_word_normSymPower_le (K := K) ι hne g h
  rw [realTrace_openMaskPermSheaf hq ι _ g hg, realTrace_openMaskPermSheaf hq ι _ h hh,
    realTrace_normSymPower ι s hq, realTrace_normSymPower ι t hq, mulVec_smul, mulVec_smul] at H
  have scale (a b : ℝ) (u v : Kˣ → ℝ) :
      npair (a • u) (b • v) = a * b * npair u v := by
    simp only [npair, Pi.smul_apply, smul_eq_mul, ← mul_assoc, mul_right_comm (a * _) b]
    simp only [mul_assoc, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intros
    ring
  simpa only [scale, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul] using H

private theorem circuit (w : OpenPath) (hw : IsOrdinaryGap w) (hp : netPerm w = 1)
    (u : Kˣ → ℝ) (x : Kˣ) : (M w *ᵥ u) x = M w x x * u x := by
  rw [mulVec, dotProduct, Finset.sum_eq_single x]
  · intro y _ hy
    have h : M w x y = 0 := by
      by_contra hn
      have e := support hq w hw x y hn
      rw [hp, pgl2Act_permPGL_one, Option.some_inj] at e
      exact hy (Units.ext e)
    rw [h, zero_mul]
  · simp

private theorem pull (w : OpenPath) (hw : IsOrdinaryGap w) (x y : Kˣ)
    (hxy : M w x y ≠ 0) (hx : (x : K) ≠ 1) (t : ℕ) :
    (permTorusMat K (netPerm w) *ᵥ (ordinaryOp K (t + 1) *ᵥ yInd K)) x = vertex K t y := by
  have e := support hq w hw x y hxy
  have hy : (y : K) ∉ LegendreSheaf.punctures K := by
    intro hm
    have h := (isMark_pgl2Act_iff (netPerm w) _).mpr ((isMark_some_iff_mem_punctures _).mpr hm)
    rw [e] at h
    exact not_mem_punctures_of_ne_one hx ((isMark_some_iff_mem_punctures _).mp h)
  rw [mulVec, dotProduct, Finset.sum_eq_single y]
  · rw [permTorusMat_apply, ite_eq_left e, one_mul, ordinary_diag, mulVec_diagonal, yInd,
      ite_eq_right hy, mul_one]
  · intro z _ hz
    rw [permTorusMat_apply, ite_eq_right, zero_mul]
    intro he
    exact hz (Units.ext (Option.some_inj.mp
      ((Spectral.pgl2Act_bijective _).1 (he.trans e.symm))))
  · simp

private theorem diagonal_pair (hg : IsMaskPermWord g) (hh : IsMaskPermWord h)
    (hp : netPerm (g.map .det ++ h.map .det) = 1) (s t : ℕ) (x : Kˣ) :
    (M ((g ++ h).map .det) *ᵥ (ordinaryOp K (s + 1) *ᵥ yInd K)) x *
      (permTorusMat K (netPerm (g.map .det)) *ᵥ (ordinaryOp K (t + 1) *ᵥ yInd K)) x =
      if x = 1 then 0 else M (twoOrdinary s t g h) x x := by
  rw [List.map_append, circuit hq _ (gap_append (gap_det hg) (gap_det hh)) hp,
    ordinary_diag s, mulVec_diagonal, yInd]
  by_cases hx : x = 1
  · simp [hx, LegendreSheaf.punctures]
  have hx' : (x : K) ≠ 1 := fun e => hx (Units.ext e)
  rw [ite_eq_right hx, ite_eq_right (not_mem_punctures_of_ne_one hx'), mul_one,
    twoOrdinary, evalOpenPath_append, evalOpenPath_append, evalOpenPath_append,
    evalOpenPath_append, evalOpenPath_singleton_ordinary, evalOpenPath_singleton_ordinary,
    ordinary_diag, ordinary_diag, Matrix.mul_apply, Matrix.mul_apply,
    Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases he : M (g.map .det) x y = 0
  · simp [he]
  rw [← ordinary_diag, pull hq _ (gap_det hg) x y he hx']
  ring

private theorem pair_bound (hne : s ≠ t) (hg : IsMaskPermWord g) (hh : IsMaskPermWord h)
    (hp : netPerm (g.map .det ++ h.map .det) = 1) :
    |openPathNormTrace K hq (twoOrdinary s t g h)| ≤
      ((s + 1 : ℝ) * (t + 1) * Real.sqrt q + (s + 1) * (t + 1)) / N := by
  have hg' : IsMaskPermWord (g ++ h) :=
    fun l hl => (List.mem_append.mp hl).elim (hg l) (hh l)
  have hp' : IsMaskPermWord [.perm (netPerm (g.map .det))] := by simp [IsMaskPermWord]
  have H := pairing hq hne hg' hp'
  rw [show M ([DetLetter.perm (netPerm (g.map .det))].map .det) =
      permTorusMat K (netPerm (g.map .det)) by
        simp [evalOpenPath, evalOpenLetter, evalDetLetter], npair, ← div_eq_inv_mul,
    abs_div, abs_of_nonneg (by positivity : 0 ≤ N)] at H
  simp_rw [diagonal_pair hq hg hh hp s t] at H
  let A := M (twoOrdinary s t g h)
  have he : A.trace = (∑ x, if x = 1 then 0 else A x x) + A 1 1 := by
    have he : (∑ x, if x = (1 : Kˣ) then A x x else 0) = A 1 1 := by simp
    rw [Matrix.trace, ← he, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [diag_apply]
    split <;> simp
  have hb := entry hq _ (two_gap (s := s) (t := t) hg hh) 1 1
  rw [two_bound] at hb
  rw [openPathNormTrace, abs_div, abs_of_nonneg (by positivity : 0 ≤ N), he]
  exact div_le_div_of_nonneg_right ((abs_add_le _ _).trans
    (add_le_add ((div_le_div_iff_of_pos_right (by positivity : 0 < N)).mp H) hb))
    (by positivity)

/-- Distinct degrees cancel for every pair of gaps. Exponent zero is allowed. -/
theorem abs_openPathNormTrace_two_ordinary_ne_le (hne : s ≠ t)
    (hg : IsMaskPermWord g) (hh : IsMaskPermWord h) :
    |openPathNormTrace K hq (twoOrdinary s t g h)| ≤
      2 * ((s + 1 : ℝ) * (t + 1)) / Real.sqrt q := by
  by_cases hp : netPerm (g.map .det ++ h.map .det) = 1
  · refine (pair_bound hq hne hg hh hp).trans ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity), AppendixAMellinStep.card_units_real hq]
    have h₅ := AppendixAMellinStep.five_le_card hq
    have hs := Real.sq_sqrt (show 0 ≤ q by positivity)
    have hl : Real.sqrt q ^ 2 + Real.sqrt q ≤ 2 * (q - 1) := by
      nlinarith [sq_nonneg (Real.sqrt q - 2)]
    convert mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ (s + 1 : ℝ) * (t + 1)) using 1
    · ring
    · ring
  · exact (abs_openPathNormTrace_two_ordinary_perm_ne_one_le hq s t hg hh hp).trans
      (div_le_div_of_nonneg_left (by positivity) (by positivity) (sqrt_card_le_card_units hq))


/-- The three terminal cases, before cyclic rotation. -/
inductive OrdinaryTerminal : OpenPath → Prop
  | fixed {w} : IsOrdinaryGap w → netPerm w ≠ 1 → OrdinaryTerminal w
  | single {u v} : IsOrdinaryGap u → IsOrdinaryGap v →
      OrdinaryTerminal (u ++ [.det .confStep] ++ v)
  | pair {s t : ℕ} {g h : List DetLetter} : s ≠ t → IsMaskPermWord g → IsMaskPermWord h →
      OrdinaryTerminal (twoOrdinary s t g h)

private theorem terminal {w : OpenPath} (hw : OrdinaryTerminal w) :
    |openPathNormTrace K hq w| ≤ 2 * openPathNormBound w / Real.sqrt q := by
  cases hw with
  | fixed hg hp =>
    have := openPathNormBound_nonneg w
    exact (abs_openPathNormTrace_ordinary_maskPerm_netPerm_ne_one_le hq hg hp).trans
      (div_le_div_of_nonneg_left (by positivity) (by positivity) (sqrt_card_le_card_units hq))
  | single hu hv =>
    refine (abs_openPathNormTrace_one_conf_le hq hu hv).trans ?_
    exact div_le_div_of_nonneg_right (le_mul_of_one_le_left
      (openPathNormBound_nonneg _) (by norm_num)) (by positivity)
  | pair hne hg hh =>
    rw [two_bound]
    exact abs_openPathNormTrace_two_ordinary_ne_le hq hne hg hh

private theorem rotated {w : OpenPath} (hw : RotClosure OrdinaryTerminal w) :
    |openPathNormTrace K hq w| ≤ 2 * openPathNormBound w / Real.sqrt q := by
  obtain ⟨u, v, rfl, ht⟩ := hw
  rw [openPathNormTrace_append_comm, bound_append, mul_comm (openPathNormBound u),
    ← bound_append]
  exact terminal hq ht

/-- The direct rewrite estimate keeps the actual number of steps, with no size restriction. -/
theorem abs_openPathNormTrace_ordinary_collapse_le {n : ℕ} (hs : CollapseSteps n g h)
    (u v : OpenPath) (ht : RotClosure OrdinaryTerminal (u ++ h.map .det ++ v)) :
    |openPathNormTrace K hq (u ++ g.map .det ++ v)| ≤
      3 * n * openPathNormBound u * openPathNormBound v / (q - 1) +
        2 * openPathNormBound (u ++ h.map .det ++ v) / Real.sqrt q := by
  refine le_trans ?_ (add_le_add (abs_openPathNormTrace_sub_le_of_collapseSteps hq hs u v)
    (rotated hq ht))
  have tri (a b : ℝ) : |a| ≤ |a - b| + |b| := by
    simpa only [sub_add_cancel] using abs_add_le (a - b) b
  exact tri _ _

open Paley.FreeProb.Row5DetRuleAndCenterComplete

/-- Mask with the given Klein label. -/
def maskLetter (a : Fin 4) : DetLetter :=
  .mask (fin4ToMask a).1 (fin4ToMask a).2

/-- Spell out the normal form so the terminal tests can be applied directly. -/
def normalGap (f : DetNormalForm) : List DetLetter :=
  f.confWord.flatMap (fun a => [maskLetter a, .confStep, maskLetter a]) ++
    [maskLetter f.mask, .perm f.perm]

private theorem eval_normalGap (f : DetNormalForm) :
    M ((normalGap f).map .det) = nfMat K f := by
  have e (l : List (Fin 4)) :
      M ((l.flatMap fun a => [maskLetter a, .confStep, maskLetter a]).map .det) =
        confWordMat K l := by
    induction l with
    | nil => simp [confWordMat]
    | cons a l ih =>
      rw [List.flatMap_cons, List.map_append, evalOpenPath_append, ih]
      simp [evalOpenPath, evalOpenLetter, evalDetLetter, maskLetter, confWordMat,
        confLetter, maskOf, Matrix.mul_assoc]
  rw [normalGap, List.map_append, evalOpenPath_append, e]
  simp [evalOpenPath, evalOpenLetter, evalDetLetter, maskLetter, nfMat, maskOf, Matrix.mul_assoc]

/-- Reduce disjoint deterministic blocks independently. Normalizing the output removes
any dependence on the length of the derivation or of intermediate words. -/
inductive OrdinaryReduction : OpenPath → OpenPath → Prop
  | refl (w) : OrdinaryReduction w w
  | block {g h : List DetLetter} {n : ℕ} : CollapseSteps n g h →
      OrdinaryReduction (g.map .det) ((normalGap (detNormalForm h)).map .det)
  | shorter {g h : List DetLetter} {n : ℕ} : CollapseSteps n g h → h.length ≤ g.length →
      OrdinaryReduction (g.map .det) (h.map .det)
  | append {u v x y} : OrdinaryReduction u x → OrdinaryReduction v y →
      OrdinaryReduction (u ++ v) (x ++ y)

private theorem reduction_bound {w v : OpenPath} (hr : OrdinaryReduction w v) :
    openPathNormBound v = openPathNormBound w := by
  induction hr with
  | refl => rfl
  | block | shorter => simp only [openPathNormBound_map_det]
  | append _ _ ih ik => rw [bound_append, bound_append, ih, ik]

private theorem reduction_near {w v : OpenPath} (hr : OrdinaryReduction w v) :
    Near (M w) (M v) (44 * (wordComplexity w : ℝ) ^ 2 * openPathNormBound w) := by
  induction hr with
  | refl w =>
    have := openPathNormBound_nonneg w
    exact (Near.of_eq rfl).mono (by positivity)
  | @block g h n hs =>
    rw [eval_normalGap, ← detNormalForm_eq_of_collapseSteps hs, wordComplexity_map_det,
      openPathNormBound_map_det, mul_one]
    exact (near_evalDetPath_nfMat hq g).mono (by gcongr; norm_num)
  | @shorter g h n hs hl =>
    have he := near_evalDetPath_nfMat hq h
    rw [← detNormalForm_eq_of_collapseSteps hs] at he
    rw [wordComplexity_map_det, openPathNormBound_map_det, mul_one]
    refine ((near_evalDetPath_nfMat hq g).trans he.symm).mono ?_
    have : (h.length : ℝ) ^ 2 ≤ (g.length : ℝ) ^ 2 := by gcongr
    linarith
  | @append u v x y hu _ ih ik =>
    rw [evalOpenPath_append, evalOpenPath_append, wordComplexity_append, bound_append]
    refine ((ih.mul_right (matOpNormLe_evalOpenPath_uncond hq v)).trans
      (ik.mul_left (matOpNormLe_evalOpenPath_uncond hq x))).mono ?_
    rw [reduction_bound hu, Nat.cast_add]
    have := openPathNormBound_nonneg u
    have := openPathNormBound_nonneg v
    apply sub_nonneg.mp
    ring_nf
    positivity


/-- Terminal words and their reductions, with arbitrary cuts before and after reduction. -/
def IsClosedOrdinaryPath : OpenPath → Prop :=
  RotClosure fun w => ∃ v, OrdinaryReduction w v ∧ RotClosure OrdinaryTerminal v

/-- Uniform bound in the original complexity, independent of all rewrite lengths. -/
theorem abs_openPathNormTrace_closedOrdinary_le {w : OpenPath} (hw : IsClosedOrdinaryPath w) :
    |openPathNormTrace K hq w| ≤
      (44 * (wordComplexity w : ℝ) ^ 2 + 2) * openPathNormBound w / Real.sqrt q := by
  obtain ⟨a, b, rfl, v, hr, ht⟩ := hw
  rw [openPathNormTrace_append_comm, wordComplexity_append_comm, bound_append,
    mul_comm (openPathNormBound a), ← bound_append]
  let w := b ++ a
  have he := NonRetainedDetSheafPush.abs_trace_sub_le_of_near (reduction_near hq hr)
  have hb := rotated hq ht
  rw [reduction_bound hr] at hb
  have hd : |openPathNormTrace K hq w - openPathNormTrace K hq v| ≤
      44 * (wordComplexity w : ℝ) ^ 2 * openPathNormBound w / Real.sqrt q := by
    rw [openPathNormTrace, openPathNormTrace, ← sub_div, abs_div, Nat.abs_cast]
    exact (div_le_div_of_nonneg_right he (by positivity)).trans
      (div_le_div_of_nonneg_left ((abs_nonneg _).trans he) (by positivity)
        (sqrt_card_le_card_units hq))
  rw [add_mul, add_div]
  refine le_trans ?_ (add_le_add hd hb)
  simpa only [sub_add_cancel] using abs_add_le
    (openPathNormTrace K hq w - openPathNormTrace K hq v) (openPathNormTrace K hq v)

/-- Cancellation with constants 46 and 256 for the combined family. -/
theorem openWordCancellationOn_closedOrdinary : OpenWordCancellationOn IsClosedOrdinaryPath := by
  refine ⟨46, 256, by norm_num, by norm_num, ?_⟩
  intro w hw F _ _ _ hq _
  refine (abs_openPathNormTrace_closedOrdinary_le hq hw).trans ?_
  apply div_le_div_of_nonneg_right _ (by positivity)
  let L := wordComplexity w
  have hL : (L : ℝ) ≤ 2 ^ L := by exact_mod_cast (Nat.lt_two_pow_self (n := L)).le
  have h₁ : (1 : ℝ) ≤ 4 ^ L := one_le_pow₀ (by norm_num)
  have h₂ : (L : ℝ) ^ 2 ≤ 4 ^ L := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, mul_comm, pow_mul]
    gcongr
  calc
    _ ≤ (46 * 4 ^ L) * 64 ^ L :=
      mul_le_mul (by change 44 * (L : ℝ) ^ 2 + 2 ≤ _; linarith)
        (openPathNormBound_le w).2 (openPathNormBound_nonneg w) (by positivity)
    _ = _ := by rw [mul_assoc, ← mul_pow]; norm_num [L]

/-- Every rotation of the two-insertion family. -/
def IsTwoOrdinaryNe : OpenPath → Prop :=
  RotClosure fun w => ∃ s t g h, s ≠ t ∧ IsMaskPermWord g ∧ IsMaskPermWord h ∧
    w = twoOrdinary s t g h

theorem openWordCancellationOn_twoOrdinaryNe : OpenWordCancellationOn IsTwoOrdinaryNe := by
  apply openWordCancellationOn_rotClosure
  refine ⟨2, 64, by norm_num, by norm_num, ?_⟩
  rintro w ⟨s, t, g, h, hne, hg, hh, rfl⟩ F _ _ _ hq _
  refine (terminal hq (.pair hne hg hh)).trans ?_
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (openPathNormBound_le _).2 (by norm_num)) (by positivity)

private theorem closed_terminal {w} (hw : OrdinaryTerminal w) : IsClosedOrdinaryPath w :=
  RotClosure.self ⟨w, .refl w, RotClosure.self hw⟩

theorem closed_one_conf_example :
    IsClosedOrdinaryPath [.ordinary 2, .det (.mask false true), .det .confStep,
      .det (.perm permRj), .ordinary 3] :=
  closed_terminal (.single (u := [.ordinary 2, .det (.mask false true)])
    (v := [.det (.perm permRj), .ordinary 3]) (by simp [IsOrdinaryGap])
    (by simp [IsOrdinaryGap]))

theorem closed_two_ordinary_example :
    IsClosedOrdinaryPath [.ordinary 2, .det (.perm permRr), .ordinary 3, .det (.perm permRr)] :=
  closed_terminal (.pair (s := 1) (t := 2) (g := [.perm permRr]) (h := [.perm permRr])
    (by decide) (by simp [IsMaskPermWord]) (by simp [IsMaskPermWord]))

private theorem normal_zero (hh : IsMaskPermWord h) :
    (detNormalForm h).confWord = [] := by
  have he : confCount h = 0 := by
    induction h with
    | nil => rfl
    | cons a h ih =>
      have hn := hh a List.mem_cons_self
      have ht := ih (fun l hl => hh l (List.mem_cons_of_mem _ hl))
      cases a <;> simp_all [confCount]
  exact List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero (he ▸ length_confWord_le h))

private theorem normal_mask (hh : IsMaskPermWord h) :
    IsMaskPermWord (normalGap (detNormalForm h)) := by
  simp [normalGap, normal_zero hh, maskLetter, IsMaskPermWord]

private theorem perm_det (h : List DetLetter) :
    (detNormalForm h).perm = netPerm (h.map .det) := by
  induction h with
  | nil => rfl
  | cons a h ih =>
    cases a <;> simp [detNormalForm, detNormalFormMul, detNormalFormOfLetter, ih, netPerm]

/-- The two deterministic gaps may collapse independently, in any number of steps. -/
theorem closed_two_ordinary_of_collapse {g' h' : List DetLetter} {m n : ℕ}
    (hne : s ≠ t) (hg : CollapseSteps m g g') (hh : CollapseSteps n h h')
    (hg' : IsMaskPermWord g') (hh' : IsMaskPermWord h') :
    IsClosedOrdinaryPath (twoOrdinary s t g h) := by
  apply RotClosure.self
  refine ⟨_, .append (.append (.append (.refl _) (.block hg)) (.refl _)) (.block hh), ?_⟩
  exact RotClosure.self (.pair hne (normal_mask hg') (normal_mask hh'))

/-- Reduction to a mask and permutation gap in an arbitrary ordinary context. -/
theorem closed_fixed_of_collapse {u v : OpenPath} {n : ℕ} (hu : IsOrdinaryGap u)
    (hv : IsOrdinaryGap v) (hs : CollapseSteps n g h) (hh : IsMaskPermWord h)
    (hp : netPerm (u ++ h.map .det ++ v) ≠ 1) :
    IsClosedOrdinaryPath (u ++ g.map .det ++ v) := by
  apply RotClosure.self
  refine ⟨_, .append (.append (.refl u) (.block hs)) (.refl v), RotClosure.self
    (.fixed (gap_append (gap_append hu (gap_det (normal_mask hh))) hv) ?_)⟩
  simpa [normalGap, normal_zero hh, netPerm, maskLetter, perm_det] using hp

private theorem normal_single (hc : confCount h = 1) :
    ∃ a, (detNormalForm h).confWord = [a] := by
  induction h with
  | nil => contradiction
  | cons l h ih =>
    cases l with
    | confStep =>
      have he : (detNormalForm h).confWord = [] := by
        have hc : confCount h = 0 := Nat.succ.inj hc
        exact List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero (hc ▸ length_confWord_le h))
      simp [detNormalForm, detNormalFormMul, detNormalFormOfLetter, he,
        AppendixACofactor.reduceWord, AppendixACofactor.reduceStep]
    | mask b c =>
      obtain ⟨a, ha⟩ := ih hc
      simp [detNormalForm, detNormalFormMul, detNormalFormOfLetter, ha,
        AppendixACofactor.reduceWord, AppendixACofactor.reduceStep]
    | perm π =>
      obtain ⟨a, ha⟩ := ih hc
      simp [detNormalForm, detNormalFormMul, detNormalFormOfLetter, ha,
        AppendixACofactor.reduceWord, AppendixACofactor.reduceStep]

/-- Reduction to one conference step in an arbitrary ordinary context. -/
theorem closed_single_of_collapse {u v : OpenPath} {n : ℕ} (hu : IsOrdinaryGap u)
    (hv : IsOrdinaryGap v) (hs : CollapseSteps n g h) (hc : confCount h = 1) :
    IsClosedOrdinaryPath (u ++ g.map .det ++ v) := by
  apply RotClosure.self
  refine ⟨_, .append (.append (.refl u) (.block hs)) (.refl v), RotClosure.self ?_⟩
  obtain ⟨a, ha⟩ := normal_single hc
  let f := detNormalForm h
  have hl : IsOrdinaryGap (u ++ [.det (maskLetter a)]) :=
    gap_append hu (by simp [IsOrdinaryGap, maskLetter])
  have hr : IsOrdinaryGap
      ([.det (maskLetter a), .det (maskLetter f.mask), .det (.perm f.perm)] ++ v) :=
    gap_append (by simp [IsOrdinaryGap, maskLetter]) hv
  simpa [normalGap, ha, f] using OrdinaryTerminal.single hl hr

theorem closed_collapse_example :
    IsClosedOrdinaryPath [.ordinary 2, .det .confStep, .det (.perm permRr),
      .det .confStep, .ordinary 3] := by
  have hs : CollapseSteps 2 [.confStep, .perm permRr, .confStep] [.perm permRr] :=
    .step' [.confStep] [] .rConf rfl rfl
      (.step' [] [.perm permRr] (.base .conf) rfl rfl (.refl _))
  exact closed_two_ordinary_of_collapse (s := 1) (t := 2) (by decide) hs (.refl [])
    (by simp [IsMaskPermWord]) (by simp [IsMaskPermWord])

end Paley.Arithmetic.AppendixAOrdinary

end
