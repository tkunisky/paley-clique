/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Tree.FreeProductRealization
public import Paley.Tree.FourInvolutions
public import Paley.Quartet.ResolventEdge
import Mathlib.Data.Set.Finite.List
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Quadratic resolvent and the order interval argument

The branch Green function is radial even on the distinguished two-color line.
We compute the cosine series of the compressed inverse from its actual matrix elements.
The fixed point argument uses bounded real functions on an arbitrary nonempty set.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

noncomputable section

namespace Paley.FreeProb

open Paley.Tree Paley.Tree.Realization Real
open scoped RealInnerProductSpace ENNReal

section Parameters

/-- Spectral parameter after completing the square. -/
def radius (a w : ℝ) := √(1 / 4 + w / a)

/-- The smaller branch Green function. -/
def branch (r : ℝ) := (8 * r - 4 * √(4 * r ^ 2 - 3)) / 3

/-- Twice the diagonal of the line precision. -/
def line (r : ℝ) := (4 * r + √(4 * r ^ 2 - 3)) / 3

theorem radius_gt {a w : ℝ} (ha : 0 < a) (hw : a / 2 < w) :
    √3 / 2 < radius a w := by
  apply Real.lt_sqrt_of_sq_lt
  rw [div_pow, Real.sq_sqrt (by norm_num)]
  linarith [(lt_div_iff₀ ha).mpr (show 1 / 2 * a < w by linarith)]

variable {r : ℝ}

theorem radius_sq {a w : ℝ} (ha : 0 < a) (hw : a / 2 < w) :
    radius a w ^ 2 = 1 / 4 + w / a := by
  have hw0 : 0 < w := lt_trans (by positivity) hw
  exact Real.sq_sqrt (by positivity)

theorem branch_eq (hr : √3 / 2 < r) :
    0 < branch r ∧ r - 3 * branch r / 16 = 1 / branch r ∧
    r - branch r / 8 = line r / 2 ∧ 3 * (branch r / 4) ^ 2 < 1 := by
  obtain ⟨hd, he, hl⟩ := quadraticMajorant_branch_eq hr
  change branch r * (r - 3 * branch r / 16) = 1 at he
  have hr0 : 0 < r := lt_trans (by positivity) hr
  have hp : 0 < branch r := by
    unfold branch
    have h := (Real.sqrt_lt' (show 0 < 2 * r by positivity)).mpr
      (show 4 * r ^ 2 - 3 < (2 * r) ^ 2 by linarith)
    linarith
  refine ⟨hp, (eq_div_iff hp.ne').mpr (by rwa [mul_comm]), hl, ?_⟩
  have h : 0 < r - 3 * branch r / 8 := by
    unfold branch
    linarith [Real.sqrt_pos.2 hd]
  nlinarith [mul_pos hp h]

theorem line_precision (hr : √3 / 2 < r) (s : ℝ) :
    r - branch r / 8 - s / 2 = (line r - s) / 2 := by
  rw [(branch_eq hr).2.2.1]
  ring

theorem line_gt (hr : √3 / 2 < r) : 1 < line r := by
  have h : 3 / 2 < √3 := Real.lt_sqrt_of_sq_lt (by norm_num)
  unfold line
  linarith [Real.sqrt_nonneg (4 * r ^ 2 - 3)]

theorem decay (hr : √3 / 2 < r) :
    |branch r / 4| < 1 ∧ branch r / 4 = line r - √(line r ^ 2 - 1) := by
  obtain ⟨hp, he, hl, hb⟩ := branch_eq hr
  have h : branch r / 4 < 1 := by nlinarith
  refine ⟨abs_lt.mpr ⟨by linarith, h⟩, ?_⟩
  have hsq : line r ^ 2 - 1 = (line r - branch r / 4) ^ 2 := by
    linear_combination (eq_div_iff hp.ne').mp he - branch r * hl
  rw [hsq, Real.sqrt_sq (by linarith [line_gt hr])]
  ring

end Parameters

section Edges

private lemma goes_back (w : FreeFourInv) (c : Fin 4) :
    (rightMul w c).val.getLast? = some c ↔ w.val.getLast? ≠ some c := by
  by_cases h : w.val.getLast? = some c
  · have hlen : (rightMul w c).val.length < w.val.length := by
      have hn : w.val ≠ [] := by intro e; simp [e] at h
      simp only [rightMul, h, ↓reduceDIte, List.length_dropLast]
      have := List.length_pos_iff.mpr hn
      omega
    refine iff_of_false (fun k => ?_) (by simp [h])
    have e : (rightMul (rightMul w c) c).val.length = (rightMul w c).val.length - 1 := by
      rw [rightMul]
      simp only [k, ↓reduceDIte, List.length_dropLast]
    rw [rightMul_invol] at e
    omega
  · simp [rightMul, h]

private lemma colors (w : FreeFourInv) (a b : ℝ) :
    (∑ c : Fin 4, if w.val.getLast? = some c then a else b) =
      if w = rootWord then 4 * b else a + 3 * b := by
  by_cases h : w = rootWord
  · subst w
    rw [ite_eq_left rfl]
    simp [rootWord]
  have hn : w.val ≠ [] := fun e => h (Subtype.ext e)
  have he := List.getLast?_eq_getLast_of_ne_nil hn
  rw [ite_eq_right h]
  have e (c : Fin 4) :
      (if w.val.getLast? = some c then a else b) =
      (if w.val.getLast hn = c then a - b else 0) + b := by
    simp only [he, Option.some.injEq]
    split <;> ring
  simp_rw [e]
  rw [Finset.sum_add_distrib]
  simp
  ring

private lemma edge_sum_le (s : Finset FreeFourInv) (c : Fin 4) (f g : FreeFourInv → ℝ)
    (hg : ∀ w, 0 ≤ g w)
    (hle : ∀ w ∈ s, f w ≤ if rightMul w c ∈ s then g (rightMul w c) else 0) :
    ∑ w ∈ s, f w ≤ ∑ w ∈ s, g w := by
  refine (Finset.sum_le_sum hle).trans ?_
  rw [← Finset.sum_filter]
  let e := fun w => rightMul w c
  have hi : Function.Injective e := (show Function.Involutive e from
    fun w => rightMul_invol w c).injective
  rw [← Finset.sum_image (f := g) hi.injOn]
  apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun w _ _ => hg w)
  intro w hw
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hw
  exact (Finset.mem_filter.mp hv).2

private def cost (w : FreeFourInv) (c : Fin 4) (z : ℝ) :=
  if w.val.getLast? = some c then 3 * z ^ 2 else z ^ 2

private lemma edge_cost (u : Degree8.OuterFiber.Test) (c : Fin 4) (σ : ℝ) (hσ : σ ^ 2 = 1) :
    (∑ w ∈ u.support, 2 * √3 * σ * u w * u (rightMul w c)) ≤
      2 * ∑ w ∈ u.support, cost w c (u w) := by
  rw [two_mul (∑ w ∈ u.support, cost w c (u w)), ← sub_le_iff_le_add', ← Finset.sum_sub_distrib]
  apply edge_sum_le _ c
  · intro w
    unfold cost
    split <;> positivity
  intro w _
  split
  next =>
    unfold cost
    simp only [goes_back]
    have hs : (√3 * σ) ^ 2 = 3 := by rw [mul_pow, hσ, Real.sq_sqrt (by norm_num), mul_one]
    by_cases hw : w.val.getLast? = some c
    · simp only [hw, ↓reduceIte, ne_eq, not_true_eq_false]
      nlinarith only [sq_nonneg (√3 * σ * u w - u (rightMul w c)),
        congrArg (fun z => z * (u w) ^ 2) hs]
    · simp only [hw, ↓reduceIte, ne_eq, not_false_eq_true]
      nlinarith only [sq_nonneg (u w - √3 * σ * u (rightMul w c)),
        congrArg (fun z => z * (u (rightMul w c)) ^ 2) hs]
  next h =>
    rw [Finsupp.notMem_support_iff.mp h, mul_zero, sub_nonpos]
    unfold cost
    split <;> positivity

/-- The two signs of the tree form bound. On each undirected edge the child pays
three times the quadratic cost of the parent. The total cost per vertex is at most six. -/
theorem adjacency_bound (σ : ℝ) (hσ : σ ^ 2 = 1) (x : TreeH) :
    σ * ⟪x, X x⟫ ≤ √3 / 2 * ⟪x, x⟫ := by
  refine embed_dense.induction_on x (isClosed_le (by fun_prop) (by fun_prop)) ?_
  intro u
  rw [embed_inner, embed_norm]
  simp only [X_coord, embed_apply]
  have h := Finset.sum_le_sum (s := Finset.univ) (fun c _ => edge_cost u c σ hσ)
  rw [Finset.sum_comm, ← Finset.mul_sum, Finset.sum_comm (s := Finset.univ)] at h
  have hb (w : FreeFourInv) : (∑ c, cost w c (u w)) ≤ 6 * u w ^ 2 := by
    unfold cost
    rw [colors]
    split <;> nlinarith [sq_nonneg (u w)]
  replace h := h.trans (mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum (fun w _ => hb w)) (by norm_num))
  apply le_of_mul_le_mul_left _ (show 0 < 8 * √3 by positivity)
  simp only [← Finset.mul_sum, ← mul_assoc] at h ⊢
  simp only [Finset.mul_sum] at h ⊢
  rw [show 8 * √3 * (√3 / 2) = 12 by nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]]
  convert h using 1
  · apply Finset.sum_congr rfl
    intro w _
    apply Finset.sum_congr rfl
    intros
    ring
  · apply Finset.sum_congr rfl
    intros
    ring

/-- Signed linear precision. The sign minus gives the negative of the precision at `-r`. -/
def pencil (r σ : ℝ) : TreeH →L[ℝ] TreeH := r • 1 - σ • X

theorem pencil_unit {r σ : ℝ} (hr : √3 / 2 < r) (hσ : σ ^ 2 = 1) :
    IsUnit (pencil r σ) := by
  let T := pencil r σ
  have h : IsCoercive ((innerSL ℝ).comp T) := by
    refine ⟨_, sub_pos.mpr hr, fun x => ?_⟩
    change _ ≤ ⟪r • x - σ • X x, x⟫
    rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left, real_inner_comm x (X x),
      mul_assoc, ← sq, ← real_inner_self_eq_norm_sq]
    linarith [adjacency_bound σ hσ x]
  let U := h.continuousLinearEquivOfBilin
  have he (x : TreeH) : T x = U x :=
    h.unique_continuousLinearEquivOfBilin (v := x) (fun _ => rfl)
  refine isUnit_iff_exists.mpr ⟨U.symm.toContinuousLinearMap, ?_, ?_⟩
  · refine ContinuousLinearMap.ext fun x => ?_
    change T (U.symm x) = x
    rw [he, U.apply_symm_apply]
  · refine ContinuousLinearMap.ext fun x => ?_
    change U.symm (T x) = x
    rw [he, U.symm_apply_apply]

end Edges

section Kernel

/-- A ball contains the parent of each of its nonroot vertices. Summing over the four
colors therefore bounds the squared mass by the root term plus three scaled copies
of the mass and one extra scaled copy of the root. -/
theorem radial_mem {q : ℝ} (hq : 3 * q ^ 2 < 1) :
    Memℓp (fun w : FreeFourInv => q ^ w.val.length) 2 := by
  let f (w : FreeFourInv) := (q ^ w.val.length) ^ 2
  apply memℓp_gen' (C := (1 + q ^ 2) / (1 - 3 * q ^ 2))
  intro s
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs]
  let n := s.sup fun w => w.val.length
  have hf : {w : FreeFourInv | w.val.length ≤ n}.Finite :=
    (List.finite_length_le (Fin 4) n).preimage (f := fun w : FreeFourInv => w.val)
      (fun _ _ _ _ he => Subtype.ext he)
  let B := hf.toFinset
  have mem (w : FreeFourInv) : w ∈ B ↔ w.val.length ≤ n := hf.mem_toFinset
  have hs : s ⊆ B := fun w hw =>
    (mem w).mpr (Finset.le_sup (f := fun w : FreeFourInv => w.val.length) hw)
  refine (Finset.sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => sq_nonneg _)).trans ?_
  have he (c : Fin 4) :
      (∑ w ∈ B, if w.val.getLast? = some c then f w else 0) ≤
      ∑ w ∈ B, if w.val.getLast? = some c then 0 else q ^ 2 * f w := by
    apply edge_sum_le _ c
    · intro w; unfold f; split <;> positivity
    intro w hw
    by_cases h : w.val.getLast? = some c
    · have hp : rightMul w c ∈ B := by
        apply (mem _).mpr
        simp only [rightMul, h, ↓reduceDIte, List.length_dropLast]
        exact (Nat.sub_le ..).trans ((mem w).mp hw)
      have hlen : w.val.length = (rightMul w c).val.length + 1 := by
        have hn : w.val ≠ [] := by intro e; simp [e] at h
        have := List.length_pos_iff.mpr hn
        simp only [rightMul, h, ↓reduceDIte, List.length_dropLast]
        omega
      simp only [hp, goes_back, h, ↓reduceIte, ne_eq, not_true_eq_false, f]
      rw [hlen, pow_succ q, mul_pow, mul_comm]
    · rw [ite_eq_right h]
      unfold f
      split_ifs <;> positivity
  have ht := Finset.sum_le_sum (s := Finset.univ) (fun c _ => he c)
  rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ)] at ht
  simp_rw [colors] at ht
  have h0 : rootWord ∈ B := (mem _).mpr (Nat.zero_le n)
  have h1 (w : FreeFourInv) : (if w = rootWord then 4 * (0 : ℝ) else f w + 3 * 0) =
      f w - if w = rootWord then 1 else 0 := by
    split
    · subst w; simp [f, rootWord]
    · ring
  have h2 (w : FreeFourInv) :
      (if w = rootWord then 4 * (q ^ 2 * f w) else 0 + 3 * (q ^ 2 * f w)) =
      3 * q ^ 2 * f w + if w = rootWord then q ^ 2 else 0 := by
    split
    · subst w; simp [f, rootWord]; ring
    · ring
  simp only [h1, h2, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq',
    h0, ↓reduceIte, ← Finset.mul_sum] at ht
  change ∑ w ∈ B, f w ≤ _
  rw [le_div_iff₀ (by linarith : 0 < 1 - 3 * q ^ 2)]
  linarith

variable {r σ : ℝ}

/-- The signed Green column, with the same decay on all four branches. -/
def green (hr : √3 / 2 < r) (hσ : σ ^ 2 = 1) : TreeH :=
  (r - branch r / 4)⁻¹ • (⟨_, radial_mem (q := σ * (branch r / 4)) (by
    rw [mul_pow, hσ, one_mul]
    exact (branch_eq hr).2.2.2)⟩ : TreeH)

theorem green_coord (hr : √3 / 2 < r) (hσ : σ ^ 2 = 1) (w : FreeFourInv) :
    green hr hσ w = (r - branch r / 4)⁻¹ * (σ * (branch r / 4)) ^ w.val.length := rfl

private lemma recurrence (hr : √3 / 2 < r) :
    4 * r * (branch r / 4) = 1 + 3 * (branch r / 4) ^ 2 := by
  obtain ⟨hp, he, -⟩ := branch_eq hr
  linear_combination (eq_div_iff hp.ne').mp he

private lemma denom_pos (hr : √3 / 2 < r) : 0 < r - branch r / 4 := by
  have ht : √3 / 2 > 3 / 4 := by
    linarith [show 3 / 2 < √3 from Real.lt_sqrt_of_sq_lt (by norm_num)]
  nlinarith [(branch_eq hr).2.2.2]

private lemma neighbors (w : FreeFourInv) (hw : w ≠ rootWord) (z : ℝ) :
    (∑ c, z ^ (rightMul w c).val.length) =
      z ^ (w.val.length - 1) + 3 * z ^ (w.val.length + 1) := by
  have he := colors w (z ^ (w.val.length - 1)) (z ^ (w.val.length + 1))
  rw [ite_eq_right hw] at he
  rw [← he]
  apply Finset.sum_congr rfl
  intro c _
  by_cases h : w.val.getLast? = some c <;> simp [rightMul, h]

theorem pencil_green (hr : √3 / 2 < r) (hσ : σ ^ 2 = 1) :
    pencil r σ (green hr hσ) = treeBasis rootWord := by
  apply lp.ext
  funext w
  change (r • green hr hσ - σ • X (green hr hσ) : TreeH) w = treeBasis rootWord w
  rw [← treeBasis_inner w (treeBasis rootWord), orthonormal_iff_ite.mp treeBasis.orthonormal]
  simp only [lp.coeFn_sub, lp.coeFn_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, X_coord,
    green_coord, ← Finset.mul_sum]
  let q := branch r / 4
  by_cases hw : w = rootWord
  · rw [ite_eq_left hw]
    subst w
    simp only [rootWord, rightMul, List.getLast?_nil, reduceCtorEq, ↓reduceDIte,
      List.nil_append, List.length_singleton, List.length_nil, pow_zero, pow_one,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
    have hi := mul_inv_cancel₀ (denom_pos hr).ne'
    linear_combination hi - (r - q)⁻¹ * q * hσ
  rw [ite_eq_right hw, neighbors w hw]
  have hn : w.val ≠ [] := fun e => hw (Subtype.ext e)
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (List.length_pos_iff.mpr hn).ne'
  rw [hn, Nat.succ_sub_one, pow_succ _ (n + 1), pow_succ _ n]
  have he : 4 * r * (σ * q) = σ * (1 + 3 * (σ * q) ^ 2) := by
    rw [mul_pow, hσ, one_mul, ← recurrence hr]
    ring
  linear_combination (r - q)⁻¹ * (σ * q) ^ n / 4 * he

private lemma inverse_apply {T : TreeH →L[ℝ] TreeH} (h : IsUnit T) {x y : TreeH}
    (he : T x = y) : Ring.inverse T y = x := by
  rw [← he]
  change (Ring.inverse T * T) x = _
  rw [Ring.inverse_mul_cancel T h]
  rfl

theorem linear_green (hr : √3 / 2 < r) (hσ : σ ^ 2 = 1) :
    Ring.inverse (pencil r σ) Ω = green hr hσ :=
  inverse_apply (pencil_unit hr hσ) (pencil_green hr hσ)

theorem negative_green (hr : √3 / 2 < r) :
    Ring.inverse ((-r) • (1 : TreeH →L[ℝ] TreeH) - X) Ω =
      -green hr (show (-1 : ℝ) ^ 2 = 1 by norm_num) := by
  have he : (-r) • (1 : TreeH →L[ℝ] TreeH) - X = -pencil r (-1) := by
    apply ContinuousLinearMap.ext
    intro x
    change (-r) • x - X x = -(r • x - (-1 : ℝ) • X x)
    rw [neg_smul, neg_smul, one_smul]
    abel
  rw [he]
  apply inverse_apply (pencil_unit hr (by norm_num)).neg
  rw [map_neg, neg_apply, neg_neg, pencil_green]
  rfl

theorem root_return (hr : √3 / 2 < r) :
    ⟪treeBasis rootWord, Ring.inverse (r • (1 : TreeH →L[ℝ] TreeH) - X)
      (treeBasis rootWord)⟫ = (r - branch r / 4)⁻¹ := by
  have he : r • (1 : TreeH →L[ℝ] TreeH) - X = pencil r 1 := by simp [pencil]
  rw [he, treeBasis_inner, ← show Ω = treeBasis rootWord from rfl,
    linear_green hr (by norm_num), green_coord]
  simp [rootWord]

/-- Quadratic precision in the corner, with identity the tree identity. -/
def quadratic (a r : ℝ) : TreeH →L[ℝ] TreeH := a • (r ^ 2 • 1 - X ^ 2)

private lemma factor (a r σ : ℝ) (hσ : σ ^ 2 = 1) :
    quadratic a r = a • (pencil r (-σ) * pencil r σ) := by
  apply ContinuousLinearMap.ext
  intro x
  change a • (r ^ 2 • x - X (X x)) = a • pencil r (-σ) (pencil r σ x)
  congr 1
  change _ = r • (r • x - σ • X x) - (-σ) • X (r • x - σ • X x)
  rw [map_sub, map_smul, map_smul, neg_smul, sub_neg_eq_add, smul_sub, smul_sub,
    smul_smul, smul_smul, smul_smul, smul_smul, ← sq, ← sq, hσ, one_smul, mul_comm σ r]
  abel

theorem quadratic_unit {a : ℝ} (ha : 0 < a) (hr : √3 / 2 < r) :
    IsUnit (quadratic a r) := by
  rw [factor a r 1 (by norm_num)]
  have he : IsUnit (a • (1 : TreeH →L[ℝ] TreeH)) := by
    refine isUnit_iff_exists.mpr ⟨a⁻¹ • 1, ?_, ?_⟩
    · refine ContinuousLinearMap.ext fun x => ?_
      change a • a⁻¹ • x = x
      rw [smul_inv_smul₀ ha.ne']
    · refine ContinuousLinearMap.ext fun x => ?_
      change a⁻¹ • a • x = x
      rw [inv_smul_smul₀ ha.ne']
  exact he.mul ((pencil_unit hr (show (-1 : ℝ) ^ 2 = 1 by norm_num)).mul
    (pencil_unit hr (show (1 : ℝ) ^ 2 = 1 by norm_num)))

theorem quadratic_green {a : ℝ} (ha : 0 < a) (hr : √3 / 2 < r) :
    Ring.inverse (quadratic a r) Ω =
      (2 * a * r)⁻¹ • (green hr (show (1 : ℝ) ^ 2 = 1 by norm_num) +
        green hr (show (-1 : ℝ) ^ 2 = 1 by norm_num)) := by
  apply inverse_apply (quadratic_unit ha hr)
  have he (σ : ℝ) (hσ : σ ^ 2 = 1) :
      quadratic a r (green hr hσ) = a • (r • Ω + σ • X Ω) := by
    rw [factor a r σ hσ]
    change a • pencil r (-σ) (pencil r σ (green hr hσ)) = _
    rw [pencil_green]
    change a • (r • Ω - (-σ) • X Ω) = _
    rw [neg_smul, sub_neg_eq_add]
  have hr0 : 0 < r := lt_trans (by positivity) hr
  rw [map_smul, map_add, he, he, ← smul_add, neg_smul, one_smul,
    add_add_add_comm, add_neg_cancel, add_zero, ← add_smul, smul_smul, smul_smul,
    show (2 * a * r)⁻¹ * a * (r + r) = 1 by field_simp; ring, one_smul]

end Kernel

section Translation

private lemma translate_basis (c : Fin 4) (w : FreeFourInv) :
    permute (letter true c) (treeBasis w) = treeBasis (leftMul c w) := by
  apply lp.ext
  funext v
  rw [permute_apply]
  change treeBasis w (leftMul c v) = _
  rw [← treeBasis_inner, ← treeBasis_inner v, orthonormal_iff_ite.mp treeBasis.orthonormal,
    orthonormal_iff_ite.mp treeBasis.orthonormal]
  have he : leftMul c v = w ↔ v = leftMul c w :=
    (show Function.Involutive (leftMul c) from leftMul_invol c).eq_iff
  simp only [he]

private lemma translate_X (c : Fin 4) (x : TreeH) :
    X (permute (letter true c) x) = permute (letter true c) (X x) := by
  apply lp.ext
  funext v
  rw [permute_apply, X_coord, X_coord]
  congr 1
  apply Finset.sum_congr rfl
  intro d _
  rw [permute_apply]
  exact congrArg (fun w => x w) (leftMul_rightMul_comm c d v)

private lemma translate_inverse {a r : ℝ} (ha : 0 < a) (hr : √3 / 2 < r)
    (c : Fin 4) (w : FreeFourInv) :
    Ring.inverse (quadratic a r) (treeBasis (leftMul c w)) =
      permute (letter true c) (Ring.inverse (quadratic a r) (treeBasis w)) := by
  have ht (x : TreeH) : quadratic a r (permute (letter true c) x) =
      permute (letter true c) (quadratic a r x) := by
    change a • (r ^ 2 • permute (letter true c) x - X (X (permute (letter true c) x))) =
      permute (letter true c) (a • (r ^ 2 • x - X (X x)))
    rw [translate_X, translate_X, map_smul, map_sub, map_smul]
  apply inverse_apply (quadratic_unit ha hr)
  rw [ht]
  change permute (letter true c)
    ((quadratic a r * Ring.inverse (quadratic a r)) (treeBasis w)) = _
  rw [Ring.mul_inverse_cancel _ (quadratic_unit ha hr)]
  exact translate_basis c w

private lemma left_path (c : Fin 4) (w : FreeFourInv) (l : List (Fin 4)) :
    leftMul c (rightMulList w l) = rightMulList (leftMul c w) l := by
  induction l generalizing w with
  | nil => rfl
  | cons d l ih => rw [rightMulList_cons, rightMulList_cons, ih, leftMul_rightMul_comm]

/-- Every column of the compression has the same kernel in relative coordinates.
In particular one can start either alternating ray at any vertex on the line. -/
theorem translated_kernel {a r : ℝ} (ha : 0 < a) (hr : √3 / 2 < r)
    (w : FreeFourInv) (l : List (Fin 4)) :
    Ring.inverse (quadratic a r) (treeBasis w) (rightMulList w l) =
      Ring.inverse (quadratic a r) Ω (rightMulList rootWord l) := by
  rcases w with ⟨p, hp⟩
  induction p with
  | nil => rfl
  | cons c p ih =>
    let v : FreeFourInv := ⟨p, isReduced_tail hp⟩
    have he : leftMul c v = ⟨c :: p, hp⟩ := by
      apply Subtype.ext
      cases p with
      | nil => rfl
      | cons d p =>
        simp only [isReduced, Bool.and_eq_true, decide_eq_true_eq] at hp
        simp [v, leftMul, hp.1.symm]
    rw [← he, translate_inverse ha hr, permute_apply]
    change Ring.inverse (quadratic a r) (treeBasis v)
      (leftMul c (rightMulList (leftMul c v) l)) = _
    rw [left_path, leftMul_invol]
    exact ih _

end Translation

section Fourier

private def wave (q φ : ℝ) (n : ℕ) : ℝ := q ^ n * cos (n * φ)

private lemma wave_summable {q : ℝ} (hq : |q| < 1) (φ : ℝ) :
    Summable (wave q φ) := by
  apply Summable.of_norm_bounded (summable_geometric_of_lt_one (abs_nonneg _) hq)
  intro n
  rw [wave, Real.norm_eq_abs, abs_mul, abs_pow]
  exact mul_le_of_le_one_right (by positivity) (abs_cos_le_one _)

private lemma poisson {q : ℝ} (hq : |q| < 1) (φ : ℝ) :
    (1 + q ^ 2 - 2 * q * cos φ) * (2 * ∑' n, wave q φ n - 1) = 1 - q ^ 2 := by
  let f := wave q φ
  have h : Summable f := wave_summable hq φ
  have h1 := (summable_nat_add_iff 1).mpr h
  have h2 := (summable_nat_add_iff 2).mpr h
  have he (n : ℕ) : f (n + 2) + q ^ 2 * f n = 2 * q * cos φ * f (n + 1) := by
    have hc : cos (((n : ℝ) + 2) * φ) + cos (n * φ) =
        2 * cos (((n : ℝ) + 1) * φ) * cos φ := by
      rw [cos_add_cos, show (((n : ℝ) + 2) * φ + n * φ) / 2 = (n + 1) * φ by ring,
        show (((n : ℝ) + 2) * φ - n * φ) / 2 = φ by ring]
    simp only [f, wave, pow_add, pow_one, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
    linear_combination q ^ n * q ^ 2 * hc
  have ht : (∑' n, (f (n + 2) + q ^ 2 * f n)) =
      ∑' n, 2 * q * cos φ * f (n + 1) := tsum_congr he
  rw [h2.tsum_add (h.mul_left _), tsum_mul_left, tsum_mul_left] at ht
  have e0 := h.tsum_eq_zero_add
  have e1 := h1.tsum_eq_zero_add
  rw [show f 0 = 1 by simp [f, wave]] at e0
  rw [show f (0 + 1) = q * cos φ by simp [f, wave]] at e1
  change (1 + q ^ 2 - 2 * q * cos φ) * (2 * ∑' n, f n - 1) = _
  linear_combination 2 * ht + 2 * e1 + (2 - 4 * q * cos φ) * e0

/-- Symmetrized matrix elements on the two rays, including the origin at degree zero. -/
def spine (v : TreeH) (n : ℕ) : ℝ :=
  (v (altWord (show (0 : Fin 4) ≠ 1 by decide) n) +
    v (altWord (show (1 : Fin 4) ≠ 0 by decide) n)) / 2

theorem spine_chebyshev (v : TreeH) (n : ℕ) :
    spine v n = chebPairOp 0 1 n v rootWord := by
  cases n with
  | zero =>
    change (v rootWord + v rootWord) / 2 = v rootWord
    ring
  | succ n =>
    rw [chebPairOp_eq_half_alt _ _ _ (by omega)]
    unfold altOp
    rw [rightMulList_root_eq (isReduced_altWordList (by decide : (0 : Fin 4) ≠ 1) _),
      rightMulList_root_eq (isReduced_altWordList (by decide : (1 : Fin 4) ≠ 0) _)]
    rfl

/-- Cosine transform of the line restriction. The two rays share the root. -/
def fourierTerm (v : TreeH) (φ : ℝ) (n : ℕ) := spine v n * cos (n * φ)

def symbol (v : TreeH) (φ : ℝ) := 2 * ∑' n, fourierTerm v φ n - v rootWord

variable {r σ a : ℝ}

private lemma green_wave (hr : √3 / 2 < r) (hσ : σ ^ 2 = 1) (φ : ℝ) :
    fourierTerm (green hr hσ) φ =
      fun n => (r - branch r / 4)⁻¹ * wave (σ * (branch r / 4)) φ n := by
  funext n
  rw [fourierTerm, spine, green_coord, green_coord]
  simp only [altWord, altWordList_length, wave]
  ring

private lemma signed_decay (hr : √3 / 2 < r) (hσ : σ ^ 2 = 1) :
    |σ * (branch r / 4)| < 1 := by
  rw [abs_mul, show |σ| = 1 by nlinarith [sq_abs σ, abs_nonneg σ], one_mul]
  exact (decay hr).1

theorem green_summable (hr : √3 / 2 < r) (hσ : σ ^ 2 = 1) (φ : ℝ) :
    Summable (fourierTerm (green hr hσ) φ) := by
  rw [green_wave]
  exact (wave_summable (signed_decay hr hσ) φ).mul_left _

/-- Inverting the line precision by summing the Green column on the two rays. -/
theorem line_inverse (hr : √3 / 2 < r) (hσ : σ ^ 2 = 1) (φ : ℝ) :
    symbol (Ring.inverse (pencil r σ) Ω) φ = 2 / (line r - σ * cos φ) := by
  rw [linear_green hr hσ, symbol, green_wave, tsum_mul_left, green_coord]
  simp only [rootWord, List.length_nil, pow_zero, mul_one]
  let q := branch r / 4
  have hq : 0 < q := div_pos (branch_eq hr).1 (by norm_num)
  have hy : 0 < line r - σ * cos φ := by
    have hb : |σ * cos φ| ≤ 1 := by
      rw [abs_mul, show |σ| = 1 by nlinarith [sq_abs σ, abs_nonneg σ], one_mul]
      exact abs_cos_le_one _
    linarith [line_gt hr, le_abs_self (σ * cos φ)]
  have he := poisson (signed_decay hr hσ) φ
  have hu : 1 + (σ * q) ^ 2 - 2 * (σ * q) * cos φ = 2 * q * (line r - σ * cos φ) := by
    rw [mul_pow, hσ]
    dsimp only [q]
    linear_combination -(recurrence hr) + branch r * (branch_eq hr).2.2.1
  have hv : 1 - (σ * q) ^ 2 = 4 * q * (r - q) := by
    rw [mul_pow, hσ]
    dsimp only [q]
    linear_combination -(recurrence hr)
  rw [hu, hv] at he
  have hd : 0 < r - q := denom_pos hr
  rw [eq_div_iff hy.ne']
  apply mul_left_cancel₀ (show 2 * q * (r - q) ≠ 0 by positivity)
  simp only [q] at *
  linear_combination he +
    (2 * (branch r / 4) * (line r - σ * cos φ) *
      (2 * ∑' n, wave (σ * (branch r / 4)) φ n - 1)) * mul_inv_cancel₀ hd.ne'

private lemma term_add (c : ℝ) (u v : TreeH) (φ : ℝ) :
    fourierTerm (c • (u + v)) φ =
      fun n => c * (fourierTerm u φ n + fourierTerm v φ n) := by
  funext n
  simp only [fourierTerm, spine, lp.coeFn_smul, lp.coeFn_add, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul]
  ring

private lemma symbol_add {u v : TreeH} {φ : ℝ} (c : ℝ)
    (hu : Summable (fourierTerm u φ)) (hv : Summable (fourierTerm v φ)) :
    symbol (c • (u + v)) φ = c * (symbol u φ + symbol v φ) := by
  rw [symbol, symbol, symbol, term_add, tsum_mul_left, hu.tsum_add hv]
  simp only [lp.coeFn_smul, lp.coeFn_add, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem quadratic_return (ha : 0 < a) (hr : √3 / 2 < r) :
    ⟪Ω, Ring.inverse (quadratic a r) Ω⟫ = (a * r * (r - branch r / 4))⁻¹ := by
  rw [quadratic_green ha hr, real_inner_smul_right, inner_add_right]
  unfold Ω
  rw [treeBasis_inner, treeBasis_inner, green_coord, green_coord]
  simp only [rootWord, List.length_nil, pow_zero, mul_one, mul_inv_rev]
  ring

theorem quadratic_summable (ha : 0 < a) (hr : √3 / 2 < r) (φ : ℝ) :
    Summable (fourierTerm (Ring.inverse (quadratic a r) Ω) φ) := by
  rw [quadratic_green ha hr]
  rw [term_add]
  exact ((green_summable _ _ _).add (green_summable _ _ _)).mul_left _

theorem partial_fractions (ha : 0 < a) (hr : √3 / 2 < r) (φ : ℝ) :
    (1 / 6) * symbol (Ring.inverse (quadratic a r) Ω) φ =
    1 / (6 * a) * (1 / (2 * r)) * (2 / (line r - cos φ) + 2 / (line r + cos φ)) := by
  rw [quadratic_green ha hr, symbol_add _ (green_summable _ _ _) (green_summable _ _ _),
    ← linear_green, ← linear_green, line_inverse hr (by norm_num), line_inverse hr (by norm_num)]
  simp only [one_mul, neg_mul, sub_neg_eq_add, div_eq_mul_inv, mul_inv_rev]
  ring

/-- The ambient expectation of the inverse on the two-color line. -/
def baseResolvent (a w s : ℝ) :=
  (1 / 6) * symbol (Ring.inverse (quadratic a (radius a w)) Ω) (arccos s)

/-- Lemma 9.2, with the corner weight included in the definition of the base resolvent. -/
theorem quadratic_resolvent {w s : ℝ} (ha : 0 < a) (hw : a / 2 < w)
    (hs : s ∈ Set.Icc (-1 : ℝ) 1) :
    let r := radius a w
    let y := line r
    baseResolvent a w s = y / (3 * a * r * (y ^ 2 - s ^ 2)) := by
  intro r y
  have hr : √3 / 2 < r := radius_gt ha hw
  have hy : 1 < y := line_gt hr
  have hr0 : 0 < r := lt_trans (by positivity) hr
  rw [baseResolvent, partial_fractions ha hr, cos_arccos hs.1 hs.2,
    ← quadraticMajorant_partial_frac ha.ne' hr0.ne'
      (show y - s ≠ 0 by linarith [hs.2]) (show y + s ≠ 0 by linarith [hs.1])]
  simp only [div_eq_mul_inv, mul_inv_rev, r, y]
  ring

open Quartet

/-- The expression used in `quartet_rTransform_lt_d_concrete`, at its rational parameters. -/
theorem quartet_resolvent {s : ℝ} (hs : s ∈ Set.Icc (-1 : ℝ) 1) :
    let r := √(1 / 4 + (qParamW : ℝ) / (qParamA : ℝ))
    let y := (4 * r + √(4 * r ^ 2 - 3)) / 3
    baseResolvent qParamA qParamW s = y / (3 * (qParamA : ℝ) * r * (y ^ 2 - s ^ 2)) := by
  apply quadratic_resolvent _ _ hs <;> norm_num [qParamA, qParamB, qParamV, qParamW]

end Fourier

open Filter Topology

/-- The bounded real functions, with the ordinary sup norm. -/
abbrev Bounded (ι : Type*) := lp (fun _ : ι => ℝ) ∞

/-- The commutative base for the two-color parameter. -/
abbrev Base := Set.Icc (-1 : ℝ) 1

instance : Nonempty Base := ⟨⟨0, by constructor <;> norm_num⟩⟩

section Weighted

variable {ι : Type*} [Nonempty ι] {h : Bounded ι} {ε : ℝ}

/-- Uniform separation of a weight from zero. -/
structure Weight (h : Bounded ι) (ε : ℝ) : Prop where
  pos : 0 < ε
  lower : ∀ i, ε ≤ h i

/-- The weighted sup norm, written as a supremum without assuming attainment. -/
def weighted (h u : Bounded ι) : ℝ := ⨆ i, |u i| / h i

omit [Nonempty ι] in
private lemma coord (u : Bounded ι) (i : ι) : |u i| ≤ ‖u‖ :=
  lp.norm_apply_le_norm ENNReal.top_ne_zero u i

namespace Weight

variable (H : Weight h ε)

include H

omit [Nonempty ι] in
theorem positive (i : ι) : 0 < h i := H.pos.trans_le (H.lower i)

omit [Nonempty ι] in
theorem upper (i : ι) : h i ≤ ‖h‖ := by
  simpa only [abs_of_pos (H.positive i)] using coord h i

omit [Nonempty ι] in
theorem norm_eq : ‖h‖ = ⨆ i, h i := by
  rw [lp.norm_eq_ciSup]
  exact iSup_congr fun i => Real.norm_of_nonneg (H.positive i).le

theorem norm_pos : 0 < ‖h‖ := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  exact (H.positive i).trans_le (H.upper i)

theorem factor : 0 ≤ 1 - ε / ‖h‖ ∧ 1 - ε / ‖h‖ < 1 := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  exact ⟨sub_nonneg.mpr ((div_le_one H.norm_pos).mpr ((H.lower i).trans (H.upper i))),
    sub_lt_self _ (div_pos H.pos H.norm_pos)⟩

theorem slack (i : ι) : h i - ε ≤ (1 - ε / ‖h‖) * h i := by
  rw [sub_mul, one_mul, sub_le_sub_iff_left]
  exact (mul_le_mul_of_nonneg_left (H.upper i) (div_pos H.pos H.norm_pos).le).trans_eq
    (div_mul_cancel₀ _ H.norm_pos.ne')

omit [Nonempty ι] in
private lemma ratio_bound (u : Bounded ι) (i : ι) : |u i| / h i ≤ ‖u‖ / ε :=
  div_le_div₀ (norm_nonneg _) (coord u i) H.pos (H.lower i)

theorem weighted_le (u : Bounded ι) : weighted h u ≤ ‖u‖ / ε :=
  ciSup_le (H.ratio_bound u)

omit [Nonempty ι] in
theorem majorize (u : Bounded ι) (i : ι) : |u i| ≤ weighted h u * h i := by
  rw [← div_le_iff₀ (H.positive i)]
  exact le_ciSup ⟨‖u‖ / ε, by rintro _ ⟨j, rfl⟩; exact H.ratio_bound u j⟩ i

theorem nonneg (u : Bounded ι) : 0 ≤ weighted h u := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  exact nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (H.majorize u i)) (H.positive i)

theorem norm_le (u : Bounded ι) : ‖u‖ ≤ weighted h u * ‖h‖ := by
  apply lp.norm_le_of_forall_le (mul_nonneg (H.nonneg _) (norm_nonneg _))
  exact fun i => (H.majorize u i).trans (mul_le_mul_of_nonneg_left (H.upper i) (H.nonneg u))

/-- Only the derivative estimate on the single gap vector is needed. -/
theorem estimate {D : Bounded ι →ₗ[ℝ] Bounded ι}
    (hp : ∀ v : Bounded ι, (∀ i, 0 ≤ v i) → ∀ i, 0 ≤ D v i)
    (hd : ∀ i, D h i ≤ h i - ε) (u : Bounded ι) (i : ι) :
    |D u i| ≤ weighted h u * (h i - ε) ∧
      weighted h u * (h i - ε) ≤ (1 - ε / ‖h‖) * weighted h u * h i := by
  let c := weighted h u
  have hl := hp (c • h + u) (fun j => by
    change 0 ≤ c * h j + u j
    linarith [(abs_le.mp (H.majorize u j)).1]) i
  have hu := hp (c • h - u) (fun j => sub_nonneg.mpr (abs_le.mp (H.majorize u j)).2) i
  rw [map_add, map_smul] at hl
  rw [map_sub, map_smul] at hu
  change 0 ≤ c * D h i + D u i at hl
  change 0 ≤ c * D h i - D u i at hu
  refine ⟨le_trans (b := c * D h i) (abs_le.mpr ⟨by linarith, by linarith⟩)
    (mul_le_mul_of_nonneg_left (hd i) (H.nonneg _)), ?_⟩
  rw [mul_comm (1 - ε / ‖h‖), mul_assoc]
  exact mul_le_mul_of_nonneg_left (H.slack i) (H.nonneg _)

theorem contraction {D : Bounded ι →ₗ[ℝ] Bounded ι}
    (hp : ∀ v : Bounded ι, (∀ i, 0 ≤ v i) → ∀ i, 0 ≤ D v i)
    (hd : ∀ i, D h i ≤ h i - ε) (u : Bounded ι) :
    weighted h (D u) ≤ (1 - ε / ‖h‖) * weighted h u := by
  apply ciSup_le
  intro i
  obtain ⟨hl, hu⟩ := H.estimate hp hd u i
  exact (div_le_iff₀ (H.positive i)).mpr (hl.trans hu)

/-- Summability in the ordinary operator norm follows from equivalence of the two norms. -/
theorem neumann (D : Bounded ι →ₗ[ℝ] Bounded ι)
    (hc : ∀ u, weighted h (D u) ≤ (1 - ε / ‖h‖) * weighted h u) :
    ∃ T : Bounded ι →L[ℝ] Bounded ι, T.toLinearMap = D ∧
      Summable (fun n : ℕ => T ^ n) ∧
      (1 - T) * (∑' n : ℕ, T ^ n) = 1 ∧ (∑' n : ℕ, T ^ n) * (1 - T) = 1 ∧
      Function.Bijective (1 - T : Bounded ι →L[ℝ] Bounded ι) := by
  let c := 1 - ε / ‖h‖
  have hc0 : 0 ≤ c := H.factor.1
  have hε := H.pos
  have hb (u : Bounded ι) : ‖D u‖ ≤ (‖h‖ / ε * c) * ‖u‖ := by
    calc
      _ ≤ weighted h (D u) * ‖h‖ := H.norm_le _
      _ ≤ (c * (‖u‖ / ε)) * ‖h‖ := mul_le_mul_of_nonneg_right
        ((hc u).trans (mul_le_mul_of_nonneg_left (H.weighted_le _) hc0)) (norm_nonneg _)
      _ = _ := by ring
  let T := D.mkContinuous _ hb
  have hi (u : Bounded ι) (n : ℕ) : weighted h ((T ^ n) u) ≤ c ^ n * weighted h u := by
    induction n with
    | zero => rw [pow_zero, pow_zero, one_mul]; exact le_rfl
    | succ n ih =>
      rw [pow_succ', pow_succ', mul_assoc]
      exact (hc _).trans (mul_le_mul_of_nonneg_left ih hc0)
  have hs : Summable (fun n : ℕ => T ^ n) := by
    apply Summable.of_norm_bounded
      ((summable_geometric_of_lt_one hc0 H.factor.2).mul_left (‖h‖ / ε))
    intro n
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro u
    calc
      _ ≤ weighted h ((T ^ n) u) * ‖h‖ := H.norm_le _
      _ ≤ (c ^ n * (‖u‖ / ε)) * ‖h‖ := mul_le_mul_of_nonneg_right
        ((hi u n).trans (mul_le_mul_of_nonneg_left (H.weighted_le _) (by positivity)))
        (norm_nonneg _)
      _ = _ := by ring
  have hl := hs.tsum_pow_mul_one_sub
  have hr := hs.one_sub_mul_tsum_pow
  let R : Bounded ι →L[ℝ] Bounded ι := ∑' n : ℕ, T ^ n
  refine ⟨T, rfl, hs, hr, hl, Function.bijective_iff_has_inverse.mpr ⟨⇑R, ?_, ?_⟩⟩
  · intro u
    exact DFunLike.congr_fun hl u
  · intro u
    exact DFunLike.congr_fun hr u

end Weight

end Weighted

section Iteration

variable {ι : Type*} {F : (ι → ℝ) → ι → ℝ} {b : ι → ℝ} {ε : ℝ}

/-- Order hypotheses on the interval with bounded upper endpoint `b`. -/
structure IntervalMap (F : (ι → ℝ) → ι → ℝ) (b : ι → ℝ) (ε : ℝ) : Prop where
  bounded : BddAbove (Set.range b)
  pos : 0 < ε
  endpoint : 0 ≤ b
  start : 0 ≤ F 0
  mono : MonotoneOn F (Set.Icc 0 b)
  strict : ∀ i, F b i + ε ≤ b i
  convex : ∀ u ∈ Set.Icc 0 b, ∀ v ∈ Set.Icc 0 b, ∀ θ : ℝ, 0 ≤ θ → θ ≤ 1 →
    ∀ i, F (fun j => (1 - θ) * u j + θ * v j) i ≤ (1 - θ) * F u i + θ * F v i
  fromBelow : ∀ (u : ℕ → ι → ℝ) (g : ι → ℝ), Monotone u →
    (∀ n, u n ∈ Set.Icc 0 b) → (∀ i, Tendsto (fun n => u n i) atTop (𝓝 (g i))) →
    ∀ i, Tendsto (fun n => F (u n) i) atTop (𝓝 (F g i))

/-- Picard iteration from zero. -/
def picard (F : (ι → ℝ) → ι → ℝ) : ℕ → ι → ℝ
  | 0 => 0
  | n + 1 => F (picard F n)

/-- The pointwise supremum of the iterates. -/
def least (F : (ι → ℝ) → ι → ℝ) (i : ι) := ⨆ n, picard F n i

namespace IntervalMap

variable (H : IntervalMap F b ε)

include H

theorem maps {u : ι → ℝ} (hu : u ∈ Set.Icc 0 b) : F u ∈ Set.Icc 0 b :=
  ⟨H.start.trans (H.mono ⟨le_rfl, H.endpoint⟩ hu hu.1),
    (H.mono hu ⟨H.endpoint, le_rfl⟩ hu.2).trans fun i =>
      (le_add_of_nonneg_right H.pos.le).trans (H.strict i)⟩

theorem picard_mem (n : ℕ) : picard F n ∈ Set.Icc 0 b := by
  induction n with
  | zero => exact ⟨le_rfl, H.endpoint⟩
  | succ n ih => exact H.maps ih

theorem increasing : Monotone (picard F) := by
  apply monotone_nat_of_le_succ
  intro n
  induction n with
  | zero => exact H.start
  | succ n ih => exact H.mono (H.picard_mem _) (H.picard_mem _) ih

private lemma bdd (i : ι) : BddAbove (Set.range fun n => picard F n i) := by
  refine ⟨b i, ?_⟩
  rintro _ ⟨n, rfl⟩
  exact (H.picard_mem n).2 i

theorem least_mem : least F ∈ Set.Icc 0 b := by
  constructor
  · exact fun i => le_ciSup_of_le (H.bdd i) 0 le_rfl
  · exact fun i => ciSup_le fun n => (H.picard_mem n).2 i

theorem converges (i : ι) : Tendsto (fun n => picard F n i) atTop (𝓝 (least F i)) :=
  tendsto_atTop_ciSup (fun _ _ h => H.increasing h i) (H.bdd i)

theorem fixed : F (least F) = least F := by
  funext i
  have h := H.fromBelow _ _ H.increasing H.picard_mem H.converges i
  exact tendsto_nhds_unique h ((H.converges i).comp (tendsto_add_atTop_nat 1))

theorem minimal {v : ι → ℝ} (hv : v ∈ Set.Icc 0 b) (he : F v = v) : least F ≤ v := by
  have h (n : ℕ) : picard F n ≤ v := by
    induction n with
    | zero => exact hv.1
    | succ n ih => exact (H.mono (H.picard_mem n) hv ih).trans_eq he
  exact fun i => ciSup_le fun n => h n i

theorem separated (i : ι) : least F i + ε ≤ b i := by
  have h := H.mono H.least_mem ⟨H.endpoint, le_rfl⟩ H.least_mem.2
  rw [H.fixed] at h
  exact (add_le_add_left (h i) ε).trans (H.strict i)

theorem bounded_of_mem {v : ι → ℝ} (hv : v ∈ Set.Icc 0 b) : Memℓp v ∞ := by
  obtain ⟨M, hM⟩ := H.bounded
  apply memℓp_infty
  refine ⟨M, ?_⟩
  rintro _ ⟨i, rfl⟩
  change ‖v i‖ ≤ M
  rw [Real.norm_of_nonneg (hv.1 i)]
  exact (hv.2 i).trans (hM (Set.mem_range_self i))

/-- The positive weight at the least fixed point. -/
def gap (H : IntervalMap F b ε) : Bounded ι :=
  ⟨b - least F, H.bounded_of_mem ⟨sub_nonneg.mpr H.least_mem.2,
    sub_le_self _ H.least_mem.1⟩⟩

theorem gap_weight : Weight H.gap ε :=
  ⟨H.pos, fun i => le_sub_iff_add_le'.mpr (H.separated i)⟩

variable [Nonempty ι]

/-- Taking a supremum a second time replaces the finite maximum argument. -/
theorem unique {v : ι → ℝ} (hv : v ∈ Set.Icc 0 b) (he : F v = v) :
    v = least F := by
  let g := least F
  let h := H.gap
  have W : Weight h ε := H.gap_weight
  have hv0 : g ≤ v := H.minimal hv he
  let u : Bounded ι := ⟨v - g, H.bounded_of_mem ⟨sub_nonneg.mpr hv0,
    (sub_le_self _ H.least_mem.1).trans hv.2⟩⟩
  let θ := weighted h u
  have ht : 0 ≤ θ := W.nonneg u
  have absu (i : ι) : |u i| = v i - g i := abs_of_nonneg (sub_nonneg.mpr (hv0 i))
  have ht1 : θ ≤ 1 := by
    apply ciSup_le
    intro i
    rw [absu, div_le_one (W.positive i)]
    exact sub_le_sub_right (hv.2 i) (g i)
  let z := fun i => (1 - θ) * g i + θ * b i
  have hz (i : ι) : z i = g i + θ * h i := by
    change (1 - θ) * g i + θ * b i = g i + θ * (b i - g i)
    ring
  have hvz : v ≤ z := by
    intro i
    have hle := W.majorize u i
    rw [absu] at hle
    rw [hz, add_comm]
    exact sub_le_iff_le_add.mp hle
  have hzb : z ≤ b := by
    intro i
    rw [hz]
    have hd : θ * h i ≤ h i := mul_le_of_le_one_left (W.positive i).le ht1
    change θ * h i ≤ b i - g i at hd
    linarith
  have hstep (i : ι) : |u i| ≤ θ * (h i - ε) := by
    have hm := H.mono hv ⟨hv.1.trans hvz, hzb⟩ hvz i
    have hc := H.convex g H.least_mem b ⟨H.endpoint, le_rfl⟩ θ ht ht1 i
    rw [he] at hm
    rw [show F g = g from H.fixed] at hc
    replace hm := hm.trans hc
    rw [absu]
    change v i - g i ≤ θ * (b i - g i - ε)
    linarith [mul_le_mul_of_nonneg_left (H.strict i) ht]
  have ht2 : θ ≤ (1 - ε / ‖h‖) * θ := by
    apply ciSup_le
    intro i
    rw [div_le_iff₀ (W.positive i), mul_comm (1 - ε / ‖h‖), mul_assoc]
    exact (hstep i).trans (mul_le_mul_of_nonneg_left (W.slack i) ht)
  have ht0 : θ = 0 := by nlinarith [W.factor.2]
  funext i
  have hi := hstep i
  rw [ht0, zero_mul, absu] at hi
  exact le_antisymm (sub_nonpos.mp hi) (hv0 i)


/-- The secant inequality is only used at the least fixed point. -/
structure Minorant (F : (ι → ℝ) → ι → ℝ) (b g : ι → ℝ)
    (D : Bounded ι →ₗ[ℝ] Bounded ι) : Prop where
  positive : ∀ v : Bounded ι, (∀ i, 0 ≤ v i) → ∀ i, 0 ≤ D v i
  secant : ∀ v : Bounded ι, (∀ i, 0 ≤ v i) → g + ⇑v ≤ b →
    ∀ i, D v i ≤ F (g + ⇑v) i - F g i

omit [Nonempty ι] in
theorem derivative_gap {D : Bounded ι →ₗ[ℝ] Bounded ι}
    (hd : Minorant F b (least F) D) (i : ι) : D H.gap i ≤ H.gap i - ε := by
  have he : least F + ⇑H.gap = b := by
    change least F + (b - least F) = b
    abel
  have h := hd.secant H.gap (fun j => (H.gap_weight.positive j).le) he.le i
  rw [he, H.fixed] at h
  change D H.gap i ≤ b i - least F i - ε
  linarith [H.strict i]

theorem weighted_estimate {D : Bounded ι →ₗ[ℝ] Bounded ι}
    (hd : Minorant F b (least F) D) (u : Bounded ι) (i : ι) :
    |D u i| ≤ weighted H.gap u * (H.gap i - ε) ∧
    weighted H.gap u * (H.gap i - ε) ≤ (1 - ε / ‖H.gap‖) * weighted H.gap u * H.gap i :=
  H.gap_weight.estimate hd.positive (H.derivative_gap hd) u i

/-- Picard convergence, uniqueness and bounded invertibility on the full bounded base. -/
theorem fixed_point_engine {D : Bounded ι →ₗ[ℝ] Bounded ι}
    (hd : Minorant F b (least F) D) :
    Monotone (picard F) ∧ (∀ i, Tendsto (fun n => picard F n i) atTop (𝓝 (least F i))) ∧
    least F ∈ Set.Icc 0 b ∧ (∀ i, least F i + ε ≤ b i) ∧ F (least F) = least F ∧
    (∀ v ∈ Set.Icc 0 b, F v = v → v = least F) ∧
    0 ≤ 1 - ε / ‖H.gap‖ ∧ 1 - ε / ‖H.gap‖ < 1 ∧
    (∀ u, weighted H.gap (D u) ≤ (1 - ε / ‖H.gap‖) * weighted H.gap u) ∧
    ∃ T : Bounded ι →L[ℝ] Bounded ι, T.toLinearMap = D ∧
      Summable (fun n : ℕ => T ^ n) ∧
      (1 - T) * (∑' n : ℕ, T ^ n) = 1 ∧ (∑' n : ℕ, T ^ n) * (1 - T) = 1 ∧
      Function.Bijective (1 - T : Bounded ι →L[ℝ] Bounded ι) := by
  have hc := H.gap_weight.contraction hd.positive (H.derivative_gap hd)
  exact ⟨H.increasing, H.converges, H.least_mem, H.separated, H.fixed,
    fun _ => H.unique, H.gap_weight.factor.1, H.gap_weight.factor.2, hc,
    H.gap_weight.neumann D hc⟩

end IntervalMap

/-- Specialization to all bounded functions on the closed cosine interval. -/
theorem base_fixed_point {F : (Base → ℝ) → Base → ℝ} {b : Base → ℝ}
    (H : IntervalMap F b ε)
    (D : (Base → ℝ) → Bounded Base →ₗ[ℝ] Bounded Base)
    (hd : ∀ g ∈ Set.Icc 0 b, IntervalMap.Minorant F b g (D g)) :
    (∃! g ∈ Set.Icc 0 b, F g = g) ∧
    (∀ u, weighted H.gap (D (least F) u) ≤ (1 - ε / ‖H.gap‖) * weighted H.gap u) ∧
    ∃ T : Bounded Base →L[ℝ] Bounded Base, T.toLinearMap = D (least F) ∧
      Summable (fun n : ℕ => T ^ n) ∧
      (1 - T) * (∑' n : ℕ, T ^ n) = 1 ∧ (∑' n : ℕ, T ^ n) * (1 - T) = 1 ∧
      Function.Bijective (1 - T : Bounded Base →L[ℝ] Bounded Base) := by
  obtain ⟨_, _, hm, _, hf, hu, _, _, ht⟩ := H.fixed_point_engine (hd _ H.least_mem)
  exact ⟨⟨least F, ⟨hm, hf⟩, fun v hv => hu v hv.1 hv.2⟩, ht⟩

end Iteration

end Paley.FreeProb

end
