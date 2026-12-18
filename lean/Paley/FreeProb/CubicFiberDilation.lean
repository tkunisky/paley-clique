/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.FreeProb.BarycentricDilation
public import Paley.FreeProb.QuantileCoupling
public import Paley.Tree.OuterRootDilation
public import Mathlib.Algebra.Polynomial.Sequence
import Mathlib.Tactic

/-!
# Dilation on cubic fibers

The mesh measures distances within the two components. Bernstein approximation acts
on the two coefficients of the affine function on each fiber. Equal component masses
allow the quantile coupling to use the same cut at one half for every alphabet.

* `IsCubicFiberPoly.mem_allowedCharacters` applies to arbitrary affine fiber polynomials.
* `CubicStage.kernel_bound` separates regularization error from interpolation error.
* `CubicFiber.kernel_sup` and `CubicFiber.coord_sup` use an explicit sequence for the outer roots.
* `twoComp_quantileLp_tendsto` couples the laws used in `exists_iterated_limit_state_twoComp`.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Paley.FreeProb

open Paley.Tree Filter Topology MeasureTheory

abbrev twoCompSet := Set.Icc (-2 : ℝ) (-1) ∪ Set.Icc (1 : ℝ) 2

abbrev TwoComp := ↥twoCompSet

instance : CompactSpace TwoComp :=
  isCompact_iff_compactSpace.mp (isCompact_Icc.union isCompact_Icc)

/-- Only the right half of the mesh needs to be specified. -/
structure TwoCompGrid (m : ℕ) where
  pos : Fin (m + 2) → ℝ
  mono : StrictMono pos
  first : pos 0 = 1
  last : pos (Fin.last _) = 2

abbrev Knot (m : ℕ) := Fin (2 * (m + 2))

namespace TwoCompGrid

open Finset Barycentric

variable {m : ℕ} (G : TwoCompGrid m)

def neg (i : Fin (m + 2)) := -G.pos i.rev

def halves (m : ℕ) : Fin (m + 2) ⊕ Fin (m + 2) ≃ Knot m :=
  finSumFinEquiv.trans (finCongr (two_mul _).symm)

def left (i : Fin (m + 2)) := halves m (.inl i)

def right (i : Fin (m + 2)) := halves m (.inr i)

theorem cases_half (i : Knot m) :
    (∃ j, i = left j) ∨ (∃ j, i = right j) := by
  obtain ⟨j, rfl⟩ := (halves m).surjective i
  cases j with
  | inl j => exact Or.inl ⟨j, rfl⟩
  | inr j => exact Or.inr ⟨j, rfl⟩

theorem rev_left (i : Fin (m + 2)) : (left i).rev = right i.rev := by
  apply Fin.ext
  change 2 * (m + 2) - (i.val + 1) = m + 2 + i.rev.val
  rw [Fin.val_rev]
  omega

theorem rev_right (i : Fin (m + 2)) : (right i).rev = left i.rev := by
  rw [← Fin.rev_rev (left i.rev), rev_left, Fin.rev_rev]

def knots (i : Knot m) := Sum.elim G.neg G.pos ((halves m).symm i)

theorem knots_left (i : Fin (m + 2)) : G.knots (left i) = G.neg i := by
  simp [knots, left]

theorem knots_right (i : Fin (m + 2)) : G.knots (right i) = G.pos i := by
  simp [knots, right]

theorem knots_rev (i : Knot m) : G.knots i.rev = -G.knots i := by
  rcases cases_half i with ⟨j, rfl⟩ | ⟨j, rfl⟩ <;>
    simp [rev_left, rev_right, knots_left, knots_right, neg]

theorem pos_mem (i : Fin (m + 2)) : G.pos i ∈ Set.Icc (1 : ℝ) 2 :=
  ⟨G.first.symm.trans_le (G.mono.monotone (Fin.zero_le i)),
    (G.mono.monotone (Fin.le_last i)).trans_eq G.last⟩

theorem knots_mem (i : Knot m) : G.knots i ∈ twoCompSet := by
  rcases cases_half i with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · rw [knots_left]
    exact Or.inl ⟨neg_le_neg (G.pos_mem j.rev).2, neg_le_neg (G.pos_mem j.rev).1⟩
  · rw [knots_right]
    exact Or.inr (G.pos_mem j)

theorem knots_strict : StrictMono G.knots := by
  intro i j hij
  rcases cases_half i with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;>
    rcases cases_half j with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · rw [knots_left, knots_left]
    exact neg_lt_neg (G.mono (Fin.rev_lt_rev.mpr (show i < j from hij)))
  · rw [knots_left, knots_right, neg]
    linarith [(G.pos_mem i.rev).1, (G.pos_mem j).1]
  · change m + 2 + i.val < j.val at hij
    omega
  · rw [knots_right, knots_right]
    change m + 2 + i.val < m + 2 + j.val at hij
    exact G.mono (Fin.lt_def.mpr (by omega))

def node (i : Knot m) : TwoComp := ⟨G.knots i, G.knots_mem i⟩

def compMesh := mesh G.pos

def uniform (m : ℕ) : TwoCompGrid m where
  pos i := 1 + (i.val : ℝ) / (m + 1)
  mono := by
    intro i j hij
    exact add_lt_add_right (div_lt_div_of_pos_right
      (Nat.cast_lt.mpr (Fin.lt_def.mp hij)) (by positivity)) _
  first := by simp
  last := by
    simp only [Fin.val_last, Nat.cast_add, Nat.cast_one, div_self (by positivity : (m : ℝ) + 1 ≠ 0)]
    norm_num

theorem uniform_mesh (m : ℕ) : (uniform m).compMesh = 1 / (m + 1 : ℝ) := by
  unfold compMesh mesh
  have h (i : Fin (m + 1)) :
      (uniform m).pos i.succ - (uniform m).pos i.castSucc = 1 / (m + 1 : ℝ) := by
    simp only [uniform, Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
    ring
  simp [h]

theorem uniform_mesh_tendsto :
    Tendsto (fun m => (uniform m).compMesh) atTop (𝓝 0) := by
  simp_rw [uniform_mesh]
  exact tendsto_one_div_add_atTop_nhds_zero_nat

/-- Extend each hat by zero off its component. -/
def compHat (i : Knot m) (x : ℝ) :=
  Sum.elim (fun j => hat G.pos j.rev (-x)) (fun j => hat G.pos j x) ((halves m).symm i)

theorem hat_left (i : Fin (m + 2)) (x : ℝ) :
    G.compHat (left i) x = hat G.pos i.rev (-x) := by simp [compHat, left]

theorem hat_right (i : Fin (m + 2)) (x : ℝ) :
    G.compHat (right i) x = hat G.pos i x := by simp [compHat, right]

theorem compHat_rev (i : Knot m) (x : ℝ) : G.compHat i.rev (-x) = G.compHat i x := by
  rcases cases_half i with ⟨j, rfl⟩ | ⟨j, rfl⟩ <;>
    simp [rev_left, rev_right, hat_left, hat_right]

theorem right_support (i : Fin (m + 2)) {x : ℝ} (hx : x ∉ Set.Icc (1 : ℝ) 2) :
    G.compHat (right i) x = 0 := by
  rw [hat_right, hat, faceHat, piecewiseLinear, dite_eq_right]
  rintro ⟨j, hl, hr⟩
  exact hx ⟨(G.pos_mem j.castSucc).1.trans hl, hr.trans (G.pos_mem j.succ).2⟩

theorem left_support (i : Fin (m + 2)) {x : ℝ} (hx : x ∉ Set.Icc (-2 : ℝ) (-1)) :
    G.compHat (left i) x = 0 := by
  rw [hat_left, ← hat_right]
  apply G.right_support
  exact fun h => hx ⟨by linarith [h.2], by linarith [h.1]⟩

theorem compHat_knot (i j : Knot m) :
    G.compHat i (G.knots j) = if j = i then 1 else 0 := by
  rcases cases_half i with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;>
    rcases cases_half j with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · rw [hat_left, knots_left, neg, neg_neg, hat, faceHat, piecewiseLinear_knot _ G.mono]
    simp [left]
  · rw [knots_right, G.left_support i (fun h => by linarith [h.2, (G.pos_mem j).1])]
    simp [left, right]
  · rw [knots_left, neg, G.right_support i (fun h => by linarith [h.1, (G.pos_mem j.rev).1])]
    simp [left, right]
  · rw [hat_right, knots_right, hat, faceHat, piecewiseLinear_knot _ G.mono]
    simp [right]

private theorem pos_cell {x : ℝ} (hx : x ∈ Set.Icc (1 : ℝ) 2) :
    ∃ (j : Fin (m + 1)) (t : ℝ), 0 ≤ t ∧ t ≤ 1 ∧
      x = (1 - t) * G.pos j.castSucc + t * G.pos j.succ :=
  exists_knot_convex G.pos (fun j => G.mono.monotone (Fin.castSucc_le_succ j))
    (G.first.trans_le hx.1) (hx.2.trans_eq G.last.symm)

private theorem continuous_right (j : Fin (m + 2)) :
    ContinuousOn (G.compHat (right j)) twoCompSet := by
  refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Icc
  · exact continuousOn_const.congr fun _ hx => G.right_support j fun h =>
      by linarith [hx.2, h.1]
  let S := fun k : Fin (m + 1) => Set.Icc (G.pos k.castSucc) (G.pos k.succ)
  refine ((locallyFinite_of_finite S).continuousOn_iUnion (fun _ => isClosed_Icc)
    (g := G.compHat (right j)) ?_).mono ?_
  · intro k
    let v := fun i => if i = j then (1 : ℝ) else 0
    have h : Continuous (cellLine G.pos v k) := by unfold cellLine; fun_prop
    exact h.continuousOn.congr fun x hx =>
      (G.hat_right j x).trans (piecewiseLinear_on_cell v G.mono k hx)
  · intro x hx
    obtain ⟨k, t, ht, hu, he⟩ := G.pos_cell hx
    have hd := sub_nonneg.mpr (G.mono.monotone (Fin.castSucc_le_succ k))
    exact Set.mem_iUnion.mpr ⟨k, by
      constructor <;> linarith only [he, mul_nonneg ht hd, mul_nonneg (sub_nonneg.mpr hu) hd]⟩

theorem compHat_continuous (i : Knot m) :
    Continuous fun x : TwoComp => G.compHat i x := by
  apply (continuousOn_iff_continuous_domRestrict (s := twoCompSet) (f := G.compHat i)).mp
  rcases cases_half i with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · have hm : Set.MapsTo (fun x : ℝ => -x) twoCompSet twoCompSet := by
      rintro x (h | h)
      · exact Or.inr ⟨by linarith [h.2], by linarith [h.1]⟩
      · exact Or.inl ⟨neg_le_neg h.2, neg_le_neg h.1⟩
    refine ((G.continuous_right j.rev).comp continuous_neg.continuousOn hm).congr ?_
    intro x _
    simp [hat_left, hat_right]
  · exact G.continuous_right j

private def InCell (x : ℝ) : Prop :=
  ∃ (a b : Knot m) (t : ℝ), 0 ≤ t ∧ t ≤ 1 ∧
    x = (1 - t) * G.knots a + t * G.knots b ∧
    |x - G.knots a| ≤ G.compMesh ∧ |x - G.knots b| ≤ G.compMesh ∧
    ∀ i, G.compHat i x =
      (1 - t) * (if a = i then 1 else 0) + t * (if b = i then 1 else 0)

private theorem right_cell {x : ℝ} (hx : x ∈ Set.Icc (1 : ℝ) 2) : G.InCell x := by
  obtain ⟨j, t, ht, hu, he⟩ := G.pos_cell hx
  have hd := sub_nonneg.mpr (G.mono.monotone (Fin.castSucc_le_succ j))
  have hm : G.pos j.succ - G.pos j.castSucc ≤ G.compMesh :=
    le_sup' (f := fun i : Fin (m + 1) => G.pos i.succ - G.pos i.castSucc) (mem_univ j)
  refine ⟨right j.castSucc, right j.succ, t, ht, hu, ?_, ?_, ?_, ?_⟩
  · rwa [knots_right, knots_right]
  · rw [knots_right, abs_le]
    constructor <;> linarith [mul_nonneg ht hd, mul_nonneg (sub_nonneg.mpr hu) hd]
  · rw [knots_right, abs_le]
    constructor <;> linarith [mul_nonneg ht hd, mul_nonneg (sub_nonneg.mpr hu) hd]
  · intro i
    rcases cases_half i with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · rw [G.left_support k (fun h => by linarith [hx.1, h.2])]
      simp [left, right]
    · rw [hat_right, he, hat, faceHat, piecewiseLinear_affine _ G.mono j ht hu]
      simp [right]

private theorem cell (x : TwoComp) : G.InCell x := by
  rcases x.property with h | h
  · obtain ⟨a, b, t, ht, hu, he, ha, hb, hf⟩ :=
      G.right_cell (x := -x.val) ⟨by linarith [h.2], by linarith [h.1]⟩
    refine ⟨a.rev, b.rev, t, ht, hu, ?_, ?_, ?_, ?_⟩
    · rw [knots_rev, knots_rev]
      linarith
    · rwa [knots_rev, sub_neg_eq_add, ← abs_neg, neg_add, ← sub_eq_add_neg]
    · rwa [knots_rev, sub_neg_eq_add, ← abs_neg, neg_add, ← sub_eq_add_neg]
    · intro i
      rw [← G.compHat_rev, hf]
      simp [Fin.rev_eq_iff]
  · exact G.right_cell h

theorem compHat_nonneg (i : Knot m) (x : TwoComp) : 0 ≤ G.compHat i x := by
  obtain ⟨a, b, t, ht, hu, _, _, _, hf⟩ := G.cell x
  rw [hf]
  have := sub_nonneg.mpr hu
  split_ifs <;> positivity

theorem compHat_sum (x : TwoComp) : ∑ i, G.compHat i x = 1 := by
  obtain ⟨a, b, t, _, _, _, _, _, hf⟩ := G.cell x
  simp [hf, sum_add_distrib]

theorem compHat_coord (x : TwoComp) : ∑ i, G.knots i * G.compHat i x = x.val := by
  obtain ⟨a, b, t, _, _, he, _, _, hf⟩ := G.cell x
  simp only [hf]
  simp [he, add_mul, sum_add_distrib, mul_comm]

def modulus (f : C(TwoComp, ℝ)) (δ : ℝ) :=
  sSup (insert 0 {r : ℝ | ∃ x y, dist x y ≤ δ ∧ r = |f x - f y|})

theorem modulus_le {f : C(TwoComp, ℝ)} {δ ε : ℝ} (he : 0 ≤ ε)
    (h : ∀ x y, dist x y ≤ δ → |f x - f y| ≤ ε) : modulus f δ ≤ ε := by
  apply csSup_le (Set.insert_nonempty ..)
  rintro r (rfl | ⟨x, y, hxy, rfl⟩)
  · exact he
  · exact h x y hxy

theorem le_modulus (f : C(TwoComp, ℝ)) {x y : TwoComp} {δ : ℝ} (h : dist x y ≤ δ) :
    |f x - f y| ≤ modulus f δ := by
  refine le_csSup ⟨‖f‖ + ‖f‖, ?_⟩ (Or.inr ⟨x, y, h, rfl⟩)
  rintro r (rfl | ⟨u, v, _, rfl⟩)
  · positivity
  · rw [← Real.norm_eq_abs]
    exact (norm_sub_le ..).trans (add_le_add (f.norm_coe_le_norm u) (f.norm_coe_le_norm v))

theorem interpolation (f : C(TwoComp, ℝ)) (x : TwoComp) :
    |f x - ∑ i, f (G.node i) * G.compHat i x| ≤ modulus f G.compMesh := by
  obtain ⟨a, b, t, ht, hu, _, ha, hb, hf⟩ := G.cell x
  have hd (i : Knot m) : dist x (G.node i) = |x.val - G.knots i| := Real.dist_eq ..
  have h₁ := abs_le.mp (le_modulus f ((hd a).trans_le ha))
  have h₂ := abs_le.mp (le_modulus f ((hd b).trans_le hb))
  simp only [hf, mul_add, sum_add_distrib, mul_ite, mul_one, mul_zero, sum_ite_eq,
    mem_univ, ite_true]
  rw [abs_le]
  constructor <;> linarith only [mul_le_mul_of_nonneg_left h₁.1 (sub_nonneg.mpr hu),
    mul_le_mul_of_nonneg_left h₁.2 (sub_nonneg.mpr hu), mul_le_mul_of_nonneg_left h₂.1 ht,
    mul_le_mul_of_nonneg_left h₂.2 ht]

end TwoCompGrid

/-! ## Cubic polynomials and allowed character dimensions -/

open Polynomial Barycentric

def cubicW : ℝ[X] := X ^ 3 - C 3 * X

theorem cubicW_eval (t : ℝ) : cubicW.eval t = t ^ 3 - 3 * t := by
  simp [cubicW]

theorem cubicW_neg : cubicW.comp (-X) = -cubicW := by
  rw [cubicW, sub_comp, X_pow_comp, C_mul_comp, X_comp]
  ring

theorem cubicW_mem (t : Domain 2) : cubicW.eval t.val ∈ Domain 2 := by
  rw [cubicW_eval]
  constructor
  · linarith only [mul_nonneg (sub_nonneg.mpr t.property.1) (sq_nonneg (t.val - 1))]
  · linarith only [mul_nonneg (sub_nonneg.mpr t.property.2) (sq_nonneg (t.val + 1))]

def fiberValue (t : Domain 2) : Domain 2 := ⟨_, cubicW_mem t⟩

/-- Both extreme branches cover the closed interval, even at the critical values. -/
theorem outer_preimages (w : Domain 2) :
    ∃ l r : Domain 2, l.val ≤ -1 ∧ 1 ≤ r.val ∧ fiberValue l = w ∧ fiberValue r = w := by
  have hc : Continuous (fun x : ℝ => cubicW.eval x) := by simp_rw [cubicW_eval]; fun_prop
  obtain ⟨l, hl, el⟩ := intermediate_value_Icc (by norm_num : (-2 : ℝ) ≤ -1) hc.continuousOn
    (show w.val ∈ Set.Icc _ _ by norm_num [cubicW_eval])
  obtain ⟨r, hr, er⟩ := intermediate_value_Icc (by norm_num : (1 : ℝ) ≤ 2) hc.continuousOn
    (show w.val ∈ Set.Icc _ _ by norm_num [cubicW_eval])
  exact ⟨⟨l, hl.1, by linarith [hl.2]⟩, ⟨r, by linarith [hr.1], hr.2⟩, hl.2, hr.1,
    Subtype.ext el, Subtype.ext er⟩

theorem cubicW_image : (fun t => cubicW.eval t) '' Domain 2 = Domain 2 := by
  ext x
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact cubicW_mem ⟨t, ht⟩
  · intro hx
    obtain ⟨l, _, _, _, he, _⟩ := outer_preimages ⟨x, hx⟩
    exact ⟨l.val, l.property, congrArg Subtype.val he⟩

def IsCubicFiberPoly (p : ℝ[X]) : Prop :=
  ∃ A B : ℝ[X], p = A.comp cubicW + X * B.comp cubicW

namespace IsCubicFiberPoly

variable {p q : ℝ[X]}

theorem add (hp : IsCubicFiberPoly p) (hq : IsCubicFiberPoly q) : IsCubicFiberPoly (p + q) := by
  obtain ⟨A, B, rfl⟩ := hp
  obtain ⟨D, E, rfl⟩ := hq
  refine ⟨A + D, B + E, ?_⟩
  rw [add_comp, add_comp, mul_add]
  abel

theorem const (h : ℝ) : IsCubicFiberPoly (C h) :=
  ⟨C h, 0, by simp⟩

theorem smul (hp : IsCubicFiberPoly p) (h : ℝ) : IsCubicFiberPoly (h • p) := by
  obtain ⟨A, B, rfl⟩ := hp
  exact ⟨h • A, h • B, by rw [smul_comp, smul_comp, smul_add, mul_smul_comm]⟩

theorem reflect (hp : IsCubicFiberPoly p) : IsCubicFiberPoly (p.comp (-X)) := by
  obtain ⟨A, B, rfl⟩ := hp
  refine ⟨A.comp (-X), -(B.comp (-X)), ?_⟩
  rw [add_comp, mul_comp, X_comp, comp_assoc, comp_assoc, cubicW_neg, neg_comp,
    comp_assoc, comp_assoc, neg_comp, X_comp, neg_mul, mul_neg]

end IsCubicFiberPoly

/-- The indices are character degrees. Their dimensions are one larger. -/
def allowedCharacters : Submodule ℝ ℝ[X] :=
  Submodule.span ℝ {p | ∃ k : ℕ, ¬3 ∣ k + 1 ∧
    (Chebyshev.U ℝ k).comp (C (1 / 2) * X) = p}

private def halfT : Polynomial.Sequence ℝ where
  elems' j := (Chebyshev.T ℝ j).comp (C (1 / 2) * X)
  degree_eq' j := by
    have h := degree_C_mul_X (by norm_num : (1 / 2 : ℝ) ≠ 0)
    rw [degree_comp (by rw [h]; exact zero_lt_one), h, mul_one, Chebyshev.degree_T]
    simp

private theorem eq_on_cos {p q : ℝ[X]}
    (he : ∀ θ : ℝ, p.eval (2 * Real.cos θ) = q.eval (2 * Real.cos θ)) : p = q := by
  apply eq_of_infinite_eval_eq
  refine (Set.Icc_infinite (by norm_num : (-2 : ℝ) < 2)).mono ?_
  intro x hx
  have h := he (Real.arccos (x / 2))
  rw [Real.cos_arccos (by linarith [hx.1]) (by linarith [hx.2]),
    show 2 * (x / 2) = x by ring] at h
  exact h

private theorem allowed_U (k : ℕ) (hk : ¬3 ∣ k + 1) :
    (Chebyshev.U ℝ k).comp (C (1 / 2) * X) ∈ allowedCharacters :=
  Submodule.subset_span ⟨k, hk, rfl⟩

private theorem allowed_halfT (j : ℕ) :
    (halfT j).comp cubicW ∈ allowedCharacters ∧
      X * (halfT j).comp cubicW ∈ allowedCharacters := by
  by_cases hj : j = 0
  · subst j
    have h₀ := allowed_U 0 (by decide)
    have h₁ := allowed_U 1 (by decide)
    have hx : (Chebyshev.U ℝ ((1 : ℕ) : ℤ)).comp (C (1 / 2) * X) = X := by
      apply eq_on_cos
      intro θ
      simp [Chebyshev.U_one]
    rw [hx] at h₁
    simpa [halfT, Chebyshev.T_zero, Chebyshev.U_zero] using And.intro h₀ h₁
  have hj' : 1 ≤ j := by omega
  let U (k : ℕ) := (Chebyshev.U ℝ k).comp (C (1 / 2) * X)
  have h (p : ℝ[X]) (a b : ℕ) (ha : ¬3 ∣ a + 1) (hb : ¬3 ∣ b + 1)
      (he : (2 : ℝ) • p = U a - U b) : p ∈ allowedCharacters := by
    rw [← inv_smul_smul₀ (by norm_num : (2 : ℝ) ≠ 0) p, he]
    exact allowedCharacters.smul_mem _ (allowedCharacters.sub_mem (allowed_U a ha)
      (allowed_U b hb))
  have hs (x : ℝ) : 1 / 2 * x = x / 2 := by ring
  constructor
  · apply h _ (3 * j) (3 * j - 2) (by omega) (by omega)
    apply eq_on_cos
    intro θ
    simp only [halfT, U, eval_smul, smul_eq_mul, eval_comp, eval_sub, eval_mul,
      eval_C, eval_X, cubicW_eval, hs]
    exact cheb_cubic_T_eq_on_cos hj' θ
  · apply h _ (3 * j + 1) (3 * j - 3) (by omega) (by omega)
    apply eq_on_cos
    intro θ
    simp only [halfT, U, eval_smul, smul_eq_mul, eval_comp, eval_sub, eval_mul,
      eval_C, eval_X, cubicW_eval, hs]
    rw [← mul_assoc]
    exact cheb_cubic_mul_T_eq_on_cos hj' θ

private theorem allowed_comp (A : ℝ[X]) :
    A.comp cubicW ∈ allowedCharacters ∧ X * A.comp cubicW ∈ allowedCharacters := by
  have hA : A ∈ Submodule.span ℝ (Set.range halfT) := by
    rw [halfT.span (fun i => isUnit_iff_ne_zero.mpr (leadingCoeff_ne_zero.mpr (halfT.ne_zero i)))]
    trivial
  induction hA using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨j, rfl⟩ := hp
    exact allowed_halfT j
  | zero => simp
  | add p q _ _ hp hq =>
    rw [add_comp, mul_add]
    exact ⟨allowedCharacters.add_mem hp.1 hq.1, allowedCharacters.add_mem hp.2 hq.2⟩
  | smul a p _ hp =>
    rw [smul_comp, mul_smul_comm]
    exact ⟨allowedCharacters.smul_mem _ hp.1, allowedCharacters.smul_mem _ hp.2⟩

theorem IsCubicFiberPoly.mem_allowedCharacters {p : ℝ[X]} (hp : IsCubicFiberPoly p) :
    p ∈ allowedCharacters := by
  obtain ⟨A, B, rfl⟩ := hp
  exact allowedCharacters.add_mem (allowed_comp A).1 (allowed_comp B).2

/-! ## Common Bernstein approximation and regularization -/

open Finset

variable {m : ℕ}

def fiberBary (a b : C(Domain 2, ℝ)) (t : Domain 2) :=
  a (fiberValue t) + t.val * b (fiberValue t)

/-- Continuous affine coefficients of the exact kernel, before approximation. -/
structure CubicWeights (G : TwoCompGrid m) where
  a : Knot m → C(Domain 2, ℝ)
  b : Knot m → C(Domain 2, ℝ)
  pos : ∀ i t, 0 ≤ fiberBary (a i) (b i) t
  total : ∀ t, ∑ i, fiberBary (a i) (b i) t = 1
  symmetry : ∀ i t, fiberBary (a i.rev) (b i.rev) (reflect t) = fiberBary (a i) (b i) t
  coord : ∀ t, ∑ i, G.knots i * fiberBary (a i) (b i) t = t.val

local instance : Fact (0 < (2 : ℝ)) := ⟨by norm_num⟩

namespace CubicWeights

variable {G : TwoCompGrid m} (w : CubicWeights G)

def bary (i : Knot m) := fiberBary (w.a i) (w.b i)

/-- Uniqueness of affine interpolation uses just two distinct roots on every fiber. -/
theorem coefficient_sums : ∑ i, w.a i = 1 ∧ ∑ i, w.b i = 0 := by
  have ht (t : Domain 2) : (∑ i, w.a i) (fiberValue t) +
      t.val * (∑ i, w.b i) (fiberValue t) = 1 := by
    rw [_root_.sum_apply, _root_.sum_apply, mul_sum, ← sum_add_distrib]
    exact w.total t
  have h (x : Domain 2) : (∑ i, w.a i) x = 1 ∧ (∑ i, w.b i) x = 0 := by
    obtain ⟨l, r, hl, hr, el, er⟩ := outer_preimages x
    have h₁ := ht l
    have h₂ := ht r
    rw [el] at h₁
    rw [er] at h₂
    have hz : (r.val - l.val) * (∑ i, w.b i) x = 0 := by linarith
    have hb := (mul_eq_zero.mp hz).resolve_left (by linarith)
    rw [hb, mul_zero, add_zero] at h₁
    exact ⟨h₁, hb⟩
  exact ⟨ContinuousMap.ext fun x => (h x).1, ContinuousMap.ext fun x => (h x).2⟩

variable (N : ℕ) (h : ℝ)

/-- The same Bernstein operator acts on both coefficients of every row. -/
def P (i : Knot m) : ℝ[X] :=
  (bernsteinIcc 2 N (w.a i)).comp cubicW + X * (bernsteinIcc 2 N (w.b i)).comp cubicW

def p (i : Knot m) : ℝ[X] :=
  (1 / (2 * (1 + ((2 * (m + 2) : ℕ) : ℝ) * h))) •
    ((w.P N i + C h) + ((w.P N i.rev).comp (-X) + C h))

theorem P_fiber (i : Knot m) : IsCubicFiberPoly (w.P N i) := ⟨_, _, rfl⟩

theorem p_fiber (i : Knot m) : IsCubicFiberPoly (w.p N h i) :=
  (((w.P_fiber N i).add (.const h)).add
    ((w.P_fiber N i.rev).reflect.add (.const h))).smul _

theorem p_allowed (i : Knot m) : w.p N h i ∈ allowedCharacters :=
  (w.p_fiber N h i).mem_allowedCharacters

theorem P_degree (i : Knot m) : (w.P N i).natDegree ≤ 3 * N + 1 := by
  have hw : cubicW.natDegree ≤ 3 := by
    refine (natDegree_sub_le _ _).trans (max_le (by simp) ?_)
    exact natDegree_mul_le.trans (by simp)
  have hd (g : C(Domain 2, ℝ)) : ((bernsteinIcc 2 N g).comp cubicW).natDegree ≤ 3 * N := by
    rw [natDegree_comp, Nat.mul_comm 3]
    exact Nat.mul_le_mul (bernsteinIcc_degree ..) hw
  refine (natDegree_add_le _ _).trans (max_le ((hd _).trans (by omega))
    (natDegree_mul_le.trans ?_))
  rw [natDegree_X, Nat.add_comm 1]
  exact Nat.add_le_add_right (hd _) _

theorem p_degree (i : Knot m) : (w.p N h i).natDegree ≤ 3 * N + 1 := by
  refine (natDegree_smul_le _ _).trans ((natDegree_add_le _ _).trans (max_le
    ((natDegree_add_le _ _).trans (max_le (w.P_degree N i) (by simp)))
    ((natDegree_add_le _ _).trans (max_le ?_ (by simp)))))
  rw [natDegree_comp, natDegree_neg, natDegree_X, mul_one]
  exact w.P_degree N _

theorem P_total : ∑ i, w.P N i = 1 := by
  unfold P
  rw [sum_add_distrib, ← mul_sum, ← Polynomial.sum_comp, ← Polynomial.sum_comp,
    ← map_sum, ← map_sum, w.coefficient_sums.1, w.coefficient_sums.2, bernsteinIcc_one,
    map_zero, one_comp, zero_comp, mul_zero, add_zero]

theorem p_total (hh : 0 ≤ h) : ∑ i, w.p N h i = 1 := by
  have hr : ∑ i : Knot m, w.P N i.rev = 1 :=
    (Equiv.sum_comp Fin.revPerm (w.P N)).trans (w.P_total N)
  have hc : (1 : ℝ[X]) + ((2 * (m + 2) : ℕ) : ℝ) • C h =
      (1 + ((2 * (m + 2) : ℕ) : ℝ) * h) • (1 : ℝ[X]) := by
    rw [add_smul, one_smul, mul_smul, ← Polynomial.C_mul' h, mul_one]
  unfold p
  rw [← Finset.smul_sum, sum_add_distrib, sum_add_distrib, sum_add_distrib,
    ← Polynomial.sum_comp, hr, one_comp, w.P_total, sum_const, card_univ,
    Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, hc, ← two_smul ℝ, ← mul_smul (2 : ℝ),
    one_div, inv_smul_smul₀ (by positivity)]

theorem p_rev (i : Knot m) (t : ℝ) : (w.p N h i.rev).eval (-t) = (w.p N h i).eval t := by
  simp only [p, eval_smul, eval_add, eval_comp, eval_neg, eval_X, Fin.rev_rev, neg_neg, eval_C]
  congr 1
  exact add_comm ..

def Fits : Prop := ∀ i (t : Domain 2), |(w.P N i).eval t.val - w.bary i t| ≤ h

theorem eventually_fits (hh : 0 < h) : ∀ᶠ k in atTop, w.Fits k h := by
  have ha (i) := Metric.tendstoUniformly_iff.mp (bernsteinIcc_uniform (w.a i))
    (h / 3) (by positivity)
  have hb (i) := Metric.tendstoUniformly_iff.mp (bernsteinIcc_uniform (w.b i))
    (h / 3) (by positivity)
  filter_upwards [Filter.eventually_all.mpr ha, Filter.eventually_all.mpr hb] with k h₁ h₂ i t
  have e (g : C(Domain 2, ℝ))
      (hg : dist (g (fiberValue t)) ((bernsteinIcc 2 k g).eval (fiberValue t).val) < h / 3) :
      |(bernsteinIcc 2 k g).eval (fiberValue t).val - g (fiberValue t)| ≤ h / 3 := by
    rw [dist_comm, Real.dist_eq] at hg
    exact hg.le
  simp only [P, eval_add, eval_comp, eval_mul, eval_X, bary, fiberBary]
  rw [add_sub_add_comm, ← mul_sub]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul]
  exact (add_le_add (e _ (h₁ i (fiberValue t))) (mul_le_mul (abs_le.mpr t.property)
    (e _ (h₂ i (fiberValue t))) (abs_nonneg _) (by norm_num))).trans (by linarith)

theorem p_nonneg (hh : 0 ≤ h) (hf : w.Fits N h) (i : Knot m) (t : Domain 2) :
    0 ≤ (w.p N h i).eval t.val := by
  have hp (j : Knot m) (x : Domain 2) : 0 ≤ (w.P N j).eval x.val + h := by
    have hz : 0 ≤ w.bary j x := w.pos j x
    linarith [(abs_le.mp (hf j x)).1]
  simp only [p, eval_smul, smul_eq_mul, eval_add, eval_C, eval_comp, eval_neg, eval_X]
  exact mul_nonneg (by positivity) (add_nonneg (hp i t) (hp i.rev (reflect t)))

theorem p_error (hh : 0 ≤ h) (hf : w.Fits N h) (i : Knot m) (t : Domain 2) :
    |(w.p N h i).eval t.val - w.bary i t| ≤
      2 * h + ((2 * (m + 2) : ℕ) : ℝ) * h * (w.p N h i).eval t.val := by
  have he : 2 * (1 + ((2 * (m + 2) : ℕ) : ℝ) * h) * (w.p N h i).eval t.val =
      ((w.P N i).eval t.val + h) + ((w.P N i.rev).eval (-t.val) + h) := by
    simp only [p, eval_smul, smul_eq_mul, eval_add, eval_C, eval_comp, eval_neg, eval_X]
    rw [one_div, mul_inv_cancel_left₀ (by positivity)]
  have hn := mul_nonneg (mul_nonneg (Nat.cast_nonneg (α := ℝ) (2 * (m + 2))) hh)
    (w.p_nonneg N h hh hf i t)
  have hr : |(w.P N i.rev).eval (-t.val) - w.bary i t| ≤ h := by
    have hr := hf i.rev (reflect t)
    unfold bary at *
    rwa [w.symmetry] at hr
  rw [abs_le]
  constructor <;> linarith [abs_le.mp (hf i t), abs_le.mp hr]

end CubicWeights

/-- The degree is chosen after the grid and tolerance. -/
structure CubicStage where
  size : ℕ
  grid : TwoCompGrid size
  weights : CubicWeights grid
  degree : ℕ
  error : ℝ
  positive : 0 < error
  fits : weights.Fits degree error

namespace CubicStage

def ofWeights {G : TwoCompGrid m} (w : CubicWeights G) {h : ℝ} (hh : 0 < h) : CubicStage :=
  ⟨m, G, w, (w.eventually_fits h hh).exists.choose, h, hh,
    (w.eventually_fits h hh).exists.choose_spec⟩

variable (s : CubicStage)

def loss := ((2 * (s.size + 2) : ℕ) : ℝ) * s.error

def apply (v : Knot s.size → ℝ) (t : Domain 2) :=
  ∑ i, v i * (s.weights.p s.degree s.error i).eval t.val

theorem apply_error {v : Knot s.size → ℝ} {B : ℝ} (hb : 0 ≤ B) (hv : ∀ i, |v i| ≤ B)
    (t : Domain 2) :
    |s.apply v t - ∑ i, v i * s.weights.bary i t| ≤ 3 * B * s.loss := by
  have ht : ∑ i, (s.weights.p s.degree s.error i).eval t.val = 1 := by
    rw [← eval_finsetSum, s.weights.p_total _ _ s.positive.le, eval_one]
  unfold apply
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs ..).trans (le_trans
    (b := ∑ i, B * (2 * s.error + s.loss * (s.weights.p s.degree s.error i).eval t.val))
    (sum_le_sum fun i _ => ?_) ?_)
  · rw [← mul_sub, abs_mul]
    exact mul_le_mul (hv i) (s.weights.p_error _ _ s.positive.le s.fits i t) (abs_nonneg _) hb
  · rw [← mul_sum, sum_add_distrib, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← mul_sum, ht]
    unfold loss
    ring_nf
    exact le_rfl

def approx (f : C(TwoComp, ℝ)) := s.apply fun i => f (s.grid.node i)

def coord := s.apply s.grid.knots

theorem coord_bound (t : Domain 2) : |s.coord t - t.val| ≤ 3 * 2 * s.loss := by
  have hb (i : Knot s.size) : |s.grid.knots i| ≤ 2 := by
    rw [abs_le]
    rcases s.grid.knots_mem i with h | h <;> constructor <;> linarith [h.1, h.2]
  have h := s.apply_error (by norm_num) hb t
  unfold CubicWeights.bary at h
  rwa [s.weights.coord] at h

variable (J : Domain 2 → Measure TwoComp) [∀ x, IsProbabilityMeasure (J x)]

/-- Integration against the exact row gives the barycentric weights of the hats. -/
def Represents : Prop :=
  ∀ i t, s.weights.bary i t = ∫ y : TwoComp, s.grid.compHat i y.val ∂J t

theorem kernel_bound (hw : s.Represents J) (f : C(TwoComp, ℝ)) (t : Domain 2) :
    |s.approx f t - ∫ y, f y ∂J t| ≤ 3 * ‖f‖ * s.loss + TwoCompGrid.modulus f s.grid.compMesh := by
  let v := fun i => f (s.grid.node i)
  let F := fun i (y : TwoComp) => v i * s.grid.compHat i y.val
  have hi (i) : Integrable (F i) (J t) :=
    (continuous_const.mul (s.grid.compHat_continuous i)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hs : ∑ i, v i * s.weights.bary i t = ∫ y, ∑ i, F i y ∂J t := by
    rw [integral_finsetSum _ (fun i _ => hi i)]
    refine sum_congr rfl fun i _ => ?_
    rw [hw i t, ← integral_const_mul]
  refine (abs_sub_le _ (∑ i, v i * s.weights.bary i t) _).trans (add_le_add
    (s.apply_error (norm_nonneg f) (fun i => ?_) t) ?_)
  · rw [← Real.norm_eq_abs]
    exact f.norm_coe_le_norm _
  rw [abs_sub_comm, hs, ← integral_sub
    (f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (integrable_finsetSum _ (fun i _ => hi i)), ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (C := TwoCompGrid.modulus f s.grid.compMesh)
    ?_).trans (by simp)
  filter_upwards with y
  rw [Real.norm_eq_abs]
  exact s.grid.interpolation f y

variable (u : ℕ → CubicStage) (hl : Tendsto (fun k => (u k).loss) atTop (𝓝 0))

include hl

theorem coord_uniform : TendstoUniformly (fun k => (u k).coord) Subtype.val atTop := by
  rw [Metric.tendstoUniformly_iff]
  intro ε he
  have h := hl.const_mul (3 * 2)
  rw [mul_zero] at h
  filter_upwards [h.eventually (gt_mem_nhds he)] with k hk t
  rw [dist_comm, Real.dist_eq]
  exact ((u k).coord_bound t).trans_lt hk

omit hl in
private theorem uniform_sup {F : ℕ → Domain 2 → ℝ} {f : Domain 2 → ℝ}
    (hu : TendstoUniformly F f atTop) :
    Tendsto (fun k => ⨆ t, |F k t - f t|) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  let : Nonempty (Domain 2) := ⟨⟨0, by constructor <;> norm_num⟩⟩
  filter_upwards [Metric.tendstoUniformly_iff.mp hu _ (half_pos he)] with k hk
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (Real.iSup_nonneg fun _ => abs_nonneg _)]
  refine lt_of_le_of_lt (ciSup_le fun t => ?_) (half_lt_self he)
  rw [abs_sub_comm, ← Real.dist_eq]
  exact (hk t).le

theorem coord_sup :
    Tendsto (fun k => ⨆ t : Domain 2, |(u k).coord t - t.val|) atTop (𝓝 0) :=
  uniform_sup (coord_uniform u hl)

variable (hm : Tendsto (fun k => (u k).grid.compMesh) atTop (𝓝 0))
  (hw : ∀ k, (u k).Represents J)

include hm hw

theorem kernel_uniform (f : C(TwoComp, ℝ)) :
    TendstoUniformly (fun k => (u k).approx f) (fun t => ∫ y, f y ∂J t) atTop := by
  rw [Metric.tendstoUniformly_iff]
  intro ε he
  obtain ⟨δ, hd, hδ⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous f.continuous) _ (half_pos he)
  have h := hl.const_mul (3 * ‖f‖)
  rw [mul_zero] at h
  filter_upwards [h.eventually (gt_mem_nhds (half_pos he)), hm.eventually (gt_mem_nhds hd)]
    with k hk hkm t
  rw [dist_comm, Real.dist_eq]
  refine ((u k).kernel_bound J (hw k) f t).trans_lt ?_
  refine (add_lt_add_of_lt_of_le hk (TwoCompGrid.modulus_le (half_pos he).le ?_)).trans_eq
    (add_halves ε)
  intro x y hxy
  rw [← Real.dist_eq]
  exact (hδ (hxy.trans_lt hkm)).le

theorem kernel_sup (f : C(TwoComp, ℝ)) :
    Tendsto (fun k => ⨆ t, |(u k).approx f t - ∫ y, f y ∂J t|) atTop (𝓝 0) :=
  uniform_sup (kernel_uniform J u hl hm hw f)

end CubicStage

/-! ## The two extreme roots and their mean-preserving law -/

namespace CubicFiber

abbrev RightInterval := Set.Icc (1 : ℝ) 2

def branch (x : RightInterval) : Domain 2 :=
  fiberValue ⟨x.val, by linarith [x.property.1], x.property.2⟩

theorem branch_strict : StrictMono branch := by
  intro x y h
  change x.val < y.val at h
  change cubicW.eval x.val < cubicW.eval y.val
  rw [cubicW_eval, cubicW_eval]
  have hx := x.property.1
  have hy := hx.trans_lt h
  have hp : 0 < y.val ^ 2 + x.val * y.val + x.val ^ 2 - 3 := by
    nlinarith
  linarith only [mul_pos (sub_pos.mpr h) hp]

def branchEquiv : RightInterval ≃ₜ Domain 2 := by
  have hs : Function.Surjective branch := by
    intro w
    obtain ⟨_, r, _, hr, _, e⟩ := outer_preimages w
    exact ⟨⟨r.val, hr, r.property.2⟩, e⟩
  let e := Equiv.ofBijective branch ⟨branch_strict.injective, hs⟩
  have hc : Continuous branch := by
    unfold branch fiberValue
    simp_rw [cubicW_eval]
    fun_prop
  exact Continuous.homeoOfEquivCompactToT2 (f := e) hc

def rightRoot (w : Domain 2) : TwoComp :=
  ⟨(branchEquiv.symm w).val, Or.inr (branchEquiv.symm w).property⟩

def leftRoot (w : Domain 2) : TwoComp :=
  ⟨-(rightRoot (reflect w)).val, Or.inl
    ⟨neg_le_neg (branchEquiv.symm (reflect w)).property.2,
      neg_le_neg (branchEquiv.symm (reflect w)).property.1⟩⟩

theorem right_continuous : Continuous rightRoot := by unfold rightRoot; fun_prop

theorem left_continuous : Continuous leftRoot := by
  have := right_continuous
  unfold leftRoot Barycentric.reflect
  fun_prop

theorem right_eq (w : Domain 2) : cubicW.eval (rightRoot w).val = w.val :=
  congrArg Subtype.val (branchEquiv.apply_symm_apply w)

theorem left_eq (w : Domain 2) : cubicW.eval (leftRoot w).val = w.val := by
  change cubicW.eval (-(rightRoot (reflect w)).val) = w.val
  have he := right_eq (reflect w)
  change cubicW.eval _ = -w.val at he
  rw [cubicW_eval] at he ⊢
  linarith

theorem separated (w : Domain 2) : (leftRoot w).val < (rightRoot w).val := by
  change -(branchEquiv.symm (reflect w)).val < (branchEquiv.symm w).val
  linarith [(branchEquiv.symm (reflect w)).property.1, (branchEquiv.symm w).property.1]

theorem fiber_reflect (t : Domain 2) : fiberValue (reflect t) = reflect (fiberValue t) := by
  apply Subtype.ext
  change cubicW.eval (-t.val) = -cubicW.eval t.val
  rw [cubicW_eval, cubicW_eval]
  ring

theorem le_right (t : Domain 2) : t.val ≤ (rightRoot (fiberValue t)).val := by
  by_cases h : 1 ≤ t.val
  · exact le_of_eq (congrArg Subtype.val
      (branchEquiv.symm_apply_apply (⟨t.val, h, t.property.2⟩ : RightInterval))).symm
  · exact (le_of_not_ge h).trans (branchEquiv.symm (fiberValue t)).property.1

theorem left_le (t : Domain 2) : (leftRoot (fiberValue t)).val ≤ t.val := by
  have h := le_right (reflect t)
  rw [fiber_reflect] at h
  exact neg_le.mp h

def mass (t : Domain 2) :=
  (t.val - (leftRoot (fiberValue t)).val) /
    ((rightRoot (fiberValue t)).val - (leftRoot (fiberValue t)).val)

theorem mass_nonneg (t : Domain 2) : 0 ≤ mass t :=
  div_nonneg (sub_nonneg.mpr (left_le t)) (sub_nonneg.mpr (separated _).le)

theorem mass_reflect (t : Domain 2) :
    mass (reflect t) = ((rightRoot (fiberValue t)).val - t.val) /
      ((rightRoot (fiberValue t)).val - (leftRoot (fiberValue t)).val) := by
  unfold mass
  rw [fiber_reflect]
  simp only [leftRoot, reflect_twice]
  change (-t.val - _) / _ = _
  ring

theorem mass_sum (t : Domain 2) : mass (reflect t) + mass t = 1 := by
  rw [mass_reflect, mass, ← add_div, sub_add_sub_cancel, div_self]
  exact (sub_pos.mpr (separated _)).ne'

theorem mass_coord (t : Domain 2) :
    mass (reflect t) * (leftRoot (fiberValue t)).val +
      mass t * (rightRoot (fiberValue t)).val = t.val := by
  rw [mass_reflect, mass]
  have := sub_pos.mpr (separated (fiberValue t))
  field_simp
  ring

/-- The extreme roots carry the unique probability law with barycenter `t`. -/
def J (t : Domain 2) : Measure TwoComp :=
  ENNReal.ofReal (mass (reflect t)) • Measure.dirac (leftRoot (fiberValue t)) +
    ENNReal.ofReal (mass t) • Measure.dirac (rightRoot (fiberValue t))

instance (t : Domain 2) : IsProbabilityMeasure (J t) := by
  constructor
  simp [J, ← ENNReal.ofReal_add (mass_nonneg _) (mass_nonneg _), mass_sum]

theorem integral_J (t : Domain 2) (f : TwoComp → ℝ) :
    ∫ x, f x ∂J t = mass (reflect t) * f (leftRoot (fiberValue t)) +
      mass t * f (rightRoot (fiberValue t)) := by
  rw [J, integral_add_measure, integral_smul_measure, integral_smul_measure, integral_dirac,
    integral_dirac, ENNReal.toReal_ofReal (mass_nonneg _), ENNReal.toReal_ofReal (mass_nonneg _),
    smul_eq_mul, smul_eq_mul]
  all_goals exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top

theorem mean_J (t : Domain 2) : ∫ x : TwoComp, x.val ∂J t = t.val := by
  rw [integral_J, mass_coord]

def intercept (f : C(TwoComp, ℝ)) : C(Domain 2, ℝ) where
  toFun w := ((rightRoot w).val * f (leftRoot w) - (leftRoot w).val * f (rightRoot w)) /
    ((rightRoot w).val - (leftRoot w).val)
  continuous_toFun := by
    have := left_continuous
    have hr := right_continuous
    exact Continuous.div (by fun_prop) (by fun_prop) fun w => (sub_pos.mpr (separated w)).ne'

def slope (f : C(TwoComp, ℝ)) : C(Domain 2, ℝ) where
  toFun w := (f (rightRoot w) - f (leftRoot w)) / ((rightRoot w).val - (leftRoot w).val)
  continuous_toFun := by
    have := left_continuous
    have hr := right_continuous
    exact Continuous.div (by fun_prop) (by fun_prop) fun w => (sub_pos.mpr (separated w)).ne'

theorem affine_integral (f : C(TwoComp, ℝ)) (t : Domain 2) :
    fiberBary (intercept f) (slope f) t = ∫ x, f x ∂J t := by
  rw [integral_J, mass_reflect, mass]
  simp only [fiberBary, intercept, slope, ContinuousMap.coe_mk]
  ring

variable (G : TwoCompGrid m)

def hatMap (i : Knot m) : C(TwoComp, ℝ) :=
  ⟨fun y => G.compHat i y.val, G.compHat_continuous i⟩

theorem hat_integral (i : Knot m) (t : Domain 2) :
    fiberBary (intercept (hatMap G i)) (slope (hatMap G i)) t =
      mass (reflect t) * G.compHat i (leftRoot (fiberValue t)).val +
      mass t * G.compHat i (rightRoot (fiberValue t)).val := by
  rw [affine_integral, integral_J]
  rfl

/-- The manuscript's exact coefficients exist for every two-component grid. -/
def weights : CubicWeights G where
  a i := intercept (hatMap G i)
  b i := slope (hatMap G i)
  pos i t := by
    rw [hat_integral]
    exact add_nonneg (mul_nonneg (mass_nonneg _) (G.compHat_nonneg i _))
      (mul_nonneg (mass_nonneg _) (G.compHat_nonneg i _))
  total t := by
    simp_rw [hat_integral]
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, G.compHat_sum, G.compHat_sum,
      mul_one, mul_one, mass_sum]
  symmetry i t := by
    rw [hat_integral, hat_integral, fiber_reflect, reflect_twice]
    have hl (w : Domain 2) : (leftRoot (reflect w)).val = -(rightRoot w).val := by
      simp [leftRoot, reflect_twice]
    have hr (w : Domain 2) : (rightRoot (reflect w)).val = -(leftRoot w).val :=
      (neg_neg _).symm
    rw [hl, hr, G.compHat_rev, G.compHat_rev, add_comm]
  coord t := by
    simp_rw [hat_integral, mul_add, mul_left_comm (G.knots _) (mass _)]
    rw [sum_add_distrib, ← mul_sum, ← mul_sum, G.compHat_coord, G.compHat_coord, mass_coord]

theorem weights_bary (i : Knot m) (t : Domain 2) :
    (weights G).bary i t = ∫ y : TwoComp, G.compHat i y.val ∂J t :=
  affine_integral (hatMap G i) t

/-- A concrete diagonal choice gives loss `1 / (m + 1)` at mesh `1 / (m + 1)`. -/
def stage (m : ℕ) : CubicStage :=
  CubicStage.ofWeights (weights (TwoCompGrid.uniform m))
    (h := (1 / (m + 1 : ℝ)) / ((2 * (m + 2) : ℕ) : ℝ)) (by positivity)

theorem stage_represents (m : ℕ) : (stage m).Represents J :=
  weights_bary (TwoCompGrid.uniform m)

theorem stage_loss : Tendsto (fun m => (stage m).loss) atTop (𝓝 0) := by
  have he (k : ℕ) : (stage k).loss = 1 / (k + 1 : ℝ) := by
    change ((2 * (k + 2) : ℕ) : ℝ) * ((1 / (k + 1 : ℝ)) / ((2 * (k + 2) : ℕ) : ℝ)) = _
    rw [mul_div_cancel₀ _ (by positivity)]
  simp_rw [he]
  exact tendsto_one_div_add_atTop_nhds_zero_nat

theorem kernel_sup (f : C(TwoComp, ℝ)) :
    Tendsto (fun k => ⨆ t, |(stage k).approx f t - ∫ y, f y ∂J t|) atTop (𝓝 0) :=
  CubicStage.kernel_sup J stage stage_loss TwoCompGrid.uniform_mesh_tendsto stage_represents f

theorem coord_sup :
    Tendsto (fun k => ⨆ t : Domain 2, |(stage k).coord t - t.val|) atTop (𝓝 0) :=
  CubicStage.coord_sup stage stage_loss

end CubicFiber

/-! ## Conditional quantiles on the two intervals -/

open Set
open scoped ENNReal

/-- All laws use exactly the same mass split. -/
structure TwoCompLaw (ν : ProbabilityMeasure ℝ) : Prop where
  support : ∀ᵐ x ∂(ν : Measure ℝ), x ∈ twoCompSet
  left : (ν : Measure ℝ) (Icc (-2) (-1)) = 1 / 2
  right : (ν : Measure ℝ) (Icc 1 2) = 1 / 2

/-- Only the limiting law has to charge all open subintervals. -/
structure TwoCompFull (ν : ProbabilityMeasure ℝ) : Prop where
  left : ∀ c d, -2 < c → c < d → d < -1 → (ν : Measure ℝ) (Ioo c d) ≠ 0
  right : ∀ c d, 1 < c → c < d → d < 2 → (ν : Measure ℝ) (Ioo c d) ≠ 0

variable {ν : ProbabilityMeasure ℝ} {νs : ℕ → ProbabilityMeasure ℝ}

namespace TwoCompLaw

variable {a b : ℝ}

def conditional (h : (ν : Measure ℝ) (Icc a b) = 1 / 2) : ProbabilityMeasure ℝ :=
  ⟨(2 : ℝ≥0∞) • (ν : Measure ℝ).restrict (Icc a b), by
    constructor
    rw [smul_apply, smul_eq_mul, Measure.restrict_apply_univ, h,
      ENNReal.mul_div_cancel (by norm_num) (by finiteness)]⟩

theorem conditional_apply (h : (ν : Measure ℝ) (Icc a b) = 1 / 2) (s : Set ℝ) :
    (conditional h : Measure ℝ) s = 2 * (ν : Measure ℝ) (s ∩ Icc a b) := by
  rw [conditional, ProbabilityMeasure.coe_mk, smul_apply, smul_eq_mul,
    Measure.restrict_apply' measurableSet_Icc]

theorem conditional_support (h : (ν : Measure ℝ) (Icc a b) = 1 / 2) :
    ∀ᵐ x ∂(conditional h : Measure ℝ), x ∈ Icc a b := by
  have he : {x | x ∉ Icc a b} ∩ Icc a b = ∅ :=
    Set.eq_empty_of_forall_notMem fun _ hx => hx.1 hx.2
  rw [ae_iff, conditional_apply, he, measure_empty, mul_zero]

theorem conditional_full (h : (ν : Measure ℝ) (Icc a b) = 1 / 2)
    (hf : ∀ c d, a < c → c < d → d < b → (ν : Measure ℝ) (Ioo c d) ≠ 0) :
    ∀ c d, a < c → c < d → d < b → (conditional h : Measure ℝ) (Ioo c d) ≠ 0 := by
  intro c d hc hcd hd
  have hi : Ioo c d ⊆ Icc a b := fun _ hx =>
    ⟨hc.le.trans hx.1.le, hx.2.le.trans hd.le⟩
  rw [conditional_apply, inter_eq_self_of_subset_left hi]
  exact mul_ne_zero (by norm_num) (hf c d hc hcd hd)

/-- The open half-line can be used in Portmanteau because the gap has zero mass. -/
theorem conditional_tendsto (hw : Tendsto νs atTop (𝓝 ν))
    (h : (ν : Measure ℝ) (Icc a b) = 1 / 2)
    (hn : ∀ n, (νs n : Measure ℝ) (Icc a b) = 1 / 2)
    {S : Set ℝ} (ho : IsOpen S) (he : Icc a b =ᵐ[(ν : Measure ℝ)] S)
    (hen : ∀ n, Icc a b =ᵐ[(νs n : Measure ℝ)] S) :
    Tendsto (fun n => conditional (hn n)) atTop (𝓝 (conditional h)) := by
  apply tendsto_of_forall_isOpen_le_liminf_nat'
  intro G hG
  have eqn (μ : ProbabilityMeasure ℝ) (hm : (μ : Measure ℝ) (Icc a b) = 1 / 2)
      (heq : Icc a b =ᵐ[(μ : Measure ℝ)] S) :
      (conditional hm : Measure ℝ) G = 2 * (μ : Measure ℝ) (G ∩ S) := by
    rw [conditional_apply]
    congr 1
    apply measure_congr
    filter_upwards [heq] with x hx
    exact and_congr_right fun _ => hx
  simp_rw [eqn ν h he, fun n => eqn (νs n) (hn n) (hen n)]
  rw [ENNReal.liminf_const_mul_of_ne_top (by finiteness)]
  exact mul_le_mul_right (ProbabilityMeasure.le_liminf_measure_open_of_tendsto hw
    (hG.inter ho)) _

variable (hs : TwoCompLaw ν)

include hs

theorem bounds : ∀ᵐ x ∂(ν : Measure ℝ), x ∈ Icc (-2 : ℝ) 2 := by
  filter_upwards [hs.support] with x hx
  rcases hx with h | h <;> constructor <;> linarith [h.1, h.2]

theorem left_ae : Icc (-2 : ℝ) (-1) =ᵐ[(ν : Measure ℝ)] Iio 0 := by
  filter_upwards [hs.support] with x hx
  constructor
  · intro h
    exact lt_of_le_of_lt h.2 (by norm_num)
  · intro h
    exact hx.resolve_right fun hr => (not_lt.mpr (le_trans (by norm_num) hr.1)) h

theorem right_ae : Icc (1 : ℝ) 2 =ᵐ[(ν : Measure ℝ)] Ioi 0 := by
  filter_upwards [hs.support] with x hx
  constructor
  · intro h
    exact lt_of_lt_of_le (by norm_num) h.1
  · intro h
    exact hx.resolve_left fun hl => (not_lt.mpr (le_trans hl.2 (by norm_num))) h

theorem cdf_split (x : ℝ) :
    (ν : Measure ℝ).real (Iic x) = (ν : Measure ℝ).real (Iic x ∩ Icc (-2) (-1)) +
      (ν : Measure ℝ).real (Iic x ∩ Icc 1 2) := by
  have hd : Disjoint (Iic x ∩ Icc (-2 : ℝ) (-1)) (Iic x ∩ Icc 1 2) :=
    Set.disjoint_left.mpr fun _ hl hr => by linarith [hl.2.2, hr.2.1]
  rw [← measureReal_union hd (measurableSet_Iic.inter measurableSet_Icc),
    ← inter_union_distrib_left]
  apply measureReal_congr
  filter_upwards [hs.support] with y hy
  exact ⟨fun h => ⟨h, hy⟩, fun h => h.1⟩

theorem left_real : (ν : Measure ℝ).real (Icc (-2) (-1)) = 1 / 2 := by
  rw [measureReal_def, hs.left, ENNReal.toReal_div]
  norm_num

omit hs in
theorem conditional_cdf (h : (ν : Measure ℝ) (Icc a b) = 1 / 2) (x : ℝ) :
    (conditional h : Measure ℝ).real (Iic x) = 2 * (ν : Measure ℝ).real (Iic x ∩ Icc a b) := by
  simp [measureReal_def, conditional_apply]

theorem quantile_left {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) (1 / 2)) :
    quantile ν u = quantile (conditional hs.left) (2 * u) := by
  have h₁ : u ∈ Ioo (0 : ℝ) 1 := ⟨hu.1, by linarith [hu.2]⟩
  have h₂ : 2 * u ∈ Ioo (0 : ℝ) 1 := by constructor <;> linarith [hu.1, hu.2]
  have he (x : ℝ) : quantile ν u ≤ x ↔ quantile (conditional hs.left) (2 * u) ≤ x := by
    rw [quantile_le_iff h₁, quantile_le_iff h₂, conditional_cdf, hs.cdf_split]
    by_cases hx : x < 0
    · have hz : Iic x ∩ Icc (1 : ℝ) 2 = ∅ :=
        Set.eq_empty_of_forall_notMem fun y h => by
          have hy : y ≤ x := h.1
          linarith [h.2.1]
      rw [hz, measureReal_empty]
      constructor <;> intro h <;> linarith
    · have hi : Icc (-2 : ℝ) (-1) ⊆ Iic x := fun y hy =>
        le_trans hy.2 (by linarith)
      rw [inter_eq_self_of_subset_right hi, hs.left_real]
      constructor <;> intro h <;> linarith [hu.2,
        measureReal_nonneg (μ := (ν : Measure ℝ)) (s := Iic x ∩ Icc 1 2)]
  exact le_antisymm ((he _).mpr le_rfl) ((he _).mp le_rfl)

theorem quantile_right {u : ℝ} (hu : u ∈ Ioo (1 / 2 : ℝ) 1) :
    quantile ν u = quantile (conditional hs.right) (2 * u - 1) := by
  have h₁ : u ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hu.1], hu.2⟩
  have h₂ : 2 * u - 1 ∈ Ioo (0 : ℝ) 1 := by constructor <;> linarith [hu.1, hu.2]
  have he (x : ℝ) : quantile ν u ≤ x ↔ quantile (conditional hs.right) (2 * u - 1) ≤ x := by
    rw [quantile_le_iff h₁, quantile_le_iff h₂, conditional_cdf, hs.cdf_split]
    by_cases hx : x < 0
    · have hz : Iic x ∩ Icc (1 : ℝ) 2 = ∅ :=
        Set.eq_empty_of_forall_notMem fun y h => by
          have hy : y ≤ x := h.1
          linarith [h.2.1]
      have hb := measureReal_mono (μ := (ν : Measure ℝ))
        (Set.inter_subset_right (s := Iic x) (t := Icc (-2) (-1)))
      rw [hs.left_real] at hb
      rw [hz, measureReal_empty]
      constructor <;> intro h <;> linarith [hu.1]
    · have hi : Icc (-2 : ℝ) (-1) ⊆ Iic x := fun y hy =>
        le_trans hy.2 (by linarith)
      rw [inter_eq_self_of_subset_right hi, hs.left_real]
      constructor <;> intro h <;> linarith
  exact le_antisymm ((he _).mpr le_rfl) ((he _).mp le_rfl)

end TwoCompLaw

variable (hw : Tendsto νs atTop (𝓝 ν)) (hs : TwoCompLaw ν)
  (hsn : ∀ n, TwoCompLaw (νs n)) (hf : TwoCompFull ν)

include hw hs hsn hf

open TwoCompLaw in
theorem twoComp_quantile_tendstoUniformlyOn :
    TendstoUniformlyOn (fun n => quantile (νs n)) (quantile ν) atTop
      (Ioo 0 (1 / 2) ∪ Ioo (1 / 2) 1) := by
  have hl := quantile_tendstoUniformlyOn
    (conditional_tendsto hw hs.left (fun n => (hsn n).left) isOpen_Iio hs.left_ae
      (fun n => (hsn n).left_ae))
    (conditional_support hs.left) (fun n => conditional_support (hsn n).left)
    (conditional_full hs.left hf.left)
  have hr := quantile_tendstoUniformlyOn
    (conditional_tendsto hw hs.right (fun n => (hsn n).right) isOpen_Ioi hs.right_ae
      (fun n => (hsn n).right_ae))
    (conditional_support hs.right) (fun n => conditional_support (hsn n).right)
    (conditional_full hs.right hf.right)
  rw [Metric.tendstoUniformlyOn_iff] at hl hr ⊢
  intro ε he
  filter_upwards [hl ε he, hr ε he] with n hn hn' u hu
  rcases hu with hu | hu
  · rw [hs.quantile_left hu, (hsn n).quantile_left hu]
    exact hn _ (by constructor <;> linarith [hu.1, hu.2])
  · rw [hs.quantile_right hu, (hsn n).quantile_right hu]
    exact hn' _ (by constructor <;> linarith [hu.1, hu.2])

theorem twoComp_quantileLp_tendsto :
    Tendsto (fun n => quantileLp (hsn n).bounds) atTop (𝓝 (quantileLp hs.bounds)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have ht := twoComp_quantile_tendstoUniformlyOn hw hs hsn hf
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp ht _ (half_pos hε)] with n hn
  rw [dist_comm, dist_eq_norm]
  refine lt_of_le_of_lt (Lp.norm_le_of_ae_bound_top (half_pos hε).le ?_) (half_lt_self hε)
  have hu : ∀ᵐ u ∂uniform01, u ∈ Ioo (0 : ℝ) 1 := ae_restrict_mem measurableSet_Ioo
  have hm : ∀ᵐ u ∂uniform01, u ≠ 1 / 2 := Measure.ae_ne (volume.restrict _) _
  filter_upwards [hu, hm, Lp.coeFn_sub (quantileLp hs.bounds) (quantileLp (hsn n).bounds),
    quantileLp_ae hs.bounds, quantileLp_ae (hsn n).bounds] with u h hne he hx hy
  rw [he, Pi.sub_apply, hx, hy, ← dist_eq_norm]
  exact (hn u ((lt_or_gt_of_ne hne).imp (fun hl => ⟨h.1, hl⟩) (fun hr => ⟨hr, h.2⟩))).le

variable {r : ℕ}

theorem twoComp_weak_reduced_norm_tendsto {𝒜 : Type*} [NormedRing 𝒜] [NormedAlgebra ℝ 𝒜]
    (A : Fin r → 𝒜) (Z : Lp ℝ ⊤ uniform01 →L[ℝ] 𝒜) (P : NCPoly r) :
    Tendsto (fun n => ‖evalPoly A (Z (quantileLp (hsn n).bounds)) P‖) atTop
      (𝓝 ‖evalPoly A (Z (quantileLp hs.bounds)) P‖) :=
  ((continuous_evalPoly A P).comp Z.continuous).continuousAt.tendsto.comp
    (twoComp_quantileLp_tendsto hw hs hsn hf) |>.norm

theorem exists_iterated_limit_state_twoComp
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {l : Filter ℕ} (A : Fin r → H →L[ℝ] H) (Z : Lp ℝ ⊤ uniform01 →L[ℝ] (H →L[ℝ] H))
    (D : ℕ → MatrixFrames (NCPoly r))
    (h : ∀ m, (D m).MomentBounds l (unitPoly r) (evalPoly A (Z (quantileLp (hsn m).bounds))))
    (hl : l ≤ atTop) {p : ℕ → ℕ} (hp : Tendsto p atTop l) :
    ∃ (σ : ℕ → ℕ → ℕ) (τ : ℕ → ℕ) (val : ℕ → NCPoly r → ℝ) (ρ : (H →L[ℝ] H) →L[ℝ] ℝ),
      (∀ m, StrictMono (σ m)) ∧ StrictMono τ ∧ ρ 1 = 1 ∧ ‖ρ‖ ≤ 1 ∧
      (∀ T : H →L[ℝ] H, PosOp T → 0 ≤ ρ T) ∧
      (∀ m x, Tendsto (fun k => (D m).sample (p (σ m k)) x) atTop (𝓝 (val m x))) ∧
      ∀ x, Tendsto (fun k => val (τ k) x) atTop
        (𝓝 (ρ (evalPoly A (Z (quantileLp hs.bounds)) x))) := by
  apply exists_iterated_limit_state_of_norm_tendsto A _ D h hl hp
  exact tendsto_iff_norm_sub_tendsto_zero.mp (Z.continuous.continuousAt.tendsto.comp
    (twoComp_quantileLp_tendsto hw hs hsn hf))

end Paley.FreeProb
