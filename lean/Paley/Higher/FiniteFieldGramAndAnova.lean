/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.CliqueLimitBridge
public import Paley.Higher.ExteriorProjections

import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite Hoeffding expansion of the quartet law (Lemma `lem:ex`)

The proof of Lemma `lem:ex` in the manuscript says that the successive
conditional increments of the quartet law increase in squared norm, by the orthogonal expansion
of a function of independent variables by subsets, and that sampling with replacement, with the
function set to zero on collisions, changes the moments by `o(1)`.
This file proves both steps at every finite field, and passes them to the limit.

* `Hoeffding`: for any finite `ι`, `α` and `f : (ι → α) → ℝ`, the conditional means `condMean B`
 given the coordinates in `B` are commuting self-adjoint projections with
 `P_B P_C = P_{B ∩ C}`.
 The second moments `condMoment f B` of the conditional means have nonnegative Möbius sums
 `mobius f K A ≥ 0` (the squared norms of the Hoeffding components), proved by induction on
 `A` with no symmetry assumption on `f`.
* `FourCoordinates`: for `ι = Fin 4`, the averaged moments `shareMoment f j` (the second moment of
 the conditional mean given `j` of the four coordinates, averaged over the `j`-subsets) satisfy
 `M_j = M₀ + ∑_k C(j, k) / C(4, k) · v_k` with level sums `v_k = levelSum f k ≥ 0`.
 This is exactly the shape of `AnovaLevels` in `FinalCliqueChartBridge` (`AnovaForm` here),
 and it yields the chain `M₀ ≤ M₁ ≤ M₂ ≤ M₃ ≤ Δ`, `2 M₂ ≤ M₁ + M₃` and `M₂ ≥ 2 M₁ - M₀` of
 Lemma `lem:ex`.
* `CliqueQuartet`: for a set `S` of points of the projective line over a finite field `K`, the
 quartet function `quartetFun S κ` on `S⁴` is `quartetV - κ` on injective quadruples and zero on
 collisions.
 Its mean and mean square are the distinct-quartet mean `quartetMean` and mean square
 `quartetMeanSq` times the exact collision factor `(n)₄ / n⁴ = (1 - x)(1 - 2x)(1 - 3x)`,
 `x = 1 / n`.
 So the four level sums are nonnegative at every finite field, unconditionally.
* `Limits`: along any family of such sets with `1 / n → 0`, if the distinct-quartet mean tends to
 `c + H / c`, the mean square to `Δ + 2 H + c²` (the normalization of
 `ExteriorTraceLimits.hm`), and the three conditional moments of `quartetFun S c` to
 `m 7`, `m 8`, `m 2`, then `AnovaForm c m` holds with `m 1 = H`, `m 56 = Δ`.
 `AnovaForm` gives `MiddleBound` and the high-interval bound `m 7 ≤ m 8` of
 `FinalAssembly`, as in `SignedChainBridge.middleBound_of_anova_levels`.
* `GramLimits`: closed-limit transfer for the remaining residual fields: positive
 semidefiniteness of a limit of finite Gram matrices (the `gram` field), box bounds
 (`small`, `long`), nonnegativity (`square`) and the two-sided bound shape of `cross`.

What is not proved here: the identification of the slots `m 7`, `m 8`, `m 2` with the limits of
the finite-field exterior traces `BD`, `BB` and the chart moment (the step "for `M₁`, the
centered conditional mean given `i` is `p^{-1/2} ∑_{z ∉ S} C_{iz} f_z³ + o(1)`"), and the
finite-field inequalities behind `LowResidual.cross`, `square` and `fourth`; for these the
closed-limit lemmas take the finite-field inequality as a hypothesis.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

noncomputable section

namespace Paley.Higher.FiniteFieldAnova

open Filter Finset Topology

/-! ## Conditional means on a finite product -/

section Hoeffding

variable {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]

/-- The conditional mean of `f` given the coordinates in `B`, for independent uniform
coordinates: `(P_B f)(x) = 𝔼_y f(x on B, y off B)`. -/
def condMean (B : Finset ι) (f : (ι → α) → ℝ) (x : ι → α) : ℝ :=
  (Fintype.card (ι → α) : ℝ)⁻¹ * ∑ y, f (B.piecewise x y)

/-- The unnormalized `L²` pairing on `ι → α`. -/
def pairing (f g : (ι → α) → ℝ) : ℝ := ∑ x, f x * g x

/-- The second moment of the conditional mean of `f` given the coordinates in `B`. -/
def condMoment (f : (ι → α) → ℝ) (B : Finset ι) : ℝ :=
  (Fintype.card (ι → α) : ℝ)⁻¹ * pairing f (condMean B f)

/-- The Möbius sum of the conditional second moments over the subsets of `A`, with the
coordinates in `K` always kept: `∑_{B ⊆ A} (-1)^{|A| + |B|} M(B ∪ K)`. -/
def mobius (f : (ι → α) → ℝ) (K A : Finset ι) : ℝ :=
  ∑ B ∈ A.powerset, (-1 : ℝ) ^ (A.card + B.card) * condMoment f (B ∪ K)

/-- The involution `(y, z) ↦ (y on B and z off B, z on B and y off B)`. -/
def swapOff (B : Finset ι) : (ι → α) × (ι → α) ≃ (ι → α) × (ι → α) where
  toFun t := (B.piecewise t.1 t.2, B.piecewise t.2 t.1)
  invFun t := (B.piecewise t.1 t.2, B.piecewise t.2 t.1)
  left_inv t := by
    ext i <;> by_cases hi : i ∈ B <;> simp [Finset.piecewise, hi]
  right_inv t := by
    ext i <;> by_cases hi : i ∈ B <;> simp [Finset.piecewise, hi]

private lemma sum_piecewise (B : Finset ι) (F : (ι → α) → ℝ) :
    ∑ y : ι → α, ∑ z : ι → α, F (B.piecewise y z) =
      (Fintype.card (ι → α) : ℝ) * ∑ y, F y := by
  have h := Equiv.sum_comp (swapOff (α := α) B) (fun t => F t.1)
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at h
  simp only [swapOff, Equiv.coe_fn_mk, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
  rw [h, Finset.mul_sum]

omit [Fintype ι] [Fintype α] in
private lemma piecewise_swap (B : Finset ι) (x y : ι → α) :
    B.piecewise (B.piecewise x y) (B.piecewise y x) = x := by
  ext i
  by_cases hi : i ∈ B <;> simp [Finset.piecewise, hi]

/-- Conditional means are self-adjoint for the `L²` pairing. -/
theorem pairing_condMean_comm (B : Finset ι) (f g : (ι → α) → ℝ) :
    pairing f (condMean B g) = pairing (condMean B f) g := by
  have h := Equiv.sum_comp (swapOff (α := α) B) (fun t => f t.1 * g (B.piecewise t.1 t.2))
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at h
  simp only [swapOff, Equiv.coe_fn_mk, piecewise_swap] at h
  have e1 : pairing f (condMean B g) =
      (Fintype.card (ι → α) : ℝ)⁻¹ * ∑ x, ∑ y, f x * g (B.piecewise x y) := by
    simp only [pairing, condMean, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
  have e2 : pairing (condMean B f) g =
      (Fintype.card (ι → α) : ℝ)⁻¹ * ∑ x, ∑ y, f (B.piecewise x y) * g x := by
    simp only [pairing, condMean, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
  rw [e1, e2, h]

/-- `P_B P_C = P_{B ∩ C}`. -/
theorem condMean_condMean [Nonempty α] (B C : Finset ι) (f : (ι → α) → ℝ) :
    condMean B (condMean C f) = condMean (B ∩ C) f := by
  funext x
  have hpw (y z : ι → α) : C.piecewise (B.piecewise x y) z =
      (B ∩ C).piecewise x (C.piecewise y z) := by
    ext i
    by_cases hb : i ∈ B <;> by_cases hc : i ∈ C <;> simp [Finset.piecewise, hb, hc]
  have hN : (Fintype.card (ι → α) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have key := sum_piecewise (α := α) C (fun w => f ((B ∩ C).piecewise x w))
  simp only [condMean, hpw, ← Finset.mul_sum]
  rw [key]
  field_simp

/-- Conditional means are idempotent. -/
theorem condMean_idem [Nonempty α] (B : Finset ι) (f : (ι → α) → ℝ) :
    condMean B (condMean B f) = condMean B f := by
  rw [condMean_condMean, Finset.inter_self]

/-- Conditioning on every coordinate does nothing. -/
theorem condMean_univ [Nonempty α] (f : (ι → α) → ℝ) : condMean Finset.univ f = f := by
  funext x
  have hN : (Fintype.card (ι → α) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [condMean, Finset.piecewise_univ, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul]
  field_simp

/-- Conditioning on no coordinate gives the mean. -/
theorem condMean_empty (f : (ι → α) → ℝ) (x : ι → α) :
    condMean ∅ f x = (Fintype.card (ι → α) : ℝ)⁻¹ * ∑ y, f y := by
  simp only [condMean, Finset.piecewise_empty]

theorem condMean_sub (B : Finset ι) (f g : (ι → α) → ℝ) :
    condMean B (f - g) = condMean B f - condMean B g := by
  funext x
  simp only [condMean, Pi.sub_apply, Finset.sum_sub_distrib, mul_sub]

theorem pairing_sub_left (f g h : (ι → α) → ℝ) :
    pairing (f - g) h = pairing f h - pairing g h := by
  simp only [pairing, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

theorem pairing_sub_right (f g h : (ι → α) → ℝ) :
    pairing f (g - h) = pairing f g - pairing f h := by
  simp only [pairing, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

theorem pairing_self_nonneg (f : (ι → α) → ℝ) : 0 ≤ pairing f f :=
  Finset.sum_nonneg fun x _ => mul_self_nonneg (f x)

/-- The second moment of a conditional mean is the mean square of the conditional mean. -/
theorem condMoment_eq_sq [Nonempty α] (f : (ι → α) → ℝ) (B : Finset ι) :
    condMoment f B =
      (Fintype.card (ι → α) : ℝ)⁻¹ * pairing (condMean B f) (condMean B f) := by
  rw [condMoment, ← condMean_idem B f, pairing_condMean_comm, condMean_idem]

theorem condMoment_nonneg [Nonempty α] (f : (ι → α) → ℝ) (B : Finset ι) :
    0 ≤ condMoment f B := by
  rw [condMoment_eq_sq]
  exact mul_nonneg (by positivity) (pairing_self_nonneg _)

/-- With no coordinate given, the second moment is the squared mean. -/
theorem condMoment_empty (f : (ι → α) → ℝ) :
    condMoment f ∅ = ((Fintype.card (ι → α) : ℝ)⁻¹ * ∑ x, f x) ^ 2 := by
  simp only [condMoment, pairing, condMean_empty, ← Finset.sum_mul]
  ring

/-- With every coordinate given, the second moment is the mean square. -/
theorem condMoment_univ [Nonempty α] (f : (ι → α) → ℝ) :
    condMoment f Finset.univ = (Fintype.card (ι → α) : ℝ)⁻¹ * ∑ x, f x ^ 2 := by
  simp only [condMoment, pairing, condMean_univ, sq]

/-- The increment of the second moment when coordinate `a` is added to `C` is the second moment
of the part of `f` orthogonal to the functions not depending on `a`. -/
theorem condMoment_insert_sub [Nonempty α] (f : (ι → α) → ℝ) {a : ι} {C : Finset ι}
    (ha : a ∉ C) :
    condMoment f (insert a C) - condMoment f C =
      condMoment (f - condMean (Finset.univ.erase a) f) (insert a C) := by
  have h1 : insert a C ∩ Finset.univ.erase a = C := by
    ext i
    by_cases hi : i = a
    · subst hi; simp [ha]
    · simp [hi]
  have h2 : Finset.univ.erase a ∩ insert a C = C := by rw [Finset.inter_comm, h1]
  have h3 : Finset.univ.erase a ∩ C = C := by
    ext i
    by_cases hi : i = a
    · subst hi; simp [ha]
    · simp [hi]
  have e1 : pairing (condMean (Finset.univ.erase a) f) (condMean (insert a C) f) =
      pairing f (condMean C f) := by
    rw [← pairing_condMean_comm, condMean_condMean, h2]
  have e2 : pairing (condMean (Finset.univ.erase a) f) (condMean C f) =
      pairing f (condMean C f) := by
    rw [← pairing_condMean_comm, condMean_condMean, h3]
  simp only [condMoment]
  rw [condMean_sub, condMean_condMean, h1, pairing_sub_left, pairing_sub_right,
    pairing_sub_right, e1, e2]
  ring

/-- The Möbius sums of the conditional second moments are nonnegative: they are the squared
norms of the Hoeffding components. No symmetry of `f` is needed. -/
theorem mobius_nonneg [Nonempty α] (A K : Finset ι) (f : (ι → α) → ℝ)
    (hAK : Disjoint A K) : 0 ≤ mobius f K A := by
  induction A using Finset.induction_on generalizing K f with
  | empty =>
      simp only [mobius, Finset.powerset_empty, Finset.sum_singleton, Finset.card_empty,
        add_zero, pow_zero, one_mul, Finset.empty_union]
      exact condMoment_nonneg f K
  | insert a A ha ih =>
      have haK : a ∉ K := Finset.disjoint_left.mp hAK (Finset.mem_insert_self a A)
      have hAK' : Disjoint A (insert a K) := by
        rw [Finset.disjoint_insert_right]
        exact ⟨ha, Finset.disjoint_of_subset_left (Finset.subset_insert a A) hAK⟩
      have h := ih (insert a K) (f - condMean (Finset.univ.erase a) f) hAK'
      refine h.trans_eq ?_
      unfold mobius
      rw [Finset.sum_powerset_insert ha, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun B hB => ?_
      have haB : a ∉ B := fun h => ha (Finset.mem_powerset.mp hB h)
      have haBK : a ∉ B ∪ K := by
        rw [Finset.mem_union]
        exact fun h => h.elim haB haK
      rw [Finset.card_insert_of_notMem ha, Finset.card_insert_of_notMem haB,
        Finset.union_insert, Finset.insert_union, ← condMoment_insert_sub f haBK]
      ring

end Hoeffding

/-! ## Four coordinates: the levels of `lem:ex` -/

section FourCoordinates

variable {α : Type*} [Fintype α]

/-- The second moment of the conditional mean given `j` of the four coordinates, averaged over
the `j`-subsets. For a symmetric `f` every `j`-subset gives the same value. -/
def shareMoment (f : (Fin 4 → α) → ℝ) (j : ℕ) : ℝ :=
  (Nat.choose 4 j : ℝ)⁻¹ *
    ∑ B ∈ (Finset.univ : Finset (Fin 4)).powersetCard j, condMoment f B

/-- The total variance of the Hoeffding components of order `k`. -/
def levelSum (f : (Fin 4 → α) → ℝ) (k : ℕ) : ℝ :=
  ∑ A ∈ (Finset.univ : Finset (Fin 4)).powersetCard k, mobius f ∅ A

theorem levelSum_nonneg [Nonempty α] (f : (Fin 4 → α) → ℝ) (k : ℕ) : 0 ≤ levelSum f k :=
  Finset.sum_nonneg fun A _ => mobius_nonneg A ∅ f (Finset.disjoint_empty_right A)

private lemma powerset_singleton' {β : Type*} [DecidableEq β] (a : β) :
    ({a} : Finset β).powerset = {∅, {a}} := by
  ext s
  simp [Finset.subset_singleton_iff]

private lemma univ_card1 :
    (Finset.univ : Finset (Fin 4)).powersetCard 1 = {{0}, {1}, {2}, {3}} := by
  decide

private lemma univ_card2 : (Finset.univ : Finset (Fin 4)).powersetCard 2 =
    {{0, 1}, {0, 2}, {0, 3}, {1, 2}, {1, 3}, {2, 3}} := by
  decide

private lemma univ_card3 : (Finset.univ : Finset (Fin 4)).powersetCard 3 =
    {{0, 1, 2}, {0, 1, 3}, {0, 2, 3}, {1, 2, 3}} := by
  decide

private lemma univ_card4 : (Finset.univ : Finset (Fin 4)).powersetCard 4 = {{0, 1, 2, 3}} := by
  decide

private lemma univ_card0 : (Finset.univ : Finset (Fin 4)).powersetCard 0 = {∅} := by
  decide

/-- Möbius sums with an arbitrary set function. -/
private def mobG (G : Finset (Fin 4) → ℝ) (A : Finset (Fin 4)) : ℝ :=
  ∑ B ∈ A.powerset, (-1 : ℝ) ^ (A.card + B.card) * G B

private def levG (G : Finset (Fin 4) → ℝ) (k : ℕ) : ℝ :=
  ∑ A ∈ (Finset.univ : Finset (Fin 4)).powersetCard k, mobG G A

private def sumG (G : Finset (Fin 4) → ℝ) (k : ℕ) : ℝ :=
  ∑ A ∈ (Finset.univ : Finset (Fin 4)).powersetCard k, G A

private lemma sumG_one (G : Finset (Fin 4) → ℝ) : sumG G 1 = 4 * G ∅ + levG G 1 := by
  simp only [sumG, levG, mobG, univ_card1]
  simp (config := {decide := true}) [Finset.sum_insert, powerset_singleton']
  ring

private lemma sumG_two (G : Finset (Fin 4) → ℝ) :
    sumG G 2 = 6 * G ∅ + 3 * levG G 1 + levG G 2 := by
  simp only [sumG, levG, mobG, univ_card1, univ_card2]
  simp (config := {decide := true}) [Finset.sum_insert, Finset.sum_powerset_insert,
    powerset_singleton']
  ring

private lemma sumG_three (G : Finset (Fin 4) → ℝ) :
    sumG G 3 = 4 * G ∅ + 3 * levG G 1 + 2 * levG G 2 + levG G 3 := by
  simp only [sumG, levG, mobG, univ_card1, univ_card2, univ_card3]
  simp (config := {decide := true}) [Finset.sum_insert, Finset.sum_powerset_insert,
    powerset_singleton']
  ring

private lemma sumG_four (G : Finset (Fin 4) → ℝ) :
    sumG G 4 = G ∅ + levG G 1 + levG G 2 + levG G 3 + levG G 4 := by
  simp only [sumG, levG, mobG, univ_card1, univ_card2, univ_card3, univ_card4]
  simp (config := {decide := true}) [Finset.sum_insert, Finset.sum_powerset_insert,
    powerset_singleton']
  ring

private lemma levelSum_eq_levG (f : (Fin 4 → α) → ℝ) (k : ℕ) :
    levelSum f k = levG (condMoment f) k := by
  simp only [levelSum, levG, mobius, mobG, Finset.union_empty]

private lemma shareMoment_eq_sumG (f : (Fin 4 → α) → ℝ) (j : ℕ) :
    shareMoment f j = (Nat.choose 4 j : ℝ)⁻¹ * sumG (condMoment f) j := rfl

theorem shareMoment_zero (f : (Fin 4 → α) → ℝ) : shareMoment f 0 = condMoment f ∅ := by
  simp [shareMoment]

theorem shareMoment_four (f : (Fin 4 → α) → ℝ) :
    shareMoment f 4 = condMoment f Finset.univ := by
  have h : (Finset.univ : Finset (Fin 4)).powersetCard 4 = {Finset.univ} := by decide
  simp [shareMoment, h]

/-- The Hoeffding identities of `lem:ex`: `M_j = M₀ + ∑_k C(j, k) / C(4, k) · v_k`. -/
theorem shareMoment_levels (f : (Fin 4 → α) → ℝ) :
    shareMoment f 1 = shareMoment f 0 + 1 / 4 * levelSum f 1 ∧
    shareMoment f 2 = shareMoment f 0 + 1 / 2 * levelSum f 1 + 1 / 6 * levelSum f 2 ∧
    shareMoment f 3 = shareMoment f 0 + 3 / 4 * levelSum f 1 + 1 / 2 * levelSum f 2 +
      1 / 4 * levelSum f 3 ∧
    shareMoment f 4 = shareMoment f 0 + levelSum f 1 + levelSum f 2 + levelSum f 3 +
      levelSum f 4 := by
  rw [shareMoment_zero]
  simp only [shareMoment_eq_sumG, levelSum_eq_levG, sumG_one, sumG_two, sumG_three,
    sumG_four]
  norm_num [Nat.choose]
  refine ⟨by ring, by ring, by ring⟩

/-- The four finite differences of the conditional moments are nonnegative. -/
def ShareDiffNonneg (M₀ M₁ M₂ M₃ M₄ : ℝ) : Prop :=
  0 ≤ M₁ - M₀ ∧ 0 ≤ M₂ - 2 * M₁ + M₀ ∧ 0 ≤ M₃ - 3 * M₂ + 3 * M₁ - M₀ ∧
    0 ≤ M₄ - 4 * M₃ + 6 * M₂ - 4 * M₁ + M₀

/-- Unconditional: the averaged conditional moments of any function of four independent
uniform coordinates have nonnegative finite differences up to order four. -/
theorem shareDiffNonneg [Nonempty α] (f : (Fin 4 → α) → ℝ) :
    ShareDiffNonneg (shareMoment f 0) (shareMoment f 1) (shareMoment f 2) (shareMoment f 3)
      (shareMoment f 4) := by
  obtain ⟨h1, h2, h3, h4⟩ := shareMoment_levels f
  have v1 := levelSum_nonneg f 1
  have v2 := levelSum_nonneg f 2
  have v3 := levelSum_nonneg f 3
  have v4 := levelSum_nonneg f 4
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [h1]; linarith
  · rw [h1, h2]; linarith
  · rw [h1, h2, h3]; linarith
  · rw [h1, h2, h3, h4]; linarith

/-- The nonnegativity of the finite differences is preserved in the limit. -/
theorem ShareDiffNonneg.of_tendsto {β : Type*} {l : Filter β} [l.NeBot]
    {M₀ M₁ M₂ M₃ M₄ : β → ℝ} {L₀ L₁ L₂ L₃ L₄ : ℝ}
    (h : ∀ᶠ i in l, ShareDiffNonneg (M₀ i) (M₁ i) (M₂ i) (M₃ i) (M₄ i))
    (h₀ : Tendsto M₀ l (𝓝 L₀)) (h₁ : Tendsto M₁ l (𝓝 L₁)) (h₂ : Tendsto M₂ l (𝓝 L₂))
    (h₃ : Tendsto M₃ l (𝓝 L₃)) (h₄ : Tendsto M₄ l (𝓝 L₄)) :
    ShareDiffNonneg L₀ L₁ L₂ L₃ L₄ := by
  refine ⟨ge_of_tendsto (h₁.sub h₀) (h.mono fun i hi => hi.1),
    ge_of_tendsto ((h₂.sub (h₁.const_mul 2)).add h₀) (h.mono fun i hi => hi.2.1),
    ge_of_tendsto (((h₃.sub (h₂.const_mul 3)).add (h₁.const_mul 3)).sub h₀)
      (h.mono fun i hi => hi.2.2.1),
    ge_of_tendsto ((((h₄.sub (h₃.const_mul 4)).add (h₂.const_mul 6)).sub
      (h₁.const_mul 4)).add h₀) (h.mono fun i hi => hi.2.2.2)⟩

/-- The ANOVA levels of the quartet law in the slot convention of the final replay:
`M₀ = (m 1 / c)²`, `M₁ = m 7`, `M₂ = m 8`, `M₃ = m 2`, `Δ = m 56`.
The body is that of `FinalCliqueChartBridge.AnovaLevels` and of the hypotheses of
`SignedChainBridge.anova_final_moment_bounds`. -/
def AnovaForm (c : ℝ) (m : Fin 64 → ℝ) : Prop :=
  ∃ v₁ v₂ v₃ v₄ : ℝ, 0 ≤ v₁ ∧ 0 ≤ v₂ ∧ 0 ≤ v₃ ∧ 0 ≤ v₄ ∧
    m 7 = (m 1 / c) ^ 2 + 1 / 4 * v₁ ∧
    m 8 = (m 1 / c) ^ 2 + 1 / 2 * v₁ + 1 / 6 * v₂ ∧
    m 2 = (m 1 / c) ^ 2 + 3 / 4 * v₁ + 1 / 2 * v₂ + 1 / 4 * v₃ ∧
    m 56 = (m 1 / c) ^ 2 + v₁ + v₂ + v₃ + v₄

/-- `AnovaForm` is exactly the nonnegativity of the four finite differences. -/
theorem anovaForm_iff {c : ℝ} {m : Fin 64 → ℝ} :
    AnovaForm c m ↔ ShareDiffNonneg ((m 1 / c) ^ 2) (m 7) (m 8) (m 2) (m 56) := by
  constructor
  · rintro ⟨v₁, v₂, v₃, v₄, h₁, h₂, h₃, h₄, h7, h8, h2, h56⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [h7]; linarith
    · rw [h7, h8]; linarith
    · rw [h7, h8, h2]; linarith
    · rw [h7, h8, h2, h56]; linarith
  · rintro ⟨d₁, d₂, d₃, d₄⟩
    set M₀ := (m 1 / c) ^ 2
    refine ⟨4 * (m 7 - M₀), 6 * (m 8 - 2 * m 7 + M₀), 4 * (m 2 - 3 * m 8 + 3 * m 7 - M₀),
      m 56 - 4 * m 2 + 6 * m 8 - 4 * m 7 + M₀, by linarith, by linarith, by linarith,
      by linarith, by ring, by ring, by ring, by ring⟩

/-- The moment chain of `lem:ex`: `M₀ ≤ M₁ ≤ M₂ ≤ M₃ ≤ Δ`, `2 M₂ ≤ M₁ + M₃`, and
`M₂ ≥ 2 M₁ - M₀`. -/
theorem ShareDiffNonneg.chain {M₀ M₁ M₂ M₃ M₄ : ℝ} (h : ShareDiffNonneg M₀ M₁ M₂ M₃ M₄)
    (h₀ : 0 ≤ M₀) :
    0 ≤ M₀ ∧ M₀ ≤ M₁ ∧ M₁ ≤ M₂ ∧ M₂ ≤ M₃ ∧ M₃ ≤ M₄ ∧ 2 * M₂ ≤ M₁ + M₃ ∧
      2 * M₁ - M₀ ≤ M₂ := by
  obtain ⟨d₁, d₂, d₃, d₄⟩ := h
  refine ⟨h₀, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- The chain for the conditional moments of any function of four uniform coordinates. -/
theorem shareMoment_chain [Nonempty α] (f : (Fin 4 → α) → ℝ) :
    0 ≤ shareMoment f 0 ∧ shareMoment f 0 ≤ shareMoment f 1 ∧
      shareMoment f 1 ≤ shareMoment f 2 ∧ shareMoment f 2 ≤ shareMoment f 3 ∧
      shareMoment f 3 ≤ shareMoment f 4 ∧
      2 * shareMoment f 2 ≤ shareMoment f 1 + shareMoment f 3 ∧
      2 * shareMoment f 1 - shareMoment f 0 ≤ shareMoment f 2 :=
  (shareDiffNonneg f).chain (by rw [shareMoment_zero]; exact condMoment_nonneg f ∅)

namespace AnovaForm

variable {c : ℝ} {m : Fin 64 → ℝ}

/-- `0 ≤ Δ`, `0 ≤ M₁ ≤ M₂`, `thirdMoment`, and the middle lower bound before the secant. -/
theorem bounds (h : AnovaForm c m) :
    0 ≤ m 56 ∧ 0 ≤ m 7 ∧ m 7 ≤ m 8 ∧
      (m 1 / c) ^ 2 ≤ m 2 - 3 * m 8 + 3 * m 7 ∧
      2 * m 7 - (m 1 / c) ^ 2 ≤ m 8 := by
  obtain ⟨v₁, v₂, v₃, v₄, h₁, h₂, h₃, h₄, h7, h8, h2, h56⟩ := h
  exact SignedChainBridge.anova_final_moment_bounds h₁ h₂ h₃ h₄ h7 h8 h2 h56

/-- The Jensen bound `(H / c)² ≤ M₁`. -/
theorem jensen (h : AnovaForm c m) : (m 1 / c) ^ 2 ≤ m 7 :=
  (anovaForm_iff.mp h).1 |> sub_nonneg.mp

/-- `FinalAssembly.MiddleBound` on the middle interval. -/
theorem middleBound (h : AnovaForm (59395 / 100000) m)
    (hH : m 1 ∈ Set.Icc (161 / 100000) (6 / 1000)) : FinalAssembly.MiddleBound m := by
  obtain ⟨v₁, v₂, v₃, v₄, h₁, h₂, h₃, h₄, h7, h8, h2, h56⟩ := h
  exact SignedChainBridge.middleBound_of_anova_levels hH h₁ h₂ h₃ h₄ h7 h8 h2 h56

/-- The high-interval local bound `M₁ ≤ M₂`. -/
theorem high (h : AnovaForm c m) : m 7 ≤ m 8 := h.bounds.2.2.1

end AnovaForm

end FourCoordinates

/-! ## The clique quartet function -/

section CliqueQuartet

/-- Sum over injective quadruples of a set equals the sum over `orderedQuadruples`. -/
theorem sum_injective_eq_orderedQuadruples {β : Type*} [DecidableEq β] (S : Finset β)
    (ψ : β → β → β → β → ℝ) :
    ∑ x : Fin 4 → S, (if Function.Injective x then ψ (x 0) (x 1) (x 2) (x 3) else 0) =
      ∑ t ∈ Quartet.orderedQuadruples S, ψ t.1 t.2.1 t.2.2.1 t.2.2.2 := by
  rw [← Finset.sum_filter]
  have hmem : ∀ t ∈ Quartet.orderedQuadruples S,
      t.1 ∈ S ∧ t.2.1 ∈ S ∧ t.2.2.1 ∈ S ∧ t.2.2.2 ∈ S := by
    intro t ht
    simp only [Quartet.orderedQuadruples, Finset.mem_filter, Finset.mem_product] at ht
    exact ht.1
  refine Finset.sum_bij' (fun x _ => ((x 0 : β), (x 1 : β), (x 2 : β), (x 3 : β)))
    (fun t ht => ![⟨t.1, (hmem t ht).1⟩, ⟨t.2.1, (hmem t ht).2.1⟩,
      ⟨t.2.2.1, (hmem t ht).2.2.1⟩, ⟨t.2.2.2, (hmem t ht).2.2.2⟩]) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    have hinj := (Finset.mem_filter.mp hx).2
    have hne : ∀ i j : Fin 4, i ≠ j → (x i : β) ≠ (x j : β) :=
      fun i j hij h => hij (hinj (Subtype.ext h))
    simp only [Quartet.orderedQuadruples, Finset.mem_filter, Finset.mem_product,
      Finset.coe_mem, true_and]
    exact ⟨hne 0 1 (by decide), hne 0 2 (by decide), hne 0 3 (by decide),
      hne 1 2 (by decide), hne 1 3 (by decide), hne 2 3 (by decide)⟩
  · intro t ht
    obtain ⟨_, h01, h02, h03, h12, h13, h23⟩ := Finset.mem_filter.mp ht
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      simp_all [Subtype.ext_iff, eq_comm]
  · intro x _
    funext i
    fin_cases i <;> rfl
  · intro t _
    rfl
  · intro x _
    rfl

theorem card_quartetDomain {β : Type*} (S : Finset β) :
    (Fintype.card (Fin 4 → S) : ℝ) = (S.card : ℝ) ^ 4 := by
  simp

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

/-- The clique quartet function on `S⁴`: `quartetV - κ` on injective quadruples (distinct
quartets) and zero on collisions. -/
def quartetFun (S : Finset (Option K)) (κ : ℝ) (x : Fin 4 → S) : ℝ :=
  if Function.Injective x then Quartet.quartetV K (x 0) (x 1) (x 2) (x 3) - κ else 0

/-- The falling factorial `n (n - 1) (n - 2) (n - 3)`. -/
def fall4 (n : ℝ) : ℝ := n * (n - 1) * (n - 2) * (n - 3)

/-- The exact collision factor `(n)₄ / n⁴` between sampling with and without replacement. -/
def collisionFactor (n : ℝ) : ℝ := fall4 n / n ^ 4

theorem card_orderedQuadruples_eq {β : Type*} [DecidableEq β] (S : Finset β) :
    ((Quartet.orderedQuadruples S).card : ℝ) = fall4 S.card := by
  have h := Quartet.sum_orderedQuadruples_signs S (fun _ => 1) (fun _ _ => by norm_num)
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at h
  rw [h, fall4]
  ring

theorem fall4_pos {n : ℕ} (hn : 4 ≤ n) : 0 < fall4 (n : ℝ) := by
  have h : (4 : ℝ) ≤ n := by exact_mod_cast hn
  unfold fall4
  exact mul_pos (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)) (by linarith)

/-- The total of the clique quartet function is the distinct-quartet total. -/
theorem sum_quartetFun {S : Finset (Option K)} (hS : 4 ≤ S.card) (κ : ℝ) :
    ∑ x, quartetFun S κ x = fall4 S.card * (quartetMean S (Quartet.quartetV K) - κ) := by
  have h := sum_injective_eq_orderedQuadruples S (fun a b c d => Quartet.quartetV K a b c d - κ)
  have hpos := fall4_pos hS
  rw [show (∑ x, quartetFun S κ x) = _ from h, Finset.sum_sub_distrib, Finset.sum_const,
    nsmul_eq_mul, card_orderedQuadruples_eq, quartetMean, card_orderedQuadruples_eq]
  field_simp

/-- The total square of the clique quartet function is the distinct-quartet total square. -/
theorem sum_quartetFun_sq {S : Finset (Option K)} (hS : 4 ≤ S.card) (κ : ℝ) :
    ∑ x, quartetFun S κ x ^ 2 = fall4 S.card *
      (quartetMeanSq S - 2 * κ * quartetMean S (Quartet.quartetV K) + κ ^ 2) := by
  have h := sum_injective_eq_orderedQuadruples S
    (fun a b c d => (Quartet.quartetV K a b c d - κ) ^ 2)
  have hpos := fall4_pos hS
  have hl : ∑ x, quartetFun S κ x ^ 2 = ∑ x : Fin 4 → S,
      (if Function.Injective x then (Quartet.quartetV K (x 0) (x 1) (x 2) (x 3) - κ) ^ 2
        else 0) := by
    refine Finset.sum_congr rfl fun x _ => ?_
    unfold quartetFun
    split_ifs <;> simp
  have hexp : ∀ t : Option K × Option K × Option K × Option K,
      (Quartet.quartetV K t.1 t.2.1 t.2.2.1 t.2.2.2 - κ) ^ 2 =
        Quartet.quartetV K t.1 t.2.1 t.2.2.1 t.2.2.2 ^ 2 -
          2 * κ * Quartet.quartetV K t.1 t.2.1 t.2.2.1 t.2.2.2 + κ ^ 2 := fun t => by ring
  rw [hl, h, Finset.sum_congr rfl fun t _ => hexp t, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul,
    card_orderedQuadruples_eq, quartetMean, card_orderedQuadruples_eq, quartetMeanSq,
    Finset.expect_eq_sum_div_card, card_orderedQuadruples_eq]
  field_simp

/-- The squared mean `M₀` of the clique quartet function, with the exact collision factor. -/
theorem shareMoment_zero_quartetFun {S : Finset (Option K)} (hS : 4 ≤ S.card) (κ : ℝ) :
    shareMoment (quartetFun S κ) 0 =
      (collisionFactor S.card * (quartetMean S (Quartet.quartetV K) - κ)) ^ 2 := by
  rw [shareMoment_zero, condMoment_empty, sum_quartetFun hS, card_quartetDomain,
    collisionFactor]
  congr 1
  field_simp

/-- The mean square `Δ` of the clique quartet function, with the exact collision factor. -/
theorem shareMoment_four_quartetFun {S : Finset (Option K)} (hS : 4 ≤ S.card) (κ : ℝ) :
    shareMoment (quartetFun S κ) 4 = collisionFactor S.card *
      (quartetMeanSq S - 2 * κ * quartetMean S (Quartet.quartetV K) + κ ^ 2) := by
  have : Nonempty S := (Finset.card_pos.mp (by omega)).to_subtype
  rw [shareMoment_four, condMoment_univ, sum_quartetFun_sq hS, card_quartetDomain,
    collisionFactor]
  field_simp

/-- Unconditional finite-field ANOVA for a clique: the four Hoeffding levels of the clique
quartet function are nonnegative, and the conditional moments satisfy the identities of
`lem:ex`, with `M₀` and `Δ` given by the distinct-quartet moments and the collision factor. -/
theorem clique_anova {S : Finset (Option K)} (hS : 4 ≤ S.card) (κ : ℝ) :
    (∀ k, 0 ≤ levelSum (quartetFun S κ) k) ∧
    ShareDiffNonneg (shareMoment (quartetFun S κ) 0) (shareMoment (quartetFun S κ) 1)
      (shareMoment (quartetFun S κ) 2) (shareMoment (quartetFun S κ) 3)
      (shareMoment (quartetFun S κ) 4) ∧
    shareMoment (quartetFun S κ) 0 =
      (collisionFactor S.card * (quartetMean S (Quartet.quartetV K) - κ)) ^ 2 ∧
    shareMoment (quartetFun S κ) 4 = collisionFactor S.card *
      (quartetMeanSq S - 2 * κ * quartetMean S (Quartet.quartetV K) + κ ^ 2) := by
  have : Nonempty S := (Finset.card_pos.mp (by omega)).to_subtype
  exact ⟨levelSum_nonneg _, shareDiffNonneg _, shareMoment_zero_quartetFun hS κ,
    shareMoment_four_quartetFun hS κ⟩

/-- The collision factor is `(1 - x)(1 - 2x)(1 - 3x)` with `x = 1 / n`. -/
theorem collisionFactor_eq {n : ℝ} (hn : n ≠ 0) :
    collisionFactor n = (1 - n⁻¹) * (1 - 2 * n⁻¹) * (1 - 3 * n⁻¹) := by
  unfold collisionFactor fall4
  field_simp

/-- The collision error `1 - (n)₄ / n⁴` is at most `6 / n`. -/
theorem collisionFactor_bounds {n : ℝ} (hn : 4 ≤ n) :
    0 < collisionFactor n ∧ collisionFactor n ≤ 1 ∧ 1 - 6 / n ≤ collisionFactor n := by
  have hn0 : 0 < n := by linarith
  have hx : 0 < n⁻¹ := inv_pos.mpr hn0
  have hx4 : n⁻¹ ≤ 1 / 4 := by
    rw [inv_eq_one_div]
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) hn
  rw [collisionFactor_eq hn0.ne', div_eq_mul_inv]
  refine ⟨by
    have := mul_pos (mul_pos (by linarith : 0 < 1 - n⁻¹) (by linarith : 0 < 1 - 2 * n⁻¹))
      (by linarith : 0 < 1 - 3 * n⁻¹)
    exact this, ?_, ?_⟩
  · have h1 : 0 ≤ 1 - n⁻¹ := by linarith
    have h2 : 0 ≤ 1 - 2 * n⁻¹ := by linarith
    have h3 : 0 ≤ 1 - 3 * n⁻¹ := by linarith
    calc (1 - n⁻¹) * (1 - 2 * n⁻¹) * (1 - 3 * n⁻¹) ≤ 1 * 1 * 1 := by
          gcongr <;> linarith
      _ = 1 := by ring
  · nlinarith [mul_pos hx hx, mul_pos (mul_pos hx hx) hx]

end CliqueQuartet

/-! ## Limits along families of cliques -/

section Limits

variable {β : Type*} {l : Filter β}

theorem tendsto_collisionFactor {n : β → ℝ} (hn : ∀ i, n i ≠ 0)
    (hx : Tendsto (fun i => (n i)⁻¹) l (𝓝 0)) :
    Tendsto (fun i => collisionFactor (n i)) l (𝓝 1) := by
  have h := ((hx.const_sub 1).mul ((hx.const_mul 2).const_sub 1)).mul
    ((hx.const_mul 3).const_sub 1)
  norm_num at h
  exact h.congr fun i => (collisionFactor_eq (hn i)).symm

variable [l.NeBot] {K : β → Type*} [∀ i, Field (K i)] [∀ i, Fintype (K i)]
  [∀ i, DecidableEq (K i)]

/-- `LimitingCliqueAnova`: along any family of finite-field sets with `1 / n → 0`, if the
distinct-quartet mean tends to `c + H / c` and the mean square to `Δ + 2 H + c²`, and the
three conditional moments of `quartetFun S c` tend to `m 7`, `m 8`, `m 2`, then the ANOVA
levels `AnovaForm c m` hold with `H = m 1` and `Δ = m 56`.
The collision factor tends to one, so sampling with replacement changes nothing in the limit. -/
theorem anovaForm_of_clique_limits (S : ∀ i, Finset (Option (K i)))
    (hn : ∀ i, 4 ≤ (S i).card) (hx : Tendsto (fun i => ((S i).card : ℝ)⁻¹) l (𝓝 0))
    {c : ℝ} (hc : c ≠ 0) {m : Fin 64 → ℝ}
    (hmean : Tendsto (fun i => quartetMean (S i) (Quartet.quartetV (K i))) l
      (𝓝 (c + m 1 / c)))
    (hsq : Tendsto (fun i => quartetMeanSq (S i)) l (𝓝 (m 56 + 2 * m 1 + c ^ 2)))
    (h₁ : Tendsto (fun i => shareMoment (quartetFun (S i) c) 1) l (𝓝 (m 7)))
    (h₂ : Tendsto (fun i => shareMoment (quartetFun (S i) c) 2) l (𝓝 (m 8)))
    (h₃ : Tendsto (fun i => shareMoment (quartetFun (S i) c) 3) l (𝓝 (m 2))) :
    AnovaForm c m := by
  have hn0 (i : β) : ((S i).card : ℝ) ≠ 0 := by
    have : (4 : ℝ) ≤ (S i).card := by exact_mod_cast hn i
    positivity
  have hr := tendsto_collisionFactor hn0 hx
  have h₀ : Tendsto (fun i => shareMoment (quartetFun (S i) c) 0) l (𝓝 ((m 1 / c) ^ 2)) := by
    have h := (hr.mul (hmean.sub_const c)).pow 2
    rw [one_mul, add_sub_cancel_left] at h
    exact h.congr fun i => (shareMoment_zero_quartetFun (hn i) c).symm
  have h₄ : Tendsto (fun i => shareMoment (quartetFun (S i) c) 4) l (𝓝 (m 56)) := by
    have h := hr.mul ((hsq.sub (hmean.const_mul (2 * c))).add_const (c ^ 2))
    have hv : 1 * (m 56 + 2 * m 1 + c ^ 2 - 2 * c * (c + m 1 / c) + c ^ 2) = m 56 := by
      field_simp
      ring
    rw [hv] at h
    exact h.congr fun i => (shareMoment_four_quartetFun (hn i) c).symm
  refine anovaForm_iff.mpr (ShareDiffNonneg.of_tendsto ?_ h₀ h₁ h₂ h₃ h₄)
  exact Eventually.of_forall fun i => (clique_anova (hn i) c).2.1

/-- The limiting ANOVA package along a prime clique sequence, discharging the middle and high
local bounds of `FinalAssembly` at the corresponding interval. -/
structure LimitingCliqueAnova (c : ℝ) (m : Fin 64 → ℝ) : Prop where
  levels : AnovaForm c m
  chain : 0 ≤ (m 1 / c) ^ 2 ∧ (m 1 / c) ^ 2 ≤ m 7 ∧ m 7 ≤ m 8 ∧ m 8 ≤ m 2 ∧ m 2 ≤ m 56 ∧
    2 * m 8 ≤ m 7 + m 2 ∧ 2 * m 7 - (m 1 / c) ^ 2 ≤ m 8

theorem LimitingCliqueAnova.of_anovaForm {c : ℝ} {m : Fin 64 → ℝ} (h : AnovaForm c m) :
    LimitingCliqueAnova c m :=
  ⟨h, (anovaForm_iff.mp h).chain (sq_nonneg _)⟩

theorem limitingCliqueAnova_of_clique_limits (S : ∀ i, Finset (Option (K i)))
    (hn : ∀ i, 4 ≤ (S i).card) (hx : Tendsto (fun i => ((S i).card : ℝ)⁻¹) l (𝓝 0))
    {c : ℝ} (hc : c ≠ 0) {m : Fin 64 → ℝ}
    (hmean : Tendsto (fun i => quartetMean (S i) (Quartet.quartetV (K i))) l
      (𝓝 (c + m 1 / c)))
    (hsq : Tendsto (fun i => quartetMeanSq (S i)) l (𝓝 (m 56 + 2 * m 1 + c ^ 2)))
    (h₁ : Tendsto (fun i => shareMoment (quartetFun (S i) c) 1) l (𝓝 (m 7)))
    (h₂ : Tendsto (fun i => shareMoment (quartetFun (S i) c) 2) l (𝓝 (m 8)))
    (h₃ : Tendsto (fun i => shareMoment (quartetFun (S i) c) 3) l (𝓝 (m 2))) :
    LimitingCliqueAnova c m :=
  .of_anovaForm (anovaForm_of_clique_limits S hn hx hc hmean hsq h₁ h₂ h₃)

end Limits

/-! ## Closed-limit transfer for the Gram and residual fields -/

section GramLimits

variable {β : Type*} {l : Filter β} [l.NeBot]

/-- A limit of positive semidefinite matrices is positive semidefinite (the `gram` field and
the three blocks of `GramBounds`, once the limiting entries are identified). -/
theorem posSemidef_of_tendsto {n : Type*} {X : β → Matrix n n ℝ}
    {A : Matrix n n ℝ} (h : Tendsto X l (𝓝 A)) (hp : ∀ᶠ i in l, (X i).PosSemidef) :
    A.PosSemidef :=
  isClosed_setOfPred_posSemidef.mem_of_tendsto h hp

/-- A box bound `|x| ≤ B` passes to the limit (the `small` and `long` fields). -/
theorem abs_le_of_tendsto {x : β → ℝ} {a B : ℝ} (h : Tendsto x l (𝓝 a))
    (hb : ∀ᶠ i in l, |x i| ≤ B) : |a| ≤ B :=
  le_of_tendsto (continuous_abs.tendsto a |>.comp h) hb

/-- Nonnegativity passes to the limit (the `square` field). -/
theorem nonneg_of_tendsto {x : β → ℝ} {a : ℝ} (h : Tendsto x l (𝓝 a))
    (hb : ∀ᶠ i in l, 0 ≤ x i) : 0 ≤ a :=
  ge_of_tendsto h hb

/-- The shape of `LowResidual.cross`: a finite two-sided bound `|T - c H₆| ≤ H / c` passes to
the limit. -/
theorem cross_of_tendsto {T H₆ H : β → ℝ} {t h₆ h c : ℝ}
    (hT : Tendsto T l (𝓝 t)) (h6 : Tendsto H₆ l (𝓝 h₆)) (hH : Tendsto H l (𝓝 h))
    (hb : ∀ᶠ i in l, |T i - c * H₆ i| ≤ H i / c) : |t - c * h₆| ≤ h / c :=
  le_of_tendsto_of_tendsto
    (continuous_abs.tendsto _ |>.comp (hT.sub (h6.const_mul c))) (hH.div_const c) hb

/-- The shape of `LowResidual.fourth`: a finite bound `c² X ≤ H²` passes to the limit. -/
theorem fourth_of_tendsto {X H : β → ℝ} {x h c : ℝ}
    (hX : Tendsto X l (𝓝 x)) (hH : Tendsto H l (𝓝 h))
    (hb : ∀ᶠ i in l, c ^ 2 * X i ≤ H i ^ 2) : c ^ 2 * x ≤ h ^ 2 :=
  le_of_tendsto_of_tendsto (hX.const_mul _) (hH.pow 2) hb

end GramLimits

/-! ## Wiring the ANOVA levels into the final realization data -/

section Wiring

open FinalAssembly

/-- Replace the local bound of a `FinalAssembly.State`. -/
def withBound {a : Replay} {p : Mega9OuterParams} {H : ℝ} {B B' : (Fin 64 → ℝ) → Prop}
    (u : State a p H B) (hB : B' u.m) : State a p H B' :=
  { u with localBound := hB }

/-- The realization input with the middle and high local bounds replaced by the ANOVA levels
of the limiting quartet law: on those intervals one asks for a `State` with no local bound
whose moment vector satisfies `AnovaForm`, which `anovaForm_of_clique_limits` derives from the
clique limits. The first interval is unchanged. -/
structure FinalAnovaRealizationInput : Prop where
  low : ∀ {H : ℝ}, SignedChainBridge.LimitingCliqueLaw (11879 / 20000) H →
    H ∈ Set.Icc 0 (161 / 100000) →
    Nonempty (State low finalLow H LowBounds)
  mid : ∀ {H : ℝ}, SignedChainBridge.LimitingCliqueLaw (11879 / 20000) H →
    H ∈ Set.Icc (161 / 100000) (6 / 1000) →
    Nonempty {u : State mid finalMid H (fun _ => True) // AnovaForm (59395 / 100000) u.m}
  high : ∀ {Hr : ℝ}, SignedChainBridge.LimitingCliqueLaw (2969 / 5000) Hr →
    6 / 1000 ≤ Hr →
    Nonempty {u : State high finalHigh Hr (fun _ => True) // AnovaForm (59380 / 100000) u.m}

/-- The ANOVA levels discharge the middle and high local bounds of
`SignedChainBridge.FinalCliqueRealizationData`. -/
theorem FinalAnovaRealizationInput.toRealizationData (h : FinalAnovaRealizationInput) :
    SignedChainBridge.FinalCliqueRealizationData where
  low hlim hH := h.low hlim hH
  mid {H} hlim hH := by
    obtain ⟨u, hu⟩ := (h.mid hlim hH).some
    exact ⟨withBound u (hu.middleBound (by rw [u.atH]; exact hH))⟩
  high hlim hH := by
    obtain ⟨u, hu⟩ := (h.high hlim hH).some
    exact ⟨withBound u hu.high⟩

/-- `Paley.main` at `0.59395` from the reduced input. -/
theorem cliqueBound_c59395_of_anovaInput (h : FinalAnovaRealizationInput) :
    paleyCliqueConst < ((11879 / 20000 : ℝ) : EReal) :=
  SignedChainBridge.cliqueBound_c59395_of_realizationData h.toRealizationData

end Wiring

end Paley.Higher.FiniteFieldAnova

end
