/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Higher.CliqueChartBridge
public import Paley.Higher.FiniteFieldGramAndAnova

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Slot identification for the quartet law at a finite field

`FinalFiniteFieldGramAndAnova.clique_anova` proves that the clique quartet function
`quartetFun S κ` on `S⁴` has nonnegative Hoeffding levels, so its averaged conditional moments
`M_j = shareMoment (quartetFun S κ) j` satisfy the identities of Lemma `lem:ex`.
It leaves open which limits the moments `M₀, …, M₃` have.
`FinalCliqueChartBridge` uses the slots `m 7 = M₁`, `m 8 = M₂`, `m 2 = M₃`, but its exterior
trace limits concern `BD` and `BB` (`m 7`, `m 8`), not the conditional moments.
This file proves the step of the proof of `lem:ex` that links the two ("for `M₁`, the centered
conditional mean given `i` is `p^{-1/2} ∑_{z ∉ S} C_{iz} f_z³ + o(1)`"), for `M₁` and the
analogous statements for `M₀`, `M₂`, `M₃` and `Δ`, as exact identities at every finite field.

Throughout, `S` is a clique of `ℙ¹(K)` (`C_{ab} = 1` for distinct `a, b ∈ S`),
`q = |K| ≡ 1 (mod 4)`, `n = |S|`, `f = cliqueBias K S`, `H₁ = moment S 1`, `H₂ = moment S 2`,
and the shifts are written in the variables `x = 1 / n`, `r = n / √q`.

* Relabelling (`quartetFun_perm`, `condMoment_map_perm`): the quartet function is symmetric, so
 `M₁`, `M₂`, `M₃` are the conditional moments given the first one, two or three coordinates.
* Newton's identities for ordered distinct pairs and triples, for arbitrary weights.
* One point (`rowSum_div_eq`): the conditional mean given a clique point `i` is exactly
 `A_i + ρ`, with `A_i = q^{-1/2} ∑_{z ∉ S} C_{iz} f_z³` and a shift `ρ = rowShift x r H₁ κ`
 that does not depend on `i`.
 With `BD = (1 / n) ∑_i A_i²` (`BD_eq_cubicRow`) this gives the exact identity
 `M₁ = BD + 2 ρ H₂ / r + ρ²` (`shareMoment_one_eq_BD`).
 Summing the rows gives `(n)₄ / n⁴ · (quartetMean - κ) = H₂ / r + ρ`
 (`collision_mul_quartetMean`), hence `M₀ = (H₂ / r + ρ)²` (`shareMoment_zero_eq`).
* Two points (`pairSum_div_eq`): for distinct clique points the conditional mean is exactly
 `B_ij + ρ₂` with `B_ij = q^{-1/2} ∑_{z ∉ S} C_{iz} C_{jz} f_z²`; it is zero at a collision.
 With `BB = (1 / n²) ∑_{i, j} B_ij²` (`BB_eq_sqRow`) and `B_ii = H₁ / r` this gives
 `M₂ = BB + 2 ρ₂ H₂ / r + ρ₂² - (H₁ / r + ρ₂)² / n` (`shareMoment_two_eq_BB`).
* Three points (`tripleSum_div_eq`): for distinct points the conditional mean is exactly
 `T_ijk + ρ₃` with `T_ijk = q^{-1/2} ∑_{z ∉ S} C_{iz} C_{jz} C_{kz} f_z`; at a collision it is
 zero while `T_ijk` takes one common value `τ`.
 With the cubic-overlap trace `BT = q⁻¹ ∑_{z, u ∉ S} f_z f_u h_{zu}³ = (1 / n³) ∑ T²`
 (`cubeTrace_eq_triRow`) this gives `M₃ = BT + 2 ρ₃ H₂ / r + ρ₃² - (1 - (n-1)(n-2)/n²)(τ + ρ₃)²`
 (`shareMoment_three_eq_cubeTrace`).
* Limits (`ExteriorTraceLimits`): every shift tends to `c - κ`, so for the centering `κ = c`
 the errors vanish along any family with `1 / n → 0` and `n / √q → c > 0`.
 Hence `M₀ → (H / c)²`, `M₁ → m 7` (the limit of `BD`), `M₂ → m 8` (the limit of `BB`),
 `quartetMean → c + H / c`, `Δ → m 56`, and `M₃ → lim BT`.
 So `AnovaLevels` follows from `ExteriorTraceLimits` and the single trace limit `BT → m 2`
 (`anovaLevels_of_cubeTrace`).
* Gram blocks (`GramTraceLimits`): the inputs of `Replay.gramBounds_of_exterior_limits` along
 the same family give `GramBounds`, and `LowBounds.square` (`0 ≤ (Y₂)₁₁`) as the limit of a
 diagonal entry of a Gram matrix.
* Reduction (`FinalSlotInput`, `main_of_chartCore_and_exteriorLimits`): `Paley.main` at
 `0.59395`, the Table 1 cascade and Row 12 follow from chart cores together with exterior
 trace limits, without `AnovaLevels`, `GramBounds` or `LowResidual.square` as hypotheses.

What is not proved here: the normalization `m 0 = 1`, the box bounds `small` and `long`, and
the `7 × 7` exterior Gram block (`SlotResidual`), which concern slots of the chart vector that
are not identified with finite-field traces; on the first interval `LowResidual.cross` and
`fourth` (Lemma `lem:comm`), whose slots `m 11`, `m 48` enter only through the abstract two-matrix
images of `GramTraceLimits`; the limits `BT → m 2` and the Jensen traces (slots 22, 25); and
`ChartCore` itself (`thm:open`, `lem:marginal`, `lem:chart`).
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

noncomputable section

namespace Paley.Higher.FinalSlotIdentification

open Filter Finset Topology
open Paley.Higher.FiniteFieldAnova

/-! ## Relabelling the four coordinates -/

section Symmetry

variable {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]

/-- Reindexing a sum over `ι → α` by a permutation of the coordinates. -/
theorem sum_comp_perm (σ : Equiv.Perm ι) (G : (ι → α) → ℝ) :
    ∑ y, G (y ∘ σ) = ∑ y, G y :=
  Equiv.sum_comp (Equiv.arrowCongr σ.symm (Equiv.refl α)) G

/-- Conditional means of a function invariant under a permutation `σ` of the coordinates:
conditioning on `σ '' B` at `x` is conditioning on `B` at `x ∘ σ`. -/
theorem condMean_map_perm (σ : Equiv.Perm ι) (B : Finset ι) (f : (ι → α) → ℝ)
    (hf : ∀ x, f (x ∘ σ) = f x) (x : ι → α) :
    condMean (B.map σ.toEmbedding) f x = condMean B f (x ∘ σ) := by
  unfold condMean
  congr 1
  have hpw (y : ι → α) :
      (B.map σ.toEmbedding).piecewise x y ∘ σ = B.piecewise (x ∘ σ) (y ∘ σ) := by
    funext j
    by_cases hj : j ∈ B <;> simp [Finset.piecewise, hj]
  calc ∑ y, f ((B.map σ.toEmbedding).piecewise x y)
      = ∑ y, f (B.piecewise (x ∘ σ) (y ∘ σ)) :=
        sum_congr rfl fun y _ => by rw [← hf, hpw]
    _ = ∑ y, f (B.piecewise (x ∘ σ) y) := sum_comp_perm σ (fun y => f (B.piecewise (x ∘ σ) y))

end Symmetry

/-! ## Newton's identities for ordered pairs and triples -/

section Newton

variable {β : Type*} [DecidableEq β]

/-- Ordered pairs of distinct elements of a finite set. -/
def orderedPairs (A : Finset β) : Finset (β × β) := (A ×ˢ A).filter fun t => t.1 ≠ t.2

/-- Peeling off the first coordinate of an ordered distinct triple. -/
theorem sum_orderedTriples_sigma (A : Finset β) (G : β → β × β → ℝ) :
    ∑ t ∈ Spectral.orderedTriples A, G t.1 t.2 =
      ∑ x ∈ A, ∑ p ∈ orderedPairs (A.erase x), G x p := by
  rw [Finset.sum_sigma']
  refine Finset.sum_bij (fun t _ => ⟨t.1, t.2⟩) ?_ ?_ ?_ ?_
  · intro t ht
    simp only [Spectral.orderedTriples, mem_filter, mem_product] at ht
    simp only [mem_sigma, orderedPairs, mem_filter, mem_product, mem_erase]
    exact ⟨ht.1.1, ⟨⟨ht.2.1.symm, ht.1.2.1⟩, ⟨ht.2.2.1.symm, ht.1.2.2⟩⟩, ht.2.2.2⟩
  · intro t₁ _ t₂ _ h
    exact Prod.ext (congrArg Sigma.fst h) (by simpa using (Sigma.mk.inj_iff.mp h).2)
  · intro ⟨x, p⟩ hxp
    simp only [mem_sigma, orderedPairs, mem_filter, mem_product, mem_erase] at hxp
    refine ⟨(x, p), ?_, rfl⟩
    simp only [Spectral.orderedTriples, mem_filter, mem_product]
    exact ⟨⟨hxp.1, hxp.2.1.1.2, hxp.2.1.2.2⟩, hxp.2.1.1.1.symm, hxp.2.1.2.1.symm, hxp.2.2⟩
  · intro t _
    rfl

/-- Peeling off the first coordinate of an ordered distinct quadruple. -/
theorem sum_orderedQuadruples_sigma (A : Finset β) (G : β → β × β × β → ℝ) :
    ∑ q ∈ Quartet.orderedQuadruples A, G q.1 q.2 =
      ∑ x ∈ A, ∑ t ∈ Spectral.orderedTriples (A.erase x), G x t := by
  rw [Finset.sum_sigma']
  refine Finset.sum_bij (fun q _ => ⟨q.1, q.2⟩) ?_ ?_ ?_ ?_
  · intro q hq
    simp only [Quartet.orderedQuadruples, mem_filter, mem_product] at hq
    simp only [mem_sigma, Spectral.orderedTriples, mem_filter, mem_product, mem_erase]
    exact ⟨hq.1.1, ⟨⟨hq.2.1.symm, hq.1.2.1⟩, ⟨hq.2.2.1.symm, hq.1.2.2.1⟩,
      ⟨hq.2.2.2.1.symm, hq.1.2.2.2⟩⟩, hq.2.2.2.2⟩
  · intro q₁ _ q₂ _ h
    exact Prod.ext (congrArg Sigma.fst h) (by simpa using (Sigma.mk.inj_iff.mp h).2)
  · intro ⟨x, t⟩ hxt
    simp only [mem_sigma, Spectral.orderedTriples, mem_filter, mem_product, mem_erase] at hxt
    refine ⟨(x, t), ?_, rfl⟩
    simp only [Quartet.orderedQuadruples, mem_filter, mem_product]
    exact ⟨⟨hxt.1, hxt.2.1.1.2, hxt.2.1.2.1.2, hxt.2.1.2.2.2⟩, hxt.2.1.1.1.symm,
      hxt.2.1.2.1.1.symm, hxt.2.1.2.2.1.symm, hxt.2.2⟩
  · intro q _
    rfl

/-- Newton's identity for ordered distinct pairs: `∑ s s = P₁² - P₂`. -/
theorem sum_orderedPairs_mul (A : Finset β) (s : β → ℝ) :
    ∑ t ∈ orderedPairs A, s t.1 * s t.2 = (∑ x ∈ A, s x) ^ 2 - ∑ x ∈ A, s x ^ 2 := by
  have htot : (∑ x ∈ A, s x) ^ 2 = ∑ t ∈ A ×ˢ A, s t.1 * s t.2 := by
    rw [sq, Finset.sum_mul_sum, Finset.sum_product]
  have hdiag : ∑ t ∈ (A ×ˢ A).filter (fun t => ¬ t.1 ≠ t.2), s t.1 * s t.2 =
      ∑ x ∈ A, s x ^ 2 := by
    refine Finset.sum_bij' (fun t _ => t.1) (fun x _ => (x, x)) ?_ ?_ ?_ ?_ ?_
    · intro t ht
      exact (mem_product.mp (mem_filter.mp ht).1).1
    · intro x hx
      simp [hx]
    · intro t ht
      exact Prod.ext rfl (not_not.mp (mem_filter.mp ht).2)
    · intro x _
      rfl
    · intro t ht
      rw [sq, not_not.mp (mem_filter.mp ht).2]
  have hsplit := Finset.sum_filter_add_sum_filter_not (A ×ˢ A) (fun t : β × β => t.1 ≠ t.2)
    (fun t => s t.1 * s t.2)
  rw [orderedPairs]
  linarith

/-- Newton's identity for ordered distinct triples: `∑ s s s = P₁³ - 3 P₁ P₂ + 2 P₃`. -/
theorem sum_orderedTriples_mul (A : Finset β) (s : β → ℝ) :
    ∑ t ∈ Spectral.orderedTriples A, s t.1 * s t.2.1 * s t.2.2 =
      (∑ x ∈ A, s x) ^ 3 - 3 * (∑ x ∈ A, s x) * (∑ x ∈ A, s x ^ 2) +
        2 * ∑ x ∈ A, s x ^ 3 := by
  rw [sum_orderedTriples_sigma A (fun x p => s x * s p.1 * s p.2)]
  set P₁ := ∑ x ∈ A, s x
  set P₂ := ∑ x ∈ A, s x ^ 2
  set P₃ := ∑ x ∈ A, s x ^ 3
  have hterm (x : β) (hx : x ∈ A) :
      ∑ p ∈ orderedPairs (A.erase x), s x * s p.1 * s p.2 =
        s x * P₁ ^ 2 - 2 * P₁ * s x ^ 2 + 2 * s x ^ 3 - P₂ * s x := by
    have h1 : ∑ y ∈ A.erase x, s y = P₁ - s x := by
      have := Finset.add_sum_erase A s hx
      linarith
    have h2 : ∑ y ∈ A.erase x, s y ^ 2 = P₂ - s x ^ 2 := by
      have := Finset.add_sum_erase A (fun y => s y ^ 2) hx
      linarith
    simp_rw [mul_assoc]
    rw [← Finset.mul_sum, sum_orderedPairs_mul, h1, h2]
    ring
  rw [Finset.sum_congr rfl hterm]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
    ← Finset.mul_sum]
  ring

/-- The number of ordered distinct triples, `a (a - 1) (a - 2)`. -/
theorem card_orderedTriples_real (A : Finset β) :
    ((Spectral.orderedTriples A).card : ℝ) =
      (A.card : ℝ) * ((A.card : ℝ) - 1) * ((A.card : ℝ) - 2) := by
  have h := sum_orderedTriples_mul A (fun _ => 1)
  simp only [mul_one, one_pow, Finset.sum_const, nsmul_eq_mul] at h
  rw [h]
  ring

end Newton

/-! ## One-point conditional means of the clique quartet function -/

section OnePoint

/-- Moving the updated coordinate of a permutation-invariant function to `0`. -/
theorem sum_update_perm {β : Type*} [Fintype β] (F : (Fin 4 → β) → ℝ)
    (hF : ∀ σ : Equiv.Perm (Fin 4), ∀ x, F (x ∘ σ) = F x) (k : Fin 4) (i : β) :
    ∑ y, F (Function.update y k i) = ∑ y, F (Function.update y 0 i) := by
  have e (y : Fin 4 → β) : F (Function.update y k i) =
      F (Function.update (y ∘ Equiv.swap 0 k) 0 i) := by
    rw [← hF (Equiv.swap 0 k), Function.update_comp_equiv]
    simp [Equiv.swap_apply_right]
  simp_rw [e]
  exact sum_comp_perm (Equiv.swap 0 k) (fun y => F (Function.update y 0 i))

/-- Updating coordinate `0` forgets it: the sum is `|β|` times the slice `y 0 = i`. -/
theorem sum_update_zero {β : Type*} [Fintype β] [DecidableEq β] (F : (Fin 4 → β) → ℝ)
    (i : β) :
    ∑ y, F (Function.update y 0 i) =
      (Fintype.card β : ℝ) * ∑ y, (if y 0 = i then F y else 0) := by
  rw [← (Fin.consEquiv fun _ : Fin 4 => β).sum_comp,
    ← (Fin.consEquiv fun _ : Fin 4 => β).sum_comp (fun y => if y 0 = i then F y else 0)]
  simp only [Fin.consEquiv_apply, Fintype.sum_prod_type, Fin.update_cons_zero, Fin.cons_zero]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Finset.sum_comm]
  simp

/-- A function of one coordinate, summed over `β⁴`. -/
theorem sum_apply_coord {β : Type*} [Fintype β] (G : β → ℝ) (k : Fin 4) :
    ∑ x : Fin 4 → β, G (x k) = (Fintype.card β : ℝ) ^ 3 * ∑ b, G b := by
  have h : ∑ x : Fin 4 → β, G (x k) = ∑ x : Fin 4 → β, G (x 0) := by
    have := sum_comp_perm (Equiv.swap 0 k) (fun x : Fin 4 → β => G (x 0))
    simpa [Equiv.swap_apply_left] using this
  rw [h, ← (Fin.consEquiv fun _ : Fin 4 => β).sum_comp]
  simp only [Fin.consEquiv_apply, Fintype.sum_prod_type, Fin.cons_zero, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, Fintype.card_pi, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, Finset.mul_sum]
  push_cast
  rfl

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

/-- The quartet sum `V` is symmetric in its four arguments. -/
theorem quartetV_perm (y : Fin 4 → Option K) (σ : Equiv.Perm (Fin 4)) :
    Quartet.quartetV K (y (σ 0)) (y (σ 1)) (y (σ 2)) (y (σ 3)) =
      Quartet.quartetV K (y 0) (y 1) (y 2) (y 3) := by
  simp only [Quartet.quartetV]
  congr 1
  refine sum_congr rfl fun z _ => ?_
  have h := Equiv.prod_comp σ (fun j => Spectral.projConfR K (y j) z)
  simp only [Fin.prod_univ_four] at h
  exact h

/-- The clique quartet function is invariant under permutations of the coordinates. -/
theorem quartetFun_perm (S : Finset (Option K)) (κ : ℝ) (σ : Equiv.Perm (Fin 4))
    (x : Fin 4 → S) : quartetFun S κ (x ∘ σ) = quartetFun S κ x := by
  have h := quartetV_perm (fun j => (x j : Option K)) σ
  simp only [quartetFun, Function.comp_apply, Equiv.injective_comp, h]

/-- The total of the clique quartet function over the quadruples with first point `i`. -/
def rowSum (S : Finset (Option K)) (κ : ℝ) (i : S) : ℝ :=
  ∑ y : Fin 4 → S, if y 0 = i then quartetFun S κ y else 0

/-- The conditional mean of the clique quartet function given one coordinate is the row sum
at that coordinate divided by `n³`. -/
theorem condMean_singleton_quartetFun {S : Finset (Option K)} (hS : S.Nonempty) (κ : ℝ)
    (k : Fin 4) (x : Fin 4 → S) :
    condMean {k} (quartetFun S κ) x = ((S.card : ℝ) ^ 3)⁻¹ * rowSum S κ (x k) := by
  have hn : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hS.card_pos.ne'
  have hpw (y : Fin 4 → S) : ({k} : Finset (Fin 4)).piecewise x y = Function.update y k (x k) := by
    funext j
    by_cases hj : j = k
    · subst hj; simp
    · simp [Finset.piecewise, hj]
  rw [condMean]
  simp_rw [hpw]
  rw [sum_update_perm _ (quartetFun_perm S κ) k (x k), sum_update_zero, card_quartetDomain,
    Fintype.card_coe, rowSum]
  field_simp

/-- The second moment of a one-point conditional mean: `(1 / n) ∑_i (rowSum i / n³)²`. -/
theorem condMoment_singleton_quartetFun {S : Finset (Option K)} (hS : S.Nonempty) (κ : ℝ)
    (k : Fin 4) :
    condMoment (quartetFun S κ) {k} =
      (S.card : ℝ)⁻¹ * ∑ i : S, (((S.card : ℝ) ^ 3)⁻¹ * rowSum S κ i) ^ 2 := by
  have : Nonempty S := hS.to_subtype
  have hn : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hS.card_pos.ne'
  rw [condMoment_eq_sq, pairing]
  simp_rw [condMean_singleton_quartetFun hS κ k, ← sq]
  rw [sum_apply_coord (fun i => (((S.card : ℝ) ^ 3)⁻¹ * rowSum S κ i) ^ 2) k,
    card_quartetDomain, Fintype.card_coe]
  field_simp

/-- `M₁` of the clique quartet function: `(1 / n) ∑_i (rowSum i / n³)²`. -/
theorem shareMoment_one_quartetFun {S : Finset (Option K)} (hS : S.Nonempty) (κ : ℝ) :
    shareMoment (quartetFun S κ) 1 =
      (S.card : ℝ)⁻¹ * ∑ i : S, (((S.card : ℝ) ^ 3)⁻¹ * rowSum S κ i) ^ 2 := by
  rw [shareMoment, Finset.powersetCard_one, Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk, condMoment_singleton_quartetFun hS κ,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  norm_num
  ring

end OnePoint

/-! ## The exact row formula -/

section RowFormula

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] {S : Finset (Option K)}

local notation "C" => Spectral.projConfR K
local notation "f" => cliqueBias K S

/-- The row sum of the quartet function is the sum over ordered distinct triples of the other
points. -/
theorem rowSum_eq_triples (S : Finset (Option K)) (κ : ℝ) (i : S) :
    rowSum S κ i = ∑ t ∈ Spectral.orderedTriples (S.erase i),
      (Quartet.quartetV K i t.1 t.2.1 t.2.2 - κ) := by
  have h := sum_injective_eq_orderedQuadruples S
    (fun a b c d => if a = (i : Option K) then Quartet.quartetV K a b c d - κ else 0)
  have hl : rowSum S κ i = ∑ x : Fin 4 → S, (if Function.Injective x then
      (if (x 0 : Option K) = i then
        Quartet.quartetV K (x 0) (x 1) (x 2) (x 3) - κ else 0) else 0) := by
    refine sum_congr rfl fun y _ => ?_
    unfold quartetFun
    by_cases h0 : y 0 = i <;> by_cases hy : Function.Injective y <;>
      simp [h0, hy]
  refine hl.trans (h.trans ?_)
  refine (sum_orderedQuadruples_sigma S (fun a t => if a = (i : Option K) then
    Quartet.quartetV K a t.1 t.2.1 t.2.2 - κ else 0)).trans ?_
  rw [Finset.sum_eq_single (i : Option K)]
  · simp
  · intro b _ hb
    exact Finset.sum_eq_zero fun t _ => by simp [hb]
  · intro hi
    exact absurd i.property hi

/-- A clique row sums to `n - 1` over the clique. -/
theorem sum_clique_row (hq : Fintype.card K % 4 = 1)
    (hcl : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → C a b = 1) {z : Option K} (hz : z ∈ S) :
    ∑ a ∈ S, C z a = (S.card : ℝ) - 1 := by
  rw [← Finset.add_sum_erase S _ hz, Spectral.projConfR_diag hq, zero_add,
    Finset.sum_congr rfl fun a ha => hcl z hz a (mem_of_mem_erase ha) (ne_of_mem_erase ha).symm,
    Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_erase_of_mem hz,
    Nat.cast_sub (Finset.card_pos.mpr ⟨z, hz⟩), Nat.cast_one]

/-- Inside the clique, the powers of a column sum to `n - 2` off two clique points. -/
theorem sum_clique_col_pow (hq : Fintype.card K % 4 = 1)
    (hcl : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → C a b = 1) {i z : Option K} (hi : i ∈ S) (hz : z ∈ S)
    (hzi : z ≠ i) {k : ℕ} (hk : k ≠ 0) :
    ∑ a ∈ S.erase i, C a z ^ k = (S.card : ℝ) - 2 := by
  have hz' : z ∈ S.erase i := mem_erase.mpr ⟨hzi, hz⟩
  rw [← Finset.add_sum_erase _ _ hz', Spectral.projConfR_diag hq, zero_pow hk, zero_add,
    Finset.sum_congr rfl fun a ha => by
      rw [hcl a (mem_of_mem_erase (mem_of_mem_erase ha)) z hz (ne_of_mem_erase ha), one_pow],
    Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_erase_of_mem hz',
    Finset.card_erase_of_mem hi]
  have h2 : 2 ≤ S.card := by
    have := Finset.card_le_card (show ({i, z} : Finset (Option K)) ⊆ S from by
      intro a ha
      simp only [mem_insert, mem_singleton] at ha
      rcases ha with rfl | rfl <;> assumption)
    rwa [Finset.card_pair hzi.symm] at this
  rw [Nat.sub_sub, Nat.cast_sub h2]
  norm_num

/-- Outside the clique the column sum is `n f_z`. -/
theorem sum_col_eq_bias (hq : Fintype.card K % 4 = 1) (S : Finset (Option K)) (z : Option K)
    (hS : S.Nonempty) : ∑ a ∈ S, C a z = (S.card : ℝ) * cliqueBias K S z := by
  have hn : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hS.card_pos.ne'
  rw [cliqueBias, ← mul_assoc, mul_inv_cancel₀ hn, one_mul]
  exact Finset.sum_congr rfl fun a _ => Spectral.projConfR_symm hq a z

/-- The exterior pairing of a clique row with the bias: `∑_{z ∉ S} C_{iz} f_z = (p - (n-1)²)/n`. -/
theorem sum_compl_conf_bias (hq : Fintype.card K % 4 = 1)
    (hcl : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → C a b = 1) {i : Option K} (hi : i ∈ S) :
    ∑ z ∈ Sᶜ, C i z * cliqueBias K S z =
      ((Fintype.card K : ℝ) - ((S.card : ℝ) - 1) ^ 2) / S.card := by
  have hS : S.Nonempty := ⟨i, hi⟩
  have hn : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hS.card_pos.ne'
  have hall : ∑ z, C i z * ∑ a ∈ S, C z a = (Fintype.card K : ℝ) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    have (a : Option K) : ∑ z, C i z * C z a = if i = a then (Fintype.card K : ℝ) else 0 := by
      rw [← Tree.sum_projConfR_mul hq i a]
      exact Finset.sum_congr rfl fun z _ => by rw [Spectral.projConfR_symm hq z a]
    simp_rw [this]
    simp [hi]
  have hin : ∑ z ∈ S, C i z * ∑ a ∈ S, C z a = ((S.card : ℝ) - 1) ^ 2 := by
    rw [Finset.sum_congr rfl fun z hz => by rw [sum_clique_row hq hcl hz], ← Finset.sum_mul,
      sum_clique_row hq hcl hi, sq]
  have hsplit := Finset.sum_add_sum_compl S (fun z => C i z * ∑ a ∈ S, C z a)
  have hE : ∑ z ∈ Sᶜ, C i z * ∑ a ∈ S, C z a =
      (Fintype.card K : ℝ) - ((S.card : ℝ) - 1) ^ 2 := by
    rw [hin, hall] at hsplit
    linarith
  have hb : ∑ z ∈ Sᶜ, C i z * cliqueBias K S z =
      (S.card : ℝ)⁻¹ * ∑ z ∈ Sᶜ, C i z * ∑ a ∈ S, C z a := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun z _ => by simp only [cliqueBias]; ring
  rw [hb, hE, div_eq_inv_mul]

/-- The exterior cubic row `A_i = p^{-1/2} ∑_{z ∉ S} C_{iz} f_z³`. -/
def cubicRow (S : Finset (Option K)) (i : Option K) : ℝ :=
  (Real.sqrt (Fintype.card K))⁻¹ * ∑ z ∈ Sᶜ, C i z * cliqueBias K S z ^ 3

/-- The sum of `V` over the ordered distinct triples of the other clique points, exactly. -/
theorem sum_triples_quartetV (hq : Fintype.card K % 4 = 1)
    (hcl : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → C a b = 1) {i : Option K} (hi : i ∈ S) :
    ∑ t ∈ Spectral.orderedTriples (S.erase i), Quartet.quartetV K i t.1 t.2.1 t.2.2 =
      (1 / Real.sqrt (Fintype.card K)) *
        (((S.card : ℝ) - 1) * (((S.card : ℝ) - 2) ^ 3 -
            3 * ((S.card : ℝ) - 2) * ((S.card : ℝ) - 2) + 2 * ((S.card : ℝ) - 2)) +
          ((S.card : ℝ) ^ 3 * ∑ z ∈ Sᶜ, C i z * f z ^ 3 -
            3 * (S.card : ℝ) ^ 2 * ∑ z ∈ Sᶜ, f z ^ 2 -
            (3 * (S.card : ℝ) ^ 2 - 8 * S.card) * ∑ z ∈ Sᶜ, C i z * f z +
            (3 * (S.card : ℝ) - 6) * (Sᶜ.card : ℝ))) := by
  have hS : S.Nonempty := ⟨i, hi⟩
  set n := (S.card : ℝ)
  have h1 : ∑ t ∈ Spectral.orderedTriples (S.erase i), Quartet.quartetV K i t.1 t.2.1 t.2.2 =
      (1 / Real.sqrt (Fintype.card K)) * ∑ z, C i z *
        ∑ t ∈ Spectral.orderedTriples (S.erase i), C t.1 z * C t.2.1 z * C t.2.2 z := by
    simp only [Quartet.quartetV, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun t _ => by ring
  rw [h1]
  congr 1
  have hN (z : Option K) :
      ∑ t ∈ Spectral.orderedTriples (S.erase i), C t.1 z * C t.2.1 z * C t.2.2 z =
        (∑ a ∈ S.erase i, C a z) ^ 3 -
          3 * (∑ a ∈ S.erase i, C a z) * (∑ a ∈ S.erase i, C a z ^ 2) +
          2 * ∑ a ∈ S.erase i, C a z ^ 3 :=
    sum_orderedTriples_mul (S.erase i) (fun a => C a z)
  simp_rw [hN]
  rw [← Finset.sum_add_sum_compl S]
  congr 1
  · -- the clique part
    rw [← Finset.add_sum_erase S _ hi, Spectral.projConfR_diag hq, zero_mul, zero_add]
    have hT (z : Option K) (hz : z ∈ S.erase i) :
        C i z * ((∑ a ∈ S.erase i, C a z) ^ 3 -
          3 * (∑ a ∈ S.erase i, C a z) * (∑ a ∈ S.erase i, C a z ^ 2) +
          2 * ∑ a ∈ S.erase i, C a z ^ 3) =
        (n - 2) ^ 3 - 3 * (n - 2) * (n - 2) + 2 * (n - 2) := by
      have hzS := mem_of_mem_erase hz
      have hzi := ne_of_mem_erase hz
      have e1 := sum_clique_col_pow hq hcl hi hzS hzi (k := 1) one_ne_zero
      simp only [pow_one] at e1
      rw [hcl i hi z hzS hzi.symm, one_mul, e1, sum_clique_col_pow hq hcl hi hzS hzi two_ne_zero,
        sum_clique_col_pow hq hcl hi hzS hzi three_ne_zero]
    rw [Finset.sum_congr rfl hT, Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem hi,
      Nat.cast_sub hS.card_pos, Nat.cast_one]
  · -- the exterior part
    have hT (z : Option K) (hz : z ∈ Sᶜ) :
        C i z * ((∑ a ∈ S.erase i, C a z) ^ 3 -
          3 * (∑ a ∈ S.erase i, C a z) * (∑ a ∈ S.erase i, C a z ^ 2) +
          2 * ∑ a ∈ S.erase i, C a z ^ 3) =
        n ^ 3 * (C i z * f z ^ 3) - 3 * n ^ 2 * f z ^ 2 - (3 * n ^ 2 - 8 * n) * (C i z * f z) +
          (3 * n - 6) := by
      have hzS : z ∉ S := mem_compl.mp hz
      have hsq (a : Option K) (ha : a ∈ S) : C a z ^ 2 = 1 :=
        Spectral.projConfR_sq_eq_one_of_ne hq (ne_of_mem_of_not_mem ha hzS)
      have hP₂ : ∑ a ∈ S.erase i, C a z ^ 2 = n - 1 := by
        rw [Finset.sum_congr rfl fun a ha => hsq a (mem_of_mem_erase ha), Finset.sum_const,
          nsmul_eq_mul, mul_one, Finset.card_erase_of_mem hi, Nat.cast_sub hS.card_pos,
          Nat.cast_one]
      have hP₃ : ∑ a ∈ S.erase i, C a z ^ 3 = ∑ a ∈ S.erase i, C a z :=
        Finset.sum_congr rfl fun a ha => by
          rw [pow_succ, hsq a (mem_of_mem_erase ha), one_mul]
      have hP₁ : ∑ a ∈ S.erase i, C a z = n * f z - C i z := by
        have := Finset.add_sum_erase S (fun a => C a z) hi
        rw [sum_col_eq_bias hq S z hS] at this
        linarith
      have hc : C i z ^ 2 = 1 := hsq i hi
      rw [hP₂, hP₃, hP₁]
      linear_combination (-3 * n ^ 2 * f z ^ 2 + 3 * n * f z * C i z - C i z ^ 2 - 1 +
        3 * (n - 1) - 2) * hc
    rw [Finset.sum_congr rfl hT]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, nsmul_eq_mul]
    ring

/-- The constant shift `ρ` of the one-point conditional means, in the limit variables
`x = 1 / n`, `r = n / √p`, `m = (n / p) ∑_{z ∉ S} f_z²` and the centering `κ`. -/
def rowShift (x r m κ : ℝ) : ℝ :=
  (1 - x) * (1 - 2 * x) * (1 - 3 * x) * (1 - 4 * x) * r -
    κ * ((1 - x) * (1 - 2 * x) * (1 - 3 * x)) - 3 * m * x / r - (3 - 8 * x) * x / r +
    (3 - 8 * x) * (1 - x) ^ 2 * x * r + (3 - 6 * x) * (x / r + x ^ 3 * r - x ^ 2 * r)

/-- The exact row formula: the one-point conditional mean of the clique quartet function at a
clique point `i` is `A_i + ρ`, where `A_i = p^{-1/2} ∑_{z ∉ S} C_{iz} f_z³` and the shift `ρ`
does not depend on `i`. -/
theorem rowSum_div_eq (hq : Fintype.card K % 4 = 1)
    (hcl : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → C a b = 1) (κ : ℝ) (i : S) :
    ((S.card : ℝ) ^ 3)⁻¹ * rowSum S κ i = cubicRow S i +
      rowShift (S.card : ℝ)⁻¹ ((S.card : ℝ) / Real.sqrt (Fintype.card K))
        (Exterior.moment S 1) κ := by
  have hi := i.property
  have hS : S.Nonempty := ⟨i, hi⟩
  have hn : 0 < (S.card : ℝ) := Nat.cast_pos.mpr hS.card_pos
  have hp : 0 < (Fintype.card K : ℝ) := by positivity
  have hs : 0 < Real.sqrt (Fintype.card K : ℝ) := Real.sqrt_pos.mpr hp
  have hss : Real.sqrt (Fintype.card K : ℝ) ^ 2 = Fintype.card K := Real.sq_sqrt hp.le
  have hE : (Sᶜ.card : ℝ) = Fintype.card K + 1 - S.card := by
    rw [Finset.card_compl, Fintype.card_option, Nat.cast_sub (by
      simpa [Fintype.card_option] using Finset.card_le_univ S)]
    push_cast
    ring
  have hD : ∑ z ∈ Sᶜ, f z ^ 2 = Fintype.card K / S.card * Exterior.moment S 1 := by
    simp only [Exterior.moment, Exterior.biasSq, pow_one]
    field_simp
  have hcard : ((Spectral.orderedTriples (S.erase i)).card : ℝ) =
      ((S.card : ℝ) - 1) * ((S.card : ℝ) - 2) * ((S.card : ℝ) - 3) := by
    rw [card_orderedTriples_real, Finset.card_erase_of_mem hi, Nat.cast_sub hS.card_pos,
      Nat.cast_one]
    ring
  rw [rowSum_eq_triples, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hcard,
    sum_triples_quartetV hq hcl hi, sum_compl_conf_bias hq hcl hi, hE, hD, cubicRow]
  unfold rowShift
  generalize ∑ z ∈ Sᶜ, C i z * f z ^ 3 = A
  generalize Exterior.moment S 1 = m
  generalize Real.sqrt (Fintype.card K : ℝ) = s at hs hss ⊢
  generalize (Fintype.card K : ℝ) = q at hp hss ⊢
  generalize (S.card : ℝ) = n at hn ⊢
  subst hss
  field_simp
  ring

/-- `BD` is the mean square of the cubic rows over the clique: `BD = (1 / n) ∑_{a ∈ S} A_a²`. -/
theorem BD_eq_cubicRow (hq : Fintype.card K % 4 = 1) :
    Exterior.BD S = (S.card : ℝ)⁻¹ * ∑ a ∈ S, cubicRow S a ^ 2 := by
  have hp : 0 < (Fintype.card K : ℝ) := by positivity
  have hss : Real.sqrt (Fintype.card K : ℝ) ^ 2 = Fintype.card K := Real.sq_sqrt hp.le
  have hR : (S.card : ℝ)⁻¹ * ∑ a ∈ S, cubicRow S a ^ 2 =
      ∑ z ∈ Sᶜ, ∑ u ∈ Sᶜ, ∑ a ∈ S, ((S.card : ℝ)⁻¹ * (Fintype.card K : ℝ)⁻¹) *
        (f z ^ 3 * f u ^ 3 * (C a z * C a u)) := by
    have e (a : Option K) : cubicRow S a ^ 2 = (Fintype.card K : ℝ)⁻¹ *
        ∑ z ∈ Sᶜ, ∑ u ∈ Sᶜ, (C a z * f z ^ 3) * (C a u * f u ^ 3) := by
      rw [cubicRow, mul_pow, inv_pow, hss, sq, Finset.sum_mul_sum]
    simp_rw [e, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun a _ => by ring
  rw [hR, Exterior.BD, Finset.sum_div]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun u _ => ?_
  simp only [Tree.cliqueCorrH, Exterior.biasSq, Finset.mul_sum, Finset.sum_mul, Finset.sum_div]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Spectral.projConfR_symm hq z a, Spectral.projConfR_symm hq u a]
  field_simp

/-- The mean of the cubic rows: `(1 / n) ∑_{a ∈ S} A_a = H₂ · √p / n` with `H₂ = moment S 2`. -/
theorem mean_cubicRow (hq : Fintype.card K % 4 = 1) (hS : S.Nonempty) :
    (S.card : ℝ)⁻¹ * ∑ a ∈ S, cubicRow S a =
      Exterior.moment S 2 * (Real.sqrt (Fintype.card K) / S.card) := by
  have hn : 0 < (S.card : ℝ) := Nat.cast_pos.mpr hS.card_pos
  have hp : 0 < (Fintype.card K : ℝ) := by positivity
  have hs : 0 < Real.sqrt (Fintype.card K : ℝ) := Real.sqrt_pos.mpr hp
  have hss : Real.sqrt (Fintype.card K : ℝ) ^ 2 = Fintype.card K := Real.sq_sqrt hp.le
  have h : ∑ a ∈ S, cubicRow S a =
      (Real.sqrt (Fintype.card K))⁻¹ * ∑ z ∈ Sᶜ, f z ^ 3 * ∑ a ∈ S, C a z := by
    simp only [cubicRow, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by ring
  simp_rw [h, sum_col_eq_bias hq S _ hS]
  simp only [Exterior.moment, Exterior.biasSq, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun z _ => ?_
  generalize Real.sqrt (Fintype.card K : ℝ) = s at hs hss ⊢
  generalize (Fintype.card K : ℝ) = q at hp hss ⊢
  subst hss
  field_simp

/-- The exact identification of `M₁` with `BD` at a finite field: for every clique `S` and
centering `κ`,
`M₁ = BD + 2 ρ H₂ √p / n + ρ²`, with the shift `ρ = rowShift (1/n) (n/√p) H₁ κ`. -/
theorem shareMoment_one_eq_BD (hq : Fintype.card K % 4 = 1)
    (hcl : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → C a b = 1) (hS : S.Nonempty) (κ : ℝ) :
    shareMoment (quartetFun S κ) 1 = Exterior.BD S +
      2 * rowShift (S.card : ℝ)⁻¹ ((S.card : ℝ) / Real.sqrt (Fintype.card K))
        (Exterior.moment S 1) κ *
        (Exterior.moment S 2 * (Real.sqrt (Fintype.card K) / S.card)) +
      rowShift (S.card : ℝ)⁻¹ ((S.card : ℝ) / Real.sqrt (Fintype.card K))
        (Exterior.moment S 1) κ ^ 2 := by
  have hn : 0 < (S.card : ℝ) := Nat.cast_pos.mpr hS.card_pos
  rw [shareMoment_one_quartetFun hS, ← mean_cubicRow hq hS, BD_eq_cubicRow hq]
  simp_rw [rowSum_div_eq hq hcl κ]
  rw [Finset.sum_coe_sort S (fun i => (cubicRow S i + rowShift (S.card : ℝ)⁻¹
    ((S.card : ℝ) / Real.sqrt (Fintype.card K)) (Exterior.moment S 1) κ) ^ 2)]
  generalize rowShift (S.card : ℝ)⁻¹ ((S.card : ℝ) / Real.sqrt (Fintype.card K))
    (Exterior.moment S 1) κ = ρ
  simp only [add_sq, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
    Finset.sum_const, nsmul_eq_mul]
  field_simp

/-- The total of the clique quartet function is the total of its rows. -/
theorem sum_quartetFun_eq_rows (S : Finset (Option K)) (κ : ℝ) :
    ∑ x, quartetFun S κ x = ∑ i : S, rowSum S κ i := by
  simp only [rowSum]
  rw [Finset.sum_comm]
  simp

/-- The exact identification of the quartet mean: with the collision factor `(n)₄ / n⁴`,
`(n)₄ / n⁴ · (quartetMean - κ) = H₂ √p / n + ρ`.
So `M₀ = (H₂ √p / n + ρ)²` exactly. -/
theorem collision_mul_quartetMean (hq : Fintype.card K % 4 = 1)
    (hcl : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → C a b = 1) (hS : 4 ≤ S.card) (κ : ℝ) :
    collisionFactor S.card * (quartetMean S (Quartet.quartetV K) - κ) =
      Exterior.moment S 2 * (Real.sqrt (Fintype.card K) / S.card) +
        rowShift (S.card : ℝ)⁻¹ ((S.card : ℝ) / Real.sqrt (Fintype.card K))
          (Exterior.moment S 1) κ := by
  have hS' : S.Nonempty := Finset.card_pos.mp (by omega)
  have hn : 0 < (S.card : ℝ) := Nat.cast_pos.mpr hS'.card_pos
  have hf := fall4_pos hS
  have htot := sum_quartetFun hS κ
  rw [sum_quartetFun_eq_rows] at htot
  have hrows : ∑ i : S, rowSum S κ i = (S.card : ℝ) ^ 3 * ∑ i ∈ S, (cubicRow S i +
      rowShift (S.card : ℝ)⁻¹ ((S.card : ℝ) / Real.sqrt (Fintype.card K))
        (Exterior.moment S 1) κ) := by
    rw [← Finset.sum_coe_sort S, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← rowSum_div_eq hq hcl κ i]
    field_simp
  rw [hrows] at htot
  rw [← mean_cubicRow hq hS', collisionFactor, div_mul_eq_mul_div, ← htot]
  generalize rowShift (S.card : ℝ)⁻¹ ((S.card : ℝ) / Real.sqrt (Fintype.card K))
    (Exterior.moment S 1) κ = ρ
  simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
  field_simp

/-- `M₀` of the clique quartet function, exactly: `M₀ = (H₂ √p / n + ρ)²`. -/
theorem shareMoment_zero_eq (hq : Fintype.card K % 4 = 1)
    (hcl : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → C a b = 1) (hS : 4 ≤ S.card) (κ : ℝ) :
    shareMoment (quartetFun S κ) 0 =
      (Exterior.moment S 2 * (Real.sqrt (Fintype.card K) / S.card) +
        rowShift (S.card : ℝ)⁻¹ ((S.card : ℝ) / Real.sqrt (Fintype.card K))
          (Exterior.moment S 1) κ) ^ 2 := by
  rw [shareMoment_zero_quartetFun hS, collision_mul_quartetMean hq hcl hS]

end RowFormula

/-! ## Limits of the shifts -/

section ShiftLimits

variable {β : Type*} {l : Filter β}

/-- The shift `ρ` is continuous at `x = 0`, `r = c ≠ 0`. -/
theorem tendsto_rowShift {x r m : β → ℝ} {c m₀ κ : ℝ} (hc : c ≠ 0)
    (hx : Tendsto x l (𝓝 0)) (hr : Tendsto r l (𝓝 c)) (hm : Tendsto m l (𝓝 m₀)) :
    Tendsto (fun i => rowShift (x i) (r i) (m i) κ) l (𝓝 (rowShift 0 c m₀ κ)) := by
  let F : ℝ × ℝ × ℝ × ℝ → ℝ := fun v =>
    (1 - v.1) * (1 - 2 * v.1) * (1 - 3 * v.1) * (1 - 4 * v.1) * v.2.1 -
      κ * ((1 - v.1) * (1 - 2 * v.1) * (1 - 3 * v.1)) - 3 * v.2.2.2 * v.1 * v.2.2.1 -
      (3 - 8 * v.1) * v.1 * v.2.2.1 + (3 - 8 * v.1) * (1 - v.1) ^ 2 * v.1 * v.2.1 +
      (3 - 6 * v.1) * (v.1 * v.2.2.1 + v.1 ^ 3 * v.2.1 - v.1 ^ 2 * v.2.1)
  have hF : Continuous F := by fun_prop
  have hval (x r m : ℝ) : rowShift x r m κ = F (x, r, r⁻¹, m) := by
    simp only [rowShift, F, div_eq_mul_inv]
  simp_rw [hval]
  exact (hF.tendsto _).comp (hx.prodMk_nhds (hr.prodMk_nhds ((hr.inv₀ hc).prodMk_nhds hm)))

/-- At `x = 0` the shift is `c - κ`; in particular it vanishes for the centering `κ = c`. -/
theorem rowShift_zero (c m₀ κ : ℝ) : rowShift 0 c m₀ κ = c - κ := by
  simp [rowShift]

end ShiftLimits

/-! ## The slot identifications along a family of cliques -/

section TraceLimits

open FinalCliqueChartBridge

variable {a : FinalAssembly.Replay} {m : Fin 64 → ℝ} (e : ExteriorTraceLimits a m)
include e

/-- Eventually the cliques have at least four points. -/
theorem eventually_four_le : ∀ᶠ i in e.l, 4 ≤ (e.S i).card := by
  filter_upwards [e.hx.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))] with i hi
  have hn : 0 < ((e.S i).card : ℝ) := Nat.cast_pos.mpr (e.nonempty i).card_pos
  have h4 : (4 : ℝ) < (e.S i).card := by
    rw [inv_lt_comm₀ hn (by norm_num)] at hi
    linarith
  exact_mod_cast h4.le

/-- `H₂ = moment S 1 → 1 - c²`. -/
theorem moment_one_tendsto :
    Tendsto (fun i => Exterior.moment (e.S i) 1) e.l (𝓝 (1 - (a.q.c : ℝ) ^ 2)) :=
  ((e.cliqueCp_tendsto.pow 2).const_sub 1).congr fun i =>
    (Exterior.moment_one (e.hq i) (e.nonempty i) (e.hcl i)).symm

/-- `√p / n → 1 / c`. -/
theorem sqrt_div_card_tendsto (hc : 0 < (a.q.c : ℝ)) :
    Tendsto (fun i => Real.sqrt (Fintype.card (e.K i)) / ((e.S i).card : ℝ)) e.l
      (𝓝 (a.q.c : ℝ)⁻¹) :=
  (e.hr.inv₀ hc.ne').congr fun _ => inv_div _ _

/-- The shift of the one-point conditional means tends to `0` for the centering `κ = c`. -/
theorem rowShift_tendsto (hc : 0 < (a.q.c : ℝ)) :
    Tendsto (fun i => rowShift ((e.S i).card : ℝ)⁻¹
      (((e.S i).card : ℝ) / Real.sqrt (Fintype.card (e.K i)))
      (Exterior.moment (e.S i) 1) (a.q.c : ℝ)) e.l (𝓝 0) := by
  have h := tendsto_rowShift (κ := (a.q.c : ℝ)) hc.ne' e.hx e.hr (moment_one_tendsto e)
  rwa [rowShift_zero, sub_self] at h

/-- **Slot identification of `M₁`**: along the family, the one-point conditional moment of the
clique quartet function centered at `c` has the same limit `m 7` as the exterior trace `BD`. -/
theorem shareMoment_one_tendsto (hc : 0 < (a.q.c : ℝ)) :
    Tendsto (fun i => shareMoment (quartetFun (e.S i) (a.q.c : ℝ)) 1) e.l (𝓝 (m 7)) := by
  have hρ := (rowShift_tendsto e hc)
  have h := (e.h₁.add ((hρ.const_mul 2).mul (e.hH.mul ((sqrt_div_card_tendsto e hc))))).add
    (hρ.pow 2)
  simp only [mul_zero, zero_mul, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow] at h
  exact h.congr fun i => (shareMoment_one_eq_BD (e.hq i) (e.hcl i) (e.nonempty i) _).symm

/-- **Slot identification of `M₀`**: `M₀ → (H / c)²`. -/
theorem shareMoment_zero_tendsto (hc : 0 < (a.q.c : ℝ)) :
    Tendsto (fun i => shareMoment (quartetFun (e.S i) (a.q.c : ℝ)) 0) e.l
      (𝓝 ((m 1 / (a.q.c : ℝ)) ^ 2)) := by
  have h := ((e.hH.mul ((sqrt_div_card_tendsto e hc))).add ((rowShift_tendsto e hc))).pow 2
  rw [add_zero, ← div_eq_mul_inv] at h
  refine h.congr' ?_
  filter_upwards [(eventually_four_le e)] with i hi
  exact (shareMoment_zero_eq (e.hq i) (e.hcl i) hi _).symm

/-- The collision factor `(n)₄ / n⁴` tends to one. -/
theorem collisionFactor_tendsto :
    Tendsto (fun i => collisionFactor ((e.S i).card : ℝ)) e.l (𝓝 1) :=
  tendsto_collisionFactor (fun i => Nat.cast_ne_zero.mpr (e.nonempty i).card_pos.ne') e.hx

/-- **The quartet mean**: `quartetMean → c + H / c`, from the exact identity
`(n)₄ / n⁴ · (quartetMean - κ) = H₂ √p / n + ρ`. -/
theorem quartetMean_tendsto (hc : 0 < (a.q.c : ℝ)) :
    Tendsto (fun i => quartetMean (e.S i) (Quartet.quartetV (e.K i))) e.l
      (𝓝 ((a.q.c : ℝ) + m 1 / (a.q.c : ℝ))) := by
  have h := (((e.hH.mul ((sqrt_div_card_tendsto e hc))).add ((rowShift_tendsto e hc))).div
    (collisionFactor_tendsto e) one_ne_zero).const_add (a.q.c : ℝ)
  rw [add_zero, div_one, ← div_eq_mul_inv] at h
  refine h.congr' ?_
  filter_upwards [(eventually_four_le e)] with i hi
  have hcf := (collisionFactor_bounds (n := ((e.S i).card : ℝ)) (by exact_mod_cast hi)).1
  simp only [Pi.div_apply]
  rw [← collision_mul_quartetMean (e.hq i) (e.hcl i) hi, mul_div_cancel_left₀ _ hcf.ne']
  ring

/-- **Slot identification of `Δ`**: the mean square of the quartet function tends to `m 56`. -/
theorem shareMoment_four_tendsto (hc : 0 < (a.q.c : ℝ)) :
    Tendsto (fun i => shareMoment (quartetFun (e.S i) (a.q.c : ℝ)) 4) e.l (𝓝 (m 56)) := by
  have h := (collisionFactor_tendsto e).mul ((e.hm.sub (((quartetMean_tendsto e hc)).const_mul
    (2 * (a.q.c : ℝ)))).add_const ((a.q.c : ℝ) ^ 2))
  have hv : 1 * (m 56 + 2 * m 1 + (a.q.c : ℝ) ^ 2 -
      2 * (a.q.c : ℝ) * ((a.q.c : ℝ) + m 1 / (a.q.c : ℝ)) + (a.q.c : ℝ) ^ 2) = m 56 := by
    field_simp
    ring
  rw [hv] at h
  refine h.congr' ?_
  filter_upwards [(eventually_four_le e)] with i hi
  exact (shareMoment_four_quartetFun hi _).symm

/-- `AnovaForm` (equivalently `FinalCliqueChartBridge.AnovaLevels`) from the exterior trace
limits and the two remaining conditional moments `M₂ → m 8`, `M₃ → m 2`.
The slots `M₀`, `M₁` and `Δ` are identified here, not assumed. -/
theorem anovaForm_of_M₂_M₃ (hc : 0 < (a.q.c : ℝ))
    (h₂ : Tendsto (fun i => shareMoment (quartetFun (e.S i) (a.q.c : ℝ)) 2) e.l (𝓝 (m 8)))
    (h₃ : Tendsto (fun i => shareMoment (quartetFun (e.S i) (a.q.c : ℝ)) 3) e.l (𝓝 (m 2))) :
    AnovaForm (a.q.c : ℝ) m := by
  refine anovaForm_iff.mpr (ShareDiffNonneg.of_tendsto ?_ ((shareMoment_zero_tendsto e hc))
    ((shareMoment_one_tendsto e hc)) h₂ h₃ ((shareMoment_four_tendsto e hc)))
  filter_upwards [(eventually_four_le e)] with i hi
  exact (clique_anova hi _).2.1

end TraceLimits

/-! ## Two-point conditional means of the clique quartet function -/

section TwoPoint

/-- Conditional second moments of a permutation-invariant function are invariant under
relabelling the conditioning set. -/
theorem condMoment_map_perm {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] [Nonempty α]
    (σ : Equiv.Perm ι) (B : Finset ι) (f : (ι → α) → ℝ) (hf : ∀ x, f (x ∘ σ) = f x) :
    condMoment f (B.map σ.toEmbedding) = condMoment f B := by
  rw [condMoment_eq_sq, condMoment_eq_sq, pairing, pairing]
  congr 1
  simp_rw [condMean_map_perm σ B f hf]
  exact sum_comp_perm σ (fun x => condMean B f x * condMean B f x)

/-- Summing over the last two coordinates with the first two fixed. -/
theorem sum_piecewise_01 {β : Type*} [Fintype β] (F : (Fin 4 → β) → ℝ) (x : Fin 4 → β) :
    ∑ y, F (({0, 1} : Finset (Fin 4)).piecewise x y) =
      (Fintype.card β : ℝ) ^ 2 * ∑ t : Fin 2 → β, F (Fin.cons (x 0) (Fin.cons (x 1) t)) := by
  rw [← (Fin.consEquiv fun _ : Fin 4 => β).sum_comp]
  simp only [Fin.consEquiv_apply, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  simp_rw [← (Fin.consEquiv fun _ : Fin 3 => β).sum_comp]
  simp only [Fin.consEquiv_apply, Fintype.sum_prod_type]
  have hpw (a b : β) (t : Fin 2 → β) :
      ({0, 1} : Finset (Fin 4)).piecewise x (Fin.cons a (Fin.cons b t)) =
        Fin.cons (x 0) (Fin.cons (x 1) t) := by
    funext j
    fin_cases j <;> simp [Finset.piecewise] <;> rfl
  simp_rw [hpw]
  rw [Finset.sum_comm]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  ring

/-- A function of the first two coordinates, summed over `β⁴`. -/
theorem sum_apply_01 {β : Type*} [Fintype β] (G : β → β → ℝ) :
    ∑ x : Fin 4 → β, G (x 0) (x 1) = (Fintype.card β : ℝ) ^ 2 * ∑ a, ∑ b, G a b := by
  rw [← (Fin.consEquiv fun _ : Fin 4 => β).sum_comp]
  simp only [Fin.consEquiv_apply, Fintype.sum_prod_type, Fin.cons_zero, Fin.cons_one]
  simp_rw [← (Fin.consEquiv fun _ : Fin 3 => β).sum_comp]
  simp only [Fin.consEquiv_apply, Fintype.sum_prod_type, Fin.cons_zero, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, Fintype.card_pi, Finset.prod_const, Fintype.card_fin,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  norm_num

/-- Sums over pairs `Fin 2 → β`. -/
theorem sum_fin_two_fun {β : Type*} [Fintype β] (G : (Fin 2 → β) → ℝ) :
    ∑ t : Fin 2 → β, G t = ∑ a, ∑ b, G ![a, b] := by
  rw [← (Fin.consEquiv fun _ : Fin 2 => β).sum_comp]
  simp only [Fin.consEquiv_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← (Fin.consEquiv fun _ : Fin 1 => β).sum_comp]
  simp only [Fin.consEquiv_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Fintype.sum_unique]
  congr 1

/-- Injectivity of a quadruple is pairwise distinctness. -/
theorem injective_fin_four_iff {γ : Type*} (x : Fin 4 → γ) :
    Function.Injective x ↔ x 0 ≠ x 1 ∧ x 0 ≠ x 2 ∧ x 0 ≠ x 3 ∧ x 1 ≠ x 2 ∧ x 1 ≠ x 3 ∧
      x 2 ≠ x 3 := by
  constructor
  · intro h
    refine ⟨fun e => ?_, fun e => ?_, fun e => ?_, fun e => ?_, fun e => ?_, fun e => ?_⟩ <;>
      exact absurd (h e) (by decide)
  · rintro ⟨h01, h02, h03, h12, h13, h23⟩ i j hij
    by_contra hne
    fin_cases i <;> fin_cases j <;> simp_all [eq_comm]

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

/-- The total of the clique quartet function over the quadruples with first two points
`i`, `j`. -/
def pairSum (S : Finset (Option K)) (κ : ℝ) (i j : S) : ℝ :=
  ∑ t : Fin 2 → S, quartetFun S κ (Fin.cons i (Fin.cons j t))

/-- The conditional mean given the first two coordinates. -/
theorem condMean_01_quartetFun {S : Finset (Option K)} (hS : S.Nonempty) (κ : ℝ)
    (x : Fin 4 → S) :
    condMean {0, 1} (quartetFun S κ) x = ((S.card : ℝ) ^ 2)⁻¹ * pairSum S κ (x 0) (x 1) := by
  have hn : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hS.card_pos.ne'
  rw [condMean, sum_piecewise_01, card_quartetDomain, Fintype.card_coe, pairSum]
  field_simp

/-- The second moment of the conditional mean given the first two coordinates. -/
theorem condMoment_01_quartetFun {S : Finset (Option K)} (hS : S.Nonempty) (κ : ℝ) :
    condMoment (quartetFun S κ) {0, 1} = ((S.card : ℝ) ^ 2)⁻¹ *
      ∑ i : S, ∑ j : S, (((S.card : ℝ) ^ 2)⁻¹ * pairSum S κ i j) ^ 2 := by
  have : Nonempty S := hS.to_subtype
  have hn : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hS.card_pos.ne'
  rw [condMoment_eq_sq, pairing]
  simp_rw [condMean_01_quartetFun hS κ, ← sq]
  rw [sum_apply_01 (fun i j => (((S.card : ℝ) ^ 2)⁻¹ * pairSum S κ i j) ^ 2),
    card_quartetDomain, Fintype.card_coe]
  field_simp

private lemma univ_powersetCard_two : (Finset.univ : Finset (Fin 4)).powersetCard 2 =
    {{0, 1}, {0, 2}, {0, 3}, {1, 2}, {1, 3}, {2, 3}} := by
  decide

/-- `M₂` of the clique quartet function is the second moment of the conditional mean given the
first two coordinates. -/
theorem shareMoment_two_quartetFun {S : Finset (Option K)} (hS : S.Nonempty) (κ : ℝ) :
    shareMoment (quartetFun S κ) 2 = condMoment (quartetFun S κ) {0, 1} := by
  have : Nonempty S := hS.to_subtype
  have hp := quartetFun_perm S κ
  have h02 := condMoment_map_perm (Equiv.swap (1 : Fin 4) 2) {0, 1} _ (hp _)
  have h03 := condMoment_map_perm (Equiv.swap (1 : Fin 4) 3) {0, 1} _ (hp _)
  have h12 := condMoment_map_perm (Equiv.swap (0 : Fin 4) 2) {0, 1} _ (hp _)
  have h13 := condMoment_map_perm (Equiv.swap (0 : Fin 4) 3) {0, 1} _ (hp _)
  have h23 := condMoment_map_perm (Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3) {0, 1} _ (hp _)
  have e02 : ({0, 1} : Finset (Fin 4)).map (Equiv.swap (1 : Fin 4) 2).toEmbedding = {0, 2} := by
    decide
  have e03 : ({0, 1} : Finset (Fin 4)).map (Equiv.swap (1 : Fin 4) 3).toEmbedding = {0, 3} := by
    decide
  have e12 : ({0, 1} : Finset (Fin 4)).map (Equiv.swap (0 : Fin 4) 2).toEmbedding = {1, 2} := by
    decide
  have e13 : ({0, 1} : Finset (Fin 4)).map (Equiv.swap (0 : Fin 4) 3).toEmbedding = {1, 3} := by
    decide
  have e23 : ({0, 1} : Finset (Fin 4)).map
      (Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3).toEmbedding = {2, 3} := by
    decide
  rw [e02] at h02
  rw [e03] at h03
  rw [e12] at h12
  rw [e13] at h13
  rw [e23] at h23
  rw [shareMoment, univ_powersetCard_two]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    h02, h03, h12, h13, h23]
  norm_num [Nat.choose]
  ring

end TwoPoint

/-! ## The exact pair formula -/

section PairFormula

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] {S : Finset (Option K)}

local notation "C" => Spectral.projConfR K
local notation "f" => cliqueBias K S

/-- Newton's identity for distinct pairs in double-sum form. -/
theorem sum_sum_ne_mul {β : Type*} [DecidableEq β] (A : Finset β) (s : β → ℝ) :
    ∑ a ∈ A, ∑ b ∈ A, (if a ≠ b then s a * s b else 0) =
      (∑ x ∈ A, s x) ^ 2 - ∑ x ∈ A, s x ^ 2 := by
  have h (a b : β) : (if a ≠ b then s a * s b else 0) =
      s a * s b - (if a = b then s a * s b else 0) := by
    by_cases hab : a = b <;> simp [hab]
  simp_rw [h, Finset.sum_sub_distrib, Finset.sum_ite_eq, sq, Finset.sum_mul_sum]
  simp

/-- The exterior square row `B_ij = p^{-1/2} ∑_{z ∉ S} C_{iz} C_{jz} f_z²`. -/
def sqRow (S : Finset (Option K)) (i j : Option K) : ℝ :=
  (Real.sqrt (Fintype.card K))⁻¹ * ∑ z ∈ Sᶜ, C i z * C j z * cliqueBias K S z ^ 2

/-- The constant shift `ρ₂` of the two-point conditional means, in the limit variables
`x = 1 / n`, `r = n / √p` and the centering `κ`. -/
def pairShift (x r κ : ℝ) : ℝ :=
  (1 - 2 * x) * (1 - 3 * x) * (1 - 4 * x) * r - κ * ((1 - 2 * x) * (1 - 3 * x)) -
    4 * x / r + 4 * (1 - x) ^ 2 * x * r + (1 - 4 * x) * (1 - 2 * x) * x * r +
    2 * (x / r + x ^ 3 * r - x ^ 2 * r)

/-- A diagonal pair sum vanishes: the quartet function is zero on collisions. -/
theorem pairSum_self (S : Finset (Option K)) (κ : ℝ) (i : S) : pairSum S κ i i = 0 := by
  refine Finset.sum_eq_zero fun t _ => ?_
  have hni : ¬ Function.Injective (Fin.cons i (Fin.cons i t) : Fin 4 → S) := by
    rw [injective_fin_four_iff]
    simp
  simp [quartetFun, hni]

/-- The pair sum as a double sum over the remaining clique points. -/
theorem pairSum_eq (S : Finset (Option K)) (κ : ℝ) {i j : S} (hij : i ≠ j) :
    pairSum S κ i j = ∑ a ∈ (S.erase i).erase j, ∑ b ∈ (S.erase i).erase j,
      (if a ≠ b then Quartet.quartetV K i j a b - κ else 0) := by
  have hij' : (i : Option K) ≠ j := fun h => hij (Subtype.ext h)
  set A := (S.erase i).erase j
  have hAS : A ⊆ S := (erase_subset _ _).trans (erase_subset _ _)
  let G : Option K → Option K → ℝ := fun a b =>
    if a ∈ A ∧ b ∈ A ∧ a ≠ b then Quartet.quartetV K i j a b - κ else 0
  have h1 : pairSum S κ i j = ∑ a ∈ S, ∑ b ∈ S, G a b := by
    rw [pairSum, sum_fin_two_fun, ← Finset.sum_coe_sort S]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_coe_sort S]
    refine Finset.sum_congr rfl fun b _ => ?_
    have hinj : Function.Injective (Fin.cons i (Fin.cons j ![a, b]) : Fin 4 → S) ↔
        ((a : Option K) ∈ A ∧ (b : Option K) ∈ A ∧ (a : Option K) ≠ b) := by
      rw [injective_fin_four_iff]
      simp only [A, mem_erase, Ne, ← Subtype.ext_iff]
      simp only [Fin.isValue, Fin.cons_zero, Fin.cons_one]
      constructor
      · rintro ⟨_, h02, h03, h12, h13, h23⟩
        exact ⟨⟨fun h => h12 h.symm, fun h => h02 h.symm, a.property⟩,
          ⟨fun h => h13 h.symm, fun h => h03 h.symm, b.property⟩, h23⟩
      · rintro ⟨⟨ha1, ha0, _⟩, ⟨hb1, hb0, _⟩, hab⟩
        exact ⟨hij, fun h => ha0 h.symm, fun h => hb0 h.symm, fun h => ha1 h.symm,
          fun h => hb1 h.symm, hab⟩
    simp only [quartetFun, G, hinj]
    rfl
  have h2 : ∑ a ∈ S, ∑ b ∈ S, G a b = ∑ a ∈ A, ∑ b ∈ A, G a b := by
    rw [← Finset.sum_subset hAS fun a _ ha => Finset.sum_eq_zero fun b _ => by simp [G, ha]]
    refine Finset.sum_congr rfl fun a _ => ?_
    exact (Finset.sum_subset hAS fun b _ hb => by simp [G, hb]).symm
  rw [h1, h2]
  refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => ?_
  simp [G, ha, hb]

/-- Inside the clique, powers of a column over the clique minus two other points. -/
theorem sum_clique_col_pow₂ (hq : Fintype.card K % 4 = 1)
    (hcl : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → C a b = 1) {z : Option K} {A : Finset (Option K)}
    (hA : A ⊆ S) (hz : z ∈ A) {k : ℕ} (hk : k ≠ 0) :
    ∑ a ∈ A, C a z ^ k = (A.card : ℝ) - 1 := by
  rw [← Finset.add_sum_erase _ _ hz, Spectral.projConfR_diag hq, zero_pow hk, zero_add,
    Finset.sum_congr rfl fun a ha => by
      rw [hcl a (hA (mem_of_mem_erase ha)) z (hA hz) (ne_of_mem_erase ha), one_pow],
    Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_erase_of_mem hz,
    Nat.cast_sub (Finset.card_pos.mpr ⟨z, hz⟩), Nat.cast_one]

/-- The exact pair formula: for distinct clique points `i ≠ j`, the two-point conditional mean
of the clique quartet function is `B_ij + ρ₂`, where `B_ij = p^{-1/2} ∑_{z ∉ S} C_{iz} C_{jz} f_z²`
and the shift `ρ₂` does not depend on `i, j`. -/
theorem pairSum_div_eq (hq : Fintype.card K % 4 = 1)
    (hcl : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → C a b = 1) (κ : ℝ) {i j : S} (hij : i ≠ j) :
    ((S.card : ℝ) ^ 2)⁻¹ * pairSum S κ i j = sqRow S i j +
      pairShift (S.card : ℝ)⁻¹ ((S.card : ℝ) / Real.sqrt (Fintype.card K)) κ := by
  have hij' : (i : Option K) ≠ j := fun h => hij (Subtype.ext h)
  have hi := i.property
  have hj := j.property
  have hS : S.Nonempty := ⟨i, hi⟩
  set A := (S.erase i).erase j with hA_def
  have hjA : (j : Option K) ∈ S.erase i := mem_erase.mpr ⟨hij'.symm, hj⟩
  have hAS : A ⊆ S := (erase_subset _ _).trans (erase_subset _ _)
  have hA : (A.card : ℝ) = S.card - 2 := by
    rw [hA_def, Finset.card_erase_of_mem hjA, Finset.card_erase_of_mem hi, Nat.sub_sub,
      Nat.cast_sub]
    · norm_num
    · have := Finset.card_le_card (show ({(i : Option K), (j : Option K)} : Finset (Option K)) ⊆ S
        from by
        intro a ha
        simp only [mem_insert, mem_singleton] at ha
        rcases ha with rfl | rfl <;> assumption)
      rwa [Finset.card_pair hij'] at this
  have hn : 0 < (S.card : ℝ) := Nat.cast_pos.mpr hS.card_pos
  have hp : 0 < (Fintype.card K : ℝ) := by positivity
  have hs : 0 < Real.sqrt (Fintype.card K : ℝ) := Real.sqrt_pos.mpr hp
  have hss : Real.sqrt (Fintype.card K : ℝ) ^ 2 = Fintype.card K := Real.sq_sqrt hp.le
  -- split off the centering
  have hκ : ∑ a ∈ A, ∑ b ∈ A, (if a ≠ b then Quartet.quartetV K i j a b - κ else 0) =
      ∑ a ∈ A, ∑ b ∈ A, (if a ≠ b then Quartet.quartetV K i j a b else 0) -
        κ * ((A.card : ℝ) ^ 2 - A.card) := by
    have h1 := sum_sum_ne_mul A (fun _ => (1 : ℝ))
    simp only [mul_one, one_pow, Finset.sum_const, nsmul_eq_mul] at h1
    rw [← h1, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    split_ifs <;> ring
  -- pull out the sum over the projective line
  have hV : ∑ a ∈ A, ∑ b ∈ A, (if a ≠ b then Quartet.quartetV K i j a b else 0) =
      (1 / Real.sqrt (Fintype.card K)) * ∑ z, C i z * C j z *
        ((∑ a ∈ A, C a z) ^ 2 - ∑ a ∈ A, C a z ^ 2) := by
    have hr (a b : Option K) : (if a ≠ b then Quartet.quartetV K i j a b else 0) =
        (1 / Real.sqrt (Fintype.card K)) *
          ∑ z, C i z * C j z * (if a ≠ b then C a z * C b z else 0) := by
      split_ifs
      · simp only [Quartet.quartetV]
        congr 1
        exact Finset.sum_congr rfl fun z _ => by ring
      · simp
    simp_rw [hr, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_congr rfl fun a _ => Finset.sum_comm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [← sum_sum_ne_mul A (fun a => C a z), Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
  -- the clique part of the sum over `z`
  have hin : ∑ z ∈ S, C i z * C j z * ((∑ a ∈ A, C a z) ^ 2 - ∑ a ∈ A, C a z ^ 2) =
      ((S.card : ℝ) - 2) * (((S.card : ℝ) - 3) ^ 2 - ((S.card : ℝ) - 3)) := by
    rw [← Finset.add_sum_erase S _ hi, ← Finset.add_sum_erase (S.erase i) _ hjA,
      Spectral.projConfR_diag hq, Spectral.projConfR_diag hq]
    simp only [zero_mul, mul_zero, zero_add]
    have hT (z : Option K) (hz : z ∈ A) :
        C i z * C j z * ((∑ a ∈ A, C a z) ^ 2 - ∑ a ∈ A, C a z ^ 2) =
          ((S.card : ℝ) - 3) ^ 2 - ((S.card : ℝ) - 3) := by
      have hzS := hAS hz
      have hzi : z ≠ i := ne_of_mem_erase (mem_of_mem_erase hz)
      have hzj : z ≠ j := ne_of_mem_erase hz
      have e1 := sum_clique_col_pow₂ hq hcl hAS hz one_ne_zero
      simp only [pow_one] at e1
      rw [hcl i hi z hzS hzi.symm, hcl j hj z hzS hzj.symm,
        sum_clique_col_pow₂ hq hcl hAS hz two_ne_zero, e1, hA]
      ring
    rw [← hA_def, Finset.sum_congr rfl hT]
    rw [Finset.sum_const, nsmul_eq_mul, hA]
  -- the exterior part of the sum over `z`
  have hout : ∑ z ∈ Sᶜ, C i z * C j z * ((∑ a ∈ A, C a z) ^ 2 - ∑ a ∈ A, C a z ^ 2) =
      (S.card : ℝ) ^ 2 * ∑ z ∈ Sᶜ, C i z * C j z * f z ^ 2 -
        2 * S.card * ∑ z ∈ Sᶜ, C i z * f z - 2 * S.card * ∑ z ∈ Sᶜ, C j z * f z -
        ((S.card : ℝ) - 4) * ∑ z ∈ Sᶜ, C i z * C j z + 2 * (Sᶜ.card : ℝ) := by
    have hT (z : Option K) (hz : z ∈ Sᶜ) :
        C i z * C j z * ((∑ a ∈ A, C a z) ^ 2 - ∑ a ∈ A, C a z ^ 2) =
          (S.card : ℝ) ^ 2 * (C i z * C j z * f z ^ 2) - 2 * S.card * (C i z * f z) -
            2 * S.card * (C j z * f z) - ((S.card : ℝ) - 4) * (C i z * C j z) + 2 := by
      have hzS : z ∉ S := mem_compl.mp hz
      have hsq (a : Option K) (ha : a ∈ S) : C a z ^ 2 = 1 :=
        Spectral.projConfR_sq_eq_one_of_ne hq (ne_of_mem_of_not_mem ha hzS)
      have hP₂ : ∑ a ∈ A, C a z ^ 2 = (S.card : ℝ) - 2 := by
        rw [Finset.sum_congr rfl fun a ha => hsq a (hAS ha), Finset.sum_const, nsmul_eq_mul,
          mul_one, hA]
      have hP₁ : ∑ a ∈ A, C a z = S.card * f z - C i z - C j z := by
        have e1 := Finset.add_sum_erase S (fun a => C a z) hi
        have e2 := Finset.add_sum_erase (S.erase i) (fun a => C a z) hjA
        rw [sum_col_eq_bias hq S z hS] at e1
        rw [← hA_def] at e2
        linarith
      have hci : C i z ^ 2 = 1 := hsq i hi
      have hcj : C j z ^ 2 = 1 := hsq j hj
      rw [hP₂, hP₁]
      linear_combination (-2 * (S.card : ℝ) * f z * C j z + C i z * C j z + 2 * C j z ^ 2) * hci +
        (-2 * (S.card : ℝ) * f z * C i z + C i z * C j z + 2) * hcj
    rw [Finset.sum_congr rfl hT]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, nsmul_eq_mul]
    ring
  -- `∑_{z ∉ S} C_{iz} C_{jz} = -(n - 2)`
  have hcc : ∑ z ∈ Sᶜ, C i z * C j z = -((S.card : ℝ) - 2) := by
    have hall : ∑ z, C i z * C j z = 0 := by
      rw [Tree.sum_projConfR_mul hq i j]
      simp [hij']
    have hS2 : ∑ z ∈ S, C i z * C j z = (S.card : ℝ) - 2 := by
      rw [← Finset.add_sum_erase S _ hi, ← Finset.add_sum_erase (S.erase i) _ hjA,
        Spectral.projConfR_diag hq, Spectral.projConfR_diag hq, ← hA_def,
        Finset.sum_congr rfl fun z hz => by
          rw [hcl i hi z (hAS hz) (ne_of_mem_erase (mem_of_mem_erase hz)).symm,
            hcl j hj z (hAS hz) (ne_of_mem_erase hz).symm, one_mul],
        Finset.sum_const, nsmul_eq_mul, mul_one, hA]
      ring
    have := Finset.sum_add_sum_compl S (fun z => C i z * C j z)
    rw [hall, hS2] at this
    linarith
  have hE : (Sᶜ.card : ℝ) = Fintype.card K + 1 - S.card := by
    rw [Finset.card_compl, Fintype.card_option, Nat.cast_sub (by
      simpa [Fintype.card_option] using Finset.card_le_univ S)]
    push_cast
    ring
  rw [pairSum_eq S κ hij, ← hA_def, hκ, hV, ← Finset.sum_add_sum_compl S, hin, hout, hcc, hE,
    sum_compl_conf_bias hq hcl hi, sum_compl_conf_bias hq hcl hj, hA, sqRow]
  unfold pairShift
  generalize ∑ z ∈ Sᶜ, C i z * C j z * f z ^ 2 = B
  generalize Real.sqrt (Fintype.card K : ℝ) = s at hs hss ⊢
  generalize (Fintype.card K : ℝ) = q at hp hss ⊢
  generalize (S.card : ℝ) = n at hn ⊢
  subst hss
  field_simp
  ring

/-- Reordering a fourfold sum. -/
theorem sum_comm_four {α γ : Type*} (s : Finset α) (t : Finset γ) (F : α → α → γ → γ → ℝ) :
    ∑ z ∈ s, ∑ u ∈ s, ∑ a ∈ t, ∑ b ∈ t, F z u a b =
      ∑ a ∈ t, ∑ b ∈ t, ∑ z ∈ s, ∑ u ∈ s, F z u a b := by
  calc ∑ z ∈ s, ∑ u ∈ s, ∑ a ∈ t, ∑ b ∈ t, F z u a b
      = ∑ z ∈ s, ∑ a ∈ t, ∑ u ∈ s, ∑ b ∈ t, F z u a b :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ a ∈ t, ∑ z ∈ s, ∑ u ∈ s, ∑ b ∈ t, F z u a b := Finset.sum_comm
    _ = ∑ a ∈ t, ∑ z ∈ s, ∑ b ∈ t, ∑ u ∈ s, F z u a b :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ a ∈ t, ∑ b ∈ t, ∑ z ∈ s, ∑ u ∈ s, F z u a b :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm

/-- `BB` is the mean square of the square rows over all ordered pairs of clique points:
`BB = (1 / n²) ∑_{a, b ∈ S} B_ab²`. -/
theorem BB_eq_sqRow (hq : Fintype.card K % 4 = 1) :
    Exterior.BB S = ((S.card : ℝ) ^ 2)⁻¹ * ∑ a ∈ S, ∑ b ∈ S, sqRow S a b ^ 2 := by
  have hp : 0 < (Fintype.card K : ℝ) := by positivity
  have hss : Real.sqrt (Fintype.card K : ℝ) ^ 2 = Fintype.card K := Real.sq_sqrt hp.le
  have eR (a b : Option K) : sqRow S a b ^ 2 = (Fintype.card K : ℝ)⁻¹ *
      ∑ z ∈ Sᶜ, ∑ u ∈ Sᶜ, (C a z * C b z * f z ^ 2) * (C a u * C b u * f u ^ 2) := by
    rw [sqRow, mul_pow, inv_pow, hss, sq, Finset.sum_mul_sum]
  have eL (z u : Option K) : (f z * f u * Tree.cliqueCorrH K S z u) ^ 2 =
      ∑ a ∈ S, ∑ b ∈ S, ((S.card : ℝ) ^ 2)⁻¹ *
        (f z ^ 2 * f u ^ 2 * (C z a * C u a) * (C z b * C u b)) := by
    have e1 : (f z * f u * Tree.cliqueCorrH K S z u) ^ 2 = ((S.card : ℝ) ^ 2)⁻¹ *
        (f z ^ 2 * f u ^ 2) * (∑ a ∈ S, C z a * C u a) ^ 2 := by
      rw [Tree.cliqueCorrH]
      ring
    rw [e1, sq (Finset.sum _ _), Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by ring
  rw [Exterior.BB]
  simp_rw [eL, eR, Finset.mul_sum]
  rw [sum_comm_four, Finset.sum_div]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Spectral.projConfR_symm hq z a, Spectral.projConfR_symm hq u a,
    Spectral.projConfR_symm hq z b, Spectral.projConfR_symm hq u b]
  field_simp

/-- The total of the square rows: `∑_{a, b ∈ S} B_ab = n² · H₂ √p / n`. -/
theorem sum_sqRow (hq : Fintype.card K % 4 = 1) (hS : S.Nonempty) :
    ∑ a ∈ S, ∑ b ∈ S, sqRow S a b =
      (S.card : ℝ) ^ 2 * (Exterior.moment S 2 * (Real.sqrt (Fintype.card K) / S.card)) := by
  have hn : 0 < (S.card : ℝ) := Nat.cast_pos.mpr hS.card_pos
  have hp : 0 < (Fintype.card K : ℝ) := by positivity
  have hs : 0 < Real.sqrt (Fintype.card K : ℝ) := Real.sqrt_pos.mpr hp
  have hss : Real.sqrt (Fintype.card K : ℝ) ^ 2 = Fintype.card K := Real.sq_sqrt hp.le
  have h : ∑ a ∈ S, ∑ b ∈ S, sqRow S a b = (Real.sqrt (Fintype.card K))⁻¹ *
      ∑ z ∈ Sᶜ, f z ^ 2 * ((∑ a ∈ S, C a z) * (∑ b ∈ S, C b z)) := by
    simp only [sqRow, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_congr rfl fun a _ => Finset.sum_comm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by ring
  rw [h]
  simp_rw [sum_col_eq_bias hq S _ hS]
  simp only [Exterior.moment, Exterior.biasSq, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun z _ => ?_
  generalize Real.sqrt (Fintype.card K : ℝ) = s at hs hss ⊢
  generalize (Fintype.card K : ℝ) = q at hp hss ⊢
  subst hss
  field_simp

/-- The diagonal square row: `B_aa = H₁ √p / n` for every clique point `a`. -/
theorem sqRow_self (hq : Fintype.card K % 4 = 1) {a : Option K} (ha : a ∈ S) :
    sqRow S a a = Exterior.moment S 1 * (Real.sqrt (Fintype.card K) / S.card) := by
  have hS : S.Nonempty := ⟨a, ha⟩
  have hn : 0 < (S.card : ℝ) := Nat.cast_pos.mpr hS.card_pos
  have hp : 0 < (Fintype.card K : ℝ) := by positivity
  have hs : 0 < Real.sqrt (Fintype.card K : ℝ) := Real.sqrt_pos.mpr hp
  have hss : Real.sqrt (Fintype.card K : ℝ) ^ 2 = Fintype.card K := Real.sq_sqrt hp.le
  rw [sqRow, Finset.sum_congr rfl fun z hz => by
    rw [← sq, Spectral.projConfR_sq_eq_one_of_ne hq (ne_of_mem_of_not_mem ha (mem_compl.mp hz)),
      one_mul]]
  simp only [Exterior.moment, Exterior.biasSq, pow_one, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun z _ => ?_
  generalize Real.sqrt (Fintype.card K : ℝ) = s at hs hss ⊢
  generalize (Fintype.card K : ℝ) = q at hp hss ⊢
  subst hss
  field_simp

/-- The exact identification of `M₂` with `BB` at a finite field: for every clique `S` and
centering `κ`,
`M₂ = BB + 2 ρ₂ H₂ √p / n + ρ₂² - (H₁ √p / n + ρ₂)² / n`, with the shift
`ρ₂ = pairShift (1/n) (n/√p) κ`. -/
theorem shareMoment_two_eq_BB (hq : Fintype.card K % 4 = 1)
    (hcl : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → C a b = 1) (hS : S.Nonempty) (κ : ℝ) :
    shareMoment (quartetFun S κ) 2 = Exterior.BB S +
      2 * pairShift (S.card : ℝ)⁻¹ ((S.card : ℝ) / Real.sqrt (Fintype.card K)) κ *
        (Exterior.moment S 2 * (Real.sqrt (Fintype.card K) / S.card)) +
      pairShift (S.card : ℝ)⁻¹ ((S.card : ℝ) / Real.sqrt (Fintype.card K)) κ ^ 2 -
      (S.card : ℝ)⁻¹ * (Exterior.moment S 1 * (Real.sqrt (Fintype.card K) / S.card) +
        pairShift (S.card : ℝ)⁻¹ ((S.card : ℝ) / Real.sqrt (Fintype.card K)) κ) ^ 2 := by
  have hn : 0 < (S.card : ℝ) := Nat.cast_pos.mpr hS.card_pos
  set ρ := pairShift (S.card : ℝ)⁻¹ ((S.card : ℝ) / Real.sqrt (Fintype.card K)) κ with hρ
  set G : Option K → Option K → ℝ := fun a b =>
    (sqRow S a b + ρ) ^ 2 - if a = b then (sqRow S a b + ρ) ^ 2 else 0 with hG
  have hterm (i j : S) : (((S.card : ℝ) ^ 2)⁻¹ * pairSum S κ i j) ^ 2 = G i j := by
    by_cases hij : i = j
    · subst hij
      simp [G, pairSum_self]
    · have hij' : (i : Option K) ≠ j := fun h => hij (Subtype.ext h)
      simp only [G, pairSum_div_eq hq hcl κ hij, hij', ite_false, sub_zero, ← hρ]
  have hcoe : ∑ i : S, ∑ j : S, G i j = ∑ a ∈ S, ∑ b ∈ S, G a b :=
    (Finset.sum_congr rfl fun i _ => Finset.sum_coe_sort S (G i.val)).trans
      (Finset.sum_coe_sort S (fun a => ∑ b ∈ S, G a b))
  have e1 : ∑ a ∈ S, ∑ b ∈ S, (sqRow S a b + ρ) ^ 2 = ∑ a ∈ S, ∑ b ∈ S, sqRow S a b ^ 2 +
      2 * ρ * ∑ a ∈ S, ∑ b ∈ S, sqRow S a b + (S.card : ℝ) ^ 2 * ρ ^ 2 := by
    have h (a b : Option K) : (sqRow S a b + ρ) ^ 2 = sqRow S a b ^ 2 + 2 * ρ * sqRow S a b +
        ρ ^ 2 := by ring
    simp only [h, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    ring
  have e2 : ∑ a ∈ S, ∑ b ∈ S, (if a = b then (sqRow S a b + ρ) ^ 2 else 0) =
      (S.card : ℝ) * (Exterior.moment S 1 * (Real.sqrt (Fintype.card K) / S.card) + ρ) ^ 2 := by
    rw [Finset.sum_congr rfl fun a ha => by
        simp only [Finset.sum_ite_eq, ha, ite_true]
        rw [sqRow_self hq ha],
      Finset.sum_const, nsmul_eq_mul]
  rw [shareMoment_two_quartetFun hS, condMoment_01_quartetFun hS]
  simp_rw [hterm]
  rw [hcoe]
  simp only [G, Finset.sum_sub_distrib]
  rw [e1, e2, sum_sqRow hq hS, BB_eq_sqRow hq]
  field_simp

end PairFormula

/-! ## The two-point slot identification along a family of cliques -/

section PairLimits

open FinalCliqueChartBridge

/-- The shift `ρ₂` is continuous at `x = 0`, `r = c ≠ 0`. -/
theorem tendsto_pairShift {β : Type*} {l : Filter β} {x r : β → ℝ} {c κ : ℝ} (hc : c ≠ 0)
    (hx : Tendsto x l (𝓝 0)) (hr : Tendsto r l (𝓝 c)) :
    Tendsto (fun i => pairShift (x i) (r i) κ) l (𝓝 (pairShift 0 c κ)) := by
  let F : ℝ × ℝ × ℝ → ℝ := fun v =>
    (1 - 2 * v.1) * (1 - 3 * v.1) * (1 - 4 * v.1) * v.2.1 -
      κ * ((1 - 2 * v.1) * (1 - 3 * v.1)) - 4 * v.1 * v.2.2 + 4 * (1 - v.1) ^ 2 * v.1 * v.2.1 +
      (1 - 4 * v.1) * (1 - 2 * v.1) * v.1 * v.2.1 +
      2 * (v.1 * v.2.2 + v.1 ^ 3 * v.2.1 - v.1 ^ 2 * v.2.1)
  have hF : Continuous F := by fun_prop
  have hval (x r : ℝ) : pairShift x r κ = F (x, r, r⁻¹) := by
    simp only [pairShift, F, div_eq_mul_inv]
  simp_rw [hval]
  exact (hF.tendsto _).comp (hx.prodMk_nhds (hr.prodMk_nhds (hr.inv₀ hc)))

/-- At `x = 0` the pair shift is `c - κ`. -/
theorem pairShift_zero (c κ : ℝ) : pairShift 0 c κ = c - κ := by
  simp [pairShift]

variable {a : FinalAssembly.Replay} {m : Fin 64 → ℝ} (e : ExteriorTraceLimits a m)
include e

/-- The shift of the two-point conditional means tends to `0` for the centering `κ = c`. -/
theorem pairShift_tendsto (hc : 0 < (a.q.c : ℝ)) :
    Tendsto (fun i => pairShift ((e.S i).card : ℝ)⁻¹
      (((e.S i).card : ℝ) / Real.sqrt (Fintype.card (e.K i))) (a.q.c : ℝ)) e.l (𝓝 0) := by
  have h := tendsto_pairShift (κ := (a.q.c : ℝ)) hc.ne' e.hx e.hr
  rwa [pairShift_zero, sub_self] at h

/-- **Slot identification of `M₂`**: along the family, the two-point conditional moment of the
clique quartet function centered at `c` has the same limit `m 8` as the exterior trace `BB`. -/
theorem shareMoment_two_tendsto (hc : 0 < (a.q.c : ℝ)) :
    Tendsto (fun i => shareMoment (quartetFun (e.S i) (a.q.c : ℝ)) 2) e.l (𝓝 (m 8)) := by
  have hρ := pairShift_tendsto e hc
  have hs := sqrt_div_card_tendsto e hc
  have h := ((e.h₂.add ((hρ.const_mul 2).mul (e.hH.mul hs))).add (hρ.pow 2)).sub
    (e.hx.mul ((((moment_one_tendsto e).mul hs).add hρ).pow 2))
  simp only [mul_zero, zero_mul, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, sub_zero] at h
  exact h.congr fun i => (shareMoment_two_eq_BB (e.hq i) (e.hcl i) (e.nonempty i) _).symm

/-- `AnovaForm` (equivalently `FinalCliqueChartBridge.AnovaLevels`) from the exterior trace
limits and the single remaining slot `M₃ → m 2`.
The slots `M₀`, `M₁`, `M₂` and `Δ` are identified with finite-field traces here. -/
theorem anovaForm_of_M₃ (hc : 0 < (a.q.c : ℝ))
    (h₃ : Tendsto (fun i => shareMoment (quartetFun (e.S i) (a.q.c : ℝ)) 3) e.l (𝓝 (m 2))) :
    AnovaForm (a.q.c : ℝ) m :=
  anovaForm_of_M₂_M₃ e hc (shareMoment_two_tendsto e hc) h₃

/-- The same, in the form `FinalCliqueChartBridge.AnovaLevels` used by `ChartState`. -/
theorem anovaLevels_of_M₃ (hc : 0 < (a.q.c : ℝ))
    (h₃ : Tendsto (fun i => shareMoment (quartetFun (e.S i) (a.q.c : ℝ)) 3) e.l (𝓝 (m 2))) :
    AnovaLevels (a.q.c : ℝ) m :=
  anovaForm_of_M₃ e hc h₃

end PairLimits

/-! ## Three-point conditional means of the clique quartet function -/

section ThreePoint

/-- A function of the first three coordinates, summed over `β⁴`. -/
theorem sum_apply_012 {β : Type*} [Fintype β] (G : β → β → β → ℝ) :
    ∑ x : Fin 4 → β, G (x 0) (x 1) (x 2) =
      (Fintype.card β : ℝ) * ∑ a, ∑ b, ∑ c, G a b c := by
  have h0 (a b c : β) (t : Fin 1 → β) :
      (Fin.cons a (Fin.cons b (Fin.cons c t)) : Fin 4 → β) 0 = a := rfl
  have h1 (a b c : β) (t : Fin 1 → β) :
      (Fin.cons a (Fin.cons b (Fin.cons c t)) : Fin 4 → β) 1 = b := rfl
  have h2 (a b c : β) (t : Fin 1 → β) :
      (Fin.cons a (Fin.cons b (Fin.cons c t)) : Fin 4 → β) 2 = c := rfl
  rw [← (Fin.consEquiv fun _ : Fin 4 => β).sum_comp]
  simp only [Fin.consEquiv_apply, Fintype.sum_prod_type]
  simp_rw [← (Fin.consEquiv fun _ : Fin 3 => β).sum_comp]
  simp only [Fin.consEquiv_apply, Fintype.sum_prod_type]
  simp_rw [← (Fin.consEquiv fun _ : Fin 2 => β).sum_comp]
  simp only [Fin.consEquiv_apply, Fintype.sum_prod_type, h0, h1, h2, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, Fintype.card_pi, Finset.prod_const, Fintype.card_fin,
    Finset.mul_sum, pow_one]

/-- Three-point conditioning only frees the last coordinate. -/
theorem piecewise_012 {β : Type*} (x y : Fin 4 → β) :
    ({0, 1, 2} : Finset (Fin 4)).piecewise x y = Function.update x 3 (y 3) := by
  funext j
  fin_cases j <;> simp [Finset.piecewise, Function.update]

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

/-- The total of the clique quartet function over the quadruples with first three points
`i`, `j`, `k`. -/
def tripleSum (S : Finset (Option K)) (κ : ℝ) (i j k : S) : ℝ :=
  ∑ w : S, quartetFun S κ ![i, j, k, w]

/-- The conditional mean given the first three coordinates. -/
theorem condMean_012_quartetFun {S : Finset (Option K)} (hS : S.Nonempty) (κ : ℝ)
    (x : Fin 4 → S) :
    condMean {0, 1, 2} (quartetFun S κ) x = (S.card : ℝ)⁻¹ * tripleSum S κ (x 0) (x 1) (x 2) := by
  have hn : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hS.card_pos.ne'
  have hx (w : S) : Function.update x 3 w = ![x 0, x 1, x 2, w] := by
    funext j
    fin_cases j <;> simp [Function.update]
  rw [condMean]
  simp_rw [piecewise_012]
  rw [sum_apply_coord (fun w => quartetFun S κ (Function.update x 3 w)) 3, card_quartetDomain,
    Fintype.card_coe, tripleSum]
  simp_rw [hx]
  field_simp

/-- The second moment of the conditional mean given the first three coordinates. -/
theorem condMoment_012_quartetFun {S : Finset (Option K)} (hS : S.Nonempty) (κ : ℝ) :
    condMoment (quartetFun S κ) {0, 1, 2} = ((S.card : ℝ) ^ 3)⁻¹ *
      ∑ i : S, ∑ j : S, ∑ k : S, ((S.card : ℝ)⁻¹ * tripleSum S κ i j k) ^ 2 := by
  have : Nonempty S := hS.to_subtype
  have hn : (S.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hS.card_pos.ne'
  rw [condMoment_eq_sq, pairing]
  simp_rw [condMean_012_quartetFun hS κ, ← sq]
  rw [sum_apply_012 (fun i j k => ((S.card : ℝ)⁻¹ * tripleSum S κ i j k) ^ 2),
    card_quartetDomain, Fintype.card_coe]
  field_simp

private lemma univ_powersetCard_three : (Finset.univ : Finset (Fin 4)).powersetCard 3 =
    {{0, 1, 2}, {0, 1, 3}, {0, 2, 3}, {1, 2, 3}} := by
  decide

/-- `M₃` of the clique quartet function is the second moment of the conditional mean given the
first three coordinates. -/
theorem shareMoment_three_quartetFun {S : Finset (Option K)} (hS : S.Nonempty) (κ : ℝ) :
    shareMoment (quartetFun S κ) 3 = condMoment (quartetFun S κ) {0, 1, 2} := by
  have : Nonempty S := hS.to_subtype
  have hp := quartetFun_perm S κ
  have h3 := condMoment_map_perm (Equiv.swap (2 : Fin 4) 3) {0, 1, 2} _ (hp _)
  have h2 := condMoment_map_perm (Equiv.swap (1 : Fin 4) 3) {0, 1, 2} _ (hp _)
  have h1 := condMoment_map_perm (Equiv.swap (0 : Fin 4) 3) {0, 1, 2} _ (hp _)
  have e3 : ({0, 1, 2} : Finset (Fin 4)).map (Equiv.swap (2 : Fin 4) 3).toEmbedding =
      {0, 1, 3} := by decide
  have e2 : ({0, 1, 2} : Finset (Fin 4)).map (Equiv.swap (1 : Fin 4) 3).toEmbedding =
      {0, 2, 3} := by decide
  have e1 : ({0, 1, 2} : Finset (Fin 4)).map (Equiv.swap (0 : Fin 4) 3).toEmbedding =
      {1, 2, 3} := by decide
  rw [e3] at h3
  rw [e2] at h2
  rw [e1] at h1
  rw [shareMoment, univ_powersetCard_three]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_singleton, h3, h2, h1]
  norm_num [Nat.choose]
  ring

end ThreePoint

/-! ## The exact triple formula -/

section TripleFormula

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] {S : Finset (Option K)}

local notation "C" => Spectral.projConfR K
local notation "f" => cliqueBias K S

/-- Two distinct clique rows are orthogonal off the clique up to `-(n - 2)`. -/
theorem sum_compl_conf_conf (hq : Fintype.card K % 4 = 1)
    (hcl : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → C a b = 1) {i j : Option K} (hi : i ∈ S) (hj : j ∈ S)
    (hij : i ≠ j) : ∑ z ∈ Sᶜ, C i z * C j z = -((S.card : ℝ) - 2) := by
  have hjA : j ∈ S.erase i := mem_erase.mpr ⟨hij.symm, hj⟩
  have hall : ∑ z, C i z * C j z = 0 := by
    rw [Tree.sum_projConfR_mul hq i j]
    simp [hij]
  have hS2 : ∑ z ∈ S, C i z * C j z = (S.card : ℝ) - 2 := by
    rw [← Finset.add_sum_erase S _ hi, ← Finset.add_sum_erase (S.erase i) _ hjA,
      Spectral.projConfR_diag hq, Spectral.projConfR_diag hq,
      Finset.sum_congr rfl fun z hz => by
        rw [hcl i hi z (mem_of_mem_erase (mem_of_mem_erase hz))
            (ne_of_mem_erase (mem_of_mem_erase hz)).symm,
          hcl j hj z (mem_of_mem_erase (mem_of_mem_erase hz)) (ne_of_mem_erase hz).symm,
          one_mul],
      Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_erase_of_mem hjA,
      Finset.card_erase_of_mem hi, Nat.sub_sub, Nat.cast_sub]
    · norm_num
    · have := Finset.card_le_card (show ({i, j} : Finset (Option K)) ⊆ S from by
        intro a ha
        simp only [mem_insert, mem_singleton] at ha
        rcases ha with rfl | rfl <;> assumption)
      rwa [Finset.card_pair hij] at this
  have := Finset.sum_add_sum_compl S (fun z => C i z * C j z)
  rw [hall, hS2] at this
  linarith

/-- The exterior triple row `T_ijk = p^{-1/2} ∑_{z ∉ S} C_{iz} C_{jz} C_{kz} f_z`. -/
def triRow (S : Finset (Option K)) (i j k : Option K) : ℝ :=
  (Real.sqrt (Fintype.card K))⁻¹ * ∑ z ∈ Sᶜ, C i z * C j z * C k z * cliqueBias K S z

/-- The constant shift `ρ₃` of the three-point conditional means. -/
def triShift (x r κ : ℝ) : ℝ :=
  (1 - 3 * x) * (1 - 4 * x) * r + 3 * (1 - 2 * x) * x * r - κ * (1 - 3 * x)

/-- The common value `τ = p^{-1/2} (p - (n - 1)²) / n` of the triple rows at collisions. -/
def collisionRow (x r : ℝ) : ℝ := r⁻¹ - (1 - x) ^ 2 * r

/-- The triple sum vanishes at a collision. -/
theorem tripleSum_of_not_distinct (S : Finset (Option K)) (κ : ℝ) {i j k : S}
    (h : ¬ (i ≠ j ∧ i ≠ k ∧ j ≠ k)) : tripleSum S κ i j k = 0 := by
  refine Finset.sum_eq_zero fun w _ => ?_
  have hni : ¬ Function.Injective (![i, j, k, w] : Fin 4 → S) := by
    rw [injective_fin_four_iff]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three]
    tauto
  simp [quartetFun, hni]

/-- The triple sum over the remaining clique points, for distinct `i, j, k`. -/
theorem tripleSum_eq (S : Finset (Option K)) (κ : ℝ) {i j k : S} (hij : i ≠ j) (hik : i ≠ k)
    (hjk : j ≠ k) :
    tripleSum S κ i j k = ∑ w ∈ ((S.erase i).erase j).erase k,
      (Quartet.quartetV K i j k w - κ) := by
  set A := ((S.erase i).erase j).erase k
  have hAS : A ⊆ S :=
    ((erase_subset _ _).trans (erase_subset _ _)).trans (erase_subset _ _)
  let G : Option K → ℝ := fun w => if w ∈ A then Quartet.quartetV K i j k w - κ else 0
  have h1 : tripleSum S κ i j k = ∑ w ∈ S, G w := by
    rw [tripleSum, ← Finset.sum_coe_sort S]
    refine Finset.sum_congr rfl fun w _ => ?_
    have hinj : Function.Injective (![i, j, k, w] : Fin 4 → S) ↔ (w : Option K) ∈ A := by
      rw [injective_fin_four_iff]
      simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, A, mem_erase, Ne, ← Subtype.ext_iff]
      constructor
      · rintro ⟨_, _, hiw, _, hjw, hkw⟩
        exact ⟨fun h => hkw h.symm, fun h => hjw h.symm, fun h => hiw h.symm, w.property⟩
      · rintro ⟨hwk, hwj, hwi, _⟩
        exact ⟨hij, hik, fun h => hwi h.symm, hjk, fun h => hwj h.symm, fun h => hwk h.symm⟩
    simp only [quartetFun, G, hinj]
    rfl
  rw [h1, ← Finset.sum_subset hAS fun w _ hw => by simp [G, hw]]
  exact Finset.sum_congr rfl fun w hw => by simp [G, hw]

/-- The exact triple formula: for distinct clique points `i, j, k`, the three-point conditional
mean of the clique quartet function is `T_ijk + ρ₃`. -/
theorem tripleSum_div_eq (hq : Fintype.card K % 4 = 1)
    (hcl : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → C a b = 1) (κ : ℝ) {i j k : S} (hij : i ≠ j)
    (hik : i ≠ k) (hjk : j ≠ k) :
    (S.card : ℝ)⁻¹ * tripleSum S κ i j k = triRow S i j k +
      triShift (S.card : ℝ)⁻¹ ((S.card : ℝ) / Real.sqrt (Fintype.card K)) κ := by
  have hij' : (i : Option K) ≠ j := fun h => hij (Subtype.ext h)
  have hik' : (i : Option K) ≠ k := fun h => hik (Subtype.ext h)
  have hjk' : (j : Option K) ≠ k := fun h => hjk (Subtype.ext h)
  have hi := i.property
  have hj := j.property
  have hk := k.property
  have hS : S.Nonempty := ⟨i, hi⟩
  have hjA : (j : Option K) ∈ S.erase i := mem_erase.mpr ⟨hij'.symm, hj⟩
  have hkA : (k : Option K) ∈ (S.erase i).erase j :=
    mem_erase.mpr ⟨hjk'.symm, mem_erase.mpr ⟨hik'.symm, hk⟩⟩
  set A := ((S.erase i).erase j).erase k with hA_def
  have hAS : A ⊆ S :=
    ((erase_subset _ _).trans (erase_subset _ _)).trans (erase_subset _ _)
  have h3 : 3 ≤ S.card := by
    have := Finset.card_le_card (show ({(i : Option K), (j : Option K), (k : Option K)} :
        Finset (Option K)) ⊆ S from by
      intro a ha
      simp only [mem_insert, mem_singleton] at ha
      rcases ha with rfl | rfl | rfl <;> assumption)
    rwa [Finset.card_insert_of_notMem (by simp [hij', hik']), Finset.card_pair hjk'] at this
  have hA : (A.card : ℝ) = S.card - 3 := by
    rw [hA_def, Finset.card_erase_of_mem hkA, Finset.card_erase_of_mem hjA,
      Finset.card_erase_of_mem hi, Nat.sub_sub, Nat.sub_sub, Nat.cast_sub h3]
    norm_num
  have hn : 0 < (S.card : ℝ) := Nat.cast_pos.mpr hS.card_pos
  have hp : 0 < (Fintype.card K : ℝ) := by positivity
  have hs : 0 < Real.sqrt (Fintype.card K : ℝ) := Real.sqrt_pos.mpr hp
  have hss : Real.sqrt (Fintype.card K : ℝ) ^ 2 = Fintype.card K := Real.sq_sqrt hp.le
  have hV : ∑ w ∈ A, Quartet.quartetV K i j k w = (1 / Real.sqrt (Fintype.card K)) *
      ∑ z, C i z * C j z * C k z * ∑ w ∈ A, C w z := by
    simp only [Quartet.quartetV, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun z _ => by rw [Finset.mul_sum]
  have hin : ∑ z ∈ S, C i z * C j z * C k z * ∑ w ∈ A, C w z =
      ((S.card : ℝ) - 3) * ((S.card : ℝ) - 4) := by
    rw [← Finset.add_sum_erase S _ hi, ← Finset.add_sum_erase (S.erase i) _ hjA,
      ← Finset.add_sum_erase ((S.erase i).erase j) _ hkA, ← hA_def,
      Spectral.projConfR_diag hq, Spectral.projConfR_diag hq, Spectral.projConfR_diag hq]
    simp only [zero_mul, mul_zero, zero_add]
    have hT (z : Option K) (hz : z ∈ A) :
        C i z * C j z * C k z * ∑ w ∈ A, C w z = (S.card : ℝ) - 4 := by
      have hzS := hAS hz
      have hzk : z ≠ k := ne_of_mem_erase hz
      have hzj : z ≠ j := ne_of_mem_erase (mem_of_mem_erase hz)
      have hzi : z ≠ i := ne_of_mem_erase (mem_of_mem_erase (mem_of_mem_erase hz))
      have e1 := sum_clique_col_pow₂ hq hcl hAS hz one_ne_zero
      simp only [pow_one] at e1
      rw [hcl i hi z hzS hzi.symm, hcl j hj z hzS hzj.symm, hcl k hk z hzS hzk.symm, e1, hA]
      ring
    rw [Finset.sum_congr rfl hT, Finset.sum_const, nsmul_eq_mul, hA]
  have hout : ∑ z ∈ Sᶜ, C i z * C j z * C k z * ∑ w ∈ A, C w z =
      (S.card : ℝ) * ∑ z ∈ Sᶜ, C i z * C j z * C k z * f z + 3 * ((S.card : ℝ) - 2) := by
    have hT (z : Option K) (hz : z ∈ Sᶜ) :
        C i z * C j z * C k z * ∑ w ∈ A, C w z =
          (S.card : ℝ) * (C i z * C j z * C k z * f z) - C j z * C k z - C i z * C k z -
            C i z * C j z := by
      have hzS : z ∉ S := mem_compl.mp hz
      have hsq (a : Option K) (ha : a ∈ S) : C a z ^ 2 = 1 :=
        Spectral.projConfR_sq_eq_one_of_ne hq (ne_of_mem_of_not_mem ha hzS)
      have hP : ∑ w ∈ A, C w z = S.card * f z - C i z - C j z - C k z := by
        have e1 := Finset.add_sum_erase S (fun a => C a z) hi
        have e2 := Finset.add_sum_erase (S.erase i) (fun a => C a z) hjA
        have e3 := Finset.add_sum_erase ((S.erase i).erase j) (fun a => C a z) hkA
        rw [sum_col_eq_bias hq S z hS] at e1
        rw [← hA_def] at e3
        linarith
      rw [hP]
      linear_combination (-(C j z * C k z)) * hsq i hi + (-(C i z * C k z)) * hsq j hj +
        (-(C i z * C j z)) * hsq k hk
    rw [Finset.sum_congr rfl hT]
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [sum_compl_conf_conf hq hcl hj hk hjk', sum_compl_conf_conf hq hcl hi hk hik',
      sum_compl_conf_conf hq hcl hi hj hij']
    ring
  rw [tripleSum_eq S κ hij hik hjk, ← hA_def, Finset.sum_sub_distrib, Finset.sum_const,
    nsmul_eq_mul, hA, hV, ← Finset.sum_add_sum_compl S, hin, hout, triRow]
  unfold triShift
  generalize ∑ z ∈ Sᶜ, C i z * C j z * C k z * f z = X
  generalize Real.sqrt (Fintype.card K : ℝ) = s at hs hss ⊢
  generalize (Fintype.card K : ℝ) = q at hp hss ⊢
  generalize (S.card : ℝ) = n at hn ⊢
  subst hss
  field_simp
  ring

/-- The cubic-overlap exterior trace `BT = p⁻¹ ∑_{z, u ∉ S} f_z f_u h_{zu}³`, the trace
behind the three-point slot `M₃`. -/
def cubeTrace (S : Finset (Option K)) : ℝ :=
  (∑ z ∈ Sᶜ, ∑ u ∈ Sᶜ, cliqueBias K S z * cliqueBias K S u * Tree.cliqueCorrH K S z u ^ 3) /
    Fintype.card K

/-- Reordering a fivefold sum. -/
theorem sum_comm_five {α γ : Type*} (s : Finset α) (t : Finset γ)
    (F : α → α → γ → γ → γ → ℝ) :
    ∑ z ∈ s, ∑ u ∈ s, ∑ a ∈ t, ∑ b ∈ t, ∑ c ∈ t, F z u a b c =
      ∑ a ∈ t, ∑ b ∈ t, ∑ c ∈ t, ∑ z ∈ s, ∑ u ∈ s, F z u a b c := by
  rw [sum_comm_four s t (fun z u a b => ∑ c ∈ t, F z u a b c)]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_congr rfl fun z _ => Finset.sum_comm, Finset.sum_comm]

/-- `BT` is the mean square of the triple rows over all ordered triples of clique points. -/
theorem cubeTrace_eq_triRow (hq : Fintype.card K % 4 = 1) :
    cubeTrace S = ((S.card : ℝ) ^ 3)⁻¹ * ∑ a ∈ S, ∑ b ∈ S, ∑ c ∈ S, triRow S a b c ^ 2 := by
  have hp : 0 < (Fintype.card K : ℝ) := by positivity
  have hss : Real.sqrt (Fintype.card K : ℝ) ^ 2 = Fintype.card K := Real.sq_sqrt hp.le
  have eR (a b c : Option K) : triRow S a b c ^ 2 = (Fintype.card K : ℝ)⁻¹ *
      ∑ z ∈ Sᶜ, ∑ u ∈ Sᶜ, (C a z * C b z * C c z * f z) * (C a u * C b u * C c u * f u) := by
    rw [triRow, mul_pow, inv_pow, hss, sq, Finset.sum_mul_sum]
  have eL (z u : Option K) : f z * f u * Tree.cliqueCorrH K S z u ^ 3 =
      ∑ a ∈ S, ∑ b ∈ S, ∑ c ∈ S, ((S.card : ℝ) ^ 3)⁻¹ *
        (f z * f u * (C z a * C u a) * (C z b * C u b) * (C z c * C u c)) := by
    have e1 : f z * f u * Tree.cliqueCorrH K S z u ^ 3 = ((S.card : ℝ) ^ 3)⁻¹ * (f z * f u) *
        ((∑ a ∈ S, C z a * C u a) * (∑ b ∈ S, C z b * C u b) * (∑ c ∈ S, C z c * C u c)) := by
      rw [Tree.cliqueCorrH]
      ring
    rw [e1, Finset.sum_mul_sum, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun c _ => by ring
  rw [cubeTrace]
  simp_rw [eL, eR, Finset.mul_sum]
  rw [sum_comm_five, Finset.sum_div]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Spectral.projConfR_symm hq z a, Spectral.projConfR_symm hq u a,
    Spectral.projConfR_symm hq z b, Spectral.projConfR_symm hq u b,
    Spectral.projConfR_symm hq z c, Spectral.projConfR_symm hq u c]
  field_simp

/-- The total of the triple rows: `∑_{a, b, c ∈ S} T_abc = n³ · H₂ √p / n`. -/
theorem sum_triRow (hq : Fintype.card K % 4 = 1) (hS : S.Nonempty) :
    ∑ a ∈ S, ∑ b ∈ S, ∑ c ∈ S, triRow S a b c =
      (S.card : ℝ) ^ 3 * (Exterior.moment S 2 * (Real.sqrt (Fintype.card K) / S.card)) := by
  have hn : 0 < (S.card : ℝ) := Nat.cast_pos.mpr hS.card_pos
  have hp : 0 < (Fintype.card K : ℝ) := by positivity
  have hs : 0 < Real.sqrt (Fintype.card K : ℝ) := Real.sqrt_pos.mpr hp
  have hss : Real.sqrt (Fintype.card K : ℝ) ^ 2 = Fintype.card K := Real.sq_sqrt hp.le
  have h : ∑ a ∈ S, ∑ b ∈ S, ∑ c ∈ S, triRow S a b c = (Real.sqrt (Fintype.card K))⁻¹ *
      ∑ z ∈ Sᶜ, f z * ((∑ a ∈ S, C a z) * (∑ b ∈ S, C b z) * (∑ c ∈ S, C c z)) := by
    simp only [triRow, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => Finset.sum_comm,
      Finset.sum_congr rfl fun a _ => Finset.sum_comm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Finset.sum_mul_sum, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun c _ => by ring
  rw [h]
  simp_rw [sum_col_eq_bias hq S _ hS]
  simp only [Exterior.moment, Exterior.biasSq, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun z _ => ?_
  generalize Real.sqrt (Fintype.card K : ℝ) = s at hs hss ⊢
  generalize (Fintype.card K : ℝ) = q at hp hss ⊢
  subst hss
  field_simp

/-- At a collision every triple row takes the same value `τ = collisionRow (1/n) (n/√p)`. -/
theorem triRow_of_not_distinct (hq : Fintype.card K % 4 = 1)
    (hcl : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → C a b = 1) {a b c : Option K} (ha : a ∈ S) (hb : b ∈ S)
    (hc : c ∈ S) (h : ¬ (a ≠ b ∧ a ≠ c ∧ b ≠ c)) :
    triRow S a b c = collisionRow (S.card : ℝ)⁻¹ ((S.card : ℝ) / Real.sqrt (Fintype.card K)) := by
  have hS : S.Nonempty := ⟨a, ha⟩
  have hn : 0 < (S.card : ℝ) := Nat.cast_pos.mpr hS.card_pos
  have hp : 0 < (Fintype.card K : ℝ) := by positivity
  have hs : 0 < Real.sqrt (Fintype.card K : ℝ) := Real.sqrt_pos.mpr hp
  have hss : Real.sqrt (Fintype.card K : ℝ) ^ 2 = Fintype.card K := Real.sq_sqrt hp.le
  have hsq (x : Option K) (hx : x ∈ S) (z : Option K) (hz : z ∈ Sᶜ) : C x z ^ 2 = 1 :=
    Spectral.projConfR_sq_eq_one_of_ne hq (ne_of_mem_of_not_mem hx (mem_compl.mp hz))
  have hd : ∃ d ∈ S, ∀ z ∈ Sᶜ, C a z * C b z * C c z * f z = C d z * f z := by
    by_cases hab : a = b
    · subst hab
      exact ⟨c, hc, fun z hz => by
        linear_combination (C c z * f z) * hsq a ha z hz⟩
    by_cases hac : a = c
    · subst hac
      exact ⟨b, hb, fun z hz => by
        linear_combination (C b z * f z) * hsq a ha z hz⟩
    have hbc : b = c := by tauto
    subst hbc
    exact ⟨a, ha, fun z hz => by
      linear_combination (C a z * f z) * hsq b hb z hz⟩
  obtain ⟨d, hdS, hd⟩ := hd
  rw [triRow, Finset.sum_congr rfl hd, sum_compl_conf_bias hq hcl hdS, collisionRow]
  generalize Real.sqrt (Fintype.card K : ℝ) = s at hs hss ⊢
  generalize (Fintype.card K : ℝ) = q at hp hss ⊢
  generalize (S.card : ℝ) = n at hn ⊢
  subst hss
  field_simp

/-- The number of ordered distinct triples, as a triple sum of indicators. -/
theorem sum_distinct_indicator {β : Type*} [DecidableEq β] (S : Finset β) :
    ∑ a ∈ S, ∑ b ∈ S, ∑ c ∈ S, (if a ≠ b ∧ a ≠ c ∧ b ≠ c then (1 : ℝ) else 0) =
      (S.card : ℝ) * ((S.card : ℝ) - 1) * ((S.card : ℝ) - 2) := by
  rw [← card_orderedTriples_real, Spectral.orderedTriples, Finset.card_filter,
    Finset.sum_product, Nat.cast_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_product, Nat.cast_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Nat.cast_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  split_ifs <;> simp

/-- The exact identification of `M₃` with the cubic-overlap trace `BT` at a finite field:
`M₃ = BT + 2 ρ₃ H₂ √p / n + ρ₃² - (1 - (n - 1)(n - 2)/n²) (τ + ρ₃)²`. -/
theorem shareMoment_three_eq_cubeTrace (hq : Fintype.card K % 4 = 1)
    (hcl : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → C a b = 1) (hS : S.Nonempty) (κ : ℝ) :
    shareMoment (quartetFun S κ) 3 = cubeTrace S +
      2 * triShift (S.card : ℝ)⁻¹ ((S.card : ℝ) / Real.sqrt (Fintype.card K)) κ *
        (Exterior.moment S 2 * (Real.sqrt (Fintype.card K) / S.card)) +
      triShift (S.card : ℝ)⁻¹ ((S.card : ℝ) / Real.sqrt (Fintype.card K)) κ ^ 2 -
      (1 - ((S.card : ℝ) - 1) * ((S.card : ℝ) - 2) / (S.card : ℝ) ^ 2) *
        (collisionRow (S.card : ℝ)⁻¹ ((S.card : ℝ) / Real.sqrt (Fintype.card K)) +
          triShift (S.card : ℝ)⁻¹ ((S.card : ℝ) / Real.sqrt (Fintype.card K)) κ) ^ 2 := by
  have hn : 0 < (S.card : ℝ) := Nat.cast_pos.mpr hS.card_pos
  set ρ := triShift (S.card : ℝ)⁻¹ ((S.card : ℝ) / Real.sqrt (Fintype.card K)) κ with hρ
  set τ := collisionRow (S.card : ℝ)⁻¹ ((S.card : ℝ) / Real.sqrt (Fintype.card K)) with hτ
  set G : Option K → Option K → Option K → ℝ := fun a b c =>
    (triRow S a b c + ρ) ^ 2 - (if a ≠ b ∧ a ≠ c ∧ b ≠ c then 0 else (τ + ρ) ^ 2) with hG
  have hterm (i j k : S) : ((S.card : ℝ)⁻¹ * tripleSum S κ i j k) ^ 2 = G i j k := by
    by_cases hd : i ≠ j ∧ i ≠ k ∧ j ≠ k
    · have hd' : (i : Option K) ≠ j ∧ (i : Option K) ≠ k ∧ (j : Option K) ≠ k :=
        ⟨fun h => hd.1 (Subtype.ext h), fun h => hd.2.1 (Subtype.ext h),
          fun h => hd.2.2 (Subtype.ext h)⟩
      rw [tripleSum_div_eq hq hcl κ hd.1 hd.2.1 hd.2.2, ← hρ]
      change _ = (triRow S i j k + ρ) ^ 2 -
        (if (i : Option K) ≠ j ∧ (i : Option K) ≠ k ∧ (j : Option K) ≠ k then 0 else (τ + ρ) ^ 2)
      rw [ite_eq_left_of_eq_true _ _ (eq_true hd'), sub_zero]
    · have hd' : ¬ ((i : Option K) ≠ j ∧ (i : Option K) ≠ k ∧ (j : Option K) ≠ k) :=
        fun ⟨h1, h2, h3⟩ => hd ⟨fun e => h1 (congrArg Subtype.val e),
          fun e => h2 (congrArg Subtype.val e), fun e => h3 (congrArg Subtype.val e)⟩
      rw [tripleSum_of_not_distinct S κ hd, mul_zero, zero_pow two_ne_zero]
      change _ = (triRow S i j k + ρ) ^ 2 -
        (if (i : Option K) ≠ j ∧ (i : Option K) ≠ k ∧ (j : Option K) ≠ k then 0 else (τ + ρ) ^ 2)
      rw [ite_eq_right_of_eq_false _ _ (eq_false hd'),
        triRow_of_not_distinct hq hcl i.property j.property k.property hd', ← hτ, sub_self]
  have hcoe : ∑ i : S, ∑ j : S, ∑ k : S, G i j k = ∑ a ∈ S, ∑ b ∈ S, ∑ c ∈ S, G a b c :=
    (Finset.sum_congr rfl fun i _ => (Finset.sum_congr rfl fun j _ =>
      Finset.sum_coe_sort S (G i.val j.val)).trans
        (Finset.sum_coe_sort S (fun b => ∑ c ∈ S, G i.val b c))).trans
      (Finset.sum_coe_sort S (fun a => ∑ b ∈ S, ∑ c ∈ S, G a b c))
  have e1 : ∑ a ∈ S, ∑ b ∈ S, ∑ c ∈ S, (triRow S a b c + ρ) ^ 2 =
      ∑ a ∈ S, ∑ b ∈ S, ∑ c ∈ S, triRow S a b c ^ 2 +
        2 * ρ * ∑ a ∈ S, ∑ b ∈ S, ∑ c ∈ S, triRow S a b c + (S.card : ℝ) ^ 3 * ρ ^ 2 := by
    have h (a b c : Option K) : (triRow S a b c + ρ) ^ 2 =
        triRow S a b c ^ 2 + 2 * ρ * triRow S a b c + ρ ^ 2 := by ring
    simp only [h, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    ring
  have e2 : ∑ a ∈ S, ∑ b ∈ S, ∑ c ∈ S,
      (if a ≠ b ∧ a ≠ c ∧ b ≠ c then (0 : ℝ) else (τ + ρ) ^ 2) =
      (τ + ρ) ^ 2 * ((S.card : ℝ) ^ 3 -
        (S.card : ℝ) * ((S.card : ℝ) - 1) * ((S.card : ℝ) - 2)) := by
    have h (a b c : Option K) : (if a ≠ b ∧ a ≠ c ∧ b ≠ c then (0 : ℝ) else (τ + ρ) ^ 2) =
        (τ + ρ) ^ 2 * (1 - if a ≠ b ∧ a ≠ c ∧ b ≠ c then (1 : ℝ) else 0) := by
      split_ifs <;> ring
    simp only [h, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
      mul_one]
    rw [sum_distinct_indicator]
    ring
  rw [shareMoment_three_quartetFun hS, condMoment_012_quartetFun hS]
  simp_rw [hterm]
  rw [hcoe]
  simp only [G, Finset.sum_sub_distrib]
  rw [e1, e2, sum_triRow hq hS, cubeTrace_eq_triRow hq]
  field_simp

end TripleFormula

/-! ## The three-point slot identification along a family of cliques -/

section TripleLimits

open FinalCliqueChartBridge

variable {a : FinalAssembly.Replay} {m : Fin 64 → ℝ} (e : ExteriorTraceLimits a m)
include e

/-- The shift of the three-point conditional means tends to `0` for the centering `κ = c`. -/
theorem triShift_tendsto :
    Tendsto (fun i => triShift ((e.S i).card : ℝ)⁻¹
      (((e.S i).card : ℝ) / Real.sqrt (Fintype.card (e.K i))) (a.q.c : ℝ)) e.l (𝓝 0) := by
  have hF : Continuous (fun v : ℝ × ℝ => triShift v.1 v.2 (a.q.c : ℝ)) := by
    unfold triShift
    fun_prop
  have h := (hF.tendsto _).comp (e.hx.prodMk_nhds e.hr)
  simpa [triShift, Function.comp_def] using h

/-- The collision value `τ` tends to `1 / c - c`. -/
theorem collisionRow_tendsto (hc : 0 < (a.q.c : ℝ)) :
    Tendsto (fun i => collisionRow ((e.S i).card : ℝ)⁻¹
      (((e.S i).card : ℝ) / Real.sqrt (Fintype.card (e.K i)))) e.l
      (𝓝 ((a.q.c : ℝ)⁻¹ - (1 - 0) ^ 2 * (a.q.c : ℝ))) :=
  (e.hr.inv₀ hc.ne').sub (((e.hx.const_sub 1).pow 2).mul e.hr)

/-- The proportion of colliding ordered triples tends to `0`. -/
theorem collisionShare_tendsto :
    Tendsto (fun i => 1 - (((e.S i).card : ℝ) - 1) * (((e.S i).card : ℝ) - 2) /
      ((e.S i).card : ℝ) ^ 2) e.l (𝓝 0) := by
  have h := ((e.hx.const_sub 1).mul ((e.hx.const_mul 2).const_sub 1)).const_sub 1
  norm_num at h
  refine h.congr fun i => ?_
  have hn : ((e.S i).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (e.nonempty i).card_pos.ne'
  field_simp

/-- **Slot identification of `M₃`**: along the family, the three-point conditional moment of
the clique quartet function centered at `c` has the same limit as the cubic-overlap exterior
trace `BT`. -/
theorem shareMoment_three_tendsto (hc : 0 < (a.q.c : ℝ)) {M₃ : ℝ}
    (hBT : Tendsto (fun i => cubeTrace (e.S i)) e.l (𝓝 M₃)) :
    Tendsto (fun i => shareMoment (quartetFun (e.S i) (a.q.c : ℝ)) 3) e.l (𝓝 M₃) := by
  have hρ := triShift_tendsto e
  have hs := sqrt_div_card_tendsto e hc
  have h := ((hBT.add ((hρ.const_mul 2).mul (e.hH.mul hs))).add (hρ.pow 2)).sub
    ((collisionShare_tendsto e).mul (((collisionRow_tendsto e hc).add hρ).pow 2))
  simp only [mul_zero, zero_mul, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, sub_zero] at h
  exact h.congr fun i => (shareMoment_three_eq_cubeTrace (e.hq i) (e.hcl i) (e.nonempty i) _).symm

/-- **`AnovaLevels` from exterior traces alone**: the ANOVA levels of the quartet law hold as
soon as the cubic-overlap trace `BT` converges to the chart slot `m 2` along the family.
All five moments `M₀, M₁, M₂, M₃, Δ` are identified with exterior traces. -/
theorem anovaLevels_of_cubeTrace (hc : 0 < (a.q.c : ℝ))
    (hBT : Tendsto (fun i => cubeTrace (e.S i)) e.l (𝓝 (m 2))) :
    AnovaLevels (a.q.c : ℝ) m :=
  anovaLevels_of_M₃ e hc (shareMoment_three_tendsto e hc hBT)

end TripleLimits

/-! ## The Gram blocks along a family of cliques -/

section GramBlocks

open FinalCliqueChartBridge FinalAssembly Matrix

/-- Trace limits for the three Gram blocks of `Replay.GramBounds` along the family of cliques
of `e`: the inputs of `Replay.gramBounds_of_exterior_limits` (Lemmas `lem:sixgram`,
`lem:twomatrix`), with the family, the clique property and `c_p → c` taken from `e`. -/
structure GramTraceLimits (a : Replay) (m : Fin 64 → ℝ) (e : ExteriorTraceLimits a m) where
  f : ∀ i, ↥((e.S i)ᶜ) → ℝ
  u : ∀ i, ↥((e.S i)ᶜ) → ℝ
  v : ∀ i, ↥((e.S i)ᶜ) → ℝ
  hf : ∀ i z, f i z ^ 2 ≤ 1
  B : ∀ i, Matrix ↥((e.S i)ᶜ) ↥((e.S i)ᶜ) ℝ
  D : ∀ i, Matrix ↥((e.S i)ᶜ) ↥((e.S i)ᶜ) ℝ
  b₀ : ℝ
  hb : b₀ ≤ a.b m
  hC : Tendsto (fun i => gramCStar univ (f i) (extProjW (e.S i)) (u i) (v i)) e.l
    (𝓝 (gramC a.q.c (m 0) (m 1) (m 4) (m 7) (m 9) (m 10) (m 11) (m 12) (m 13)))
  hD : Tendsto (fun i => gramDStar univ (f i) (extProjW (e.S i)) (u i) (v i)) e.l
    (𝓝 (gramD a.q.c (m 1) (m 9) (m 55) (m 10) (m 11) (m 25) (m 26) (m 27) (m 36) (m 37)))
  hHS : Tendsto (fun i => gramHS (B i) (D i)) e.l (𝓝 !![m 8, m 7; m 7, b₀])
  hL : Tendsto (fun i => sampleMean (fun j =>
    let L := twoImages (B i) (D i) (extSample (e.S i) j)
    Lᵀ * L)) e.l (𝓝 !![m 34, m 46; m 46, m 48])
  hM : Tendsto (fun i =>
    let M := sampleMean (fun j => twoImages (B i) (D i) (extSample (e.S i) j))
    Mᵀ * M) e.l (𝓝 !![m 28, m 30; m 30, m 38])

namespace GramTraceLimits

variable {a : Replay} {m : Fin 64 → ℝ} {e : ExteriorTraceLimits a m}

/-- `Replay.GramBounds` from the Gram trace limits. -/
theorem gramBounds (g : GramTraceLimits a m e) (hc : 1 - (a.q.c : ℝ) ^ 2 ≠ 0) :
    a.GramBounds m :=
  a.gramBounds_of_exterior_limits m e.hq e.nonempty e.hcl g.f g.u g.v g.hf g.B g.D g.hC g.hD
    e.cliqueCp_tendsto hc g.hb g.hHS g.hL g.hM

/-- `LowBounds.square` (`0 ≤ (Y₂)₁₁`, slot 38): it is the limit of the last diagonal entry of
the Gram matrix `Mᵀ M` of the mean two-matrix image. -/
theorem square (g : GramTraceLimits a m e) : 0 ≤ m 38 := by
  have h := tendsto_pi_nhds.mp (tendsto_pi_nhds.mp g.hM 1) 1
  refine ge_of_tendsto' (by simpa using h) fun i => ?_
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _

end GramTraceLimits

end GramBlocks

/-! ## The streamlined reduction to `Paley.main` -/

section Reduction

open FinalCliqueChartBridge FinalAssembly SignedChainBridge

/-- What remains of `ResidualMoments` once the three Gram blocks come from trace limits: the
normalization `m 0 = 1`, the `7 × 7` exterior Gram block, and the two box bounds. -/
structure SlotResidual (a : Replay) (m : Fin 64 → ℝ) (l : Fin 25 → ℝ) : Prop where
  one : m 0 = 1
  gram : (readGram a.exterior m).PosSemidef
  small : ∀ i : Fin 64, 7 ≤ i.val → i.val < 56 → |m i| ≤ 4
  long : ∀ i, |l i| ≤ 4

/-- What remains of `LowResidual` once `square` comes from the Gram trace limits: `cross`,
`fourth` and the two Jensen trace limits (slots 25 and 22). -/
structure LowSlotResidual (a : Replay) (m : Fin 64 → ℝ) (e : ExteriorTraceLimits a m) :
    Prop where
  cross : |m 11 - (59395 / 100000) * m 9| ≤ m 1 / (59395 / 100000)
  fourth : (59395 / 100000) ^ 2 * m 48 ≤ m 1 ^ 2
  hY : Tendsto (fun i => Exterior.Y₁₁ (e.S i)) e.l (𝓝 (m 25))
  hT : Tendsto (fun i => t₃ (e.S i)) e.l (𝓝 (m 22))

/-- A chart core together with one family of cliques whose exterior traces converge to the
slots of `m` (`ExteriorTraceLimits`), the cubic-overlap trace limit `BT → m 2`, the Gram trace
limits, the slot residual, and the interval-specific residual `B`.
Compared with `FinalCliqueChartBridge.ChartState`, the ANOVA levels and `GramBounds` are not
asked for: they are derived (`toChartState`). -/
structure SlotChartState (a : Replay) (p : Mega9OuterParams) (H : ℝ)
    (B : (m : Fin 64 → ℝ) → ExteriorTraceLimits a m → Prop) extends ChartCore a p H where
  ext : ExteriorTraceLimits a m
  hBT : Tendsto (fun i => cubeTrace (ext.S i)) ext.l (𝓝 (m 2))
  grams : GramTraceLimits a m ext
  residual : SlotResidual a m l
  extra : B m ext

namespace SlotChartState

variable {a : Replay} {p : Mega9OuterParams} {H : ℝ}
  {B : (m : Fin 64 → ℝ) → ExteriorTraceLimits a m → Prop}

/-- The `ChartState` of `FinalCliqueChartBridge`, with the ANOVA levels derived from the slot
identifications and `GramBounds` from the Gram trace limits. -/
def toChartState {B' : (m : Fin 64 → ℝ) → ExteriorTraceLimits a m → Prop}
    (u : SlotChartState a p H B) (hc : 0 < (a.q.c : ℝ)) (hc1 : 1 - (a.q.c : ℝ) ^ 2 ≠ 0)
    (hB : B' u.m u.ext) : ChartState a p H B' :=
  { u.toChartCore with
    ext := u.ext
    anova := anovaLevels_of_cubeTrace u.ext hc u.hBT
    residual := ⟨u.grams.gramBounds hc1, u.residual.one, u.residual.gram, u.residual.small,
      u.residual.long⟩
    extra := hB }

end SlotChartState

/-- The streamlined input for the `0.59395` bound.
On each interval it asks for a `SlotChartState`: the chart core of `FinalAssembly.State`, one
family of finite-field cliques whose exterior traces (including `BT → m 2`) converge to the
slots of `m`, the Gram trace limits and the slot residual (with `cross`, `fourth` and the two
Jensen traces on the first interval).
The ANOVA levels (all of `M₀, …, M₃, Δ` are identified with exterior traces in this file),
`GramBounds`, `LowBounds.square`, and everything `FinalCliqueChartBridge` derives are not
asked for. -/
structure FinalSlotInput : Prop where
  low : ∀ {H : ℝ}, LimitingCliqueLaw (11879 / 20000) H →
    H ∈ Set.Icc 0 (161 / 100000) →
    Nonempty (SlotChartState FinalAssembly.low finalLow H (LowSlotResidual FinalAssembly.low))
  mid : ∀ {H : ℝ}, LimitingCliqueLaw (11879 / 20000) H →
    H ∈ Set.Icc (161 / 100000) (6 / 1000) →
    Nonempty (SlotChartState FinalAssembly.mid finalMid H (NoResidual FinalAssembly.mid))
  high : ∀ {Hr : ℝ}, LimitingCliqueLaw (2969 / 5000) Hr →
    6 / 1000 ≤ Hr →
    Nonempty (SlotChartState FinalAssembly.high finalHigh Hr
      (NoResidual FinalAssembly.high))

/-- The streamlined input implies the chart input of `FinalCliqueChartBridge`. -/
theorem FinalSlotInput.toChartInput (h : FinalSlotInput) : FinalChartMomentInput where
  low hlim hH := (h.low hlim hH).map fun u =>
    u.toChartState (by rw [low_c]; norm_num) (by rw [low_c]; norm_num)
      ⟨u.extra.cross, u.grams.square, u.extra.fourth, u.extra.hY, u.extra.hT⟩
  mid hlim hH := (h.mid hlim hH).map fun u =>
    u.toChartState (by rw [mid_c]; norm_num) (by rw [mid_c]; norm_num) trivial
  high hlim hH := (h.high hlim hH).map fun u =>
    u.toChartState (by rw [high_c]; norm_num) (by rw [high_c]; norm_num) trivial

/-- `paleyCliqueConst < 0.59395` from the streamlined input. -/
theorem cliqueBound_c59395_of_slotInput (h : FinalSlotInput) :
    paleyCliqueConst < ((59395 / 100000 : ℝ) : EReal) :=
  cliqueBound_c59395_of_chartInput h.toChartInput

/-- **The exact frozen statement of Theorem 1.1 (`Paley.main`)** from the chart cores and the
exterior trace limits. -/
theorem main_of_chartCore_and_exteriorLimits (h : FinalSlotInput) :
    ∃ P₀ : ℕ, ∀ (p : ℕ) [Fact p.Prime] (hp4 : p % 4 = 1), P₀ ≤ p →
      let G := paleyGraph (ZMod p) (by simpa [ZMod.card] using hp4)
      G.indepNum = G.cliqueNum ∧
        (G.cliqueNum : ℝ) ≤ (11879 : ℝ) / 20000 * Real.sqrt (p : ℝ) :=
  main_of_chartInput h.toChartInput

/-- The seventeen coarser bounds of Table 1, Rows 6–22, from the streamlined input. -/
theorem table1_cascade_of_slotInput (h : FinalSlotInput) :
    paleyCliqueConst < ((59455 / 100000 : ℝ) : EReal) ∧
    paleyCliqueConst < ((59525 / 100000 : ℝ) : EReal) ∧
    paleyCliqueConst < ((59650 / 100000 : ℝ) : EReal) ∧
    paleyCliqueConst < ((59760 / 100000 : ℝ) : EReal) ∧
    paleyCliqueConst < ((59795 / 100000 : ℝ) : EReal) ∧
    paleyCliqueConst < ((5989 / 10000 : ℝ) : EReal) ∧
    paleyCliqueConst < ((5996 / 10000 : ℝ) : EReal) ∧
    paleyCliqueConst < ((6055 / 10000 : ℝ) : EReal) ∧
    paleyCliqueConst < ((6100 / 10000 : ℝ) : EReal) ∧
    paleyCliqueConst < ((6148 / 10000 : ℝ) : EReal) ∧
    paleyCliqueConst < ((5 / 8 : ℝ) : EReal) ∧
    paleyCliqueConst < ((63299 / 100000 : ℝ) : EReal) ∧
    paleyCliqueConst < ((64180 / 100000 : ℝ) : EReal) ∧
    paleyCliqueConst < ((65785 / 100000 : ℝ) : EReal) ∧
    paleyCliqueConst < ((66195 / 100000 : ℝ) : EReal) ∧
    paleyCliqueConst < ((66605 / 100000 : ℝ) : EReal) ∧
    paleyCliqueConst < ((68030 / 100000 : ℝ) : EReal) :=
  table1_cascade_of_chartInput h.toChartInput

/-- Row 12 (`5 / 8`) from the streamlined input. -/
theorem row12_of_slotInput (h : FinalSlotInput) :
    paleyCliqueConst < ((5 / 8 : ℝ) : EReal) :=
  row12_of_chartInput h.toChartInput

end Reduction

end Paley.Higher.FinalSlotIdentification

end
